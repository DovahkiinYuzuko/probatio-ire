//go:build go1.27

package rt_test

import (
	"bytes"
	"encoding/json/jsontext"
	"io"
	"strings"
	"testing"

	"probatio-ire/runtime/rt"
)

func parseWithJsontext(data []byte) error {
	dec := jsontext.NewDecoder(
		bytes.NewReader(data),
		jsontext.AllowDuplicateNames(false),
		jsontext.AllowInvalidUTF8(false),
	)
	if _, err := dec.ReadValue(); err != nil {
		return err
	}
	_, err := dec.ReadToken()
	if err == io.EOF {
		return nil
	}
	if err == nil {
		return io.ErrUnexpectedEOF
	}
	return err
}

func TestParseStrictJSONDifferentialGo127(t *testing.T) {
	corpus := []struct {
		name string
		data []byte
	}{
		{"null", []byte(`null`)},
		{"true", []byte(`true`)},
		{"false", []byte(`false`)},
		{"zero", []byte(`0`)},
		{"neg_zero", []byte(`-0`)},
		{"int64_max", []byte(`9223372036854775807`)},
		{"int64_min", []byte(`-9223372036854775808`)},
		{"big_int_syntax", []byte(`999999999999999999999999999999`)},
		{"float_exp", []byte(`-12.34E+56`)},
		{"leading_zero", []byte(`01`)},
		{"neg_leading_zero", []byte(`-01`)},
		{"leading_plus", []byte(`+1`)},
		{"leading_dot", []byte(`.5`)},
		{"trailing_dot", []byte(`5.`)},
		{"empty_exp", []byte(`1e`)},
		{"empty_exp_sign", []byte(`1e+`)},
		{"nan_ident", []byte(`NaN`)},
		{"inf_ident", []byte(`Infinity`)},
		{"hex_number", []byte(`0x10`)},
		{"empty_string", []byte(`""`)},
		{"escapes", []byte(`"\"\\\/\b\f\n\r\t"`)},
		{"invalid_escape", []byte(`"\a"`)},
		{"raw_control_tab", []byte("\"\t\"")},
		{"raw_control_nul", []byte("\"\x00\"")},
		{"raw_control_lf", []byte("\"\n\"")},
		{"unicode_bmp", []byte(`"\u3042\u0041"`)},
		{"surrogate_pair", []byte(`"\uD83D\uDE00"`)},
		{"lone_high_surrogate", []byte(`"\uD800"`)},
		{"lone_low_surrogate", []byte(`"\uDC00"`)},
		{"reversed_surrogate", []byte(`"\uDC00\uD800"`)},
		{"high_surrogate_non_surrogate", []byte(`"\uD800\u0041"`)},
		{"short_unicode_escape", []byte(`"\u123"`)},
		{"invalid_utf8_string", []byte{'"', 0xff, '"'}},
		{"overlong_utf8", []byte{'"', 0xc0, 0xaf, '"'}},
		{"utf8_bom", []byte{0xef, 0xbb, 0xbf, '{', '}'}},
		{"empty_object", []byte(`{}`)},
		{"empty_array", []byte(`[]`)},
		{"nested_ok", []byte(` { "a" : [ 1 , 2 , { "k" : "v" } ] } `)},
		{"dup_key", []byte(`{"a":1,"a":2}`)},
		{"dup_key_unicode", []byte(`{"a":1,"\u0061":2}`)},
		{"dup_key_nested", []byte(`{"x":{"k":true,"\u006b":false}}`)},
		{"same_key_sibling_objs", []byte(`[{"a":1},{"a":2}]`)},
		{"trailing_comma_obj", []byte(`{"a":1,}`)},
		{"trailing_comma_arr", []byte(`[1,2,]`)},
		{"single_quoted", []byte(`'abc'`)},
		{"unquoted_key", []byte(`{a:1}`)},
		{"line_comment", []byte("{// c\n}")},
		{"block_comment", []byte(`{/* c */}`)},
		{"trailing_token", []byte(`{} {}`)},
		{"trailing_number", []byte(`true 1`)},
		{"empty_input", []byte(``)},
		{"whitespace_only", []byte(" \t\r\n ")},
		{"form_feed_ws", []byte("\f{}")},
		{"nbsp_ws", []byte("\u00a0{}")},
		{"depth_512_ok", []byte(strings.Repeat("[", 512) + strings.Repeat("]", 512))},
	}

	for _, tc := range corpus {
		t.Run(tc.name, func(t *testing.T) {
			_, rtErr := rt.ParseStrictJSON(tc.data)
			stdErr := parseWithJsontext(tc.data)
			if (rtErr == nil) != (stdErr == nil) {
				t.Fatalf("divergence on %q:\n  rt.ParseStrictJSON err = %v\n  jsontext           err = %v", tc.data, rtErr, stdErr)
			}
		})
	}

	// Intentional documented divergence: rt.ParseStrictJSON enforces a tighter
	// maxJSONDepth (512) than jsontext's default depth budget (1000).
	t.Run("intentional_depth_513_rejection", func(t *testing.T) {
		deep := []byte(strings.Repeat("[", 513) + strings.Repeat("]", 513))
		if _, err := rt.ParseStrictJSON(deep); err == nil {
			t.Fatalf("expected rt.ParseStrictJSON to reject depth 513")
		}
		if err := parseWithJsontext(deep); err != nil {
			t.Fatalf("expected jsontext to accept depth 513 under Go 1.27 default limit, got %v", err)
		}
	})
}
