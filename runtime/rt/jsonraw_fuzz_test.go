package rt_test

import (
	"bytes"
	"strings"
	"testing"
	"unicode/utf8"

	"probatio-ire/runtime/rt"
)

func FuzzParseStrictJSON(f *testing.F) {
	seeds := [][]byte{
		[]byte(`null`),
		[]byte(`true`),
		[]byte(`false`),
		[]byte(`0`),
		[]byte(`-0`),
		[]byte(`-1`),
		[]byte(`9223372036854775807`),
		[]byte(`-9223372036854775808`),
		[]byte(`1.23e-4`),
		[]byte(`01`),
		[]byte(`.5`),
		[]byte(`1.`),
		[]byte(`""`),
		[]byte(`"hello\nworld\t\"\\"`),
		[]byte(`"\u3042\uD83D\uDE00"`),
		[]byte(`"\uD800"`),
		[]byte(`"\uDC00"`),
		[]byte(`{"a":1,"b":[true,false,null]}`),
		[]byte(`{"a":1,"a":2}`),
		[]byte(`{"a":1,"\u0061":2}`),
		[]byte(`{"a":1,}`),
		[]byte(`[1,2,3] trailing`),
		[]byte{},
		[]byte{0xff, 0xfe},
		[]byte(`"` + string([]byte{0x80}) + `"`),
		[]byte(strings.Repeat("[", 32) + strings.Repeat("]", 32)),
		[]byte(strings.Repeat("[", 513) + strings.Repeat("]", 513)),
	}
	for _, s := range seeds {
		f.Add(s)
	}
	f.Fuzz(func(t *testing.T, data []byte) {
		node, err := rt.ParseStrictJSON(data)
		if err != nil {
			return
		}
		if !utf8.Valid(data) {
			t.Fatalf("ParseStrictJSON accepted invalid UTF-8: %x", data)
		}
		raw := node.Bytes()
		if !bytes.Equal(raw, bytes.Trim(data, " \t\r\n")) {
			t.Fatalf("verbatim Bytes() mismatch:\n got: %q\nwant: %q", raw, bytes.Trim(data, " \t\r\n"))
		}
		if _, err2 := rt.ParseStrictJSON(raw); err2 != nil {
			t.Fatalf("re-parse of accepted Bytes() %q failed: %v", raw, err2)
		}
		pretty := node.FormatPretty()
		if _, err3 := rt.ParseStrictJSON(pretty); err3 != nil {
			t.Fatalf("re-parse of FormatPretty() %q failed: %v", pretty, err3)
		}
	})
}
