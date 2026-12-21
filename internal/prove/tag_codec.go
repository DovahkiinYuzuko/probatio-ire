package prove

import (
	"encoding/binary"
	"math/bits"
	"probatio-ire/internal/checker"
	"strings"
)

type tagCodec struct {
	names    []string       // sorted unique base tag names indexed 0..N-1
	index    map[string]int // base tag name -> bit index
	numWords int            // (N + 63) / 64
}

func newTagCodec(baseNames []string) *tagCodec {
	names := uniqueSorted(baseNames)
	idx := make(map[string]int, len(names))
	for i, name := range names {
		idx[name] = i
	}
	return &tagCodec{
		names:    names,
		index:    idx,
		numWords: (len(names) + 63) / 64,
	}
}

func (c *tagCodec) setTag(words []uint64, base string) bool {
	idx, ok := c.index[base]
	if !ok {
		return false
	}
	words[idx/64] |= uint64(1) << uint(idx%64)
	return true
}

func (c *tagCodec) clearTag(words []uint64, base string) {
	if idx, ok := c.index[base]; ok {
		words[idx/64] &^= uint64(1) << uint(idx%64)
	}
}

func (c *tagCodec) hasTag(words []uint64, base string) bool {
	idx, ok := c.index[base]
	if !ok {
		return false
	}
	return (words[idx/64] & (uint64(1) << uint(idx%64))) != 0
}

func (c *tagCodec) encodeWordsInto(words []uint64, buf []byte) {
	for i := 0; i < c.numWords; i++ {
		binary.LittleEndian.PutUint64(buf[i*8:], words[i])
	}
}

func (c *tagCodec) encodeWords(words []uint64) string {
	if c.numWords == 0 {
		return ""
	}
	buf := make([]byte, c.numWords*8)
	c.encodeWordsInto(words, buf)
	return string(buf)
}

func (c *tagCodec) encodeBaseTags(tags []string) (string, bool) {
	words := make([]uint64, c.numWords)
	for _, raw := range tags {
		if !c.setTag(words, checker.TagBaseName(raw)) {
			return "", false
		}
	}
	return c.encodeWords(words), true
}

func (c *tagCodec) decodeWords(key string, dst []uint64) []uint64 {
	if cap(dst) < c.numWords {
		dst = make([]uint64, c.numWords)
	} else {
		dst = dst[:c.numWords]
	}
	var tmp [8]byte
	for i := 0; i < c.numWords; i++ {
		copy(tmp[:], key[i*8:(i+1)*8])
		dst[i] = binary.LittleEndian.Uint64(tmp[:])
	}
	return dst
}

func (c *tagCodec) formatKey(key string) string {
	if c.numWords == 0 {
		return ""
	}
	words := c.decodeWords(key, nil)
	var parts []string
	for wi, w := range words {
		for w != 0 {
			bit := bits.TrailingZeros64(w)
			idx := wi*64 + bit
			if idx < len(c.names) {
				parts = append(parts, c.names[idx])
			}
			w &= w - 1
		}
	}
	return strings.Join(parts, ",")
}

func maskSubset(sup, sub []uint64) bool {
	for i := range sub {
		if (sup[i] & sub[i]) != sub[i] {
			return false
		}
	}
	return true
}

func maskIntersects(a, b []uint64) bool {
	for i := range a {
		if (a[i] & b[i]) != 0 {
			return true
		}
	}
	return false
}
