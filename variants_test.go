package qsv

import (
	"bytes"
	"crypto/rand"
	"fmt"
	"testing"
	"time"

	"github.com/cloudflare/circl/sign/slhdsa"
	"github.com/stretchr/testify/require"
)

func seeds(p Params) (skSeed, skPrf, pkSeed []byte) {
	fill := func(b byte) []byte { return bytes.Repeat([]byte{b}, p.N) }

	return fill(0x11), fill(0x22), fill(0x33)
}

func TestSignerMatchesCircl(t *testing.T) {
	for _, p := range []Params{SHA2_128s, SHA2_128f} {
		skSeed := make([]byte, p.N)
		skPrf := make([]byte, p.N)
		pkSeed := make([]byte, p.N)

		_, _ = rand.Read(skSeed)
		_, _ = rand.Read(skPrf)
		_, _ = rand.Read(pkSeed)

		pub, priv, err := slhdsa.GenerateKey(bytes.NewReader(concatBytes(skSeed, skPrf, pkSeed)), circlID(p))
		require.NoError(t, err)

		raw, err := pub.MarshalBinary()
		require.NoError(t, err)

		mine := NewSlhKey(p, skSeed, skPrf, pkSeed)
		require.Equal(t, raw[p.N:], mine.PkRoot, p.Name)

		msg := make([]byte, 32)
		_, _ = rand.Read(msg)

		want, err := slhdsa.SignDeterministic(&priv, slhdsa.NewMessage(msg), nil)
		require.NoError(t, err)
		require.Equal(t, want, mine.Sign(msg), p.Name)
	}
}

type variant struct {
	label string
	p     Params
}

func variants() []variant {
	return []variant{
		{"A  standard 128s", SHA2_128s},
		{"B  2 layers x 8 (h=16)", NewParams("v-b", 8, 2, 12, 14)},
		{"C  1 layer x 12", NewParams("v-c", 12, 1, 12, 14)},
		{"D  1 layer x 12, FORS a=11 k=14", NewParams("v-d", 12, 1, 11, 14)},
		{"E  1 layer x 12, FORS a=10 k=16", NewParams("v-e", 12, 1, 10, 16)},
		{"F  1 layer x 10, FORS a=10 k=16", NewParams("v-f", 10, 1, 10, 16)},
		{"G  2 layers x 6 (h=12), FORS a=10 k=16", NewParams("v-g", 6, 2, 10, 16)},
		{"H  1 layer x 16", NewParams("v-h", 16, 1, 12, 14)},
		{"I  1 layer x 12, FORS a=8 k=16", NewParams("v-i", 12, 1, 8, 16)},
	}
}

func TestVariantsSizes(t *testing.T) {
	var msg = bytes.Repeat([]byte{0x5a}, 32)

	t.Logf("%-42s %9s %9s %8s %9s %8s %8s", "variant", "lock", "unlock", "sig", "verify", "keygen", "sign")

	for _, v := range variants() {
		p := v.p
		skSeed, skPrf, pkSeed := seeds(p)

		t0 := time.Now()
		key := NewSlhKey(p, skSeed, skPrf, pkSeed)
		keygen := time.Since(t0)

		t0 = time.Now()
		sig := key.Sign(msg)
		sign := time.Since(t0)

		require.Equal(t, p.SigSize(), len(sig), v.label)

		lock := GenerateLock(p, pkSeed, key.PkRoot)
		unlock := BuildUnlock(p, sig, msg)

		t0 = time.Now()
		require.NoError(t, runStrict(lock, unlock), v.label)
		verify := time.Since(t0)

		require.Error(t, runStrict(lock, BuildUnlock(p, sig, bytes.Repeat([]byte{0x5b}, 32))), v.label+" wrong message")

		step := len(sig)/40 + 1

		for pos := 0; pos < len(sig); pos += step {
			bad := append([]byte{}, sig...)
			bad[pos] ^= 0x01
			require.Error(t, runStrict(lock, BuildUnlock(p, bad, msg)), fmt.Sprintf("%s flip at %d", v.label, pos))
		}

		bad := append([]byte{}, sig...)
		bad[len(bad)-1] ^= 0x80
		require.Error(t, runStrict(lock, BuildUnlock(p, bad, msg)), v.label+" last byte flip")

		est := p.H - 8 + p.K*(p.A-1)

		t.Logf("%-42s %9d %9d %8d %9s %8s %8s  est %d bits", v.label, len(lock), len(unlock), len(sig),
			verify.Round(time.Millisecond), keygen.Round(time.Millisecond), sign.Round(time.Millisecond), est)
	}
}

func TestVariantsManyMessages(t *testing.T) {
	for _, v := range variants()[1:] {
		p := v.p
		skSeed, skPrf, pkSeed := seeds(p)
		key := NewSlhKey(p, skSeed, skPrf, pkSeed)
		lock := GenerateLock(p, pkSeed, key.PkRoot)

		for i := 0; i < 8; i++ {
			msg := make([]byte, 32)
			_, _ = rand.Read(msg)

			require.NoError(t, runStrict(lock, BuildUnlock(p, key.Sign(msg), msg)), fmt.Sprintf("%s msg %d", v.label, i))
		}
	}
}
