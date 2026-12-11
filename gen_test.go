package qsv

import (
	"crypto/rand"
	"testing"

	"github.com/bsv-blockchain/go-sdk/script"
	"github.com/bsv-blockchain/go-sdk/script/interpreter"
	"github.com/cloudflare/circl/sign/slhdsa"
	"github.com/stretchr/testify/require"
)

type fixture struct {
	p      Params
	pub    slhdsa.PublicKey
	priv   slhdsa.PrivateKey
	pkSeed []byte
	pkRoot []byte
}

func newFixture(t testing.TB, p Params) *fixture {
	pub, priv, err := slhdsa.GenerateKey(rand.Reader, circlID(p))
	require.NoError(t, err)

	raw, err := pub.MarshalBinary()
	require.NoError(t, err)
	require.Equal(t, 2*p.N, len(raw))

	return &fixture{p: p, pub: pub, priv: priv, pkSeed: raw[:p.N], pkRoot: raw[p.N:]}
}

func (f *fixture) sign(t testing.TB, msg []byte) []byte {
	sig, err := slhdsa.SignDeterministic(&f.priv, slhdsa.NewMessage(msg), nil)
	require.NoError(t, err)
	require.Equal(t, f.p.SigSize(), len(sig))
	require.True(t, slhdsa.Verify(&f.pub, slhdsa.NewMessage(msg), sig, nil))

	return sig
}

func runScripts(lock, unlock []byte) error {
	ls := script.Script(lock)
	us := script.Script(unlock)

	return interpreter.NewEngine().Execute(
		interpreter.WithScripts(&ls, &us),
		interpreter.WithAfterChronicle(),
	)
}

func TestVerify128s(t *testing.T) {
	f := newFixture(t, SHA2_128s)
	msg := make([]byte, 32)
	_, _ = rand.Read(msg)

	sig := f.sign(t, msg)
	lock := GenerateLock(f.p, f.pkSeed, f.pkRoot)
	unlock := BuildUnlock(f.p, sig, msg)

	t.Logf("lock=%d bytes unlock=%d bytes", len(lock), len(unlock))
	require.NoError(t, runScripts(lock, unlock))
}
