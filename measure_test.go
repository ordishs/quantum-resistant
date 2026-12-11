package qsv

import (
	"crypto/rand"
	"fmt"
	"sort"
	"testing"
	"time"

	"github.com/bsv-blockchain/go-sdk/script"
	"github.com/bsv-blockchain/go-sdk/script/interpreter"
	"github.com/bsv-blockchain/go-sdk/script/interpreter/scriptflag"
	"github.com/stretchr/testify/require"
)

const strictFlags = scriptflag.Bip16 |
	scriptflag.VerifyCleanStack |
	scriptflag.VerifyMinimalData |
	scriptflag.VerifySigPushOnly |
	scriptflag.VerifyMinimalIf |
	scriptflag.VerifyStrictEncoding |
	scriptflag.VerifyNullFail

func runStrict(lock, unlock []byte) error {
	ls := script.Script(lock)
	us := script.Script(unlock)

	return interpreter.NewEngine().Execute(
		interpreter.WithScripts(&ls, &us),
		interpreter.WithAfterChronicle(),
		interpreter.WithFlags(strictFlags|scriptflag.UTXOAfterGenesis|scriptflag.EnableSighashForkID),
	)
}

func randMsg() []byte {
	m := make([]byte, 32)
	_, _ = rand.Read(m)

	return m
}

func fixedHashes(p Params) int {
	blocks := (p.M + 31) / 32

	return 1 + blocks + p.K*(1+p.A) + 1 + p.D*(1+p.HP)
}

func chainSteps(t testing.TB, f *fixture, unlock []byte) int {
	lo, hi := 0, p2chainMax(f.p)

	for lo < hi {
		mid := (lo + hi) / 2
		lock := GenerateLockCounting(f.p, f.pkSeed, f.pkRoot, mid)

		if runStrict(lock, unlock) == nil {
			hi = mid
		} else {
			lo = mid + 1
		}
	}

	exact := GenerateLockCounting(f.p, f.pkSeed, f.pkRoot, lo)
	require.NoError(t, runStrict(exact, unlock))

	if lo > 0 {
		below := GenerateLockCounting(f.p, f.pkSeed, f.pkRoot, lo-1)
		require.Error(t, runStrict(below, unlock))
	}

	return lo
}

func p2chainMax(p Params) int {
	return p.D * p.WotsLen() * (wotsW - 1)
}

func TestAcceptsValidSignatures(t *testing.T) {
	for _, p := range []Params{SHA2_128s, SHA2_128f} {
		t.Run(p.Name, func(t *testing.T) {
			for i := 0; i < 5; i++ {
				f := newFixture(t, p)
				msg := randMsg()
				sig := f.sign(t, msg)
				lock := GenerateLock(p, f.pkSeed, f.pkRoot)

				require.NoError(t, runStrict(lock, BuildUnlock(p, sig, msg)), "key %d", i)
			}
		})
	}
}

func TestRejectsInvalid(t *testing.T) {
	for _, p := range []Params{SHA2_128s, SHA2_128f} {
		t.Run(p.Name, func(t *testing.T) {
			f := newFixture(t, p)
			msg := randMsg()
			sig := f.sign(t, msg)
			lock := GenerateLock(p, f.pkSeed, f.pkRoot)

			require.NoError(t, runStrict(lock, BuildUnlock(p, sig, msg)))

			wrong := append([]byte{}, msg...)
			wrong[0] ^= 0x01
			require.Error(t, runStrict(lock, BuildUnlock(p, sig, wrong)), "wrong message")

			other := newFixture(t, p)
			otherLock := GenerateLock(p, other.pkSeed, other.pkRoot)
			require.Error(t, runStrict(otherLock, BuildUnlock(p, sig, msg)), "wrong public key")

			badSeed := GenerateLock(p, other.pkSeed, f.pkRoot)
			require.Error(t, runStrict(badSeed, BuildUnlock(p, sig, msg)), "wrong public seed")

			badRoot := GenerateLock(p, f.pkSeed, other.pkRoot)
			require.Error(t, runStrict(badRoot, BuildUnlock(p, sig, msg)), "wrong root")

			step := len(sig) / 100
			tested := 0

			for off := 0; off < len(sig); off += step {
				bad := append([]byte{}, sig...)
				bad[off] ^= 0x80
				require.Error(t, runStrict(lock, BuildUnlock(p, bad, msg)), "flip at byte %d of %d", off, len(sig))

				tested++
			}

			last := append([]byte{}, sig...)
			last[len(last)-1] ^= 0x01
			require.Error(t, runStrict(lock, BuildUnlock(p, last, msg)), "flip last byte")

			t.Logf("%s: %d bit-flip positions rejected, plus wrong message, key, seed and root", p.Name, tested+1)
		})
	}
}

func TestRejectsStackShape(t *testing.T) {
	p := SHA2_128s
	f := newFixture(t, p)
	msg := randMsg()
	sig := f.sign(t, msg)
	lock := GenerateLock(p, f.pkSeed, f.pkRoot)
	unlock := BuildUnlock(p, sig, msg)

	extra := append([]byte{0x01, 0x07}, unlock...)
	require.Error(t, runStrict(lock, extra), "extra stack item must fail cleanstack")

	require.Error(t, runStrict(lock, unlock[18:]), "missing item must fail")
}

func TestMeasure(t *testing.T) {
	for _, p := range []Params{SHA2_128s, SHA2_128f} {
		for sample := 0; sample < 3; sample++ {
			f := newFixture(t, p)
			msg := randMsg()
			sig := f.sign(t, msg)
			lock := GenerateLock(p, f.pkSeed, f.pkRoot)
			unlock := BuildUnlock(p, sig, msg)

			steps := chainSteps(t, f, unlock)

			const runs = 15

			times := make([]time.Duration, 0, runs)

			for i := 0; i < runs; i++ {
				start := time.Now()

				require.NoError(t, runStrict(lock, unlock))

				times = append(times, time.Since(start))
			}

			sort.Slice(times, func(i, j int) bool { return times[i] < times[j] })

			fmt.Printf("MEASURE %s sample %d: sig=%dB lock=%dB unlock=%dB sha256_calls=%d (fixed %d + chain %d) verify_median=%v min=%v max=%v\n",
				p.Name, sample, len(sig), len(lock), len(unlock), fixedHashes(p)+steps, fixedHashes(p), steps,
				times[len(times)/2], times[0], times[len(times)-1])
		}
	}
}
