package qsv

import (
	"bytes"
	"compress/gzip"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

type hexb []byte

func (h *hexb) UnmarshalJSON(b []byte) error {
	var s string

	if err := json.Unmarshal(b, &s); err != nil {
		return err
	}

	v, err := hex.DecodeString(s)
	*h = v

	return err
}

func acvpDir(t testing.TB) string {
	out, err := exec.Command("go", "list", "-m", "-f", "{{.Dir}}", "github.com/cloudflare/circl").Output()
	if err != nil {
		t.Skipf("circl module not found: %v", err)
	}

	dir := filepath.Join(strings.TrimSpace(string(out)), "sign", "slhdsa", "testdata")

	if _, err := os.Stat(dir); err != nil {
		t.Skipf("ACVP vectors not found: %v", err)
	}

	return dir
}

func readACVP(t testing.TB, name string, v any) {
	f, err := os.Open(filepath.Join(acvpDir(t), name))
	require.NoError(t, err)

	defer f.Close()

	zr, err := gzip.NewReader(f)
	require.NoError(t, err)
	require.NoError(t, json.NewDecoder(zr).Decode(v))
}

func paramsByName(name string) (Params, bool) {
	for _, p := range []Params{SHA2_128s, SHA2_128f} {
		if p.Name == name {
			return p, true
		}
	}

	return Params{}, false
}

func acvpUsable(sigInterface, preHash string) bool {
	return sigInterface == "internal" || (sigInterface == "external" && preHash == "pure")
}

func acvpMessage(sigInterface string, msg []byte) []byte {
	if sigInterface == "internal" {
		return msg
	}

	return append([]byte{0, 0}, msg...)
}

func TestACVPKeyGen(t *testing.T) {
	var in struct {
		TestGroups []struct {
			ParameterSet string `json:"parameterSet"`
			Tests        []struct {
				SkSeed hexb `json:"skSeed"`
				SkPrf  hexb `json:"skPrf"`
				PkSeed hexb `json:"pkSeed"`
				TcID   int  `json:"tcId"`
			} `json:"tests"`
		} `json:"testGroups"`
	}

	var out struct {
		TestGroups []struct {
			Tests []struct {
				Pk   hexb `json:"pk"`
				TcID int  `json:"tcId"`
			} `json:"tests"`
		} `json:"testGroups"`
	}

	readACVP(t, "keyGen_prompt.json.gz", &in)
	readACVP(t, "keyGen_results.json.gz", &out)

	checked := 0

	for gi, g := range in.TestGroups {
		p, ok := paramsByName(g.ParameterSet)
		if !ok {
			continue
		}

		for ti, tc := range g.Tests {
			want := out.TestGroups[gi].Tests[ti]
			require.Equal(t, want.TcID, tc.TcID)

			k := NewSlhKey(p, tc.SkSeed, tc.SkPrf, tc.PkSeed)
			require.Equal(t, []byte(want.Pk), concatBytes(tc.PkSeed, k.PkRoot), "%s tc %d", p.Name, tc.TcID)

			checked++
		}
	}

	require.Greater(t, checked, 0)
	t.Logf("keyGen vectors matched: %d", checked)
}

func TestACVPSigGen(t *testing.T) {
	var in struct {
		TestGroups []struct {
			ParameterSet  string `json:"parameterSet"`
			Deterministic bool   `json:"deterministic"`
			SigInterface  string `json:"signatureInterface"`
			PreHash       string `json:"preHash"`
			Tests         []struct {
				Sk      hexb `json:"sk"`
				Msg     hexb `json:"message"`
				Ctx     hexb `json:"context"`
				AddRand hexb `json:"additionalRandomness"`
				TcID    int  `json:"tcId"`
			} `json:"tests"`
		} `json:"testGroups"`
	}

	var out struct {
		TestGroups []struct {
			Tests []struct {
				Signature hexb `json:"signature"`
				TcID      int  `json:"tcId"`
			} `json:"tests"`
		} `json:"testGroups"`
	}

	readACVP(t, "sigGen_prompt.json.gz", &in)
	readACVP(t, "sigGen_results.json.gz", &out)

	checked := 0

	for gi, g := range in.TestGroups {
		p, ok := paramsByName(g.ParameterSet)
		if !ok || !acvpUsable(g.SigInterface, g.PreHash) {
			continue
		}

		for ti, tc := range g.Tests {
			if len(tc.Ctx) != 0 {
				continue
			}

			want := out.TestGroups[gi].Tests[ti]
			require.Equal(t, want.TcID, tc.TcID)

			n := p.N
			k := NewSlhKey(p, tc.Sk[:n], tc.Sk[n:2*n], tc.Sk[2*n:3*n])
			require.Equal(t, []byte(tc.Sk[3*n:]), k.PkRoot, "%s tc %d root", p.Name, tc.TcID)

			optRand := []byte(tc.AddRand)
			if g.Deterministic {
				optRand = k.PkSeed
			}

			require.True(t, bytes.Equal(want.Signature, k.SignInternal(acvpMessage(g.SigInterface, tc.Msg), optRand)), "%s %s tc %d signature", p.Name, g.SigInterface, tc.TcID)

			checked++
		}
	}

	require.Greater(t, checked, 0)
	t.Logf("sigGen vectors matched: %d", checked)
}

func TestACVPSigVerScript(t *testing.T) {
	var in struct {
		TestGroups []struct {
			ParameterSet string `json:"parameterSet"`
			SigInterface string `json:"signatureInterface"`
			PreHash      string `json:"preHash"`
			Tests        []struct {
				Pk   hexb `json:"pk"`
				Msg  hexb `json:"message"`
				Sig  hexb `json:"signature"`
				Ctx  hexb `json:"context"`
				TcID int  `json:"tcId"`
			} `json:"tests"`
		} `json:"testGroups"`
	}

	var out struct {
		TestGroups []struct {
			Tests []struct {
				TcID       int  `json:"tcId"`
				TestPassed bool `json:"testPassed"`
			} `json:"tests"`
		} `json:"testGroups"`
	}

	readACVP(t, "verify_prompt.json.gz", &in)
	readACVP(t, "verify_results.json.gz", &out)

	accepted, rejected, badLen := 0, 0, 0

	for gi, g := range in.TestGroups {
		p, ok := paramsByName(g.ParameterSet)
		if !ok || !acvpUsable(g.SigInterface, g.PreHash) {
			continue
		}

		for ti, tc := range g.Tests {
			if len(tc.Ctx) != 0 {
				continue
			}

			want := out.TestGroups[gi].Tests[ti]
			require.Equal(t, want.TcID, tc.TcID)

			if len(tc.Sig) != p.SigSize() || len(tc.Pk) != 2*p.N {
				require.False(t, want.TestPassed, "tc %d wrong length must fail", tc.TcID)

				badLen++

				continue
			}

			gn := &gen{p: p, pkSeed: tc.Pk[:p.N], pkRoot: tc.Pk[p.N:], rawMsg: true}
			lock := gn.lock(-1)
			err := runScripts(lock, BuildUnlock(p, tc.Sig, acvpMessage(g.SigInterface, tc.Msg)))

			if want.TestPassed {
				require.NoError(t, err, "tc %d NIST says valid", tc.TcID)

				accepted++
			} else {
				require.Error(t, err, "tc %d NIST says invalid", tc.TcID)

				rejected++
			}
		}
	}

	require.Greater(t, accepted, 0)
	require.Greater(t, rejected, 0)
	t.Logf("script agrees with NIST: %d accepted, %d rejected, %d wrong-length rejected", accepted, rejected, badLen)
}
