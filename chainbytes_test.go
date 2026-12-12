package qsv

import (
	"bytes"
	"encoding/hex"
	"testing"

	"github.com/stretchr/testify/require"
)

const chainBlocksHex = "7800a163527901007e7c7ea8607f75687851a1635279517e7c7ea8607f75687852a1635279527e7c7ea8607f75687853a1635279537e7c7ea8607f75687854a1635279547e7c7ea8607f75687855a1635279557e7c7ea8607f75687856a1635279567e7c7ea8607f75687857a1635279577e7c7ea8607f75687858a1635279587e7c7ea8607f75687859a1635279597e7c7ea8607f7568785aa16352795a7e7c7ea8607f7568785ba16352795b7e7c7ea8607f7568785ca16352795c7e7c7ea8607f7568785da16352795d7e7c7ea8607f7568785ea16352795e7e7c7ea8607f7568"

func chainBlockBytes(p Params) []byte {
	g := &gen{p: p}
	g.chainBlocks()

	return g.e.code
}

func TestChainBlocksAreInEveryLock(t *testing.T) {
	d1 := NewParams("d1", 12, 1, 11, 14)
	d2 := NewParams("d2", 8, 2, 12, 14)

	for _, p := range []Params{SHA2_128s, d2, d1} {
		blocks := chainBlockBytes(p)
		require.Equal(t, chainBlocksHex, hex.EncodeToString(blocks), p.Name)

		pkSeed := bytes.Repeat([]byte{0x11}, p.N)
		pkRoot := bytes.Repeat([]byte{0x22}, p.N)
		lock := GenerateLock(p, pkSeed, pkRoot)

		require.Equal(t, p.WotsLen()*p.D, bytes.Count(lock, blocks), "%s: chain block sequence must appear once per WOTS chain", p.Name)
	}
}

func TestLeanModelledGadgetsAppearInLock(t *testing.T) {
	digitStep, _ := hex.DecodeString("517f7c01007e817660967c60977b")
	nibbles, _ := hex.DecodeString("76020001966097" + "7c76609660977c6097")
	condSwapTail, _ := hex.DecodeString("5297637c68")

	d1 := NewParams("d1", 12, 1, 11, 14)
	d2 := NewParams("d2", 8, 2, 12, 14)

	for _, p := range []Params{SHA2_128s, d2, d1} {
		lock := GenerateLock(p, bytes.Repeat([]byte{0x11}, p.N), bytes.Repeat([]byte{0x22}, p.N))

		require.Equal(t, p.N*p.D, bytes.Count(lock, digitStep), "%s digit step per message byte", p.Name)
		require.Equal(t, p.D, bytes.Count(lock, nibbles), "%s checksum nibbles per layer", p.Name)
		require.Equal(t, p.K*p.A+p.D*p.HP, bytes.Count(lock, condSwapTail), "%s left/right swaps: one per FORS and XMSS level", p.Name)
	}
}
