package qsv

import (
	"bytes"
	"testing"

	"github.com/bsv-blockchain/go-sdk/script"
	"github.com/stretchr/testify/require"
)

func TestFailureReasons(t *testing.T) {
	c := newSpendCase(t, SHA2_128s, testSeed, 0)

	honest := c.newSpend(destHash, 9000)
	c.signHybrid(t, honest)
	honestUnlock := *honest.Inputs[0].UnlockingScript

	steal := c.newSpend(bytes.Repeat([]byte{0xee}, 20), 9000)
	forged := ecdsaSign(t, c.keys.EcdsaPriv, steal)
	reused := script.Script(HybridUnlock(c.p, extractSlhSig(t, c.p, honestUnlock), forged, c.keys.EcdsaPub))
	steal.Inputs[0].UnlockingScript = &reused

	require.ErrorContains(t, verifyTx(steal, c.prevOut), "false stack entry at end of script execution")

	tampered := c.newSpend(destHash, 9000)
	c.signHybrid(t, tampered)
	tampered.Outputs[0].Satoshis = 9500

	require.ErrorContains(t, verifyTx(tampered, c.prevOut), "signature not empty on failed checksig")
}
