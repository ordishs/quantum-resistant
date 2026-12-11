function labelMac(seed, name, index, counter) {
  return hmacSha256(seed, concat(utf8('qsv/' + name + '/'), be4(index), Uint8Array.of(counter)));
}

function deriveKeys(seed, index, onLeaf) {
  let ecdsaPriv = null;

  for (let c = 0; c < 256; c++) {
    const cand = labelMac(seed, 'ecdsa', index, c);
    const v = bytesToBig(cand);

    if (v > 0n && v < SECP_N) {
      ecdsaPriv = cand;

      break;
    }
  }

  if (!ecdsaPriv) {
    throw new Error('no valid ECDSA scalar');
  }

  const ecdsaPub = ecPublicKey(ecdsaPriv);
  const skSeed = labelMac(seed, 'slh/skseed', index, 0).slice(0, SLH.n);
  const skPrf = labelMac(seed, 'slh/skprf', index, 0).slice(0, SLH.n);
  const pkSeed = labelMac(seed, 'slh/pkseed', index, 0).slice(0, SLH.n);
  const slh = slhKeygen(skSeed, skPrf, pkSeed, onLeaf);

  return { ecdsaPriv, ecdsaPub, ecdsaHash160: hash160(ecdsaPub), skSeed, skPrf, pkSeed, pkRoot: slh.pkRoot };
}
