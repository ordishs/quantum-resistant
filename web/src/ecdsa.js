const SECP_P = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2fn;
const SECP_N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n;
const SECP_GX = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798n;
const SECP_GY = 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8n;

function modp(a, m) {
  const r = a % m;

  return r >= 0n ? r : r + m;
}

function modInv(a, m) {
  let [lo, hi] = [modp(a, m), m];
  let [x0, x1] = [1n, 0n];

  while (hi !== 0n) {
    const q = lo / hi;
    [lo, hi] = [hi, lo - q * hi];
    [x0, x1] = [x1, x0 - q * x1];
  }

  if (lo !== 1n) {
    throw new Error('not invertible');
  }

  return modp(x0, m);
}

function jacDouble(p) {
  if (p === null || p.y === 0n) {
    return null;
  }

  const A = (p.x * p.x) % SECP_P;
  const B = (p.y * p.y) % SECP_P;
  const C = (B * B) % SECP_P;
  const D = modp(2n * ((p.x + B) * (p.x + B) - A - C), SECP_P);
  const E = 3n * A;
  const F = (E * E) % SECP_P;
  const x3 = modp(F - 2n * D, SECP_P);
  const y3 = modp(E * (D - x3) - 8n * C, SECP_P);
  const z3 = (2n * p.y * p.z) % SECP_P;

  return { x: x3, y: y3, z: z3 };
}

function jacAdd(p, q) {
  if (p === null) {
    return q;
  }

  if (q === null) {
    return p;
  }

  const z1z1 = (p.z * p.z) % SECP_P;
  const z2z2 = (q.z * q.z) % SECP_P;
  const u1 = (p.x * z2z2) % SECP_P;
  const u2 = (q.x * z1z1) % SECP_P;
  const s1 = (p.y * q.z * z2z2) % SECP_P;
  const s2 = (q.y * p.z * z1z1) % SECP_P;

  if (u1 === u2) {
    return s1 === s2 ? jacDouble(p) : null;
  }

  const h = modp(u2 - u1, SECP_P);
  const r = modp(s2 - s1, SECP_P);
  const h2 = (h * h) % SECP_P;
  const h3 = (h2 * h) % SECP_P;
  const v = (u1 * h2) % SECP_P;
  const x3 = modp(r * r - h3 - 2n * v, SECP_P);
  const y3 = modp(r * (v - x3) - s1 * h3, SECP_P);
  const z3 = (h * p.z * q.z) % SECP_P;

  return { x: x3, y: y3, z: z3 };
}

function jacMul(k, p) {
  let acc = null;
  let add = p;
  let n = k;

  while (n > 0n) {
    if (n & 1n) {
      acc = jacAdd(acc, add);
    }

    add = jacDouble(add);
    n >>= 1n;
  }

  return acc;
}

function toAffine(p) {
  if (p === null) {
    return null;
  }

  const zi = modInv(p.z, SECP_P);
  const zi2 = (zi * zi) % SECP_P;

  return { x: (p.x * zi2) % SECP_P, y: (p.y * zi2 * zi) % SECP_P };
}

const GEN = { x: SECP_GX, y: SECP_GY, z: 1n };

function ecPublicKey(priv32) {
  const d = bytesToBig(priv32);

  if (d <= 0n || d >= SECP_N) {
    throw new Error('invalid private key');
  }

  const pt = toAffine(jacMul(d, GEN));

  return concat(new Uint8Array([pt.y & 1n ? 3 : 2]), bigToBytes(pt.x, 32));
}

function ecParsePublicKey(b) {
  if (b.length === 33 && (b[0] === 2 || b[0] === 3)) {
    const x = bytesToBig(b.subarray(1));

    if (x >= SECP_P) {
      return null;
    }

    const rhs = modp(x * x * x + 7n, SECP_P);
    let y = 1n;
    let base = rhs;
    let e = (SECP_P + 1n) / 4n;

    while (e > 0n) {
      if (e & 1n) {
        y = (y * base) % SECP_P;
      }

      base = (base * base) % SECP_P;
      e >>= 1n;
    }

    if ((y * y) % SECP_P !== rhs) {
      return null;
    }

    if ((y & 1n) !== BigInt(b[0] & 1)) {
      y = SECP_P - y;
    }

    return { x, y, z: 1n };
  }

  if (b.length === 65 && b[0] === 4) {
    const x = bytesToBig(b.subarray(1, 33));
    const y = bytesToBig(b.subarray(33));

    if (modp(y * y, SECP_P) !== modp(x * x * x + 7n, SECP_P)) {
      return null;
    }

    return { x, y, z: 1n };
  }

  return null;
}

function derInt(v) {
  let b = bigToBytes(v, 32);
  let i = 0;

  while (i < b.length - 1 && b[i] === 0) {
    i++;
  }

  b = b.subarray(i);

  if (b[0] & 0x80) {
    b = concat(new Uint8Array([0]), b);
  }

  return concat(new Uint8Array([2, b.length]), b);
}

function derEncode(r, s) {
  const body = concat(derInt(r), derInt(s));

  return concat(new Uint8Array([0x30, body.length]), body);
}

function derDecode(b) {
  if (b.length < 8 || b[0] !== 0x30 || b[1] !== b.length - 2) {
    return null;
  }

  let o = 2;

  if (b[o] !== 2) {
    return null;
  }

  const rl = b[o + 1];
  const r = bytesToBig(b.subarray(o + 2, o + 2 + rl));
  o += 2 + rl;

  if (b[o] !== 2) {
    return null;
  }

  const sl = b[o + 1];
  const s = bytesToBig(b.subarray(o + 2, o + 2 + sl));

  if (o + 2 + sl !== b.length) {
    return null;
  }

  return { r, s };
}

function rfc6979(hash32, priv32) {
  const x = priv32;
  const h1 = bigToBytes(bytesToBig(hash32) % SECP_N, 32);
  let V = new Uint8Array(32).fill(1);
  let K = new Uint8Array(32);

  K = hmacSha256(K, concat(V, new Uint8Array([0]), x, h1));
  V = hmacSha256(K, V);
  K = hmacSha256(K, concat(V, new Uint8Array([1]), x, h1));
  V = hmacSha256(K, V);

  for (;;) {
    V = hmacSha256(K, V);

    const k = bytesToBig(V);

    if (k >= 1n && k < SECP_N) {
      return k;
    }

    K = hmacSha256(K, concat(V, new Uint8Array([0])));
    V = hmacSha256(K, V);
  }
}

function ecSign(hash32, priv32) {
  const d = bytesToBig(priv32);
  const z = bytesToBig(hash32);
  let k = rfc6979(hash32, priv32);
  const R = toAffine(jacMul(k, GEN));
  const r = R.x % SECP_N;
  let s = modp(modInv(k, SECP_N) * (z + r * d), SECP_N);

  if (s > SECP_N / 2n) {
    s = SECP_N - s;
  }

  k = 0n;

  return { r, s, der: derEncode(r, s) };
}

function ecVerify(hash32, derSig, pubKeyBytes) {
  const sig = derDecode(derSig);
  const Q = ecParsePublicKey(pubKeyBytes);

  if (!sig || !Q) {
    return false;
  }

  const { r, s } = sig;

  if (r <= 0n || r >= SECP_N || s <= 0n || s >= SECP_N) {
    return false;
  }

  const z = bytesToBig(hash32);
  const w = modInv(s, SECP_N);
  const u1 = modp(z * w, SECP_N);
  const u2 = modp(r * w, SECP_N);
  const pt = toAffine(jacAdd(jacMul(u1, GEN), jacMul(u2, Q)));

  return pt !== null && pt.x % SECP_N === r;
}
