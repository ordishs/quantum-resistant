const hexTable = Array.from({ length: 256 }, (_, i) => i.toString(16).padStart(2, '0'));

function toHex(b) {
  let s = '';

  for (let i = 0; i < b.length; i++) {
    s += hexTable[b[i]];
  }

  return s;
}

function fromHex(h) {
  if (h.length % 2) {
    throw new Error('odd hex length');
  }

  const out = new Uint8Array(h.length / 2);

  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(h.substr(i * 2, 2), 16);
  }

  return out;
}

function concat(...parts) {
  let n = 0;

  for (const p of parts) {
    n += p.length;
  }

  const out = new Uint8Array(n);
  let o = 0;

  for (const p of parts) {
    out.set(p, o);
    o += p.length;
  }

  return out;
}

function bytesEqual(a, b) {
  if (a.length !== b.length) {
    return false;
  }

  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) {
      return false;
    }
  }

  return true;
}

function utf8(s) {
  return new TextEncoder().encode(s);
}

function be4(v) {
  return new Uint8Array([(v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255]);
}

function bigToBytes(v, len) {
  const out = new Uint8Array(len);
  let x = BigInt(v);

  for (let i = len - 1; i >= 0; i--) {
    out[i] = Number(x & 0xffn);
    x >>= 8n;
  }

  return out;
}

function bytesToBig(b) {
  let x = 0n;

  for (let i = 0; i < b.length; i++) {
    x = (x << 8n) | BigInt(b[i]);
  }

  return x;
}

const K256 = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);

const IV256 = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);

const W256 = new Uint32Array(64);

function compress256(s, blk, o) {
  const w = W256;

  for (let i = 0; i < 16; i++) {
    const j = o + i * 4;
    w[i] = (blk[j] << 24) | (blk[j + 1] << 16) | (blk[j + 2] << 8) | blk[j + 3];
  }

  for (let i = 16; i < 64; i++) {
    const x = w[i - 15];
    const y = w[i - 2];
    const s0 = ((x >>> 7) | (x << 25)) ^ ((x >>> 18) | (x << 14)) ^ (x >>> 3);
    const s1 = ((y >>> 17) | (y << 15)) ^ ((y >>> 19) | (y << 13)) ^ (y >>> 10);
    w[i] = (w[i - 16] + s0 + w[i - 7] + s1) | 0;
  }

  let a = s[0];
  let b = s[1];
  let c = s[2];
  let d = s[3];
  let e = s[4];
  let f = s[5];
  let g = s[6];
  let h = s[7];

  for (let i = 0; i < 64; i++) {
    const S1 = ((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7));
    const ch = (e & f) ^ (~e & g);
    const t1 = (h + S1 + ch + K256[i] + w[i]) | 0;
    const S0 = ((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10));
    const maj = (a & b) ^ (a & c) ^ (b & c);
    const t2 = (S0 + maj) | 0;

    h = g;
    g = f;
    f = e;
    e = (d + t1) | 0;
    d = c;
    c = b;
    b = a;
    a = (t1 + t2) | 0;
  }

  s[0] = (s[0] + a) | 0;
  s[1] = (s[1] + b) | 0;
  s[2] = (s[2] + c) | 0;
  s[3] = (s[3] + d) | 0;
  s[4] = (s[4] + e) | 0;
  s[5] = (s[5] + f) | 0;
  s[6] = (s[6] + g) | 0;
  s[7] = (s[7] + h) | 0;
}

function sha256From(state, prefixBytes, data) {
  const s = Uint32Array.from(state);
  const len = data.length;
  let off = 0;

  for (; off + 64 <= len; off += 64) {
    compress256(s, data, off);
  }

  const rem = len - off;
  const tl = rem < 56 ? 64 : 128;
  const tail = new Uint8Array(tl);

  for (let i = 0; i < rem; i++) {
    tail[i] = data[off + i];
  }

  tail[rem] = 0x80;

  const bits = (prefixBytes + len) * 8;
  const hi = Math.floor(bits / 0x100000000);
  const lo = bits >>> 0;

  tail[tl - 8] = (hi >>> 24) & 255;
  tail[tl - 7] = (hi >>> 16) & 255;
  tail[tl - 6] = (hi >>> 8) & 255;
  tail[tl - 5] = hi & 255;
  tail[tl - 4] = (lo >>> 24) & 255;
  tail[tl - 3] = (lo >>> 16) & 255;
  tail[tl - 2] = (lo >>> 8) & 255;
  tail[tl - 1] = lo & 255;

  compress256(s, tail, 0);

  if (tl === 128) {
    compress256(s, tail, 64);
  }

  const out = new Uint8Array(32);

  for (let i = 0; i < 8; i++) {
    out[i * 4] = (s[i] >>> 24) & 255;
    out[i * 4 + 1] = (s[i] >>> 16) & 255;
    out[i * 4 + 2] = (s[i] >>> 8) & 255;
    out[i * 4 + 3] = s[i] & 255;
  }

  return out;
}

function sha256(data) {
  return sha256From(IV256, 0, data);
}

function sha256d(data) {
  return sha256(sha256(data));
}

function sha256Midstate(prefix64) {
  if (prefix64.length !== 64) {
    throw new Error('prefix must be one block');
  }

  const s = Uint32Array.from(IV256);
  compress256(s, prefix64, 0);

  return s;
}

function hmacSha256(key, data) {
  let k = key;

  if (k.length > 64) {
    k = sha256(k);
  }

  const ipad = new Uint8Array(64).fill(0x36);
  const opad = new Uint8Array(64).fill(0x5c);

  for (let i = 0; i < k.length; i++) {
    ipad[i] ^= k[i];
    opad[i] ^= k[i];
  }

  return sha256(concat(opad, sha256(concat(ipad, data))));
}

const RMD_R1 = [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
];

const RMD_R2 = [
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
];

const RMD_S1 = [
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
];

const RMD_S2 = [
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
];

const RMD_K1 = [0x00000000, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e];
const RMD_K2 = [0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0x00000000];

function rol(x, n) {
  return (x << n) | (x >>> (32 - n));
}

function rmdF(j, x, y, z) {
  switch (j >> 4) {
    case 0:
      return x ^ y ^ z;
    case 1:
      return (x & y) | (~x & z);
    case 2:
      return (x | ~y) ^ z;
    case 3:
      return (x & z) | (y & ~z);
    default:
      return x ^ (y | ~z);
  }
}

function ripemd160(data) {
  const len = data.length;
  const total = ((len + 9 + 63) >> 6) << 6;
  const buf = new Uint8Array(total);

  buf.set(data, 0);
  buf[len] = 0x80;

  const bits = len * 8;

  for (let i = 0; i < 8; i++) {
    buf[total - 8 + i] = i < 4 ? (bits >>> (8 * i)) & 255 : Math.floor(bits / 0x100000000) >>> (8 * (i - 4)) & 255;
  }

  let h0 = 0x67452301;
  let h1 = 0xefcdab89 | 0;
  let h2 = 0x98badcfe | 0;
  let h3 = 0x10325476;
  let h4 = 0xc3d2e1f0 | 0;

  const X = new Int32Array(16);

  for (let blk = 0; blk < total; blk += 64) {
    for (let i = 0; i < 16; i++) {
      const j = blk + i * 4;
      X[i] = buf[j] | (buf[j + 1] << 8) | (buf[j + 2] << 16) | (buf[j + 3] << 24);
    }

    let a1 = h0;
    let b1 = h1;
    let c1 = h2;
    let d1 = h3;
    let e1 = h4;
    let a2 = h0;
    let b2 = h1;
    let c2 = h2;
    let d2 = h3;
    let e2 = h4;

    for (let j = 0; j < 80; j++) {
      let t = (rol((a1 + rmdF(j, b1, c1, d1) + X[RMD_R1[j]] + RMD_K1[j >> 4]) | 0, RMD_S1[j]) + e1) | 0;
      a1 = e1;
      e1 = d1;
      d1 = rol(c1, 10);
      c1 = b1;
      b1 = t;

      t = (rol((a2 + rmdF(79 - j, b2, c2, d2) + X[RMD_R2[j]] + RMD_K2[j >> 4]) | 0, RMD_S2[j]) + e2) | 0;
      a2 = e2;
      e2 = d2;
      d2 = rol(c2, 10);
      c2 = b2;
      b2 = t;
    }

    const t = (h1 + c1 + d2) | 0;
    h1 = (h2 + d1 + e2) | 0;
    h2 = (h3 + e1 + a2) | 0;
    h3 = (h4 + a1 + b2) | 0;
    h4 = (h0 + b1 + c2) | 0;
    h0 = t;
  }

  const out = new Uint8Array(20);

  [h0, h1, h2, h3, h4].forEach((h, i) => {
    out[i * 4] = h & 255;
    out[i * 4 + 1] = (h >>> 8) & 255;
    out[i * 4 + 2] = (h >>> 16) & 255;
    out[i * 4 + 3] = (h >>> 24) & 255;
  });

  return out;
}

function hash160(data) {
  return ripemd160(sha256(data));
}
