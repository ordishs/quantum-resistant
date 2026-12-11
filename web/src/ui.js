const $ = (id) => document.getElementById(id);
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
const short = (b, n) => {
  const h = toHex(b);

  return h.length > (n || 40) * 2 ? h.slice(0, (n || 40)) + '…' + h.slice(-16) : h;
};
const COLORS = { gate: '--c5', hmsg: '--c1', parse: '--c1', 'fors-setup': '--c2', fors: '--c2', 'fors-pk': '--c2', 'ht-setup': '--c3', 'ht-digits': '--c4', 'ht-chain': '--c4', 'ht-auth': '--c3', 'ht-next': '--c3', final: '--c6' };
const cssVar = (k) => 'var(' + (COLORS[k] || '--c7') + ')';
const kinds = () => [
  ['gate', 'ECDSA gate (checks the key and the transaction)'],
  ['hmsg', 'SLH-DSA: hash the message M'],
  ['fors', 'SLH-DSA: FORS (' + SLH.k + ' trees)'],
  ['ht-chain', 'SLH-DSA: WOTS+ hash chains (' + SLH.d + (SLH.d === 1 ? ' layer' : ' layers') + ' x ' + SLH.len + ')'],
  ['ht-auth', 'SLH-DSA: Merkle climb'],
  ['final', 'Compare with public root'],
];

const S = { seed: null, keys: null, lock: null, tx: null, prevTx: null, sigT: null, M: null, slh: null, unlock: null, run: null, dest: null };

function legend(items) {
  return '<div class="legend">' + items.map(([k, t]) => `<span><i style="background:${cssVar(k)}"></i>${esc(t)}</span>`).join('') + '</div>';
}

function barHtml(parts, total, onhoverId) {
  return '<div class="bar">' + parts.map((p, i) => `<div data-i="${i}" data-t="${esc(p.tip)}" style="flex:${Math.max(p.size, total / 600)} 0 0;background:${p.color}"></div>`).join('') + '</div><div class="tip" id="' + onhoverId + '">Hover a block.</div>';
}

function wireBar(root, id) {
  root.querySelectorAll('.bar>div').forEach((d) => {
    d.onmouseenter = () => {
      $(id).textContent = d.dataset.t;
    };
  });
}

function setSeed(hex) {
  S.seed = fromHex(hex);
}

function randomSeed() {
  const b = new Uint8Array(32);
  crypto.getRandomValues(b);

  return toHex(b);
}

function unlockStep(n) {
  for (let i = n; i <= 7; i++) {
    const el = $('s' + i);

    if (el) {
      el.classList.add('locked');
    }
  }

  if ($('s' + n)) {
    $('s' + n).classList.remove('locked');
  }
}

function resetFrom(n) {
  for (let i = n; i <= 7; i++) {
    const el = $('s' + i);

    if (el) {
      el.classList.add('locked');
    }
  }

  const clear = { 2: ['keysOut'], 3: ['lockOut'], 4: ['txOut'], 5: ['slhOut'], 6: ['unlockOut'], 7: ['runOut', 'attackOut'] };

  for (const k of Object.keys(clear)) {
    if (+k >= n) {
      clear[k].forEach((id) => {
        $(id).innerHTML = '';
      });
    }
  }
}

function reseed() {
  resetFrom(2);
  unlockStep(2);
}

function doKeys() {
  try {
    setSeed($('seedHex').value.trim());

    if (S.seed.length !== 32) {
      throw new Error('seed must be 32 bytes (64 hex characters)');
    }
  } catch (e) {
    $('keysOut').innerHTML = '<div class="res bad">' + esc(e.message) + '</div>';

    return;
  }

  const idx = parseInt($('index').value, 10) || 0;

  $('keysOut').innerHTML = `<p class="dim">Deriving the SLH-DSA public root (${2 ** SLH.hp} leaf keys)…</p>`;

  setTimeout(() => {
    const t = performance.now();
    S.keys = deriveKeys(S.seed, idx);
    S.index = idx;

    const k = S.keys;

    $('keysOut').innerHTML = `
<div class="grid">
<div class="branch"><h3 style="color:var(--c5)">Branch 1: ECDSA key</h3>
<div class="mono dim">HMAC-SHA256(seed, "qsv/ecdsa/" + index)</div>
<label>private key</label><code class="hex">${toHex(k.ecdsaPriv)}</code>
<label>public key (compressed)</label><code class="hex">${toHex(k.ecdsaPub)}</code>
<label>HASH160(public key) → goes into the lock</label><code class="hex">${toHex(k.ecdsaHash160)}</code></div>
<div class="branch"><h3 style="color:var(--c2)">Branch 2: SLH-DSA secrets</h3>
<div class="mono dim">HMAC-SHA256(seed, "qsv/slh/…" + index), first 16 bytes</div>
<label>SK.seed (secret)</label><code class="hex">${toHex(k.skSeed)}</code>
<label>SK.prf (secret)</label><code class="hex">${toHex(k.skPrf)}</code>
<label>PK.seed (public)</label><code class="hex">${toHex(k.pkSeed)}</code>
<label>PK.root (public, the root of the top Merkle tree; goes into the lock)</label><code class="hex">${toHex(k.pkRoot)}</code></div>
</div>
<p class="dim">The two branches are independent. If ECDSA is broken, the attacker learns branch 1 only. Branch 2 stays hidden behind HMAC-SHA256. The public root took ${Math.round(performance.now() - t)} ms: it hashes all ${2 ** SLH.hp} bottom leaves of the top tree.</p>`;

    resetFrom(3);
    unlockStep(3);
  }, 30);
}

function doLock() {
  const k = S.keys;
  S.lock = buildHybridLock(k.ecdsaHash160, k.pkSeed, k.pkRoot);

  const total = S.lock.code.length;
  const parts = S.lock.marks.map((m) => ({ size: m.end - m.start, color: cssVar(m.kind), tip: `${m.label}: ${m.end - m.start} bytes` }));
  const byKind = {};

  for (const m of S.lock.marks) {
    byKind[m.kind] = (byKind[m.kind] || 0) + (m.end - m.start);
  }

  const groups = [
    ['ECDSA gate', ['gate']],
    ['Hash message + split digest', ['hmsg', 'parse']],
    ['FORS (' + SLH.k + ' trees)', ['fors-setup', 'fors', 'fors-pk']],
    ['WOTS+ chains', ['ht-chain', 'ht-digits']],
    ['Merkle climbs + addresses', ['ht-setup', 'ht-auth', 'ht-next']],
    ['Final root compare', ['final']],
  ];

  const rows = groups.map(([n, ks]) => {
    const sz = ks.reduce((a, c) => a + (byKind[c] || 0), 0);

    return `<tr><td>${n}</td><td class="r">${sz.toLocaleString()}</td><td class="r">${((sz / total) * 100).toFixed(1)}%</td></tr>`;
  }).join('');

  const ops = parseScript(S.lock.code.subarray(0, S.lock.marks[0].end)).slice(0, 12).map((o) => (o.data ? (o.data.length ? 'PUSH ' + toHex(o.data).slice(0, 40) : 'PUSH 0') : OP_NAMES[o.op] || '0x' + o.op.toString(16)));

  $('lockOut').innerHTML = `
<p><b>${total.toLocaleString()} bytes.</b> Each block below is a section of the locking script, drawn to scale. Hover for details.</p>
${barHtml(parts, total, 'lockTip')}${legend(kinds())}
<table><tr><th>Part</th><th class="r">Bytes</th><th class="r">Share</th></tr>${rows}</table>
<p>The script starts with this gate (the first bytes):</p>
<div class="flow">${ops.map((o) => `<span class="mono">${esc(o)}</span>`).join('<em>→</em>')}<em>→ …</em></div>
<ol class="dim">
<li><code>DUP HASH160 &lt;h160&gt; EQUALVERIFY</code>: the public key must match the hash. Same as P2PKH.</li>
<li><code>OVER SHA256 TOALTSTACK</code>: take SHA256 of the ECDSA signature. Park it as the message M.</li>
<li><code>CHECKSIGVERIFY</code>: the ECDSA signature must be valid for this transaction.</li>
<li><code>FROMALTSTACK</code> and all the rest: the SLH-DSA verifier. It checks a hash-based signature over M.</li>
</ol>
<label>lock script (hex, first 300 bytes)</label><code class="hex">${toHex(S.lock.code.subarray(0, 300))}…</code>`;

  wireBar($('lockOut'), 'lockTip');
  resetFrom(4);
  unlockStep(4);
}

function mkPrevAndSpend(lockScript, destHash) {
  const prev = { version: 1, inputs: [{ txid: new Uint8Array(32).fill(0xaa), vout: 0, script: Uint8Array.of(0x51), sequence: 0xffffffff }], outputs: [{ value: 10000n, script: lockScript }], locktime: 0 };
  const spend = { version: 1, inputs: [{ txid: txId(prev), vout: 0, script: new Uint8Array(0), sequence: 0xffffffff }], outputs: [{ value: 9900n, script: buildP2pkhLock(destHash) }], locktime: 0 };

  return { prev, spend };
}

function doTx() {
  const k = S.keys;

  S.dest = hash160(sha256(utf8('destination of the demo payment')));

  const { prev, spend } = mkPrevAndSpend(S.lock.code, S.dest);

  S.prevTx = prev;
  S.tx = spend;

  const digest = sighashForkId(spend, 0, S.lock.code, 10000n, 0x41);
  const sig = ecSign(digest, k.ecdsaPriv);

  S.sigT = concat(sig.der, Uint8Array.of(0x41));
  S.M = sha256(S.sigT);
  S.digest = digest;

  $('txOut').innerHTML = `
<div class="kv"><b>Spends</b><span class="mono">${toHex(txId(prev).slice().reverse()).slice(0, 24)}…:0 (10,000 sat)</span>
<b>Pays</b><span class="mono">9,900 sat to a P2PKH address (hash ${toHex(S.dest).slice(0, 16)}…)</span>
<b>Fee</b><span class="mono">100 sat</span></div>
<label>sighash (SIGHASH_ALL | FORKID, covers every input and output)</label><code class="hex">${toHex(digest)}</code>
<label>ECDSA signature over the sighash (DER + hash type 0x41)</label><code class="hex">${toHex(S.sigT)}</code>
<div class="flow"><span>transaction</span><em>→ sighash →</em><span>ECDSA signature</span><em>→ SHA-256 →</em><span style="border-color:var(--c5)">M = ${toHex(S.M).slice(0, 16)}…</span></div>
<label>M = SHA256(ECDSA signature)</label><code class="hex">${toHex(S.M)}</code>
<p class="dim">M is the key idea. It depends on the transaction through the ECDSA signature. The next step signs M with SLH-DSA, so the hash-based signature is tied to this exact transaction.</p>`;

  resetFrom(5);
  unlockStep(5);
}

function doSlh() {
  $('slhOut').innerHTML = `<p class="dim">Signing with ${esc(SLH.name)}. This can take a few seconds…</p>`;
  $('slhBtn').disabled = true;

  setTimeout(() => {
    const t = performance.now();
    const key = { skSeed: S.keys.skSeed, skPrf: S.keys.skPrf, pkSeed: S.keys.pkSeed, pkRoot: S.keys.pkRoot };
    const s = slhSign(key, S.M);

    S.slh = s;

    const n = SLH.n;
    const parts = [{ size: n, color: 'var(--c1)', tip: 'R: 16 random bytes (derived from SK.prf and M, so the same message gives the same R. No state is stored)' }];

    for (let i = 0; i < SLH.k; i++) {
      parts.push({ size: n * (SLH.a + 1), color: 'var(--c2)', tip: `FORS tree ${i + 1}: one secret leaf plus a ${SLH.a}-node authentication path` });
    }

    for (let l = 0; l < SLH.d; l++) {
      parts.push({ size: n * SLH.len, color: 'var(--c4)', tip: `Layer ${l + 1}: WOTS+ signature (${SLH.len} chain values)` });
      parts.push({ size: n * SLH.hp, color: 'var(--c3)', tip: `Layer ${l + 1}: Merkle path (${SLH.hp} nodes)` });
    }

    $('slhOut').innerHTML = `
<div class="kv"><b>Signature size</b><span>${s.sig.length.toLocaleString()} bytes</span>
<b>Tree index</b><span class="mono">${s.idxTree}</span>
<b>Leaf index</b><span class="mono">${s.idxLeaf}</span>
<b>SHA-256 calls</b><span>${s.hashes.toLocaleString()}</span>
<b>Time</b><span>${Math.round(performance.now() - t)} ms</span></div>
<label>R (randomizer)</label><code class="hex">${toHex(s.r)}</code>
${barHtml(parts, s.sig.length, 'slhTip')}
<div class="legend"><span><i style="background:var(--c1)"></i>R</span><span><i style="background:var(--c2)"></i>FORS few-time signature</span><span><i style="background:var(--c4)"></i>WOTS+ one-time signatures</span><span><i style="background:var(--c3)"></i>Merkle paths</span></div>
<p class="dim"><b>No state.</b> The tree and leaf are picked by hashing M. The wallet stores nothing between signatures. Sign the same M twice and you get the same signature (the demo button below proves it).</p>
<button class="sec" id="again">Sign M again and compare</button> <span id="againOut" class="mono"></span>`;

    wireBar($('slhOut'), 'slhTip');

    $('again').onclick = () => {
      const s2 = slhSign(key, S.M);

      $('againOut').textContent = bytesEqual(s2.sig, s.sig) ? 'identical signature: no state used' : 'DIFFERENT (unexpected)';
    };

    $('slhBtn').disabled = false;
    resetFrom(6);
    unlockStep(6);
  }, 40);
}

function doUnlock() {
  S.unlock = buildHybridUnlock(S.slh.sig, S.sigT, S.keys.ecdsaPub);

  const items = [];
  const sigParts = Math.ceil(S.slh.sig.length / SLH.n) - 1;

  const bar = [
    { size: S.slh.sig.length + sigParts * 1, color: 'var(--c2)', tip: `SLH-DSA signature, sent as ${sigParts + 1} pushes of 16 bytes (the verifier takes the pieces apart in order). R is pushed last of the signature pieces, then M is not pushed at all: the lock computes it.` },
    { size: S.sigT.length + 1, color: 'var(--c5)', tip: `ECDSA signature (${S.sigT.length} bytes)` },
    { size: S.keys.ecdsaPub.length + 1, color: 'var(--c1)', tip: 'ECDSA public key (33 bytes)' },
  ];

  items.push(bar);

  const txBytes = txSerialize({ ...S.tx, inputs: [{ ...S.tx.inputs[0], script: S.unlock }] });

  $('unlockOut').innerHTML = `
<div class="kv"><b>Unlocking script</b><span>${S.unlock.length.toLocaleString()} bytes</span>
<b>Whole transaction</b><span>${txBytes.length.toLocaleString()} bytes (at 1 sat/kB the fee is about ${Math.ceil(txBytes.length / 1000)} sat)</span></div>
${barHtml(bar, S.unlock.length, 'unTip')}
<div class="flow"><span>SLH-DSA signature pieces</span><em>then</em><span>ECDSA signature</span><em>then</em><span>public key</span></div>
<p class="dim">The unlocking script holds only pushes. The lock consumes them in reverse order: public key first, then the ECDSA signature, then the SLH-DSA pieces.</p>
<label>unlocking script (hex, first 200 bytes)</label><code class="hex">${toHex(S.unlock.subarray(0, 200))}…</code>`;

  wireBar($('unlockOut'), 'unTip');
  resetFrom(7);
  unlockStep(7);
  $('runOut').innerHTML = '';
  $('attackOut').innerHTML = '';
}

function resultBox(r, okText, badText) {
  return r.ok
    ? `<div class="res ok">${esc(okText)}<small>${r.stats.steps.toLocaleString()} steps, ${r.stats.sha256.toLocaleString()} SHA-256 calls, max stack ${r.stats.maxDepth}</small></div>`
    : `<div class="res bad">${esc(badText)}<small>engine error: ${esc(r.error)}</small></div>`;
}

function execute(unlock, lock, tx, marks) {
  const ctx = { tx, inputIndex: 0, lockScript: lock, prevValue: 10000n };

  return runScripts(unlock, lock, ctx, { marks });
}

function doRun() {
  const spend = { ...S.tx, inputs: [{ ...S.tx.inputs[0], script: S.unlock }] };
  const t = performance.now();
  const r = execute(S.unlock, S.lock.code, spend, S.lock.marks);
  const ms = Math.round(performance.now() - t);

  S.run = r;

  const marks = S.lock.marks;
  const tr = r.trace;

  const maxD = Math.max(...r.depthSeries.map((p) => p[1]), 1);
  const maxS = r.stats.steps;
  const pts = r.depthSeries.map((p) => `${(p[0] / maxS) * 1000},${115 - (p[1] / maxD) * 105}`).join(' ');

  $('runOut').innerHTML = `${resultBox(r, 'Script accepted. The spend is valid.', 'Script rejected.')}
<p class="dim">Interpreter time ${ms} ms in this browser.</p>
<label>Replay: drag to move through the locking script</label>
<input type="range" id="scrub" min="0" max="${tr.length - 1}" value="${tr.length - 1}">
<div class="kv" id="scrubInfo"></div>
<svg viewBox="0 0 1000 120" preserveAspectRatio="none"><polyline fill="none" stroke="var(--acc)" stroke-width="1.5" points="${pts}"/><line id="cursor" x1="0" x2="0" y1="0" y2="120" stroke="var(--c5)" stroke-width="2"/></svg>
<div class="dim" style="font-size:12px">Stack depth over the run (peak ${maxD} items).</div>`;

  const upd = () => {
    const e = tr[+$('scrub').value];
    const m = marks[e.mark];

    $('scrubInfo').innerHTML = `<b>Section</b><span>${esc(m.label)}</span><b>Script step</b><span>${e.step.toLocaleString()} of ${maxS.toLocaleString()}</span><b>Stack depth</b><span>${e.depth}</span><b>SHA-256 so far</b><span>${e.sha256.toLocaleString()}</span><b>Top item</b><span class="mono">${e.top}</span>`;
    $('cursor').setAttribute('x1', (e.step / maxS) * 1000);
    $('cursor').setAttribute('x2', (e.step / maxS) * 1000);
  };

  $('scrub').oninput = upd;
  upd();
  runAttacks(spend);
}

function runAttacks(honest) {
  const k = S.keys;
  const out = [];
  const lock = S.lock.code;

  const t1 = (() => {
    const bad = { ...honest, outputs: [{ value: 9900n, script: buildP2pkhLock(hash160(utf8('thief'))) }] };
    const r = execute(S.unlock, lock, bad, S.lock.marks);

    return `<div class="attack"><h3>1. Change the payee after signing</h3><p class="dim">Keep the unlocking script. Redirect the output to a thief.</p>${resultBox(r, 'Accepted (unexpected)', 'Rejected: the ECDSA signature no longer matches the transaction.')}</div>`;
  })();

  const t2 = (() => {
    const bad = Uint8Array.from(S.unlock);
    bad[400] ^= 1;
    const r = execute(bad, lock, honest, S.lock.marks);

    return `<div class="attack"><h3>2. Flip one bit in the SLH-DSA signature</h3>${resultBox(r, 'Accepted (unexpected)', 'Rejected: the hash path no longer reaches the public root.')}</div>`;
  })();

  const t3 = (() => {
    const thiefTx = { ...honest, outputs: [{ value: 9900n, script: buildP2pkhLock(hash160(utf8('thief'))) }] };
    const d = sighashForkId(thiefTx, 0, lock, 10000n, 0x41);
    const sig = concat(ecSign(d, k.ecdsaPriv).der, Uint8Array.of(0x41));
    const unlock = buildHybridUnlock(S.slh.sig, sig, k.ecdsaPub);
    const tx2 = { ...thiefTx, inputs: [{ ...thiefTx.inputs[0], script: unlock }] };
    const r = execute(unlock, lock, tx2, S.lock.marks);

    return `<div class="attack"><h3>3. Quantum attacker who has broken ECDSA and knows the private key</h3>
<p class="dim">The attacker signs a new transaction paying themselves with a valid ECDSA signature. They have no SK.seed, so they cannot make a new SLH-DSA signature. They reuse the one they saw on the chain.</p>
${resultBox(r, 'Accepted (unexpected)', 'Rejected: the old SLH-DSA signature was made over a different M.')}</div>`;
  })();

  const t4 = (() => {
    const plain = buildP2pkhLock(k.ecdsaHash160);
    const { spend } = mkPrevAndSpend(plain, hash160(utf8('thief')));
    const d = sighashForkId(spend, 0, plain, 10000n, 0x41);
    const sig = concat(ecSign(d, k.ecdsaPriv).der, Uint8Array.of(0x41));
    const unlock = buildP2pkhUnlock(sig, k.ecdsaPub);
    const tx2 = { ...spend, inputs: [{ ...spend.inputs[0], script: unlock }] };
    const r = execute(unlock, plain, tx2, null);

    return `<div class="attack"><h3>4. Same attacker against a plain P2PKH output (control)</h3>
<p class="dim">Same key, same attack, ordinary lock.</p>${resultBox(r, 'Accepted: the coins are stolen. This is why the hybrid lock exists.', 'Rejected (unexpected)')}</div>`;
  })();

  $('attackOut').innerHTML = t1 + t2 + t3 + t4;
}

function sizeRow(id) {
  const keep = SLH.id;
  const sp = setParams(id);
  const lock = buildHybridLock(new Uint8Array(20), new Uint8Array(sp.n), new Uint8Array(sp.n)).code;
  const unlock = buildHybridUnlock(new Uint8Array(sp.sigSize), new Uint8Array(72), new Uint8Array(33));
  const tx = txSerialize({ version: 1, inputs: [{ txid: new Uint8Array(32), vout: 0, script: unlock, sequence: 0 }], outputs: [{ value: 1n, script: buildP2pkhLock(new Uint8Array(20)) }], locktime: 0 });

  setParams(keep);

  return { sp, lock: lock.length, unlock: unlock.length, tx: tx.length };
}

function renderSizeTable() {
  const rows = Object.keys(PRESETS).map((id) => {
    const r = sizeRow(id);
    const sigs = id === 'std' ? 'about 18 quintillion' : 'a few hundred (we use one)';

    return `<tr><td>${esc(r.sp.title)}</td><td class="r">${r.lock.toLocaleString()}</td><td class="r">${r.tx.toLocaleString()}</td><td class="r">${r.sp.d}</td><td class="r">${(2 ** r.sp.hp).toLocaleString()}</td><td>${sigs}</td></tr>`;
  }).join('');

  $('sizeTable').innerHTML = '<table><tr><th>Signature set</th><th class="r">Lock (bytes)</th><th class="r">Whole spend (bytes)</th><th class="r">Layers</th><th class="r">Keys in the top tree</th><th>Signatures one key is built for</th></tr>' + rows + '</table>';
}

function describePreset() {
  const sp = SLH;
  const note = sp.id === 'std'
    ? 'This is the exact NIST standard set. One key can sign a huge number of messages.'
    : 'This is not a NIST standard set. It uses the same method with fewer layers. It is built for keys that sign a few times, not billions of times. It needs expert review.';

  $('presetNote').textContent = note + ' Signature ' + sp.sigSize.toLocaleString() + ' bytes.';
}

function boot() {
  const sel = $('preset');

  Object.keys(PRESETS).forEach((id) => {
    const o = document.createElement('option');
    o.value = id;
    o.textContent = PRESETS[id].title;
    sel.appendChild(o);
  });

  sel.onchange = () => {
    setParams(sel.value);
    describePreset();
    reseed();
  };

  renderSizeTable();
  describePreset();
  $('seedHex').value = '42'.repeat(32);
  $('rand').onclick = () => {
    $('seedHex').value = randomSeed();
    reseed();
  };
  $('keysBtn').onclick = doKeys;
  $('lockBtn').onclick = doLock;
  $('txBtn').onclick = doTx;
  $('slhBtn').onclick = doSlh;
  $('unlockBtn').onclick = doUnlock;
  $('runBtn').onclick = doRun;
  $('seedHex').oninput = reseed;
  $('index').oninput = reseed;
  reseed();
}

boot();

if (location.hash.startsWith('#demo')) {
  const want = location.hash.split('=')[1];

  if (want && PRESETS[want]) {
    $('preset').value = want;
    $('preset').onchange();
  }

  const steps = [doKeys, doLock, doTx, doSlh, doUnlock, doRun];
  let i = 0;
  const next = () => {
    if (i < steps.length) {
      steps[i++]();
      setTimeout(next, 600);
    }
  };

  next();
}
