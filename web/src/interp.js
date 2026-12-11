function le4(v) {
  return Uint8Array.of(v & 255, (v >>> 8) & 255, (v >>> 16) & 255, (v >>> 24) & 255);
}

function le8(v) {
  const out = new Uint8Array(8);
  let x = BigInt(v);

  for (let i = 0; i < 8; i++) {
    out[i] = Number(x & 0xffn);
    x >>= 8n;
  }

  return out;
}

function varint(n) {
  if (n < 0xfd) {
    return Uint8Array.of(n);
  }

  if (n <= 0xffff) {
    return Uint8Array.of(0xfd, n & 255, n >> 8);
  }

  return Uint8Array.of(0xfe, n & 255, (n >> 8) & 255, (n >> 16) & 255, (n >>> 24) & 255);
}

function txSerialize(tx) {
  const parts = [le4(tx.version), varint(tx.inputs.length)];

  for (const i of tx.inputs) {
    parts.push(i.txid, le4(i.vout), varint(i.script.length), i.script, le4(i.sequence));
  }

  parts.push(varint(tx.outputs.length));

  for (const o of tx.outputs) {
    parts.push(le8(o.value), varint(o.script.length), o.script);
  }

  parts.push(le4(tx.locktime));

  return concat(...parts);
}

function txParse(buf) {
  let o = 0;

  const u32 = () => {
    const v = (buf[o] | (buf[o + 1] << 8) | (buf[o + 2] << 16) | (buf[o + 3] << 24)) >>> 0;
    o += 4;

    return v;
  };

  const vi = () => {
    const b = buf[o++];

    if (b < 0xfd) {
      return b;
    }

    if (b === 0xfd) {
      const v = buf[o] | (buf[o + 1] << 8);
      o += 2;

      return v;
    }

    return u32();
  };

  const take = (n) => {
    const s = buf.slice(o, o + n);
    o += n;

    return s;
  };

  const version = u32();
  const inputs = [];

  for (let n = vi(); n > 0; n--) {
    const txid = take(32);
    const vout = u32();
    const script = take(vi());
    const sequence = u32();
    inputs.push({ txid, vout, script, sequence });
  }

  const outputs = [];

  for (let n = vi(); n > 0; n--) {
    const lo = BigInt(u32());
    const hi = BigInt(u32());
    const script = take(vi());
    outputs.push({ value: (hi << 32n) | lo, script });
  }

  const locktime = u32();

  return { version, inputs, outputs, locktime };
}

function txId(tx) {
  return sha256d(txSerialize(tx));
}

function sighashForkId(tx, inputIdx, scriptCode, prevValue, hashType) {
  const hashPrevouts = sha256d(concat(...tx.inputs.map((i) => concat(i.txid, le4(i.vout)))));
  const hashSequence = sha256d(concat(...tx.inputs.map((i) => le4(i.sequence))));
  const hashOutputs = sha256d(concat(...tx.outputs.map((o) => concat(le8(o.value), varint(o.script.length), o.script))));
  const inp = tx.inputs[inputIdx];

  return sha256d(
    concat(
      le4(tx.version),
      hashPrevouts,
      hashSequence,
      inp.txid,
      le4(inp.vout),
      varint(scriptCode.length),
      scriptCode,
      le8(prevValue),
      le4(inp.sequence),
      hashOutputs,
      le4(tx.locktime),
      le4(hashType),
    ),
  );
}

function parseScript(bytes) {
  const ops = [];
  let i = 0;

  while (i < bytes.length) {
    const off = i;
    const op = bytes[i++];
    let data = null;

    if (op === 0) {
      data = new Uint8Array(0);
    } else if (op <= 75) {
      data = bytes.subarray(i, i + op);
      i += op;
    } else if (op === OP.PUSHDATA1) {
      const n = bytes[i];
      data = bytes.subarray(i + 1, i + 1 + n);
      i += 1 + n;
    } else if (op === OP.PUSHDATA2) {
      const n = bytes[i] | (bytes[i + 1] << 8);
      data = bytes.subarray(i + 2, i + 2 + n);
      i += 2 + n;
    } else if (op === OP.PUSHDATA4) {
      const n = (bytes[i] | (bytes[i + 1] << 8) | (bytes[i + 2] << 16) | (bytes[i + 3] << 24)) >>> 0;
      data = bytes.subarray(i + 4, i + 4 + n);
      i += 4 + n;
    } else if (op === OP.NEGATE1) {
      data = Uint8Array.of(0x81);
    } else if (op >= 0x51 && op <= 0x60) {
      data = Uint8Array.of(op - 0x50);
    }

    if (data !== null && data.length !== 0 && i > bytes.length) {
      throw new Error('truncated push');
    }

    ops.push({ off, op, data });
  }

  return ops;
}

function numFromBytes(b) {
  if (b.length === 0) {
    return 0n;
  }

  let v = 0n;

  for (let i = b.length - 1; i >= 0; i--) {
    v = (v << 8n) | BigInt(i === b.length - 1 ? b[i] & 0x7f : b[i]);
  }

  return b[b.length - 1] & 0x80 ? -v : v;
}

function minimalNum(b) {
  if (b.length === 0) {
    return b;
  }

  const bb = Array.from(b);
  const sign = bb[bb.length - 1] & 0x80;
  bb[bb.length - 1] &= 0x7f;

  while (bb.length > 0 && bb[bb.length - 1] === 0) {
    bb.pop();
  }

  if (bb.length === 0) {
    return new Uint8Array(0);
  }

  if (bb[bb.length - 1] & 0x80) {
    bb.push(sign ? 0x80 : 0);
  } else if (sign) {
    bb[bb.length - 1] |= 0x80;
  }

  return Uint8Array.from(bb);
}

function castBool(b) {
  for (let i = 0; i < b.length; i++) {
    if (b[i] !== 0) {
      return !(i === b.length - 1 && b[i] === 0x80);
    }
  }

  return false;
}

const TRUE_BYTES = Uint8Array.of(1);
const FALSE_BYTES = new Uint8Array(0);

function runScripts(unlockBytes, lockBytes, ctx, opts) {
  opts = opts || {};

  const stats = { steps: 0, sha256: 0, maxDepth: 0, lockOps: 0 };
  const trace = [];
  const depthSeries = [];
  const stack = [];
  const alt = [];
  const marks = opts.marks || [];
  let markPtr = -1;

  const pop = () => {
    if (stack.length === 0) {
      throw new Error('stack underflow');
    }

    return stack.pop();
  };

  const popNum = () => numFromBytes(pop());

  const runOps = (ops, isLock) => {
    const cond = [];

    for (let pc = 0; pc < ops.length; pc++) {
      const { off, op, data } = ops[pc];
      const executing = cond.every((c) => c);

      if (isLock && marks.length) {
        while (markPtr + 1 < marks.length && off >= marks[markPtr + 1].start) {
          markPtr++;

          trace.push({
            mark: markPtr,
            step: stats.steps,
            depth: stack.length,
            sha256: stats.sha256,
            top: stack.length ? toHex(stack[stack.length - 1].subarray(0, 8)) : '',
          });
        }
      }

      if (op === OP.IF) {
        let v = false;

        if (executing) {
          const top = pop();

          if (top.length > 1 || (top.length === 1 && top[0] !== 1)) {
            throw new Error('OP_IF needs a minimal boolean');
          }

          v = castBool(top);
        }

        cond.push(v);
        stats.steps++;

        continue;
      }

      if (op === OP.ELSE) {
        if (cond.length === 0) {
          throw new Error('OP_ELSE without OP_IF');
        }

        cond[cond.length - 1] = !cond[cond.length - 1];
        stats.steps++;

        continue;
      }

      if (op === OP.ENDIF) {
        if (cond.length === 0) {
          throw new Error('OP_ENDIF without OP_IF');
        }

        cond.pop();
        stats.steps++;

        continue;
      }

      if (!executing) {
        continue;
      }

      stats.steps++;

      if (isLock) {
        stats.lockOps++;
      }

      if (data !== null) {
        stack.push(data);
      } else {
        execOp(op);
      }

      if (stack.length > stats.maxDepth) {
        stats.maxDepth = stack.length;
      }

      if (isLock && stats.steps % 500 === 0) {
        depthSeries.push([stats.steps, stack.length]);
      }
    }

    if (cond.length) {
      throw new Error('unbalanced conditional');
    }
  };

  const execOp = (op) => {
    switch (op) {
      case OP.DUP: {
        const a = pop();
        stack.push(a, a);
        break;
      }
      case OP.OVER: {
        const b = pop();
        const a = pop();
        stack.push(a, b, a);
        break;
      }
      case OP.SWAP: {
        const b = pop();
        const a = pop();
        stack.push(b, a);
        break;
      }
      case OP.ROT: {
        const c = pop();
        const b = pop();
        const a = pop();
        stack.push(b, c, a);
        break;
      }
      case OP.DROP:
        pop();
        break;
      case OP.NIP: {
        const b = pop();
        pop();
        stack.push(b);
        break;
      }
      case OP.PICK:
      case OP.ROLL: {
        const n = Number(popNum());

        if (n < 0 || n >= stack.length) {
          throw new Error('invalid stack depth');
        }

        const idx = stack.length - 1 - n;

        if (op === OP.PICK) {
          stack.push(stack[idx]);
        } else {
          stack.push(stack.splice(idx, 1)[0]);
        }

        break;
      }
      case OP.TOALT:
        alt.push(pop());
        break;
      case OP.FROMALT:
        if (alt.length === 0) {
          throw new Error('alt stack empty');
        }

        stack.push(alt.pop());
        break;
      case OP.CAT: {
        const b = pop();
        const a = pop();
        stack.push(concat(a, b));
        break;
      }
      case OP.SPLIT: {
        const n = Number(popNum());
        const a = pop();

        if (n < 0 || n > a.length) {
          throw new Error('invalid split position');
        }

        stack.push(a.slice(0, n), a.slice(n));
        break;
      }
      case OP.NUM2BIN: {
        const size = Number(popNum());
        const m = minimalNum(pop());

        if (m.length > size) {
          throw new Error('impossible encoding');
        }

        if (m.length === size) {
          stack.push(m);
          break;
        }

        const out = new Uint8Array(size);
        let sign = 0;

        if (m.length) {
          out.set(m, 0);
          sign = out[m.length - 1] & 0x80;
          out[m.length - 1] &= 0x7f;
        }

        out[size - 1] |= sign;
        stack.push(out);
        break;
      }
      case OP.BIN2NUM:
        stack.push(minimalNum(pop()));
        break;
      case OP.EQUAL: {
        const b = pop();
        const a = pop();
        stack.push(bytesEqual(a, b) ? TRUE_BYTES : FALSE_BYTES);
        break;
      }
      case OP.EQUALVERIFY: {
        const b = pop();
        const a = pop();

        if (!bytesEqual(a, b)) {
          throw new Error('OP_EQUALVERIFY failed');
        }

        break;
      }
      case OP.VERIFY:
        if (!castBool(pop())) {
          throw new Error('OP_VERIFY failed');
        }

        break;
      case OP.ADD: {
        const b = popNum();
        const a = popNum();
        stack.push(scriptNum(a + b));
        break;
      }
      case OP.SUB: {
        const b = popNum();
        const a = popNum();
        stack.push(scriptNum(a - b));
        break;
      }
      case OP.ADD1:
        stack.push(scriptNum(popNum() + 1n));
        break;
      case OP.DIV: {
        const b = popNum();
        const a = popNum();

        if (b === 0n) {
          throw new Error('division by zero');
        }

        stack.push(scriptNum(a / b));
        break;
      }
      case OP.MOD: {
        const b = popNum();
        const a = popNum();

        if (b === 0n) {
          throw new Error('modulo by zero');
        }

        stack.push(scriptNum(a % b));
        break;
      }
      case OP.LTE: {
        const b = popNum();
        const a = popNum();
        stack.push(a <= b ? TRUE_BYTES : FALSE_BYTES);
        break;
      }
      case OP.SHA256:
        stats.sha256++;
        stack.push(sha256(pop()));
        break;
      case OP.HASH160:
        stack.push(hash160(pop()));
        break;
      case OP.CHECKSIG:
      case OP.CHECKSIGVERIFY: {
        const pub = pop();
        const sig = pop();
        let ok = false;

        if (sig.length > 1) {
          const hashType = sig[sig.length - 1];

          if (hashType === 0x41 && ctx) {
            const digest = sighashForkId(ctx.tx, ctx.inputIndex, ctx.lockScript, ctx.prevValue, hashType);
            ok = ecVerify(digest, sig.subarray(0, sig.length - 1), pub);
          }
        }

        if (op === OP.CHECKSIGVERIFY) {
          if (!ok) {
            throw new Error('signature not empty on failed checksig');
          }
        } else {
          stack.push(ok ? TRUE_BYTES : FALSE_BYTES);
        }

        break;
      }
      default:
        throw new Error('unsupported opcode 0x' + op.toString(16));
    }
  };

  const result = { ok: false, error: null, stats, trace, depthSeries };

  try {
    const unlockOps = parseScript(unlockBytes);

    for (const o of unlockOps) {
      if (o.data === null) {
        throw new Error('unlocking script must only push data');
      }
    }

    runOps(unlockOps, false);

    const lockOps = opts.lockOps || parseScript(lockBytes);
    runOps(lockOps, true);

    if (stack.length !== 1) {
      throw new Error('stack not clean: ' + stack.length + ' items left');
    }

    if (!castBool(stack[0])) {
      throw new Error('false stack entry at end of script execution');
    }

    result.ok = true;
  } catch (err) {
    result.error = err.message;
  }

  result.finalDepth = stack.length;

  return result;
}
