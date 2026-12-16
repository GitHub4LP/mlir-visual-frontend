"""compsym 差分抽查：复合 op 取自 MLIR 测试语料（与 compcorpus_test 同一切片法），端口类型取原类型与变异。
判据：原类型（MLIR 接受）必须被 Sig 接纳（不误拒）；变异实例上 Sig.admits 与 MLIR 判定比较（样本检验，非证明）。
用法：PYTHONPATH=model python3 model/compsym_test.py <方言目录名,…> [每函数切片数] [每切片变异数]"""
import os, sys, re, glob, random, collections, multiprocessing as mp
from compcorpus_test import slices, mutate, _walk, _funcs

def run_file(path, q, kslice, kmut, seed):
    import mlir.ir as ir, irimport as I, oracle as OR, sigform as SF, compsym as CS
    from composite import instantiate
    rng = random.Random(seed); st = collections.Counter(); ex = collections.defaultdict(list)
    def note(k, v):
        if len(ex[k]) < 4: ex[k].append(v)
    src = open(path).read()
    if 'allow-unregistered-dialect' in src: q.put((st, dict(ex))); return
    for ch in I.split_chunks(src):
        if not re.search(r'\S', I.strip_comments(ch)) or I.expected(ch): continue
        try: root = I.import_module(ir.Module.parse(ch, ir.Context()))
        except Exception: continue
        pool = sorted({t for f in _walk(root) for t in [o[1] for o in f['outs']] if len(t) < 60})
        for fn in _funcs(root):
            if len(fn['regions'][0]) != 1: continue
            body = fn['regions'][0][0]['ops']; cand = list(slices(body)); rng.shuffle(cand)
            for sl in cand[:kslice]:
                defined = {o for n in sl for o, _ in n['outs']}; ins, seen = [], set()
                for n in sl:
                    for v in n['ins']:
                        if v not in defined and v not in seen: seen.add(v); ins.append(v)
                outs = [o for n in sl for o, _ in n['outs']]
                tyof = {a: t for a, t in fn['regions'][0][0]['args']} | {o: t for n in body for o, t in n['outs']}
                try: S = CS.derive(sl, ins + outs, prune=False)
                except SF.Untranslated as e: st['未译切片'] += 1; note('未译', str(e.args[0])[:100] + ' @' + ','.join(sorted({n['op'] for n in sl}))); continue
                except Exception as e: st['异常'] += 1; note('异常', f'{[n["op"] for n in sl]} {e!r}'[:160]); continue
                st['切片'] += 1
                T0 = [tyof[v] for v in ins]
                for kind, T in [('原类型', T0)] + [('变异', mutate(rng, T0, pool)) for _ in range(kmut if ins else 0)]:
                    bs = instantiate(sl, ins, T)
                    if bs is None: st[f'{kind}/不可实例化'] += 1; continue
                    text = OR.emit_core(bs, '(' + ', '.join(T) + ') -> ()')
                    if text is None: continue
                    tr, diags = OR.get().verify(text)
                    if tr not in ('ok', 'reject'): st[f'{kind}/{tr}'] += 1; continue
                    truth = tr == 'ok'
                    if kind == '原类型' and not truth: st['原类型/独立后被拒'] += 1; break
                    rty = [t for n in bs[0]['ops'][:-1] for _, t in n['outs']]
                    try: r = str(S.admits(**dict(zip(ins + outs, T + rty))))
                    except Exception as e: st[f'{kind}/类型不可表示'] += 1; note('不可表示', f'{T + rty} {e!r}'[:140]); continue
                    if r not in ('sat', 'unsat'): st[f'{kind}/z3 {r}'] += 1; continue
                    a = r == 'sat'; st[f'{kind}/实例'] += 1; st[f'{kind}/MLIR 接受'] += truth
                    if a != truth:
                        st[f'{kind}/{"误拒" if truth else "漏判"}'] += 1
                        note('误拒' if truth else '漏判', f'{os.path.basename(path)} {[n["op"] for n in sl]} {T + rty} {diags[0][1][:90] if diags else ""}')
    q.put((st, dict(ex)))

if __name__ == '__main__':
    dias = sys.argv[1].split(','); kslice = int(sys.argv[2]) if len(sys.argv) > 2 else 4; kmut = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    tot = collections.Counter(); exs = collections.defaultdict(list); ctxm = mp.get_context('fork')
    files = sorted(f for d in dias for f in glob.glob(d if d.endswith('.mlir') else f'corpus/{d}/*.mlir'))
    for i, path in enumerate(files):
        q = ctxm.Queue(); p = ctxm.Process(target=run_file, args=(path, q, kslice, kmut, i)); p.start()
        try: st, ex = q.get(timeout=int(os.environ.get('CS_TMO', '300')))
        except Exception: p.kill(); tot['文件超时'] += 1; continue
        p.join(); tot.update(st)
        for k, v in ex.items(): exs[k] += v[:int(os.environ.get('CS_EX', '2'))]
    print('── 合计'); [print(f'   {k}: {v}') for k, v in sorted(tot.items())]
    for k, v in exs.items(): print('──', k); [print('    ', x) for x in v[:8]]
