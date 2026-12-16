# 枚举 matmul 族的 indexing_maps，比较编译结果与 nfrules._matmul_cxx（二者只依赖属性）
import sys, os, itertools; sys.argv=['x','arith','1']; os.environ['CPPCOMP']='0'
import z3, sigform as SF, cppcomp as CC, nfrules as N
def maps_for(nd, k):
    ds=[f'd{i}' for i in range(nd)]; out=[]
    for r in range(0, k+1):
        for p in itertools.permutations(ds, r): out.append('(' + ', '.join(p) + ')')
    return out
for op, nd in (('linalg.matmul',3), ('linalg.batch_matmul',4), ('linalg.batch_reduce_matmul',4)):
    D=N._DEF_MAPS[op]; hdr='affine_map<(' + ', '.join(f'd{i}' for i in range(nd)) + ') -> '
    S0=SF.O.lookup(op)[1]; G=[[z3.Const(f'{a[0]}0', SF.Ty)] for a in S0['ins']+S0['outs']]
    cands=maps_for(nd, 3); bad=0; tot=0; unt=0
    for slot in range(3):
        for m in cands:
            ms=[x.split('-> ')[1].rstrip('>') if False else x for x in D]
            ms=[hdr + x.split('-> ')[1] + '>' for x in D]; ms[slot]=hdr + m + '>'
            A={'indexing_maps': '[' + ', '.join(ms) + ']'}
            SF._CUR_ATTRS[0]=A; SF._CUR_OP[0]=op
            try: c=z3.simplify(CC.compile_verify('linalg',op)(*G))
            except SF.Untranslated as e:
                unt+=1
                continue
            h=N._matmul_cxx(op)(None, None, A)
            cv = True if z3.is_true(c) else False if z3.is_false(c) else None
            tot+=1
            if cv != h: bad+=1; print('DIFF', op, slot, m, 'comp', cv, 'hand', h)
    print(op, 'total', tot, 'diff', bad, 'untranslated', unt)
