"""词汇的基本常量表（无副作用、无依赖）：内建浮点格式与位宽、整数符号性、shaped 种类、他方言类型的驻留表。
秩无界词汇（tycol、sigform、phisym、compsym）只依赖本模块，不导入旧的解释执行路径（concolic/lazy/symscalar/tyform 对 cppverify 的运行期补丁）。
旧路径从这里取同一份表，二者编号一致。"""
import re
FLOATS = ['f16', 'bf16', 'f32', 'f64', 'f80', 'f128', 'tf32', 'f8E5M2', 'f8E4M3', 'f8E4M3FN', 'f8E5M2FNUZ', 'f8E4M3FNUZ',
          'f8E4M3B11FNUZ', 'f8E3M4', 'f4E2M1FN', 'f6E2M3FN', 'f6E3M2FN', 'f8E8M0FNU']
FWIDTH = {n: (16 if n == 'bf16' else 19 if n == 'tf32' else int(re.search(r'(\d+)', n).group(1))) for n in FLOATS}
SIGN = {'': 0, 's': 1, 'u': 2}
SNAME = {v: k for k, v in SIGN.items()}
SK = {'tensor': 0, 'memref': 1, 'vector': 2}
SKN = {v: k for k, v in SK.items()}
EXT, EXTN = {}, []          # 他方言 / 语境外类型（及属性文本）的 show 串 ↔ 编号
def ext_id(s):
    if s not in EXT: EXT[s] = len(EXTN); EXTN.append(s)
    return EXT[s]
FRESH = '!hark.fresh'       # 模型选出的语境外编号：代表“另一个不同的他方言类型”
def _show(t):
    import typesig as TS
    return FRESH if t == ('opaque', FRESH) else TS.show(t)
