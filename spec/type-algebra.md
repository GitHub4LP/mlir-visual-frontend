# 类型代数：MLIR 类型约束的规范化（v1 具名约束；v2 秩无界 + C++ verify 原子，见 §12）
映射数据：model/type_constraints_nf.json，由 model/normalize_types.py 生成。CommonTypeConstraints.td 中的 211 个具名定义已全部映射，其中原子 33 个、组合子 16 个、模式 162 个。

## 1 类型项（内置部分）
```
τ ::= int(w, sign) | index | float(fmt) | complex(τ) | none | token
    | vector(d̄: (n, scalable)⁺, τ) | rtensor(d̄: (n|?)*, τ, enc) | utensor(τ)
    | rmemref(d̄, τ, layout, ms) | umemref(τ, ms) | tuple(τ̄) | function(τ̄→τ̄) | graph
    | opaque(dialect, name) | ext(dialect, K, p̄)        # 第三方类型
```

## 2 原子词汇（库中 71 处 CPred 全部可以归约为以下 12 类）
| 原子 | 论域 | 理论 |
|---|---|---|
| kind∈K | 有限集合 | 布尔代数 |
| sign=s, fmt=f, scal(none/any/trailing-only/all) | 有限集合 | 布尔代数 |
| width∈S / ≥n | ℕ | Presburger |
| ranked, rank∈S / ≥n | ℕ | Presburger |
| dim(i)∈S（i 是常量）, static ≡ ∀i<rank. dim(i)≠? | ℕ∪{?} | Presburger（rank 有界时展开） |
| shape=[..] | ℕ* | 等式 |
| elt:C, elts∀:C, μX（NestedTupleOf） | 项 | 合一 + 正则树约束 |
| strided | layout 上的判定过程 | 布尔原子 |
| opaque(d,n) | 字符串 | 等式 |
| valsem | **开放**：内置的 {rtensor, utensor, vector} ∪ 第三方声明了该 trait 的类型 | 开放世界原子 |
| numel∈S / ≥ / ≤ | ∏dims | **非线性** |
| dim(norm(n))，n<0 | 下标依赖于 rank | 按 rank 分情形 |

## 3 封闭性结论（已核实）
- 211 个定义中，有 **190 个**落在“有限域 + Presburger + 合一 + 正则树”这一组合理论里：对 ∧、∨、¬、∃ 封闭，蕴含可判定。因此由它们推导出的复合签名是**主签名（E）**。
- 例外一：**numel**，涉及 17 个定义（VectorOf*Length*）。它是维度的乘积，非线性。处理办法：在具体类型上直接求值；维度是符号时，把 numel 当作单调的未解释函数，推导降为 S。另外 vector 的维度在构造时必然是静态的，所以只有在端口未定时才会出现符号情形。
- 例外二：**负下标的 dim**，涉及 4 个定义（ShapedTypeWithNthDimOfSize 等）。在 rank 已知或有界时按情形展开，可回到 E。
- 开放世界原子：valsem，以及 VectorElementTypeInterface、MemRefElementTypeInterface 这类接口成员关系。它们只能保守处理：当边界变量是未知的第三方类型时，保留为残余原子，推导结果为 S。
- 推论：**内置约束库可以做到零 opaque**。opaque 风险全部来自第三方 dialect 的 CPred 和 C++ verify()。

## 4 前端约束语言 = 上述理论（这是规范化的结果）
- 前端节点库只能使用第 2 节的原子，加上类型变量和函数依赖。
- 导入第三方 dialect 时，每个 CPred 都必须登记成以下三者之一：(a) 改写为原子组合；(b) 声明为新的有限域或开放原子，并附带判定函数；(c) 标记为 opaque，推导降为 S，并在 UI 上提示。

## 5 推导原型 v0（model/solver.py，运行通过）
做法：合一 + 谓词归约（结果为真、假或残余）+ ∃ 消去（只保留边界变量）+ 格上吸收。trait 当作蕴含查询。
| 复合图 | 推出的主签名 | ⊨SameOperandsAndResultType |
|---|---|---|
| axpy = addf(mulf(a,x),y) | ∀T. (T,T,T)→T, FloatLike(T) | ✓ |
| matmul+bias | ∀m,n,k,Ta,Tb,Tc. A:m×k×Ta, B:k×n×Tb, C0,bias:m×n×Tc → m×n×Tc; Numeric(Ta,Tb) ∧ Float(Tc) | ✗ |
| matmul + A 当 bias | 迫使 k=n，B 收窄为 n×n | ✗ |
| addf(tensor<4xi32>) | 拒绝：FloatLike 不满足 | — |

已核实的发现：
1. **linalg.matmul 的 ODS 只声明了 Variadic<AnyType>、Variadic<AnyShaped>、Variadic<AnyRankedTensor>。** 形状关系全部来自 indexing_maps 属性和 C++ verify()。因此导入器必须把 indexing_maps（它是数据）翻译成 Presburger 约束，这部分是 E；“元素类型可以 cast”来自 C++，登记为声明原子（D）。
2. 主签名比手写的更宽：matmul+bias 的三个元素类型彼此独立，例如 i8×i8→f32 合法。手写成“∀T”反而是过窄的。
3. 维度应该建模为运行期 extent，静态类型中的 ? 只是它的投影。否则“相容”关系不可传递，∃ 消去会丢掉信息（∃y. x~y ∧ y~z ≡ ⊤）。

v0 的局限：维度只支持等式（靠合一）；仅涉及内部变量的残余谓词，没有检查可满足性就丢弃了；extent 与静态投影尚未分开。

## 6 原型 v1（model/shape.py：合一 + isl Presburger 投影，运行通过）
| 复合图 | 推出的 Φ（边界上） | 意义 |
|---|---|---|
| slice∘slice | o1≥0 ∧ n1≤x−o1 ∧ 0≤o2≤n1−n2 ∧ o2<n1 | Φ_comp ⊆ Φ_fused 判定为真，所以“融合为单个 slice”这个改写可以**机器验证** |
| crop(pad(x,l,h)) | 推出结果 extent = 输入 extent | 推出 ⊨SameOperandsAndResultShape；MLIR 在动态情形下只能给出 tensor<?> |
| tensor<8>[6:+4] | UNSAT | 静态错误，与 MLIR 一致 |
| tensor<?>[6:+4] | 推出前提 x≥10 | MLIR verifier 直接放行，运行期是静默 UB；前端把它变成边界前提或运行期断言 |
| slice(matmul, r×r) | r≤m ∧ r≤n，k 不受约束 | 形状约束从 indexing_maps 导入，并穿过 ∃ 保留下来 |

已核实的发现：
1. **MLIR 的怪癖会污染推导结果。** verifyInBoundsSlice 即使在 size=0 时也要求 offset<dim。于是 crop(pad) 推出了 h+x>0，slice(matmul) 推出了 m,n>0，这些都不是语义真正要求的。根因是 Wf 和 Def 混在了一起，解决办法见 frontend-model §3 的三谓词。
2. **MLIR 的静态检查只覆盖“全静态”的情形。** 负 offset、stride、动态 offset 都不检查；pad 的 verifier 在推断结果为动态时任何结果类型都接受。前端的 Def 层严格强于它。
3. stride 为符号时，(size−1)·stride 是非线性的，只能保留一个可靠的弱化，推导为 S；stride 为常量时（最常见）是 E。

## 7 原型 v2（model/wp.py：三谓词 + 最弱前提 + 控制层，运行通过）
| 用例 | 结果 |
|---|---|
| 逐 op 引理：extract_slice 的 Def ⇒ Wf | ✗，反例 d=o=n=0：MLIR 拒绝 tensor<0xf32> 的空切片。加上规范化（n=0 → tensor.empty）后全静态情形成立；“d、o 静态而 n 动态”的情形无法靠规范化修复，lowering 时要把 offset 发射为动态值（MLIR 自己的 fold pattern 也用 verifyInBoundsSlice 回避了同样的问题） |
| crop(pad) | 前提为 x,l,h≥0，v1 中混进来的怪癖条件已消失；Post 为 y=x |
| addf(x[1:], y) | Pre：y=x−1 ∧ x≥1（elementwise 的动态形状不匹配属于 UB，进入 Def） |
| if(n<4) x[0:+n] else x[0:+4] | Pre：n≥0 ∧ ((x≤3 ∧ n≤x) ∨ x≥4)，精确 |
| if(数据相关) 同上 | Pre：x≥4 ∧ n≤x（两支的合取）；用 ∃ 则得到析取，是不可靠的 |
| for t 次: x←x[1:] | Pre：x≥t；Post：y=x−t；exact |
| for t 次: x←pad(x,0,1) / x←x+x | y=x+t / y=x；exact |
| 减半、依赖 iv 的收缩 | isl power 的 exact=False，只能得到过近似（S）。过近似的可达集合给出的 Pre 偏强，但仍然可靠 |

结论：
1. **∃ 消去只适用于静态变量。** 运行期量必须求最弱前提。Presburger 对补集封闭，所以最弱前提依然可以精确计算。
2. **控制层的精度边界**：if 是 E；loop 只有在循环不变或平移型 carried 时是 E；一般情况下 Presburger 对迭代不封闭。补救办法是声明不变式 I，检查 I(x) ∧ R ⇒ I(f)，这个检查可判定。这与“声明 = 对推导的收窄，需要检查”的原则一致。
3. Wf 不需要在每个复合 op 上重新推导，而是**逐 op 在导入期一次性证明** Def ∧ Canon ⇒ Wf。证不出来的地方就是 lowering 必须处理的特例。

## 8 原型 v3：毒值与效应（原 model/effects.py，已并入 core v4）
| 复合 | Pre | 可推测 | 输出可能为毒值 |
|---|---|---|---|
| a / (a +nuw b) | a+b≤255 ∧ a+b≠0 | ✗（仅在 Pre 下） | 永不 |
| a / (a + b)（回绕） | (a+b) mod 256 ≠ 0 | ✗ | 永不 |
| a +nuw b | ⊤ | ✓ | a+b≥256（相当于推出了 nuw） |
| slice(x,0,n) | ⊤ | ✓（与 MLIR 的 Pure 一致） | n>x |
| extract(slice(x,0,n),0) | 0<n≤x | ✗ | 永不 |

效应：临时缓冲组合后只剩 {Read in0, Write in1}；逃逸时为 {Allocate out0, …}；泄漏会被报告；含无接口 op 时为 ⊤。

已核实的 MLIR 不一致：tensor.extract_slice 标为 Pure（TensorOps.td），而 verifier 不检查动态越界；tensor.dim 却在索引未知时返回 NotSpeculatable（TensorOps.cpp DimOp::getSpeculatability）。文档没有说明越界切片是 UB 还是毒值。前端的选择是**毒值**，这与 Pure 一致；读取毒值才是 UB。这是语义决定，需要写进 lowering 义务：不能把越界切片降为会立即访问内存的形式。

> 第 6 轮修订（shapes.md L24）：整个 tensor 层改为没有 UB。越界读取也只得到毒值，而不是 UB；UB 只在降低到 MLIR 或 bufferize 之后出现，由降低守卫承担。

## 9 统一核心 v3（model/core.py + ods_import.py）与真实 MLIR 差分测试
- ods_import.py 解析继承链。从真实的 ArithOps.td、TensorOps.td 中正确导入了 addi、subi、divui、dim、extract、extract_slice 的参数和 traits。生产实现应改用 llvm-tblgen -dump-json。
- core.py：Schema 是唯一的数据结构；复合 op 的推导结果仍然是 Schema。x/(a+nuw b) 的嵌套推导与全内联推导，在 2 层和 3 层嵌套下都判定相等。修掉的 bug 写成了 L1、L2（见 frontend-model §5）。
- 用 MLIR Python bindings（22.0 开发版，2025-11-29，commit 9bae84b0）做真实验证：
  1. `tensor.extract_slice %t[0][0][1] : tensor<0xf32>` → 报错 "offset 0 is out-of-bounds: 0 >= 0"，证实了 §7 中引理找到的反例；
  2. LICM 会把 tensor.extract 提到可能 0 次迭代的循环之外，one-shot-bufferize 之后成为无条件的 memref.load。这是语义剖面加管线约束问题，见 frontend-model §3。

## 10 预言机检验（原 model/test_oracle.py、model/bv.py，已由 core_test.py 取代）
- 方法：随机生成 2–6 个 op 的 DAG，op 取自 add、add_nuw、sub、sub_nuw、mul、divui、remui、ult、select、常量；用 W 位的带毒值/UB 解释器穷举全部输入作为真值。
- 结果：
  - W=6，300 个图：Sem 精确的 82/82 与真值完全一致（Pre 与毒值集合都相等）；含抽象的 218/218 满足可靠方向。
  - 抽象带来的 Pre 损失：均值 9.6%，最大 100%（例如除数来自 mul 时，整张图都被拒绝）。
- QF_BV 层（W=4，200 个图）：Presburger 层只能做到可靠的 145 个用例，用 QF_BV 全部精确（145/145），其中 31 个可以推测执行。
- i64 规模试探：问“a/(a*b+1) 是否可推测”，z3 瞬间给出反例 a=2^64−1、b=1（乘积回绕后除数为 0）。
- select 的毒值传播不是“任一输入是毒值则输出是毒值”，为此 Schema 增加了 prop 字段，引用 {P:port}。
- 修复：isl 会打印成 3P_b 这样的并置形式，导致占位符替换失败（as_formula）。

## 11 下一步
- 把类型层并入 core，并让 core 正式变成双类（BV 值、ℤ 下标）；
- 语义覆盖层：评估复用 xdsl-smt 的覆盖面，补上 tensor、scf、memref；
- verifier 差分测试（需要 mlir bindings），以及 pass 白名单初稿。

## 12 v2（12-12）：秩无界的词汇与 C++ verify 原子
实现：model/tycol.py、model/sigform.py（12-12 起入 model/）。本节是词汇的规格，实现须与之一致。

### 12.1 形状的表示
- shaped 类型 = (kind ∈ {tensor, memref, vector}, rk, d₀…d_{W−1}, el)，W=8。rk=−1 表示无秩；dᵢ ∈ ℕ ∪ {?}。
- rk ≤ W：dᵢ 即第 i 维，i ≥ rk 的列置 0。rk > W：第 W 维起都等于 d_{W−1}（复制列）。rk 与各维均无上界。
- 具名下标原子 dim(i) 只允许 i < W−1；同秩逐点原子（dims_eq、compat、static、维下界）在复制列上自动成立。
- 适用条件（经验成立，未证明）：只用同秩逐点原子，且每个秩组的否定原子 ≤ W 个时，“抽象上可满足 ⇔ 真实类型上可满足”。
- 修饰（12-12 补，与 MLIR 类型等同性一致）：vector 每维可伸缩标志 sᵢ∈{0,1}；memref layout = 恒等 | strided(t₀…, off)（tᵢ、off ∈ ℤ ∪ {?}，按列复制同 dᵢ）| 其他 affine_map（以文本标识）；memref 内存空间 ms、ranked tensor 编码 en（属性文本驻留为编号，0 = 无）。相容（compat）要求 vector 可伸缩标志逐维一致；SameOperandsAndResultType 与 cast 类规则要求有秩 tensor 编码相同。
- layout 补充（12-12 晚）：一般 affine_map 记 (lx 文本编号, ls 符号个数, lso)；lso=1 表示单结果线性式，其步长/偏移放在 tᵢ/off（含符号处为 ?），lx=0 表示由字段唯一确定的规范文本。strided 与 lso=1 的 memref 限 rk ≤ W（复制列无法表示互异的尾步长）。
- 元素：int(w ≤ 2²⁴−1, sign)、index、float(fmt)、complex、none；第三方类型为 ext(id, ve)，开放世界；ve 表示实现 VectorElementTypeInterface（可作 vector 元素，现仅 !llvm.ptr）。
- 函数类型（12-13）：fn(ni, no, i₀…i_{W−1}, o₀…o_{W−1})，输入、结果个数无上界，列表示同 dᵢ（个数 > W 时尾部复制第 W−1 列，未用列为 none）；列可为任意类型，包括函数类型（嵌套无界）。良构只约束第一层列（非函数良构类型或函数类型）：规则取用的列都等于某个值，值本身另有良构约束，故等价；递归写法会使 z3 在自由端口上沿嵌套发散。

### 12.2 原子（在 §2 之外新增）
| 原子 | 含义 | 来源（C++ verify） | 理论 |
|---|---|---|---|
| rk(t)=n / rk(t)=#ports | 秩等于常量或端口个数 | extract/insert、slice | Presburger |
| ndyn(t)=#ports | 动态维个数等于端口个数 | empty、splat、expand | Presburger（计数） |
| inbounds(t, o, s, st) | 静态时 oᵢ<dᵢ ∧ oᵢ+(sᵢ−1)stᵢ<dᵢ | verifyInBoundsSlice | Presburger（o/s/st 为属性常量） |
| rankreduce(exp, c) | c 由 exp 去掉若干 1 维得到 | isRankReducedType | Presburger（逐维展开） |
| concat(Ī, r, k) | 第 k 维求和，其余维相容 | ConcatOp::verify | Presburger |
| group(E, C, g) | C 第 j 维 = E 第 g_j 组维的乘积（含 ? 则 ?） | verifyReshapeLike | **非线性**（numel 的局部形式） |
| gather(S, I, R, dims) | 结果形状 = I[:-1] ++ S 去/留 dims | Gather/Scatter | 符号偏移拼接；现限 rk ≤ W |
| wchg(a, b, >/<) | 浮点宽度严格变宽/变窄 | checkWidthChangeCast | Presburger |
| i1same / signless | 已有原子的特例 | select、constant | 布尔/等式 |
| identity(layout) / nsym | 恒等布局 / layout 的符号个数 | verifyAllocLikeOp、realloc、view | 等式 |
| stridesOf(t) | getStridesAndOffset：恒等布局为行主序规范步长（内侧有 0 或 ? 维之后为 ?），strided/lso=1 取字段，否则失败 | cast、subview、transpose、collapse/expand | **非线性**（维的乘积） |
| canonicalIdentity(t) | canonicalizeStridedLayout 后为恒等（偏移 0、步长 = 规范步长、符号步长 ≤ 1） | type_cast、transpose | 同上 |
| lastUnitStride(t) | 步长可得且末步长 = 1 | vector.load/store | Presburger |
| sat×、sat+ | SaturatedInteger（? 吸收） | subview、collapse/expand | 非线性 |
| collapsedStrided / expandedStrided | 折叠/展开后的步长布局 | memref collapse/expand | 非线性 |
| rankReduceMask | 贪心去 1 维 + 按步长出现次数归属 | subview | Presburger（属性定秩后路径展开） |
| transfer(map, in_bounds) | 置换图投影、位宽整除（unsigned 回绕）、推断掩码 | vector.transfer_* | 线性 + 取模 |
| shifted(t, k) / ≃ | 去前 k 维；vector<1xT> 与 T 互容 | vector.extract 推断 | Presburger（符号偏移列） |
| ≡（区域） | 序列个数同、逐个相等：块参数、终结子操作数、结果 | scf.*、func.func | 等式 |
| inputs(f)/results(f) ≡ 端口组 | 函数类型的输入/结果序列与端口组逐个相等、个数相同 | func.call_indirect（TypesMatchWith）、func.constant（= 被引用 func 的 function_type，图给定） | 等式 |

### 12.3 属性
属性是图给定的参数（offsets、dim、reassociation、gather_dims 等）。签名对这些属性是一族公式，属性一旦定下，就只剩类型变量上的约束。属性未给定的 op 不进入词汇，记为缺口。

### 12.4 C++ verify 的入词汇方式
- 按 nfrules 组合子翻译（_tcast、_dim、_dps、_extract_slice、_insert_slice）：批量，不逐 op 手写。
- 组合子覆盖不到的，按共用的 C++ 校验函数分族，用 12.2 的原子写成规则（OPRULE、DECLRULE、XATOM：ODS 内 C++ 片段；EXTRARULE：符号引用取得的类型）。这是**人工归类**，不是从 C++ 自动导出（12-12 试过对 cppverify 解释器做符号执行，限秩 3 时 6 个 memref op 仅过 2 个，放弃）。
- 区域 op：区域结构（块数、块参数个数、终结子名与操作数个数）由图给定，块参数与终结子操作数是 Φ 的额外端口；终结子是区域内的节点，自带签名。
- 入词汇（12-13，model/signatures/*.txt，dev/sig/gen_split.sh 逐 op 生成）：arith 51、tensor 21、vector 39、memref 32、scf 12、func 5，缺口 0（属性、区域结构取一个实例；带属性、区域的 op 的签名是对实例参数的一族公式）。逐 op 差分（MLIR 9bae84b0 为预言机）是样本检验，非证明。
- facts 中标“(未判定)”的种类：z3 在该查询上超时（非线性 numel 等），既未证可取也未证不可取。

### 12.4.1 复合 op 签名（model/compsym.py，入口 odscomp.symbolic）
- 复合签名表：model/signatures/composite.txt 由 model/gen_compsig.py 从 model/signatures/composite/*.mlir 生成（每文件一个 func.func，函数体即图；端口 = 入口块参数 + 被 return 的值）。再组合：compsym.register(名, Sig, 输入数) 后，图中该名的节点取其 Sig 的公式（端口代换为实参，内部 ∃ 变量换新名）；抽查 dev/sig/recomp_test.py（castadd 两次组合，72 组端口类型与内联展开后 MLIR 判定一致，样本检验）。
- 说明文本中 $k 指 ODS 第 k 个端口组（多值组写成元组，空组 ∅），#$k 为该组个数（12-13 修正：此前按去重后的值编号，多值组时错位）。
- 输入与 odscomp.derive 相同（irimport 节点图 + 端口）；各节点签名取自同一词汇（sigform.phi_g），内部值经等式代换消去，余下者为 ∃；输出端口上的原子合取，与 model/signatures 同格式（show），最大范围 facts、成员判定 admits 由 z3 求得。区域内的块参数、结果、终结子操作数按内部值处理。
- 语料差分（model/compsym_test.py，参数 `<目录> 3 2`：MLIR 自带测试中 1–3 个连续 op 的切片，端口取原类型与变异类型；12-13 重跑）：

  | 目录 | 切片 | 原类型实例（误拒） | 变异实例（误拒/漏判） | 未译切片 |
  |---|---|---|---|---|
  | Arith+Tensor | 1774 | 1770（0） | 2769（0/0） | 78 |
  | Vector | 1742 | 1732（0） | 2541（0/0） | 8 |
  | MemRef | 492 | 492（0） | 724（0/0） | 96 |
  | SCF+Func | 581 | 581（0） | 110（0/0） | 18 |
  | Math+Index+Complex | 799 | 799（0） | 988（0/0） | 0 |
  | Linalg+Affine（8 个测试文件） | 399 | 399（0） | 551（0/0） | 2 |

  样本检验，非证明。前一版写的“约 5,300 / 7,300 例”未核实，以此表为准。未译多为切片中的他方言 op（affine.apply/load 的 C++ verify、linalg.unpack、nvgpu）、秩 > W、可变端口分组不定。区域 op 的差分见 dev/sig/sigreg_diff.py。Math/Index/Complex 一轮查出 complex.constant 无类型后缀的 value（MLIR 默认整数 i64、浮点 f64）被误拒，已修；Linalg+Affine 两个未译切片含 bufferization.to_tensor（非目标方言）。
  vector.mask 含被包裹 op 的差分（sigreg_diff，SR_ONLY=vector.mask，每类 5 个取样 + 2 个扰动）：包裹 reduction、transfer_read（含/不含 passthru）不一致 0；reduction 带 passthru 模型与 MLIR 均拒。transfer_read 源元素为 vector 时，MLIR 22 的 MaskOp verify 断言崩溃（不带 mask 时 MLIR 接受）；模型按 C++ 规则判可，崩溃单列不计入不一致（默认取样 14 例皆崩溃；SR_SCALAR_EL=1 避开该域后 0 崩溃）。前端应避免生成该组合。
- 该差分查出并修正：i0 被排除；语境外他方言类型（如 !llvm.ptr）不能作 tensor 元素；affine_map 规范判定依赖项序；SaturatedInteger 乘法漏了 0 吸收（subview 偏移 0 被误判为 ?）；collapse/expand 中动态维当作 −1 参与步长乘法；源 layout 的 isIdentity 未含 1 维 strided<[1]>；collapse/expand 的空分组（0 维）；scalable.insert/extract 对可伸缩 vector 按最小长度判定。12-14 回归另修：vector.multi_reduction 源秩 > W 时结果尾列未约束（源复制列 d_{W-1} 平移后应等于结果对应列），曾过宽；linalg.broadcast 目标秩 > W 时源尾列同类问题（定向审查查出，已修）。审查范围：sigform 中按符号秩平移维下标的规则（vector.extract/insert/scan/multi_reduction/broadcast/bitcast、linalg.reduce/broadcast、gather/scatter、pack），其余未发现。

#### 内部值消去（phisym.Sig.project，12-13）
- 内部值被 Φ 蕴含等于某端口：代换。
- 由端口唯一定出：逐字段（种类、秩、各维、元素、布局/可伸缩/内存空间/编码）找常量或端口对应字段，合成类型项内联（如 `tensor<2x4xelt(%t), encoding(%bias)>`）；被 Φ 蕴含相等的可任选字段共用 ∃ 变量 εk。
- 端口摘要 Ψ：候选原子（种类、元素种类、位宽、秩、维的值/下界/{v,?}、端口间相等/元素/秩/形状/维相等）中取 Φ 蕴含者，删去冗余。
- 残余：端口上未被 Ψ 蕴含的原子；定不出的内部值仍留 ∃（如 tensor.cast 结果）。z3 检验 Ψ ∧ 残余 与 ∃内部值.Φ 等价（∀ 检验；未判定则如实标出）。
- 候选原子为固定词汇，属启发式；完整量词消去一般不可得。
- 等价的两个方向：Ψ 的每个原子都须经 z3 判定被 Φ 蕴含（Φ ⊨ Ψ）；另一方向由 ∀ 检验给出。种类枚举（含元素种类）不全时补“其他”，否则原子未必被蕴含（12-13 修正：此前种类原子未经蕴含判定，07_apply 的函数类型端口得到空析取，签名为假却标“精确”；12_memref_accum 漏了 memref 元素为 vector 的情形，MLIR 实测接受）。

### 12.5 缺口
- 各方言缺口见 model/signatures/<方言>.txt 末尾（12-13 六方言均为 0）；属性、区域结构未在图中给定的 op 节点不可推导（未译），如 func.constant 引用的 func 不在图中。
- group/numel、步长乘积非线性：维度都是符号时只能保留为未解释项，签名降为 S。
- 复合签名：带 2 个以上可变端口且无 SegmentSizes 的 op 分组不定（未译）；秩 > W 且尾维互异的类型不可表示。
- memref 元素只收语境内声明的他方言类型（保守，可能误拒）。
- gather、strided/lso=1 布局限秩 ≤ W；秩 > W 的 vector 末维减半（deinterleave）不可表示。
- W 是参数（环境变量 TYCOL_W，默认 8），不是秩上限：秩无界的端口仍按尾维复制表示。属性把秩定死为 r 的节点（collapse/expand 的 reassociation、slice 的 sizes、transpose 的 permutation 等）在 r 超出现行 W 时报 Untranslated('rank>W', r)，取 TYCOL_W ≥ r + 2 重跑即可译（12-13 实测：10 维 collapse_shape 在 W=8 未译、W=12 接受合法实例；不合法实例 MLIR 解析即拒）。代价是公式规模随 W 线性增长。上一条中“秩 > W 且尾维互异”“限秩 ≤ W”均指现行 W。
- 符号下标列（12-14）：规则中维下标含符号偏移（尾对齐广播、末维 bitcast/deinterleave、符号偏移拼接如 gather/scatter、降秩切片）时，列抽象只在各端口秩 ≤ W 时精确，秩 > W 时偏窄（误拒侧，可导出过强的端口摘要）。例：vector.broadcast 源 <3x5>、目标秩 10 在 W=8 下判不可满足。z3 序列可证蕴含但构造反例常 unknown，故不改表示，改为标注：受影响 op 由 sigform.SHIFT_OPS 自动收集，列于 model/signatures/rank_window.txt；复合签名含此类节点时末尾注“秩 ≤ W 时精确”。

- 不入模型（12-14 用户决定）：值来源约束不是类型规则，模型只取类型部分，MLIR 另行检查。包括 affine 的 dim/symbol 合法性（verifyDimAndSymbolIdentifiers、isValidDim、isValidSymbol：操作数须来自归纳变量、常量或顶层值，模型只要求 index 类型），linalg.index 的 dim < 循环数，pack 的 inner_tiles 取值（含 0）。另有：affine.delinearize/linearize 的 disjoint 谓词记为真；affine.parallel 的 map 操作数不足时报 Untranslated；cf.br/cond_br/switch 属 CFG 后继，不入图模型。

### 12.6 依赖与运行期补丁（12-13）
- 秩无界词汇路径（tycol、sigform、phisym、compsym、gen_opsig、gen_compsig）只依赖 model/vocab.py（常量表）与 ODS/nfrules 数据，不导入旧解释执行路径（concolic、lazy、symscalar、tyform）；后者对 cppverify 的运行期替换只作用于旧路径（odscomp.decide 等）。改动后六方言与复合签名文本逐字不变，phisym_test PASS，recomp_test 72 组 0 不一致。
- 早先披露的 cpregion monkeypatch、sigcpp 末尾补丁、sigreg 源码改写属已弃用的 C++ 源码符号执行路径（work/dev97、dev/sig/sigcpp.py），不在 model/ 的签名生成路径上。
- `!hark.fresh` 不是文本替换补丁：它是词汇里“另一个不同的他方言类型”的编号（vocab.FRESH），解码见证时以未注册类型呈现给 MLIR。
- sigform 读 cppverify.enum_classes() 取枚举属性的取值表（由 C++ 头文件解析的数据），不执行 C++ 代码。
- 仍属人工归类（注明来源 C++ 函数）：OPRULE、DECLRULE、XATOM、EXTRARULE。
