# 统一元模型核心设计（Unified Metamodel）

本规范定义面向**通用可视化编程、AI 推理驱动、以及未来形式化验证（Lean4）与多后端（MLIR / WASM）**的统一前端 IR 元模型。

> **设计原则**：模型本体是**独立、正交、声明式**的元模型，不是特定版本 MLIR C++ `verify()` 的逆向编译器。MLIR ODS 用于自动导入，MLIR verifier 用于离线差分审计与极少数长尾 Opaque 约束兜底。

---

## 1. 顶层对象与同构原则

每个操作统一表示为：
```text
Op = ⟨Schema, Impl⟩
Impl ::= Primitive(dialect, name) | Graph(G) | External(decl)
```

- **同构不变量**：可视化编辑器、AI、组合推导器、验证桥接器**只读 `Schema`**，不区分 `Impl` 是原生 op 还是用户/AI 自定义的复合 op。
- **嵌套等价**：复合 op 作为节点嵌入更大的图时，其约束语义与展开内联等价（并在降级时保持作用域与符号解析一致）。

---

## 2. 六维统一 Schema 与维度间有机交互

### 2.1 六维结构

| 维度 | 规范化内容 | 对应 MLIR 机制 |
|---|---|---|
| **1. Ports & Types** | 输入/输出端口组（`One / Opt / Var` + segment 绑定）、多态类型变量、类型/形状/布局约束 $\Phi_T$ | `TypeConstraint`、`Variadic/Optional`、`AttrSized*Segments` |
| **2. Attrs** | 严格分离 **Property（语义参数）** 与 **Metadata（可丢弃元数据，不进任何约束与语义）**；Property 具值域约束 $\Phi_A$，且可作符号变量参与其他维度 | `Properties` vs `DiscardableAttrs`、`AttrConstraint`、`DefaultValued` |
| **3. Regions & Structure** | 区域个数与种类（`SSACFG / Graph`）、块/终结子规则、CFG 后继、`IsolatedFromAbove`、`AutomaticAllocationScope`、统一区域数据流 `RegionFlow` | `RegionKind`、`Dominance`、`BranchOpInterface`、`RegionBranchOpInterface`、`LoopLike` |
| **4. Symbols** | 符号角色：`Definer(name, visibility, sym_sig)`、`Table`、`User(ref_attr → target_kind, expected_sig)` | `Symbol`、`SymbolTable`、`SymbolUserOpInterface` |
| **5. Effects & Semantics** | `MemoryEffects`（`Read/Write/Alloc/Free × Resource × Target`）、`Pure / Speculatable`、终止与 UB 边界、可选语义精化钩子（供改写与未来 Lean4 对接） | `MemoryEffectOpInterface`、`ConditionallySpeculatable`、`NoTerminator` |
| **6. Traits & Interfaces** | 按语义分为三类：**Derived**（由 1–5 维蕴含，自定义 op 自动获得）、**Parametric**（提供标准查询视图）、**Opaque**（长尾外部契约） | `NativeTrait`、`PredTrait`、`OpInterface`、`ExternalModel` |

### 2.2 维度间的 7 条有机交互

1. **`Attr → Ports`**：段长/计数属性决定变长端口组的实际切分与个数。
2. **`Attr → Types`**：语义属性（`reassociation`、`indexing_maps`、`offsets/sizes/strides`、`dim`、`predicate` 等）直接参数化 $\Phi_T(T, A)$。
3. **`Attr ↔ Symbols → Types`**：符号名、可见性、引用存于属性；符号表解析出的目标签名反向约束 `User` 节点端口类型（如 `func.call`）。
4. **`Region ↔ Types`**：`RegionFlow` 将父 op 端口、区域入口块参数、终结子操作数连成同一约束图，统一表达 `scf.*`、`linalg.generic`、`tensor.generate` 等，无需逐 op 特例。
5. **`Region ↔ Scope/Structure`**：`IsolatedFromAbove` 约束跨区捕获；`AutomaticAllocationScope` 约束内联栈帧保持与逃逸；`Graph` vs `SSACFG` 决定支配检查与副作用次序。
6. **`Types/Attrs/Regions → Effects/Caps`**：能力由多维共同决定（例：`Speculatable` = 无写/分配效应 ∧ 在当前类型/属性约束下无 UB）。
7. **`1–5 维 ↔ Traits/Interfaces`**：原生 op 从 Trait/Interface 展开约束到 1–5 维；复合 op 由图推出 1–5 维后反向派生 Derived Traits/Interfaces。

---

## 3. 声明式约束原语集与 Opaque 边界

### 3.1 类型域
- **标量**：`Int(width, sign)`、`Index`、`Float(fmt)`、`Complex(elem)`、`None`
- **容器**：`Shaped(kind ∈ {tensor, memref, vector}, shape, elem, mods)`
  - `shape` 为秩无界的符号维度序列（静态非负整数或动态 `?`）；
  - `mods` 覆盖 `scalable`（vector）、`layout/space`（memref）、`encoding`（tensor）。
- **函数与扩展**：`Fn(inputs → outputs)`、用户定义 `ADT/TypeDef`、`ExtType(id, interfaces)`。

### 3.2 核心声明式原语（本体）
原生 op（ODS 自动导入 + 跨方言通用机制）与自定义 op 共享同一套原语，分为四组：

| 组别 | 核心原语 | 性质与可判定性 |
|---|---|---|
| **A. 标量与种类** | `kind_of(t)`、`bitwidth(t)`、`sign(t)`、`elem_of(t)`、`implements(t, Iface)`、`width_order(t1, t2)` | 线性/有限域，可判定 |
| **B. 形状与秩** | `rank(t)`、`dim(t, i)`、`is_static(t)`、`shape_eq`、`shape_compat`、`broadcast_tail`、`slice_shape`、`rank_reduce`、`concat`、`permute`、`reshape_group` | 除 `reshape_group` / `numel`（非线性乘积）外，均为线性/结构代数 |
| **C. 布局与修饰** | `layout_identity(t)`、`strided_layout(t, strides, offset)`、`encoding_eq`、`memspace_eq`、`scalable_eq` | 步长乘积为非线性，其余为等式/线性 |
| **D. 跨维联动** | `seg_size(group, attr)`、`sym_sig(ref_attr, sig)`、`region_flow(edge, compat)`、`indexing_map(map_attr, ports)` | 桥接 Attr / Symbol / Region 与 Type |

### 3.3 Opaque 边界（长尾止损）
极少数依赖方言特化 C++ 算法、无跨方言抽象价值的校验（如特定硬件指令约束、非常规位宽回绕等），**不强行编入核心代数**，而是显式表示为：
```text
Opaque(id, dep_ports, dep_attrs, summary)
```
- 明确声明其依赖的端口与属性集合（用于增量失效分析、AI 提示、复合 op 依赖传播）；
- 前端/AI 视其为受控黑盒约束，落地 MLIR 时由 MLIR verifier 兜底；
- **原则**：绝不为 3% 的长尾特例引入破坏整体可解性或可读性的全局量词/C++ 编译器。

---

## 4. 自定义复合 Op 的全维度自动推导

给定实现图 $G = (V, E, P_{\text{in}}, P_{\text{out}}, A_{\text{lift}}, R)$：
- **属性策略**（可调整）：内部节点的语义 Property 默认按图内绑定值固定消去；用户/AI 可显式**提升（lift）**任意内部 Property 为复合 op 的公开参数，提升后该参数在所有使用点的约束自动合取进入复合 Schema。
- **元数据策略**：Metadata 仅附着透传，不参与推导。

### 4.1 六维同步推导规则

1. **类型与属性签名 $\Phi_{\text{comp}}(P_{\text{in}}, P_{\text{out}}, A_{\text{lift}})$**
   - 原始公式：$\Phi_{\text{raw}} = \exists T_{\text{int}}.\; \bigwedge_{v \in V} \Phi_v \wedge \bigwedge_{(u \to w) \in E} (T_u = T_w) \wedge \bigwedge_{\text{flow}} \Phi_{\text{flow}}$。
   - **主路径：代数化简与约束传播（面向前端交互与 AI，快且可读）**：
     1. 等式消元：由边等式和确定性推断（如 `InferType`、`SameOperandsAndResultType`）直接代换内部变量；
     2. 构造器拆解：将 `Shaped` 拆为 `(kind, rank, shape, elem, mods)` 独立传播与化简，消去多余的内部中间类型；
     3. 端口摘要投影：提取外部端口上的直接约束（最大允许种类、端口间相等/相容/广播关系、属性依赖关系）+ 最小残余（不可消去的 $\exists$ 与非线性项显式保留）。
   - **辅路径：受限求解器校验（按需）**：
     - 校验复合 op 是否存在合法实例化（避免导出永假签名）；
     - 若用户/AI 为复合 op 声明了更窄的接口签名 $\Phi_{\text{user}}$，校验 $\Phi_{\text{user}} \models \Phi_{\text{comp}}$；
     - 仅在可判定片段上求证，遇到非线性或 Opaque 残余明确返回 `Unknown` 而不伪造结论。

2. **结构与区域摘要**
   - `captures`：图内引用但未在图内定义的 SSA 值；`captures = ∅` ⇒ 满足 `IsolatedFromAbove`；
   - `needs_ssacfg`：内部含多块 CFG 或依赖支配关系的区域；
   - `alloc_scope`：内部含 `AutomaticAllocationScope` 分配时标记作用域需求，并检查分配值是否逃逸到 $P_{\text{out}}$。

3. **符号摘要**
   - 收集所有内部 `User` 节点引用的外部符号为 `free_syms`（含期望签名），作为复合 op 的符号使用义务。

4. **效应与能力**
   - 组合所有内部节点的 `MemoryEffects`；
   - 若某 `Alloc/Read/Write` 仅作用于图内局部且未逃逸的内部值，可局部消去（不泄露到外部 `MemoryEffects`）；
   - 由组合后的效应与 UB 边界自动派生 `Pure` 与 `Speculatable`。

5. **Derived Traits / Interfaces 自动赋予**
   - 依据推导结果自动检验并授予：`SameOperandsAndResultType`、`InferType`（输出可由输入与属性唯一函数化）、`Pure`、`IsolatedFromAbove`、`DestinationStyle` 等，使自定义 op 与原生 op 享有完全相同的优化与前端交互能力。

6. **Opaque 约束传播**
   - 若内部节点含 `Opaque(id, deps)`：若 `deps` 全为图内固定常量且可离线判定则消去；否则沿数据流将依赖映射到复合 op 的外部端口/提升属性，保留在复合 op 的 `Opaque` 列表中。

---

## 5. 面向未来的接口预留（只定边界，暂不提前实现）

1. **AI 消费接口**：`Schema` 直接序列化为紧凑的声明式结构（端口组、提升属性、原语约束表、效应、Derived Traits、Opaque 依赖），不暴露底层 SMT 编码细节。
2. **Lean4 形式化验证接口**：核心约束原语与精化关系（$\text{Sem}(src) \sqsubseteq \text{Sem}(tgt)$）保持纯代数、无副作用定义；未来可按原语逐条映射为 Lean4 命题与证明义务。
3. **多后端降级接口**：复合 op 支持透明内联（自动包裹作用域）、不透明函数调用、或 IRDL 身份导出；MLIR 与未来 WASM 仅通过降级契约与元模型耦合。

---

## 6. 与现有仓库资产的映射关系

- **直接复用/演进**：`odsjson` / `odssig`（ODS 导入）、`attrsig`（属性约束）、`symtab`（符号表）、`structure`（结构义务）、`phisym` / `compsym`（代数化简与复合推导思路）、`vocab`（常量表）。
- **降级为离线参考/审计工具**：`cppcomp` / `cppverify`（不再作为模型本体，仅在核对 MLIR 某方言 C++ 规则是否遗漏原语时离线参考）。
- **冻结/后续清理**：具体方言数值 JIT 测试与历史过时原型（待新核心原型跑通后统一收敛）。
