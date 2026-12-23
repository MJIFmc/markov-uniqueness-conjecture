# 目标与判据（Goal）

## G0 精确目标

**证明或证伪**下述命题，并在 Lean 4 中形式化（无 `sorry`，`#print axioms` 只含
`propext` / `Classical.choice` / `Quot.sound`）：

```lean
theorem markov_uniqueness
    (a b c b' c' : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c')
    (h1 : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c)
    (h2 : a ^ 2 + b' ^ 2 + c' ^ 2 = 3 * a * b' * c')
    (hs1 : c ≤ b ∧ b ≤ a) (hs2 : c' ≤ b' ∧ b' ≤ a) :
    b = b' ∧ c = c'
```

- 规范陈述以 `lean/MarkovUniqueness/Conjecture.lean` 为准；改动须同步本文件。
- 两个三元组都按 $c\le b\le a$ 排序（于是 $a$ 是最大数），用弱不等号，平局情形自然涵盖。
- **陈述对齐（已机检）**：若不排序、只要求 $a$ 最大并按有序对 $(b,c)$ 比较，字面命题为假：
  $(5,1,2)$ 与 $(5,2,1)$ 是反例（Lean 4.36.0，`#print axioms` 只有 `propext`；
  见 `lean/MarkovUniqueness/StatementAlignment.lean`）。
  不计 $b,c$ 次序的形式 $\{b,c\}=\{b',c'\}$ 与排序形式等价（`markov_uniqueness_unordered_iff`）。

## 里程碑

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| M1 | 建仓库、Lean 环境就绪（`lake build` 冒烟通过） | 已完成 |
| M2 | 文献核实：已发表定理清单、精确陈述与出处 | 进行中（经典部分完成） |
| M3 | 计算验证：$a\le N$ 范围内唯一性成立，$N$ 尽量大 | 已完成（10^300 树枚举；10^15 独立扫描） |
| M4 | 形式化基础：Vieta 变换、下降、Markov 定理（所有解由 `(1,1,1)` 生成） | 已完成（`ClusterAlgebras` 移植件，本机核验） |
| M5 | 已证特例的形式化（如 $p^k$、$2p^k$ 唯一） | 已完成（`MarkovUnicity` 移植件，本机核验） |
| M6 | 完整证明，或具体反例 | 待办 |

## 停止条件

- **证明**：根定理 `lake build` 通过，公理检查合格，源码中 `sorry` / `axiom` / `admit` / `native_decide` 零命中。
- **反例**：给出具体正整数三元组，脚本枚举 + Lean `decide` 双重核验。
- **两者都不可达**：保留最强的已机检部分结果，并写清精确缺口（缺哪条引理、已知方法卡在哪条定理）。

## 研究纪律

1. **先证据后结论**：能算就写脚本算，能查原文就查原文；搜索摘要不等于读过论文。
2. **断言分级**：定理 / 已验证（附命令）/ 待验证 / 猜想，四者不混用。
3. **失败也是产物**：被堵死的路线、缺失的引理、工具超时，分别记录并说明「什么新事实能重新打开它」。
4. **Lean 只认实际输出**：`lake build` 与 `#print axioms` 的输出；陈述对齐比证明通过更重要。
5. **数据位置**：中间产物写 `/tmp`；Lean 构建目录在 `/mnt/mldata/math/markov-lean`；不写 `/mnt/dsh`。
6. **仓库卫生**：不提交密钥、凭据、个人敏感信息；提交作者统一为 `MJIF <MJIFmc@163.com>`。
