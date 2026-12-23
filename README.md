# 马尔可夫唯一性猜想（Markov Uniqueness Conjecture）

> **状态：开放问题。** 截至本仓库建立时，未见已核实（已发表或可机检）的证明或反例。
> 本仓库只收录研究记录与 Lean 4 形式化；每条结论按
> **「定理 / 已验证（附命令）/ 待验证 / 猜想」** 分级标注，不把数值证据当证明。

## 命题

设 $(a,b,c)$ 与 $(a,b',c')$ 都是

$$x^2+y^2+z^2=3xyz$$

的正整数解，两个三元组都按 $c\le b\le a$、$c'\le b'\le a$ 排序（于是 $a$ 是最大数）。则

$$b=b',\qquad c=c'.$$

也就是说：**每个 Markov 数作为有序三元组的最大元素只出现一次。**

> **陈述对齐（已机检）**：若不排序、只要求 $a$ 最大并按有序对 $(b,c)$ 比较，字面命题为假：
> $(5,1,2)$ 与 $(5,2,1)$ 是反例（Lean 4.36.0 核验，见 `lean/MarkovUniqueness/StatementAlignment.lean`）。
> 不计 $b,c$ 次序的形式 $\{b,c\}=\{b',c'\}$ 与排序形式等价（`markov_uniqueness_unordered_iff`）。

Lean 中的精确陈述见 `lean/MarkovUniqueness/Conjecture.lean`（以该文件为准）。

## 当前进展（2026-12-24）

**猜想仍未解决。** 下面这些内容已机检（`lake build` 退出码 0；公理仅 `propext` / `Classical.choice` /
`Quot.sound`；零 `sorry` / `axiom` / `native_decide`）：

| 内容 | 位置 |
| --- | --- |
| Vieta 变换、最大坐标下降、Markov 定理（所有解由 `(1,1,1)` 生成） | `lean/ClusterAlgebras/`（移植自 AxiomMath） |
| Markov 图连通且是树 | `lean/TauCeti/`（移植自 TauCetiProject） |
| $p^k$ 与 $2p^k$ 唯一；碰撞的酉分解；mod-48/96 碰撞界 | `lean/MarkovUnicity/`（移植自 mathdiscoveries/markov-unicity，**AI 生成、未经人类审稿**） |
| 与 formal-papers 的猜想陈述等价；与上游 Frobenius 形式等价 | `lean/PaperLib/`、`lean/MarkovUnicity/Bridge.lean` |
| 下降 $0<3bc-a\le b$（等号仅 `(2,1,1)`）；第二大元素 ≤ 最大元一半 | `lean/MarkovUniqueness/Collision.lean` |
| 碰撞交叉：$c'<c\Rightarrow b<b'$ 且 $-b<3(c'b'-cb)<b'$（本仓库新引理） | 同上 |
| $a\mid(cb'-c'b)\Rightarrow$ 两三元组相等 | 同上 |
| Pell–Markov 字典与有限判据：**猜想 $\iff$ 对每个 $R>0$，$K^2-(9R^2-4)J^2=-4R^2$ 在 $0<J$、$J^2(3R-2)\le R^2$ 内至多一解** | `lean/MarkovUniqueness/PellDictionary.lean` |
| Frobenius 恒等式、无混合符号分支、间隙关系 $y'-y>x-x'$、窗口整数形式 | `lean/MarkovUniqueness/Identity.lean` |
| 间隙核心恒等式 $\gamma(3ma+2b)=S_J(b^2-a^2)$、$4(b^2-a^2)^2\ge27a^2m$、$b\ge a+2$、G9′ | `lean/MarkovUniqueness/Gap.lean` |
| 特征根区间界 $(3-\sqrt5)/2<u/a<\sqrt2-1$（多项式形式 $(3a-2u)^2<5a^2\ \wedge\ (u+a)^2<2a^2$，全程整数运算） | `lean/MarkovUniqueness/CharRoot.lean`、`CharRootUpper.lean` |
| 区间界的碰撞推论：$R<0.03225z$，$S\ge32$（奇）/ $\ge16$（偶），奇碰撞时 $z\ge320$ | `lean/MarkovUniqueness/CollisionBound.lean` |

尚未形式化、但有 agent 证明的结论（引用时须带此标签）：

- 特征根区间界 $(3-\sqrt5)/2<u/z<\sqrt2-1$（最佳；Bombieri 2007，Expo. Math. 25(3)，App. B Lemma B.1；
  独立证明，已逐行复核）。**上下界均已机检**；
- 无局部障碍（纯 p-adic 方法不可能证唯一性）；
- 碰撞的理想论刻画与 NE-sign（奇 $z$）；
- Frobenius 恒等式的无混合符号分支、平方整除条件。

已审计并**否定**的声称证明：Gore arXiv:2506.04299v2、Riedel arXiv:1208.4032v12（见 `notes/audit-*.md`）。

精确缺口、方向排序与失败路线见 `notes/ROADMAP.md`。

## 目录结构

| 路径 | 内容 |
| --- | --- |
| `GOAL.md` | 精确目标、里程碑、停止条件、研究纪律 |
| `notes/` | 思路、引理、开放问题、失败路线、计算实验记录、进度日志 |
| `literature/` | 文献核实记录（每条给链接与核实等级） |
| `lean/` | Lean 4 工程源码（构建产物不在仓库内，见 `scripts/build.sh`） |
| `scripts/` | 构建、同步、计算实验脚本 |
| `evidence/` | `lake build` 日志、`#print axioms` 输出等可复核证据 |

## 本机核验

```bash
bash /mnt/f/AI-math/markov-uniqueness/scripts/build.sh          # 同步源码并 lake build
bash /mnt/f/AI-math/markov-uniqueness/scripts/build.sh axioms   # 构建 + 公理检查
python3 /mnt/f/AI-math/markov-uniqueness/scripts/certify/certify_collision.py --markov 1e12   # 碰撞排除检验器
```

Lean 工具链与 mathlib 版本见 `lean/lean-toolchain` 与 `lean/lake-manifest.json`。

## 断言分级

| 标签 | 含义 |
| --- | --- |
| 定理 | 有完整证明，且已发表/已核实，或已在 Lean 中机检 |
| 已验证 | 机器核验过（附命令与输出），但不是一般性定理 |
| 待验证 | 有论证或出处，但尚未逐行核实 |
| 猜想 | 仅有直觉、类比或数值支持 |

## 安全说明

- 仓库内**不包含**任何 API 密钥、账号凭据或个人敏感信息。
- 推送时由 `scripts/git-credential-github.sh` 在运行时从本机凭据库读取令牌，令牌值不落盘到仓库或 `.git/config`。
- 提交作者：`MJIF <MJIFmc@163.com>`。
