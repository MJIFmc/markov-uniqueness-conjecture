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
