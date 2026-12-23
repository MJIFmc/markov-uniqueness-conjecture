# MarkovUniqueness —— Lean 4 工程

马尔可夫唯一性猜想的 Lean 4 形式化。仓库里只放源码;编译产物与预编译的 Mathlib 放在构建目录
`/mnt/mldata/math/markov-lean`(同步副本,不要在那里编辑)。

## 1. 文件

| 文件 | 内容 |
| --- | --- |
| `lakefile.toml` / `lean-toolchain` / `lake-manifest.json` | 工程配置(包名 `MarkovUniqueness`,库 `MarkovUniqueness`,依赖 mathlib) |
| `MarkovUniqueness.lean` | 根模块,import 下列子模块 |
| `MarkovUniqueness/Conjecture.lean` | 规范陈述 `MarkovUniquenessConjecture`(排序形式)、无序形式 `MarkovUniquenessUnordered`、对齐引理,以及两者的等价定理 |
| `MarkovUniqueness/StatementAlignment.lean` | 已废止的"字面有序对"陈述 `LiteralOrderedStatement` 及其反驳 `not_literal_ordered_statement` |
| `MarkovUniqueness/RelatedStatements.lean` | google-deepmind/formal-conjectures 的陈述定义(只放 def)与对照说明 |
| `MarkovUniqueness/Smoke.lean` | 环境冒烟模块(根模块不 import,单独编译) |

## 2. 工具链与依赖

- Lean:`leanprover/lean4:v4.36.0`(Lean 4.36.0,commit `611c117bfaf7…`)。
- Mathlib:commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,连同 batteries / aesop / Qq /
  proofwidgets / plausible / importGraph / LeanSearchClient / Cli。
- 这些包是 2026-12-24 从 `/home/mjif/goldbach-work/lean/.lake/packages` 用 `rsync -a` **真拷贝**过来的
  (7.3 GB,153,970 个文件,非硬链接,原工程未被改动),**没有**走 `lake update` / `lake exe cache get`。
  所以 `.lake/packages` 里的 olean 是预编译好的,`lake build` 只编译本工程的模块。
- `lake` / `lean` 在家目录:`export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"`
  (`scripts/build.sh` 已自带)。

## 3. 构建

所有操作都通过仓库根目录的 `scripts/build.sh`(可执行,在任意目录调用均可):

| 命令 | 作用 |
| --- | --- |
| `scripts/build.sh` | `rsync -a --delete` 同步 `lean/` → 构建目录,预检 Mathlib 缓存,然后 `lake build`(只编默认目标 `MarkovUniqueness`,即根模块及其 import 的子模块) |
| `scripts/build.sh smoke` | 同步、预检后单独编译 `MarkovUniqueness.Smoke` |
| `scripts/build.sh axioms` | 构建后对根定理跑 `#print axioms`,写 `evidence/axioms-<YYYY-MM-DD>.txt`;再扫描 `lean/**/*.lean` 里的 `sorry` / `admit` / `axiom` / `native_decide` |
| `scripts/build.sh check <file.lean>` | 对仓库内单个文件跑 `lake env lean <文件>`(不同步、不构建) |

退出码:`0` 成功;`1` 构建/检查失败;`2` 用法或环境错误;`3` 公理检查不合格;`4` 源码扫描命中禁止记号。
失败时完整日志在 `/tmp/markov-lean-env/last-build.log`,stdout 只打印尾部 40 行;每次运行都会在
`/tmp/markov-lean-env/build-history.log` 追加一行(时间、模式、退出码)。

`axioms` 模式检查的根定理写在 `scripts/build.sh` 的 `ROOT_THEOREMS` 数组里;移植进来新定理后,
把定理名加进去。

实测耗时(2026-12-24,页缓存已热):

| 场景 | 耗时 |
| --- | --- |
| 无改动 | 11–17 s |
| 改一个模块(例如 `Conjecture.lean`) | 15–19 s |
| 删掉本项目 `.lake/build` 后重编全部 4 个模块 | 18 s |
| `check` 单个文件 | 2–3 s |
| `axioms`(含一次构建) | 约 12–16 s |

上表是页缓存已热时的数字。机器高负载(load ≈ 14)且 Mathlib 的 olean 不在页缓存时,
`axioms` 里 `lake env lean` 一步实测到过约 68 s(2026-12-24 00:20:13 → 00:21:21),
紧接着的两次重跑是 14 s 和 16 s。

### 不要做的事

- 不要在构建目录里编辑源码:下一次同步会被 `rsync --delete` 覆盖。源码只在仓库 `lean/` 里改。
- 不要 `lake build Mathlib`、`lake update`、`lake exe cache get`:会重编或替换 Mathlib,增量构建就没了。
  `build.sh` 在构建前会核对 `lean-toolchain` 与 mathlib commit(`EXPECTED_TOOLCHAIN` /
  `EXPECTED_MATHLIB_REV`),不一致就拒绝构建;还会用 `lake build --no-build Mathlib` 预检 trace,
  失败即中止,避免误触发重编。真要换 Mathlib 版本:同步改 `lean/lean-toolchain`、`lean/lakefile.toml`、
  `lean/lake-manifest.json` 和 `build.sh` 里的两个常量,并重新准备一份对应的预编译 Mathlib。
- `lake build` 会给每个模块生成 `ir/**/*.c`;本工程模块很少,体积可忽略。

### 一个常见的 warning

每个 `import Mathlib` 的文件在 v4.36 下都会有一条警告:
`imports 'Mathlib' from package 'mathlib', which is designed for use with the module system; consider adding 'module' to the start of this file`。
它只是提示,不影响构建。

## 4. 新增模块

1. 新建 `lean/MarkovUniqueness/<X>.lean`。
2. 在 `lean/MarkovUniqueness.lean` 里加 `import MarkovUniqueness.<X>`(否则 `lake build` 不编译它)。
3. 开发时用 `scripts/build.sh check lean/MarkovUniqueness/<X>.lean` 快速看报错。`check` 依赖上一次
   `build` 生成的 olean,所以改完被 import 的模块要先跑一次 `scripts/build.sh`。
4. 收尾必须 `scripts/build.sh axioms` 退出码为 0。

## 5. 陈述对齐原则

- 规范陈述是 `Conjecture.lean` 的 `MarkovUniquenessConjecture`(排序形式:两个三元组都按 `c ≤ b ≤ a` 排序)。
  改动它必须同步 `GOAL.md` 与本文件第 6 节。
- 每条"定理"都要能追溯到某个 def 的展开:`markov_uniqueness_iff`(展开成逐字等式形式)、
  `markov_uniqueness_of_conjecture`(定理形式)。后者以猜想本身为前提,只是写法对齐,不是对猜想的证明。
- `markov_uniqueness_unordered_iff` 是真定理(排序形式 ⟺ 无序形式),已完整证明。
- Lean 的结论只认 `lake build` 与 `#print axioms` 的实际输出;条件性结果要写明前提。
- `StatementAlignment.lean` 里的 `not_literal_ordered_statement` 反驳的是**已废止的字面有序对陈述**,
  不是对猜想的反驳。

## 6. 与 formal-conjectures 的陈述对照

出处:[`google-deepmind/formal-conjectures` 的 `FormalConjectures/Wikipedia/MarkovNumbers.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MarkovNumbers.lean)(Apache-2.0)。
定义照搬在 `RelatedStatements.lean`(`IsSortedMarkovTriple`、`IsMarkovNumber`、`DeepMindUnicity`)。

| | 我们(`MarkovUniquenessConjecture`) | DeepMind(`DeepMindUnicity`) |
| --- | --- | --- |
| 结论 | 两个解都按 `c ≤ b ≤ a` 排序时 `b = b' ∧ c = c'` | `∃! q : ℕ × ℕ, IsSortedMarkovTriple q.1 q.2 c` |
| 归一化 | 排序写在前提高提里 | 排序写在三元组定义里(`0 < x ≤ y ≤ z`) |
| 存在性 | 不提 | `∃!` 含存在性 |
| 定义域 | 任意正整数 `a` | 满足 `IsMarkovNumber c` 的 `c`(`c` 是某排序三元组的最小位) |

他们的 `∃! q, IsMarkovTriple q.1 q.2 c` 是在**排序三元组**上陈述的(他们的 `IsMarkovTriple` 自带
`0 < x ≤ y ≤ z`),与我们的排序形式一致;差别只在 `∃!` 含存在性、前提是 `IsMarkovNumber c`。

尚未证明的桥接引理(本工程未证,不声称成立):

- (B2 最大数 ⇒ 最小位)任意正整数解的最大数是某个排序三元组的最小位。
- (B3 最小位 ⇒ 最大数)若 `c` 是某排序三元组的最小位,则 `c` 是某个排序三元组的最大位。

(B2)、(B3) 依赖 Vieta 变换、下降法与马尔可夫树结构。我们的排序形式加 (B3) 推出他们的形式;
他们的形式加 (B2) 推出我们的排序形式。在 (B2)、(B3) 被证明之前,不能声称两边等价。
"任意正整数解经置换后是排序三元组"这一层已由 `isMarkovTriple_swap` 与
`markov_uniqueness_unordered_iff` 覆盖。

## 7. 目录约定

- 仓库 `/mnt/f/AI-math/markov-uniqueness/lean/`:源码(本目录)。
- 构建目录 `/mnt/mldata/math/markov-lean/`:同步副本 + `.lake/`(预编译 Mathlib 与本工程产物)。
- `/mnt/f/AI-math/markov-uniqueness/evidence/`:构建与检查日志(`smoke-build.log`、`axioms-<date>.txt`)。
- `/tmp/markov-lean-env/`:临时文件、失败日志、运行历史。不要写 `/mnt/dsh`。
