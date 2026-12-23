/-
根模块:移植自 google-deepmind/formal-papers(Apache-2.0)的
`PaperLib/NumberTheory/Markoff/{Coprime,Conjecture}.lean`(基于 D. Fisac, arXiv:2501.15550, CC BY 4.0)。
上游工具链为 v4.38.0-rc2,本工程为 v4.36.0,各文件的移植说明见文件头。
不属于 defaultTargets,用 `bash scripts/build.sh module PaperLib` 单独构建。

`PaperLib/MarkovUniquenessBridge.lean` 不是上游文件,是本仓库新增的桥接:
`Markoff.MarkovUniquenessConjecture`(上游的 ℤ 有序陈述)⟺ `MarkovUniqueness.MarkovUniquenessConjecture`
(本仓库规范陈述,ℕ,两个三元组都按 c ≤ b ≤ a 排序)。它只证明两种写法等价,不证明猜想。
-/
import PaperLib.NumberTheory.Markoff.Coprime
import PaperLib.NumberTheory.Markoff.Conjecture
import PaperLib.MarkovUniquenessBridge
