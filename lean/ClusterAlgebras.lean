/-
根模块:移植自 AxiomMath/ClusterAlgebras(Apache-2.0,https://github.com/AxiomMath/ClusterAlgebras)
的 Markov 三元组形式化。移植件于 2026-12-24 在本机(Lean v4.36.0 + mathlib fc4f59e)重新核验,
核验记录见 `evidence/axioms-clusteralgebras-2026-12-24.txt`。

* `ClusterAlgebras/Attr.lean` —— 上游的 `cluster_algebras` 属性(blob ea074c44)。
* `ClusterAlgebras/NumberTheory/MarkovTriples.lean` —— 上游 Markov 三元组、Vieta 变换、下降、
  Markov 定理(blob 7213f0ce)。
* `ClusterAlgebras/NumberTheory/MarkovTriplesBridge.lean` —— 本仓库新增:与
  `MarkovUniqueness.IsMarkovTriple a b c`(ℕ³ 形式)的一致性。
* `ClusterAlgebras/LICENSE` —— 上游仓库的 Apache-2.0 许可全文(blob 57bc88a1,逐字复制)。
-/
import ClusterAlgebras.Attr
import ClusterAlgebras.NumberTheory.MarkovTriples
import ClusterAlgebras.NumberTheory.MarkovTriplesBridge
