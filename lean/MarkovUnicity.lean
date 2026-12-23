/-
根模块:移植自 mathdiscoveries/markov-unicity(Apache-2.0,上游自述"AI 生成、未经人类审稿")
的 `MarkovUnicity/*.lean`。只 import 已在本机核验通过的模块;每个子模块保留上游模块路径与
命名空间,便于分别构建、分别核验。移植说明见各子模块文件头。

与上游一致,`MarkovUnicity.Sanity`(非空性见证)与 `MarkovUnicity.Verify`(逐声明公理核对)
不被根模块 import;分别用
  `bash scripts/build.sh module MarkovUnicity.Sanity`
  `bash scripts/build.sh check lean/MarkovUnicity/Verify.lean`
核验。
-/
import MarkovUnicity.Basic
import MarkovUnicity.UnitaryBounds
import MarkovUnicity.CompanionWidth
import MarkovUnicity.GeneralizedMarkov
import MarkovUnicity.Bridge
