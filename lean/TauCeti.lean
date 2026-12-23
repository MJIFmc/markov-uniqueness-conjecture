/-
根模块:移植自 TauCetiProject/TauCeti(Apache-2.0)的 `TauCeti/NumberTheory/Markoff/*.lean`。
上游工具链为 v4.38.0-rc2,本工程为 v4.36.0,各文件的移植说明见文件头。
不属于 defaultTargets,用 `bash scripts/build.sh module TauCeti` 单独构建。
-/
import TauCeti.NumberTheory.Markoff.Basic
import TauCeti.NumberTheory.Markoff.Descent
import TauCeti.NumberTheory.Markoff.Coprime
import TauCeti.NumberTheory.Markoff.Tree
