/-
-- 移植件:本文件于 2026-12-24 在本机重新核验(Lean v4.36.0)。
-- 上游仓库:https://github.com/AxiomMath/ClusterAlgebras (HEAD c597eceb9b394614005208ea9c62fd4cfff7b589, 2026-11-17)
-- 上游文件:ClusterAlgebras/Attr.lean,blob sha ea074c44cc7068dbf985b3a435ad85db10985203,许可 Apache-2.0
-- (上游仓库 LICENSE)。上游文件本身没有版权头;其余内容除下列三处外逐字保留:
--   * 删去首行 `module`;
--   * `public meta import Lean` 改为 `import Lean`;
--   * `public meta section` 改为 `section`。
-/

import Lean

/-!
# The `cluster_algebras` attribute

This file declares the attribute `cluster_algebras`, which takes a string literal and attaches it
to a declaration as a reference label. The attribute has no effect on elaboration.
-/

section

open Lean

/-- The attribute `cluster_algebras`, taking a string literal as the reference label of the
declaration it is applied to. -/
syntax (name := cluster_algebras) "cluster_algebras " str : attr

initialize Lean.registerBuiltinAttribute {
  name  := `cluster_algebras
  descr := "attaches a reference label to a declaration"
  add   := fun _ _ _ => pure ()
}

end
