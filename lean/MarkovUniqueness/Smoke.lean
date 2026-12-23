import Mathlib

/-!
# 环境冒烟模块

只用来确认构建目录里预编译的 Mathlib 缓存可用。根模块不 import 本文件;
用 `scripts/build.sh smoke` 单独编译。
-/

namespace MarkovUniqueness

/-- 冒烟测试:用到一个 Mathlib 定理。 -/
theorem smoke (n : ℕ) : n + 0 = n := by simp

-- 冒烟测试(公理闭包非空):用到 `Real.sqrt` 与 `Real.sq_sqrt`,
-- `#print axioms` 应报告 propext / Classical.choice / Quot.sound,
-- 便于确认公理检查确实在报告依赖。
theorem smoke_real : ∃ x : ℝ, x ^ 2 = 2 := ⟨Real.sqrt 2, Real.sq_sqrt (by norm_num)⟩

end MarkovUniqueness
