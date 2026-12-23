import Mathlib

/-!
# 与 google-deepmind/formal-conjectures 的陈述对照

出处:[`FormalConjectures/Wikipedia/MarkovNumbers.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MarkovNumbers.lean)
(Apache-2.0,Copyright 2026 The Formal Conjectures Authors)。
`IsSortedMarkovTriple`、`IsMarkovNumber` 照搬该文件的定义(只把 `IsMarkovTriple` 改名,
以免与本工程 `Conjecture.lean` 里的同名定义冲突);`DeepMindUnicity` 是其中
`markov_unicity_conjecture` 的陈述,去掉证明占位符后写成 `Prop`。本文件只放定义。

## 两者各说了什么

* 我们的 `MarkovUniquenessConjecture`(`Conjecture.lean`,排序形式):对任意正整数 `a` 和两个正整数解
  `(a, b, c)`、`(a, b', c')`,只要两个三元组都按 `c ≤ b ≤ a`、`c' ≤ b' ≤ a` 排序,就有
  `b = b' ∧ c = c'`。即"最大数 `a` 唯一"。
* 他们的 `DeepMindUnicity`:对每个马尔可夫数 `c`(即 `IsMarkovNumber c`:`c` 是某个排序三元组
  `(c, a, b)` 的最小位),**存在唯一**的有序对 `q = (q.1, q.2)` 使 `(q.1, q.2, c)` 是排序三元组,
  即 `q.1 ≤ q.2 ≤ c`,`c` 在**最大位**。原文:"every Markov number `c` is the largest entry of
  exactly one Markov triple `(a, b, c)` with `a ≤ b ≤ c`"。
  他们的 `∃! q, IsMarkovTriple q.1 q.2 c` 是在**排序三元组**上陈述的(他们的 `IsMarkovTriple`
  自带 `0 < x ≤ y ≤ z`),与我们的排序形式一致;差别只在 `∃!` 含存在性、前提是 `IsMarkovNumber c`。

## 差异

1. 存在性:他们是 `∃!`(存在加唯一);我们只说"给定两个解则相等",不提存在性。
2. 定义域:他们只对 `IsMarkovNumber c` 的 `c` 说话;我们对任意正整数 `a` 说话
   (对不是任何三元组最大数的 `a`,前提不成立,命题空真)。
3. 归一化的写法:他们把 `0 < x ≤ y ≤ z` 写进三元组定义;我们把 `0 < a`、`c ≤ b ≤ a`
   写成 `MarkovUniquenessConjecture` 的前提。
4. 他们的 `IsMarkovNumber` 用"最小位"定义,结论用"最大位";这两者之间的转换靠树结构。

## 需要但尚未证明的桥接(本文件不证明,也不声称成立)

* (B1 排序)任意正整数解经置换后是排序三元组。方程对称;`Conjecture.lean` 的
  `isMarkovTriple_swap` 与 `markov_uniqueness_unordered_iff` 已把"排序"与"无序"两种写法对齐。
* (B2 最大数 ⇒ 最小位)任意正整数解的最大数是某个排序三元组的最小位。
* (B3 最小位 ⇒ 最大数)若 `c` 是某排序三元组的最小位,则 `c` 是某个排序三元组的最大位。
  (B2)、(B3) 依赖 Vieta 变换、下降法与马尔可夫树结构(从 `(1,1,1)` 生成全部解),未证。
* 我们的排序形式加 (B3) 推出他们的形式;他们的形式加 (B2) 推出我们的排序形式。
  在 (B2)、(B3) 被证明之前,不能声称两边等价。

## 已废止的字面有序对版本

最初照用户原话写下的有序对版本(不要求 `b ≤ c`)是**假命题**,反例 `(5, 1, 2)` 与 `(5, 2, 1)`;
其反驳见 `StatementAlignment.lean` 的 `not_literal_ordered_statement`。
-/

namespace MarkovUniqueness

/-- 排序的马尔可夫三元组(DeepMind 版):`0 < x`,`x ≤ y ≤ z`,且 `x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z`。 -/
def IsSortedMarkovTriple (x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z

/-- 马尔可夫数(DeepMind 版):`n` 是某个排序三元组的最小位。
原文:"This is equivalent to `n` appearing anywhere in some Markov triple"。 -/
def IsMarkovNumber (n : ℕ) : Prop := ∃ a b : ℕ, IsSortedMarkovTriple n a b

/-- DeepMind 的 Frobenius 唯一性猜想(`markov_unicity_conjecture` 的陈述):
每个马尔可夫数 `c` 恰是唯一一个排序三元组 `(q.1, q.2, c)` 的最大位。 -/
def DeepMindUnicity : Prop :=
  ∀ c, IsMarkovNumber c → ∃! q : ℕ × ℕ, IsSortedMarkovTriple q.1 q.2 c

end MarkovUniqueness
