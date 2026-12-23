# 审计:Riedel 声称的 Markov 唯一性证明(arXiv:1208.4032)

审计人:agent `audit-riedel`(任务板 task-12)。日期:2026-12-24。
本文件只依据原文(LaTeX 源)与本人自己的推演/脚本;不含"因未被接受而先入为主"的判断。

**一句话结论:该证明不成立,卡在 Lemma 7.2 的证明(第 6362–6371 行"唯一分解 ⟹ ⟨α⟩ = ∏Ẍ²"这一步不合法)。**
Lemma 7.2 本身(对 r ≥ 2 个不同素因子的情形)等价于唯一性猜想本身,因此这一步就是猜想的全部实质内容,文章在此处"证明"了它自己需要的东西。

---

## 1. 书目信息与版本历史

### 1.1 arXiv:1208.4032(现行版本 v12)

[已验证(附命令)] 抓取命令与结果:

```
curl -sS -L -A "$UA" -o abs1208.html "https://arxiv.org/abs/1208.4032"          # HTTP 200, 38972 B
curl -sS -L -A "$UA" -o 1208.4032v12.tar.gz "https://arxiv.org/e-print/1208.4032v12"  # HTTP 200, 62874 B
tar xzf 1208.4032v12.tar.gz   # 单文件 main.tex(TeXmacs 导出),291099 B,8421 行
```

| 项 | 内容 |
|---|---|
| 标题 | On the Markoff Equation |
| 作者 | Norbert Riedel |
| 分类 / MSC | math.NT;11D25, 15A36 |
| 期刊出处 | 无(abs 页无 journal-ref,无 DOI) |
| 摘要末句(原文) | "…it will be shown that the largest member of such a triple determines the other two uniquely. **This answers a question which has been open for 100 years.** The solution of this problem will be obtained in the course of a broader investigation of the Markoff equation by means of 3x3 matrices." |

版本历史(abs 页 `div.submission-history`,逐条抄录):

| 版本 | 日期(UTC) | 大小 |
|---|---|---|
| v1 | Mon, 20 Aug 2012 15:05:47 | 51 KB |
| v2 | Mon, 1 Apr 2013 10:21:39 | 52 KB |
| v3 | Wed, 15 May 2013 17:39:35 | 52 KB |
| v4 | Mon, 8 Jul 2013 17:35:21 | 53 KB |
| v5 | Sun, 13 Oct 2013 21:23:28 | 50 KB |
| v6 | Sun, 20 Oct 2013 13:37:31 | 50 KB |
| v7 | Mon, 25 Nov 2013 19:11:53 | 53 KB |
| v8 | Sun, 12 Jan 2014 14:59:52 | 53 KB |
| v9 | Mon, 15 Dec 2014 18:50:40 | 58 KB |
| v10 | Fri, 6 Feb 2015 20:16:28 | 59 KB |
| v11 | Sat, 5 Sep 2015 12:30:49 | 59 KB |
| v12 | Thu, 25 Aug 2022 14:25:51 | 61 KB |

### 1.2 arXiv:0709.1499(前身,已撤回)

[已验证(附命令)] `https://arxiv.org/abs/0709.1499` 页面原文:

- 标题:Markoff Equation and Nilpotent Matrices;作者:Norbert Riedel;MSC 11D25, 15A36。
- 撤回声明(页面顶部,原文):**"This paper has been withdrawn by Norbert Riedel"**;dateline:"[Submitted on 10 Sep 2007 (v1), last revised 29 Mar 2013 (this version, v7)]"。
- Comments 字段(原文):**"Most of the (correct) portion of this paper has been incorporated into the paper "On the Markoff equation" (arXiv:1208.4032)"**。
- 版本:v1 2007-09-10、v2 2007-09-13、v3 2007-12-04、v4 2008-08-05、v5 2009-03-12、v6 2009-07-28、**v7 2013-03-29(1 KB,withdrawn)**。
- v7 的 e-print 与 PDF 均已下线(`https://arxiv.org/e-print/0709.1499v7`、`https://arxiv.org/pdf/0709.1499v7` 均返回 HTTP 404);v6 源可取(`e-print/0709.1499v6`,HTTP 200,`main.tex` 51782 B)。v6 摘要同样声称:"…it will be shown that the largest member of such a triple determines the other two uniquely. This answers a question which has been open for almost 100 years." v6 的 Theorem 在其 `main.tex` 第 81 行起。

### 1.3 主定理的原文精确陈述

[已核实-原文] `src1208/main.tex` 第 89–98 行(Introduction,无编号,原文照录,TeXmacs 标记已还原):

> **Theorem**  Given two triples of positive integers, (a₁, b₁, c₁) and (a₂, b₂, c₂), such that
> a_k < b_k < c_k, and a_k² + b_k² + c_k² = a_k b_k c_k, k ∈ {1, 2},
> it follows that c₁ = c₂ implies a₁ = a₂ and b₁ = b₂.

说明:这里用的是缩放后的方程 a²+b²+c² = abc(第 177–184 行:a = 3𝔞, b = 3𝔪, c = 3𝔠),与本项目的 x²+y²+z² = 3xyz 等价(除以 9)。严格不等号排除了 (1,1,1)、(1,1,2)(缩放后 (3,3,3)、(3,3,6)),与猜想的 c ≤ b ≤ a 形式在这两个退化三元组之外等价。

---

## 2. 证明结构地图

[已核实-原文] 文章自己的"读者指南"(第 152–157 行):

> "Since a combination of Lemma 4.11 and Lemma 4.12 ensures the crucial divisibility property employed in the proof of Proposition 5.1, it suffices to go through these two lemmas before proceeding directly to Section 5."

第 131–138 行说明第 7 节分两步证明主定理:第一步用二次域素理想唯一分解得出"同 𝔪 的两个 Markoff 形式(Properly or improperly)等价";第二步用第 6 节的形式化推出唯一性。

依赖链(行号指 `main.tex`):

| 环节 | 编号 / 行号 | 作用 | 是否有证明 |
|---|---|---|---|
| 整除性 | Lemma 4.11(2901)、Lemma 4.12(2958) | 𝔪² 整除 Z^adj 𝒜 的第一列 | 有(短证明;4.11 的**陈述**有符号笔误,见 §3.1) |
| 第 5 节 | Lemma 5.2(3170)、5.3(3216)、5.4(4027)、5.5(4087)、5.6(4132)、5.7(4165)、又一个"5.7"(4433,编号重复)、Prop 5.8(4505)、Cor 5.9(4692) ⟹ **Prop 5.1**(3073) | Frobenius 型恒等式 (5.4) | 有(约 1100 行多项式恒等式推导) |
| 第 6 节 | Lemma 6.1(4813)、Prop 6.2(4995)、**Prop 6.3**(5168)、**Prop 6.4**(5487)、**Prop 6.5**(6088) | 约化形式圈含两个对称形式;Markoff 数的刻画;(6.31) 可解且形式 H_a 等价于 G_a | 有 |
| 第 7 节第一步 | **Lemma 7.1**(6276)、**Lemma 7.2**(6322) ⟹ Cor 7.3(6405) ⟹ **Prop 7.4**(6443) | 理想类 [−𝔼] 中范数 𝕞² 的理想只有一对共轭 ⟹ 表示 𝕞 的形式类只有 [𝔽] 与 [𝔽̄] | 7.1 有(**但偶数情形的"iff"写法不准确**);**7.2 的证明有致命缺口**;7.3、7.4 依赖 7.2 |
| 第 7 节第二步 | **Cor 7.5**(6530)(由 6.3 + 6.4 + 7.4)、**Prop 7.6**(6557)(由 6.5 + 7.5)⟹ Theorem(第 6910–6912 行) | 线性丢番图方程 Ax + By = C 在 \|x\| < \|B\|/2 内至多一解 | 有(条件于 7.4) |
| 第 8–11 节 | 8.1–8.4、9.x、10.1–10.2、11.1 | "不必然对证明不可或缺"的补充 | — |

关键引理的原文陈述(照录):

- **Lemma 7.1**(6276–6277):"If q is a proper factor of 𝕞, then −q² cannot be represented by 𝔼."
- **Lemma 7.2**(6322–6327):"If 𝒥₁ and 𝒥₂ are ideals belonging to the ideal class corresponding to [−𝔼], such that N(𝒥₁) = N(𝒥₂) = 𝕞², then either 𝒥₁ = 𝒥₂ or 𝒥₁ = 𝒥̄₂, where 𝒥̄₂ denotes the conjugate ideal of 𝒥₂."
- **Prop 7.4**(6443–6447):"If 𝔾 is a form of discrminant Δ which represents 𝕞 properly, such that [𝔾]² = [−𝔼], then there is only one other form sharing these two properties, namely the opposite form Ḡ. Hence, {𝔾, Ḡ} = {𝔽, 𝔽̄}."
- **Prop 6.5**(6088–6109):"Let (𝔞, 𝔪, 𝔠) be a Markoff triple such that 𝔪 is dominant, and let 𝔟 = 3𝔞𝔠 − 𝔪. Then the system of diophantine equations (6.31) p² + q² = 𝔟², u² + v² = 9𝔞² − 4, pu + qv = −2𝔞 has a solution with the following two properties: (a) At least one of the two integers u, v is even. (b) If u is even, the form H_a(s,t) = (u/2)s² + vst − (u/2)t² is equivalent to a form G_a(s,t) = (1 + 3fg)s² + 3(f² − g²)st + (1 − 3fg)t². A similar statement holds if v is even. The claim of this proposition is also valid if the Markoff number 𝔞 in (6.31) is replaced by 𝔠."

---

## 3. 逐条核验

脚本与原始输出均在 `/tmp/markov-audit-riedel/`(`sym_411_412.py`、`num_checks.py`、`num_checks2.py`、`omega_table.py`、`search_gap.py`、`search_gap2.py`)。

### 3.1 Lemma 4.11 — 陈述有符号笔误,所用推论成立

[已验证(附命令)] `python3 /tmp/markov-audit-riedel/sym_411_412.py`:

```
F(n)F(-n) - [c^2(n^2+1)^2 - (9c^2-4)m^2n^2] = -4*n^2*(A^2 + M^2 + C^2 - 3ACM)      (= 0)
F(n)F(-n) - [c^2(n^2+1)^2 + (9c^2-4)m^2n^2] = -4A^2n^2 + 12ACMn^2 - 18C^2M^2n^2 - 4C^2n^2 + 4M^2n^2   (≠ 0)
witness (A,M,C)=(1,5,2), n=1: F(1)F(-1) = -784 | minus-version: -784 | plus-version (as stated): 816
```

判定:**陈述(2902–2903 行)中的"+"号是错的**(反例:(𝔞,𝔪,𝔠) = (1,5,2),n = 1,−784 ≠ 816);证明最后一行(2921 行)写的是正确的"−"号,属笔误,不影响后文(后文只用整除性;由正确恒等式与 gcd(𝔠,𝔪) = 1,𝔪² ∣ F(n)F(−n) ⟺ 𝔪 ∣ n²+1)。

[已验证(附命令)] Lemma 4.10/4.11 的整除推论("q² ∣ F(n),p² ∣ F(−n)",第 2949–2952 行)在 23 个主导三元组、69 组参数上全部成立(`num_checks2.py`:"tested 69 times, failures 0")。

### 3.2 Lemma 4.12 — 成立

[已验证(附命令)] `sym_411_412.py`:在 Markoff 关系 a² + c² + m² = acm(第 4 节记号 m = ac − b)下,

```
c*E3 - a*E1 + 2m^2 alpha      = 2*alpha*(a^2 + c^2 + m^2 - a*c*m)
E2 + a*E1 - m^2(alpha + l/3)  = 0   (代入 b = ac - m 后被 Markoff 关系整除)
```

即证明中两条观察(2965–2971 行)均正确。

### 3.3 Prop 5.1 — 数值验证通过,符号证明未逐行复核

[已验证(附命令)] `python3 /tmp/markov-audit-riedel/num_checks.py`:对 max ≤ 20000 的全部 23 个主导三元组 (𝔞, 𝔪, 𝔠)(𝔪 主导)、全部满足 𝔠k_m − 𝔪k_c = 𝔞 且 k_m² ≡ −1 (mod 𝔪)、k_c² ≡ −1 (mod 𝔠) 的参数,以及平移族 k(x) = k + 𝔪x 等(t = −2..2):

```
[Prop 5.1] tested 115 parameter sets, identities hold in 115
  failures of (5.4): 0 []
  triples with no (k_m,k_c): 0 []
```

(5.4) 的四条恒等式全部成立,𝔞 ∣ k_a² + 1 亦全部成立。
[待验证] Lemma 5.2–5.7 的约 1100 行多项式恒等式推导未逐行复核(它们是纯多项式恒等式,可由 CAS 机械验证,但本次未做)。

### 3.4 Lemma 6.1 — 成立

[已验证(手算)] Ψ([[1,0],[r,1]]) 把 (x, y, z) 变为 (x, xr + y, xr² + 2yr + z);二次多项式 xr² + 2yr + z 的极值为 (xz − y²)/x = 1/x,与 x 同号;另一生成元同理。证明(4839–4842 行)正确。

### 3.5 Prop 6.2 / 6.3 / 6.4 / 6.5 — 只读了陈述与证明开头

[待验证] 这四个命题的证明未逐行复核。Prop 6.3 的充分性用 Fricke 恒等式,必要性引 Frobenius;Prop 6.4 用 Pythagorean 四元组参数化与二次形式约化;Prop 6.5 的证明(约 5700–6082 行)用到 Prop 5.1 的恒等式。它们都在 Lemma 7.2 之前,但不依赖 7.2。

### 3.6 Lemma 7.1 — 结论成立;偶数情形的"iff"写法不准确但不影响论证

原文证明(6281–6289 行)第一句:"The identity 𝔼(x, y) = −𝕞² holds for some integers x and y if and only if (x, y, 𝔪) is a Markoff triple."

- 𝔪 奇:Δ = 9𝔪² − 4,窄主形式 𝔼 = (1, −3𝔪, 1)(与 (1, 1, (5 − 9𝔪²)/4) 正常等价),𝔼(x, y) = −𝔪² ⟺ x² + y² + 𝔪² = 3𝔪xy。[已验证(手算)]
- 𝔪 偶:𝕞 = 𝔪/2,Δ = 9𝕞² − 1,𝔼 = (1, 0, −Δ/4)。此时 𝔼(X, y) = −𝕞² 对应的三元组是 **(x, y, 𝔪),x = 2X + (3𝔪/2)y**,而不是 (X, y, 𝔪)。例:𝔪 = 2 时 𝔼(7, 5) = 49 − 50 = −1,但 (7, 5, 2) 不是 Markoff 三元组,(29, 5, 2) 才是。[已验证(手算)] 故原文的"iff"在偶数情形按字面是**假**的。
- 证明实际只用到"𝔼 表示 −𝕞² 必为本原表示"。这一条在两种奇偶下都成立:奇数情形由三元组两两互素;偶数情形由 y 必为奇数(mod 16 论证:Δ/4·y² − 𝕞² = X² 无解,若 y 偶)与 gcd(2X + (3𝔪/2)y, y) = 1。[已验证(手算)]

[已验证(附命令)] `python3 /tmp/markov-audit-riedel/omega_table.py` 末行 + `num_checks2.py`:

```
[Lemma 7.1] proper divisors q tested: 40 ; q with a solution E(x,y)=-q^2 (|y|<=3000): 0
[Lemma 7.1] solutions of E(x,y)=-mbar^2 with |y|<=3000: 216 ; improper (gcd>1): 0
solutions of E(x,y)=-mbar^2 (|y|<=3000) over the first 23 Markov numbers: 216 ; matching a positive Markov triple: 216 ; not matching: 0
```

判定:**Lemma 7.1 成立**(有界搜索不是证明;证明由上面的手算论证给出)。

### 3.7 Lemma 7.2 — 证明中的关键推理不成立(见 §4)

### 3.8 Cor 7.3 / Prop 7.4 / Cor 7.5 / Prop 7.6

- [待验证] Cor 7.3、Prop 7.4 依赖 Lemma 7.2,因此**未被证明**。
- [已验证(手算)] Prop 7.6 的线性丢番图论证(6636–6873 行)本身正确:"Ax + By = C 在 |x| < |B|/2 内至多一解";|u_a| ≤ |v_a| 时 |v_a| ≥ √((9𝔪² − 4)/2) > 2𝔪(𝔪 ≥ 5);|p_a| ≤ 𝔞 < 𝔪 < |v_a|/2。两处参数对应表(6.5 的 (𝔞, 𝔪, 𝔠) ↦ (𝔪, 3𝔪𝔠 − 𝔞, 𝔠) 与 (𝔪, 3𝔪𝔞 − 𝔠, 𝔞))核对无误:3𝔪𝔠 − 𝔞 在该三元组中确为主导元,𝔟 = 3𝔪𝔠 − (3𝔪𝔠 − 𝔞) = 𝔞。

---

## 4. 第一个错误步骤

### 4.1 先记一个无害的早期错误

Lemma 4.11 陈述的符号笔误(§3.1)。这是全文最早的可证伪错误,但不致命(后文未使用该恒等式的符号)。

### 4.2 致命错误:Lemma 7.2 证明中的"消去"

[已核实-原文] 位置:`main.tex` 第 6362–6371 行。原文:

> "Since 𝒥₁ and 𝒥₂ are equivalent ideals, there exist algebraic integers α and β such that ⟨α⟩𝒥₁ = ⟨β⟩𝒥₂. We assume that the norm N(⟨α⟩) (and hence also N(⟨β⟩)) is minimal. **Since the factorization into prime ideals on either side of this equation is unique, it follows that ⟨α⟩ = Ẍ_{p_{s+1}}² … Ẍ_{p_r}², ⟨β⟩ = Ẋ_{p_{s+1}}² … Ẋ_{p_r}²**, which implies a factorization of the principal form class [𝔼] into squares of form classes representing the corresponding primes in the factorization of 𝕞, [𝔼] = [Ẍ_{F_{p_{s+1}}}]² … [Ẍ_{F_{p_r}}]² = [Ẋ_{F_{s+1}}]² … [Ẋ_{F_{p_r}}]²."

[已验证(手算)] **这一步不成立。** 设 𝒥₁ = ∏_{i=1}^r Ẋ_i²,𝒥₂ = ∏_{i=1}^r Ẍ_i²,其中 Ẋ_i = Ẍ_i(i ≤ s),Ẋ_i ≠ Ẍ_i(i > s,此时 Ẍ_i = Ẋ̄_i)。对等式 ⟨α⟩𝒥₁ = ⟨β⟩𝒥₂ 两边逐素理想比较指数,唯一分解给出的只是:

- i > s:v_{Ẋ_i}(β) = v_{Ẋ_i}(α) + 2,v_{Ẍ_i}(α) = v_{Ẍ_i}(β) + 2;
- 其它素理想 𝔮:v_𝔮(α) = v_𝔮(β)。

即

  ⟨α⟩ = (∏_{i>s} Ẍ_i²)·𝔞,⟨β⟩ = (∏_{i>s} Ẋ_i²)·𝔞,

其中 𝔞 是某个整理想("公共部分")。原文把 𝔞 置为 𝒪。"N(⟨α⟩) 最小"不能推出 𝔞 = 𝒪:若 𝔞 含非主素理想 𝔮,则 ⟨α⟩/𝔮 与 ⟨β⟩/𝔮 仍是主理想,但 α/π、β/π 一般不再是代数整数,故不与"在代数整数对中取极小"矛盾。等价地说:𝔞 = 𝒪 ⟺ ∏_{i>s} Ẍ_i² 是主理想,而这正是文章需要证明的东西。于是"⟨α⟩ = ∏Ẍ_i² ⟹ [𝔼] = ∏[Ẍ_{F_{p_i}}]²"这一步**循环**。

用正确的结论继续原文的推理(6380–6389 行),只能得到 [∏_{i>s}Ẍ_i²] = [∏_{i>s}Ẋ_i²],这与 [𝒥₁] = [𝒥₂] 是同一件事(同义反复),得不到矛盾。

[已验证(手算)] Lemma 7.2 的其余各步(𝒥_j = ∏Ẋ_i² 的形状、𝕞 与 Δ 互素、"−𝔼 的类中范数 q² 的理想 ⟹ 𝔼 表示 −q²")我逐条核对无误;唯一断裂点就是上述消去。

### 4.3 Lemma 7.2 与猜想本身等价(为什么这是致命伤)

[已验证(手算 + 数值)] 奇数情形:类 [−𝔼] = ν(窄类群中"负主类":含 (3𝔪 − 2, 3𝔪 − 2, −1),对应主理想 ((−(3𝔪−2) + √Δ)/2),其范数为负)中的范数 𝕞² 整理想恰为 (α),N(α) = −𝕞²;而 𝒪_Δ 的每个元素形如 x − y(3𝔪 + √Δ)/2,范数为 𝔼(x, y)。故"类 ν 中范数 𝕞² 的理想"⟷"𝔼(x, y) = −𝕞² 的解(模全正单位)"⟷"含 𝔪 的 Markoff 三元组(数值:216 个解全部对应正 Markoff 三元组,见 §3.6)"。Lemma 7.2 断言这样的理想只有一对共轭,即含 𝔪 的三元组只有一个(交换 x, y 视为同一个)。**Lemma 7.2 就是唯一性猜想的理想论表述。** 偶数情形同理(𝔼 = x² − (Δ/4)y²,α = X + y√Δ/2)。

因此 Lemma 7.2 的"证明"必须包含猜想的全部实质内容;它给出的恰好是一个不成立的消去。

### 4.4 未找到数值反例(如实说明)

[已验证(附命令)] 我写了两轮搜索(`search_gap.py`、`search_gap2.py`),在 D ≡ 1 (mod 4)、D < 1500、𝕞 = p₁p₂ < 3600、|y| ≤ 2500 的范围内寻找"同一类中两个同范数、不共轭、且 ∏Ẍ² 非主"的实例,结果 `total found: 0`。**这不构成对缺口的修复**,只是说明:在窄类群 2-秩 ≥ 2 且相应素理想类阶为 4 的判别式上,这样的实例需要更大的搜索范围(生成元可远大于 2500)。

---

## 5. 可修补性

记 A_i = ∏_{i>s} Ẋ_i²(i = 1, 2),B = ∏_{i≤s} Ẋ_i²,则 𝒥_i = A_iB。由 [𝒥₁] = [𝒥₂] 得 [A₁] = [A₂] =: [A];又 A₁A₂ = ∏_{i>s}(p_i)² 是主理想,故 [A]² = 1:[A] 是**歧义类**(阶 ≤ 2)。原文最后一步需要"A₂ 主"(或等价地 B ∈ ν),才能与 Lemma 7.1 矛盾。

[待验证] **当 Δ 的窄类群 2-秩为 1(即只有 1 与 ν 两个阶 ≤ 2 的类;对 Δ > 0 这等价于 ω(Δ) = 2)时,Lemma 7.2 可以补上**:
- 若 [A] = 1,则 [B] = [𝒥₂][A₂]^{-1} = ν,N(B) = q'²,q' = ∏_{i≤s} p_i 是 𝕞 的真因子 ⟹ 𝔼 表示 −q'²,与 Lemma 7.1 矛盾;
- 若 [A] = ν,则 A₂ ∈ ν,N(A₂) = q²,q = ∏_{i>s} p_i 是真因子 ⟹ 𝔼 表示 −q²,同样矛盾。
(ν = 1 即存在负范数单位时,乘上该单位把正范数生成元变成负范数,论证同样成立。)此修补我只做了手算推演,未机检、未写 Lean,也未在文献中查到同一论证;请勿当作定理使用。

[已验证(附命令)] `python3 /tmp/markov-audit-riedel/omega_table.py` 给出前 51 个 Markov 数的 Δ = 9𝕞² − 4(奇)/9𝕞² − 1(偶)的分解与 ω(Δ)(节选):

| 𝔪 | 𝕞 | Δ | 分解 | ω |
|---|---|---|---|---|
| 5 | 5 | 221 | 13·17 | 2 |
| 13 | 13 | 1517 | 37·41 | 2 |
| 29 | 29 | 7565 | 5·17·89 | 3 |
| 34 | 17 | 2600 | 2³·5²·13 | 3 |
| 89 | 89 | 71285 | 5·53·269 | 3 |
| 169 | 169 | 257045 | 5·101·509 | 3 |
| 433 | 433 | 1687397 | 1297·1301 | 2 |
| 610 | 305 | 837224 | 2³·229·457 | 3 |
| 985 | 985 | 8732021 | 2953·2957 | 2 |
| 1325 | 1325 | 15800621 | 29·41·97·137 | 4 |
| 195025 | 195025 | 342312755621 | 585073·585077 | 2 |

(另:Δ = 7565 时 8 个歧义形式 (a, a, c),a ∈ {1, 5, 17, 85, 89, 445, 1513, 7565},按 2 个一类分成 4 个歧义类,故除 1 与 ν 外确有两个歧义类。)[已验证(手算)]

[猜想] 一般情形(ω(Δ) ≥ 3)需要的新引理是:"对任意非空真子集 S ⊊ {p | 𝕞},∏_{p∈S} Ẋ_p^{2e_p} 不落在 ν 之外的歧义类中"。这与唯一性猜想本身几乎等价(见 §4.3),不是显然可补的缺口。

---

## 6. 与已知结果的关系

- [已验证(手算)] 𝕞 = p^e(𝔪 = p^e 或 2p^e)时,Lemma 7.2 的前提 𝒥₁ ≠ 𝒥₂ 且 𝒥₁ ≠ 𝒥̄₂ 不可能成立(只有 Ẋ 与 Ẍ 两种选择,二者必居其一),Lemma 7.2 是平凡的。这正是 Schmutz 1996 / Button 1998 的素数幂情形;文章在该情形没有新内容。
- [已验证(手算)] 文章对 r ≥ 2(𝕞 至少两个不同素因子)声称一般情形,而断点恰在该情形。
- [已核实-背景] Button 2001 的 cofactor 界、碰撞 ⟹ z 的奇数部分至少两个不同素因子等结果,文章既未使用也未重新证明;§5 的"可修补"方案(ω(Δ) = 2)是一个独立的部分结果,与上述界无直接关系。

---

## 7. 结论

**该证明不成立,卡在 Lemma 7.2 的证明**(第 6362–6371 行):"唯一分解 ⟹ ⟨α⟩ = ∏_{i>s} Ẍ_i²"是不合法的消去;正确结论只能得到 ⟨α⟩ = (∏_{i>s} Ẍ_i²)·𝔞。其后的 Cor 7.3、Prop 7.4、Cor 7.5、Prop 7.6 全部依赖 Lemma 7.2,故主定理未被证明。Lemma 7.2 之前的关键引理(Lemma 4.12、Prop 5.1 的数值验证、Lemma 7.1)未发现实质错误;Lemma 4.11 的陈述有符号笔误。
