# 经典文献核实记录（task-1）

- 核查日期：2026-12-24。核查人：`lit-classical`。
- 核查方式：`curl` 下载 PDF（先嗅探文件头 `%PDF`）→ `pdftotext -layout` → 关键页 `pdftoppm -png -r 150` 渲染后读图；
  `web_search` / `web_fetch` 查书目页；`python3`（sympy）独立验算。
- 核实等级按 `literature/README.md`：`[已核实-原文]` / `[已核实-摘要]` / `[待核]`。
- 断言分级按仓库约定：`[定理]` / `[已验证]`（附命令）/ `[待验证]` / `[猜想]`；`[推断]` 表示我的推论。
- 中间产物目录：`/tmp/markov-lit-classical/`（脚本、PDF、页面 PNG）。仓库内不留 PDF。

> **未读原文声明**：Aigner 2013 的书正文（付费墙）未读，只读了 Springer 公开的前言/目录（front matter）与参考文献/索引（back matter）；
> Frobenius 1913 原文未读到（见 §2）。凡涉及这两处的细节均标 `[待核]`。

---

## 0. 七个问题的结论速览

| # | 问题 | 结论 | 等级 |
| --- | --- | --- | --- |
| 1 | Markov 原始论文证明了什么 | 1879（法文）：不定二元二次型极小值理论；1880（法文）§10：用无穷递降证明 $x^2+y^2+z^2=3xyz$ 的全部正整数解都在他列出的表 $(\Omega)$ 里（即今天的"Vieta 生成定理"） | `[已核实-原文]` |
| 1b | 含 1 的三元组最大元素互异 | 在 Markov 的表 $(\Omega)$ 中，含 1 的三元组恰是第一行 $(Q\{a,2\},Q\{a-1,2\},1)$，最大元素 $1,2,5,13,34,89,\dots=F_{2n+1}$ 严格递增；但**没有在两篇论文的扫描文本里找到他显式写出"互不相同"这句话** | `[已验证]`（脚本）+ `[待核]`（出处） |
| 2 | 猜想由谁提出 | 所有读到的来源都归于 Frobenius 1913；未发现归于 Markov 的证据 | `[已核实-原文]`（二手转述）+ `[待核]`（Frobenius 原句） |
| 3 | 已证特例 | 素数幂/两倍素数幂（Aigner Cor. 3.20；Baragar 1996；Button 1998；Schmutz 1996；Zhang 2007）；$m,3m\pm2$ 为素数/2p/4p（Baragar 1996 Thm 0.1）；$m=Np^k$, $N\le10^{35}$ 奇数（Button 2001）；计算验证到 $10^{140}$（Baragar 1996 §4） | 见 §3 逐条 |
| 3b | "前 n 个分支"、"第二大元素 $y\le\sqrt{3x}$" | **没有找到可核实的出处**，不写具体 n、不写界 | `[待核]` |
| 4 | 同最大元素两三元组的必要条件 | Frobenius 型恒等式 $(x_1x_2-y_1y_2)(x_1y_2-y_1x_2)=m^2(x_1y_1-x_2y_2)$ 成立；由此"四个较小元素两两不同"；Baragar 1996 的理想论重述（Thm 1.1） | `[已验证]` + `[已核实-原文]` |
| 5 | Aigner 2013 的结构 | 5 部分 10 章，目录页码已核；第 10 章专论唯一性猜想（10.1 增长、10.2 受限猜想与结果、10.3 代数方法） | `[已核实-原文]`（front matter） |
| 6 | Markov 生成定理的标准证明出处 | Markov 1880 §10；Cassels 1957 Ch. II pp. 27–28；Zhang 2007 §1.4；Aigner Ch. 9（源自 Bombieri 2007） | 见 §6 |
| 7 | 障碍 | Baragar 1996：范数方程/理想论重述把唯一性变成"小本原理想 $I\sim\bar I$ 的分类"，一般 $m$ 时"可能没多少用"；2013 年综述称只有"very partial results" | `[已核实-原文]` |

---

## 1. Markov 原始论文

### 1.1 书目（`[已核实-原文]`，PDF 已下载并嗅探）

| 项 | 第一篇 | 第二篇 |
| --- | --- | --- |
| 作者 | A. Markoff (St. Petersburg) | A. Markoff (St. Petersbourg) |
| 题名 | Sur les formes quadratiques binaires indéfinies | Sur les formes quadratiques binaires indéfinies (Second mémoire) |
| 刊 | Mathematische Annalen 15 (1879), 381–406 | Mathematische Annalen 17 (1880), 379–399 |
| DOI | [10.1007/BF02086269](https://doi.org/10.1007/BF02086269) | [10.1007/BF01446234](https://doi.org/10.1007/BF01446234) |
| PDF | `https://link.springer.com/content/pdf/10.1007/BF02086269.pdf`（26 页） | `https://link.springer.com/content/pdf/10.1007/BF01446234.pdf`（21 页） |
| 语言 | **法文**（页眉德文 "Von A. MARKOFF in St. Petersburg"，正文法文） | 法文 |
| 本地副本 | `/tmp/markov-lit-classical/springer_BF02086269.pdf` | `/tmp/markov-lit-classical/springer_BF01446234.pdf` |

- `[已核实-原文]` 1879 年第一篇首页（读图）：标题下署名 "Von A. MARKOFF in St. Petersburg"，正文第一句为法文 "Dans le mémoire «Sur les formes quadratiques» de M.M. A. Korkine et G. Zolotareff a été mentionné que …"。
  **任务说明里写的"德语/法语"需更正为：两篇都是法文。**
- `[待核]` GDZ（`gdz.sub.uni-goettingen.de/id/PPN235181684_0015`）的 IIIF manifest 下载 60 s 超时（802 KB 处断开），未取得 GDZ 扫描本；Numdam 上 ASENS 1880 的条目 ID 猜测 404，Annales ENS 版未取得。Springer 版足够用，未再追。

### 1.2 1879 年第一篇：不定二次型的极小值

`[已核实-原文]` 首页（p. 381，读图）原文与我的翻译：

> «Dans le mémoire „Sur les formes quadratiques“ de M.M. A. Korkine et G. Zolotareff a été mentionné que la limite précise des minima pour l'ensemble des formes binaires $f=ax^2+2bxy+cy^2$, dont le déterminant $b^2-ac=D$ est positif, est égal à $\sqrt{\tfrac45 D}$. Cette quantité est le minimum des formes équivalentes à $f_0=\sqrt{\tfrac45 D}\,(x^2-xy-y^2)$; pour toutes les autres formes $f$ la limite précise de leurs minima est $\sqrt{\tfrac12 D}$.»
> «Il résulte de mes recherches que cette quantité $\sqrt{\tfrac{100}{221}D}$ est le minimum des formes équivalentes à $f_2=\sqrt{\tfrac{4D}{221}}\,(5x^2-11xy-5y^2)$.»
> «Pour ne pas nous occuper des cas particuliers, abordons les questions générales et proposons nous de trouver les formes $f$, dont les valeurs ne puissent être inférieures à $l\sqrt D$. Nous allons démontrer, que pour …»

翻译：Korkine–Zolotareff 指出，对判别式 $b^2-ac=D>0$ 的二元型 $f=ax^2+2bxy+cy^2$，极小值的精确上界是 $\sqrt{4D/5}$，由 $f_0=\sqrt{4D/5}\,(x^2-xy-y^2)$ 取到；其余所有型 $f$ 的精确上界是 $\sqrt{D/2}$。作者的结果是：对不与 $f_0,f_1$ 等价的型，替代 $\sqrt{D/2}$ 的量是 $\sqrt{100D/221}$，由 $f_2=\sqrt{4D/221}\,(5x^2-11xy-5y^2)$ 取到。一般问题：求所有值不小于 $l\sqrt D$ 的型 $f$。

- `[推断]` 根号范围：首页排版里 $f_0$ 的根号只盖住分数 $4/5$、$D$ 在根号外；按 $f_2$ 的写法 $\sqrt{4D/221}$ 以及数值验算（$x^2-xy-y^2$ 的 $D=5/4$、极小值 1），只能是 $\sqrt{(4/5)D}$。我按此读。
- `[已核实-原文]`（OCR，p. 382，句子可读、数字有损）："Nous allons démontrer, que pour [$l<3$] le nombre de différentes classes de telles formes $f$ est toujours fini, le déterminant $D$ et le coefficient $l$ étant donnés. Ce nombre croît indéfiniment, si $l$ approche de plus en plus [3]."（将证明：当 $l<3$ 时这类型的等价类数总是有限；当 $l$ 越来越接近 3 时该数无限增长。括号内两个数字 OCR 损坏，`[待核]`。）
- `[已核实-原文]`（OCR，p. 382）："Nous allons voir encore qu'il existe un nombre infini des formes non équivalentes entre elles de même déterminant $D$, dont le minimum est pour toutes la même quantité [$\sqrt{4D/9}$]."（还将看到：存在无穷多个互不等价、判别式同为 $D$ 的型，它们的极小值都是同一个量。括号内 OCR 损坏，`[待核]`。）
- `[已核实-原文]`（OCR，p. 401）：定理"两个等价的约化型对应同一条序列 $(J)$ 或其逆序列"（"Si deux formes $(a_0,b_0,c_0)$ et $(a',b',c')$ réduites sont équivalentes entre elles … la forme $(a',b',c')$ correspond à la même série $(J)$ ou à la série inverse"）。
- `[待核]` 1879 年论文中"极小值 $=\sqrt{9m^2-4}/m$、$m=1,1,2,5,29,34,\dots$"这一主定理的精确表述在第几页，我没有定位到（OCR 文本公式损坏严重）。Zhang 2007 §1.2 给出其现代表述（见 §6）。
- `[待核]` 1879 年论文里是否有关于"这些型两两不等价 / 这些 $m$ 两两不同"的显式定理，未核实。

### 1.3 1880 年第二篇：Markov 方程与生成定理

`[已核实-原文]` p. 396（读图，`m1880-18.png`）：

> «§ 10. Disons encore quelques mots sur la résolution en nombres entiers et positifs de l'équation (16a) $x^2+y^2+z^2=3xyz$ que nous avons obtenue à la fin du § 8.»
> «Cela posé les formules du paragraphe précédent donneront les solutions suivantes de l'équation (16a)»
> $(\Omega)$：$(Q\{1\},Q\{1\},Q\{1\})$；$(Q\{2\},Q\{1\},Q\{1\})$；$(Q\{1,2\},Q\{2\},Q\{1\})$；…；$(Q\{a,2\},Q\{a-1,2\},Q\{1\})$；…；$(Q\{1,a,2\},Q\{a,2\},Q\{a-1,2\})$；…；$(Q\{b,a,2\},Q\{b-1,a,2\},Q\{a-1,2\})$；…；$(Q\{l,j,i,\dots,a,2\},Q\{l-1,j,i,\dots,a,2\},Q\{j-1,i,\dots,a,2\})$；…

翻译：§10 再谈方程 (16a) $x^2+y^2+z^2=3xyz$ 的正整数解；上一节的公式给出下列解 $(\Omega)$（$Q\{\cdots\}$ 是他定义的连分式周期对应的数，$Q\{1\}=1,Q\{2\}=2,Q\{1,2\}=5$，见公式 (23)）。

`[已核实-原文]` pp. 397–398（OCR，句子可读）：

> «Supposons maintenant que la même équation a une autre solution [$x,y,z=\alpha,\beta,\gamma$] qui ne se trouve pas dans l'ensemble $(\Omega)$.»
> «Dans ce cas les nombres $\alpha,\beta,\gamma$ ne peuvent être tous égaux entre eux …»
> «Par conséquent toutes les solutions en nombres positifs et entiers de l'équation (16a) doivent être comprises dans l'ensemble $(\Omega)$.»
> «Ce qui n'est pas possible, car il n'existe qu'un nombre limité de nombres positifs entiers moindres que la limite donnée.»

翻译：设方程另有一个不在 $(\Omega)$ 中的解；此时 $\alpha,\beta,\gamma$ 不能全相等；从给定解 $(\alpha,\beta,\gamma)$ 可推出另一个不在 $(\Omega)$ 中的解 $(\beta,\gamma,\delta)$，继续下去得到无穷多个正整数解和一条无穷递降的正整数列，这不可能，因为小于给定界的正整数只有有限多个。**因此方程 (16a) 的全部正整数解都必须在集合 $(\Omega)$ 中。**

- `[已核实-原文]`（OCR）递降的中间不等式（$\alpha$ 最大、$\gamma$ 最小时 $3\beta\gamma-\alpha$ 落在 0 与 $\gamma$ 之间）在文本层里公式损坏，具体写法 `[待核]`；现代版本见 Zhang 2007 §1.4（§6）。
- `[定理]`（现代表述，来源见 §6）Markov 1880 §10 证明了：**所有正整数解由 $(1,1,1)$ 经 Vieta 变换 $(x,y,z)\mapsto(x,y,3xy-z)$ 与置换生成。** 他证明的是"每个解都在表 $(\Omega)$ 里"（满射）；表 $(\Omega)$ 的不同行/列是否会给出同一个三元组，他**没有**讨论。

### 1.4 含 1 的三元组

- `[推断]` 读 p. 396 的表 $(\Omega)$：含 1 的三元组恰是第一行 $(Q\{a,2\},Q\{a-1,2\},Q\{1\})$，$a\ge1$。
- `[已验证]` 用 BFS 从 $(1,1,1)$ 生成 2000 个有序三元组，其中含 1 的 12 个为
  $(1,1,1),(1,1,2),(1,2,5),(1,5,13),(1,13,34),(1,34,89),(1,89,233),(1,233,610),(1,610,1597),(1,1597,4181),(1,4181,10946),(1,10946,28657)$；
  最大元素序列 $1,2,5,13,34,89,233,610,1597,4181,10946,28657$ 严格递增，等于 $F_{2n+1}$，满足 $u_{n+1}=3u_n-u_{n-1}$。

  命令：`python3 /tmp/markov-lit-classical/gen_tree.py`（脚本内容见 §9）。

- `[待核]` **出处**：没有在 1879/1880 两篇的扫描文本中找到 Markov 显式陈述"含 1 的三元组的最大元素互不相同"。我的结论是：该结论是他的表 $(\Omega)$ 的直接推论，但"谁、在哪里首次明说"未核实。
  Aigner 2013 §3.3（First Results about Markov Numbers，pp. 55–62）应有讨论，但我没有读到正文。

---

## 2. 唯一性猜想由谁提出

### 2.1 Frobenius 1913

| 项 | 内容 |
| --- | --- |
| 作者/题名 | G. Frobenius, Über die Markoffschen Zahlen |
| 刊 | Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften, Berlin, 1913, 458–487 |
| 重印 | Gesammelte Abhandlungen, Band III, Springer 1968, 598–627 |
| 开放获取扫描 | BBAW edoc：[frontdoor docId=5095](https://edoc.bbaw.de/frontdoor/index/index/docId/5095)，URN `urn:nbn:de:kobv:b4-opus4-50958`，CC BY 4.0，PDF `https://edoc.bbaw.de/files/5095/BBAW_SB_1913_TB1_S458_487.pdf`（56.8 MB） |
| 等级 | `[已核实-摘要]` 书目；**原文 `[待核]`** |

- 原文没读到：`edoc.bbaw.de` 对 `curl` 返回 Anubis 工作量证明页；我没有绕过该机制。archive.org（BHL 扫描 `mobot31753002089636`）与 `web.archive.org` 从本机连接超时；zbMATH（JFM 44.0255.01）返回 403。
- `[已核实-原文]` Aigner 2013 前言（front matter，p. v）："the uniqueness conjecture first mentioned by Frobenius precisely 100 years ago in 1913"，并引 Frobenius 1913 原句：
  > «Trotz der außerordentlich merkwürdigen und wichtigen Resultate scheinen diese schwierigen Untersuchungen wenig bekannt zu sein.»
  > （尽管有这些极其奇特而重要的结果，这些艰难的研究似乎鲜为人知。）
  Aigner 接着写："it was in this paper that he mentioned what has become the uniqueness conjecture."

### 2.2 猜想的表述（原始措辞 `[待核]`；以下为可核实的转述）

- `[已核实-原文]` Baragar 1996（Canad. Math. Bull. 39, p. 3）：
  > "Frobenius (1913) [F] conjectured that any Markoff number $m$ appears uniquely as the maximal element of a Markoff triple, i.e., if $(x_1,y_1,m)$ and $(x_2,y_2,m)$ are both integral solutions to (0.1), and $0<x_1<y_1<m$, then $x_1=x_2$ and $y_1=y_2$."
  注意：他用**严格**不等式，排除了 $(1,1,1),(1,1,2)$。同文摘要（CMS 页面）写 $0\le x\le y\le m$。
- `[已核实-原文]` Zhang 2007（arXiv:math/0606283v2，§1.7）：
  > "The following conjecture on the uniqueness of Markoff numbers/triples was first mentioned explicitly by G. Frobenius as a question in his 1913 paper [9]. It asserts that a Markoff triple is uniquely determined by its maximal element."
  > "The Unicity Conjecture. Suppose $(x,y,z)$ and $(\tilde x,\tilde y,z)$ are Markoff triples with $x\le y\le z$ and $\tilde x\le\tilde y\le z$. Then $x=\tilde x$ and $y=\tilde y$."
- `[已核实-原文]` Gyoda–Maruyama 2026（INTEGERS 26, A91，Conjecture 1.1）："For any Markov number $b$, there is a unique Markov triple $(a,b,c)$ up to order such that $\max\{a,b,c\}=b$." 归于 Frobenius 1913。
- `[待核]` Frobenius 的德文原句与页码；`[待核]` 是否有文献把猜想归于 Markov 本人——**未发现任何此类来源**。

---

## 3. 已证明的特例（逐条给等级）

| # | 结论 | 出处 | 等级 |
| --- | --- | --- | --- |
| 3.1 | 含 1 的三元组 | Markov 1880 表 $(\Omega)$ 第一行；Aigner §3.3（未读） | `[已验证]` 脚本；出处 `[待核]` |
| 3.2 | $m,3m-2$ 或 $3m+2$ 是素数、$2p$ 或 $4p$ ⇒ 唯一 | Baragar 1996, Thm 0.1（p. 3） | `[已核实-原文]` |
| 3.3 | 奇素数 Markov 数 ⇒ 唯一 | Baragar 1996, Cor. 1.2（p. 5） | `[已核实-原文]` |
| 3.4 | 素数幂或两倍素数幂 ⇒ 唯一 | Zhang 2007, Thm 1（arXiv:math/0606283v2）；Aigner Cor. 3.20（p. 59） | `[已核实-原文]`（Zhang 原文；Aigner 经 Gyoda–Maruyama 转引） |
| 3.5 | $x^2+1\equiv0\pmod b$ 的解数 $\le2$（$b\ne1,2$）⇒ 唯一 | Aigner Cor. 3.17（p. 58） | `[已核实-原文]`（Gyoda–Maruyama Thm 1.2 转引；书未读） |
| 3.6 | 奇 Markov 数 $m=Np^k$，$k\ge1$，$N\le10^{35}$ ⇒ 唯一 | Button 2001, J. Number Theory 87, 77–95 | `[已核实-原文]`（Bugeaud 2014 书评转述；Button 原文未读） |
| 3.7 | $m<10^{140}$ 的全部三元组无反例（$10^{140}$ 以下共 18906 个 Markov 数，其中 1197 个满足 Thm 0.1 条件） | Baragar 1996, §4（p. 9） | `[已核实-原文]` |
| 3.8 | 数值证据：Rosen–Patterson 1971（Math. Comp. 25, 919–921）；Borosh 1975（BIT 15, 351–357） | Aigner 参考文献 [14], [97] | `[待核]`（仅书目） |
| 3.9 | $3m\pm2$ 为奇素数幂或 $4\times$ 奇素数幂、$m$ 为素数幂或 2 倍素数幂 | Baragar 2003 年个人主页对 1996 摘要的补充说明 | `[待核]`（搜索摘要；原页面现已 404） |
| 3.10 | 素数幂情形的其它证明：Srinivasan 2007（`numbertheory.org/pdfs/simpleproof.pdf`）；Srinivasan 2009/2010（JTNB 21）；Lang–Tan 2007（Geom. Dedicata 129, 15–22）；Zhang 2007（Acta Arith. 128, 295–301）；Schmutz 1996（Math. Ann. 305, 191–203）；Button 1998（JLMS 58, 9–17） | 见下表 DOI | `[已核实-摘要]`（Crossref 书目）；内容 `[待核]`（未读） |

Crossref API（`https://api.crossref.org/works?query.bibliographic=…`）核对的书目（2026-12-24）：

| 文献 | DOI | 卷/页 | 备注 |
| --- | --- | --- | --- |
| Button, The uniqueness of the prime Markoff numbers, J. London Math. Soc. (2) 58 (1998) | [10.1112/s0024610798006292](https://doi.org/10.1112/s0024610798006292) | 58, 9–17 | 与 Aigner [18] 一致 |
| Button, Markoff numbers, principal ideals and continued fraction expansions, J. Number Theory 87 (2001) | [10.1006/jnth.2000.2578](https://doi.org/10.1006/jnth.2000.2578) | 87, 77–95 | 与 Aigner [19] 一致 |
| Lang–Tan, A simple proof of the Markoff conjecture for prime powers, Geom. Dedicata 129 (2007) | [10.1007/s10711-007-9189-x](https://doi.org/10.1007/s10711-007-9189-x) | 129, 15–22 | 与 Aigner [119] 引用的 Zhang 文一致 |
| Zhang, Congruence and uniqueness of certain Markoff numbers, Acta Arith. 128 (2007) | [10.4064/aa128-3-7](https://doi.org/10.4064/aa128-3-7) | 128, 295–301 | 与 Aigner [120] 一致 |
| Srinivasan, Markoff numbers and ambiguous classes, J. Théorie des Nombres de Bordeaux 21 (2009) | [10.5802/jtnb.701](https://doi.org/10.5802/jtnb.701) | 21, 757–770 | **页码冲突**：Crossref 作 757–770，Aigner [111] 作 755–768；年份 Crossref 作 2010 |
| Schmutz, Systoles of arithmetic surfaces and the Markoff spectrum, Math. Ann. 305 (1996) | [10.1007/bf01444218](https://doi.org/10.1007/bf01444218) | 305, 191–203 | 与 Aigner [102] 一致 |
| Bombieri, Continued fractions and the Markoff tree, Expositiones Math. 25 (2007) | [10.1016/j.exmath.2006.10.002](https://doi.org/10.1016/j.exmath.2006.10.002) | 25, 187–213 | 与 Aigner [12] 一致 |
| Baragar, On the unicity conjecture for Markoff numbers, Canad. Math. Bull. 39 (1996) | [10.4153/CMB-1996-001-x](https://doi.org/10.4153/CMB-1996-001-x) | 39, 3–9 | 与原文一致 |
| Bugeaud, 书评, Jahresber. DMV 116 (2014) | [10.1365/s13291-014-0090-x](https://doi.org/10.1365/s13291-014-0090-x) | 116, 187–190 | 与 PDF 一致 |

### 3.10b 关于任务说明里的 "Reichert"

`[待核]` Aigner 的参考文献里**没有** Reichert；与之最接近的是 [96] N. Riedel, "Markoff equation and nilpotent matrices", arXiv:math/0709.1499v5 (2009)，以及 [86] S. Perrine, "De Frobenius à Riedel: analyse des solutions de l'équation de Markoff" (archives-ouvertes, 2009)。
任务说明与 `literature/README.md` 里的 "Reichert" 可能是 "Riedel" 的笔误，请 lead 确认。

### 3.11 `[待核]` 没有找到出处的两条

- **"最大数出现在 Markov 树前 $n$ 个分支"**：搜索未找到任何可核实的定理或明确的 $n$。**不写具体数字。**
- **"第二大元素 $y$ 满足某界（如 $y\le\sqrt{3x}$）"**：搜索未找到可核实的精确形式。**不写具体界。**

  这两条可能出自 Aigner 2013 §10.2（pp. 217–234，"Restricted Conjectures and Results"），但我没有读到该节。
  若后续需要，请让有 Springer 访问权的人查 §10.2 与该章 Notes。

### 3.12 Aigner §10.2 的一条受限结果（仅来自搜索摘要，`[待核]`）

搜索结果里出现该书 §10.2 的片段（来源是网上一份未经授权的全文副本，**我没有下载也不引用其内容**，仅记录定理编号供后续用正版核对）：

- "Uniqueness conjecture VIII. The sequences $S_t$ …"
- "Proposition 10.20. The Markov numbers in a sequence $S_t:\dots,a_2,a_1,m,b_1,b_2,\dots$ are distinct. More precisely, if $a_0<b_0$ in the triple $(a_0,m,b_0)$, then the branches alternate: $m<a_1<b_1<a_2<b_2<a_3<b_3<\cdots$."

`[推断]` $S_t$ 应是固定一个三元组 $(a_0,m,b_0)$ 后沿两个方向交替做 Vieta 变换得到的"横向链"；命题说的是**同一条链上的 Markov 数互不相同**，不是全树的唯一性。

---

## 4. 同最大元素的两三元组：必要条件

### 4.1 Frobenius 型恒等式

`[已验证]` 设 $(x_1,y_1,m)$、$(x_2,y_2,m)$ 都是 Markov 三元组，则

$$(x_1x_2-y_1y_2)(x_1y_2-y_1x_2)=m^2(x_1y_1-x_2y_2).$$

命令：`python3 /tmp/markov-lit-classical/check_identity.py`（脚本见 §9）。输出：

```text
Groebner remainder of lhs-rhs modulo <g1,g2>: 0
identity holds on the variety: True
numeric check on all pairs with equal max (first 400 triples): True
```

（sympy 对理想 $\langle x_i^2+y_i^2-3mx_iy_i+m^2,\ i=1,2\rangle$ 做 Gröbner 约化，余式为 0；另对 BFS 生成的 400 个三元组中所有同最大元素的配对做了数值核对。）

- `[待核]` 出处：搜索摘要显示该恒等式出现在一份 UNLV 硕士/博士论文对 "Baragar's Results" 的综述里（`digitalscholarship.unlv.edu` 文章 3390，下载被 Cloudflare 拦截）；它在 Aigner 书中的编号未核实。
- `[已验证]` 推论（脚本隐含）：若 $x_1=x_2$ 且 $y_1\ne y_2$，恒等式化为 $y_1y_2=m^2$，与 $y_i<m$ 矛盾；若 $y_1=y_2$ 且 $x_1\ne x_2$，化为 $x_1x_2-y^2=m^2$，与 $x_i< m$ 矛盾。**故两个不同的同最大元素三元组，四个较小元素两两不同**（特别地，第二大元素必不同）。
- `[已验证]`（初等）$x_i^2+y_i^2\equiv0\pmod m$。

### 4.2 Baragar 1996（Canad. Math. Bull. 39(1), 3–9）

| 项 | 内容 |
| --- | --- |
| 作者 | Arthur Baragar |
| 题名 | On the Unicity Conjecture for Markoff Numbers |
| 刊 | Canadian Mathematical Bulletin 39 (1996), no. 1, 3–9 |
| DOI | [10.4153/CMB-1996-001-x](https://doi.org/10.4153/CMB-1996-001-x) |
| PDF | `https://www.cambridge.org/core/services/aop-cambridge-core/content/view/88B0E426FFCBEA8B3A345C1074B8CC59/S0008439500018828a.pdf/on-the-unicity-conjecture-for-markoff-numbers.pdf` |
| 等级 | `[已核实-原文]`（全文 7 页已读；PDF 文本层有 OCR 噪声，公式局部损坏） |

`[已核实-原文]` 精确陈述（符号按原文）：

- **Theorem 0.1.** "If either $m$, $3m-2$ or $3m+2$ is a prime, twice a prime or four times a prime, then there exists at most one integer pair $(x,y)$ so that $(x,y,m)$ is a Markoff triple."
- **Theorem 1.1**（奇 $m$ 的重述）：令 $\omega$ 为 $\omega^2+3m\omega+1=0$ 的较大根，$K=\mathbb Q(\omega)$，$R=\mathbb Z+\omega\mathbb Z$。"If $m$ is an odd Markoff number, then $m$ is the maximal element of a unique Markoff triple if and only if there exists exactly one pair of principal ideals $\{\beta R,\bar\beta R\}$ in $R$ such that $N_{K/\mathbb Q}(\beta)=-m^2$."
  原文对应的范数方程是 (1.1) $x^2+y^2-3mxy=-m^2$。
- **Cor. 1.2**（证明中的必要条件）：若存在两个生成不同理想对的元素 $\beta,\gamma$，则可写 $\beta R=\mathfrak a_1\mathfrak a_2$、$\gamma R=\mathfrak a_1\bar{\mathfrak a}_2$，且其中一个理想满足 $N(\mathfrak a_i)<m<\sqrt\Delta/2$，其中 $\Delta=\operatorname{disc}(R)=9m^2-4$。
- **Lemma 2.1–2.6**：本原理想 $I$ 若满足 $I\sim\bar I$ 则 $N(I)\mid\Delta$；若 $3m-2$ 或 $3m+2$ 为素数且整除 $N(I)$，则 $I$ 等价于一个范数整除 $\Delta/p$ 的理想。
- 偶数情形（§3）："Modulo four, the Markoff tree collapses to $(1,1,1)\ (1,1,2)$"，故 $m$ 不被 4 整除，$m$ 偶时 $x,y$ 皆奇，$m=2r$。
- **§4 实验**："The number of Markoff numbers below $10^{140}$ is 18906. Of them, 1197 (or roughly 6%) satisfy the conditions of Theorem 0.1. … We also note that there are no contradictions to the unicity conjecture among all Markoff triples whose maximal element is less than $10^{140}$."（Maple 概率素性测试，约 10 小时。）
- 原文还写明："This result was independently proved by Zagier a number of years ago, though his results were never published."

### 4.3 Baragar 的另一篇（CRM 会议录）

`[待核]` A. Baragar, "On the unicity of Markov numbers", in *Number Theory (Ottawa, ON, 1996)*, CRM Proceedings and Lecture Notes 19, AMS, pp. 11–27。
我没有读到这篇（Baragar 的 UNLV 主页 `baragar.faculty.unlv.edu` 与 `nevada.edu/~baragar` 均连不上/404）。任务说明里提到的"模 $x$ 的同余关系、整除关系、第二大元素的大小关系"**很可能**出自这篇或 Aigner §10.2，但我没有证据，不写具体陈述。

---

## 5. Aigner《Markov's Theorem and 100 Years of the Uniqueness Conjecture》

| 项 | 内容 |
| --- | --- |
| 作者 | Martin Aigner (Freie Universität Berlin) |
| 题名 | Markov's Theorem and 100 Years of the Uniqueness Conjecture: A Mathematical Journey from Irrational Numbers to Perfect Matchings |
| 出版 | Springer, Cham, 2013, 257 pp. |
| ISBN | 978-3-319-00887-5（印刷）, 978-3-319-00888-2（eBook） |
| DOI | [10.1007/978-3-319-00888-2](https://doi.org/10.1007/978-3-319-00888-2) |
| 公开部分 | front matter `https://link.springer.com/content/pdf/bfm:978-3-319-00888-2/1`；back matter（参考文献+索引）`https://link.springer.com/content/pdf/bbm:978-3-319-00888-2/1` |
| 等级 | `[已核实-原文]` 仅 front/back matter；正文 `[待核]` |

### 5.1 章节结构（`[已核实-原文]`，目录页）

- Part I Numbers：1 Approximation of Irrational Numbers (p. 3)；2 Markov's Theorem and the Uniqueness Conjecture (p. 31；2.1 Markov's Equation p. 31，2.2 Markov's Theorem p. 35，2.3 The Uniqueness Conjecture p. 38)。
- Part II Trees：3 The Markov Tree (p. 45；3.1 Markov Triples，3.2 Farey Table p. 50，3.3 First Results about Markov Numbers p. 55)；4 The Cohn Tree (p. 63；4.3 Some More Uniqueness Results p. 73)。
- Part III Groups：5 The Modular Group $SL(2,\mathbb Z)$ (p. 81；5.4 Hyperbolic Plane and Markov Numbers p. 94)；6 The Free Group $F_2$ (p. 113)。
- Part IV Words：7 Christoffel Words (p. 135)；8 Sturmian Words (p. 159)。
- Part V Finale：9 Proof of Markov's Theorem (p. 185)；**10 The Uniqueness Conjecture (p. 207；10.1 Growth of Markov Numbers p. 207，10.2 Restricted Conjectures and Results p. 217，10.3 The Algebraic Approach p. 234，Notes p. 248)**。
- References p. 249，Index p. 255。

### 5.2 主要定理（`[已核实-原文]`，来自 Bugeaud 的书评）

Y. Bugeaud, *Jahresbericht der DMV* 116 (2014), 187–190, [DOI 10.1365/s13291-014-0090-x](https://doi.org/10.1365/s13291-014-0090-x)，PDF `https://www.mathematik.de/images/DMV/Jahresberichte/Jahresberichte_Archiv/2014.116Heft3.pdf`（书评在 pp. 187–190）：

- Markov 定理（书评的表述）：令 $\mathcal M=\{1,2,5,13,29,34,\dots\}$，则 Lagrange 谱在 3 以下的部分为
  $\mathcal L_{<3}=\{\sqrt{9m^2-4}/m: m\in\mathcal M\}$；更精确地，存在二次无理数 $\gamma_m$ 使 $L(\gamma_m)=\sqrt{9m^2-4}/m$，反之 $\mathcal L$ 中小于 3 的元素都如此。
- 唯一性猜想的等价表述："if $\alpha$ and $\beta$ satisfy $L(\alpha)=L(\beta)<3$, then the continued fractions of $\alpha$ and $\beta$ differ by only finitely many partial quotients."
- 第 3 章把三元组排成无穷二叉树（Markov tree），并给出"每个 $m=p^k$ 或 $2p^k$（$p$ 奇素数，$k\ge1$）唯一"。
- 第 9 章给出 Markov 定理的证明，"very much inspired by Enrico Bombieri's beautiful expository paper"（Bombieri, Continued fractions and the Markoff tree, Expositiones Math. 25(3) (2007), 187–213）。
- 最后一章："The final theorem, which was proved by Button in 2001, states that every odd Markov number $m$ of the form $m=Np^k$, with $k\ge1$, $N\le10^{35}$ and $p$ prime, is unique."
- 书评的总体判断："The last chapter presents some more very partial results towards the uniqueness conjecture."

### 5.3 未解决问题清单

`[已核实-原文]` 前言：第 10 章"all versions of the uniqueness conjecture that were encountered during the journey through this book are laid out once more, together with various numerical, combinatorial, and algebraic ideas that have been advanced in quest of a proof of the conjecture."
`[待核]` 这些"各种版本"的具体编号（搜索摘要里出现过"Uniqueness conjecture VIII"）与清单内容，需读 §10.1–10.3。

### 5.4 参考文献（`[已核实-原文]`，back matter）与本项目相关的条目

- [4] A. Baragar: On the unicity conjecture for Markoff numbers. Canad. Math. Bull. 39 (1996), 3–9.
- [12] E. Bombieri: Continued fractions and the Markoff tree. Expositiones Mathematicae 25(3) (2007), 187–213.
- [14] T. Borosh: More numerical evidence on the uniqueness of Markov numbers. BIT 15 (1975), 351–357.
- [18] J. O. Button: The uniqueness of the prime Markoff numbers. J. London Math. Soc. 58(2) (1998), 9–17.
- [19] J. O. Button: Markoff numbers, principal ideals and continued fraction expansions. J. Number Theory 87 (2001), 77–95.
- [20] J. W. S. Cassels: The Markoff chain. Annals of Math. 50 (1949), 676–685.
- [21] J. W. S. Cassels: An Introduction to Diophantine Approximation. Cambridge 1957.
- [27] H. Cohn: Approach to Markoff's minimal forms through modular functions. Annals of Math. 61 (1955), 1–12.
- [35] T. W. Cusick, M. E. Flahive: The Markoff and Lagrange Spectra. Math. Surveys 30, AMS 1989.
- [36] L. E. Dickson: Studies in the Theory of Numbers. Chelsea 1957 (1930 初版重印).
- [43] G. Frobenius: Über die Markoffschen Zahlen. Gesammelte Abhandlungen III, Springer 1968, 598–627.
- [93] R. Remak: Über indefinite binäre quadratische Minimalformen. Math. Ann. 92 (1924), 155–182.
- [97] D. Rosen, G. Patterson, Jr.: Some numerical evidence concerning the uniqueness of the Markov numbers. Math. Comp. 25 (1971), 919–921.
- [98] G. Rosenberger: The uniqueness of the Markoff numbers. Math. Comp. 30 (1976), 361–365.
- [102] P. Schmutz: Systoles of arithmetic surfaces and the Markoff spectrum. Math. Ann. 305 (1996), 191–203.
- [110] A. Srinivasan: A really simple proof of the Markoff conjecture for prime powers, 2007.
- [111] A. Srinivasan: Markoff numbers and ambiguous classes. JTNB 21(3) (2009), 755–768.
- [117] D. Zagier: On the number of Markoff numbers below a given bound. Math. Comp. 39 (1982), 709–723.
- [118]/[119] Y. Zhang: arXiv:math/0606283 v1 (2006) / v2 (2007).
- [120] Y. Zhang: Congruence and uniqueness of certain Markoff numbers. Acta Arith. 128 (2007), 295–301.

（上列条目的 DOI 见 §3.10 的 Crossref 表。）

---

## 6. Markov 生成定理与"二叉树"的标准证明出处

`[定理]` 所有正整数解由 $(1,1,1)$ 经 $(x,y,z)\mapsto(x,y,3xy-z)$ 与置换生成；有序三元组 $x\le y\le z$ 构成以 $(1,1,1)$ 为根的二叉树。

| 出处 | 精确位置 | 等级 |
| --- | --- | --- |
| Markov 1880（第二篇） | §10, pp. 396–398 | `[已核实-原文]` |
| Zhang 2007, arXiv:math/0606283v2 | §1.3–1.4（Reduction Theorem 及其证明） | `[已核实-原文]` |
| Cassels, An Introduction to Diophantine Approximation, Cambridge Tracts 45, 1957 | Ch. II, pp. 27–28（Zhang 引 [5, pp. 27–28]；Baragar 引 [C]） | `[已核实-原文]`（转引；Cassels 未读） |
| Cusick–Flahive 1989 | pp. 17–18（Zhang 引 [7, pp. 17–18]） | `[待核]`（转引） |
| Dickson 1930 | Ch. VII（Zhang："gave a detailed interpretation of it"） | `[待核]`（转引） |
| Remak 1924, Math. Ann. 92, 155–182 | 不用连分数的证明（Zhang 引 [15]） | `[待核]`（转引） |
| Aigner 2013 | Ch. 9, pp. 185–206（源自 Bombieri 2007） | `[已核实-原文]`（Bugeaud 书评；书未读） |

`[已核实-原文]` Zhang 2007 §1.4 的完整论证（可直接形式化）：

- 邻居：把方程看成 $z$ 的二次方程，$z^2-3xyz+(x^2+y^2)=0$，故 $z+z'=3xy$、$zz'=x^2+y^2$，$z'=3xy-z$ 是正整数且 $(x,y,z')$ 仍是解。
- 递降：对 $x\le y\le z$ 的非奇异三元组，$(z-y)(z'-y)=x^2+2y^2-3xy^2<0$，故 $z'<y$。
- 终止：若 $z'\ge z$（即 $2z\le3xy$）则 $1=\frac{x}{3yz}+\frac{y}{3zx}+\frac{z}{3xy}\le\frac16+\frac13+\frac12=1$，迫使 $x=y,z=2$ 与 $x=1,y=z$ 同时成立，矛盾；故只能停在 $(1,1,1)$。
- 推论：三元组元素两两互素；Markov 数不被 4 整除；每个奇素因子 $\equiv1\pmod4$；奇 Markov 数 $\equiv1\pmod4$，偶 Markov 数 $\equiv2\pmod8$。

`[已核实-原文]` Baragar 1996 §0 的"树"表述："the positive ordered integral solutions (the Markoff triples) all lie in the tree rooted at $(1,1,1)$ with branching operations $\phi_2:(x,y,z)\to(x,z,3xz-y)$, $\phi_1:(x,y,z)\to(y,z,3yz-x)$."
`[推断]` 每个非奇异有序三元组 $(x<y<z)$ 有唯一父亲 $(x,y,z')$（$z'=3xy-z<y$，排序后）和两个孩子 $\phi_1,\phi_2$；"唯一父亲"来自递降公式，与猜想（不同结点是否有相同最大元素）无关。

---

## 7. 文献中讨论过的障碍

1. `[已核实-原文]` **理想论重述不解决分类问题**（Baragar 1996 §1）："We would like to describe this as the subgroup that fixes $m$, but that is precisely the unicity conjecture." 以及 §2："For a fixed $m$, this is of course possible, but for arbitrary $m$, this approach may be of little use."——唯一性等价于二次域序 $R$ 中范数为 $-m^2$ 的主理想对是否唯一；非唯一时会出现范数 $<m<\sqrt\Delta/2$ 的"小"本原理想 $I\sim\bar I$，一般 $m$ 时无法统一分类。
2. `[已核实-原文]` **到 2013 年只有很部分的结果**（Bugeaud 书评）："The last chapter presents some more very partial results towards the uniqueness conjecture. A first approach uses techniques from Diophantine approximation and a second one is based on algebraic number theory."
3. `[推断]` **Aigner Cor. 3.17 判据的局限**：它要求 $x^2\equiv-1\pmod m$ 在适当区间内至多两个解；当 $m$ 有多个 $\equiv1\pmod4$ 的素因子时解数按 $2^{\omega(m)}$ 增长，判据失效。这解释了为什么"素数幂"能证而一般情形不能。
4. `[已核实-原文]` **Baragar Thm 0.1 覆盖面很小**：$10^{140}$ 以下 18906 个 Markov 数中只有 1197 个（约 6%）满足条件，且比例随界增大而下降（Baragar 1996 §4）。
5. `[待核]` Aigner §10.2–10.3 中对"为什么已知方法走不通"的具体讨论（未读）。

---

## 8. 对后续形式化最有用的 5 条定理

| # | 精确陈述 | 出处 | 证明难度估计 |
| --- | --- | --- | --- |
| F1 | **Vieta 变换**：若 $x^2+y^2+z^2=3xyz$，则 $z'=3xy-z$ 是正整数，$z+z'=3xy$，$zz'=x^2+y^2$，且 $(x,y,z')$ 仍是解；三个坐标同理。 | Zhang 2007 §1.3（`[已核实-原文]`）；Markov 1880 | 低（`nlinarith`/`ring` + `positivity`） |
| F2 | **递降（Reduction Theorem）**：对 $x\le y\le z$ 的非奇异解（$(x,y,z)\ne(1,1,1),(1,1,2)$），$z'=3xy-z$ 满足 $0<z'<y$；反复操作终止于 $(1,1,1)$。 | Markov 1880 pp. 397–398（`[已核实-原文]`）；Zhang 2007 §1.4（`[已核实-原文]`，含完整证明） | 中低（对 $x+y+z$ 强归纳；关键是 $(z-y)(z'-y)<0$ 与终止时的等号分析） |
| F3 | **树结构**：有序正整数解的集合在"父亲 $(x,y,z)\mapsto\mathrm{sort}(x,y,3xy-z)$"下是以 $(1,1,1)$ 为根的二叉树；非奇异结点的两个孩子是 $\mathrm{sort}(x,z,3xz-y)$ 与 $\mathrm{sort}(y,z,3yz-x)$。 | Baragar 1996 §0（`[已核实-原文]`）；Aigner Ch. 3（`[待核]`） | 中（F2 + 证明父亲映射良定义且每个非根结点恰有一个父亲） |
| F4 | **含 1 的三元组唯一**：含 1 的解恰为 $(1,u_n,u_{n+1})$，$u_0=u_1=1$、$u_{n+1}=3u_n-u_{n-1}$（即 $(1,1,1),(1,1,2),(1,2,5),(1,5,13),\dots$）；序列严格递增，故最大元素唯一。 | Markov 1880 p. 396 表 $(\Omega)$（`[已核实-原文]`）；脚本验证（`[已验证]`）；Aigner §3.3（`[待核]`） | 中（对含 1 的三元组做 F2 的特化，得 $u_{n+1}=3u_n-u_{n-1}$，证单调） |
| F5 | **素数幂判据**：若 $b$ 是 Markov 数，$b\ne1,2$，且 $x^2+1\equiv0\pmod b$ 的解数至多 2，则 $b$ 作为最大元素唯一。特别地 $b=p^k$ 或 $2p^k$（$p$ 奇素数）时唯一。 | Aigner Cor. 3.17 / 3.20（pp. 58–59），经 Gyoda–Maruyama 2026 Thm 1.2/1.3 转引（`[已核实-原文]` 转引）；Zhang 2007 Thm 1（`[已核实-原文]`） | 高（需要 Frobenius 的同余关系；Zhang 的初等证明用了 Farey 斜率参数化与 Markov 矩阵） |

补充（未列入 5 条，但便宜且有用）：

- `[已验证]` Frobenius 型恒等式 $(x_1x_2-y_1y_2)(x_1y_2-y_1x_2)=m^2(x_1y_1-x_2y_2)$ 及其推论"同最大元素的两个不同三元组，四个较小元素两两不同"（§4.1）。难度低。
- `[已核实-原文]` Markov 数的同余性质：不被 4 整除；奇素因子 $\equiv1\pmod4$；奇 $\equiv1\pmod4$，偶 $\equiv2\pmod8$（Zhang 2007 §1.5）。难度低到中。

---

## 9. 可复现脚本

`/tmp/markov-lit-classical/gen_tree.py`：

```python
from collections import deque
seen={(1,1,1)}; q=deque([(1,1,1)]); triples=[]
while q and len(triples)<2000:
    t=q.popleft(); triples.append(t)
    for i in range(3):
        l=list(t); l[i]=3*l[(i+1)%3]*l[(i+2)%3]-l[i]
        if min(l)>0:
            s=tuple(sorted(l))
            if s not in seen: seen.add(s); q.append(s)
with1=[t for t in triples if 1 in t]
mx=[t[2] for t in with1]
f=[0,1]
for i in range(2,40): f.append(f[-1]+f[-2])
print(with1[:12]); print(mx)
print("strictly increasing:", all(mx[i]<mx[i+1] for i in range(len(mx)-1)))
print("F_{2n+1}:", [f[2*n+1] for n in range(len(mx))])
print("u_{n+1}=3u_n-u_{n-1}:", all(mx[i+1]==3*mx[i]-mx[i-1] for i in range(1,len(mx)-1)))
```

`/tmp/markov-lit-classical/check_identity.py`：

```python
import sympy as sp
x1,y1,x2,y2,m = sp.symbols('x1 y1 x2 y2 m')
lhs = sp.expand((x1*x2 - y1*y2)*(x1*y2 - y1*x2) - m**2*(x1*y1 - x2*y2))
g1 = x1**2 + y1**2 - 3*m*x1*y1 + m**2
g2 = x2**2 + y2**2 - 3*m*x2*y2 + m**2
G = sp.groebner([g1,g2], x1,y1,x2,y2,m, order='lex')
print("remainder:", G.reduce(lhs)[1])
# 另对 BFS 生成的三元组中所有同最大元素的配对做数值核对（见原脚本）
```

---

## 10. 抓取日志

| URL | 结果 |
| --- | --- |
| `https://link.springer.com/content/pdf/10.1007/BF02086269.pdf` | 200, 741288 B, `%PDF-1.3`（Markov 1879） |
| `https://link.springer.com/content/pdf/10.1007/BF01446234.pdf` | 200, 639659 B, `%PDF-1.3`（Markov 1880） |
| `https://link.springer.com/content/pdf/bfm:978-3-319-00888-2/1` | 200, 193745 B, `%PDF-1.4`（Aigner front matter） |
| `https://link.springer.com/content/pdf/bbm:978-3-319-00888-2/1` | 200, 305175 B, `%PDF-1.4`（Aigner back matter） |
| `https://www.cambridge.org/core/services/aop-cambridge-core/content/view/88B0E426FFCBEA8B3A345C1074B8CC59/S0008439500018828a.pdf/...` | 200, 522201 B, `%PDF-1.4`（Baragar 1996） |
| `https://arxiv.org/pdf/math/0606283` | 200, 228278 B, `%PDF-1.4`（Zhang 2007 v2） |
| `https://math.colgate.edu/~integers/aa91/aa91.pdf` | 200, 374967 B, `%PDF-1.7`（Gyoda–Maruyama 2026） |
| `https://www.mathematik.de/images/DMV/Jahresberichte/Jahresberichte_Archiv/2014.116Heft3.pdf` | 200, 1075602 B, `%PDF-1.6`（Bugeaud 书评） |
| `https://arxiv.org/pdf/2611.01007` | 200, 335906 B, `%PDF-1.7`（Tan–Zhang 2026，仅读引言） |
| `https://edoc.bbaw.de/frontdoor/index/index/docId/5095` | 页面 200（`web_fetch`），PDF 下载被 Anubis 拦截，未取 |
| `http://www.nevada.edu/~baragar/papers/UnicityAbstract.pdf` | 404 |
| `https://baragar.faculty.unlv.edu/papers/` | 连接超时 |
| `https://digitalscholarship.unlv.edu/cgi/viewcontent.cgi?article=3390&context=thesesdissertations` | 403（Cloudflare） |
| `https://www.numdam.org/item/ASENS_1880_2_9__3_0/` | 404（条目 ID 不对，未找到正确 ID） |
| `https://archive.org/download/mobot31753002089636/mobot31753002089636_bw.pdf` | 连接超时 |
| `https://zbmath.org/?q=an%3A44.0255.01` | 403（Cloudflare） |
| `https://zenodo.org/...` | 连接被拒 |
| `https://gdz.sub.uni-goettingen.de/de/iiif/presentation/PPN235181684_0015/manifest` | 60 s 超时，802816 B 处断开 |
| `https://api.crossref.org/works/<doi>` 与 `?query.bibliographic=…` | 200；核对了 §3.10 表中的 DOI、卷、页 |

---

## 11. 已核实事实 / 推断 / 开放问题 / 下一步

### 已核实事实

- Markov 两篇原始论文都是法文；1879 讲极小值，1880 §10 给出 $x^2+y^2+z^2=3xyz$ 全部正整数解的表 $(\Omega)$ 并用递降证明其完备性。
- Frobenius 1913 的书目与开放获取扫描地址（BBAW）。
- Baragar 1996 全文：Thm 0.1、Thm 1.1、Cor. 1.2、Lemma 2.1–2.6、§3 偶数情形、§4 的 $10^{140}$ 实验。
- Zhang 2007 §1.2–1.7 与 Thm 1 的陈述和 Reduction Theorem 的证明。
- Gyoda–Maruyama 2026 对 Aigner Cor. 3.17 / 3.20 的转引。
- Aigner 2013 目录、前言、参考文献；Bugeaud 2014 书评对各章内容与 Button 2001 定理的概述。
- 脚本验证：含 1 的三元组及其最大元素序列；Frobenius 型恒等式。

### 推断

- Markov 的表 $(\Omega)$ 中含 1 的三元组恰是第一行；1879 首页根号范围按 $\sqrt{(4/5)D}$ 读。
- Aigner §10.2 的 "sequence $S_t$" 是固定一个三元组后的横向 Vieta 链（仅据搜索摘要）。
- Aigner Cor. 3.17 判据失效的原因是 $x^2\equiv-1\pmod m$ 的解数随 $m$ 的素因子数增长。

### 开放问题（本次未能核实）

1. Frobenius 1913 原文的德文措辞与页码。
2. Markov 是否显式陈述过"含 1 的三元组最大元素互异"；Aigner §3.3 的归属与定理号。
3. "前 $n$ 个分支"与"第二大元素 $y\le\sqrt{3x}$ 型界"的确切出处与陈述。
4. Baragar CRM 会议录（1996/1999, pp. 11–27）的必要条件（模 $m$ 同余、整除、第二大元素大小关系）。
5. Aigner §10.2–10.3 的定理编号（搜索摘要显示有 Prop. 10.20、Thm 10.34）与"未解决问题清单"。
6. 1879 年论文主定理（极小值 $=\sqrt{9m^2-4}/m$）的页码与原文。

### 下一步

- 有 Springer 访问权的人查 Aigner §3.3、§10.2、§10.3 与第 10 章 Notes，可一次性解决开放问题 2、3、5。
- 用浏览器（而非 curl）从 BBAW edoc 下载 Frobenius 1913 扫描（CC BY 4.0），解决开放问题 1。
- 从作者或图书馆取 Baragar CRM 会议录一文，解决开放问题 4。
- 形式化可先做 §8 的 F1、F2、F4、F3（不依赖未核实的文献）。
