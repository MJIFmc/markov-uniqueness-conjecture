# literature/ —— 文献核实记录

## 约定

- 优先级：arXiv abs 页 / LaTeX 源码 > 期刊页面 > PDF 文本抽取（抽取会损坏根号、上下标、⊆ 等符号）。
- 每条记录写：作者、年份、刊/卷/页、DOI 或 arXiv ID、链接、**核实等级**。
- 核实等级：
  - `[已核实-原文]` 读过正文或 LaTeX 源码中对应定理；
  - `[已核实-摘要]` 只核实了摘要/书目信息；
  - `[待核]` 仅来自二手引用或搜索结果。
- 区分「原文结论」与「我的推断」，后者单独成段并标 `[推断]`。

## 索引

| 文件 | 范围 | 负责人 |
| --- | --- | --- |
| `classical.md` | 经典结果（Markov、Frobenius、Baragar、Aigner、Reichert 等） | lit-classical |
| `recent.md` | 2018–2026 的 arXiv / 期刊论文 | lit-recent |
| `code-and-forums.md` | GitHub 形式化与代码、MathOverflow / MSE / 博客讨论 | lit-code |
