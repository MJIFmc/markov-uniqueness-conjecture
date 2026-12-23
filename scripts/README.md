# scripts/ —— 构建、同步与实验脚本

| 脚本 | 作用 |
| --- | --- |
| `build.sh` | 把 `lean/` 源码同步到构建目录并执行 `lake build`（`axioms` 参数追加公理检查） |
| `sync.sh` | 提交并推送到 GitHub（作者 `MJIF <MJIFmc@163.com>`） |
| `git-credential-github.sh` | 推送时从本机凭据库读取令牌的 credential helper（不含任何密钥值） |
| `compute/` | 数值实验脚本（Markov 树枚举、唯一性验证、结构统计） |

## 规则

- 脚本不得硬编码任何密钥；需要凭据时只传文件路径，由程序自己读。
- 计算的原始输出放 `/tmp`；需要留档的摘要放 `notes/` 或 `evidence/`。
