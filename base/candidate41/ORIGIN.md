# Index 41 数值输入的出处

构造与两个输入文件来自 Yicheng Qiao 的 [squarefree-halves 目录](https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12/computations/squarefree-halves)，固定提交为 `658eb1e6cb684bc5d8566e3a02014aaf78da282d`。本目录的 `parameters.json` 仅列出所用同余类、两组因子及 2221 位目标整数十进制无换行的 SHA-256。原始两份文件沿用以下上游链接。执行 `python3 -B candidate41/generate41.py --check --upstream` 可以联网比对。常规检验离线执行。

| 上游输入 | SHA-256 |
|---|---|
| [mass-seed.json](https://github.com/YichengQiao/erdos307-lean/blob/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12/computations/squarefree-halves/mass-seed.json) | `aa8edc94481d79ebb4d67f6266671fdbf3919034c735dab7b2f48e5043ff844c` |
| [mass-candidate.json](https://github.com/YichengQiao/erdos307-lean/blob/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12/computations/squarefree-halves/mass-candidate.json) | `a4937f7d560220847322e024b300b3341ef9b21603cc0b41f50b864fd611c8dd` |

原作者报告了 2,221 位整数的 ECPP 素性证书和 208 个指定因子的局部条件。本目录只提取数值输入，未复制其 ECPP 程序或声称本次在 Lean 中验证了该整数的素性。现有构造的局部性质与本次排除完整配对同时成立。

本次新增的 `lucas.json` 用于证明 16 位数 L 的素性。`generate41.py` 生成两条证明需要的常数。`wheel.cpp` 只属于第二条外部旁证。主证明在 [Index41.lean](../Index41.lean) 中。
