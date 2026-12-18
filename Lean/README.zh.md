# 严格蜘蛛定理的 Lean 4 形式化

**Qingyong Liu** · [ORCID](https://orcid.org/0009-0005-9968-512X) · [英文说明](README.md) · [论文](https://doi.org/10.5281/zenodo.25373264)

一棵蜘蛛由任意正数条正整数长度的路径在一个端点处合并得到，包含路径的情形。记 $\mu$ 为极大独立集的最小大小。当 $r\ge 1$ 且 $2r<\mu$ 时，任一相交的独立 $r$ 元集族的规模均不超过首选叶处的完整星族。等号成立当且仅当该族是一个达到最大规模的完整星族，中心可以是任何达到这一规模的顶点。

若存在奇数腿，首选叶为任一最短奇数腿的叶。若腿长全为偶数，首选叶为任一最长腿的叶。两条声明均在 `General.Palomar` 命名空间中。

- `strictSpiderConclusion` 适用于任一首选叶。
- `strictSpiderTheorem` 给出满足结论的首选叶的存在性。

[题目文件](Challenge.lean)中的两处占位只用于陈述。[证明文件](Solution.lean)不导入题目文件。论文自足，Lean 证明复用了[非严格版的图模型和规模界](https://doi.org/10.5281/zenodo.24993414)，再证明严格范围内的等号分类。边界 $2r=\mu$ 不在分类范围内。

## 复现

安装 [Elan](https://lean-lang.org/install/) 后，在仓库或复现包的 `Lean/` 目录运行以下命令。首次下载依赖需要联网。

```sh
lean --version
lake exe cache get
lake build Solution StrictStage Challenge
lake env lean -DwarningAsError=true Solution.lean
```

工程使用 Lean 4.37.0。主定理的公理依赖应仅含 `propext`、`Classical.choice` 和 `Quot.sound`。详见[证明导航和复核范围](README.md)。OpenAI ChatGPT/Codex 参与了证明、形式化、编程和内部复核。预印本尚未经过外部同行评审。
