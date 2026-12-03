# 搭建报告（2026-12-03）

## 做了什么

在 `~/workspace/ns-mathlib-foundations/` 建好一个可推送的 Lake 工程（本地已 git init 并完成初始提交，未推送）：

- `Brick0b.lean`、`BrickI.lean`、`BrickI2.lean`：自目标目录 `hidden_files/work/` **只读复制**（md5 与源文件逐一核对一致），保持顶层模块名与 `import Brick0b` 式互引；同目录其他文件（BrickI3/BrickI4/Brick0a_statement 等）未碰。
- `lakefile.toml`：Mathlib 以完整提交哈希 `0df444a360eaa60ab8c11dca51a86af692955474` 钉扎；三块砖由一个 `Bricks` 库以 globs 收拢。
- `lake-manifest.json`：由 FC 克隆的 manifest 派生（根包名按 Lake 自身编码写作 `«ns-mathlib-foundations»`，mathlib 的 inputRev 与 lakefile 的哈希对齐，其余 8 个传递依赖原样保留）。
- `lean-toolchain`：`leanprover/lean4:v4.33.1`。
- `Audit.lean`：10 个招牌声明的 `#print axioms` 审计清单（不进库构建）。
- `.github/workflows/lean.yml`：push / 手动触发 → 清理预装大件腾磁盘 → 装 elan → actions/cache 恢复 `.lake` → `lake exe cache get` → `lake build` → 跑 Audit.lean（出现 sorryAx 即判失败）→ 各步耗时与审计输出写入 job summary。
- `README.md`：项目说明、砖块状态表、本地构建法、CI 说明；信用口径按实情写明（MemSobolev 与 fourier_memL1 出自 Mathlib，本仓做的是打包层与组装/定量/高阶部分）。

## 本地验证到哪一步（实测）

- lakefile 可解析、工程能解析出钉扎的 Mathlib 依赖：`lake env lean --version` 在本工程下返回 Lean 4.33.1。
- **整仓 `lake build` 成功**（35 秒）：只有 BrickI / Brick0b / BrickI2 三个模块被编译，Mathlib 全部走 FC 克隆已建好的缓存、未重编。警告仅两条且与前两班报告一致（BrickI 一条 unusedSectionVars linter 提示、BrickI2 一条 ring_nf 的 info 提示），无错误。
- **公理审计本地实跑通过**：`lake env lean Audit.lean` 约 6 秒，10 个声明全部只依赖 `[propext, Classical.choice, Quot.sound]`，无 sorryAx。
- 本地验证的借力方式（如实说明）：本工程 `.lake/packages/` 下 9 个包目录是指向 FC 克隆的**符号链接**（`.lake/` 已 gitignore，不进仓库）。**注意：不要在本机对本工程跑 `lake update`**——会透过符号链接操作 FC 的包目录且需要联网；全新克隆到别处时 Lake 会按 manifest 正常拉包，不需要符号链接。

## 只有首发 Actions 运行才能证明的（未验证，不夸大）

- 全新克隆的端到端流程：elan 在线安装、mathlib 仓库克隆 + `lake exe cache get` 的实际下载量与耗时。
- 运行器磁盘余量：标准运行器可用空间约 14GB，清理步骤已加，但 Mathlib 缓存解压后的实际占用要首跑才知道。
- actions/cache 总量：缓存路径含 mathlib 的 `.lake/build`（数 GB），GitHub 每仓缓存上限 10GB；若首跑保存超限，把缓存路径收窄为仅 `.lake/build`、Mathlib 每跑重新 `cache get` 即可。
- CI 各步耗时（job summary 会在首跑后给出真实数字）。

## 推送方法（等 Lewis 把 SSH 公钥加到 GitHub 后，由主 Muse 执行）

```sh
cd ~/workspace/ns-mathlib-foundations
git remote add origin git@github.com:noneNAME114/ns-mathlib-foundations.git
git push -u origin main
```

前提：先在 GitHub 上建好空仓库 `noneNAME114/ns-mathlib-foundations`（公开），且本机公钥 `~/.ssh/id_ed25519.pub` 已加入该账号。

## 一个小注记

初始提交用了仓库级 git 身份 `noneNAME114 <noneNAME114@users.noreply.github.com>`（旧式 noreply 地址）。若推送后提交未被 GitHub 正确归属到账号，推送前把邮箱改成账号设置里带数字 ID 的 noreply 地址并 amend 即可；PR 的署名按 PR 作者账号计，不受此影响。
