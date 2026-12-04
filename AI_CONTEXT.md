# AI_CONTEXT

## 当前进度

新仓库 `G:/HodgeWeave/hodge-faithful` 已搭好骨架，全部 25 个源码模块就位，**尚未编译验证**，
因为 4.36 的 Mathlib 还在本机构建中。

## 已完成并验证

- 上游 5 文件逐个 sha256 与 `hodge-computer/statement@f65f5af` 一致（`ProjectiveVariety`
  b140a5b7 / `HolomorphicDeRham` 0a446261 / `BettiCohomology` b7b11440 / `Statement` 813126ee /
  `SanityChecks` 08f134ef）。审计脚本把这份哈希写死，改动会失败。
- 19 个结构模块从 4.31 移植版转换：去掉 `module` 头、`public import`、`@[expose] public section`，
  去掉三类 4.31 兼容 hack（`backward.defeqAttrib.useBackward`、
  `backward.isDefEq.respectTransparency`、`attribute [local reducible] TopCat.Sheaf`），
  模块路径 `Vendored.Hodge.` → `HodgeStatement.`。逐一核对无残留。
- 删掉 `@[expose] public section` 后发现 17 个文件留下孤立 `end`（section 的配对结尾），已全部移除；
  复核后 namespace/end 平衡。**这是没跑过一次构建前纯文本阶段就能抓到的错误**，靠的是 EOF 前的
  `end` 计数，不是靠编译。
- `CycleClassPinned.lean` 从 4.31 版继承了 26 处 `\`` 转义反引号（我早期写入时的产物），已清除。
- `imports` 全解析：本地 0 未解析；39 条 Mathlib import 在 4.36 源码树里 0 缺失。
- `scripts/audit.py` 跑过 `exit 0`，8 项检查全 PASS（此前有 8 次失败，逐一修）。

## 当前阻塞

**Mathlib 4.36 未编译完。** `/g/HodgeWeave/mathlib-mirror/mathlib4` 是 fc4f59e（正是本仓库 pin），
后台在跑 `lake build Mathlib`，进度约 5000/18256（olean 约 2100）。预计数小时。

离线 cache 不可用：`mathlib4.cache.lean-lang.org` 三个 URL 全 404 / 连接失败；GitHub release 对
fc4f59e 也无 asset。只能源码编译。

依赖拉取曾连续失败，根因已定：git 全局配置 `url.https://ghproxy.imciel.com/https://github.com.insteadOf`
把 github 重写到被限流的代理。修法是 `GIT_CONFIG_GLOBAL=/g/HodgeWeave/.gitconfig_clean`（空文件）。
直连 git/gh 正常。

## 待办（按顺序）

1. Mathlib 编译完 → 在 `hodge-faithful` 里 `lake build`，逐个修 4.36 下的真实错误。
   预期会有一些：4.31→4.36 的定义可归约性变好，原先被 hack 掩盖的 `rfl` 可能改为直接通过，
   但也可能有个别证明依赖了旧行为。**未验证，不能假设零错误。**
2. 跑 `Tests/Faithful.lean`；跑 `scripts/audit.py` 的负向/正向双探针。
3. `#print axioms` 审计 9 条关键定理。
4. 建 GitHub 仓库（gh token 有 repo 权限），推 main。
5. 关闭 lean-dojo PR #14 并在该 PR 留言指向新仓库。

## 关键文件路径

- 新仓库：`G:/HodgeWeave/hodge-faithful/`
- 上游基准：`G:/HodgeWeave/.upstream_audit/statement/`（f65f5af，干净工作树）
- 4.36 Mathlib 源码+构建：`G:/HodgeWeave/mathlib-mirror/mathlib4/`
- 构建日志：`G:/HodgeWeave/.m436c.log`
- 旧的 4.31 移植版（PR #14 的来源）：`G:/HodgeWeave/proofmesh-dsh-swarm/millennium/`
- 干净 git 配置：`G:/HodgeWeave/.gitconfig_clean`（空文件，去掉 ghproxy 重写）

## 判断记录（非事实，供后续参考）

- 升 4.36 而不是继续 4.31 patch：4 个 shim 在 4.36 全部不需要（`Topology/Algebra/Projectivization`
  存在、`LinearAlgebra/Alternating/Basic` 有 `IsAddApply`/`IsSMulApply` 实例、
  `MvPolynomial/Homogeneous` 有 `eval_smul`、`StupidTrunc` 是完整 319 行），三类 hack 也都不需要。
  这是升级的真实收益，不是版本洁癖。

## 2026-12-04 14:41 追加（骨架完成，等构建）

已完成并静态验证：
- `scripts/audit.py` 9 项检查；无构建时 2 项显式 SKIP 且不假装通过（`state audit: OK, but 2 check(s)
  SKIPPED`）。
- `scripts/mutation_test.py` 7 条静态变异全部触发 exit=1；构建相关 1 条明确 SKIP。
- 交叉核对：上游 5 文件共 180 条声明、我们 19 模块 110 条、**命名冲突 0**；我们模块引用的
  144 个项目内标识符**全部可解析**；39 条 Mathlib import 在 4.36 源码树里**0 缺失**。
- 移植版的 22 条 port-only 声明（4.31 补丁产物，如 `constCSmulMap_add`、`stupidTruncMonoF`）
  我们 19 模块**一条都没引用**，所以上游 5 文件可以原样 vendor。这是升级 4.36 可行的关键前提。
- 已清 `CycleClassPinned.lean` 里 26 处 `\\`` 转义反引号（4.31 版遗留，我早期写入的产物）。
- 已建 git 仓库，41 个文件 staged，尚未 commit（等构建通过再提交，避免提交未验证代码）。

等待中的后台任务：
- `bash-72cd9ffd604f4309` 运行 `.wait_and_build.sh`：轮询 `.m436c.log` 的 LOOP_DONE，Mathlib 编完后把
  镜像的 `.lake/packages/*/.lake/build` 复制进新仓库（避免二次全量编译），再跑 `lake build`，
  日志落 `.repo_build.log`，末行 `REPO_BUILD_DONE exit=N`。

cache 端点的正确说法（纠正我之前的判断）：
- 真实端点是 `https://cache.mathlib.org`（见 `Cache/Infra.lean:121 publicCacheEndpoint`），
  **不是** `mathlib4.cache.lean-lang.org`（该域名 DNS 不存在，我此前一直测错域名）。
- 路径布局是 `root/f/<file>`（`Cache/Location.lean` 的 `filesDir`）。
- 但对 fc4f59e 直接 GET 仍 404，且 `lake exe cache get` 在新仓库里因依赖拉取失败未跑通。
- 结论未变：**只能源码编译**，但原因要记对——不是「官方 cache 全 404」，而是端点在 cache.mathlib.org，
  该 pin 无对应产物，且依赖网络不稳。

## 2026-12-04 16:13 —— 构建完成，全部验证通过

### 实测结果（全部在 Mathlib fc4f59e / Lean v4.36.0 上）

```
lake build                        6948 jobs, exit 0, 0 errors
lake build Tests                  built, exit 0
axiom audit (9 theorems)          仅 {propext, Classical.choice, Quot.sound}
scripts/audit.py                  10 checks, 0 failures, 0 skipped
scripts/mutation_test.py --with-build   10 mutations, 10 fired, 0 missed
```

### 唯一的真实 4.36 不兼容点

`CoefficientInjectivity.lean` 的 `bettiToComplex_injective`。4.31 版用的是「先 rw 再 assoc」
的改写链；在 4.36 上 `rw` 在 `instances` 透明度下匹配模式，而 `BettiQOn`/`HypercohomologyOn`
是普通 `def`，不展开，于是 `(hypercohomologyMap ?f) ?x` 匹配不上 `z`；把模式展开也无用，因为
`z ≫ m` 整个类型在 implicit 透明度下都不成立。

正解是上游 PR #1 的形态：不用改写链，直接用 `IsSplitMono.mk' ⟨n, hshift⟩` +
`(cancel_mono m).1 h`。因为**项级 defeq 检查走 `default`（半可归约）透明度，能看穿 `BettiQOn`；
而 `rw` 走 `instances` 透明度，看不穿**。所以同一个事实，改写式写法需要透明度开关，项级写法
一个开关都不需要。这解释了为什么 4.31 版需要 `backward.isDefEq.respectTransparency false`
——不是因为库不同，是因为证法不同。

### cache 的正确结论（此前判断有误，已纠正）

- 真实端点是 **https://cache.mathlib.org**（`Cache/Infra.lean:121`）。
- `lake exe cache get` 在 `lake-manifest.json` 存在时可用，**成功下载 6575 个文件 / 117 秒**。
- 之前 404 是因为我自己拼的 URL 路径不对（布局是 `root/f/<repo>/<sha>/...`，不是 `root/<sha>.tar.bz2`）。
- 所以「4.36 无法用 cache」这个结论是**错的**，真相是：需要先有 manifest 才能用 cache 客户端。

### 自己的 bug（这轮新增）

1. `mutation_test` 第一版对绝对路径 `cp -r .lake`，3GB × 10 次不可行；Windows 非管理员又不能建符号链接
   （WinError 1314）。改成：静态变异用副本（不含 .lake），依赖构建的变异**就地改真树 + finally 恢复**。
2. line 修复时我用 Python 字符串替换写进了 `>>` 和零宽空格，编译前就靠肉眼发现并修掉。
3. 负向探针的变异两次「没触发」，两次都不是脚本问题而是变异本身无效：
   一次把 tactic 改成 `simp` 但 `simp` 证不出 `complexify ⊤ = ⊤`；
   一次换成 `complexify ⊥ = ⊥` 但 `complexify_bot` 收 `k : ℕ` 而例子里是 `k : ℤ`。
   **两次都是靠变异测试没触发才发现的，不是靠读 diff。**
4. 审计脚本在 Windows 上 subprocess 用 GBK 解码 Lean 的 UTF-8 输出 → 崩溃。已显式 `encoding="utf-8"`。

### 下一步

1. 提交并推送（这一步会触发 GitHub Actions，用云端 cache 全新构建，验证可复现性）。
2. 建 release / 更新 README 徽章。
3. 向 hodge-computer/statement 提 issue 或 PR，指向本仓库。
