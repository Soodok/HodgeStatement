# AI_CONTEXT

## 当前进度（2026-12-05 02:20）

仓库 `G:/HodgeWeave/hodge-faithful` 已完整构建、验证、推送，云端 CI 全绿。**三条缺口中的第三条
（空开集限制为零）本轮已证成**，不再是缺口。

实测状态（Mathlib fc4f59e / Lean v4.36.0）：

```
lake build                       6958 jobs, exit 0
lake build Tests                 exit 0
axiom audit (9 theorems)         仅 {propext, Classical.choice, Quot.sound}
scripts/audit.py                 10 checks, 0 failures, 0 skipped, 342 decls, 30 modules
scripts/mutation_test.py         10 mutations, 10 fired, 0 missed
云端 CI                         6525087 success
```

远端：https://github.com/Soodok/HodgeStatement，head = 6525087。

## 尚未闭合的缺口（剩 2 条，都是真基础设施缺口）

1. **`clayHodgeFaithful_quasiIso_obligation`（最锐）** — `ComplexComparison` 的四个字段里没有
   `QuasiIso toComplex`；`hodgeFiltration` 只读 `C.toComplex`。所以本仓库证明的是「某个滤过」
   满足猜想所需，而不是「这个滤过就是 Hodge 滤过」。`filtration_sharpness` 把这条依赖做成了
   定理：`F^p = ⊤` 等价于每个 comparison 像都落在截断的 range 里，故零态射会把滤过压成离散
   滤过。缺口实质是全纯 Poincaré 引理 + Dolbeault 消解 + Kähler 调和投影；Mathlib 无 complex
   manifold、无 Hodge Laplacian、无椭圆算子理论。见 `HodgeStatement/FaithfulnessObligation.lean`。
2. **`bettiQ_nontrivial_obligation`** — 无人算过具体簇的 `H^k`，非空真只能结构性论证。
3. **几何 Gysin 类** — 需 cup-product、proper pushforward、Betti 上同调的 cycle-class 构造。
   附注：`HasExt (AbSheaf X)` 探针 `failed to synthesize`，因为 Mathlib 在
   `CategoryTheory/Sites` 下几乎没有 `EnoughInjectives`。cup product 不是接线活。

## 本轮（2026-12-05）关闭的缺口：空开集限制为零

`HodgeStatement/EmptyOpenVanishing.lean`（新模块，10 条声明）。论证链条：

1. `Opens.grothendieckTopology` 的定义是「筛 S 覆盖 U ⟺ U 的每个点都落在 S 的某个成员里」。
   `U = ⊥` 没有点，于是**每个筛都覆盖 ⊥**，包括空筛（`bot_sieve_mem`）。
2. 层在空筛处的层条件是空族、故相容、故合并元唯一，于是
   `Subsingleton ((S.obj ⋙ forget).obj (op ⊥))`（`subsingleton_sections_bot`）。
3. 两个伴随串起来（层化 `presheafToSheaf ⊣ sheafToPresheaf`，以及沿 `yoneda.obj ⊥` 加权的
   自由-遗忘伴随 `AddCommGrpCat.free ⊣ forget`），再加 Yoneda，把 `freeZ X ⊥ ⟶ S` 识别成
   第 2 步那个 subsingleton（`hom_freeZ_bot_equiv` / `subsingleton_hom_freeZ_bot`）。
4. 取 `S := freeZ X ⊥`：恒等态射等于零态射，正是 `IsZero.iff_id_eq_zero`，得
   `IsZero (freeZ X ⊥)`（`freeZ_bot_isZero`）。
5. 于是 `HypercohomologyOn X ⊥ K k` 是**从零对象出发**的 hom 空间，故 subsingleton
   （`subsingleton_hypercohomologyOn_bot`），于是 `bettiQRestrict X ⊥ k = 0`
   （`bettiQRestrict_bot_eq_zero`），于是两条 obligation 定理都成立。

接线：`clayHodgeFaithful_emptyRestriction_holds`（obligation 变成定理）、
`clayHodgeFaithful_zero_of_pure`（**coniveau 0 现在只需要纯度，该分支不再有任何未供给前提**）。
README 缺口表从 4 条变 3 条，关掉的那条划掉并写证法梗概。

## 待办（按价值排序）

1. `clayHodgeFaithful_quasiIso_obligation` 是本仓库现在**唯一**的语义忠实性缺口，也是最难的一条。
   要动它等于要造 complex manifold + Dolbeault + 椭圆算子理论，属于新建数学基础设施，不是接线。
2. `bettiQ_nontrivial_obligation`：需要具体算一个簇的上同调。最省的一条可能是 `CP 1`（曲线），
   但那需要 singular cohomology 的 cup product 或 Čech 计算，Mathlib 里同样缺。
3. 度数界与 2c 范围已经做到头了（`ConiveauTwoMul`）；再往前需要 `k ≥ 2c` 时的**正向**结论，
   而那是猜想本身的内容，不是形式化能补的。

## 关键文件路径

- 仓库：`G:/HodgeWeave/hodge-faithful/`
- 本轮新模块：`HodgeStatement/EmptyOpenVanishing.lean`（关闭第三条缺口）
- 上一轮新模块：`HodgeStatement/FaithfulnessObligation.lean`（把 quasiIso 提升为一等缺口）
- 入口：`HodgeStatement/Faithful.lean`（命名空间是 `HodgeStatement.Faithful`，**不在** `HodgeStatement` 下）
- 上游基准：`G:/HodgeWeave/.upstream_audit/statement/`（f65f5af，干净工作树）
- 干净 git 配置：`G:/HodgeWeave/.gitconfig_clean`（空文件，去掉 ghproxy 重写）
- 审计：`scripts/audit.py`；变异：`scripts/mutation_test.py`；公理：`scripts/axiom_audit.py`

## 本轮自己踩的坑（都有工具证据，不是事后回忆）

1. **docstring 插进 docstring，第 5 次**。锚点字符串在注释里也出现。已改为按**行号索引**整体搬移，
   不再用字符串替换定位。这是本项目最高频的自伤模式，写进铁律。
2. `Presheaf.IsSheaf` **不是**类型层面的层谓词。类型版是 `Presieve.IsSheaf`，桥梁是
   根命名空间里的 `isSheaf_iff_isSheaf_of_type`（不是 `Presheaf.isSheaf_iff_isSheaf_of_type`，
   也不是 `Presieve.` 前缀）。指错了会静默地拿不到层条件。
3. `DerivedCategory.singleFunctor` 在这里拿不到可用的 `PreservesZeroMorphisms` 实例，
   `Functor.map_isZero` 用不上；改用 `IsZero.of_iso` 搬运，或干脆绕开它（最终版连
   `singleFunctorIsoCompQ` 都不需要）。
4. 局部 `haveI := abelianAbSheaf X` 会**扰乱** `HasDerivedCategory` 的实例搜索（报
   `Abelian` 对不上），删掉它反而通过。
5. `Nat`-degree 的 `bettiQRestrict` 与 `Int`-degree 的两条 obligation 措辞不同，
   `empty_complement_restriction_is_zero_holds`（Nat + complOpen）不能直接给
   `restriction_from_empty_is_zero_obligation`（Int + ⊥），必须各用各的定理。
5. 提交时把 19 个探针文件一起推上去了，下一个提交 `6525087` 清理掉。
   `scripts/audit.py` 只用 `Probes/Negative.lean` 与 `Probes/Positive.lean`，那两个保留。

---

（以下为历史记录，保留原文，未删改）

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

## 2026-12-04 19:18 —— 恢复数学工作，三个新结果全部上云验证

### 版本结论（先纠正一个我自己反复给错的判断）

**4.36.0 就是最新稳定版**，不是「旧版」。实测：lean4 releases 里 4.36.0 是 prerelease=false 的最新一条
（2026-11-16）；更新的 v4.37.0-rc1/rc2 都是 prerelease=true，且 `v4.37.0` 这个 stable tag 根本不存在
（git ref 404）。mathlib4 同理。所以「先升级到最新版」这件事已经完成了。
试过装 4.37.0-rc2 但失败：elan 从 releases.lean-lang.org 下载超时（实际转 github:443 连不上），
gh release download 只拿到 47MB / 应 687MB，我主动清理了。判断：不值得为 RC 付 700MB + 全量重编。
4.36 线在 11-19 有个更晚的提交 6c9a0a07（在 4.37-rc1 bump 之前），但该 pin 无 cache → 升它等于全量重编。
结论：留在 fc4f59e（正是 v4.36.0 release tag 的 sha）。

### 本轮三个真实数学结果（全部编译通过、公理审计通过、云端 CI 复现）

**1. HodgeStatement/ConiveauTwoMul.lean —— 无条件范围从 k < c 扩到 k < 2c**
关键洞察：`HasHodgeConiveau` 要求存在 p 同时满足 `c ≤ p` 与 `c ≤ k - p`，两条相加即 `2c ≤ k`。
所以定义族在 k < 2c 就空，不必等到 k < c。6 条定理：two_mul_le_of_both / exists_index_of_two_mul_le
（锐性：k=2c 时 p=c 可用）/ no_index_of_lt_two_mul / hasHodgeConiveau_eq_bot_of_lt_two_mul /
generalizedHodgeConjecture_of_lt_two_mul_unconditional / generalizedHodgeConjecture_of_lt_two_mul_subsumes。
后追加 2 条：two_mul_le_of_hasHodgeConiveau（nonzero 类必须有 2c ≤ k，即 Grothendieck 的 k/2 界）、
hasHodgeConiveau_two_mul_le_or_bot。

**2. HodgeStatement/HodgeComponentSwap.lean —— H^{p,q} = conjSubmodule H^{q,p}**
仓库有 hodgeComponent 的定义但从未证明 p/q 交换对称。4 条：conjSubmodule_map_inf（唯一消费 bettiConj
单射的地方，因为 Submodule.map 一般不分配于 ⊓）、hodgeComponent_swap、hodgeComponent_swap_swap、
mem_hodgeComponent_swap_iff。
证法：`rw [conjSubmodule_map_inf, conjSubmodule_conjSubmodule]` 后剩 `inf_comm`。
`map_inf` 需要 Injective：`Submodule.map_inf _ (bettiConj X k).injective`。

**3. 度数界**：nonzero H-coniveau-c 类不能在 k < 2c 出现（依赖 complexify_eq_bot_iff）。
注意这个界**只在 Hodge 侧成立**，HasGeometricConiveau 没有对应约束（Z 可任意余维）。

### 接线与验证

Faithful.lean 新增导出：clayHodgeFaithful_out_of_range、clayHodgeFaithful_component_swap、
clayHodgeFaithful_mem_component_swap、clayHodgeFaithful_degree_bound、clayHodgeFaithful_degree_bound_or_bot。
Tests/Faithful.lean 新增 7 条 example。README 新增两段（2c 范围说明、conjugate pairs、degree bound）。

最终实测：lake build 6952 jobs exit 0；Tests exit 0；axiom audit 9 条全标准公理；
state audit 10 checks / 0 failures / 0 skipped / 308 declarations / 27 modules；mutation 10 fired / 0 missed。
云端 CI：5421e51 与 af4f65a 两次都 success（含 b81975a 共三次）。
远端 head = af4f65ac43dc77441d68b5fd8cf208c276d87899。

### 本轮自己的 bug（新增 4 条）

1. `.wire2.py` 补丁脚本本身被引号截断成语法错误，`python` 直接报 SyntaxError 但我当时看的是 build
   输出（build 成功因为我没改到文件）→ 接了两次空操作还报「wire 完成」。后来加了一步「grep 导出名
   计数」才发现是 0。**教训：改完文件必须验证改动确实落地，不能只看构建结果。**
2. 度数界第一次插入落在 docstring 内部（锚点 `clayHodgeFaithful_out_of_range` 在注释里也出现），
   Lean 报 `unexpected token /--`。改用行号定位 + 整体搬移。
3. ConiveauTwoMul 里 ⨆ 又被写成 ⨆⨆（第二次踩同一个坑）→ `unexpected token '⨆'; expected ','`。
4. 探针 PF.lean 两条 example 是我自己写错（c=0 时要求 H ≠ ⊥ 不成立；omega 没展开 2*3）。
   定理本身没问题，是探针错。

### 下一步可做的方向

仍是三条我明确记录为「未供给」的缺口（都需要新建数学基础设施）：
1. `restriction_from_empty_is_zero_obligation`：需 `freeZ X ⊥` 是零对象（空覆盖的层化极限）。
   本轮探过：mathlib 无 `IsZero (presheafToSheaf ... yoneda.bot)`，且 `freeZMap (⊥≤⊤)` 的零性
   没有现成路径。这是最接近可攻的一条。
2. `bettiQ_nontrivial_obligation`：无人算过具体簇的 H^k，非空真只能结构性论证。
3. 几何 Gysin 类：需 cup-product、proper pushforward、Betti 上同调的 cycle-class 构造。

## 2026-12-04 21:10 -- 本轮新增结构结果（全部已上云）

### 新提交

- 0729387 fix: 纠正 EmptyComplement 里一个错误理由
- 459c77d feat: Hodge 分解族在共轭下不变（HodgeDecompositionConj）
- 363511e feat: 普通猜想恰好落在度数界边界上
- 37456d6 feat: 子 Hodge 结构内 (p,q)/(q,p) 两片互为共轭

### 结果与意义

1. conjSubmodule_hodgePart：`⨆ p, H_ℂ ⊓ H^{p,k-p}` 在共轭下不变。**不是逐点固定**，
   conjSubmodule_hodgeSummand 证明第 p 片被送到第 k-p 片，靠 Fin.rev 重索引。
   推论：每个有理 sub-Hodge 结构的复化是共轭不变的。
2. conjSubmodule_complexify_inf_hodgeComponent：子结构内两片互为共轭。假设承重——
   没有 IsHodgeSubstructure 时左边共轭成 H_ℂ^c ⊓ H^{q,p} 而非 H_ℂ ⊓ H^{q,p}。
3. ordinary_index_is_at_the_bound / ordinary_coniveau_index_admissible：普通猜想在
   k = 2p, c = p，即 2c = k 恰好在边界上。这是它不被度数界判为空真的原因，
   且是算术巧合而非假设，所以机器检查而非叙述。

### 本轮自己的错误（都是被工具抓到的，不是靠读 diff）

1. 又一次把 docstring 插进另一个 docstring（锚点字符串在注释里也出现），Lean 报
   unexpected token. 这是同一模式的第三次。已改为按行号定位后整体搬移。
2. Equiv.iSup_comp 直接改写失败：目标左侧是 iSup (f ∘ Fin.rev)，而引理匹配
   iSup (fun x => g (e x))。改用 le_antisymm + 两侧 iSup_le。已记入模块 docstring。
3. README 引用 iSup_le / le_antisymm 这两个 Mathlib 引理名，audit 的 prose 解析报错。
   已加入白名单（描述「怎么证的」时引用的 Mathlib 引理，不是本仓库声明）。
4. 读 EmptyComplement 时发现我自己早先写的理由是**错的**：yoneda.obj ⊥ 在 ⊥ 处有恒等
   截面，所以「空开集上的自由层没有生成元」不成立。已改写为实际成立的陈述。

### 当前状态

lake build 6954 jobs exit 0；Tests exit 0；audit 10/0/0（320 declarations / 28 modules）；
mutation 10 fired 0 missed；云端 CI 459c77d / 363511e / 37456d6 全 success。
远端 head = 37456d6。

三条缺口仍开且性质未变：restriction_from_empty_is_zero（需空覆盖层化极限，
freeZ X ⊥ 是零对象）、bettiQ_nontrivial（无人算具体簇 H^k）、几何 Gysin 类。
