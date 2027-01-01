# Changelog

## Unreleased

## v0.2.0 (2027-01-01)

Vernier 0.2.0 makes every certified depth a statement about the plan the executor actually runs, adds several
certificate laws that recover depth soundly, speeds up the CPU and GPU executors, and adds device-aware GPU planning.
Certified depths of many atlas rows and planner picks change (mostly down, where a law was tightened to the executed
geometry; up where a new law is sharper). The numbers below are those of the shipped atlas and standard budgets.

### Certified design atlas

- **781 certified designs** out of 1480 rows: 665 in `data/frontier.jsonl` plus 116 antenna-'f' variants in
  `data/frontier_scafix.jsonl` (both loaded by `vernier.atlas()`), spanning $D_{90} \in [0.35, 138.04]\,\mathrm{Hz}^{-1/2}$
  and $8.6 \times 10^7$ to $1.8 \times 10^{26}$ operations. "Certified" means: the row's stored certificate belongs to
  its conformed plan under the current certifier and laws (see [Atlas](atlas.md)). 0.1.0 shipped 733 certified rows;
  18 were withdrawn by the certificate audit and the off-bin shift law below, the 50 rows of shape `h` by the
  unresolved-cell check below, and 116 antenna-'f' variants were added.
  The optional keep-mask and 2-dof row files (`frontier_keep.jsonl`, `frontier_twodof.jsonl`) now hold no certified rows.
- **Fail-closed check of unresolved cells** (`plan_law.uncovered_cell_reasons`): a rectangular lattice whose executed cell
  exceeds the response of the stage in one dimension is refused. The 50 atlas rows of shape `h` are withdrawn: their
  executed second-derivative lattice is a single node per tile (48 rows) or 2x coarser than the certified one (2 rows).
- The last regeneration (one epoch per stage and the antenna-weighted laws below) changed the depth of 263 rows
  against the atlas before it: 168 higher (up to +6 %, one shallow row +46 %), 95 lower (median -5.5 %, at most
  -13.5 %: designs whose first stage reads spectra without per-segment shifts). The best certified depth at a given
  operation count is unchanged below $10^{18}$ and 2-4 % higher above $10^{20}$. 30 `ss_chain` rows carry the
  "unproven" verdict of the current certifier (same depth).
- Fix (atlas API): `AtlasEntry.depth` is now the certified depth of the row's certificate (`cert.power.D_P`, the depth
  `to_design()` returns) for certified rows. It was the row's design-family value before the certification-time caps,
  which is higher on 627 of the 781 certified rows (up to 6x on a few N2 rows), so `Atlas.best()`, `filter()`, `frontier()` and
  `summary()` ranked and reported depths no certificate gives (`best()` picked other rows at 1e17-1e19 b).
  `raw["D"]` keeps the family value. Uncertified rows report their estimate `D`.
- Fix (atlas API): `AtlasEntry.to_design()` attached a row's stored certificate even when the row is no longer
  certified (5 rows withdrawn by the certificate audit kept their old certificate, so `to_design()` returned a
  "certified" design at the old depth). Withdrawn rows now get no certificate.
- Atlas rows, their plans and certificates are regenerated after every number-changing certificate change below
  (each regenerated certificate checked with `vernier lean-emit --row ID --check`).

### Certificates: laws on the executed geometry (number-changing)

- **Executed-geometry certificates.** The certified depth of MTF (N3), N2, short-incoherent (PR), SS-chain and
  closed-form designs is now computed on the lattices, segment sets, thresholds and spectra tables the executor runs,
  not on the design family's idealised geometry:
  - MTF plans: family certifier on the executed geometry (planner knob `mtf_geom`, default `"family"`), executed stage-0
    law of the FDMT / StackSlide tree, and a cap on the plan's own executed-geometry certificate
    (`data/mtf_exec_cert.jsonl`, keyed by the plan's executed signature).
  - N2 plans: executed stage-0 law plus executed child stages (StackSlide, SC and zoom children, final-stage neighbour
    children) in one certificate (N2 law v5, `data/n2_s0fdd_rows.jsonl`); 118 N2 atlas certificates, median -12 %.
  - Short-incoherent / FDMT-subcoherent plans (`data/pr_s0fdd3_rows.jsonl`) and SS-chain plans
    (`data/ss_exec_rows.jsonl`) likewise.
  - A certificate whose plan has no executed-geometry entry is reported as best effort ("unproven"): `report` mode
    keeps its value and flags it, `enforce` mode refuses it. The planner ranks proven certificates first
    (`planner.cert_proven`, report fields `certificate_proven`); a best-effort certificate is picked only when no
    proven candidate fits the budget.
- **Antenna-weighted laws for metric lattices** (number-changing; `vernier.cross_law`): `cross_ant/1` (Lean
  `GwReach.CrossAnt`) certifies `COH_SEGCOMB` stages and `INCOH_DIRECT` stages without per-segment shifts with the
  antenna-weighted mismatch of the executed segments, worst case over the residuals, instead of the uniform-weight
  Minkowski bound; `incoh_ant/1` (Lean `GwReach.IncohAnt`) does the same for `INCOH_DIRECT` stages with per-segment random
  shifts, averaging over the shifts. `VERNIER_CROSS_LAW=c4` restores the earlier laws.
- **Off-bin shift law** for stages on per-detector power spectra (`fft_seg`, `sc_a`, `dib`, `h4`): the certificate
  uses the joint law of source orientation and the source's offset from the bin centre under the executor's random
  lattice shifts (law `offbin_shift/1`, "S1"), instead of assuming bin-centred signals. 463 atlas rows lowered (most
  by a few per cent), 31 withdrawn (13 frontier rows, all 18 keep-mask rows).
- **Per-segment off-bin law** (`offbin_seg/3`, Lean `GwReach.OffbinSeg`, `GwReach.OffbinSegMix`): stages that sum
  per-detector segment powers are certified per segment, with a Chernoff staircase on the moment generating function
  of the segment power instead of the per-segment worst case. Certificates take min(S1 law, per-segment law); MTF,
  N2 and SS-chain rows lowered where the per-segment law binds.
- **Per-box shift mixtures (N2 law v6**, Lean `GwReach.G2Mixture`): because the executor draws its lattice shifts
  independently in every search box, the detection probability is certified as a mixture over the source-to-node and
  source-to-child cell offsets instead of their worst case. 101 N2 certificates raised (median x1.10, max x1.34),
  none lowered.
- **Complete N2 certificates stand alone** (number-changing): an N2 entry with law v6 and the per-segment off-bin pass is
  no longer capped by the design family's depth (`VERNIER_N2_FAMILY_CAP=always` restores the cap).
- **Retained power:** the cos²(√m) retained-power law (`retained_power_law = cos2/1`, Lean `PruneTree.phase_loss_cos`)
  replaces the linear law; 224 N4 rows +0.03 to +2.1 %. `VERNIER_RETAINED_LAW=linear/1` reproduces 0.1.0 values as a
  legacy, non-certified mode.
- **AM capture:** stages on per-detector power spectra apply the antenna-capture factor of `vernier.am_capture`
  (long segments resolve the sidereal antenna sidebands, so the template keeps only the carrier), now per orientation
  cell by default (`psi_cells`; `VERNIER_AM_MODE=psi_avg | worst` for audits). N3 / MTF and H rows lowered 20-86 %,
  short-segment rows by < 2-6 %.
- **Certificate audit:** the closed-form N4 stage law takes each stage's lattice-loss spread from the executed spectra
  provider, and stages that see only part of the read window carry their worst-orientation antenna factor at the
  box sky. 689 rows moved (median -0.8 %); 5 rows certify no depth and are uncertified. `VERNIER_WINDOW_ANTENNA=off`
  reproduces the constant-rate law for audits.
- Sub-bin cross terms: a Lee-Yang bound on the sub-bin cross terms and a 4-dof law for gap-aware certificates are
  default (Lean `PruneTree.SubbinCrossLY`, `GwReach.CondUnion`; `VERNIER_CERT_JOINT=off` restores the old laws).
  Plans with non-centred `segments.select = "list"` fail closed.
- Tile faces: stage instance counts include the templates evaluated twice in the overlap of neighbouring per-tile
  cells (final thresholds rise by <= 1e-3; 21 rows lowered by <= 0.09 %).
- N3 tree law: the drift offset and the Brady residue are averaged jointly (104 N3 rows, median -0.06 %).
- Soundness fixes: fp16 / f16c plans fold the fp16 quantisation bound into the closed-form stage thresholds;
  `q14.bank` (the executor's run-conformance limit) is a rigorous upper bound of the executed bank; braking-index boxes
  are checked against the executed rectangle and equal fd / fdd rules; braking polytope faces are padded on stages that
  do not resolve fdd; SC-A centre column with automatic taps and an odd number of fd columns.

### Planner

- Default search box: per-tile spin-down box (`Target(box_mode="per_tile")`, plan `box.rect_at_fmax: "per_tile"`),
  about 3x fewer templates than the rectangle on a 20-1500 Hz band; `box_mode="rect"` keeps the rectangle. Atlas rows
  stay certified on the rectangle (`planner_shapes.ATLAS_BOX`), which `AtlasEntry.to_design()` uses.
- Wall-clock objectives (`core_s`, `wall`): production price rows (`knobs["price_rows"]`, default on, table
  `rows-ref-s3` measured on the reference CPU after the 0.2.0 kernel speed-ups); joint re-balancing of stage
  false-alarm rates and bank mismatches (`knobs["rebalance"]`, `"joint"` / `"q01"`); per-tile designs re-balanced
  with `"q01"` by default. Operation-count objectives (`b_incl`, `b_excl`), certificates and the atlas are not affected
  by prices.
- Executability: every candidate is checked against the executor's int32 children-bank index range; 19 certified atlas
  rows whose conformed plan exceeds it are flagged `executable: false` (`to_design()` raises, `best()` skips them).
- Degenerate boxes (zero-width fd or fdd range) are routed and seeded by atlas rows priced on the box itself.
- Atlas-shape plans are built for the requested `alpha` (they were always sized for 0.01).
- Planning speed: the children-reach check decides from an analytic bound first (high-budget planning > 25 min ->
  ~20 s); price tables derived from a bench document are named by the document's date, so plan hashes are
  reproducible across days.
- `rank="measured"` (`vernier.plan_search`, `vernier.plan`, `vernier plan --rank measured`): rank candidates by a
  calibrated prediction of the injection-measured depth (`data/depth_calibration.json`); the certificate still states
  the certified depth.
- **Device-aware GPU planning** (opt-in): `vernier.plan_search(..., device="a100" | "l4" | "rtx5060")` or planner knob
  `gpu_device` plans with measured whole-tile GPU prices of that card (`vernier.gpu_price`, `data/gpu_prices.json`,
  `prices.with_gpu_device`) and tiles the plan for its memory. `device="gpu"` keeps the generic core-equivalent factor.
  See [GPU planning](gpu_planning.md).

### Executor and kernels (CPU)

- **Fix (executor, CPU and GPU, number-changing): one epoch per stage.** The metric lattice of a stage is now centred on the segments the
  stage combines (`bank.t_centre`, `src/exec/plan.c` `vn_x_provider_partition` / `stage_centre`; twin and certificate:
  `gap_law.stage_centre`). It was centred on the blocks of a partition of the whole window into stage lengths, which for a
  single-block stage and an even block count is half a stage length away from the data (two published benchmark plans, 46
  certified atlas rows), and a fraction of a block away on 131 more rows. Plan files and their hashes do not change; the
  executed templates of plans with such stages do. Newly conformed plans get other child capacities, caps and, in the last
  digits, final thresholds (child counts of the affected final stages fall by up to 5x), hence other plan hashes.
- Speed, bit-identical: AVX-512 WLS resampler, fused L3-tiled prep, transparent-huge-page arena pool, group-streamed
  `fstat_seg` spectra, AVX-512 COH_SEGCOMB recursion and wide strips, fast A3* children enumeration, AVX-512 child
  strips, exact default stage-0 kernel for `sc_bcc` at q0 = 1, 8-bit stage-0 screen at q0 = 2 / 3; spectra of stages
  without surviving parents are skipped. Switches: `VERNIER_WLS512=0`, `VERNIER_PREP_L3_CHUNK`,
  `VERNIER_ARENA_TILE_POOL=0`, `VERNIER_ARENA_POOL_CAP_MB`, `VERNIER_FSTAT_STREAM=0`, `VN_LATSEG_ISA=avx2`,
  `VERNIER_S0K=0`, `VERNIER_S0K_Q8=0`. The timing configuration of the published figures (vendored AVX-512 FFTW +
  PATIENT wisdom) is described in [Performance](performance.md).
- INCOH_TREE survivors report the executed track centre (CPU and GPU), so the next stage's children enclose the
  source's lineage; results of plans with an INCOH_TREE stage 0 change from stage 1 on.
- Multi-segment `coh_span` stages chirp the fd columns around each segment's midpoint (they lost signal far from the
  reference time).
- A cluster declared by a cap overflow keeps its 25 loudest members searching (`VERNIER_DECLARE_FOLLOW`); band series
  shorter than the selected segments are padded with zero-weight samples instead of failing.
- Per-tile boxes cut into fd / fdd cells: the run merge keeps the union at cell faces (flag `run.CELL_DUP`, count
  `candidates.cell_face_duplicates`) instead of failing with an I5 duplicate error.

### GPU

- Speed: CUDA per-segment fd-column shift and `lmax2` COH_SEGCOMB, GPU children with `exact_cell` / pattern
  enclosures, Kaiser decimation on the device, survivor sort with per-tile key widths, survivor de-duplication by one
  device sort, 8-bit stage-0 screen with coalesced loads. Survivor counts agree with the CPU within fp32 rounding.
- Fixes: `col_shift` stages run on the CPU under the GPU backend where the device path does not support them (they ran
  unshifted before); a cuFFT stream-ordering race (CUDA error 700) is fixed; the GPU running-median prep fills masked
  bins with noise when `prep.mask_fill = "noise"`.
- Small cards (< 12 GiB budget): the stage-0 q0 de-interleave is taken whenever it fits (fp32 rounding class), 8 MiB
  `fstat_seg` cuFFT slabs (bit-identical). Switches `VERNIER_GPU_DEINT_GUARD=legacy`, `VERNIER_GPU_SLAB_LOWVRAM=legacy`.

### Follow-up, real data and injections

- `vernier.followup`: the single-detector veto is a consistency test against an astrophysical signal at the zoom's
  final template (`single_detector="consistency"`, default; `"legacy"` and `"measure"` available): amplitude
  consistency `D = sum_X 2F_X - 2F` and an antenna-pattern cone test. Calibration: 0 / 2509 synthetic signals dismissed
  (legacy 5 / 2509), 48 / 238 synthetic artefacts survive zoom + veto (legacy 87 / 238), 1 / 480 noise controls fire
  (legacy 138 / 480). New fields `single_det_lr`, `single_det_detail`.
- `vernier.followup` zoom check: expected growth starts from the 0.99 lower confidence bound of the initial
  noncentrality (`growth_confidence`, `min_growth_fraction` 0.7; field `sigma_initial_lower`), and the weights come from
  the segments the engine actually used; this removes false rejections of real signals in gapped data.
- `vernier.followup(peak_width="measure" | "veto")` (opt-in): peak-width / volume-compression vetting after
  Martins et al. 2025 (verdict `VETO_PEAK_WIDTH`, fields `peak_*`).
- Running-median plans use the unbiased running-median floor by default (`prep.median_bias = "unbiased"`;
  `"lal"` reproduces older runs). New plan key `prep.mask_fill = "zero" | "noise"`; `vernier.plan_search` arguments
  `median_bias`, `mask_fill`; follow-up sub-plans inherit both.
- `vernier.sftinject` adds CW signals to raw SFT bins before whitening and line masking (checked against lalpulsar
  makefakedata to 0.07 % in power), with a cache-blocked default injector.

### Opt-in capabilities (off by default; default plans unchanged)

- Plan / planner options: per-segment fd-column shift (`col_shift`), [111]-oriented A3* stage-0 bank
  (`a3star_orient`), children enclosure `exact_cell` and pattern children (`bank.enclosure`), exact window half-widths
  (`win_exact`), joint threshold / grid re-balancing (`joint_tg`), finer stage-0 certificate numerics
  (`VERNIER_N2_CERTNUM`, `VERNIER_N3_CERTNUM_NC`).
- Search regions: `Target(braking_index=...)` braking wedge (with `braking_k_hi` age cap and
  `braking_region="curved"` exact curved region), `Target(region="age_consistent")` age-consistent region.
- Statistics: antenna-demodulated coarse spectra `spectra[].antenna = "f"` (4-dof F-statistic of the a, b channels for
  `sc_a`), block statistic `combine.stat = "lmax2"` (Lean `GwReach.lmax2_miss_le`), shared block table
  `combine.blocktab` (APPROXIMATE), random strip offsets for INCOH_TREE (`bank.shift = "strip"`), antenna keep masks
  and term weights (`spectra[].keep_mask`, `term_weight`). The dominant-response 2-dof statistic
  (`spectra[].antenna = "ab"`) is not certifiable off the bin centre: its atlas rows are withdrawn.

### Lean

- New public modules cited by the paper: `GwReach.G2Mixture`, `GwReach.OffbinSeg`, `GwReach.OffbinSegMix`,
  `GwReach.CrossAnt`, `GwReach.IncohAnt`, plus
  `GwReach.SegcombBlocks`, `GwReach.BlockTab`, `GwReach.CondUnion`, `GwReach.FracMerge`, `GwReach.Lmax`,
  `GwReach.SchurShear`, `GwReach.StripShift` and `PruneTree.ColShift`, `SubbinCross`, `SubbinCrossLY`, `SubbinShift`
  (standard axioms only; `lean/Axioms.lean`).

### Compatibility

- The certificate record field `software.version` is the certificate-format version; it stays `0.1.0` in
  Vernier 0.2.0 so that stored atlas certificates and their hashes remain valid.

## v0.1.0 (first public release)

First public release of Vernier at [github.com/hippke/vernier](https://github.com/hippke/vernier).

### Highlights

- **Binary wheel on PyPI**: `pip install vernier-gw` (Linux x86-64, AVX2/FMA; bundles `libvernier.so`, FFTW3f and
  OpenMP; the package is imported as `vernier`).
- **Unified C17 search engine (`libvernier.so`)**:
  - Native LAL SFT v2/v3 reader with fp64 ingress rescaling, running-median or known PSD normalisation, detector-frame
    line masks, and deterministic barycentring/de-chirping pass.
  - Five stage combiners covering the entire cost–sensitivity frontier: incoherent shared tree (`INCOH_TREE` /
    CS-FDMT), incoherent per-template sum (`INCOH_DIRECT` / StackSlide with AVX2 and runtime-dispatched AVX-512
    kernels), coherent shared transform (`COH_DIRECT` / FFT & zoom), coherent per-template segment combination
    (`COH_SEGCOMB`), and max-plus frequency tracking (`MAXPLUS_TRACK`, supporting single- and dual-harmonic wandering
    tolerance $\delta \ge 1$ and optional glitch jumps).
  - Portable scalar reference build (`libvernier_scalar.so`, `-DVN_SCALAR`) alongside the AVX2/FMA build.
  - Tile-level checkpointing and automatic resume, deterministic thread-independent results, and declared survivor caps.
- **Optional CUDA GPU backend (`make GPU=1`)**:
  - Device-resident whole-tile executor with two-stream H2D/compute overlap, automatic per-stage VRAM eviction,
    multi-tile batching, and runtime VRAM budget control (`VERNIER_GPU_BUDGET_MB`).
- **High-level Python API (`import vernier`)**:
  - Lazy top-level imports (`< 1 ms` import time without eagerly loading NumPy/SciPy).
  - `load_sfts`, `Data` (including `Data.synthetic`, `Data.from_arrays`, `Data.from_description`), `LineMask`,
    `Target`, `plan_search`, `Design`, `Certificate`, `SearchResult`, `Candidates`, `sensitivity`, `Injection`,
    `inject`, `upper_limit`, and `atlas`.
  - Optional extras `vernier[pandas]` and `vernier[lal]`, plus `VERNIER_LIB` and `VERNIER_ATLAS` overrides.
- **Planner, interval-arithmetic certifier, and Lean 4 proofs**:
  - Multi-stage planner optimising certified depth $D_P$ under compute (`core-hours`, `gpu-hours`, or elementary
    operations `b`) and RAM budgets, with host micro-benchmark calibration (`vernier calibrate`).
  - Outward-rounded `arb` certifier (`vernier-cert/1`) bounding box false-alarm probability, detection probability at
    depth $D_P$, and per-stage survivor counts.
  - Shipped Lean 4 formalisation (`lean/`, 12 libraries, 118 axiom-checked results in `lean/Axioms.lean`, standard axioms
    only, no `sorry` or `native_decide`, built on Mathlib and Tau Ceti) covering `GwReach.design_guarantee` and the
    accompanying paper's theoretical bounds, plus `vernier lean-emit --check` for verifying emitted certificate instances.
- **Certified design atlas**:
  - 733 certified frontier designs bundled as package data covering $D_{90} \in [0.30, 138.07]\,\mathrm{Hz}^{-1/2}$
    and $8.6 \times 10^7$ to $1.8 \times 10^{26}$ elementary operations.
- **CLI and test suite**:
  - `vernier` command-line interface (`plan`, `certify`, `lean-emit`, `run`, `validate`, `hash`, `calibrate`, `info`).
  - Self-contained C + Python test suite (`make test`, `make test-full`, `make test-gpu`, `make test-lean`,
    `make test-asan`).
