# Python API Reference

Vernier's high-level Python interface wraps the C/CUDA search engine, planner, certifier, and certified design atlas
behind a small set of objects and functions. All public symbols are exported lazily at the top level of `vernier`
(PEP 562 `__getattr__`, so `import vernier` stays under 1 ms without eagerly importing NumPy or SciPy).

## Real-data workflow sketch

*(Illustrative real-data snippet; requires SFT files and LAL ephemerides or a timing table. For a self-contained
runnable example, see [Quickstart](quickstart.md).)*

```python
import vernier

# 1. Load SFTs (or generate synthetic data with vernier.Data.synthetic)
data = vernier.load_sfts("H1/*.sft", "L1/*.sft", band=(190.0, 210.0))

# 2. Describe a directed isolated neutron-star target
target = vernier.Target(
    ra="08h52m01.4s",
    dec="-46d17m53s",
    f=(190.0, 210.0),
    age_yr=700,
    name="Vela Jr.",
)

# 3. Plan and certify an optimal multi-stage search for a compute budget
design = vernier.plan_search(target, data, budget="10 core-hours", device="cpu")
print(design.certificate.summary())

# 4. Run with automatic checkpoint & resume
result = design.run(data, threads=8, checkpoint="runs/velajr")
print(result.summary())
result.save("runs/velajr_result")

# 5. Certified strain sensitivity h0(f) = sqrt(S_n(f)) / D90
sens = vernier.sensitivity(design, data, band_width=1.0)
print(sens.at(200.0))
```

## Public API overview

| Category | Functions | Classes |
|---|---|---|
| Data loading | [`load_sfts`](#load_sfts), [`gwosc.fetch`](#gwoscfetch) | [`Data`](#data), [`LineMask`](#linemask) |
| Target description | — | [`Target`](#target) |
| Planning & certification | [`plan_search`](#plan_search) | [`Design`](#design), [`Certificate`](#certificate) |
| Execution & results I/O | — | [`SearchResult`](#searchresult), [`Candidates`](#candidates) |
| Sensitivity & injections | [`sensitivity`](#sensitivity-function), [`inject`](#inject), [`upper_limit`](#upper_limit) | [`Sensitivity`](#sensitivity-class), [`Injection`](#injection), [`InjectionResult`](#injectionresult), [`UpperLimit`](#upperlimit) |
| Certified design atlas | [`atlas`](#atlas-function) | [`Atlas`](#atlas-class), [`AtlasEntry`](#atlasentry) |

---

## Data loading

### `load_sfts`

```python
vernier.load_sfts(
    *paths,
    band=None,
    detectors=None,
    noise=None,
    sqrt_sn=None,
    masks=(),
    timing=None,
) -> Data
```

Load LAL SFT v2/v3 files from paths, directories, or glob patterns (e.g., `"H1/*.sft", "L1/*.sft"`). Convenience alias
for `Data.from_sfts(...)`.

- **`*paths`**: one or more file paths, directories containing `*.sft`, or glob patterns.
- **`band`**: optional `(f_lo, f_hi)` tuple in Hz; verified against the common SFT frequency coverage.
- **`detectors`**: optional ordered detector names (e.g. `("H1", "L1")`). Auto-detected from SFT headers if omitted.
- **`noise`**: `"running_median"` or `"known"`. Defaults to `"known"` when `sqrt_sn` is provided, otherwise
  `"running_median"`.
- **`sqrt_sn`**: known single-sided ASD `sqrt(S_n)` per detector (scalar float, sequence, or `{det: float}` mapping).
- **`masks`**: iterable of `LineMask`, `(det, f_lo, f_hi[, t_lo, t_hi])` tuples, or dicts.
- **`timing`**: barycentring timing source — path to a `vernier-timing/1` `.npz` file, a list of
  `vernier.ephem.TimingTable` objects, `"lal"` (default when `None`; requires the optional `[lal]` extra), or
  `"analytic"` (for synthetic tests).

### `Data`

Represents a multi-detector SFT dataset. Construct with `load_sfts`, `Data.from_sfts`, `Data.from_arrays`,
`Data.from_description`, or `Data.synthetic`.

**Classmethods**

- `Data.from_sfts(*paths, band=None, detectors=None, noise=None, sqrt_sn=None, masks=(), timing=None) -> Data`
- `Data.from_arrays(arrays, *, T_sft=None, k0=None, noise="known", sqrt_sn=None, masks=(), timing=None, band=None, window_gps=None) -> Data` — validates finite SFT bins (rejects `NaN`/`Inf` with `ValueError`).
- `Data.from_description(path_or_dict) -> Data`: load a `vernier-data/1` JSON file or dictionary (see
  [Data & SFTs](data.md)).
- `Data.synthetic(band, duration_days=1.0, *, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0, start_gps=1368975618.0, duty=1.0, seed=0, timing="analytic", noise="known", pad_hz=0.05, masks=()) -> Data`:
  generate stationary Gaussian SFTs in memory (`E[|X_k|^2] = T_sft * S_n / 2`).

**Attributes & properties**

- `detectors: tuple[str, ...]` — ordered detector codes.
- `T_sft: float` — SFT duration in seconds.
- `window_gps: tuple[float, float]` — nominal observation window `(t_start, t_end)` in GPS seconds.
- `duration: float` — observation span in seconds.
- `f_range: tuple[float, float]` — common frequency coverage across detectors in Hz.
- `band: tuple[float, float] | None` — active selected frequency band in Hz.
- `noise: str` — `"running_median"` or `"known"`.
- `sqrt_sn: tuple[float, ...] | None` — known per-detector ASD floors when `noise == "known"`.
- `masks: tuple[LineMask, ...]` — attached detector-frame line masks.
- `n_sfts: dict[str, int]` — number of SFTs per detector.
- `duty_cycle: dict[str, float]` — fraction of `window_gps` covered by SFTs per detector.
- `layout_sha256: str` — SHA-256 layout hash matching `vn_data_layout_sha256` in C.
- `layout: dict` — `vernier-plan/1` data layout dictionary.

**Methods**

- `select_band(f_lo, f_hi) -> Data`: return a view restricted to `[f_lo, f_hi]` Hz.
- `with_masks(*masks) -> Data`: return a new `Data` with additional line masks appended.
- `asd(band=None, *, width_hz=1.0, max_sfts=160) -> dict`: harmonic-mean ASD `sqrt(S_n)` per sub-band (keys `f_lo`,
  `f_hi`, `f_mid`, `sqrt_sn`, `per_detector`).
- `to_sfts(directory, *, prefix="") -> list[Path]`: write an in-memory / synthetic dataset to merged LAL SFT v3 files.
- `summary() -> str`: one-line summary.

### `LineMask`

```python
vernier.LineMask(detector, f_lo, f_hi, t_lo=0.0, t_hi=0.0)
```

Frozen dataclass representing a detector-frame frequency line veto. Setting `t_lo = t_hi = 0.0` masks `[f_lo, f_hi]` Hz
across the full observation span; passing positive GPS times masks only SFTs overlapping `[t_lo, t_hi]`.

### `gwosc.fetch`

```python
vernier.gwosc.fetch(
    detectors,
    gps_start,
    gps_end,
    band,
    *,
    run="O4a",
    sample_rate=4096,
    dq_flag=None,
    T_sft=1800.0,
    pad_hz=None,
    tukey_alpha=0.001,
    gate=True,
    gate_sigma=10.0,
    max_gated_frac=0.10,
    line_masks=True,
    timing=None,
    cache=None,
    out_sfts=None,
    timeout=120.0,
) -> Data
```

Fetch public gravitational-wave strain data from [GWOSC](https://gwosc.org), select science segments (`CW_CAT1` with
automatic fallback to `DATA`), download only the needed HDF5 files (streaming, resumable via HTTP `Range`, and cached
outside the repository under `~/.cache/vernier/gwosc` or `$VERNIER_CACHE/gwosc`), apply Tukey windowing and optional
glitch self-gating, build narrow-band LAL-normalised SFTs, and attach public instrumental line masks.

Requires the optional `[gwosc]` extra (`pip install -e ".[gwosc]"`). Pass `out_sfts="path/to/dir"` to persist merged
LAL SFT v3 files and return `Data.from_sfts(...)`. Helper functions in `vernier.gwosc`:

- `fetch_segments(detector, gps_start, gps_end, *, run="O4a", sample_rate=4096, flag=None, cache=None)`
- `find_strain_files(detector, gps_start, gps_end, *, run="O4a", sample_rate=4096, cache=None)`
- `fetch_line_masks(detectors, *, run="O4a", band=None, gps_range=None, cache=None)`
- `fetch_hardware_injections(run="O4a", *, cache=None)`
- `make_sft_from_strain(strain, fs, k0, n_bins, *, tukey_alpha=0.001, gate=True, gate_sigma=10.0)`

---

## Target specification

### `Target`

```python
vernier.Target(
    ra,
    dec,
    f,
    *,
    age_yr=None,
    fd=None,
    fdd=None,
    braking_index=None,
    k_hi=5.0,
    braking_k_hi=None,
    ref_time=None,
    wander=0,
    name=None,
    box_mode=None,
    braking_region="polytope",
    region=None,
    min_age_yr=None,
)
```

Describes a directed continuous-wave search box for an isolated neutron star.

- **`ra`, `dec`**: sky position in radians (`[0, 2*pi]`, `[-pi/2, pi/2]`) or sexagesimal strings (`"23h23m27.9s"`,
  `"+58d48m42s"`, `"08:52:01.4"`, `"-46:17:53"`).
- **`f`**: `(f_lo, f_hi)` frequency band in Hz (`0 < f_lo < f_hi`).
- **`age_yr`**: characteristic age in years (`fd in [-f/tau, 0]`, `fdd in [0, k_hi * f / tau^2]`). Mutually exclusive
  with `fd`.
- **`fd`**, **`fdd`**: explicit `(lo, hi)` bounds in Hz/s and Hz/s².
- **`braking_index`**: optional braking-index wedge `n_lo * fd^2 / f <= fdd <= n_hi * fd^2 / f` inside the `fd` range,
  as an `(n_lo, n_hi)` pair (e.g., `(2.0, 7.0)`, the LVK / Weave convention) or `"default"`, which selects
  `Target.DEFAULT_BRAKING_INDEX = (0.0, 7.0)`. `None` (default) searches the full age box. Use it with
  `box_mode="per_tile"`: the wedge is then clipped in every frequency tile, while `"rect"` searches its bounding
  rectangle. The default wedge contains the whole `n in [2, 7]` region of LVK's Weave searches and every source of an
  Einstein@Home-type age box whose braking index lies in `[0, 7]`, at about half the templates of the per-tile age box
  (`k_hi = 7`, 20-1500 Hz); it does **not** search sources with `n > 7` (in an age box these are the ones with small
  `|fd|` and comparatively large `fdd`, about two thirds of a `k_hi = 7` box's volume) or `n < n_lo`. See
  [method.md](method.md#braking-index-wedge) for what the wedge excludes and the measured-pulsar caveat.
- **`braking_k_hi`**: optional age cap of a braking wedge, `fdd <= braking_k_hi * f / tau^2` (the wedge intersected with
  the age box of that `k_hi`; needs `age_yr` and `braking_index`). Without it a wedge with large `n_hi` extends beyond
  the age box and can cost more than the box itself; e.g. `braking_index=(0.0, 50.0), braking_k_hi=7.0` searches the
  part of a `k_hi = 7` age box with `n <= 50`.
- **`ref_time`**: optional GPS reference epoch (defaults to the midpoint of `data.window_gps` during planning).
- **`wander`**: spin-wandering tolerance `delta` in bins per segment (`0` for rigid phase evolution; positive `int` or
  `(down, up)` tuple for max-plus / Viterbi track searches).
- **`name`**: optional human-readable target label.
- **`box_mode`**: `"per_tile"` (default, plan `box.rect_at_fmax: "per_tile"`) evaluates the age / braking rules at each
  tile's own upper frequency (plus the lattice's covering pad), so every source of the per-frequency box is still covered
  while a 20-1500 Hz age box needs about 3x fewer templates; with `braking_index` it also clips each tile to the braking
  region (`n_lo fd^2/f <= fdd <= n_hi fd^2/f`) by a chord / tangent polytope. `"rect"` (plan `box.rect_at_fmax: true`)
  searches the spin-down box evaluated at `f_hi` in every frequency tile.
- **`braking_region`**: with `braking_index` and `box_mode="per_tile"`, `"polytope"` (default) or `"curved"` (plan
  `box.fdd.region: "curved"`): every bank keeps only the lattice points whose covering box meets the exact curved
  braking region (one f interval per lattice column). Fewer templates on banks that resolve fdd and have a wide fd
  range per tile (no fd cells); CPU only (a GPU request runs on the CPU).
- **`region`**: `None` (default: the rules above) or `"age_consistent"` (opt-in): search only sources that spin down
  with a constant braking index `n >= 0` and are at least `min_age_yr` old, `0 <= fdd <= |fd| / tau_a + fd^2 / f`
  inside `fd in [-f/tau, 0]` (plan `box.fdd: {"rule": "braking", ..., "age_tau_s": tau_a}`). Needs `age_yr`; implies
  `box_mode="per_tile"`; `braking_index` defaults to `(0, 1e6)` (all `n >= 0`) and may narrow it. About 12 % of an
  Einstein@Home-type age box (`k_hi = 7`): it does **not** search sources whose `fdd` is not explained by a constant
  braking index at that age (glitch recovery, timing noise, variable `n`, younger than `tau_a`), nor most of the
  published Cas A searches' own regions. See [method.md](method.md#age-consistent-region).
- **`min_age_yr`**: minimum true age `tau_a` of the age-consistent region in years (default `age_yr`; use the lower end
  of the remnant's age estimate). With `braking_k_hi=k` the region keeps the lattice of the `k` age box, so a design
  planned for that box (e.g. `k = 5`, the default age rule) searches a subset of its templates and keeps its certificate.

Example (age-consistent region of Cas A, opt-in):

```python
target = vernier.Target("23h23m27.9s", "+58d48m42s", (20.0, 1500.0), age_yr=330, region="age_consistent")
box = target.to_box(ref_time=1384743618.0)
# box["fdd"] == {"rule": "braking", "n_lo": 0.0, "n_hi": 1e6, "age_tau_s": 330 * 365.25 * 86400}
# box["rect_at_fmax"] == "per_tile"
```

**Classmethods & methods**

- `Target.from_degrees(ra_deg, dec_deg, f, **kwargs) -> Target`
- `Target.from_box(box, *, wander=0, name=None) -> Target`
- `with_band(f_lo, f_hi) -> Target`
- `to_box(ref_time=None) -> dict`
- `summary() -> str`

**Properties**: `sky`, `bandwidth`, `fd_range`, `fdd_range`, `wander_delta`.

---

## Planning and certification

### `plan_search`

```python
vernier.plan_search(
    target,
    data,
    budget,
    *,
    device="cpu",
    alpha=0.01,
    p_det=0.9,
    max_ram_gb=None,
    shapes="auto",
    prices=None,
    time_limit_s=120.0,
    workers=1,
    seed=4711,
    allow_approximate=None,
    rank="certified",
    rebalance=None,
    median_bias=None,
    mask_fill="zero",
) -> Design
```

Optimises and certifies a multi-stage Vernier search ladder maximising certified sensitivity depth `D_P` within
`budget` and memory constraints.

- **`budget`**: human-readable string (`"10 core-hours"`, `"30 min"`, `"600 core-s"`, `"2 gpu-hours"`, `"1e13 ops"`,
  `"1e13 b_excl"`) or positive number in seconds.
- **`device`**: `"cpu"`, `"gpu"` (or `"cuda"`), `"auto"`, or a GPU model `"a100"`, `"l4"`, `"rtx5060"`. A GPU model
  plans with that card's measured whole-tile price model and tiling (`design.report["gpu"]`; see
  [GPU planning](gpu_planning.md)); the certificate is the same as for any plan. Plain `"gpu"` without a calibrated
  CUDA price table maps GPU time via a reference throughput factor (`25×` one CPU core). Either way the design is bound
  to `design.device = "gpu"`.
- **`alpha`**: target box false-alarm probability in `(0, 1)` (default `0.01`).
- **`p_det`**: target detection probability in `(0, 1)` (default `0.9` for `D90`; use `0.95` for `D95`).
- **`max_ram_gb`**: working-set memory cap in GiB (defaults to `VERNIER_PLAN_MAX_RAM_GB` or the 59 GiB reference cap;
  `0` or `float("inf")` disables).
- **`shapes`**: `"auto"` or a sequence of ladder shape names (e.g., `["fdmt_subcoh_zoom", "mtf", "sc_bcc"]`). Unknown
  shape names raise `ValueError`.
- **`prices`**: built-in price table name (default `"paper-M2"`), calibrated JSON path, or `vernier-prices/1` dict.
- **`time_limit_s`**: planner wall-clock limit in seconds.
- **`workers`**: parallel planner workers across ladder shapes.
- **`rank`**: how candidate designs are compared (see [Ranking by measured depth](#ranking-by-measured-depth)).
  `"certified"` (default) picks the highest certified depth; `"measured"` picks the highest predicted
  injection-measured depth.
- **`rebalance`**: wall-clock budgets only (core-s / wall time, never operation counts): SC-BCC designs keep their
  certified depth and false-alarm bound while the planner moves their stage thresholds and bank mismatches to the
  cheapest wall-clock balance under the memory limit (measured 1.6x faster on two high-budget designs). `None` uses the
  default: `"joint"` (all stages; about 2-9 min of planning per SC-BCC plan) for rectangle boxes and `"q01"` for the
  per-tile box, where a joint search re-counts the per-tile templates of every candidate (5-15 min per plan; pass
  `rebalance="joint"` to request it; a faster per-tile joint search is planned). `"q01"` re-balances only the first two
  thresholds and the stage-0 mismatch (15-45 s on rectangles, about 2x that on per-tile boxes); `False` keeps the atlas
  thresholds.
- **`median_bias`**: running-median floor estimator, written as `prep.median_bias` into plans for
  `noise="running_median"` data (known-noise plans are unchanged). `None` (default) = `"unbiased"` (statistic scale 1
  within ~1e-3); `"lal"` = the conventional LAL-biased running median (~1.1 % high), for reproducing older runs. A plan
  without the key decodes to the same default. See [Data: noise normalisation](data.md#noise-normalisation-and-ingress-scaling).
- **`mask_fill`**: `"zero"` (default) or `"noise"`: fill masked SFT bins with unit-variance noise seeded from the
  plan's `rng.seed` (`prep.mask_fill`), so templates crossing a line mask keep their noise normalisation. Use the same
  setting for the search and its upper-limit injections.

#### Ranking by measured depth

The certified depth `D_cert` is a guaranteed lower bound on the depth at which a design detects 90 % of signals.
Injection campaigns measure the actual `D90`, and the ratio `D90 / D_cert` depends mainly on the ladder family:
N2/FDMT ladders carry about 25-40 % certificate slack, StackSlide chains and N4 ladders about 3-10 %.
`rank="measured"` ranks candidates by

    D90_pred = D_cert * exp(a_family + b * ln D_cert)

with the per-family intercepts `a_family` and common slope `b` of the bundled calibration
(`vernier/data/depth_calibration.json`, version `measrank-1`: 55 injection-measured designs, residual scatter 3 % in
`ln D90`). `D_cert` is clamped to the depth range each family was calibrated on.

- The certificate is unchanged: `design.depth` is still `D_cert`, and only `D_cert` is guaranteed.
  `design.predicted_d90`, `design.report["measured_depth"]` and the `measured_depth` block in the plan and certificate
  `meta` record `D90_pred`, the family, the ratio and the calibration version.
- Within one family the ranking is the same as for `rank="certified"`; only the choice between families can change.
  This happens where families with different slack compete at similar cost: with a calibrated wall-clock price table,
  at budgets of about 1-3 core-seconds (an N2/FDMT ladder instead of a StackSlide chain).
  With the default operation-count prices (`"paper-M2"`) the two rankings give the same design at every budget we
  checked.
- `vernier.MeasuredDepthWarning` is issued when the chosen design's `D_cert` lies outside its family's calibrated range,
  and when a family without a measured ratio (`h`, `coherent_prefix`, `delta_tracked`) has a higher `D_cert` than the
  chosen design (such families are ranked at their certified depth). Use
  `warnings.simplefilter("error", vernier.MeasuredDepthWarning)` to refuse such plans.
- Command line: `vernier plan ... --rank measured`.

### `Design`

A planned (and optionally certified) multi-stage search design.

**Properties**

- `certified: bool` — `True` iff a validated matching `Certificate` is attached.
- `depth: float | None` — certified sensitivity depth `D_P` (or `None` if uncertified).
- `predicted_d90: float | None` — predicted injection-measured depth for designs planned with `rank="measured"`.
- `alpha: float`, `p_det: float` — false-alarm and detection probability targets.
- `shape: str` — ladder family name (`"fdmt_subcoh_zoom"`, `"mtf"`, `"sc_bcc"`, `"delta_tracked"`, ...).
- `stages: list[dict]` — per-stage summary (`k`, `T_s`, `L_s`, `N`, `combine`, `variant`, `lattice`, `threshold`,
  `spectra`).
- `n_stages: int`, `n_tiles: int`, `band: tuple[float, float]`, `target: Target`, `device: str`.
- `cost: dict`, `cost_core_s: float`, `ram_bytes: int`.
- `certificate: Certificate | None`, `plan_sha256: str`, `raw_plan: dict`, `raw_cert: dict | None`, `report: dict`.

**Methods**

- `run(data, *, threads=1, processes=1, device=None, checkpoint=None, resume=True, tiles=None, certified=None, arena_gb=None, inject=None, prep_cache=None, band_width=None) -> SearchResult`
  - Executes the plan on `data`.
  - Pass `checkpoint="runs/..."` to persist tile checkpoints (`tiles/tile_*.vnt`) and resume automatically on rerun;
    pass `resume=False` to start fresh.
  - Pass `band_width=...` (Hz) with `checkpoint=...` for per-band checkpoint & resume over wide frequency bands.
  - Pass `device="gpu"` to execute on CUDA (requires a `make GPU=1` build and available CUDA GPU).
- `certify(data=None, *, alpha=None, p_det=None, prices="paper-M2") -> Design`: certify with Vernier's `arb` certifier
  and return a new certified `Design`.
- `save(path) -> Path` / `Design.load(path) -> Design`: save/load as a directory (`plan.json`, `cert.json`,
  `design.json`) or single `.json` bundle.
- `Design.from_plan(plan, certificate=None, *, device="cpu") -> Design`
- `summary() -> str`

### `Certificate`

Validated pre-run `vernier-cert/1` sensitivity and false-alarm certificate.

**Properties**

- `depth: float` — certified depth `D_P = sqrt(S_n) / h0`.
- `alpha: float`, `p_det: float`.
- `false_alarm_bound: float` — certified upper bound on box false-alarm probability (`<= alpha`; `arb` numerics under
  `assumptions`; see [Lean proofs](lean.md) for what is proved in Lean).
- `p_det_lower: float` — certified lower bound on detection probability at `depth` (`>= p_det`; `arb` numerics under
  `assumptions`).
- `assumptions: dict` — model assumptions (`noise`, `timing`, `population`, `guarantee`, `resampler`, optional
  `fp16_storage`).
- `cost_b_incl: float`, `cost_b_excl: float`, `price_set: str`.
- `stages: list[dict]` — per-stage bank, child, tail, and threshold bounds.
- `plan_sha256: str`, `data_layout_sha256: str`, `numerics: dict`, `raw: dict`.

**Methods**: `summary() -> str`, `verify(design_or_plan) -> list[str]`, `to_dict() -> dict`, `save(path) -> Path`,
`Certificate.load(path) -> Certificate`.

The record field `software.version` (in `raw["software"]`) is the certificate-format version, not the package
version: it stays `0.1.0` in Vernier 0.2.0 so that stored atlas certificates and their hashes remain valid.

---

## Results and candidates I/O

### `SearchResult`

Returned by `Design.run(...)`.

**Properties**

- `candidates: Candidates` — merged surviving candidates across all tiles / sub-bands.
- `status: str` — `"certified"` or `"measured only"`.
- `certified: bool` — `True` iff all conformance checks passed.
- `conformance: dict`, `cost: dict`, `wall_s: float`, `cpu_s: float`.
- `n_tiles: int`, `n_resumed: int`, `out_dir: Path | None`, `report: dict`, `band_reports: list[dict]`.
- `plan_sha256: str | None`, `cert_sha256: str | None`.

**Methods**: `summary() -> str`, `followup(data=None, **kwargs) -> FollowUpResult`, `save(path) -> Path`, `SearchResult.load(path) -> SearchResult`.

---

## Candidate follow-up

### `followup` (function)

```python
vernier.followup(
    result_or_candidates,
    data=None,
    *,
    design=None,
    target=None,
    line_masks=None,
    hw_injections=None,
    cluster_df_hz=None,
    cluster_dfd=None,
    max_clusters=20,
    cap_band_hz=None,
    cap_before_vetoes=False,
    line_pad_hz=1e-3,
    doppler_veto=True,
    line_veto="track",
    line_veto_cut=0.3,
    hw_match_hz=1e-3,
    check_single_detector=True,
    single_detector="consistency",
    single_det_threshold=9.5,
    single_det_tolerance=0.25,
    single_det_alpha=1e-3,
    single_det_mismatch=0.03,
    zoom=True,
    zoom_mode="metric",
    zoom_factor=2.0,
    zoom_mismatch=0.1,
    zoom_radius2=None,
    zoom_max_cols=256,
    zoom_max_steps=12,
    zoom_beam=3,
    zoom_p=4,
    zoom_trials_factor=100.0,
    min_growth_fraction=None,
    zoom_alpha=0.01,
    peak_width="off",
    peak_width_max=2.5,
    peak_width_edge_max=0.5,
    peak_width_k2=25.0,
    threads=1,
    device=None,
) -> FollowUpResult
```

Cheap steps first, then the cap, then the expensive steps:

1. Clusters all candidates in `(f, fd)` around descending-statistic peaks.
2. Known-line veto. With `data` and a sky position (`line_veto="track"`, default) the candidate's detector-frame track
   `f_det(t) = f_ssb(t) (1 + Doppler_X(t))` (spin-down included) is evaluated at the mid-time of every SFT each detector
   has in the window, time-limited masks (`LineMask.t_lo/t_hi`) honoured. The cluster is vetoed when the masked
   fraction `phi` of its expected multi-detector signal power (SFTs weighted by `(a^2 + b^2) / S_n`) is
   `>= line_veto_cut` (0.3: a line covering one detector fully, share >= 0.43 on O4a, is always vetoed; on the
   real O4a masks 4.6-4.9 % of random real signals are vetoed, against 9.7-10.3 % for the earlier rule).
   Without `data` (or `line_veto="doppler"`) the earlier binary Doppler-range test of `f0` is used.
3. Hardware-injection coincidence veto.
4. Cap: of the clusters that passed 2-3, the `max_clusters` loudest (per `cap_band_hz` band) go on; the others get
   the verdict `"CAPPED"`, are counted in `FollowUpResult.n_capped` and a `RuntimeWarning` is issued.
   `cap_before_vetoes=True` restores the earlier order (cap inside clustering, capped clusters not reported).
5. Single-detector consistency veto (`check_single_detector=True`, `data` with >= 2 detectors).
   `single_detector="consistency"` (default) tests zoom survivors (every followed-up cluster when the zoom is
   off) at the zoom's final template and coherence time. The multi-detector `2F` and every detector's `2F_X` are read
   at the same template (the loudest multi-detector template within half a bin of the zoom's; no per-detector
   maximisation). Two tests, either vetoes (`"VETO_SINGLE_DET"`):
   - amplitude consistency: `D = sum_X 2F_X - 2F` is the chi^2 of the scatter of the detectors' amplitude estimates
     about their weighted mean, `chi^2_{4N(n_det-1)}` for a signal at the exact template whatever its amplitude and
     the antenna patterns. Veto when `D` exceeds the `single_det_alpha` upper quantile of chi^2 with noncentrality
     `single_det_mismatch x max(0, 2F - 4N)` (template offsets make the detectors' estimates differ in proportion to
     the signal). Used when each detector's segments overlap the multi-detector call's by >= 98 % (a single-detector
     band series spans that detector's SFTs only and short segments can select another block).
   - antenna-pattern cone: for a signal `2F_X ~ chi^2_{4N}(rho_X^2)` with `rho_X^2 = tr(K_X P)` (`K_X`: noise-weighted
     antenna matrix over the detector's segments, `P`: the shared amplitude matrix), so `rho_X^2 / rho_Y^2` lies in
     the generalised-eigenvalue range of `(K_X, K_Y)`, widened by `single_det_tolerance`; veto when the likelihood
     ratio of the free fit against this cone exceeds `single_det_threshold`.
   A noise-level detector cannot fire either test by chance more often than `alpha` (D) or ~1e-3 (cone).
   The legacy rule `2F_X > 2F` is the D test with the weaker detector's `2F` as threshold: at noise level that fires by
   chance (29 % of synthetic noise controls), for loud features it is lax. `single_detector="legacy"` keeps the earlier
   rule (before the zoom, per-detector box maxima at the final stage, veto when one exceeds 1.02 x the multi-detector
   statistic); `"measure"` records both (`single_det_detail`: `legacy`, `initial`, `zoom`) and vetoes with neither.
   Fields: `single_det_stats` (per-detector `2F_X` at the template), `single_det_lr`, `single_det_detail` (`multi`,
   `stats`, `K`, `D`, `D_thr`, `D_usable`, `overlap`, `lr`, `share`, `share_lo`, `share_hi`).
6. Zoomed re-search. `zoom_mode="metric"` (default): hierarchical zoom from the final stage (coherent `N = 1`: to
   `T_win - 1 h`; `N > 1`: to `round(N / zoom_factor)` segments over the same span). Each step searches the
   candidate's uncertainty region (bounding box of the mismatch ellipsoid in the previous step's metric: final-stage
   cell + Fisher term `chi2_3(0.99) / (2F - 4N)`) on f (FFT, `P = zoom_p`), fd and fdd columns at the next step's
   metric spacing (`zoom_mismatch` per dimension, half of it on the last step), keeping the `zoom_beam` loudest
   distinct maxima; the coherence time grows per step as far as `zoom_max_cols` columns allow. Survival: `2F_z` above
   `chi2_{4 N_z}.isf(zoom_alpha / (zoom_trials_factor x trials))` (trials = initial region counted at the final
   resolution; the factor 100 covers the candidate-conditional noise correlation and the beam's look-elsewhere,
   calibrated on noise controls) and significance growth `>= min_growth_fraction x (W_z / W_0) sqrt(N / N_z)`
   (default 0.5; `W`: expected signal weight of the SFTs inside the segments the engine uses: the providers partition
   the band series, not the window, so the segments come from the engine's report; `W_0` is the largest and `W_z` the
   smallest weight over the engine layouts that can have produced the statistics). By default (`growth_confidence =
   0.99`) the expected growth starts from the 0.99 lower confidence bound of the initial noncentrality
   given `2F_0` instead of `2F_0 - 4N` (threshold-selected candidates carry an upward noise excursion), with
   `min_growth_fraction` 0.7; `growth_confidence=None` restores the point estimate with 0.5. `zoom_mode="legacy"` keeps the earlier single step (fixed `fdd`, at most 9 `fd` columns over
   `+-2 / T_seg^2`, expected growth `sqrt(N / N_z)`, i.e. 1 for `N = 1`).
7. Peak-width vetting (opt-in; after Martins et al. 2025, arXiv 2508.18204, "search volume compression"; real-data
   triage, no effect on certificates). `peak_width="measure"` probes every followed-up cluster, `"veto"` the zoom
   survivors: a fine grid on the bounding box of `rho^2 x^T G x <= peak_width_k2` (+-5 sigma) around the zoom's best
   template at its final coherence time gives the posterior volume of the peak (`p ~ exp(2F / 2)`) relative to a CW
   of the same `rho^2 = 2F - 4N`, `R = V_post / (2 pi / rho^2)^(d/2)`, and the posterior mass on the probe-box faces.
   Signals and Gaussian-noise peaks give `R ~ 1`; time-limited artefacts give wide peaks or ridges that leave the box.
   Verdict `"VETO_PEAK_WIDTH"` when the peak is resolved and `R > peak_width_max` or edge mass `> peak_width_edge_max`
   (1407 injected signals: R max 2.10, edge max 0.19, 0 dismissed). It does not separate stationary detector-frame
   lines (their demodulated sidebands are as narrow as a CW) or Gaussian-noise peaks. Fields:
   `peak_volume_ratio`, `peak_edge_fraction`, `peak_log_evidence`, `peak_rho2`, `peak_dims`, `peak_resolved`.

Also available as `result.followup(data, ...)` and `candidates.followup(data, ...)`.

### `FollowUpResult` and `FollowUpCandidate`

- `FollowUpResult`: `.candidates`, `.n_raw`, `.n_clusters`, `.n_capped`, `.survivors`, `.vetoed`, `.rejected`,
  `.capped`, `.to_dicts()`, `.summary()`.
- `FollowUpCandidate`: `.cluster_id`, `.n_members`, `.f`, `.fd`, `.fdd`, `.stat_initial`, `.verdict`
  (`"SURVIVED"`, `"VETO_LINE"`, `"VETO_HW_INJ"`, `"VETO_SINGLE_DET"`, `"REJECTED_ZOOM"`, `"CAPPED"`), `.veto_reason`,
  `.single_det_stats`, `.single_det_consistent`, `.single_det_lr`, `.single_det_detail`, `.stat_zoom`, `.f_zoom`, `.fd_zoom`, `.fdd_zoom`, `.zoom_steps`,
  `.zoom_trials`, `.sigma_initial`, `.sigma_zoom`, `.growth_ratio`, `.expected_growth`, `.line_fraction`,
  `.line_fraction_by_det`, `.to_dict()`.

### `Candidates`

Structured table of surviving candidates (`f`, `fd`, `fdd`, `stat`, `tile`, `cluster`, `flags`, `cluster_size`,
`shift_id`, and 2D `chain`).

- Supports `len(c)`, `bool(c)`, `iter(c)` (yields dicts), integer indexing (`c[0] -> dict`), slice/mask indexing
  (`c[:5] -> Candidates`), and column access (`c.f`, `c.stat`, `c["fd"]`).
- `top(n=10) -> Candidates`: top `n` loudest candidates by descending `stat`.
- `filter(*, f=None, min_stat=None, max_stat=None) -> Candidates`
- `near(f, *, df, fd=None, dfd=None) -> Candidates`: candidates near `(f, fd)`.
- `to_structured_array() -> np.ndarray`
- `to_dataframe() -> pandas.DataFrame` (requires optional `vernier[pandas]` extra)
- `to_dict() -> dict[str, np.ndarray]`
- `save(path) -> Path` / `Candidates.load(path) -> Candidates` (supports `.npz` and `.csv`).

---

## Sensitivity, injections, and upper limits

### `sensitivity` (function)

```python
vernier.sensitivity(design, data, *, band_width=1.0, p_det=None) -> Sensitivity
```

Combines a certified `design.depth` with `data.asd(...)` to return per-sub-band strain sensitivity
`h0(f) = sqrt(S_n(f)) / D`.

### `Sensitivity` (class)

Attributes: `depth`, `p_det`, `f_lo`, `f_hi`, `f_mid`, `sqrt_sn`, `h0`.
Methods: `at(f) -> float`, `to_dict()`, `to_dataframe()` (optional `[pandas]`), `summary()`.

### `Injection`

```python
vernier.Injection(f, h0, *, fd=0.0, fdd=0.0, cosi=0.0, psi=0.0, phi0=0.0, ref_time=None)
```

SSB-frame simulated continuous-wave signal.

- `Injection.from_depth(depth, sqrt_sn, f, *, fd=0.0, fdd=0.0, cosi=0.0, psi=0.0, phi0=0.0, ref_time=None) -> Injection`
- `Injection.random(target, *, h0=None, depth=None, sqrt_sn=None, n=1, seed=0, ref_time=None, margin_hz=0.0) -> list[Injection]`
- `to_dict() -> dict`

### `inject`

```python
vernier.inject(
    design,
    data,
    injections,
    *,
    match_df=None,
    threads=1,
    device=None,
    prep_cache=None,
    checkpoint=None,
) -> InjectionResult
```

Injects one or more `Injection` signals via Vernier's C SSB injection path and checks whether each signal is recovered
within `match_df` Hz. Pass `prep_cache` to reuse the prepared noise band-series across repeated injection calls.

### `InjectionResult`

Attributes: `injections`, `detected` (bool ndarray), `recovered` (list of loudest matching candidate dict or `None`),
`search_result` (`SearchResult`), `match_df`.
Properties: `n_detected`, `detection_fraction`. Method: `summary()`.

### `upper_limit`

```python
vernier.upper_limit(
    design,
    data,
    *,
    level=0.90,
    depths=None,
    n_per_depth=16,
    batch_size=4,
    band_width=None,
    model="logistic",
    nboot=200,
    seed=0,
    threads=1,
    device=None,
    prep_cache=None,
    match_df=None,
) -> UpperLimit
```

Runs a multi-depth isotropic injection campaign (reusing `prep_cache` so the barycentring pass runs once), fits the
detection efficiency curve (`"logistic"` or `"mixture"` MLE + bootstrap CI), and converts the measured depth to a
strain upper limit `h0 = sqrt(S_n) / D_level`. Set `band_width` to measure per-sub-band upper limits.

### `UpperLimit`

Attributes: `level`, `depth`, `depth_sd`, `depth_ci`, `h0`, `h0_ci`, `sqrt_sn`, `band`, `table`, `model`,
`n_injections`, `per_band`.
Methods: `summary()`, `to_dict()`, `to_dataframe()` (optional `[pandas]`).

---

## Certified design atlas

### `atlas` (function)

```python
vernier.atlas(path=None, *, certified_only=True) -> Atlas
```

Loads Vernier's bundled certified design atlas (resolved via `path`, `$VERNIER_ATLAS`, or the installed package data
`vernier/data/frontier.jsonl`). See [Certified design atlas](atlas.md).

### `Atlas` (class)

Browsable collection of [`AtlasEntry`](#atlasentry) rows supporting `len`, iteration, membership (`entry_id in a`), and
indexing by integer, slice, or entry ID string.

- Properties: `shapes: tuple[str, ...]`, `n_certified: int`.
- `filter(*, shape=None, family=None, min_depth=None, max_depth=None, min_cost=None, max_cost=None, certified_only=True, max_ram_gib=None) -> Atlas`
- `best(*, max_cost=None, shape=None, certified_only=True, max_ram_gib=None, executable_only=True) -> AtlasEntry`
- `frontier(budgets=None, *, objective="b_incl", certified_only=True) -> list[dict]`
- `get(entry_id, default=None) -> AtlasEntry | None`
- `to_dataframe() -> pandas.DataFrame` (requires optional `[pandas]` extra)
- `summary() -> str`

### `AtlasEntry`

Attributes: `id`, `shape`, `family`, `certified`, `executable`, `depth`, `cost_incl`, `cost_excl`, `T_read`, `T_0`,
`T_K`, `delta`, `n_stages`, `ladder`, `label`, `ram_gib`, `raw`. `executable` is `False` for certified rows whose
conformed plan exceeds the executor's int32 children-bank index range ([atlas](atlas.md#certified-but-not-executable));
`to_design()` raises for them.

Methods: `to_design(data=None, *, alpha=0.01, p_det=0.9, certify=False, device="cpu") -> Design` (the conformed,
certified reference-box plan of the entry with its stored certificate attached; the row's embedded `plan` is a template
and is not certified as stored), `summary() -> str`.

---

## Command-line interface

Installing the package provides the `vernier` CLI:

| Subcommand | Purpose |
|---|---|
| `vernier info` | Print loaded shared library path, ABI version, and compile-time flags (`avx2`, `openmp`, `fftw`, `cflags`) |
| `vernier plan --budget ...` | Optimise and certify a `vernier-plan/1` search plan and write plan/cert/report JSON files |
| `vernier certify PLAN` | Certify a plan with a model block in interval arithmetic (`vernier-cert/1`) |
| `vernier lean-emit CERT [--check]` | Emit (and optionally compile and axiom-check with Lean 4) a `GwReach.design_guarantee` instance |
| `vernier lean-emit [ATLAS] --row ID [--check]` | The same for the planner certificate stored in an atlas row (default: the packaged atlas) |
| `vernier run PLAN --cert CERT --data DATA` | Execute a plan over its tiles with checkpoint/resume |
| `vernier validate FILE [FILE ...]` | Validate `vernier-plan/1`, `vernier-cert/1`, `vernier-run-report/1`, calibration, or price-table JSON |
| `vernier hash PLAN` | Print the canonical SHA-256 hash of a plan |
| `vernier calibrate` | Measure a local host price table and machine fingerprint (and optionally export FFTW3f wisdom) |

Run `vernier <subcommand> -h` for full options.

---

## Lower-level modules

Advanced users who need direct access to the JSON schemas, raw C bindings, or custom plans can import the underlying
modules directly:

- `vernier.plan` — canonical bytes, SHA-256 hashing, and validation of `vernier-plan/1` documents.
- `vernier.cert` — `arb` certifier (`certify`, `validate`, `check_against_plan`).
- `vernier.lean_emit` — Lean 4 instance emitter and checker (`emit`, `check`).
- `vernier.run` — low-level tile executor (`run`).
- `vernier.ephem` — LAL timing table generator and `vernier-timing/1` I/O.
- `vernier.prices` — built-in price tables and host calibration (`calibrate`).
- `vernier.lowlevel` — cffi bindings to `libvernier.so` (honours `VERNIER_LIB` and `VERNIER_CFFI`).
