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
    ref_time=None,
    wander=0,
    name=None,
)
```

Describes a directed continuous-wave search box for an isolated neutron star.

- **`ra`, `dec`**: sky position in radians (`[0, 2*pi]`, `[-pi/2, pi/2]`) or sexagesimal strings (`"23h23m27.9s"`,
  `"+58d48m42s"`, `"08:52:01.4"`, `"-46:17:53"`).
- **`f`**: `(f_lo, f_hi)` frequency band in Hz (`0 < f_lo < f_hi`).
- **`age_yr`**: characteristic age in years (`fd in [-f/tau, 0]`, `fdd in [0, k_hi * f / tau^2]`). Mutually exclusive
  with `fd`.
- **`fd`**, **`fdd`**: explicit `(lo, hi)` bounds in Hz/s and Hz/s².
- **`braking_index`**: optional `(n_lo, n_hi)` bounds for `fdd = n * fd^2 / f` (e.g., `(2.0, 7.0)`).
- **`ref_time`**: optional GPS reference epoch (defaults to the midpoint of `data.window_gps` during planning).
- **`wander`**: spin-wandering tolerance `delta` in bins per segment (`0` for rigid phase evolution; positive `int` or
  `(down, up)` tuple for max-plus / Viterbi track searches).
- **`name`**: optional human-readable target label.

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
) -> Design
```

Optimises and certifies a multi-stage Vernier search ladder maximising certified sensitivity depth `D_P` within
`budget` and memory constraints.

- **`budget`**: human-readable string (`"10 core-hours"`, `"30 min"`, `"600 core-s"`, `"2 gpu-hours"`, `"1e13 ops"`,
  `"1e13 b_excl"`) or positive number in seconds.
- **`device`**: `"cpu"`, `"gpu"` (or `"cuda"`), or `"auto"`. When `"gpu"` is requested without a calibrated CUDA price
  table, maps GPU time via a reference throughput factor (`25×` one CPU core) and binds `design.device = "gpu"`.
- **`alpha`**: target box false-alarm probability in `(0, 1)` (default `0.01`).
- **`p_det`**: target detection probability in `(0, 1)` (default `0.9` for `D90`; use `0.95` for `D95`).
- **`max_ram_gb`**: working-set memory cap in GiB (defaults to `VERNIER_PLAN_MAX_RAM_GB` or the 59 GiB reference cap;
  `0` or `float("inf")` disables).
- **`shapes`**: `"auto"` or a sequence of ladder shape names (e.g., `["fdmt_subcoh_zoom", "mtf", "sc_bcc"]`). Unknown
  shape names raise `ValueError`.
- **`prices`**: built-in price table name (default `"paper-M2"`), calibrated JSON path, or `vernier-prices/1` dict.
- **`time_limit_s`**: planner wall-clock limit in seconds.
- **`workers`**: parallel planner workers across ladder shapes.

### `Design`

A planned (and optionally certified) multi-stage search design.

**Properties**

- `certified: bool` — `True` iff a validated matching `Certificate` is attached.
- `depth: float | None` — certified sensitivity depth `D_P` (or `None` if uncertified).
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
    line_pad_hz=1e-3,
    doppler_veto=True,
    hw_match_hz=1e-3,
    check_single_detector=True,
    zoom=True,
    zoom_factor=2.0,
    min_growth_fraction=0.70,
    zoom_alpha=0.01,
    threads=1,
    device=None,
) -> FollowUpResult
```

Clusters candidates in `(f, fd)` around descending-statistic peaks, applies detector-frame `LineMask` vetoes (with
Earth-Doppler projection), hardware-injection catalog coincidence vetoes, and single-detector consistency checks
(Keitel et al. 2014 F-statistic line veto), and runs a zoomed longer-`T_seg` coherent re-search around every surviving
cluster, verifying trials-corrected significance growth. Also available as `result.followup(data, ...)` and
`candidates.followup(data, ...)`.

### `FollowUpResult` and `FollowUpCandidate`

- `FollowUpResult`: `.candidates`, `.n_raw`, `.n_clusters`, `.survivors`, `.vetoed`, `.rejected`, `.to_dicts()`, `.summary()`.
- `FollowUpCandidate`: `.cluster_id`, `.n_members`, `.f`, `.fd`, `.fdd`, `.stat_initial`, `.verdict`
  (`"SURVIVED"`, `"VETO_LINE"`, `"VETO_HW_INJ"`, `"VETO_SINGLE_DET"`, `"REJECTED_ZOOM"`), `.veto_reason`,
  `.single_det_stats`, `.single_det_consistent`, `.stat_zoom`, `.f_zoom`, `.sigma_initial`, `.sigma_zoom`,
  `.growth_ratio`, `.expected_growth`, `.to_dict()`.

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
- `best(*, max_cost=None, shape=None, certified_only=True, max_ram_gib=None) -> AtlasEntry`
- `frontier(budgets=None, *, objective="b_incl", certified_only=True) -> list[dict]`
- `get(entry_id, default=None) -> AtlasEntry | None`
- `to_dataframe() -> pandas.DataFrame` (requires optional `[pandas]` extra)
- `summary() -> str`

### `AtlasEntry`

Attributes: `id`, `shape`, `family`, `certified`, `depth`, `cost_incl`, `cost_excl`, `T_read`, `T_0`, `T_K`, `delta`,
`n_stages`, `ladder`, `label`, `ram_gib`, `raw`.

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
