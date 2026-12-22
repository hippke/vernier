# Certified Design Atlas

Vernier ships a pre-computed **certified design atlas** bundled as package data (`vernier/data/frontier.jsonl`). It
contains **733 certified designs** (out of 1364 total rows) spanning the one-year directed search cost–sensitivity
frontier:

- **Certified sensitivity depth**: $D_{90} \in [0.30, 138.05]\,\mathrm{Hz}^{-1/2}$ ($\alpha = 0.01$, $p_{\mathrm{det}} = 0.90$,
  reference one-year directed box $f \in [20, 1500]\,\mathrm{Hz}$, $\tau = 330\,\mathrm{yr}$).
- **Inclusive operation count**: $C_{\mathrm{incl}} \in [8.57 \times 10^7, 1.79 \times 10^{26}]$ elementary
  operations (`b`, including the 202 ops/sample barycentring pass).
- **Seven canonical ladder shapes**:

| Shape | Certified rows | Typical regime |
|---|---:|---|
| `sc_bcc` | 228 | High-budget semicoherent-to-coherent $A_3^*$ lattice ladders |
| `fdmt_subcoh_zoom` | 173 | Low- to mid-budget FDMT tree + StackSlide / coherent zoom ladders |
| `mtf` | 104 | Mid- to high-budget multi-stage ladders |
| `azf_zoom` | 90 | Very-low-budget adaptive zoom coherent ladders |
| `ss_chain` | 69 | Multi-stage StackSlide chains |
| `h` | 50 | Hierarchical semicoherent + coherent follow-up ladders |
| `coherent_prefix` | 19 | Coherent-prefix pruning ladders |

The planner uses the atlas automatically to warm-start search optimisation, and you can also browse, filter, and
instantiate designs directly from Python.

## Loading and browsing the atlas

`vernier.atlas()` loads the bundled package data (or an override path passed as an argument or via the `VERNIER_ATLAS`
environment variable). By default `certified_only=True` returns only the 733 certified rows:

```python
import vernier

a = vernier.atlas()
print(a.summary())
print("Shapes:", a.shapes)

# Filter by cost, depth, shape, or memory budget
mid = a.filter(min_depth=30.0, max_cost=1e16, max_ram_gib=16.0)
print(f"Found {len(mid)} designs with D90 >= 30, C_incl <= 1e16 ops, RAM <= 16 GiB")

best = a.best(max_cost=1e15, max_ram_gib=16.0)
print("Best <= 1e15 ops (<= 16 GiB):", best.summary())
```

## Computing the Pareto frontier

`Atlas.frontier()` selects the deepest certified design at each budget along a default (or custom) logarithmic budget
grid:

```python
import vernier

a = vernier.atlas()
pts = a.frontier(budgets=[1e10, 1e12, 1e14, 1e16, 1e18, 1e20])
for p in pts:
    print(f"budget={p['budget']:.0e}  D90={p['D']:6.2f}  cost={p['cost']:.3e}  shape={p['shape']:16s}  id={p['winner']}")
```

If `pandas` is installed (`pip install -e ".[pandas]"`), `a.to_dataframe()` returns a tidy DataFrame of all entries.

## Fields of an `AtlasEntry`

Each row in the atlas is exposed as an immutable `vernier.AtlasEntry`:

| Attribute | Type | Meaning |
|---|---|---|
| `id` | `str` | Unique design identifier |
| `shape` | `str` | Canonical ladder shape (`"fdmt_subcoh_zoom"`, `"mtf"`, `"sc_bcc"`, ...) |
| `family` | `str` | Design family label |
| `certified` | `bool` | `True` iff the row passes all structural, conformance, RAM, and `arb` certification checks |
| `depth` | `float` | Certified sensitivity depth $D_{90}$ ($\mathrm{Hz}^{-1/2}$) on the reference box |
| `cost_incl` | `float` | Inclusive expected cost $C_{\mathrm{incl}}$ in elementary operations (`b`), including the barycentring pass |
| `cost_excl` | `float` | Exclusive expected cost $C_{\mathrm{excl}}$ in elementary operations (`b`) |
| `T_read` | `float` | Total observation span read (seconds) |
| `T_0` | `float` | First-stage coherence time (seconds) |
| `T_K` | `float` | Final-stage coherence time (seconds) |
| `delta` | `int` | Frequency-wandering tolerance in bins per segment (`0` for rigid searches) |
| `n_stages` | `int` | Number of stages in the ladder |
| `ladder` | `tuple[tuple[float, float], ...]` | Sequence of `(T_k, L_k)` pairs in seconds for each stage |
| `ram_gib` | `float \| None` | Estimated per-process working-set RAM in GiB (after tile fitting) |
| `label` | `str` | Human-readable label |
| `raw` | `dict` | Complete underlying JSONL row, including the embedded `vernier-plan/1` plan (`raw["plan"]`) |

## Converting an atlas entry into a `Design`

Every certified atlas entry embeds a `vernier-plan/1` plan. That plan is a **design template**: the planner conforms
it (child windows, final threshold, caps, tile fit to the 59 GiB reference RAM) before certifying, and the entry's
certificate and depth belong to the conformed plan, not to the template, which may not meet the false-alarm target as
stored. `entry.to_design()` rebuilds the conformed plan with the planner's own path (reference box) and returns it as a
`vernier.Design` with the stored certificate attached (checked by plan hash), ready for inspection, saving, or execution:

```python
import vernier

a = vernier.atlas()
entry = a.best(max_cost=1e12)
design = entry.to_design()
print(design.summary())
for st in design.stages:
    print(f"  stage {st['k']}: {st['combine']:12s} N={st['N']:4d} T={st['T_s']/3600:.2f} h  x={st['threshold']:.2f}")
```

For a custom target sky position, frequency band, spin-down age, or dataset duration, use `vernier.plan_search(target,
data, budget=...)` rather than running a reference-box atlas plan directly — the planner adapts the atlas templates to
your exact parameter box, dataset layout, and memory limit and issues a fresh certificate for your run.

## What `certified: true` means

Every row marked `certified: true` in the bundled atlas satisfies:

1. **Structural validity**: valid `vernier-plan/1` schema, matching ladder length and stage count, and no refused
   stage configurations.
2. **Conformance and RAM feasibility**: passes survivor-cap conformance, within-segment de-chirp guards, proven
   final-threshold sizing (finite final-bank bound), and tile fitting within the 59 GiB reference working-set limit.
3. **Re-derived certified depth**: its certified $D_{90}$ has been re-derived by Vernier's certifier on the conformed
   plan (`cert_basis == "main"` for every certified row in the bundled atlas).

Uncertified rows (`certified: false`, accessible via `vernier.atlas(certified_only=False)`) are retained for
completeness and carry an explicit `uncertified_reason` field in `entry.raw`.
