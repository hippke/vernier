# Method and Certificates

Vernier treats a directed continuous-gravitational-wave search as one computation on nested intervals of the
observation span. Coherent, semicoherent, hierarchical, and hidden-Markov tracking searches emerge as configurations of
a single stage ladder, planned automatically for a given compute budget and accompanied by a pre-run certificate.

## Signal model and sensitivity depth

For a directed search toward a known sky position $(\alpha, \delta)$, a template $\lambda = (f, \dot{f}, \ddot{f})$
has solar-system-barycentre (SSB) phase

$$\phi_\lambda(t) = 2\pi \left( f t + \frac{1}{2}\dot{f} t^2 + \frac{1}{6}\ddot{f} t^3 \right)$$

relative to a reference epoch $t_{\mathrm{ref}}$. On a coherent segment $I$ of length $T$, the multi-detector
$\mathcal{F}$-statistic (Jaranowski, Królak & Schutz 1998) satisfies $2\mathcal{F}_I \sim \chi^2_4$ in stationary
Gaussian noise and non-central $\chi^2_4(\nu)$ when a signal is present, with non-centrality reduced by the template
mismatch $m$ (the weighted mean-square phase error). Certificates bound it from below by
$\nu \ge \rho^2 \cos^2\!\sqrt{m}$ for $m \le (\pi/2)^2$ (Lean `PruneTree.phase_loss_cos_sqrt`; certificate tag
`retained_power_law = cos2/1`), which is tighter than the quadratic $\nu \ge \rho^2 (1 - m)$ of certificates written
before it (`linear/1`, Lean `PruneTree.phase_loss`).

`VERNIER_RETAINED_LAW=linear/1` (or `vernier.retained.use("linear/1")`) is a **legacy reproduction mode, not a certified
mode**: it reproduces the certificates and atlas depths stored by Vernier 0.1.0 byte for byte, including the 0.1.0
atlas depths that lay up to 0.5 % above their own re-derivation and were lowered to it in the current atlas (the row
keeps the old value in `recert.D_v010` / `cert_v010` for this mode only). Certified depths are those of the default
law; the atlas never stores a depth above its own re-derivation (`recert.D_main`).

Sensitivity is measured by the **sensitivity depth** (Behnke et al. 2015; Dreissigacker et al. 2018):

$$D = \frac{\sqrt{S_n}}{h_0} \qquad [\mathrm{Hz}^{-1/2}],$$

where $S_n$ is the single-sided noise power spectral density and $h_0$ is the gravitational-wave strain amplitude.
$D_{90}$ (or $D_{95}$) is the largest depth at which the search detects at least 90 % (95 %) of an isotropically
oriented source population ($\cos\iota \sim \mathcal{U}[-1, 1]$, uniform $\psi$ and $\phi_0$) at a box false-alarm
probability of $\alpha = 1\,\%$.

## The stage ladder

A Vernier search design is a ladder of stages $k = 0, \dots, K$. Stage $k$ forms coherent $\mathcal{F}$-statistic
segments of coherence time $T_k$, combines $N_k = L_k / T_k$ segments incoherently over span $L_k \ge T_k$,

$$S_{T_k, L_k}(\lambda) = \sum_{I \subset J} 2\mathcal{F}_I(\lambda),$$

and applies a threshold $x_k$ on a template bank of maximum mismatch $\mu_k$. Surviving templates map to finer child
sets at stage $k+1$, with non-decreasing $T_k$ and $L_k$. A candidate is declared if a template of the final bank
survives stage $K$.

- $N_k = 1$ ($T_k = L_k$) is a **coherent** stage.
- $N_k \gg 1$ ($T_k \ll L_k$) is a **semicoherent** stage.
- Intermediate $N_k$ smoothly bridges the two extremes.

### Four evaluation primitives (plus frequency tracking)

Each merge (incoherent or coherent) can be evaluated either **shared** across a full grid or **per template** on the
sparse list of surviving candidates. Vernier implements all four combinations plus a wandering-tolerant tracker:

| Short name | Combiner in `vernier-plan/1` | Merge | Evaluation | Role in the ladder |
|---|---|---|---|---|
| **Is** | `INCOH_TREE` | Incoherent | Shared (FDMT tree) | Sums segment powers over frequency drift in $O(\log N)$ operations per cell per level (curved tracks via $\ddot{f}$ pre-shifts) |
| **It** | `INCOH_DIRECT` | Incoherent | Per template (StackSlide) | Direct segment-power sums over full banks or sparse survivor lists (AVX2 / AVX-512 / CUDA) |
| **Cs** | `COH_DIRECT` | Coherent | Shared (FFT / zoom) | Resampling span FFT and zoom transforms over dense frequency grids |
| **Ct** | `COH_SEGCOMB` | Coherent | Per template (segment merge) | Coherently combines complex segment amplitudes with phase-corrected interpolation for surviving candidates |
| Tracking | `MAXPLUS_TRACK` | Incoherent ($\delta_k \ge 1$) | Dynamic programming | Max-plus recursion $V_g(j) = 2\mathcal{F}_g(j) + \max_{|i-j|\le\delta_k} V_{g-1}(i)$ for sources with frequency wandering (single- or dual-harmonic, optional glitch jumps) |

Published search families map directly onto this ladder:

- **Fully coherent $\mathcal{F}$-statistic**: one stage with $N_0 = 1$ (**Cs**).
- **Weave**: one semicoherent stage ($N_0 > 1$) summing segment powers on an $A_3^*$ lattice (**It**).
- **Hierarchical follow-up** (e.g. Einstein@Home): a semicoherent stage 0 followed by coherent follow-up stages with
  increasing $T_k$.
- **Viterbi / HMM tracking**: one stage with $T_0$ equal to the drift time and `MAXPLUS_TRACK` at $\delta_0 = 1$.

## Four cost–sensitivity regimes

Across the one-year directed search frontier ($f \in [20, 1500]\,\mathrm{Hz}$, characteristic age $\tau = 330\,\mathrm{yr}$,
two detectors at 0.75 duty factor, correlated-field depth ceiling $141.71$–$142.37\,\mathrm{Hz}^{-1/2}$), optimal
ladders pass through four regimes:

1. **Read-limited** ($\lesssim 10^{12}$ operations): cost is dominated by reading and barycentring the data (~202
   operations per sample for the resampling pass, ~420 total per sample read); depth scales steeply as
   $D_{90} \propto C^{0.39}$.
2. **Transition** ($\sim 10^{12}$–$3 \times 10^{14}$ operations): FDMT trees followed by StackSlide and coherent
   follow-up stages; $T_{\mathrm{read}}$ saturates around 90–140 days and the local slope is $\approx 0.15$.
3. **Pruning-limited** ($\sim 3 \times 10^{14}$–$3 \times 10^{21}$ operations): cost is governed by the template count
   at the critical span where the signal first becomes distinguishable; since coherent templates scale as $L^6$ and
   $L_* \propto D_{90}^2$, depth scales as $D_{90} \propto C^{1/12}$.
4. **Data-limited** ($\gtrsim 3 \times 10^{21}$ operations): the final stage spans the full year and only the final
   bank mismatch $\mu_K$ remains to be tightened toward the depth ceiling.

## Planner and tiling

Given a `Target`, `Data`, compute `budget`, and working-set `max_ram_gb`, `vernier.plan_search`:

1. Searches across the canonical ladder families (`azf_zoom`, `coherent_prefix`, `fdmt_subcoh_zoom`, `h`, `mtf`,
   `sc_bcc`, `ss_chain`, or `delta_tracked` when `target.wander != 0`), seeded from the bundled certified atlas.
2. Evaluates each candidate's cost in either abstract RAM-model operations (`b_incl` / `b_excl`) or wall-clock time
   using a price table (built-in `"paper-M2"` or a host-calibrated table from `vernier calibrate`).
3. Decomposes the parameter box into cache- and RAM-resident **tiles** in $(f, \dot{f}, \ddot{f})$, de-chirped along
   each tile's centre trajectory during preparation so wide spin-down drifts stay narrow in local frequency.
4. Sizes thresholds, survivor caps, and child maps, and certifies the winning plan before returning a `Design`.

Every C search primitive has a Python model **twin** (`vernier.twins*`) specifying its operation counts, null tail,
miss law, and memory usage; unit tests enforce agreement between twins and C/CUDA kernels.

## Certificates and what they guarantee

Before any data are read, Vernier produces a `vernier-cert/1` JSON certificate computed in outward-rounded interval
arithmetic (`python-flint` / `arb`).

### Guaranteed quantities

For a certified plan with target false-alarm probability $\alpha$ and detection probability $p_{\mathrm{det}}$, the
certificate provides:

1. **Box false-alarm bound** ($\le \alpha$): a union bound over the exact final template bank as evaluated by the
   executor (including frequency oversampling, $\ddot{f}$ cells, and random grid shifts), valid for arbitrary
   correlations between templates and any pruning at earlier stages. Any declared survivor cap adds a proven Markov
   term $\mathbb{E}[\#\text{surv}_k] / \mathrm{cap}_k$ to the false-alarm budget instead of silently dropping
   candidates.
2. **Detection depth $D_P$** (at probability $\ge p_{\mathrm{det}}$): a lower bound on the orientation-averaged
   detection probability for **every** source $(f, \dot{f}, \ddot{f})$ in the parameter box, using proven phase-loss /
   mismatch bounds, exact lineage enclosure of child maps, and uniform-offset lemmas for randomly shifted banks.
3. **Expected survivor counts and priced cost**: proven upper bounds on the expected number of survivors per stage
   under noise, combined with the price table to predict expected operations (`E0_b_incl`, `E0_b_excl`). Note that the
   certificate does **not** certify wall-clock time on a given machine.

### Assumptions and boundaries

The certificate guarantees hold **under the statistical model**:

- Stationary Gaussian noise with known single-sided PSD floors `sqrt_sn` (central $\chi^2$ statistics in noise).
- Exact barycentring timing tables and the rigid polynomial phase model (for $\delta = 0$).
- Threshold guards (`VN_PASSES`: `stat >= x * (1 - 1e-6)`) included in both the executor and the `arb` null tail so
  floating-point rounding can only add survivors, never lose them.

Real detector data depart from stationary Gaussian noise (spectral lines, non-stationarity, transient glitches). On
real data, a pre-run certificate provides a well-defined theoretical reference sensitivity, while empirical strain
upper limits on the actual data are measured with `vernier.upper_limit` (using `vernier.inject`).

### Run-time conformance and Lean 4 link

When `design.run(data)` executes a plan:

- The executor checks that the plan's canonical SHA-256 hash and the dataset's layout SHA-256 (`vn_data_layout_sha256`)
  match the certificate, refuses a mismatched plan, verifies thresholds and stage counts, and records the result in
  `result.status` (`"certified"` if every conformance check passes, or `"measured only"` when run uncertified).
- Survivor caps never silently drop a parent: if a stage exceeds its cap, the executor declares a flagged cluster and
  accounts for it through the certificate's Markov term.
- The certificate's fields map directly to the hypotheses of the Lean 4 theorem `GwReach.design_guarantee` shipped in
  `lean/`. See [Lean 4 proofs](lean.md) for the exact boundary between what Lean proves, what `vernier lean-emit --check`
  verifies per certificate, and what enters as model hypotheses.
