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

The incoherent tree (`INCOH_TREE`) evaluates drift template $c_1$ with the Brady path of residue
$c_1 \bmod (M_{\mathrm{tree}} - 1)$. Under the usual sub-cell shift a source's template moves between two adjacent
drift indices, so its residue switches inside the offset average. N3 tree depths are certified with the joint law of
drift offset and residue: worst case over adjacent residue pairs, split point and orientation (offline N3 certifier,
`recert.method = exact_n3_cert_joint`). The fixed-residue convention of the 0.1.0 atlas was up to 0.21 % higher. With
bank shift `strip` the fd shift is uniform on $[0, M_{\mathrm{tree}} - 1)$: the nodes are the same, and the residue
becomes uniform and independent of the offset (Lean `GwReach.strip_residue_uniform`). The certificate then averages
over residues (`exact_n3_cert_avg`).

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

**Ct with a shared block table** (`combine.blocktab`, opt-in): when a stage's children differ in drift by much less
than one cycle over a block, a block's amplitude depends on a child almost only through its frequency at the block
centre. Children with nearby drift then read the block $2\mathcal{F}$ from a per-block row on a grid of $P$ cells per
$1/T_k$ (random cell offset per block) instead of merging $G$ segments each. Every read is a genuine block statistic,
so the null law stays $\chi^2_{4N}$. The certificate charges the stage a capture fraction
$\kappa = \mathrm{sinc}^2(\pi/2P)\,(1 - \sigma_\psi^2)$ of its non-centrality, where $\sigma_\psi$ bounds the rms phase error of
the group's reference drift over a block (drift bounds `hr_fd`, `hr_fdd`, enforced by the executor); the same product
convention as the antenna-pattern factor of per-detector power stages, which act on disjoint stages
(`vernier.blocktab.stage_capture`; the per-block random cell offset's stochastic-dominance step is Lean
`GwReach.overlap_antitone`).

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
5. Under wall-clock objectives, re-balances an SC-BCC winner at fixed certified depth: the stage-0 and stage-1
   false-alarm rates (q0, q1) and the stage-0 bank mismatch mu0 move to the cheapest balance under the production
   price rows (a tighter stage 0 sends fewer survivors to the coherent stage 1, a looser stage 1 and a finer stage-0
   bank win back the depth). The default search (mode `"joint"`) moves all intermediate false-alarm rates q_k and all
   bank mismatches mu_k (final bank included) with Nelder-Mead at fixed certified depth; every evaluation rebuilds the
   plan, so the final threshold is re-sized to the same certified false-alarm bound and child windows and caps are
   conformed, and an optional RAM limit is respected. The certificate is the same closed-form stage law on the plan's
   own ladder (`vernier.planner_rebalance`; `knobs={"rebalance": "q01"}` restricts the search to (q0, q1, mu0),
   `knobs={"rebalance": False}` keeps the atlas thresholds).

Every C search primitive has a Python model **twin** (`vernier.twins*`) specifying its operation counts, null tail,
miss law, and memory usage; unit tests enforce agreement between twins and C/CUDA kernels.

## Braking-index wedge

A source with a constant braking index $n$ spins down as $\dot f \propto -f^n$, so $n = f \ddot f / \dot f^2$. The
default search region is an **age box**: $\dot f \in [-f/\tau, 0]$ and $\ddot f \in [0, k\, f/\tau^2]$ (the paper's
benchmark uses $k = 5$, Einstein@Home's Cas A searches $k = 7$). `Target(braking_index=(n_lo, n_hi))` instead searches the
**wedge** $n_\mathrm{lo} \dot f^2/f \le \ddot f \le n_\mathrm{hi} \dot f^2/f$ inside the same $\dot f$ range (LVK's
Weave searches use $n \in [2, 7]$). With `box_mode="per_tile"` every frequency tile is clipped to the wedge by a chord /
tangent polytope; `braking_k_hi` additionally caps the wedge at $\ddot f \le k\, f/\tau^2$ (wedge and age box).

![Braking-index wedge](braking_wedge.png)

*Left: in units $u = |\dot f|\tau/f$ and $w = \ddot f \tau^2/f$ the age box is the rectangle $u \le 1$, $w \le k$ and
lines of constant $n$ are parabolas $w = n u^2$; the shaded wedge is LVK's $n \in [2, 7]$. Right: measured long-term
braking indices of young pulsars.*

`braking_index="default"` selects $(n_\mathrm{lo}, n_\mathrm{hi}) = (0, 7)$: $n_\mathrm{hi} = 7$ is the r-mode value and the
upper end of LVK's range, and $n_\mathrm{lo} = 0$ keeps the measured braking indices below LVK's $n_\mathrm{lo} = 2$.
In injection tests at the published depths of the two Cas A searches (paired runs of the wedge and the per-tile age box
on the same sources and noise):

| wedge $[n_\mathrm{lo}, n_\mathrm{hi}]$ | Weave's (LVK) sources kept | E@H age-box sources kept | E@H sources with $n \le 3.2$ kept | templates / per-tile age box ($k = 7$, 20-1500 Hz) |
|---|---|---|---|---|
| $[2, 7]$ (LVK) | 100 % | 19 % | 35 % | 0.41-0.44 |
| $[0, 7]$ (default) | 100 % | 28 % | 100 % | 0.50-0.53 |
| $[0, 20]$, capped at $k = 7$ | 100 % | 61 % | 100 % | 0.83-0.85 |
| $[0, 1000]$, capped at $k = 7$ | 100 % | 94 % | 100 % | 1.00 |
| full age box | 100 % | 100 % | 100 % | 1 |

What the wedge excludes:

- **$n > n_\mathrm{hi}$.** An age box contains every $n$ up to infinity near $\dot f \to 0$: a wedge with $n_\mathrm{lo} = 0$
  covers a fraction $1 - \tfrac{2}{3}\sqrt{k/n_\mathrm{hi}}$ of a $k$ age box ($k = 7$: 1/3 for $n_\mathrm{hi} = 7$, 94 %
  for $n_\mathrm{hi} = 1000$). No wedge therefore reproduces an Einstein@Home-type age box at a lower cost; the excluded
  sources are those with small $|\dot f|$ and comparatively large $\ddot f$. Between glitches, Vela-like pulsars show
  apparent braking indices above 10; such sources lie outside the default wedge.
- **$n < n_\mathrm{lo}$.** Measured long-term braking indices of young pulsars span about 0 to 3.2: PSR J1640-4631 3.15,
  B1509-58 2.84, J1119-6127 2.68, J1208-6238 2.60, Crab 2.51, J1846-0258 2.19, B0540-69 2.14 before 2011 and
  0.03 after, J1833-1034 1.86, Vela 1.4, J1734-3333 0.9. LVK's $n_\mathrm{lo} = 2$ excludes four of these; the default
  $n_\mathrm{lo} = 0$ keeps them. Spin-down with $\ddot f < 0$ ($n < 0$) is outside both the age box and every wedge.
- **Measured-pulsar caveat.** Measured values come from radio and X-ray timing of pulsars older than Cas A-type targets
  and are affected by glitch recovery and timing noise; the braking index of an unseen young neutron star is not
  known. The wedge is a modelling choice: the full age box (`braking_index=None`, the default) remains the reference
  for comparisons with age-box searches.

Cost: in the per-tile mode the chord / tangent polytope keeps more templates than the exact curved region (the
default wedge holds 1/3 of a $k = 7$ age box's volume but about half of its templates). The tilted faces cost more per
template and preparation does not shrink with the wedge, so the measured wall-clock time of the default wedge is about
0.56-0.61 of the per-tile age box on large tiles (0.87 on small, preparation-dominated tiles). Thresholds and
certificates are those of the design (the wedge searches a subset of its lattice). The planner prices a per-tile wedge
at its per-tile bounding rectangle, i.e. conservatively.

## Age-consistent region

`Target(age_yr=tau, region="age_consistent")` (opt-in; the default stays the age box) searches only sources that can be
explained by spin-down with a **constant braking index $n \ge 0$** at a **true age $t \ge \tau_a$** (`min_age_yr`,
default the remnant age $\tau$). For such a source with birth spin $f_i > f$,

$$t = \frac{f}{(n-1)|\dot f|}\left(1 - (f/f_i)^{\,n-1}\right) < \frac{f}{(n-1)|\dot f|} \quad (n > 1),$$

so $t \ge \tau_a$ requires $n < 1 + f/(\tau_a |\dot f|)$, i.e. $\ddot f = n \dot f^2/f < |\dot f|/\tau_a + \dot f^2/f$;
sources with $n \le 1$ have $\ddot f \le \dot f^2/f$ and can be arbitrarily old. Hence every such source lies in

$$0 \le \ddot f \le \frac{|\dot f|}{\tau_a} + \frac{\dot f^2}{f}, \qquad \dot f \in [-f/\tau, 0]$$

and, conversely, every point of this set is reached by some constant $n \ge 0$ and $t \ge \tau_a$ (the boundary is
the limit $f_i \to \infty$ at $t = \tau_a$), so the boundary is exact. In box units ($u = |\dot f|\tau/f$,
$w = \ddot f\tau^2/f$, $\tau_a = \tau$) it is $0 \le w \le u + u^2$, $u \le 1$: area $5/6$, i.e. **11.9 % of an
Einstein@Home-type age box ($k = 7$)** and 16.7 % of the paper's $k = 5$ box; it lies inside both (the top corner is
$w = 2$). A `braking_index=(n_lo, n_hi)` narrows it further (the wedge AND the age cap; default $(0, 10^6)$, i.e. all
$n \ge 0$).

Implementation (plan `box.fdd: {"rule": "braking", "n_lo", "n_hi", "age_tau_s"}`, per-tile boxes only): each tile's
(fd cell's) fdd range is capped at the maximum of $|\dot f|/\tau_a + \dot f^2/f$ over the cell, and every stage bank
of the cell gets one extra halfspace, the chord of the convex curve $|\dot f|/\tau_a + \dot f^2/f_\mathrm{lo}$ over the
cell's fd range (it lies above the curve on that range; $f_\mathrm{lo}$ = the lowest source frequency of the tile),
padded by the bank's covering support like the braking polytope. Every source of the region is therefore covered on
every stage (tests/unit/test_agecover.py: sources on the curve, at $n = 0$ and at the cell ends). The planner prices the
region by its area per tile, not by its bounding rectangle. With `braking_k_hi=k` the global bounding box (lattice anchor
and tiling) stays the $k$ age box's, so on the lattice of a design planned for that age box the region keeps a subset
of its templates on every tile and stage. Thresholds are the design's and every size term of the certificate is
non-decreasing in the template counts, so the design's certified depth carries over (conservatively).

The region only removes templates on stages whose bank resolves $\ddot f$; low-budget designs that never resolve it
(e.g. the $10^{11}$ b_incl pick) run unchanged.

What it assumes and excludes:

- **Constant braking index.** Variable $n$ (e.g. a magnetic field that grows or decays), glitches and their recovery,
  and timing noise move $\ddot f$ away from $n\dot f^2/f$: inter-glitch braking indices of Vela-like pulsars exceed 10,
  decadal $n \gg 3$ is common in young pulsars, and PSR J0537-6910 has inter-glitch $n \approx 7$ but a negative
  long-term value. Such sources can lie above the curve. The age box ($n$ unbounded near $\dot f \to 0$) keeps them.
- **$n \ge 0$.** Spin-down with $\ddot f < 0$ is excluded (as by the age box).
- **Age $\ge \tau_a$.** A remnant age with an uncertainty should use its lower end as `min_age_yr`. The $\dot f$ range
  is still the age box's $|\dot f| \le f/\tau$: a source with $n < 1$ can be older than $\tau$ with $|\dot f| > f/\tau$
  (birth spin far above $f$); it lies outside the age box, too.
- **Not the published pipelines' populations.** The region keeps 11.9 % of E@H's $k = 7$ box and 9.7 % of LVK's
  $n \in [2, 7]$ wedge (Weave, whose $\dot f$ range reaches ages down to $\tau/6$ for $n = 7$); sources drawn uniformly
  from those regions are mostly age-inconsistent and are not searched. Comparisons with those searches are therefore
  not at equal sensitivity to their own populations; the region is a different (physically restricted) problem.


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
   Stages on **per-detector power** spectra (`fft_seg`, `sc_a`, `dib`, `h4` without `antenna: "ab"`) sum each
   detector's coherent power with no $a(t), b(t)$ demodulation. Over a segment comparable to a sidereal day the
   antenna-pattern modulation is resolved: the signal splits into a carrier at $f$ and sidereal sidebands at
   $f \pm m/\mathrm{day}$ ($m = 1, 2$), and the template at the source keeps only the carrier. The certificate
   therefore multiplies the non-centrality of every such stage by its antenna-capture factor
   $\eta_k = \mathrm{tr}(Q_k)/\mathrm{tr}(M_k)$, the orientation average of the retained fraction
   ($M_k = \sum_{s,X,t} (a_X, b_X)(a_X, b_X)^T$, $Q_k = \sum_{s,X} S_{s,X} S_{s,X}^T / n_{s,X}$,
   $S_{s,X} = \sum_{t \in s} (a_X, b_X)$; exact JKS patterns at the box sky position, the plan's own segments;
   `vernier.am_capture`, recorded in `meta.am_capture`). Typical values at Cas A for H1+L1: $\ge 0.98$ for
   $T_{\mathrm{seg}} \le 1$ h, 0.90 at 2.4 h, 0.47 at 6.3 h, 0.19 at 9.4 h and 0.02 for segments of a day or longer.
   The remedy is `antenna: "f"` on an `sc_a` provider: per segment the detectors are combined into the two
   antenna-demodulated F-statistic channels $(x_a, x_b) = \sum_X (\tilde a_X, \tilde b_X) z_X$ (rotated to the
   principal axes of the segment's antenna matrix), each channel runs through the same SC-A FFT and chirp filters,
   and every output is normalised with the exact window-weighted covariance $E = \sum_j |W(j)|^2 M_j$, so
   $2\mathcal{F} = 2 F^H E^{-1} F$ is exactly $\chi^2_4$ under Gaussian noise and keeps the full F-statistic
   non-centrality at any segment length. The certificate charges such a stage the window factor $\kappa_F$
   (`vernier.antenna_f`, `meta.antenna_f`): the smallest ratio, over source orientation and the bin / half-bin offset
   cell, of the F-mode non-centrality to the uniform-weight SC-A capture the stage law assumes (0.997-0.998 on all
   certified designs).
3. **Expected survivor counts and priced cost**: proven upper bounds on the expected number of survivors per stage
   under noise, combined with the price table to predict expected operations (`E0_b_incl`, `E0_b_excl`). Note that the
   certificate does **not** certify wall-clock time on a given machine.

### Certificate laws in use (0.2.0)

The detection depth combines several proven laws. All are on by default; the environment switches named below exist
only to reproduce older numbers for audits and give non-certified values.

- **Retained power** (`retained_power_law = cos2/1`, Lean `PruneTree.phase_loss_cos`): a template at metric mismatch
  $m$ keeps at least $\cos^2\sqrt{m}$ of the signal power (the 0.1.0 linear law $1 - m$ is the legacy mode
  `VERNIER_RETAINED_LAW=linear/1`).
- **Random lattice shifts and per-box mixtures.** Every stage lattice is shifted by an independent random vector in
  every search box (Philox streams of the plan seed), so a source's offset from its nearest template or child is
  uniform on the cell. The power bound is the cell average of the phase-loss bound, the union bound holds for every
  shift, and the certified detection probability is a mixture over the source-to-node and source-to-child offsets
  rather than their worst case (N2 law v6, Lean `GwReach.G2Mixture`).
- **Off-bin shift law** (`offbin_shift/1`, "S1"): stages on per-detector power spectra see a source between frequency
  bins; the certificate uses the joint law of source orientation and bin offset under the random shifts. Stages that
  sum per-detector segment powers additionally get the **per-segment law** (`offbin_seg/3`, Lean `GwReach.OffbinSeg`,
  `GwReach.OffbinSegMix`): each cell's miss bound uses the moment generating function of the per-segment power in a
  Chernoff staircase instead of the per-segment worst case, and the certificate takes the smaller of the two laws.
- **Antenna capture** (`vernier.am_capture`, above), evaluated per orientation cell (`psi_cells`, the default;
  `VERNIER_AM_MODE=psi_avg | worst` for audits); antenna-demodulated `sc_a` stages carry the window factor
  $\kappa_F$ instead.
- **Executed provider and window.** Each stage's lattice loss uses the oversampling, column spacing and drift residual
  of the spectra provider the executor runs, and a stage that sees only part of the read window carries its
  worst-orientation antenna factor at the box sky position (`VERNIER_WINDOW_ANTENNA=off` for audits). Sub-bin cross
  terms are bounded with a Lee-Yang argument (Lean `PruneTree.SubbinCrossLY`).
- **Cross-term law** (`cross_ant/1`, `vernier.cross_law`, Lean `GwReach.CrossAnt`): for coherent-segment stages on
  metric lattices (`COH_SEGCOMB`) the mismatch $m = |A|^2 + 2\langle A, E\rangle + |E|^2$ of the lattice phase error $A$ and
  the provider residual $E$ (nearest bin, nearest spin-down column) is evaluated in the antenna-weighted inner
  product of the F-statistic on the executed segments. Random is only the per-box lattice shift; for every offset the
  residual of every segment and the source polarisation take their worst values, because the nearest bin moves with the
  shifted template. The offset cell is integrated on small cubes with the maximum of the (convex) bound on each.
  `INCOH_DIRECT` stages on a provider without per-segment shifts use the same law with groups of one segment.
  `VERNIER_CROSS_LAW=c4` restores the Minkowski bound $(\sqrt{\mu t} + \sigma)^2$ for audits.
- **Antenna-weighted shift average** (`incoh_ant/1`, `vernier.cross_law`, Lean `GwReach.IncohAnt`): for `INCOH_DIRECT`
  stages on metric lattices whose provider draws a random bin (and spin-down column) offset per segment, the offsets
  are averaged with the antenna weights of the source: segments have unequal signal power, and inside a segment the
  bin and column phase errors are no longer orthogonal. The mismatch is affine in the normalised antenna weights, so
  one Chernoff bound evaluated at the vertices of a polygon around the polarisation disc holds for every polarisation.
- **One epoch per stage.** A metric lattice is built about the centre of the segments its stage combines
  (`bank.t_centre`; C decoder, Python twin and certificate share the rule `gap_law.stage_centre`). Metric-lattice stages
  outside the two laws above carry the factor between the antenna-weighted metric of the executed segments and the
  metric of the lattice.
- **Unresolved dimensions** are refused: a rectangular lattice whose executed cell reaches a mismatch above $(\pi/2)^2$ in
  one dimension (for example a single second-derivative node per tile over a long span) has no certificate
  (`plan_law.uncovered_cell_reasons`).
- **Executed-geometry certificates.** Family certifiers (MTF / N3, N2, short-incoherent and SS-chain designs) are
  evaluated on the plan's executed geometry: the executed stage-0 tree or lattice, the executed child stages, segment
  sets, thresholds and spectra tables. The results are stored per executed plan signature
  (`data/mtf_exec_cert.jsonl`, `n2_s0fdd_rows.jsonl`, `pr_s0fdd3_rows.jsonl`, `ss_exec_rows.jsonl`) and cap the
  family value: $D = \min(D_{\mathrm{family}}, D_{\mathrm{executed}})$. Exception: an N2 entry that is a complete
  certificate of the executed plan (law v6: executed stage 0, all executed child stages and offset mixtures, and the
  per-segment off-bin law on the same plan) stands alone, because the family value adds no soundness to it; its
  window, data-layout and scaled-down-start factors still apply. Entries without the per-segment pass stay caps
  (`VERNIER_N2_FAMILY_CAP=always` restores the minimum everywhere). A plan whose executed
  geometry has no entry keeps a best-effort value, flagged "unproven" in `meta.*_fidelity`; `report` mode returns it
  with the flag and `enforce` mode refuses it. The planner prefers proven certificates (`planner.cert_proven`).
- **Counting:** stage instance counts include every template that per-tile cells evaluate twice in their overlap,
  and the run-conformance bank limits are rigorous upper bounds of the executed banks.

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
  accounts for it through the certificate's Markov term. The declared cluster is reported as a candidate, and its 25
  loudest members keep searching through the later stages (declare-follow; `VERNIER_DECLARE_FOLLOW=N` sets the
  number, 0 turns it off), so a loud signal whose cluster overflows a cap also reaches the final stage.
- The certificate's fields map directly to the hypotheses of the Lean 4 theorem `GwReach.design_guarantee` shipped in
  `lean/`. See [Lean 4 proofs](lean.md) for the exact boundary between what Lean proves, what `vernier lean-emit --check`
  verifies per certificate, and what enters as model hypotheses.
