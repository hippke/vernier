# The Lean theorem behind a certificate

Vernier writes a certificate (`vernier-cert/1`) before every certified run. The certificate gives three numbers for the
design: the false-alarm probability bound `alpha`, the detection depth `D_P` at probability `p_det`, and the expected
cost `C`. It also lists the inputs those numbers come from (`q14` block, `size`, `power`, `cost`). The `lean/`
directory holds a Lean 4 proof that these three bounds follow from those inputs. This page says what Lean proves, what
it checks for each certificate, and what it assumes.

## What is proved (no `sorry`, standard axioms only)

`GwReach.design_guarantee` (`lean/GwReach/Design.lean`) is about an abstract multistage threshold search on a
probability space `U × N`, where `u` is the search's internal random shifts and `n` is the data. Its stages are
`0..K`. Stage `k` has banks `bank k (u, n)`, statistics `S k v`, thresholds `x k` and child sets `ch k p`. The search
declares a detection if a template of the final bank survives every stage of its lineage. The theorem proves three
things:

| part | statement | under the hypotheses |
|---|---|---|
| size | `P0(declare \| u) <= alpha` for every value `u` of the shifts | every stage-`K` bank lies in a set of at most `NB_K` templates, every such template has H0 tail `P0(S_K >= x_K) <= q_K`, and `NB_K q_K <= alpha` (union bound, valid for any dependence between the statistics and any pruning before the last stage) |
| power | `pi <= ∫ P_{θ,c}(declare) dγ(c)` for every source `θ` in the box (probability over data and shifts) | the source's rule chain is a child chain for every outcome (lineage); the law of its stage offsets does not depend on `θ`; per-stage miss probabilities are at most `m θ c k (offset)` with offset averages `<= β_k(c)`; `pi <= ∫ (1 - Σ_k β_k(c)) dγ(c)` |
| cost | expected H0 operation count `<= C` | unit prices `a_k` per evaluated statistic and `b_k` per survivor, fixed part `c0`, at most `m_k` children per survivor, `E_0 = NB_0`, `Sv_k >= min(NB_k q_k, E_k)`, `E_{k+1} >= m_k Sv_k`, `c0 + Σ_k (a_k E_k + b_k Sv_k) <= C` |

The supporting files hold these proofs:
- `PruneTree/Basic.lean` and `PruneTree/Random.lean`: the search with outcome-dependent banks (`RSearch`), the
  union bound, the lineage detection bound and the capped-cost Markov bound (`markov_cost`).
- `PruneTree/PhaseCos.lean`: the cos² retained-power law of certificates with `retained_power_law = cos2/1`
  (`phase_loss_cos`, semicoherent form `phase_loss_cos_groups`, certifier form `phase_loss_cos_sqrt`): a weighted mean
  square phase error `m ≤ (π/2)²` (averaged over the segment groups) leaves at least `cos²(√m)` of the power; it
  replaces the `1 - m` of `phase_loss`. Certificates without the tag (`linear/1`) keep the `1 - m` law.
- `GwReach/Search.lean`: size for every shift (`size_every_shift`), detection (`detection_prod`), linearity of the
  expected cost (`expected_opCost`) and the per-stage first-moment bounds.
- `GwReach/Shift.lean`: for a lattice shifted uniformly over a cell, the offset of any fixed source is uniform on the
  cell for every source position (`map_offset`, `grid_offset_uniform`). The same holds for nested grids that share
  one shift (`map_offset_coarse`), and independent shifts give independent offsets (`pi_offsets`, `map_skew`). These
  lemmas justify the "offset law does not depend on `θ`" hypothesis for `uniform_cell` banks. The emitted instances
  still take that hypothesis as an assumption.
- `GwReach/StripShift.lean`: random strip offset (bank shift `strip`). The grid shift is uniform on `[0, K)` with
  `K = M_tree - 1`. For every source, residue `j` and offset set `A`, the shifts that give residue `j` and an offset in
  `A` have measure `vol(A ∩ [-1/2, 1/2))` (`strip_residue_uniform`). So the Brady residue of the tree is uniform and
  independent of the drift offset. This is the law behind the residue-averaged N3 certificate
  (the offline N3 joint certifier, mode `avg`).

- `GwReach/Planner.lean`: survivor bounds for every shift value, used by planner and atlas instances: the witness
  cover (`surv_witness`), the tail, child-recursion, ancestor-pair, linked-triple and chain bounds (`surv_tail_u`,
  `eval_succ_u`, `surv_pair_u`, `surv_triple_u`, `surv_chain_u`; every survivor has a surviving ancestor and ends a
  chain of survivors, `rsurv_anc`, `rsurv_chain`), and the size
  terms `P0(declare | u) <= E0[#surv_K | u]` and cap Markov (`alarm_le_surv_u`, `cap_le_u`).
- `GwReach/Lmax.lean` (stage statistic `combine.stat = "lmax2"`): the closed-form largest eigenvalue of the summed
  2 x 2 block matrix dominates every unit-vector projection (`rayleigh2_le_lmax2`), the projection is the sum of the
  blocks' projected powers (`sum_proj_eq_rayleigh2`), so the projection's `ncx2_{2N}` miss bound is a miss bound of
  the stage (`lmax2_miss_le`, the form of `hmiss`). The stage's H0 tail (complex Wishart, Khatri's closed form) is a
  hypothesis from arb like every other tail.
- `GwReach/FracMerge.lean` (no-go and null law for fractional merges in `INCOH_TREE`, not used by any certificate): a nonnegative merge kernel reads at most the best grid point's power (`capture_le_bound`),
  so 2-tap or any positive-weight fractional merge cannot beat per-segment nearest rounding; its noise log-MGF is at most
  the integer path's (`lmgf_le_integer`, eigenvalues in `[0, 1]`, `quadform_le_norm_sq`), and it is dominated in convex
  order (`integral_convex_selection_le`, with the stop-loss tail `tail_le_hinge`).
- `GwReach/SchurShear.lean` (best-over-f "Schur-projected" lineage for N3 SC stages; not used
  by any default certificate, negative speed result): the sheared cell is a fundamental cell of the
  rectangular (f, fd, fdd) lattice for every shear (`isFundCell_shear`), so the best-over-f offset is uniform on it
  (`shear_offset_uniform`, from `map_offset_unif`); block offset identity and interval bound (`block_offset_shear`,
  `sheared_freq_bound`) and the widened child window (`child_offset_bound`).

Axioms: `lean/Axioms.lean` prints the axioms of 202 main results across the 13 default libraries (including `design_guarantee`,
every planner witness lemma, and every theorem cited in the accompanying paper). Each one depends only on Lean's three
standard axioms: `propext`, `Classical.choice` and `Quot.sound`. There are no custom axioms, and no `sorry` or
`native_decide` anywhere. The full `lean/` project spans 2,950 library files (454,599 lines, 22,618 theorems and lemmas) in 14 libraries; the
certificate core (`PruneTree` + `GwReach`) is 25 files (5,351 lines, 244 theorems and lemmas).

## What Lean checks for one certificate

`vernier lean-emit CERT` writes a Lean file (namespace `Vernier.I<plan hash>`). This section describes instances of
`vernier certify` certificates; planner and atlas instances are described in the next section. The file fixes every
number of the certificate as an exact rational: bank bounds `NB_k`, tails `q_k`, child bounds `m_k`, prices `a_k` and `b_k`, `c0`,
`alpha` and `C`. Its theorem `guarantee` is `design_guarantee` applied to those numbers. Lean then checks:
- `GwReach/BlockTab.lean`: block table with a random cell offset per block (`combine.blocktab`, shift `per_block`): the overlap of the read window `[x - w, x + w]` with `[-s, s]` is antitone in `|x|` (`overlap_antitone`), so the read offset `|x + R|` is stochastically monotone in the child offset; this is the step that lets the block-table certifier (mode `rand`) bound every block at the cell's worst offset and apply Hoeffding (standard axioms only).
- the size arithmetic: `NB_K q_K <= alpha`, or the certificate's variant summed with its other terms. The variants are
  the ancestor-pair bound (Theorem F), the union over admissible tracks for delta/jump stages, and the Markov terms of
  capped stages (`Sv_k / cap_k`). The proofs of these variants are written into the instance file itself;
- the cost recursion `E_0 = NB_0`, `Sv_k = min(NB_k q_k, E_k)`, `E_{k+1} = m_k Sv_k` and `c0 + Σ (a_k E_k + b_k Sv_k) <= C`.
  Lean uses the worst-case child bound `m_k`, so its `C` can be larger than the certificate's expected cost;
- that `guarantee` uses only the three standard axioms (`--check` runs `#print axioms`).

`vernier lean-emit CERT --check` compiles the file against `lean/`, which takes about 3 s per instance after the
one-time setup. A test edits the alpha of an instance by a factor of 1000. Lean then rejects the file, so the check is not vacuous.

## What is assumed (hypotheses of the instance, not proved in Lean)

| hypothesis | supplied by | rests on |
|---|---|---|
| `hNB`: every stage-`k` bank has `<= NB_k` templates for every shift | `q14.bank` | bank geometry (twin counting) |
| `hq`: H0 tail of every stage-`k` statistic `<= q_k` | `q14.tails` (arb chi-square survival at `x_k (1 - guard)`) | **Gaussian, stationary noise with known PSD floors** (central chi-square statistics with the plan's degrees of freedom); kernel = twin; fp32/fp16 rounding covered by the threshold guard |
| `hc`: the source's nearest-template chain is a child chain | `q14.lineage` | child-enclosure rule of the plan (model lemma) |
| `hmap`: offset law independent of the source | plan `bank.shift = uniform_cell` | `Shift.lean` (proved for the grids), taken as a hypothesis in the instance |
| `hmiss`, `hβ`: per-stage miss probability `<= β_k(c)` | `power.miss` | non-central chi-square CDF (arb tables) at non-centralities lower-bounded by the retained-power (mismatch) lemmas; exact timing model; signal model of the plan |
| `hπ`: `pi <= ∫ (1 - Σ β_k) dγ` | `power.P_det_lower` | arb average over the orientation law (`cos ι` uniform on [-1, 1], `ψ` and `φ0` uniform; 400 left endpoints). **Lean does not compute this integral.** |
| `hch`: at most `m_k` children per survivor | `q14.child` | plan `bank.m_max` |
| prices `a_k`, `b_k`, `c0` | price table (`cost.price_set`) | the cost is the priced operation count, not wall-clock time |
| measurability side conditions | — | standard |

The guarantee covers the model. Departures of real data from Gaussian stationary noise (lines, glitches,
non-stationarity), and errors in the arb tables, the primitive lemmas or the kernels, are outside what Lean proves.
Run conformance (the plan and data hashes, counts and thresholds) is checked at run time and recorded in the run
report (`trust_chain`).

## Which certificates get a Lean instance

All three kinds: certificates written by `vernier.cert.certify` (`vernier certify PLAN`, plans with a model block),
planner certificates (`vernier plan`, `vernier.planner.plan`) and the certificates of the design atlas
(`python/vernier/data/frontier.jsonl`, `vernier.atlas()`: a certified row carries in its field `cert` the planner certificate of the row at the
reference box, price table paper-V2, tiles fitted to 59 GiB; `vernier.lean_record.atlas_row_certificate(row)` recomputes
it). `vernier lean-emit --row ID --check` checks one row of the packaged atlas (or give an atlas file before
`--row`).

### Planner and atlas certificates

Planner certificates bound the false alarm with the planner's distinct-point survivor bounds: the final term is
`min(L_fin Q(x'_fin), E0[#distinct final survivors])`, plus a Markov term `E0[#surv_k] / cap_k` per declaring cap. Their
`q14` block keeps the planner's expected counts (it is not changed and is not used by Lean). The numbers of the Lean
instance are in `meta.lean_inputs` (`vernier.lean_record`, computed with the same arb functions as the certificate):

| field | meaning | source |
|---|---|---|
| `bank` | `NB_k`: distinct stage-`k` lattice points, for every shift (`NB_K` = `L_fin`, the final-bank bound of the size term) | exact stage-0 count; reach and padded-box counts (`planner_shapes.stage_instance_counts`, global distinct) |
| `tails` | `q_k`: `Q_dof(x_k (1 - guard))` | arb (`cert.arb_chi2_sf`) |
| `child` | `m_k` | plan `bank.m_max` (enforced by the executor) |
| `surv` | per stage the survivor bound Lean re-derives: `tail` (`NB_k q_k`), `eval` (`m_{k-1} Sv_{k-1}`), `pair` (`NB_j desc p`), `triple` (`T p`), `chain` (`C p`) | `twins_survivor.certify_survivor_bounds_arb(..., lean_parts=True)` |
| `caps` | declaring caps (stage, cap) | plan |
| `per_stage_rates`, `fixed_b` | `a_k` = priced units of one evaluated stage-`k` template, `b_k = 0` (children are priced at the next stage), `c0` = pass and spectra | planner unit model (`planner_shapes.estimate_plan_units`), the certificate's price table |

The instance theorem (`guarantee`, proved from `lean/GwReach/Planner.lean` and `design_guarantee`) states, for every
value `u` of the internal shifts: `E0[#surv_k | u] <= Sv_k` for every stage (by induction over the stages, each stage
by its recorded basis), hence `P0(declare | u) <= alpha`, where "declare" is a final survivor or a cap overflow:
`min(NB_K q_K, Sv_K) + Σ_caps Sv_k / cap_k <= alpha`. Power is the same statement as for `design_guarantee`, and the
expected cost is `<= C` with Lean's own `C` (worst-case child counts). The size bound now holds for every shift, also
with caps (the `vernier certify` instances state the cap terms under the joint law). Additional hypotheses of a planner
instance:

| hypothesis | meaning | rests on |
|---|---|---|
| `hD_k`, `hDc_k` | the `(k - j)`-step descendants of a stage-`j` template lie in a set of `<= desc` templates | rectangular-window reach (`planner_shapes.stage_rect_descendant_bound`) or `Π m_i` |
| `hpp_k` | `P0(S_j(p) >= x_j, S_k(v) >= x_k) <= p` for every such pair | arb SVD-monotone pair bound (`twins_survivor.arb_pair_tail_upper`; overlap bounds of the plan) |
| `hT_k`, `hTc_k` | linked `(j1, j2, k)` triples lie in a set of `<= T` triples | `planner_shapes` triple count |
| `hp3_k` | every triple passes all three thresholds with probability `<= p` | arb split-data or 3-stage Ky Fan bound |
| `hC_k`, `hCc_k` | the child chains `j, …, k` from the stage-`j` bank agree with members of a set of `<= C` chains | `NB_j Π m_i` |
| `hpc_k` | every such chain passes all its thresholds with probability `<= p` | arb Ky Fan / Karamata multi-stage Chernoff bound |

Lean proves that every survivor is covered by its witness (ancestor pair, triple or chain of survivors: `rsurv_anc`,
`rsurv_chain`, `surv_witness`); the counts and the probabilities above are the model inputs.

`meta.lean_inputs` is `{"unsupported": reason}` (and `lean-emit` refuses) when the plan has a `MAXPLUS_TRACK` stage,
no `bank.m_max`, a bank without a finite rigorous count, or an executor without global survivor de-duplication.
Certificates made before this record existed are refused with a request to re-certify.

Coverage of the atlas (Vernier 0.2.0): all 781 certified rows (665 in `frontier.jsonl`, 116 antenna-'f' variants) carry
a planner certificate with a Lean record, and all 781 instances check (`--check`, standard axioms only, ~4 s each). Ten `ss-cohpref-*` rows whose stage-0 A3* bank
is not realisable ("integer stride larger than the lattice step", declared final size term) are marked
`certified: false` with their `uncertified_reason`. Ten fresh `vernier plan` designs (budgets 1e9 to 1e19 b, four boxes)
all check.

## Paper theorems in `lean/`

Alongside Vernier's certificate proofs (`PruneTree` and `GwReach`), `lean/` ships every Lean 4 library cited in the
accompanying paper (Sections 3–5 and Appendix A, Table 1), consolidated into one Lake project under Lean `v4.37.0-rc1`,
Mathlib `31ce06ea` and Tau Ceti `d513b846`. All 143 results checked by `lean/Axioms.lean` use only Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `native_decide`.

| Paper statement / section | Lean name | File | Proved in Lean vs assumed / model input |
|---|---|---|---|
| Maximum statistic reaches $D_{90} = 145.26$ on $4.1177 \times 10^{22}$ independent Gaussian cells (Sect. 4.1, Table 1) | `GwQ8.q1_gauss_kernel` (and `GwQ8.q1_gauss_headline` at $145.263$) | `lean/GwQ8/Final.lean` (`GwQ1`, `GwQ4`, `GwQ5`) | **Proved (no numeric hypotheses):** exact size $\le 0.01$ and population-averaged power $\ge 0.90$ via kernel-checked (`decide +kernel`) fixed-point arithmetic (`GwQ5.hpow_kernel`, `GwQ5.hcert_kernel`) and Gaussian-cell identity (`GwQ4`). **Assumed (model):** independent cells and depth-to-noncentrality mapping $\lambda(D, c)$. |
| No test of size $0.01$ reaches power $0.9$ for $D_{90} \ge 145.43$ on independent cells (Sect. 4.1, Table 1) | `GwQ6.q2_D90_lt_dft` (using `GwQ2.q2_D145_43_quant`, `GwQ6.bestPower_antitone`, `GwQ6.dft_compound`) | `lean/GwQ6/CorollaryDft.lean` (`GwQ2`, `GwQ4`, `GwQ6`) | **Proved:** Neyman–Pearson upper bound, Abel-summation chain, depth monotonicity by Gaussian garbling, and exact tilted inverse-DFT compound-law identity. **Assumed (hypotheses):** arb/acb interval enclosures of cell log-MGFs, rounding tables, tilted IDFT sums, and planted-cell tails; independent-cell model. |
| Non-central $\chi^2_4$ Poisson-mixture law equals the law of $\|Z + m\|^2$ for $Z \sim \mathcal{N}(0, I_4)$ (Table 1) | `GwQ1.law_norm_sq_add_eq_ncx2` | `lean/GwQ4/Gauss.lean` | **Proved:** full distributional equality via characteristic functions (`Measure.ext_of_charFun`). **Assumed:** none beyond the standard Gaussian vector definition. |
| Adaptive oracle bound $D_{90} < 14.39, 45.47, 143.77$ at $C = 10^8, 10^9, 10^{10}$ samples (Table 1) | `GwQ7.theoremA_iso`, `GwQ9.impossible_lt_nine_tenths` | `lean/GwQ7/Oracle.lean`, `lean/GwQ9/Main.lean` (`GwQ7`, `GwQ9`) | **Proved:** any measurable adaptive sampling design reduces to the known-template oracle (Theorem A), oracle power equals the $\chi'^2_4$ tail (`GwQ9.Q4_eq_Qtail`), and kernel-checked (`decide +kernel`) Riemann bounds certify power $< 0.9$ for all $C' \le C$ and $D' \ge D$. **Assumed (model):** per-sample $\chi^2_4$ frame condition (`d.IsFrame`), depth-to-noncentrality map `lamU3`, and isotropic orientation prior. |
| Adaptive frame bound with stopping rule and expected sample cost (Theorem P; Sect. 4.2, Table 1) | `GWCeiling.Q11.theoremP_expected_cost` | `lean/GWCeiling/Q11Sequential.lean` (`Q10Poincare1D`, `Q10TheoremP`, `Q11Data`) | **Proved:** 1-D Gaussian Poincaré inequality, per-step variance bound, design-ignorability domination ($g \le f$) from raw data, and layer-cake expected stopping-time lower bound. **Assumed (hypotheses):** per-sample frame constant `cF`, template-bank orthogonality `hM1`, smooth-cap energy/mean bounds `hB`, and checkpoint power enclosures `hcert` (arb). |
| Correlated-field bound for fixed sample sets (Table 1) | `GWCeiling.frame_capped_bound`, `GWCeiling.tight_frame_frobenius`, `GWCeiling.adaptive_design_power_le`, `GWCeiling.clamped_count_gapped_ge` | `lean/GWCeiling/U3Core.lean`, `lean/GWCeiling/U3Frame.lean` | **Proved:** capped second-moment level-$\alpha$ power bound from any variance bound, tight-frame Frobenius/monomial bounds, and gapped/contiguous clamped-count inequalities. **Assumed (model):** frame identity of the continuous template bank. |
| Random-access machine pays at least $1.5$ operations per sample read (Sect. 4.2, Table 1) | `GWCeiling.Q13.ops_power_lt` (via `GWCeiling.Q13.Prog.lazy_reduction`, `GWCeiling.Q13.Prog.cost_ge`) | `lean/GWCeiling/Q13Ops.lean` | **Proved:** lazy evaluation converts any RAM program with $\le a$ data operands per operation into an equivalent lazy adaptive design paying $(a+1) m \le a \cdot \mathrm{cost}$ ($1.5\,m$ for $a = 2$), transferring Theorem P / Q12 bounds to expected operation budgets. **Assumed (hypotheses):** well-formed RAM program (`WF a p`), lazy-order frame orthogonality `hM1`, and Q12/arb checkpoint certificates. |
| Monotonicity of certified impossible regions in depth and budget (Table 1) | `GWCeiling.Q12.power_lt_of_cert_region` (via `GWCeiling.Q12.cert_mono_depth`) | `lean/GWCeiling/Q12Monotone.lean` | **Proved:** Mehler smoothing preserves cap expectation without raising gradient energy, so every Theorem P certificate at $(D, C)$ extends to all $D' \ge D$ and expected reads $C' \le C$. **Assumed (hypotheses):** Theorem P checkpoint certificates at reference $(D, C)$ and linear amplitude scaling `hAlin`. |
| Sharper shell-dual bound for every adaptive algorithm (Theorem S2; Sect. 4.2, Table 1) | `GWCeiling.Q11.theoremS2_expected_cost`, `GWCeiling.Q13.opsS2_power_lt` (and `GWCeiling.Q12.powerS2_lt_of_cert_region`) | `lean/GWCeiling/Q11TheoremS2.lean` | **Proved:** disjoint-shell additive DAG bound with interval-packing cut condition, prefix/suffix Abel dual, depth monotonicity, and $1.5\times$ RAM-operation transfer. **Assumed (hypotheses):** hypotheses of `theoremP_expected_cost` plus the sparse dual certificate weights and 25 depth-bin obstacle enclosures (160-bit arb). |
| Straight-line programs pay $2$ operations per sample read (Table 1) | `GWCeiling.Q13.Prog.cost_ge_exact_two`, `GWCeiling.Q13.SLProg.sl_with_dec_power_lt` | `lean/GWCeiling/Q13StraightLine.lean` | **Proved:** pruned single-sink straight-line programs satisfy $\mathrm{cost} \ge 2 m$ and transfer certified impossible regions at factor $2$. **Assumed (hypotheses):** bounded fan-in straight-line well-formedness (`WFSL`) and checkpoint certificates. |
| Bounded-coefficient linear circuits for exact DFT and mismatched banks (Table 1) | `GWCeiling.Morgenstern.morgenstern_dft_real`, `GWCeiling.Morgenstern.morgenstern_two_detector_fig1`, `GWCeiling.Morgenstern.burgisser_lotz_approx_bank_real` | `lean/GWCeiling/MorgensternDFT.lean` | **Proved:** Morgenstern determinant/volume lower bound for exact complex and real DFTs and Bürgisser–Lotz singular-value lower bound for mismatched ($\mu \le 0.2$) frequency-covering banks. **Assumed (hypotheses):** circuit wire-coefficient bound `C.Bounded c` ($c = 1$ or $2$) and bank mismatch/norm conditions. |
| Certified ladder guarantees for false alarm, detection and expected cost (Sect. 1, 3.3, 5, Table 1) | `GwReach.design_guarantee`, `GwReach.r8_S2_1e16_full` | `lean/GwReach/Design.lean`, `lean/GwReach/R8Full.lean`, `lean/GwReach/R8Shifts.lean`, `lean/GwReach/Planner.lean` | **Proved:** per-shift false-alarm bound, per-source lineage detection bound, expected operation-count recursion, and (in `r8_S2_1e16_full` via `r8_hmap`) uniform independent shift offsets and rational cost arithmetic for the two-stage $10^{16}$ StackSlide instance. **Assumed (hypotheses):** bank counts, null tails, conditional misses, child bounds, and kernel prices (arb / model). |
| Collapse of uncharged-decision template-amplitude programs (Sect. 4.2, Appendix B, Table 1) | `PhaseCollapse.MTree.prefix_collapse` (and `PhaseCollapse.MTree.collapse`, `tree_recovers`) | `lean/Hitting/PhaseCollapse.lean` | **Proved:** the $2n - 1$ node powers of a single-template binary merge or prefix tree determine the real data vector up to a global sign, hence every sign-invariant statistic. **Assumed (hypotheses):** `Generic` non-degeneracy (nonzero samples/weights and non-quadrature merges; holds almost surely for continuous Gaussian data). |
| Randomised measure-theoretic adaptive hitting lemma (Appendix B, Table 1) | `Hitting.hitProbG_le_tail` (plus `Hitting.hitProbG_rand_le_tail`, `Hitting.hitProbM_le_tail`, `Hitting.hit_le_tail_rn`, `Pathwise.pathwise_hit`) | `lean/Hitting/General.lean`, `lean/Hitting/Randomized.lean`, `lean/Hitting/Measure.lean`, `lean/Hitting/Pathwise.lean` | **Proved:** adaptive hitting probability and test advantage are bounded by the tail plus $C l / N$ for deterministic, randomised, general-measure, and pathwise probers. **Assumed (hypotheses):** conditional independence of non-signal cells (`HCI`, independent-cell surrogate model). |
| Depth exponent 12 for adaptive positive quadratic searches (Appendix C) | `GwExponent.exponent_twelve` (and `exponent_twelve_seeded`; ingredients `GwExponent.search_bound`, `GwExponent.stability`, `GwExponent.small_window`, `GwExponent.sphere_fiber_card`, `GwExponent.arc_bound`) | `lean/GwExponent/Theorems.lean`, `lean/GwExponent/SearchBound.lean`, `lean/GwExponent/Stability/` | **Proved:** any adaptive search over at most $D^a$ positive quadratic gates $x^\mathsf{T}A_ix - \mathrm{tr}A_i \ge b_i$ ($A_i \succeq 0$, $\|A_i\|_F = 1$, $b_i \ge 0$) with positive activation and alarm events of at most $D^a$ clauses of width $(\log D)^c$, null alarm probability $\le \alpha$ and power $\ge \pi > \alpha$, needs expected work $\ge c_\epsilon D^{12-\epsilon}$ against any signal family with gate footprint $\int \nu^6 \le C_0 D^{-12}$. **Assumed (hypotheses):** the footprint bound (supplied for the GW family by the next row). |
| Sixth-moment footprint of the cubic phase (Appendix C) | `GwExponent.pairResponse_sixth`, `GwExponent.gw_footprint`, `GwExponent.exponent_twelve_gw_footprint` | `lean/GwExponent/Footprint/` | **Proved:** $\int_{\mathbb{R}^3}|R_K|^6 \le 32\pi^2\|K\|_2^6$ for every integrable, square-integrable pair kernel, and the gate footprint $\int\nu^6 \le 8\kappa^6 C_T D^{-12}$ of the sampled chirp family. **Assumed (hypotheses):** the sampled pair transform obeys the sixth-moment bound with a constant $C_T$ (continuous-to-sampled transfer, paper proof). This hypothesis is proved for uniform sample times in `GwExponent.Algebra.yt_transfer_uniform` (rows below). |
| Depth exponent 12 for numerically robust programs with arbitrary control flow (Appendix C) | `GwExponent.exponent_twelve_robust` (via `GwExponent.simulate`, `GwExponent.robust_power_work`) | `lean/GwExponent/Simulation.lean`, `lean/GwExponent/RobustBound.lean`, `lean/GwExponent/Program.lean` | **Proved:** fifth-order jet simulation; programs with subpolynomial wire derivatives and robust power need expected work $\ge D^{12-\epsilon}$. **Assumed (hypotheses):** $k$-linear footprints $\mathbb{E}|T[s^{\otimes k}]|^{12/k} \le D^{-12+o(1)}\|T\|_F^{12/k}$ for $k \le 5$ (Fourier extension estimates, paper proof). These footprints are proved for the sampled chirp family in `GwExponent.Algebra` (`za_twelve_robust_uniform`, rows below). |
| Streaming lower bound for arbitrary bit-level computation (Appendix C) | `GwExponent.Streaming.streaming_bound` (and `streaming_bound_seeded`; ingredients `weak_block`, `stream_transcript`, `large_sieve`, `chirp_lambda`, `pinsker_fin`) | `lean/GwExponent/Streaming/` | **Proved:** on the Boolean chirp problem ($n = m^3$ times, two sign bits per time with means $(h/\sqrt n)(\cos\phi, \sin\phi)$, $n^2$ hidden labels), every deterministic or public-coin $p$-pass streaming machine with $S$ bits of state and acceptance gap $\Delta$ has $pS \ge c_\Delta\, n/h^{10}$ whenever $h^4 \le c_\Delta n$; via a weak-block communication bound for rectangle transcripts. **Assumed (hypotheses):** none beyond the model (fixed duplicate-free scan order per pass). |
| Exactness of the exponent for the sampled chirp family, no footprint hypothesis (Appendix C) | `GwExponent.Algebra.za_exponent_exact` (via `yu_upper_gw`, `yt_transfer_uniform`, `yt_exponent_twelve_gw_uniform`) | `lean/GwExponent/Algebra/ZaMain.lean`, `lean/GwExponent/Algebra/Yu*.lean`, `lean/GwExponent/Algebra/Yt*.lean` | **Proved:** for uniform sample times with $B \ge \max(1, 4L(1+T)^2)$, span $T$ of order $D^2\log D$ and a source law of bounded density in the box $[-L,L]^3$, an explicit exhaustive search of the class of `exponent_twelve` reaches null alarm $\le\alpha$ and power $\ge\pi$ for every source with at most $C_2D^{12}(\log D)^6$ gate evaluations, and every search of the class needs $c_\epsilon D^{12-\epsilon}$ expected evaluations. The continuous-to-sampled transfer of the sixth-moment footprint is part of the proof. **Assumed (hypotheses):** none beyond the model. |
| Robust programs with proved $k$-linear footprints (Appendix C) | `GwExponent.Algebra.za_twelve_robust_uniform` (via `yg_exponent_twelve_robust_gw`, `yc_ext_nonbalanced`, `yh_ext_balanced`, `yf_transfer`) | `lean/GwExponent/Algebra/Ye*.lean`, `Ya*` to `Yh*`, `lean/GwExponent/Algebra/ZaMain.lean` | **Proved:** the five-order extension estimate for the cubic phase (orders $k \le 5$, all sign patterns, with a logarithmic loss), its transfer to sampled data, and with it `exponent_twelve_robust` for the sampled chirp family. **Assumed (hypotheses):** the program hypotheses of `exponent_twelve_robust` (regularity, null-alarm level, robust power). |
| Tests that are arbitrary functions of segment powers, Hough number counts included (Appendix C) | `GwExponent.Algebra.za_twelve_segment_powers` (via `xp_main_til`, `xp_main_footprint`, `xp_main_search_segments`, `xp_main_hough_search`) | `lean/GwExponent/Algebra/Xp*.lean` | **Proved:** a test that depends on the data only through the powers in orthogonal subspaces of dimension at most $R$ on disjoint sample segments gains at most a factor $e^{3\epsilon/2}$ in detection probability outside a label footprint; searches built from such tests need $c_\epsilon D^{12-\epsilon}/R$ expected evaluations, with true false-alarm probabilities. **Assumed (hypotheses):** the search follows a fixed set of tests until the first pass, the total false-alarm probability of these tests is below the detection probability, and the signal energy is polylogarithmic in $D$. |
| Threshold tests of arbitrary real symmetric quadratic forms (Appendix C) | `GwExponent.Algebra.za_twelve_symmetric` (via `xq_main_test`, `xq_main_footprint`, `xq_main_search`), true false-alarm probabilities: `xr_main_true_rate`, `xr_main_footprint`, `xr_main_nsd` | `lean/GwExponent/Algebra/Xq*.lean`, `lean/GwExponent/Algebra/Xr*.lean` | **Proved:** for $x^\mathsf{T}Ax \ge \eta$ with any symmetric $A$ (signed weights, cross-correlation) the detection probability is at most $e^{5\epsilon/2}$ times the Chernoff bound of the false-alarm probability outside a label footprint, and searches built from such tests need $c_\delta D^{12-\delta}$ expected evaluations; in terms of the true false-alarm probability $p$ a single test detects with probability at most $9216\,e^{\epsilon+80\sqrt{\ln(1/p)}}\,p$ outside its footprint. **Assumed (hypotheses):** the false-alarm budget of the search is stated through Chernoff bounds with polylogarithmic parameters; no search theorem with true false-alarm probabilities is proved for this class. |
| Sign-bit reduction (Appendix C) | `GwExponent.Algebra.yo_main_chirp_equiv` (via `yo_main_sign_to_gauss`, `yo_main_gauss_to_sign`, `yo_main_cost_cap`) | `lean/GwExponent/Algebra/Yo*.lean` | **Proved:** a product kernel maps sign data to Gaussian data and the sign map does the converse, each with exactly the same null acceptance and total-variation error tending to zero on the Boolean chirp problem, at a polylogarithmic factor in signal strength. **Assumed (hypotheses):** none for the statistical maps; operation counts of the maps and the transfer between the label grid and a continuous parameter region are not formalised. |
| One-tape machines and fixed circuit layouts (Appendix C) | `GwExponent.Algebra.yl_onetape_asymp`, `GwExponent.Algebra.yl_layout_asymp3`, adaptive read-once machines `fresh_chirp_read_once_exists` | `lean/GwExponent/Algebra/Yl*.lean`, `lean/GwExponent/Algebra/Fresh*.lean` | **Proved:** on the Boolean chirp problem a one-tape machine with polylogarithmic state needs $n^{2-\epsilon}$ expected steps, a fixed three-dimensional layout needs wire length $n^{4/3-\epsilon}$, and an adaptive read-once machine needs $\Omega(n/h^{10})$ bits of state. **Assumed (hypotheses):** the machine halts on every input and the input density per cell is polylogarithmic. |
| Restricted classes in the Boolean chirp problem (Appendix C) | `GwExponent.Algebra.cor6_chirp_mono_uncond`, `cor6_chirp_local_uncond`, `sq_unary_chirp_n`, `sq_upper_chirp`, `roabp_chirp_asymp_uncond`, `str_lower_asymp`, `ccs_two_sided`, `srRank_lower_asymp` | `lean/GwExponent/Algebra/Val*.lean`, `SQ*`, `ROABP*`, `Str*`, `CCS*`, `Sr*` | **Proved:** explicit-feature schemes need $n^2/\mathrm{polylog}\,n$ features or statistics; adaptive statistical-query algorithms need $n^2/\mathrm{polylog}\,n$ queries and $n^2$ matched-filter queries suffice; read-once oblivious algebraic branching programs need $n^2/(K\,\mathrm{polylog}\,n)$ vertices; structured arithmetic circuits need $n^{2-\epsilon}/K$ gates and $6n^3$ suffice; every $(c,K)$-detector has split rank above $n^{2-\epsilon}/K$. **Assumed (hypotheses):** none on the chirp; the detector is $(c,K)$-spread where stated. |
| Barriers for general circuits (Appendix C) | `GwExponent.Algebra.xd_det_barrier`, `xe_side_by_side`, `adt_boolean_barrier` | `lean/GwExponent/Algebra/Xd*.lean`, `lean/GwExponent/Algebra/Xe*.lean`, `lean/GwExponent/Algebra/Adt*.lean` | **Proved:** the $J\times J$ determinant has split rank at least $27^{m}/(27(3m+1)(m+4)4^{m})$, $m = \lfloor J/3\rfloor$, and a circuit with $3(J+1)^4$ gates; a size bound for all arithmetic circuits that are detectors implies the same bound for one explicitly defined multilinear polynomial of degree at most $\log n$; arithmetic with one threshold simulates a Boolean circuit of size $S$ with $4S + 2\,\#\mathrm{inputs}$ gates. **Assumed (hypotheses):** none. |
| Correlated-field ceiling $141.0 \le D_{90} < 143.0$ (Sect. 4.1, Table 1) | `GwPaper.Cr.ceiling_upper`, `GwPaper.Cr.ck_reach_141` (and `ceiling_reach`, `ceiling_nonvacuous`) | `lean/GwPaper/CiMain.lean`, `lean/GwPaper/CkMain.lean`, `lean/GwPaper/C*.lean` | **Proved:** in the field model `IsMIQField` (isotropic orientation prior) no test of size $0.01$ reaches power $0.9$ at $D \ge 143$ (Kac-Rice size bound, capped second moment, kernel-checked numeric leaves), and the continuum-supremum test with local maximisation reaches $D_{90} \ge 141$. **Assumed (hypotheses):** the field model (constructed in `CaMain`, so the hypotheses are satisfiable). |
| Independent-cell ceiling and maximum test (Sect. 4.1, Table 1 rows 1-3, Eq. (capped)) | `GwPaper.Ik.if_capped_headline`, `GwPaper.Ik.if_npDepth_bracket`, `GwPaper.Ik.ig_maxTest_14540_global`, `GwPaper.Ik.id_D50`, `id_D95` | `lean/GwPaper/IfMain.lean`, `lean/GwPaper/IgMain.lean`, `lean/GwPaper/IdMain.lean`, `lean/GwPaper/I*.lean` | **Proved:** the capped bound gives $D_{90} < 145.8$ with no hypothesis; the Neyman-Pearson depth lies in $[145.26, 145.8]$; the maximum test reaches $145.40$ under global rejection; brackets of $D_{50}$, $D_{95}$ and their ratios. **Assumed (hypotheses):** none beyond the independent-cell model. |
| Theorem S2 numbers 9.9 / 29.4 / 86.7, knee, operations per read 0.75 / 3 / 1.5 (Sect. 4.2, Table 1) | `GwPaper.Sg.s2_gw_1e8`, `s2_gw_1e9`, `s2_gw_1e10`, `s2_gw_knee`; `ops_of_cert`, `ops_whole_of_cert`, `cops_both_of_cert` | `lean/GwPaper/SfMain.lean`, `lean/GwPaper/SdMain.lean`, `lean/GwPaper/ShMain.lean`, `lean/GwPaper/SjMain.lean`, `lean/GwPaper/S*.lean` | **Proved:** the GW data model satisfies the conditions of Theorem S2, and four dual certificates (96 checkpoints each) are checked by the kernel, giving the depth bounds at $10^8$, $10^9$, $10^{10}$ samples and the knee; operation counts in elementary and complex-word RAM models. **Assumed (hypotheses):** algorithms that read whole network samples (one complex sample per word for the 1.5 count); isotropic orientation prior. |
| Theorem S2 under the physical orientation prior (Sect. 4.2) | `GwPaper.Sp.sp_s2_phys_1e8`, `sp_s2_phys_1e9`, `sp_s2_phys_1e10`, `sp_s2_phys_kneeC`; reduction `GwPaper.Op.op_s2_phys_of_cert` | `lean/GwPaper/SpMain.lean`, `lean/GwPaper/OpS2Main.lean`, `lean/GwPaper/Sp*.lean` | **Proved:** product caps over the two circular polarisation components and four kernel-checked dual certificates give $D \le 10.7$, $31.3$, $92.6$ at $10^8$, $10^9$, $10^{10}$ samples and more than $2.47\times10^{10}$ samples at $D = 142.37$. **Assumed (hypotheses):** algorithms that read whole network samples; $\psi$, $\phi_0$, $\cos\iota$ uniform. |
| Phase metric, template counts, $N_\mathrm{coh}$, sample counts and the $\sqrt{N}$ law (Sects. 2.1-3.1, 5.1) | `GwPaper.Pm.pm_Ncoh`, `pm_samples`, `pm_exponents`, `pm_sqrt_law`, `GwPaper.Pn.*` | `lean/GwPaper/PmMain.lean`, `lean/GwPaper/PnMain.lean` | **Proved:** closed-form coherent and semicoherent metrics of the cubic phase, template-count exponents, $N_\mathrm{coh} = 4.12 \times 10^{22}$, live sample counts, and both halves of the $D^2 \propto T\sqrt{N}$ law of incoherent sums. **Assumed (hypotheses):** none beyond the stated model formulas. |
| Max-plus tracking, Grover exponents, physical limits, TAM surrogate floor (Sects. 5.3, Appendix C) | `GwPaper.Mx.mx_trackdepth` (and `mx_v1`, `mx_v2`, `mx_tstar`), `GwPaper.Qg.qg_D7`, `qg_D9`, `GwPaper.Ph.ph_checkpoint_exponents`, `ph_serial_light_floor`, `GwPaper.Tm.tam_floor` | `lean/GwPaper/MxMain.lean`, `lean/GwPaper/QgMain.lean`, `lean/GwPaper/PhMain.lean`, `lean/GwPaper/TmMain.lean` | **Proved:** track-depth formula and thresholds of max-plus tracking; $\tilde O(D^7)$ and $\tilde O(D^9)$ logical gates for randomised Grover search (fixed sample rate, growing spans); local exponents of the S2 data-access floor and the light-travel floors of serial and parallel machines; node-work floor of the TAM surrogate. **Assumed (hypotheses):** the respective machine and surrogate models stated in the `*Defs` files. |
| Sign-bit reduction with operation counts, lattice and box priors (Appendix C) | `GwPaper.Yw.yw_main_*`, `GwPaper.Yx.yx_main_*` | `lean/GwPaper/YwMain.lean`, `lean/GwPaper/YxMain.lean` | **Proved:** randomised Boolean circuits map between the digital GW problem and the Boolean chirp problem in both directions with polylogarithmic overhead (box prior on the GW side). **Assumed (hypotheses):** the circuit cost model. |
| Class membership of real pipelines; model lemmas of Vernier's certificates (Sects. 3.2-3.4) | `GwPaper.Lc.lc_main_*`; `ta_*`, `tb_*`, `tc_*`, `td_*`, `tf_*`, `tg_*` (headline `tf_b2500` in `TfInstance`) | `lean/GwPaper/LcMain.lean`, `lean/GwPaper/T*.lean` | **Proved:** FDMT, Hough and cross-correlation pipelines are members of the formal classes (FDMT exact up to bin rounding); retained-power laws, lattice windows and bank counts, stage statistics, and one atlas certificate end to end. **Assumed (hypotheses):** the executor model stated in `TfMain`. |
| Coherent pruning tree false-alarm, survival and cost bounds (Table 1) | `PruneTree.r_detection`, `PruneTree.r_chain_survives`, `PruneTree.markov_cost` (and `PruneTree.Basic`) | `lean/PruneTree/Basic.lean`, `lean/PruneTree/Random.lean`, `lean/PruneTree/PhaseCos.lean` | **Proved:** union-bound false alarm, lineage survival/detection, true phase-loss mismatch inequality (`phase_loss`) and its cos² form (`phase_loss_cos_groups`), and capped-cost Markov inequality for outcome-dependent banks (`RSearch`). **Assumed (hypotheses):** lattice covering counts, stage tails, and per-stage miss enclosures. |

### Lean module and namespace notes

For readers cross-referencing the accompanying paper (Sect. 4.2, Table 1, and Appendix B) against the compiled
declarations in `lean/`:

- **`PhaseCollapse.MTree.prefix_collapse`**: defined in `lean/Hitting/PhaseCollapse.lean` and re-exported by `import
  Hitting`.
- **`GWCeiling.Q13StraightLine`** and **`GWCeiling.MorgensternDFT`**: Lean module names
  (`lean/GWCeiling/Q13StraightLine.lean` and `lean/GWCeiling/MorgensternDFT.lean`), whose theorems live in namespaces
  `GWCeiling.Q13` and `GWCeiling.Morgenstern`.
- **`GwQ1.law_norm_sq_add_eq_ncx2`**: defined in `lean/GwQ4/Gauss.lean` (brought into scope by `import GwQ4` or
  `import GwQ4.Gauss`).
- **`GWCeiling.Q13.opsS2_power_lt`**: full Lean name of the shell-dual RAM-operation bound (`opsS2_power_lt`).
- **`GWCeiling` (U3 frame steps)** and **`PruneTree`**: library-level references corresponding to
  `lean/GWCeiling/U3Core.lean` + `U3Frame.lean` and `lean/PruneTree/{Basic,Random}.lean`.

## Setup and use

You need [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean/lean-toolchain`
(`leanprover/lean4:v4.37.0-rc1`), Mathlib in `lean/lake-manifest.json` (commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`), and Tau Ceti in `lean/lake-manifest.json` (commit
`d513b84650dd984e737934ea693f6f6a360479be`).

```bash
cd lean
lake exe cache get      # prebuilt Mathlib (~1-2 min; 7.8 GB on disk)
lake build GwReach      # fast build for Vernier certificate checking (~15 s on 5 cores)
lake build              # all 13 paper libraries (first build compiles 198 imported TauCeti modules unless cached)
lake env lean Axioms.lean
```

**First-build time**: `lake build GwReach` (sufficient for `vernier lean-emit --check`) takes ~15 s once Mathlib's
cache is fetched. Building all 13 paper libraries with `lake build` compiles 198 imported modules of the `TauCeti`
dependency on the first checkout unless Tau Ceti's prebuilt cache is fetched first — taking ~2–4 min on a 15-core
workstation and up to ~55 min on fewer cores or slower hosts; subsequent project rebuilds take a few minutes. Running
`bash .lake/packages/TauCeti/scripts/lake-cache-get.sh .` after `lake exe cache get` fetches Tau Ceti's prebuilt
oleans so the first full `lake build` skips compiling Tau Ceti from source.

`make lean-build` runs `lake exe cache get && lake build`.

```bash
vernier certify my.plan.json -o my.cert.json          # arb certificate (plan with a model block)
vernier lean-emit my.cert.json -o my.lean             # write the Lean instance
vernier lean-emit my.cert.json --check                # compile it against lean/ and check the axioms
make test-lean                                        # certificate instances + all paper libraries & Axioms.lean (skips without toolchain)
```

From Python, `vernier.lean_emit.emit(cert)` returns the instance text, and `vernier.lean_emit.check(cert)` compiles it
and returns `ok`, `axioms` and `log`. Set `VERNIER_LEAN_PROJECT` to use a Lean project other than `lean/` of the
source tree. Instances are written to `lean/VernierInst/`, which git ignores. Never run `lake clean`: it also deletes
the Mathlib and Tau Ceti builds. Use `rm -rf .lake/build` to rebuild only the project.

## Dependencies and licences

Vernier's Lean 4 files under `lean/` are licensed under **GPL-3.0-or-later** (see [`LICENSE`](../LICENSE)). The
external Lean dependencies fetched by Lake (`lean/lakefile.toml`, `lean/lake-manifest.json`) are:

- **Lean 4** (`leanprover/lean4`): **Apache-2.0**
- **Mathlib** (`leanprover-community/mathlib4`): **Apache-2.0**
- **Tau Ceti** (`TauCetiProject/TauCeti`): **Apache-2.0**
