-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhSerRead
import GwPaper.PhSerExpect
import GwPaper.PhSerUpper
import GwPaper.PhSerExists
import GwPaper.PhCone
import GwPaper.PhCubeDist
import GwPaper.PhDagUpper
import GwPaper.PhDagLower
import GwPaper.PhReuse
import GwPaper.PhRate
import GwPaper.PhCkExp
import GwPaper.PhExpo

/-!
# Ph: headline theorems -- physical limits on the data-access floor and on parallel work

Paper, Appendix C. The machine model is in `PhDefs`
(bounded storage density = separation `a`, signal speed `≤ c`, gate delay `τ`, all visible).

1. `ph_checkpoint_exponents` (line 468, "the Theorem S2 data-access bound grows only as D^2.1"): between the paper's S2
   checkpoints the local exponent of the sample floor is in `[2.11, 2.12]` and `[2.12, 2.13]`; the serial light-travel
   floor `∝ m^{4/3}` then has local exponents in `[2.81, 2.84]`, the parallel light-cone floor `∝ m^{1/3}` in `[0.70, 0.71]`.
2. `ph_rate_only_shift` (line 469, "clock rates, the quantum speed limit and Landauer dissipation only shift bounds"):
   these limits give floors `κ · W` with `κ` fixed by the machine, and `κ` does not change local exponents.
3. `ph_serial_light_floor` (line 469, "light-travel constraints steepen the data-access floor to at most D^2.8"): if the
   number `M` of needed values satisfies `A D^p ≤ M ≤ B D^p`, every serial (pointer-chasing) reader needs
   `c T ≥ a (A^{4/3} D^{4p/3}/6 - 5 B D^p/4)`; a serial reader with `T ≤ B D^p · 2√3 a (B^{1/3} D^{p/3} + 1)/c` exists;
   and one placement makes every sequential trace of `W` steps cost `≤ W (τ + 2√3 a (B^{1/3} D^{p/3} + 1)/c)`, so a trace
   with the data-access counts (`W ≤ K M`) costs `O(D^{4p/3})`: light travel moves the exponent to exactly `4p/3`.
   `ph_serial_light_floor_expected`: the lower bound for expected read counts (the form Theorem S2 provides).
4. `ph_parallel_light_floor`: with unbounded parallelism the light-cone floor is only `∝ M^{1/3}` (exponent `p/3`), and it
   is attained up to constants.
5. `ph_parallel_circuit` (line 504, "unbounded spatial parallelism would relax the exponent toward D^3.5"): for a circuit
   of `W ∈ [A D^q, B D^q]` nodes and depth `≤ d`, one site per node gives wall-clock time between
   `a (A^{1/3} D^{q/3} - 3)/(4c)` and `(d+1)(τ + √3 a (B^{1/3} D^{q/3} + 1)/c)` (exponent `q/3`: `10.6/3 = 3.53`);
   with processor reuse the light-cone bound is only `A D^q ≤ (4cT/a + 3)^3 (T/τ + 1)` (exponent `q/4`).

Proof plan (~250 lines): each item is an assembly of the package theorems.
* 1: `ck_exponents`; for `m^{4/3}` and `m^{1/3}` use `localExp_rpow` (positivity of `m` at the checkpoints from
  `h1 h2 h3`, `norm_num`) and multiply the bounds (`4/3 · 2.11 ≥ 2.81`, `4/3 · 2.13 = 2.84`, `2.11/3 ≥ 0.70`,
  `2.13/3 = 0.71`; `norm_num`, `linarith`).
* 2: `rate_floor`, `localExp_const_mul`.
* 3: lower: `ser_read_floor R`, then `pow43_lower A p D M` for the `M^{4/3}` term and `hhi` for the `- 5M/4` term
  (`mul_le_mul_of_nonneg_left` with `P.ha`). Existence: `ser_read_exists P M` and monotonicity of
  `x ↦ x · 2√3 a (x^{1/3}+1)/c` in `x = M ≤ B D^p` via `pow13_upper` (`mul_le_mul`, non-negativity by `positivity`).
  Placement: `ser_upper P τ hτ M` and `pow13_upper`, `mul_le_mul_of_nonneg_left`, `div_le_div_of_nonneg_right`.
  Expected: `ser_read_floor_expected` and the same two monotonicity steps for `x = E M`.
* 4: lower `par_read_floor` + `pow13_lower`; existence: `site i := embedZ a (cubePt (cubeSide M) i)` (`cube_separated`),
  `out := origin3`, `T := √3 a (M^{1/3}+1)/c`, causal by `cube_dist_origin` (`div_mul_cancel₀`), then `pow13_upper`.
* 5: lower `dag_lower` + `pow13_lower` (`mul_le_mul_of_nonneg_left`); upper `dag_upper` with `lvl v ≤ d`
  (`Nat.cast_le`) and `pow13_upper`; reuse `reuse_floor R` and `hlo`.
-/

noncomputable section

open MeasureTheory

namespace GwPaper.Ph

/-- Line 468: the Theorem S2 sample floor through the paper's checkpoints `(D, M) = (9.9, 10⁸), (29.4, 10⁹), (86.7, 10¹⁰)`
has local exponents `2.11-2.13` ("grows as D^2.1"); its serial light-travel transform `m^{4/3}` has local exponents
`2.81-2.84` (the "D^2.8"), its parallel light-cone transform `m^{1/3}` has `0.70-0.71`. -/
theorem ph_checkpoint_exponents (m : ℝ → ℝ) (h1 : m 9.9 = 1e8) (h2 : m 29.4 = 1e9) (h3 : m 86.7 = 1e10) :
    ((2.11 ≤ localExp m 9.9 29.4 ∧ localExp m 9.9 29.4 ≤ 2.12) ∧
      (2.12 ≤ localExp m 29.4 86.7 ∧ localExp m 29.4 86.7 ≤ 2.13)) ∧
    ((2.81 ≤ localExp (fun D => m D ^ ((4 : ℝ) / 3)) 9.9 29.4 ∧
        localExp (fun D => m D ^ ((4 : ℝ) / 3)) 9.9 29.4 ≤ 2.84) ∧
      (2.81 ≤ localExp (fun D => m D ^ ((4 : ℝ) / 3)) 29.4 86.7 ∧
        localExp (fun D => m D ^ ((4 : ℝ) / 3)) 29.4 86.7 ≤ 2.84)) ∧
    ((0.70 ≤ localExp (fun D => m D ^ ((1 : ℝ) / 3)) 9.9 29.4 ∧
        localExp (fun D => m D ^ ((1 : ℝ) / 3)) 9.9 29.4 ≤ 0.71) ∧
      (0.70 ≤ localExp (fun D => m D ^ ((1 : ℝ) / 3)) 29.4 86.7 ∧
        localExp (fun D => m D ^ ((1 : ℝ) / 3)) 29.4 86.7 ≤ 0.71)) := by
  obtain ⟨hc1, hc2⟩ := ck_exponents m h1 h2 h3
  have p1 : 0 < m 9.9 := by rw [h1]; norm_num
  have p2 : 0 < m 29.4 := by rw [h2]; norm_num
  have p3 : 0 < m 86.7 := by rw [h3]; norm_num
  have e1 := localExp_rpow m ((4 : ℝ) / 3) 9.9 29.4 p1 p2
  have e2 := localExp_rpow m ((4 : ℝ) / 3) 29.4 86.7 p2 p3
  have e3 := localExp_rpow m ((1 : ℝ) / 3) 9.9 29.4 p1 p2
  have e4 := localExp_rpow m ((1 : ℝ) / 3) 29.4 86.7 p2 p3
  rw [e1, e2, e3, e4]
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := (⟨hc1, hc2⟩ : _ ∧ _)
  refine ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> norm_num <;> linarith

/-- Line 469, rate limits: clock, Margolus-Levitin and Landauer give a floor `κ W` with `κ` fixed by the machine, and a
constant factor leaves every local exponent unchanged (a pure shift on logarithmic time axes). -/
theorem ph_rate_only_shift :
    (∀ m : RateMachine,
      m.W * max (1 / m.rate) (max (m.h / (4 * m.E)) (m.β * (m.kB * m.Θ * Real.log 2) / m.Pw)) ≤ m.T) ∧
    (∀ (W : ℝ → ℝ) (κ D₁ D₂ : ℝ), 0 < κ → 0 < W D₁ → 0 < W D₂ →
      localExp (fun D => κ * W D) D₁ D₂ = localExp W D₁ D₂) := by
  refine ⟨rate_floor, ?_⟩
  intro W κ D₁ D₂ hκ h1 h2
  exact localExp_const_mul W κ D₁ D₂ hκ h1 h2

/-- Line 469, light travel, serial machines: with `A D^p ≤ M ≤ B D^p` needed values the serial light-travel time is
`Θ(D^{4p/3})`: a lower bound for every serial reader, a reader attaining it up to constants, and a placement on which
every sequential trace of `W` steps costs `O(W D^{p/3})` (so a trace with the data-access counts `W = O(M)` costs
`O(D^{4p/3})`). -/
theorem ph_serial_light_floor (P : Phys) (τ : ℝ) (hτ : 0 ≤ τ) (A B p D : ℝ) (hA : 0 ≤ A) (hD : 0 < D)
    (M : ℕ) (hlo : A * D ^ p ≤ M) (hhi : (M : ℝ) ≤ B * D ^ p) :
    (∀ R : SerRead P M, P.a * (A ^ ((4 : ℝ) / 3) * D ^ (4 * p / 3) / 6 - 5 * (B * D ^ p) / 4) ≤ P.c * R.T) ∧
    (∃ R : SerRead P M,
      R.T ≤ B * D ^ p * (2 * Real.sqrt 3 * P.a * (B ^ ((1 : ℝ) / 3) * D ^ (p / 3) + 1) / P.c)) ∧
    (∃ site : Fin M → P3, Separated P.a site ∧ ∀ (W : ℕ) (acc : Fin W → Option (Fin M)),
      traceCost P τ site acc ≤ W * (τ + 2 * Real.sqrt 3 * P.a * (B ^ ((1 : ℝ) / 3) * D ^ (p / 3) + 1) / P.c)) := by
  have ha := P.ha
  have hc := P.hc
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hBD : 0 ≤ B * D ^ p := le_trans hM0 hhi
  have hK : 0 ≤ 2 * Real.sqrt 3 * P.a / P.c := by positivity
  have hup : (M : ℝ) ^ ((1 : ℝ) / 3) ≤ B ^ ((1 : ℝ) / 3) * D ^ (p / 3) := pow13_upper B p D M hD hM0 hhi
  refine ⟨?_, ?_, ?_⟩
  · intro R
    have h1 := ser_read_floor P R
    have h2 := pow43_lower A p D M hA hD hlo
    have h3 : P.a * (A ^ ((4 : ℝ) / 3) * D ^ (4 * p / 3) / 6 - 5 * (B * D ^ p) / 4) ≤
        P.a * ((M : ℝ) ^ ((4 : ℝ) / 3) / 6 - 5 * M / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) ha.le
    exact h3.trans h1
  · obtain ⟨R, hR⟩ := ser_read_exists P M
    refine ⟨R, hR.trans ?_⟩
    have hd : 2 * Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c ≤
        2 * Real.sqrt 3 * P.a * (B ^ ((1 : ℝ) / 3) * D ^ (p / 3) + 1) / P.c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hc.le
    exact mul_le_mul hhi hd (by positivity) hBD
  · obtain ⟨site, hsep, hcost⟩ := ser_upper P τ hτ M
    refine ⟨site, hsep, fun W acc => (hcost W acc).trans ?_⟩
    have hd : 2 * Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c ≤
        2 * Real.sqrt 3 * P.a * (B ^ ((1 : ℝ) / 3) * D ^ (p / 3) + 1) / P.c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hc.le
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg W)

/-- Line 469 with expected read counts (Theorem S2 bounds `E₀ M`): if `A D^p ≤ E M ≤ B D^p`, every family of serial
runs has `c E T ≥ a (A^{4/3} D^{4p/3}/6 - 5 B D^p/4)`. -/
theorem ph_serial_light_floor_expected (P : Phys) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Ω → ℕ) (T : Ω → ℝ) (hM : Integrable (fun ω => (M ω : ℝ)) μ)
    (hT : Integrable T μ) (hrun : ∀ ω, ∃ R : SerRead P (M ω), R.T ≤ T ω) (A B p D : ℝ) (hA : 0 ≤ A)
    (hD : 0 < D) (hlo : A * D ^ p ≤ ∫ ω, (M ω : ℝ) ∂μ) (hhi : ∫ ω, (M ω : ℝ) ∂μ ≤ B * D ^ p) :
    P.a * (A ^ ((4 : ℝ) / 3) * D ^ (4 * p / 3) / 6 - 5 * (B * D ^ p) / 4) ≤ P.c * ∫ ω, T ω ∂μ := by
  have hm0 : 0 ≤ ∫ ω, (M ω : ℝ) ∂μ := integral_nonneg (fun ω => Nat.cast_nonneg _)
  have h1 := ser_read_floor_expected P μ M T hM hT hrun
  have h2 := pow43_lower A p D _ hA hD hlo
  have h3 : P.a * (A ^ ((4 : ℝ) / 3) * D ^ (4 * p / 3) / 6 - 5 * (B * D ^ p) / 4) ≤
      P.a * ((∫ ω, (M ω : ℝ) ∂μ) ^ ((4 : ℝ) / 3) / 6 - 5 * (∫ ω, (M ω : ℝ) ∂μ) / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) P.ha.le
  exact h3.trans h1

/-- Light travel with unbounded parallelism: the light-cone floor for `A D^p ≤ M ≤ B D^p` needed values is
`Θ(D^{p/3})` -- shallower than the data-access floor itself. -/
theorem ph_parallel_light_floor (P : Phys) (A B p D : ℝ) (hA : 0 ≤ A) (hD : 0 < D) (M : ℕ)
    (hlo : A * D ^ p ≤ M) (hhi : (M : ℝ) ≤ B * D ^ p) :
    (∀ R : ParRead P M, P.a * (A ^ ((1 : ℝ) / 3) * D ^ (p / 3) - 3) ≤ 4 * P.c * R.T) ∧
    (∃ R : ParRead P M, R.T ≤ Real.sqrt 3 * P.a * (B ^ ((1 : ℝ) / 3) * D ^ (p / 3) + 1) / P.c) := by
  have ha := P.ha
  have hc := P.hc
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  refine ⟨?_, ?_⟩
  · intro R
    have h1 := par_read_floor P R
    have h2 := pow13_lower A p D M hA hD hlo
    exact (mul_le_mul_of_nonneg_left (by linarith) ha.le).trans h1
  · have hup : (M : ℝ) ^ ((1 : ℝ) / 3) ≤ B ^ ((1 : ℝ) / 3) * D ^ (p / 3) := pow13_upper B p D M hD hM0 hhi
    have hnn : 0 ≤ Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c := by positivity
    refine ⟨{ site := fun i : Fin M => embedZ P.a (cubePt (cubeSide M) i)
              sep := cube_separated P M
              out := origin3
              T := Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c
              hT := hnn
              causal := fun i => ?_ }, ?_⟩
    · have := cube_dist_origin P M i
      rw [mul_div_cancel₀ _ hc.ne']
      exact this
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hc.le

/-- Line 504: a circuit of `W ∈ [A D^q, B D^q]` nodes and depth `≤ d` under unbounded spatial parallelism. One site per
node: every valid schedule in which all nodes feed the output needs `a (A^{1/3} D^{q/3} - 3)/(4c)`, and some valid
schedule finishes every node by `(d+1)(τ + √3 a (B^{1/3} D^{q/3} + 1)/c)` (wall-clock exponent `q/3`). With processor
reuse the light-cone bound only gives `A D^q ≤ (4cT/a + 3)^3 (T/τ + 1)` (exponent `q/4`). -/
theorem ph_parallel_circuit (P : Phys) (τ : ℝ) (hτ : 0 ≤ τ) (A B q D : ℝ) (hA : 0 ≤ A) (hD : 0 < D)
    {W : ℕ} (hlo : A * D ^ q ≤ W) (hhi : (W : ℝ) ≤ B * D ^ q) (G : Dag W) (d : ℕ) (lvl : Fin W → ℕ)
    (hlvl : ∀ v, ∀ u ∈ G.pred v, lvl u < lvl v) (hd : ∀ v, lvl v ≤ d) :
    (∀ (pos : Fin W → P3) (tf : Fin W → ℝ) (out : Fin W), Separated P.a pos → ValidSched P τ G pos tf →
      (∀ u, Relation.ReflTransGen G.Edge u out) →
      P.a * (A ^ ((1 : ℝ) / 3) * D ^ (q / 3) - 3) ≤ 4 * P.c * tf out) ∧
    (∃ pos : Fin W → P3, Separated P.a pos ∧ ∃ tf : Fin W → ℝ, ValidSched P τ G pos tf ∧
      ∀ v, tf v ≤ ((d : ℝ) + 1) * (τ + Real.sqrt 3 * P.a * (B ^ ((1 : ℝ) / 3) * D ^ (q / 3) + 1) / P.c)) ∧
    (∀ (N : ℕ) (R : ReuseRun P W N), A * D ^ q ≤ (4 * P.c * R.T / P.a + 3) ^ 3 * (R.T / R.τ + 1)) := by
  have ha := P.ha
  have hc := P.hc
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
  refine ⟨?_, ?_, ?_⟩
  · intro pos tf out hsep hv hall
    have h1 := dag_lower P τ hτ G pos hsep tf hv out hall
    have h2 := pow13_lower A q D W hA hD hlo
    exact (mul_le_mul_of_nonneg_left (by linarith) ha.le).trans h1
  · obtain ⟨pos, hsep, tf, hv, hb⟩ := dag_upper P τ hτ G lvl hlvl
    refine ⟨pos, hsep, tf, hv, fun v => (hb v).trans ?_⟩
    have hup : (W : ℝ) ^ ((1 : ℝ) / 3) ≤ B ^ ((1 : ℝ) / 3) * D ^ (q / 3) := pow13_upper B q D W hD hW0 hhi
    have hdd : Real.sqrt 3 * P.a * ((W : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c ≤
        Real.sqrt 3 * P.a * (B ^ ((1 : ℝ) / 3) * D ^ (q / 3) + 1) / P.c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hc.le
    have hlv : ((lvl v : ℝ) + 1) ≤ (d : ℝ) + 1 := by
      have h : (lvl v : ℝ) ≤ d := by exact_mod_cast hd v
      linarith
    have hnn : 0 ≤ τ + Real.sqrt 3 * P.a * ((W : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c := by positivity
    exact mul_le_mul hlv (by linarith) hnn (by positivity)
  · intro N R
    exact hlo.trans (reuse_floor P R)

end GwPaper.Ph
