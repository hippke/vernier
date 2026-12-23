-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs
import GwExponent.Algebra.CircBDefs

/-!
# Near-threshold window: the degree window is automatic and the matched energy is `n^{o(1)}` (package `SpXParams`)

Source: SPINE2.md Prop 3.1 and Cor 3.2 (case `a = 1/2`: `h² = C² L`, `L = ln n`, `n = m³`, `N = m⁶`).
Window: `jhi = ⌊e² h²⌋ + ⌊L⌋`; `jlo` = any degree `≥ 8` with `λ_jlo ≥ L^{-3}` all of whose predecessors in `[8, jlo)`
have `λ_j < L^{-3}` (SPINE2's `j_lo = min{j ≥ 8 : λ_j ≥ L^{-3}}`). For every `C, B, c, ε > 0` and all large `m`:
(i) low tail: `winErr m h j0 ≤ c/8` whenever `λ_j < L^{-3}` on `[8, j0)` and `j0 ≤ jhi + 1`;
(ii) high tail: `∑_{jhi < j ≤ M} √(h^{2j}/j!) ≤ c/8` for every `M`;
(iii) matched energy: if `λ_jlo ≥ L^{-3}`, `8 ≤ jlo ≤ jhi`, then `24 ≤ jlo` and
     `∑_{jlo ≤ j ≤ jhi} d_j / τ_j ≤ n^ε` with `τ_j = tauJ c (jhi - jlo + 1) n^B h j d_j` (Spine's `tauJ`, `dSp`).
No degree hypothesis anywhere: (i) and (ii) feed SpXTails, (iii) is the loss of the spine argument (SPINE2: "no
`2^{O(j)}` factor; the loss at degree `j` is `(h^{2j}/j!)^{1/d_j}` and `h^{2j}/j! ≤ e^{h²}`").
(If no `j ∈ [8, jhi]` has `λ_j ≥ L^{-3}`, (i) with `j0 = jhi + 1` and (ii) cover every degree: SPINE2 Cor 3.2 (a).)

Proof plan (real asymptotics as in SpineParams / CircBParamsE).
1. `λ_j ≤ (e h²/j)^j / m⁶` (`Nat.factorial` lower bound `j! ≥ (j/e)^j`: `Real.exp_le`-free form via
   `Nat.factorial_mul_pow_le_factorial`-type lemmas or `j^j ≤ e^j j!` from `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`;
   any proof of `(j/e)^j ≤ j!` works, e.g. `Real.exp` series `j^j/j! ≤ e^j`).
2. (iii) lower bound on `jlo`: `x ↦ x ln(e C² L/x)` is increasing on `(0, C² L]`; with `β = β(C) > 0` such that
   `β ln(e C²/β) < 1`, every `j ≤ β L` has `λ_j < L^{-3}` for large `m` (`2L - 3 ln L > L`). Hence `jlo ≥ βL ≥ 24` and
   `d_j ≥ log₃(β L / 8) - 1 → ∞` on the window (`Nat.log` monotone, `Nat.lt_pow_succ_log_self`).
3. `1/τ_j ≤ max 1 ((8 W n^B h^j/(c √(j!)))^{2/d_j})`, `h^j/√(j!) ≤ e^{h²/2} = n^{C²/2}`, `W ≤ jhi + 1 ≤ e² C² L + L + 1`.
   So `1/τ_j ≤ (8 (jhi+1)/c)^{2/d_j} n^{(2B + C²)/d_j} ≤ n^{ε/2}` for large `m`; the sum has `≤ jhi + 1` terms with
   `d_j ≤ log₃ jhi`; `(jhi + 1) log₃(jhi) ≤ n^{ε/2}`.
4. (i): `∑_{j < 8} √(260 h^{2j}/(m j!)) ≤ 7 √260 (1 + h²)^{7/2}/√m → 0`; `∑_{8 ≤ j < j0} √(729 Cbox8 λ_j) ≤
   (jhi + 1) √(729 Cbox8) L^{-3/2} = O(L^{-1/2})`.
5. (ii): for `j > jhi ≥ e² h²`: `h^{2j}/j! ≤ (e h²/j)^j ≤ e^{-j}`, geometric tail `≤ e^{-L/2}/(1 - e^{-1/2})`.
-/

open Finset

namespace GwExponent.Algebra

/-- The near-threshold signal `h = C √(ln n)` (`n = m³`). -/
noncomputable def hHalf (C : ℝ) (m : ℕ) : ℝ := C * Real.sqrt (Real.log ((m : ℝ) ^ 3))

/-- Window top `⌊e² h²⌋ + ⌊L⌋`. -/
noncomputable def jHi (h : ℝ) (m : ℕ) : ℕ := ⌊Real.exp 2 * h ^ 2⌋₊ + ⌊Real.log ((m : ℝ) ^ 3)⌋₊

/-! ### Helper lemmas -/

open Filter Topology

/-- Eventual smallness of `L ^ k * exp (-(a * L))` for `a > 0`. -/
lemma spx_poly_exp_small (k : ℕ) {a : ℝ} (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → L ^ k * Real.exp (-(a * L)) < δ := by
  have h1 : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun L : ℝ => a * L) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_id
  have hak : 0 < a ^ k := pow_pos ha k
  obtain ⟨L0, hL0⟩ := eventually_atTop.1
    ((h1.comp h2).eventually (gt_mem_nhds (mul_pos hδ hak)))
  refine ⟨L0, fun L hL => ?_⟩
  have h := hL0 L hL
  simp only [Function.comp_apply, mul_pow] at h
  have key : a ^ k * (L ^ k * Real.exp (-(a * L))) < a ^ k * δ := by
    calc a ^ k * (L ^ k * Real.exp (-(a * L)))
        = a ^ k * L ^ k * Real.exp (-(a * L)) := by ring
      _ < δ * a ^ k := h
      _ = a ^ k * δ := by ring
  exact lt_of_mul_lt_mul_left key hak.le

/-- `x ^ n ≤ exp x * n!` for `x ≥ 0`. -/
lemma spx_pow_le_exp_fact {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Real.exp x * (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp x hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rwa [div_le_iff₀ hf] at h

/-- The facts about `m` in terms of `L = log (m^3)`: `m^3 = e^L`, `m = e^{L/3}`. -/
lemma spx_m_exp {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : Real.log ((m : ℝ) ^ 3) = L) :
    (m : ℝ) ^ 3 = Real.exp L ∧ (m : ℝ) = Real.exp (L / 3) := by
  subst hL
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨(Real.exp_log (pow_pos hm0 3)).symm, ?_⟩
  rw [Real.log_pow, show ((3 : ℕ) : ℝ) * Real.log (m : ℝ) / 3 = Real.log (m : ℝ) by push_cast; ring]
  exact (Real.exp_log hm0).symm

lemma spx_m6 {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : Real.log ((m : ℝ) ^ 3) = L) :
    (m : ℝ) ^ 6 = Real.exp (2 * L) := by
  obtain ⟨h1, -⟩ := spx_m_exp hm hL
  rw [show 2 * L = L + L by ring, Real.exp_add, ← h1]
  ring

lemma spx_hHalf_sq (C : ℝ) (m : ℕ) {L : ℝ} (hL : Real.log ((m : ℝ) ^ 3) = L) (hL0 : 0 ≤ L) :
    hHalf C m ^ 2 = C ^ 2 * L := by
  subst hL
  unfold hHalf
  rw [mul_pow, Real.sq_sqrt hL0]

lemma spx_lamJ_eq (C : ℝ) {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : Real.log ((m : ℝ) ^ 3) = L)
    (hL0 : 0 ≤ L) (j : ℕ) :
    lamJ m (hHalf C m) j = (C ^ 2 * L) ^ j / ((j.factorial : ℝ) * Real.exp (2 * L)) := by
  unfold lamJ
  rw [pow_mul, spx_hHalf_sq C m hL hL0, spx_m6 hm hL]

lemma spx_rpow_m3 {L : ℝ} (hL : 0 < L) : L ^ (-3 : ℝ) = 1 / L ^ 3 := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL.le, Real.rpow_natCast]
  ring

/-- Window bounds in terms of `L`. -/
lemma spx_jHi_facts (h : ℝ) (m : ℕ) {L : ℝ} (hL : Real.log ((m : ℝ) ^ 3) = L) (hh : 0 ≤ h)
    (hL0 : 0 ≤ L) :
    Real.exp 2 * h ^ 2 < (jHi h m : ℝ) + 1 ∧ L < (jHi h m : ℝ) + 1 ∧
      (jHi h m : ℝ) ≤ Real.exp 2 * h ^ 2 + L := by
  have ha : 0 ≤ Real.exp 2 * h ^ 2 := by positivity
  have f1 := Nat.lt_floor_add_one (Real.exp 2 * h ^ 2)
  have f2 := Nat.floor_le ha
  have f3 := Nat.lt_floor_add_one L
  have f4 := Nat.floor_le hL0
  have f5 : (0 : ℝ) ≤ (⌊L⌋₊ : ℝ) := Nat.cast_nonneg _
  have f6 : (0 : ℝ) ≤ (⌊Real.exp 2 * h ^ 2⌋₊ : ℝ) := Nat.cast_nonneg _
  subst hL
  unfold jHi
  push_cast
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Tail of the degree window in terms of `L` (part (ii)). -/
lemma spx_sqrt_tail_term (h : ℝ) (j : ℕ) (hj : 1 ≤ j) (hjh : Real.exp 2 * h ^ 2 ≤ j) :
    Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) ≤ (Real.exp (-(1 / 2))) ^ j := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = Real.exp 1 := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = Real.exp (-(1 / 2)) := ⟨_, rfl⟩
  rw [← hq_def]
  have hu : 0 < u := by rw [hu_def]; exact Real.exp_pos 1
  have hq : 0 ≤ q := by rw [hq_def]; exact (Real.exp_pos _).le
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hjj : (j : ℝ) ^ j ≤ u ^ j * (j.factorial : ℝ) := by
    have h1 := spx_pow_le_exp_fact hjpos.le j
    rw [hu_def, Real.exp_one_pow]
    exact h1
  have he2 : Real.exp 2 = u ^ 2 := by
    rw [hu_def, Real.exp_one_pow]
    norm_num
  have h2 : (Real.exp 2 * h ^ 2) ^ j ≤ (j : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hjh j
  have hkey : u ^ j * h ^ (2 * j) ≤ (j.factorial : ℝ) := by
    have h3 : u ^ j * (u ^ j * h ^ (2 * j)) ≤ u ^ j * (j.factorial : ℝ) := by
      calc u ^ j * (u ^ j * h ^ (2 * j)) = u ^ (2 * j) * h ^ (2 * j) := by ring
        _ = (u ^ 2 * h ^ 2) ^ j := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ = (Real.exp 2 * h ^ 2) ^ j := by rw [he2]
        _ ≤ (j : ℝ) ^ j := h2
        _ ≤ u ^ j * (j.factorial : ℝ) := hjj
    exact le_of_mul_le_mul_left h3 (pow_pos hu j)
  have hqu : q * q * u = 1 := by
    rw [hq_def, hu_def, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have hsq : h ^ (2 * j) / (j.factorial : ℝ) ≤ (q ^ j) ^ 2 := by
    rw [div_le_iff₀ hfac]
    have hqj : (q ^ j) ^ 2 * u ^ j = 1 := by
      calc (q ^ j) ^ 2 * u ^ j = (q * q * u) ^ j := by ring
        _ = 1 := by rw [hqu, one_pow]
    calc h ^ (2 * j) = (q ^ j) ^ 2 * (u ^ j * h ^ (2 * j)) := by
          rw [← mul_assoc, hqj, one_mul]
      _ ≤ (q ^ j) ^ 2 * (j.factorial : ℝ) := mul_le_mul_of_nonneg_left hkey (by positivity)
  exact Real.sqrt_le_iff.2 ⟨pow_nonneg hq j, hsq⟩

/-- Part (ii): the high tail. -/
lemma spx_part_ii {c : ℝ} (hc : 0 < c) :
    ∃ L2 : ℝ, ∀ (h L : ℝ) (J M : ℕ), 0 ≤ h → L2 ≤ L → L ≤ (J : ℝ) + 1 →
      Real.exp 2 * h ^ 2 < (J : ℝ) + 1 →
      ∑ j ∈ Ioc J M, Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) ≤ c / 8 := by
  obtain ⟨L2, hL2⟩ := spx_poly_exp_small 0 (by norm_num : (0 : ℝ) < 1 / 2)
    (div_pos hc (by norm_num : (0 : ℝ) < 24))
  refine ⟨L2, fun h L J M hh hL hLJ hJ => ?_⟩
  have hL2' : Real.exp (-(1 / 2 * L)) < c / 24 := by
    have := hL2 L hL
    rw [pow_zero, one_mul] at this
    exact this
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(1 / 2)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact (Real.exp_pos _).le
  have hqE : q * Real.exp (1 / 2) = 1 := by
    rw [hq, ← Real.exp_add]; norm_num
  have hE := Real.add_one_le_exp (1 / 2)
  have hq23 : q ≤ 2 / 3 := by nlinarith [mul_nonneg hq0 (sub_nonneg.2 hE)]
  have hq1 : q < 1 := by linarith
  have hterm : ∀ j ∈ Ioc J M, Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) ≤ q ^ j := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hj1 : J + 1 ≤ j := hj.1
    have hjR : (J : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj1
    have hjh : Real.exp 2 * h ^ 2 ≤ (j : ℝ) := by linarith
    rw [hq]
    exact spx_sqrt_tail_term h j (by omega) hjh
  have hIoc : Ioc J M = Ico (J + 1) (M + 1) := (Finset.Ico_add_one_add_one_eq_Ioc J M).symm
  have hgeo := geom_sum_Ico_le_of_lt_one (x := q) (m := J + 1) (n := M + 1) hq0 hq1
  have hqJ : q ^ (J + 1) ≤ Real.exp (-(1 / 2 * L)) := by
    rw [hq, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    push_cast
    linarith
  have hq3 : q ^ (J + 1) / (1 - q) ≤ 3 * q ^ (J + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg hq0 (J + 1)) (sub_nonneg.2 hq23)]
  calc ∑ j ∈ Ioc J M, Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ))
      ≤ ∑ j ∈ Ioc J M, q ^ j := Finset.sum_le_sum hterm
    _ = ∑ i ∈ Ico (J + 1) (M + 1), q ^ i := by rw [hIoc]
    _ ≤ q ^ (J + 1) / (1 - q) := hgeo
    _ ≤ 3 * q ^ (J + 1) := hq3
    _ ≤ 3 * Real.exp (-(1 / 2 * L)) := by linarith [hqJ]
    _ ≤ c / 8 := by linarith [hL2']

/-- `1 / min 1 (z^p) ≤ 1 + (z⁻¹)^p`. -/
lemma spx_inv_min {z p : ℝ} (hz : 0 < z) (hp : 0 ≤ p) :
    1 / min 1 (z ^ p) ≤ 1 + (z⁻¹) ^ p := by
  have hzinv : 0 ≤ (z⁻¹) ^ p := Real.rpow_nonneg (inv_nonneg.2 hz.le) p
  rcases le_total 1 (z ^ p) with h | h
  · rw [min_eq_left h, div_one]
    linarith
  · rw [min_eq_right h, one_div, ← Real.inv_rpow hz.le]
    linarith

/-- One term of the part (iii) sum, abstractly: `d / τ ≤ d (1 + E)`. -/
lemma spx_tauJ_le {c W N h Y E : ℝ} (j d : ℕ) (hc : 0 < c) (hW : 0 < W) (hN : 0 < N)
    (hh : 0 < h) (hd : 1 ≤ d) (hY : 0 < Y) (hE : 0 < E)
    (hYle : 8 * W * N * h ^ j / (c * Real.sqrt (j.factorial : ℝ)) ≤ Y)
    (hlog : (2 / (d : ℝ)) * Real.log Y ≤ Real.log E) :
    (d : ℝ) / tauJ c W N h j d ≤ (d : ℝ) * (1 + E) := by
  unfold tauJ
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hsq : 0 < Real.sqrt (j.factorial : ℝ) := Real.sqrt_pos.2 hfac
  have hz : 0 < c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j) :=
    div_pos (mul_pos hc hsq) (mul_pos (mul_pos (mul_pos (by norm_num) hW) hN) (pow_pos hh j))
  have hp : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
  have hinv := spx_inv_min hz hp
  have hXY : (c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j))⁻¹ ≤ Y := by
    rw [inv_div]; exact hYle
  have hpowle : (c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j)) ⁻¹ ^ (2 / (d : ℝ)) ≤ E := by
    have h1 := Real.rpow_le_rpow (inv_nonneg.2 hz.le) hXY hp
    rw [Real.rpow_def_of_pos hY] at h1
    calc _ ≤ Real.exp (Real.log Y * (2 / (d : ℝ))) := h1
      _ ≤ Real.exp (Real.log E) := Real.exp_le_exp.2 (by linarith [hlog])
      _ = E := Real.exp_log hE
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [div_eq_mul_one_div]
  calc (d : ℝ) * (1 / min 1 ((c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j)) ^ (2 / (d : ℝ))))
      ≤ (d : ℝ) * (1 + ((c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j)) ⁻¹) ^ (2 / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv hd0
    _ ≤ (d : ℝ) * (1 + E) := mul_le_mul_of_nonneg_left (by linarith) hd0

/-- `lam_j L^3 < 1` for `j ≤ β L` (part (iii), the low degrees are below the threshold). -/
lemma spx_lam_small {C β L : ℝ} (hC : 0 < C) (hβ : 0 < β) (hβC : β ≤ C ^ 2)
    (hκ : β * (2 + Real.log (C ^ 2 / β)) ≤ 1 / 2) (hL5 : 5 ≤ L) {j : ℕ} (hj1 : 1 ≤ j)
    (hjβ : (j : ℝ) ≤ β * L) :
    (C ^ 2 * L) ^ j / ((j.factorial : ℝ) * Real.exp (2 * L)) < 1 / L ^ 3 := by
  have hL0 : 0 < L := by linarith
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hC2L : 0 < C ^ 2 * L := mul_pos (pow_pos hC 2) hL0
  have ht1 : 1 ≤ C ^ 2 / β := by rw [le_div_iff₀ hβ]; linarith
  have ht0 : 0 < C ^ 2 / β := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp 1 * (C ^ 2 * L) := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; exact mul_pos (Real.exp_pos 1) hC2L
  have hJA : β * L ≤ A := by
    have h1 : β * L ≤ C ^ 2 * L := mul_le_mul_of_nonneg_right hβC hL0.le
    have h2 : C ^ 2 * L ≤ Real.exp 1 * (C ^ 2 * L) :=
      le_mul_of_one_le_left hC2L.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rw [hA]; linarith
  have hlogAJ : Real.log (A / (β * L)) = 1 + Real.log (C ^ 2 / β) := by
    have e1 : A / (β * L) = Real.exp 1 * (C ^ 2 / β) := by
      rw [hA]; field_simp
    rw [e1, Real.log_mul (Real.exp_pos 1).ne' ht0.ne', Real.log_exp]
  have hlog_nonneg : 0 ≤ Real.log (A / (β * L)) := by
    rw [hlogAJ]; linarith [Real.log_nonneg ht1]
  have hβL : 0 < β * L := mul_pos hβ hL0
  have hstep : (j : ℝ) * Real.log (A / j) ≤ β * L * (2 + Real.log (C ^ 2 / β)) := by
    have hsplit : Real.log (A / j) = Real.log (A / (β * L)) + Real.log (β * L / j) := by
      have e2 : A / (j : ℝ) = A / (β * L) * (β * L / j) := by
        field_simp
      rw [e2, Real.log_mul (div_pos hApos hβL).ne' (div_pos hβL hjpos).ne']
    have hlogJ : Real.log (β * L / j) ≤ β * L / j - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hβL hjpos)
    have hA_ge : (j : ℝ) * Real.log (β * L / j) ≤ β * L - j := by
      have e3 : (j : ℝ) * (β * L / j - 1) = β * L - j := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hlogJ hjpos.le]
    have hmono : (j : ℝ) * Real.log (A / (β * L)) ≤ β * L * Real.log (A / (β * L)) :=
      mul_le_mul_of_nonneg_right hjβ hlog_nonneg
    rw [hlogAJ] at hmono
    rw [hsplit, hlogAJ, mul_add]
    nlinarith
  have hpow : (A / j) ^ j ≤ Real.exp (L / 2) := by
    have hAj : 0 < A / (j : ℝ) := div_pos hApos hjpos
    have hκL : β * L * (2 + Real.log (C ^ 2 / β)) ≤ L / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hκ hL0.le]
    rw [← Real.exp_log hAj, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    linarith [hstep]
  have hC_le : (C ^ 2 * L) ^ j ≤ (A / j) ^ j * (j.factorial : ℝ) := by
    have h1 : (C ^ 2 * L) ^ j = (C ^ 2 * L / j) ^ j * (j : ℝ) ^ j := by
      rw [← mul_pow, div_mul_cancel₀ _ hjpos.ne']
    have h2 : (j : ℝ) ^ j ≤ Real.exp j * (j.factorial : ℝ) :=
      spx_pow_le_exp_fact (Nat.cast_nonneg j) j
    have h4 : (A / j) ^ j = Real.exp j * (C ^ 2 * L / j) ^ j := by
      rw [hA, mul_div_assoc, mul_pow, Real.exp_one_pow]
    calc (C ^ 2 * L) ^ j = (C ^ 2 * L / j) ^ j * (j : ℝ) ^ j := h1
      _ ≤ (C ^ 2 * L / j) ^ j * (Real.exp j * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (A / j) ^ j * (j.factorial : ℝ) := by rw [h4]; ring
  have hexp3 : L ^ 3 < Real.exp (3 * L / 2) := by
    have h4 := Real.pow_div_factorial_le_exp (x := 3 * L / 2) (by linarith) 4
    have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf4] at h4
    nlinarith [mul_pos (pow_pos hL0 3) (show (0 : ℝ) < 81 * L - 384 by linarith)]
  have hsplit2 : Real.exp (2 * L) = Real.exp (L / 2) * Real.exp (3 * L / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmain : (C ^ 2 * L) ^ j * L ^ 3 < (j.factorial : ℝ) * Real.exp (2 * L) := by
    calc (C ^ 2 * L) ^ j * L ^ 3 ≤ (A / j) ^ j * (j.factorial : ℝ) * L ^ 3 :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ ≤ Real.exp (L / 2) * (j.factorial : ℝ) * L ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hfac.le) (by positivity)
      _ < (j.factorial : ℝ) * Real.exp (2 * L) := by
          rw [hsplit2]
          have hp := mul_lt_mul_of_pos_left hexp3 (mul_pos (Real.exp_pos (L / 2)) hfac)
          nlinarith [hp]
  rw [div_lt_div_iff₀ (by positivity) (pow_pos hL0 3)]
  linarith [hmain]

/-- The threshold degree `β` of part (iii): `β (2 + log (C²/β)) ≤ 1/2`, `β ≤ C²`. -/
lemma spx_beta {C : ℝ} (hC : 0 < C) :
    ∃ β : ℝ, 0 < β ∧ β ≤ C ^ 2 ∧ β * (2 + Real.log (C ^ 2 / β)) ≤ 1 / 2 := by
  have hC2 : 0 < C ^ 2 := pow_pos hC 2
  have h64 : 0 < 1 / (64 * C ^ 2) := by positivity
  refine ⟨min (C ^ 2) (1 / (64 * C ^ 2)), lt_min hC2 h64, min_le_left _ _, ?_⟩
  have hβpos : 0 < min (C ^ 2) (1 / (64 * C ^ 2)) := lt_min hC2 h64
  have hβ64 : min (C ^ 2) (1 / (64 * C ^ 2)) ≤ 1 / (64 * C ^ 2) := min_le_right _ _
  have hβC : min (C ^ 2) (1 / (64 * C ^ 2)) ≤ C ^ 2 := min_le_left _ _
  generalize hβdef : min (C ^ 2) (1 / (64 * C ^ 2)) = β at hβpos hβ64 hβC ⊢
  have hβC2 : β * C ^ 2 ≤ 1 / 64 := by
    calc β * C ^ 2 ≤ 1 / (64 * C ^ 2) * C ^ 2 := mul_le_mul_of_nonneg_right hβ64 hC2.le
      _ = 1 / 64 := by field_simp
  have ht1 : 1 ≤ C ^ 2 / β := by rw [le_div_iff₀ hβpos]; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = C ^ 2 / β := ⟨_, rfl⟩
  rw [← ht] at ht1 ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt t := ⟨_, rfl⟩
  have hr2 : r ^ 2 = t := by rw [hr]; exact Real.sq_sqrt (by linarith)
  have hr1 : 1 ≤ r := by
    rw [hr]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht1
  have hlog : Real.log t ≤ 2 * r := by
    have h := Real.log_le_rpow_div (x := t) (ε := 1 / 2) (by linarith) (by norm_num)
    rw [← Real.sqrt_eq_rpow, ← hr] at h
    have e : r / (1 / 2) = 2 * r := by ring
    rw [e] at h
    exact h
  have hβr : β * r ≤ 1 / 8 := by
    have hsq : (β * r) ^ 2 ≤ (1 / 8) ^ 2 := by
      calc (β * r) ^ 2 = β ^ 2 * t := by rw [mul_pow, hr2]
        _ = β * (β * (C ^ 2 / β)) := by rw [← ht]; ring
        _ = β * C ^ 2 := by field_simp
        _ ≤ 1 / 64 := hβC2
        _ = (1 / 8) ^ 2 := by norm_num
    nlinarith [mul_pos hβpos (by linarith : (0 : ℝ) < r)]
  have hbr : β ≤ β * r := le_mul_of_one_le_right hβpos.le hr1
  nlinarith [mul_le_mul_of_nonneg_left hlog hβpos.le]

/-- Part (i): the low tail (window error). -/
lemma spx_part_i {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ L1 : ℝ, ∀ m : ℕ, 1 ≤ m → L1 ≤ Real.log ((m : ℝ) ^ 3) → ∀ j0 : ℕ,
      (∀ j ∈ Ico 8 j0, lamJ m (hHalf C m) j < Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ)) →
      j0 ≤ jHi (hHalf C m) m + 1 → winErr m (hHalf C m) j0 ≤ c / 8 := by
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = Real.exp 2 * C ^ 2 + 2 := ⟨_, rfl⟩
  have hK1pos : 0 < K1 := by rw [hK1]; positivity
  have hc112 : (0 : ℝ) < (c / 112) ^ 2 / (260 * (1 + C ^ 2) ^ 7) :=
    div_pos (pow_pos (div_pos hc (by norm_num)) 2) (by positivity)
  obtain ⟨L1a, hL1a⟩ := spx_poly_exp_small 7 (by norm_num : (0 : ℝ) < 1 / 3) hc112
  refine ⟨max (max 1 L1a) (256 * K1 ^ 2 * (729 * (Cbox8 : ℝ)) / c ^ 2), fun m hm hLm j0 hlam hj0 => ?_⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, Real.log ((m : ℝ) ^ 3) = L := ⟨_, rfl⟩
  rw [hLdef] at hLm hlam
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left 1 L1a) (le_max_left _ _)) hLm
  have hLa : L1a ≤ L := le_trans (le_trans (le_max_right 1 L1a) (le_max_left _ _)) hLm
  have hLb : 256 * K1 ^ 2 * (729 * (Cbox8 : ℝ)) / c ^ 2 ≤ L := le_trans (le_max_right _ _) hLm
  have hL0 : 0 ≤ L := by linarith
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmexp : (m : ℝ) = Real.exp (L / 3) := (spx_m_exp hm hLdef).2
  have hinv : (1 : ℝ) / m = Real.exp (-(L / 3)) := by
    rw [hmexp, Real.exp_neg, one_div]
  have hh2 : hHalf C m ^ 2 = C ^ 2 * L := spx_hHalf_sq C m hLdef hL0
  have hhnn : 0 ≤ hHalf C m := by
    unfold hHalf; exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hK : (1 + C ^ 2) ^ 7 ≠ 0 := by positivity
  have hpow7 : ∀ j : ℕ, j ≤ 7 → hHalf C m ^ (2 * j) ≤ (1 + C ^ 2) ^ 7 * L ^ 7 := by
    intro j hj
    have hC2L : 0 ≤ C ^ 2 * L := mul_nonneg (sq_nonneg C) hL0
    rw [pow_mul, hh2]
    calc (C ^ 2 * L) ^ j ≤ (1 + C ^ 2 * L) ^ j := pow_le_pow_left₀ hC2L (by linarith) j
      _ ≤ (1 + C ^ 2 * L) ^ 7 := pow_le_pow_right₀ (by linarith) hj
      _ ≤ ((1 + C ^ 2) * L) ^ 7 := pow_le_pow_left₀ (by linarith) (by nlinarith) 7
      _ = (1 + C ^ 2) ^ 7 * L ^ 7 := mul_pow _ _ _
  have hLpos : 0 < L := by linarith
  have hterm1 : ∀ j ∈ Ico 1 (min 8 j0),
      Real.sqrt (260 * hHalf C m ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) ≤ c / 112 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj7 : j ≤ 7 := by have := min_le_left 8 j0; omega
    have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos j)
    have hmj : (m : ℝ) ≤ (m : ℝ) * (j.factorial : ℝ) := le_mul_of_one_le_right hm0.le hfac1
    have h1 : hHalf C m ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))
        ≤ hHalf C m ^ (2 * j) * Real.exp (-(L / 3)) := by
      rw [← hinv, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left (pow_nonneg hhnn _) hm0 hmj
    have h2 : hHalf C m ^ (2 * j) * Real.exp (-(L / 3))
        ≤ (1 + C ^ 2) ^ 7 * L ^ 7 * Real.exp (-(L / 3)) :=
      mul_le_mul_of_nonneg_right (hpow7 j hj7) (Real.exp_pos _).le
    have h3 : (1 + C ^ 2) ^ 7 * L ^ 7 * Real.exp (-(L / 3))
        = (1 + C ^ 2) ^ 7 * (L ^ 7 * Real.exp (-(1 / 3 * L))) := by
      rw [show -(L / 3) = -(1 / 3 * L) by ring]; ring
    have h4 : (1 + C ^ 2) ^ 7 * (L ^ 7 * Real.exp (-(1 / 3 * L)))
        ≤ (1 + C ^ 2) ^ 7 * ((c / 112) ^ 2 / (260 * (1 + C ^ 2) ^ 7)) :=
      mul_le_mul_of_nonneg_left (hL1a L hLa).le (by positivity)
    have h5 : (1 + C ^ 2) ^ 7 * ((c / 112) ^ 2 / (260 * (1 + C ^ 2) ^ 7))
        = (c / 112) ^ 2 / 260 := by
      field_simp
    have hX : 260 * (hHalf C m ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) ≤ (c / 112) ^ 2 := by
      linarith
    rw [mul_div_assoc]
    exact Real.sqrt_le_iff.2 ⟨(div_pos hc (by norm_num)).le, hX⟩
  have hsum1 : ∑ j ∈ Ico 1 (min 8 j0),
      Real.sqrt (260 * hHalf C m ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) ≤ c / 16 := by
    calc ∑ j ∈ Ico 1 (min 8 j0), Real.sqrt (260 * hHalf C m ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
        ≤ ∑ j ∈ Ico 1 (min 8 j0), c / 112 := Finset.sum_le_sum hterm1
      _ = ((min 8 j0 - 1 : ℕ) : ℝ) * (c / 112) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ 7 * (c / 112) := by
          have hcard : ((min 8 j0 - 1 : ℕ) : ℝ) ≤ 7 := by
            have : min 8 j0 - 1 ≤ 7 := by omega
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard (div_pos hc (by norm_num)).le
      _ = c / 16 := by ring
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (729 * (Cbox8 : ℝ) / L ^ 3) := ⟨_, rfl⟩
  have hterm2 : ∀ j ∈ Ico 8 j0,
      Real.sqrt (729 * (Cbox8 : ℝ) * hHalf C m ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ))) ≤ s := by
    intro j hj
    have hlamj := hlam j hj
    rw [spx_rpow_m3 hLpos] at hlamj
    have heq : 729 * (Cbox8 : ℝ) * hHalf C m ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ))
        = (729 * (Cbox8 : ℝ)) * lamJ m (hHalf C m) j := by
      unfold lamJ; ring
    rw [hs, heq]
    apply Real.sqrt_le_sqrt
    calc (729 * (Cbox8 : ℝ)) * lamJ m (hHalf C m) j ≤ (729 * (Cbox8 : ℝ)) * (1 / L ^ 3) :=
          mul_le_mul_of_nonneg_left hlamj.le (by positivity)
      _ = 729 * (Cbox8 : ℝ) / L ^ 3 := by ring
  have hJL : (jHi (hHalf C m) m : ℝ) + 1 ≤ K1 * L := by
    obtain ⟨-, -, hJf3⟩ := spx_jHi_facts (hHalf C m) m hLdef hhnn hL0
    rw [hh2] at hJf3
    rw [hK1]
    linarith
  have hcard : ((j0 - 8 : ℕ) : ℝ) ≤ K1 * L := by
    have h1 : j0 - 8 ≤ jHi (hHalf C m) m + 1 := by omega
    have h2 : ((j0 - 8 : ℕ) : ℝ) ≤ (jHi (hHalf C m) m : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hsum2 : ∑ j ∈ Ico 8 j0,
      Real.sqrt (729 * (Cbox8 : ℝ) * hHalf C m ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ)))
        ≤ K1 * L * s := by
    calc ∑ j ∈ Ico 8 j0,
          Real.sqrt (729 * (Cbox8 : ℝ) * hHalf C m ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ)))
        ≤ ∑ j ∈ Ico 8 j0, s := Finset.sum_le_sum hterm2
      _ = ((j0 - 8 : ℕ) : ℝ) * s := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ K1 * L * s := mul_le_mul_of_nonneg_right hcard (by rw [hs]; exact Real.sqrt_nonneg _)
  have hKs : K1 * L * s ≤ c / 16 := by
    have hs2 : s ^ 2 = 729 * (Cbox8 : ℝ) / L ^ 3 := by
      rw [hs]; exact Real.sq_sqrt (by positivity)
    have hLb' : 256 * K1 ^ 2 * (729 * (Cbox8 : ℝ)) ≤ L * c ^ 2 :=
      (div_le_iff₀ (pow_pos hc 2)).1 hLb
    have hnn : 0 ≤ K1 * L * s := by
      rw [hs]; exact mul_nonneg (mul_nonneg hK1pos.le hL0) (Real.sqrt_nonneg _)
    have hsq : (K1 * L * s) ^ 2 ≤ (c / 16) ^ 2 := by
      have e : (K1 * L * s) ^ 2 = K1 ^ 2 * L ^ 2 * s ^ 2 := by ring
      rw [e, hs2]
      have e2 : K1 ^ 2 * L ^ 2 * (729 * (Cbox8 : ℝ) / L ^ 3)
          = K1 ^ 2 * (729 * (Cbox8 : ℝ)) / L := by
        field_simp
      rw [e2, div_le_iff₀ hLpos]
      nlinarith [hLb']
    nlinarith [hsq, hnn]
  unfold winErr
  linarith [hsum1, hsum2, hKs]

/-- Part (iii): the matched energy and the degree bound. -/
lemma spx_part_iii {C B c ε : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ L3 : ℝ, ∀ m : ℕ, 1 ≤ m → L3 ≤ Real.log ((m : ℝ) ^ 3) → ∀ jlo : ℕ, 8 ≤ jlo →
      jlo ≤ jHi (hHalf C m) m →
      Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ) ≤ lamJ m (hHalf C m) jlo →
      24 ≤ jlo ∧
      ∑ j ∈ Icc jlo (jHi (hHalf C m) m), (dSp j : ℝ) /
          tauJ c ((jHi (hHalf C m) m : ℝ) - jlo + 1) (((m : ℝ) ^ 3) ^ B) (hHalf C m) j (dSp j)
        ≤ ((m : ℝ) ^ 3) ^ ε := by
  obtain ⟨β, hβ, hβC, hκ⟩ := spx_beta hC
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = Real.exp 2 * C ^ 2 + 2 := ⟨_, rfl⟩
  have hK1pos : 0 < K1 := by rw [hK1]; positivity
  have hK1ne : K1 ≠ 0 := hK1pos.ne'
  have hK1sq : 0 < 2 * K1 ^ 2 := by have := pow_pos hK1pos 2; linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = B + C ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨κ1, hκ1⟩ : ∃ κ1 : ℝ, κ1 = 1 + κ := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = |Real.log (8 / c)| + |Real.log K1| := ⟨_, rfl⟩
  have hA1nn : 0 ≤ A1 := by rw [hA1]; positivity
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℕ, d0 = ⌈8 * κ1 / ε⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨J0, hJ0⟩ : ∃ J0 : ℕ, J0 = 8 * 3 ^ d0 := ⟨_, rfl⟩
  have hd0pos : 1 ≤ d0 := by omega
  have hd0R : (d0 : ℝ) = (⌈8 * κ1 / ε⌉₊ : ℝ) + 1 := by rw [hd0]; push_cast; ring
  have hd0κ : 8 * κ1 / ε ≤ (d0 : ℝ) := by
    rw [hd0R]; linarith [Nat.le_ceil (8 * κ1 / ε)]
  obtain ⟨L3e, hL3e⟩ := spx_poly_exp_small 2 (half_pos hε) (div_pos one_pos hK1sq)
  refine ⟨max (max (max 5 ((J0 : ℝ) / β)) (8 * A1 / ε)) L3e,
    fun m hm hLm jlo hjlo8 hjlohi hlam => ?_⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, Real.log ((m : ℝ) ^ 3) = L := ⟨_, rfl⟩
  rw [hLdef] at hLm hlam
  have hL5 : 5 ≤ L :=
    le_trans (le_trans (le_trans (le_max_left 5 _) (le_max_left _ _)) (le_max_left _ _)) hLm
  have hLJ : (J0 : ℝ) / β ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hLm
  have hLA : 8 * A1 / ε ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLm
  have hLe : L3e ≤ L := le_trans (le_max_right _ _) hLm
  have hLpos : 0 < L := by linarith
  have hLnn : 0 ≤ L := hLpos.le
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hhnn : 0 ≤ hHalf C m := by unfold hHalf; exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hhpos : 0 < hHalf C m := by
    unfold hHalf; exact mul_pos hC (Real.sqrt_pos.2 (by rw [hLdef]; exact hLpos))
  have hh2 : hHalf C m ^ 2 = C ^ 2 * L := spx_hHalf_sq C m hLdef hLnn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m : ℝ) ^ 3) ^ B := ⟨_, rfl⟩
  have hNexp : N = Real.exp (B * L) := by
    rw [hN, Real.rpow_def_of_pos (pow_pos hm0 3), hLdef, mul_comm]
  have hNpos : 0 < N := by rw [hNexp]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ε * L / 2) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE1 : 1 ≤ E := by
    rw [hE]; exact Real.one_le_exp (by have := mul_nonneg hε.le hLnn; linarith)
  have hεE : ((m : ℝ) ^ 3) ^ ε = E * E := by
    rw [hE, Real.rpow_def_of_pos (pow_pos hm0 3), hLdef, ← Real.exp_add]
    congr 1; ring
  obtain ⟨hJf1, -, hJf3⟩ := spx_jHi_facts (hHalf C m) m hLdef hhnn hLnn
  rw [hh2] at hJf3
  have hJK : (jHi (hHalf C m) m : ℝ) + 1 ≤ K1 * L := by rw [hK1]; linarith
  have hJKL : (jHi (hHalf C m) m : ℝ) ≤ K1 * L := by linarith
  have h2K : 2 * K1 ^ 2 * L ^ 2 < E := by
    have hL3e' := hL3e L hLe
    have hprod : Real.exp (-(ε / 2 * L)) * E = 1 := by
      rw [hE, ← Real.exp_add, show -(ε / 2 * L) + ε * L / 2 = 0 by ring, Real.exp_zero]
    have h1 : L ^ 2 * Real.exp (-(ε / 2 * L)) * E < 1 / (2 * K1 ^ 2) * E :=
      mul_lt_mul_of_pos_right hL3e' hEpos
    have h2 : L ^ 2 * Real.exp (-(ε / 2 * L)) * E = L ^ 2 := by
      rw [mul_assoc, hprod, mul_one]
    rw [h2] at h1
    have h3 : 2 * K1 ^ 2 * (1 / (2 * K1 ^ 2) * E) = E := by
      field_simp
    have h4 : 2 * K1 ^ 2 * L ^ 2 < 2 * K1 ^ 2 * (1 / (2 * K1 ^ 2) * E) :=
      mul_lt_mul_of_pos_left h1 hK1sq
    linarith
  -- the lower end of the window
  have hjβ : β * L < jlo := by
    by_contra hcon
    have hcon' : (jlo : ℝ) ≤ β * L := not_lt.mp hcon
    have hlt := spx_lam_small hC hβ hβC hκ hL5 (by omega : 1 ≤ jlo) hcon'
    rw [spx_rpow_m3 hLpos, spx_lamJ_eq C hm hLdef hLnn] at hlam
    linarith
  have hJ24 : J0 ≤ jlo := by
    have h1 : (J0 : ℝ) ≤ β * L := by
      have := (div_le_iff₀ hβ).1 hLJ
      linarith [mul_comm L β]
    have h2 : (J0 : ℝ) < jlo := lt_of_le_of_lt h1 hjβ
    have h3 : J0 < jlo := by exact_mod_cast h2
    omega
  have h3d0 : 3 ≤ 3 ^ d0 := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ d0 := Nat.pow_le_pow_right (by norm_num) hd0pos
  have hJ0_24 : 24 ≤ J0 := by
    rw [hJ0]
    calc 24 = 8 * 3 := by norm_num
      _ ≤ 8 * 3 ^ d0 := Nat.mul_le_mul_left 8 h3d0
  refine ⟨by omega, ?_⟩
  -- every degree in the window has the chain depth `d_j ≥ d0`
  have hdsj : ∀ j, J0 ≤ j → d0 ≤ dSp j := by
    intro j hj
    unfold dSp
    apply Nat.le_log_of_pow_le (by norm_num)
    rw [Nat.le_div_iff_mul_le (by norm_num), Nat.mul_comm, ← hJ0]
    exact hj
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (jHi (hHalf C m) m : ℝ) - jlo + 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 8 / c * W * Real.exp (κ * L) := ⟨_, rfl⟩
  have hWpos : 0 < W := by
    rw [hW]
    have : (jlo : ℝ) ≤ (jHi (hHalf C m) m : ℝ) := by exact_mod_cast hjlohi
    linarith
  have hW1 : 1 ≤ W := by
    rw [hW]
    have : (jlo : ℝ) ≤ (jHi (hHalf C m) m : ℝ) := by exact_mod_cast hjlohi
    linarith
  have hWK : W ≤ K1 * L := by
    rw [hW]
    have : (0 : ℝ) ≤ jlo := Nat.cast_nonneg _
    linarith
  have hYpos : 0 < Y := by
    rw [hY]; exact mul_pos (mul_pos (div_pos (by norm_num) hc) hWpos) (Real.exp_pos _)
  have hterm : ∀ j ∈ Icc jlo (jHi (hHalf C m) m),
      (dSp j : ℝ) / tauJ c ((jHi (hHalf C m) m : ℝ) - jlo + 1) (((m : ℝ) ^ 3) ^ B)
          (hHalf C m) j (dSp j)
        ≤ K1 * L * (1 + E) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [← hW, ← hN]
    have hd1 : 1 ≤ dSp j := le_trans hd0pos (hdsj j (le_trans hJ24 hj.1))
    have hdR : (1 : ℝ) ≤ (dSp j : ℝ) := by exact_mod_cast hd1
    have hdpos : (0 : ℝ) < dSp j := by linarith
    have hdj : (dSp j : ℝ) ≤ K1 * L := by
      have h1 : dSp j ≤ j := by
        unfold dSp; exact le_trans (Nat.log_le_self 3 (j / 8)) (Nat.div_le_self j 8)
      have h2 : (j : ℝ) ≤ (jHi (hHalf C m) m : ℝ) := by exact_mod_cast hj.2
      have h3 : (dSp j : ℝ) ≤ j := by exact_mod_cast h1
      linarith
    have hdκ : 8 * κ1 ≤ (dSp j : ℝ) * ε := by
      have h1 : 8 * κ1 / ε ≤ (dSp j : ℝ) := le_trans hd0κ (by exact_mod_cast (hdsj j (le_trans hJ24 hj.1)))
      exact (div_le_iff₀ hε).1 h1
    have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hsq_h : Real.sqrt (hHalf C m ^ (2 * j) / (j.factorial : ℝ))
        ≤ Real.exp (C ^ 2 * L / 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      have e1 : (Real.exp (C ^ 2 * L / 2)) ^ 2 = Real.exp (C ^ 2 * L) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [e1]
      have e3 := spx_pow_le_exp_fact (sq_nonneg (hHalf C m)) j
      rw [← pow_mul, hh2] at e3
      exact (div_le_iff₀ hfac).2 e3
    have hratio : hHalf C m ^ j / Real.sqrt (j.factorial : ℝ)
        = Real.sqrt (hHalf C m ^ (2 * j) / (j.factorial : ℝ)) := by
      rw [Real.sqrt_div (pow_nonneg hhnn (2 * j)), pow_mul' (hHalf C m) 2 j,
        Real.sqrt_sq (pow_nonneg hhnn j)]
    have hnn8 : 0 ≤ 8 * W * N / c :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hNpos.le) hc.le
    have hYle : 8 * W * N * hHalf C m ^ j / (c * Real.sqrt (j.factorial : ℝ)) ≤ Y := by
      have e : 8 * W * N * hHalf C m ^ j / (c * Real.sqrt (j.factorial : ℝ))
          = (8 * W * N / c) * (hHalf C m ^ j / Real.sqrt (j.factorial : ℝ)) := by ring
      rw [e, hratio, hY]
      calc 8 * W * N / c * Real.sqrt (hHalf C m ^ (2 * j) / (j.factorial : ℝ))
          ≤ 8 * W * N / c * Real.exp (C ^ 2 * L / 2) := mul_le_mul_of_nonneg_left hsq_h hnn8
        _ = 8 / c * W * Real.exp (κ * L) := by
          rw [hNexp, show κ * L = B * L + C ^ 2 * L / 2 by rw [hκdef]; ring, Real.exp_add]
          ring
    have hlogY : Real.log Y ≤ A1 + κ1 * L := by
      rw [hY, Real.log_mul (mul_ne_zero (div_pos (by norm_num) hc).ne' hWpos.ne')
        (Real.exp_pos _).ne', Real.log_mul (div_pos (by norm_num) hc).ne' hWpos.ne', Real.log_exp]
      have h1 : Real.log W ≤ Real.log (K1 * L) := Real.log_le_log hWpos hWK
      rw [Real.log_mul hK1pos.ne' hLpos.ne'] at h1
      have h2 := Real.log_le_self hLnn
      have ha : Real.log (8 / c) ≤ |Real.log (8 / c)| := le_abs_self _
      have hb : Real.log K1 ≤ |Real.log K1| := le_abs_self _
      rw [hA1, hκ1]
      linarith
    have hlog : (2 / (dSp j : ℝ)) * Real.log Y ≤ Real.log E := by
      rw [hE, Real.log_exp]
      have step1 : (2 / (dSp j : ℝ)) * Real.log Y ≤ (2 / (dSp j : ℝ)) * (A1 + κ1 * L) :=
        mul_le_mul_of_nonneg_left hlogY (by positivity)
      have step3 : 2 * A1 / (dSp j : ℝ) ≤ 2 * A1 := div_le_self (by linarith) hdR
      have step4 : 2 * κ1 * L / (dSp j : ℝ) ≤ ε * L / 4 := by
        rw [div_le_iff₀ hdpos]
        nlinarith [mul_le_mul_of_nonneg_right hdκ hLnn]
      have step5 : 2 * A1 ≤ ε * L / 4 := by
        have := (div_le_iff₀ hε).1 hLA
        linarith
      have e6 : (2 / (dSp j : ℝ)) * (A1 + κ1 * L)
          = 2 * A1 / (dSp j : ℝ) + 2 * κ1 * L / (dSp j : ℝ) := by ring
      linarith [step1, step3, step4, step5, e6]
    have hbound := spx_tauJ_le (c := c) (W := W) (N := N) (h := hHalf C m) (Y := Y) (E := E)
      j (dSp j) hc hWpos hNpos hhpos hd1 hYpos hEpos hYle hlog
    calc (dSp j : ℝ) / tauJ c W N (hHalf C m) j (dSp j) ≤ (dSp j : ℝ) * (1 + E) := hbound
      _ ≤ K1 * L * (1 + E) := mul_le_mul_of_nonneg_right hdj (by linarith)
  have hcardR : ((Icc jlo (jHi (hHalf C m) m)).card : ℝ) ≤ K1 * L := by
    rw [Nat.card_Icc]
    have h1 : jHi (hHalf C m) m + 1 - jlo ≤ jHi (hHalf C m) m + 1 := Nat.sub_le _ _
    have h2 : ((jHi (hHalf C m) m + 1 - jlo : ℕ) : ℝ) ≤ (jHi (hHalf C m) m : ℝ) + 1 := by
      exact_mod_cast h1
    linarith
  have hfinal : (K1 * L) * (K1 * L * (1 + E)) ≤ E * E := by
    calc (K1 * L) * (K1 * L * (1 + E)) = (K1 ^ 2 * L ^ 2) * (1 + E) := by ring
      _ ≤ (K1 ^ 2 * L ^ 2) * (2 * E) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * K1 ^ 2 * L ^ 2) * E := by ring
      _ ≤ E * E := mul_le_mul_of_nonneg_right h2K.le hEpos.le
  calc ∑ j ∈ Icc jlo (jHi (hHalf C m) m), (dSp j : ℝ) /
          tauJ c ((jHi (hHalf C m) m : ℝ) - jlo + 1) (((m : ℝ) ^ 3) ^ B) (hHalf C m) j (dSp j)
      ≤ ∑ j ∈ Icc jlo (jHi (hHalf C m) m), K1 * L * (1 + E) := Finset.sum_le_sum hterm
    _ = ((Icc jlo (jHi (hHalf C m) m)).card : ℝ) * (K1 * L * (1 + E)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K1 * L) * (K1 * L * (1 + E)) :=
        mul_le_mul_of_nonneg_right hcardR (mul_nonneg (mul_nonneg hK1pos.le hLnn) (by linarith))
    _ ≤ E * E := hfinal
    _ = ((m : ℝ) ^ 3) ^ ε := hεE.symm

theorem spx_params_half {C B c ε : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      (∀ j0 : ℕ, (∀ j ∈ Ico 8 j0, lamJ m (hHalf C m) j < Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ)) →
          j0 ≤ jHi (hHalf C m) m + 1 → winErr m (hHalf C m) j0 ≤ c / 8) ∧
      (∀ M : ℕ, ∑ j ∈ Ioc (jHi (hHalf C m) m) M,
          Real.sqrt (hHalf C m ^ (2 * j) / (j.factorial : ℝ)) ≤ c / 8) ∧
      (∀ jlo : ℕ, 8 ≤ jlo → jlo ≤ jHi (hHalf C m) m →
          Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ) ≤ lamJ m (hHalf C m) jlo →
          24 ≤ jlo ∧
          ∑ j ∈ Icc jlo (jHi (hHalf C m) m), (dSp j : ℝ) /
              tauJ c ((jHi (hHalf C m) m : ℝ) - jlo + 1) (((m : ℝ) ^ 3) ^ B) (hHalf C m) j (dSp j)
            ≤ ((m : ℝ) ^ 3) ^ ε) := by
  obtain ⟨L1, hL1⟩ := spx_part_i hC hc
  obtain ⟨L2, hL2⟩ := spx_part_ii hc
  obtain ⟨L3, hL3⟩ := spx_part_iii hC hB hc hε
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = max (max L1 L2) (max L3 0) := ⟨_, rfl⟩
  have hL0nn : 0 ≤ L0 := by
    rw [hL0]; exact le_trans (le_max_right L3 0) (le_max_right _ _)
  have hL1' : L1 ≤ L0 := by rw [hL0]; exact le_trans (le_max_left L1 L2) (le_max_left _ _)
  have hL2' : L2 ≤ L0 := by rw [hL0]; exact le_trans (le_max_right L1 L2) (le_max_left _ _)
  have hL3' : L3 ≤ L0 := by rw [hL0]; exact le_trans (le_max_left L3 0) (le_max_right _ _)
  refine ⟨⌈Real.exp L0⌉₊ + 2, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmR : Real.exp L0 + 2 ≤ (m : ℝ) := by
    have h1 : ((⌈Real.exp L0⌉₊ + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : Real.exp L0 ≤ (⌈Real.exp L0⌉₊ : ℝ) := Nat.le_ceil _
    push_cast at h1
    linarith
  have hlogm : L0 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_exp L0]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hLm : L0 ≤ Real.log ((m : ℝ) ^ 3) := by
    rw [Real.log_pow]; push_cast; linarith
  have hLnn : 0 ≤ Real.log ((m : ℝ) ^ 3) := le_trans hL0nn hLm
  have hhnn : 0 ≤ hHalf C m := by
    unfold hHalf; exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  refine ⟨fun j0 hlam hj0 => hL1 m hm1 (le_trans hL1' hLm) j0 hlam hj0, fun M => ?_,
    fun jlo h8 hjh hlam => hL3 m hm1 (le_trans hL3' hLm) jlo h8 hjh hlam⟩
  obtain ⟨f1, f2, f3⟩ := spx_jHi_facts (hHalf C m) m rfl hhnn hLnn
  exact hL2 (hHalf C m) (Real.log ((m : ℝ) ^ 3)) (jHi (hHalf C m) m) M hhnn
    (le_trans hL2' hLm) f2.le f1

end GwExponent.Algebra
