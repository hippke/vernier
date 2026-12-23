-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQUnary
import GwExponent.Algebra.SQKHigh
import GwExponent.Algebra.SQKFirst

/-!
# k-sample SQ at VSTAT(t), generic mean family (package `SQKwise`)

Source: SQ.md sect. 2.2, Corollary 2.3. Queries `φ : Z^k → [0,1]`, expectation over `k` i.i.d. samples, VSTAT(t);
the oracle family answers the null value `p₀ = eθ φ` whenever it is a valid VSTAT(t) answer for `D_θ^k`.
Generic inputs: frame constant `K` at length 8, cross-term bound `B`, `X ≥ E_{D₀} g_θ²` (chirp: `X = 2h²/n`),
`k X ≤ 1` (SQ.md: `2kh² ≤ n`), `4 k X √t ≤ 1` (SQ.md: `8 k h² √t ≤ n`), `2B ≤ √(n/(kt))/4` (SQ.md: `kt ≤ n²/(16h⁴)`).

Statements.
* `kwise_bad_count`: `#{θ : vstatTol t p₀ / 2 < |p_θ - p₀|} ≤ |Θ| · 2^48 K (kt)^8 / n^8`.
* `kwise_lower`: `1 - α0 - α1 ≤ q · 2^48 K (kt)^8 / n^8`.

Proof plan.
* `kwise_bad_count`: `p_θ - p₀ = first + high` (`kMean_sub_eq`; split the non-empty sets into `|S| = 1` and `|S| ≥ 2`,
  `Finset.sum_filter_add_sum_filter_not`, the filters match after `Finset.filter_filter` and `omega` on cards).
  `|high| ≤ √(varU φ) k X ≤ √(p₀(1-p₀)) /(4√t) ≤ vstatTol t p₀ / 4` (`high_bound_lin` with `hX`, monotonicity in `x`,
  `varU_le_of_unit`, `sqrt_le_vstatTol`, `Real.sqrt_div`). So a bad `θ` has `|first| > vstatTol t p₀ / 4 ≥ √(p₀(1-p₀)/t)/4`.
  With `ψ = firstOrder φ`: `first = uMean (μ θ) ψ - uMean 0 ψ = uShiftSum (μ θ) ψ / n` (`first_eq`, unfold).
  `uSdSum ψ ≤ n varU_Z ψ ≤ n k varU φ ≤ n k p₀(1-p₀)` (`uSdSum_le_varU`, `varU_firstOrder_le`, `varU_le_of_unit`).
  With `τ' = √(n/(kt))/4 > 0`: `τ' √(uSdSum ψ) ≤ n √(p₀(1-p₀)/t)/4 < |uShiftSum (μ θ) ψ|`. So the bad set is inside the
  filter of `local_count` with `τ = τ'`, giving `|Θ| 2^16 K / τ'^16 = |Θ| 2^48 K (kt)^8 / n^8`
  (`τ'^16 = (n/(kt))^8 / 2^32`).
* `kwise_lower`: as `unary_lower`: `sq_generic_alpha` with `e0 φ = eθ φ.1`, the bad filter, `hlazy` via `vstat_half`
  (`p₀, p_θ ∈ [0,1]`: `kMean_mem` with `μ₀ = 0` and `kMean_zero`, and with `hμ1`).
-/

open Finset

namespace GwExponent.Algebra

variable {L : Type*} [Fintype L] {Θ R : Type*} [Fintype Θ] [Fintype R]

/-- The non-empty subsets of `Fin k` split into the singletons and the sets of size at least two. -/
private lemma kwise_split {k : ℕ} (f : Finset (Fin k) → ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.Nonempty), f S =
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 1), f S +
        ∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card), f S := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hne : S.Nonempty ↔ 0 < S.card := Finset.card_pos.symm
  by_cases h1 : S.card = 1
  · have h2 : ¬ 2 ≤ S.card := by omega
    have h3 : S.Nonempty := hne.2 (by omega)
    simp [h1, h3]
  · by_cases h2 : 2 ≤ S.card
    · have h3 : S.Nonempty := hne.2 (by omega)
      simp [h1, h2, h3]
    · have h3 : ¬ S.Nonempty := fun h => by have := hne.1 h; omega
      simp [h1, h2, h3]

/-- The shift sum is `n` times the difference of the two means (copy of the `SQUnary` helper). -/
private lemma kwise_shiftSum_eq (μ1 : L × Fin 2 → ℝ) (φ : L → (Fin 2 → Bool) → ℝ)
    (hn : (Fintype.card L : ℝ) ≠ 0) :
    uShiftSum μ1 φ = Fintype.card L * (uMean μ1 φ - uMean 0 φ) := by
  have h0 : ∀ l, (fun b => (0 : L × Fin 2 → ℝ) (l, b)) = (0 : Fin 2 → ℝ) := fun l => rfl
  unfold uShiftSum uMean
  simp only [h0]
  rw [mul_sub, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn, Finset.sum_sub_distrib]

/-- Square-root bound for the first-order part: `√(n/(kt))/4 · √S ≤ (n/4) √(p(1-p)/t)` when
`S ≤ n k p(1-p)`. -/
private lemma kwise_sqrt_bound {n k t p S : ℝ} (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hS : S ≤ n * (k * (p * (1 - p)))) :
    Real.sqrt (n / (k * t)) / 4 * Real.sqrt S ≤ n / 4 * Real.sqrt (p * (1 - p) / t) := by
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have h1 : Real.sqrt S ≤ Real.sqrt (n * (k * (p * (1 - p)))) := Real.sqrt_le_sqrt hS
  have hx : 0 ≤ n / (k * t) := div_nonneg hn.le (mul_nonneg hk.le ht.le)
  have h2 : Real.sqrt (n / (k * t)) * Real.sqrt (n * (k * (p * (1 - p)))) =
      n * Real.sqrt (p * (1 - p) / t) := by
    rw [← Real.sqrt_mul hx]
    have e : n / (k * t) * (n * (k * (p * (1 - p)))) = n ^ 2 * (p * (1 - p) / t) := by
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]
  calc Real.sqrt (n / (k * t)) / 4 * Real.sqrt S
      ≤ Real.sqrt (n / (k * t)) / 4 * Real.sqrt (n * (k * (p * (1 - p)))) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    _ = (Real.sqrt (n / (k * t)) * Real.sqrt (n * (k * (p * (1 - p))))) / 4 := by ring
    _ = n / 4 * Real.sqrt (p * (1 - p) / t) := by rw [h2]; ring

theorem kwise_bad_count [Nonempty L] (μ : Θ → L × Fin 2 → ℝ) {K B X t : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hK : FrameBound μ 8 K) (hK0 : 0 ≤ K) (hB0 : 0 ≤ B)
    (hB : ∀ θ, ∑ l, (μ θ (l, 0) * μ θ (l, 1)) ^ 2 ≤ B ^ 2)
    (hX0 : 0 ≤ X) (hX : ∀ θ, eθ (fun z : L × (Fin 2 → Bool) => gDen (μ θ) z ^ 2) ≤ X)
    (hkX : (k : ℝ) * X ≤ 1) (ht : 0 < t) (hkXt : 4 * (k : ℝ) * X * Real.sqrt t ≤ 1)
    (htB : 2 * B ≤ Real.sqrt ((Fintype.card L : ℝ) / (k * t)) / 4) (φ : KQuery L k) :
    ((univ.filter (fun θ => vstatTol t (eθ φ.1) / 2 < |kMean (μ θ) k φ.1 - eθ φ.1|)).card : ℝ) ≤
      Fintype.card Θ * (2 ^ 48 * K * ((k : ℝ) * t) ^ 8 / (Fintype.card L : ℝ) ^ 8) := by
  have hnpos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hkt : (0 : ℝ) < (k : ℝ) * t := mul_pos hkpos ht
  have hn : (Fintype.card L : ℝ) ≠ 0 := hnpos.ne'
  -- the null value p₀ lies in [0,1] and has uniform variance at most p₀(1-p₀)
  have hp : 0 ≤ eθ φ.1 ∧ eθ φ.1 ≤ 1 := by
    have h := kMean_mem 0 (fun i => by simp) φ.1 φ.2
    rwa [kMean_zero] at h
  obtain ⟨hp0, hp1⟩ := hp
  have hvar : varU φ.1 ≤ eθ φ.1 * (1 - eθ φ.1) := varU_le_of_unit φ.1 φ.2
  -- the high-order part is at most vstatTol/4 for every label
  have hhigh : ∀ θ, |∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card),
      eθ (fun w => φ.1 w * ∏ i ∈ S, gDen (μ θ) (w i))| ≤ vstatTol t (eθ φ.1) / 4 := by
    intro θ
    have hX' : (k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen (μ θ) z ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hX θ) hkpos.le).trans hkX
    have h1 := high_bound_lin (μ θ) φ.1 hX'
    have h2 : (k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen (μ θ) z ^ 2) ≤ (k : ℝ) * X :=
      mul_le_mul_of_nonneg_left (hX θ) hkpos.le
    have h3 : Real.sqrt (varU φ.1) * ((k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen (μ θ) z ^ 2)) ≤
        Real.sqrt (varU φ.1) * ((k : ℝ) * X) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    have hA : Real.sqrt (varU φ.1) ≤ Real.sqrt (eθ φ.1 * (1 - eθ φ.1)) := Real.sqrt_le_sqrt hvar
    have hA0 : 0 ≤ Real.sqrt (eθ φ.1 * (1 - eθ φ.1)) := Real.sqrt_nonneg _
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hkX0 : 0 ≤ (k : ℝ) * X := mul_nonneg hkpos.le hX0
    have h4 : Real.sqrt (varU φ.1) * ((k : ℝ) * X) ≤ Real.sqrt (eθ φ.1 * (1 - eθ φ.1)) * ((k : ℝ) * X) :=
      mul_le_mul_of_nonneg_right hA hkX0
    have h5 : Real.sqrt (eθ φ.1 * (1 - eθ φ.1)) * ((k : ℝ) * X) ≤
        Real.sqrt (eθ φ.1 * (1 - eθ φ.1)) / Real.sqrt t / 4 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have h6 : 4 * ((k : ℝ) * X) * Real.sqrt t ≤ 1 := by linarith [hkXt]
      have h7 := mul_le_mul_of_nonneg_left h6 hA0
      nlinarith [h7]
    have hq : Real.sqrt (eθ φ.1 * (1 - eθ φ.1) / t) =
        Real.sqrt (eθ φ.1 * (1 - eθ φ.1)) / Real.sqrt t :=
      Real.sqrt_div (mul_nonneg hp0 (by linarith)) t
    have h8 := sqrt_le_vstatTol t (eθ φ.1)
    calc |∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card),
          eθ (fun w => φ.1 w * ∏ i ∈ S, gDen (μ θ) (w i))|
        ≤ Real.sqrt (varU φ.1) * ((k : ℝ) * eθ (fun z : L × (Fin 2 → Bool) => gDen (μ θ) z ^ 2)) := h1
      _ ≤ Real.sqrt (varU φ.1) * ((k : ℝ) * X) := h3
      _ ≤ Real.sqrt (eθ φ.1 * (1 - eθ φ.1)) / Real.sqrt t / 4 := h4.trans h5
      _ = Real.sqrt (eθ φ.1 * (1 - eθ φ.1) / t) / 4 := by rw [hq]
      _ ≤ vstatTol t (eθ φ.1) / 4 := by linarith
  -- the first-order part of the uniform-variance sum
  have hsd : uSdSum (firstOrder φ.1) ≤
      Fintype.card L * ((k : ℝ) * (eθ φ.1 * (1 - eθ φ.1))) := by
    have hn0 : (0 : ℝ) ≤ Fintype.card L := hnpos.le
    calc uSdSum (firstOrder φ.1)
        ≤ Fintype.card L * varU (fun z : L × (Fin 2 → Bool) => firstOrder φ.1 z.1 z.2) :=
          uSdSum_le_varU (firstOrder φ.1)
      _ ≤ Fintype.card L * ((k : ℝ) * varU φ.1) :=
          mul_le_mul_of_nonneg_left (varU_firstOrder_le φ.1) hn0
      _ ≤ Fintype.card L * ((k : ℝ) * (eθ φ.1 * (1 - eθ φ.1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar hkpos.le) hn0
  have hτ : 0 < Real.sqrt ((Fintype.card L : ℝ) / (k * t)) / 4 := by
    have := Real.sqrt_pos.2 (div_pos hnpos hkt)
    linarith
  -- a bad label has a large singleton part, hence a large shift of the first-order query
  have hfilt : univ.filter (fun θ => vstatTol t (eθ φ.1) / 2 < |kMean (μ θ) k φ.1 - eθ φ.1|) ⊆
      univ.filter (fun θ => Real.sqrt ((Fintype.card L : ℝ) / (k * t)) / 4 *
        Real.sqrt (uSdSum (firstOrder φ.1)) < |uShiftSum (μ θ) (firstOrder φ.1)|) := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
    have hsplit := kMean_sub_eq (μ θ) φ.1
    rw [kwise_split] at hsplit
    have hF := first_eq (μ θ) φ.1
    have htri : |kMean (μ θ) k φ.1 - eθ φ.1| ≤
        |∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 1),
            eθ (fun w => φ.1 w * ∏ i ∈ S, gDen (μ θ) (w i))| +
          |∑ S ∈ univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card),
            eθ (fun w => φ.1 w * ∏ i ∈ S, gDen (μ θ) (w i))| := by
      rw [hsplit]
      exact abs_add_le _ _
    have hH := hhigh θ
    have habs : vstatTol t (eθ φ.1) / 4 <
        |∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 1),
            eθ (fun w => φ.1 w * ∏ i ∈ S, gDen (μ θ) (w i))| := by
      linarith
    have hshift : |uShiftSum (μ θ) (firstOrder φ.1)| =
        Fintype.card L * |∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 1),
            eθ (fun w => φ.1 w * ∏ i ∈ S, gDen (μ θ) (w i))| := by
      rw [kwise_shiftSum_eq (μ θ) (firstOrder φ.1) hn, ← hF, abs_mul, abs_of_pos hnpos]
    have hstep := kwise_sqrt_bound hnpos hkpos ht hp0 hp1 hsd
    have hlow : Real.sqrt ((Fintype.card L : ℝ) / (k * t)) / 4 *
        Real.sqrt (uSdSum (firstOrder φ.1)) ≤ Fintype.card L / 4 * vstatTol t (eθ φ.1) := by
      have := mul_le_mul_of_nonneg_left (sqrt_le_vstatTol t (eθ φ.1))
        (div_nonneg hnpos.le (by norm_num : (0 : ℝ) ≤ 4))
      linarith
    have hmul := mul_lt_mul_of_pos_left habs hnpos
    rw [hshift]
    nlinarith [hlow, hmul, hstep]
  have hloc := local_count μ hK hK0 hB0 hB hτ htB (firstOrder φ.1)
  have hpow : (2 : ℝ) ^ 16 * K / (Real.sqrt ((Fintype.card L : ℝ) / (k * t)) / 4) ^ 16 =
      2 ^ 48 * K * ((k : ℝ) * t) ^ 8 / (Fintype.card L : ℝ) ^ 8 := by
    have hx : 0 ≤ (Fintype.card L : ℝ) / (k * t) := div_nonneg hnpos.le hkt.le
    have hsq : Real.sqrt ((Fintype.card L : ℝ) / (k * t)) ^ 16 = ((Fintype.card L : ℝ) / (k * t)) ^ 8 := by
      rw [show (16 : ℕ) = 2 * 8 from rfl, pow_mul, Real.sq_sqrt hx]
    rw [div_pow, hsq]
    field_simp
    ring
  calc ((univ.filter (fun θ => vstatTol t (eθ φ.1) / 2 < |kMean (μ θ) k φ.1 - eθ φ.1|)).card : ℝ)
      ≤ ((univ.filter (fun θ => Real.sqrt ((Fintype.card L : ℝ) / (k * t)) / 4 *
          Real.sqrt (uSdSum (firstOrder φ.1)) < |uShiftSum (μ θ) (firstOrder φ.1)|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hfilt
    _ ≤ Fintype.card Θ * (2 ^ 16 * K / (Real.sqrt ((Fintype.card L : ℝ) / (k * t)) / 4) ^ 16) := hloc
    _ = Fintype.card Θ * (2 ^ 48 * K * ((k : ℝ) * t) ^ 8 / (Fintype.card L : ℝ) ^ 8) := by rw [hpow]

/-- SQ.md Corollary 2.3, generic mean family. -/
theorem kwise_lower [Nonempty Θ] [Nonempty L] (μ : Θ → L × Fin 2 → ℝ) {K B X t : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hK : FrameBound μ 8 K) (hK0 : 0 ≤ K) (hB0 : 0 ≤ B)
    (hB : ∀ θ, ∑ l, (μ θ (l, 0) * μ θ (l, 1)) ^ 2 ≤ B ^ 2) (hμ1 : ∀ θ i, |μ θ i| ≤ 1)
    (hX0 : 0 ≤ X) (hX : ∀ θ, eθ (fun z : L × (Fin 2 → Bool) => gDen (μ θ) z ^ 2) ≤ X)
    (hkX : (k : ℝ) * X ≤ 1) (ht : 0 < t) (hkXt : 4 * (k : ℝ) * X * Real.sqrt t ≤ 1)
    (htB : 2 * B ≤ Real.sqrt ((Fintype.card L : ℝ) / (k * t)) / 4)
    (a : Θ → KQuery L k → ℝ)
    (hlazy : ∀ θ φ, |eθ φ.1 - kMean (μ θ) k φ.1| ≤ vstatTol t (kMean (μ θ) k φ.1) → a θ φ = eθ φ.1)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (KQuery L k)) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun φ => eθ φ.1) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    1 - α0 - α1 ≤ q * (2 ^ 48 * K * ((k : ℝ) * t) ^ 8 / (Fintype.card L : ℝ) ^ 8) := by
  refine sq_generic_alpha (fun φ : KQuery L k => eθ φ.1)
    (fun θ (φ : KQuery L k) => a θ φ)
    (fun φ : KQuery L k => univ.filter
      (fun θ => vstatTol t (eθ φ.1) / 2 < |kMean (μ θ) k φ.1 - eθ φ.1|))
    (ε := 2 ^ 48 * K * ((k : ℝ) * t) ^ 8 / (Fintype.card L : ℝ) ^ 8)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity)) (by positivity)) ?_ ?_ ρ hρ0 hρ1 A hA hα0 hα1
  · -- counting bound on the bad set
    intro φ
    have h := kwise_bad_count μ hk hK hK0 hB0 hB hX0 hX hkX ht hkXt htB φ
    linarith
  · -- off the bad set the lazy oracle answers the null value
    intro θ φ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hθ
    have hp : 0 ≤ eθ φ.1 ∧ eθ φ.1 ≤ 1 := by
      have h := kMean_mem 0 (fun i => by simp) φ.1 φ.2
      rwa [kMean_zero] at h
    obtain ⟨hp0, hp1⟩ := hp
    obtain ⟨hq0, hq1⟩ := kMean_mem (μ θ) (hμ1 θ) φ.1 φ.2
    have hd : |eθ φ.1 - kMean (μ θ) k φ.1| ≤ vstatTol t (eθ φ.1) / 2 := by
      rw [abs_sub_comm]
      exact hθ
    exact hlazy θ φ (vstat_half ht hp0 hp1 hq0 hq1 hd)

end GwExponent.Algebra
