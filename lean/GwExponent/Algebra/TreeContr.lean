-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeCat

/-!
# Contraction of the free rows (package `TreeContr`, TREE Lemma 2.1 (i), Lemma 4.3)

`contr h y T (v) = ∑_u T(catW h u v) ∏ y(u)` is TREE's `ι*` (contract the free rows `F'` with `y^{⊗f}`).
* `tEval_contr`: `⟨contr T, y^{⊗k1}⟩ = ⟨T, y^{⊗k}⟩`.
* `contr_lin`: linearity in `T` (for finite combinations).
* `tNormSq_contr_le`: `‖ι* T‖² ≤ (hh²)^f ‖T‖²` if `∑ y² ≤ hh²` (operator norm `≤ hh^f`).
* `eθ_tNormSq_contr`: `E_θ ‖ι*_θ T‖² ≤ K ‖T‖²` from `FrameBound μ f K` applied to each slice `T(catW h · v)`.
* `contr_inSpan1/2`: `ι*` maps `H_f ⊗ span G` into `span G` (and `H_f ⊗ span G1 ⊗ span G2` into `span G1 ⊗ span G2`).

Proof plan. `tEval_catW` and `Finset.sum_comm`, `Finset.sum_mul`; linearity by `Finset.mul_sum`, `Finset.sum_comm`;
the norm by Cauchy-Schwarz `Finset.sum_mul_sq_le_sq_mul_sq` per `v` and `sum_prod_sq`, `pow_le_pow_left₀`;
the frame bound: `eθ` of a finite sum is the sum of `eθ` (unfold `eθ`, `Finset.sum_comm`, `Finset.sum_div`),
then `hF (fun u => T (catW h u v))` for each `v` and `tNormSq_catW`; spans: substitute the representation and
exchange sums (coefficients `c g = ∑_u Q g u ∏ y(u)`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E_θ` of a finite sum over `κ` is the sum of the `E_θ`s (uniform average over the labels `θ`). -/
private lemma eθ_sum_contr {Θ κ : Type*} [Fintype Θ] [Fintype κ] (g : κ → Θ → ℝ) :
    eθ (fun θ => ∑ v, g v θ) = ∑ v, eθ (g v) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

theorem tEval_contr {f k1 k : ℕ} (h : f + k1 = k) (y : ι → ℝ) (T : (Fin k → ι) → ℝ) :
    tEval (contr h y T) y = tEval T y := by
  rw [tEval_catW h T y]
  unfold tEval contr
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem contr_lin {f k1 k s : ℕ} (h : f + k1 = k) (y : ι → ℝ) (c : Fin s → ℝ)
    (T : Fin s → (Fin k → ι) → ℝ) :
    contr h y (fun w => ∑ a, c a * T a w) = fun v => ∑ a, c a * contr h y (T a) v := by
  funext v
  unfold contr
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
  ring

theorem tNormSq_contr_le {f k1 k : ℕ} (h : f + k1 = k) {y : ι → ℝ} {hh : ℝ}
    (hy : ∑ i, y i ^ 2 ≤ hh ^ 2) (T : (Fin k → ι) → ℝ) :
    tNormSq (contr h y T) ≤ (hh ^ 2) ^ f * tNormSq T := by
  have hnn : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpow : (∑ i, y i ^ 2) ^ f ≤ (hh ^ 2) ^ f := pow_le_pow_left₀ hnn hy f
  have hL : tNormSq (contr h y T) ≤
      ∑ v : Fin k1 → ι, (∑ u : Fin f → ι, T (catW h u v) ^ 2) * (hh ^ 2) ^ f := by
    unfold tNormSq
    refine Finset.sum_le_sum fun v _ => ?_
    have hcs : (∑ u : Fin f → ι, T (catW h u v) * ∏ a, y (u a)) ^ 2 ≤
        (∑ u : Fin f → ι, T (catW h u v) ^ 2) * (∑ i, y i ^ 2) ^ f := by
      rw [← sum_prod_sq f y]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hS : 0 ≤ ∑ u : Fin f → ι, T (catW h u v) ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
    calc (contr h y T v) ^ 2 = (∑ u : Fin f → ι, T (catW h u v) * ∏ a, y (u a)) ^ 2 := rfl
      _ ≤ (∑ u : Fin f → ι, T (catW h u v) ^ 2) * (∑ i, y i ^ 2) ^ f := hcs
      _ ≤ (∑ u : Fin f → ι, T (catW h u v) ^ 2) * (hh ^ 2) ^ f :=
          mul_le_mul_of_nonneg_left hpow hS
  have hR : ∑ v : Fin k1 → ι, (∑ u : Fin f → ι, T (catW h u v) ^ 2) * (hh ^ 2) ^ f =
      (hh ^ 2) ^ f * tNormSq T := by
    rw [tNormSq_catW h T]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  exact hL.trans hR.le

theorem eθ_tNormSq_contr {Θ : Type*} [Fintype Θ] (μ : Θ → ι → ℝ) {f k1 k : ℕ} (h : f + k1 = k) {K : ℝ}
    (hF : FrameBound μ f K) (T : (Fin k → ι) → ℝ) :
    eθ (fun θ => tNormSq (contr h (μ θ) T)) ≤ K * tNormSq T := by
  have hfun : (fun θ => tNormSq (contr h (μ θ) T)) =
      fun θ => ∑ v : Fin k1 → ι, (∑ u : Fin f → ι, T (catW h u v) * ∏ a, μ θ (u a)) ^ 2 := rfl
  rw [hfun, eθ_sum_contr]
  calc ∑ v : Fin k1 → ι, eθ (fun θ => (∑ u : Fin f → ι, T (catW h u v) * ∏ a, μ θ (u a)) ^ 2)
      ≤ ∑ v : Fin k1 → ι, K * ∑ u : Fin f → ι, T (catW h u v) ^ 2 :=
        Finset.sum_le_sum fun v _ => hF (fun u => T (catW h u v))
    _ = K * tNormSq T := by
        simp only [tNormSq_catW h T, Finset.mul_sum]
        exact Finset.sum_comm

theorem contr_inSpan1 {s f k1 k : ℕ} (h : f + k1 = k) (y : ι → ℝ) {G : Fin s → (Fin k1 → ι) → ℝ}
    {T : (Fin k → ι) → ℝ}
    (hT : ∃ Q : Fin s → (Fin f → ι) → ℝ, ∀ u v, T (catW h u v) = ∑ g, Q g u * G g v) :
    InSpanG G (contr h y T) := by
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨fun g => ∑ u : Fin f → ι, Q g u * ∏ a, y (u a), fun v => ?_⟩
  unfold contr
  simp only [hQ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun u _ => ?_
  ring

theorem contr_inSpan2 {s f k1 k2 k : ℕ} (h : f + (k1 + k2) = k) (y : ι → ℝ)
    {G1 : Fin s → (Fin k1 → ι) → ℝ} {G2 : Fin s → (Fin k2 → ι) → ℝ} {T : (Fin k → ι) → ℝ}
    (hT : ∃ Q : Fin s → Fin s → (Fin f → ι) → ℝ, ∀ u v1 v2,
      T (catW h u (Fin.append v1 v2)) = ∑ g1, ∑ g2, Q g1 g2 u * G1 g1 v1 * G2 g2 v2) :
    InSpan2 G1 G2 (contr h y T) := by
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨fun g1 g2 => ∑ u : Fin f → ι, Q g1 g2 u * ∏ a, y (u a), fun v1 v2 => ?_⟩
  unfold contr
  simp only [hQ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g2 _ => Finset.sum_congr rfl fun u _ => ?_
  ring

end GwExponent.Algebra
