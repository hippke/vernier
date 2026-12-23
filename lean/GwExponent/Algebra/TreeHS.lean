-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeContr
import GwExponent.Algebra.TreeProj

/-!
# Hilbert-Schmidt charge of a node (package `TreeHS`, TREE Lemma 2.1 (i), Thm B Markov sets)

The isometric gauge: the charge of a node is the squared HS norm of "contract the free rows" on the node space,
computed in an ONZ basis `ψ` of `V`: `splitHS h y D ψ = ∑_a ‖ι* D ψ_a‖²`.
* `hs_bound`: `‖ι* D x‖² ≤ splitHS · ‖x‖²` for `x ∈ span ψ` (operator norm `≤` HS norm).
* `hs_frame`: `E_θ splitHS_θ ≤ K ∑_a ‖D ψ_a‖²` from `FrameBound μ f K` (`eθ_tNormSq_contr` per `a`).
* `hs_budget`: if `w ‖D ψ_a‖² ≤ N_s² ‖ψ_a‖²` for all `a`, then `w ∑_a ‖D ψ_a‖² ≤ N_s² s`. So the charge is
  linear in the dimension `s` (TREE Remark (b): the Tucker charge would be `s^3`).

Proof plan. `hs_bound`: `onz_expand` gives `x = ∑ c_a ψ_a` with `c_a = wInner (ψ a) x`; as functions
(`funext`) `x = ∑ a, c a • ψ a`, so `D x = ∑ c_a D ψ_a` (`map_sum`, `map_smul`); `contr_lin`; per `v`
Cauchy-Schwarz `(∑ c_a z_a(v))² ≤ (∑ c_a²)(∑ z_a(v)²)`; sum over `v` (`Finset.sum_comm`), `onz_coef_sq_le`.
`hs_frame`: `eθ` of a finite sum, `eθ_tNormSq_contr`. `hs_budget`: termwise, `tNormSq_le_one_of_onz`, `sum_const`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `eθ` of a finite sum is the sum of the `eθ`s (linearity of the uniform expectation). -/
private lemma hs_eθ_sum {Θ : Type*} [Fintype Θ] {κ : Type*} (s : Finset κ) (φ : κ → Θ → ℝ) :
    eθ (fun θ => ∑ j ∈ s, φ j θ) = ∑ j ∈ s, eθ (φ j) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

theorem splitHS_nonneg {s f k1 k : ℕ} (h : f + k1 = k) (y : ι → ℝ)
    (D : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)) (ψ : Fin s → (Fin k → ι) → ℝ) :
    0 ≤ splitHS h y D ψ := by
  unfold splitHS
  refine Finset.sum_nonneg fun a _ => ?_
  unfold tNormSq
  exact Finset.sum_nonneg fun w _ => sq_nonneg _

theorem hs_bound {s f k1 k : ℕ} (h : f + k1 = k) (y : ι → ℝ)
    (D : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)) {ψ : Fin s → (Fin k → ι) → ℝ} (hψ : IsONZ ψ)
    {x : (Fin k → ι) → ℝ} (hx : InSpanG ψ x) :
    tNormSq (contr h y (D x)) ≤ splitHS h y D ψ * tNormSq x := by
  -- expand `x` in the ONZ basis, so that `D x` is the combination `∑_a c_a D ψ_a`
  have hDx : D x = fun w => ∑ a, wInner (ψ a) x * D (ψ a) w := by
    have hsum : x = ∑ a, wInner (ψ a) x • ψ a := by
      funext w
      simpa [Finset.sum_apply] using onz_expand hψ hx w
    calc D x = D (∑ a, wInner (ψ a) x • ψ a) := congrArg D hsum
      _ = ∑ a, wInner (ψ a) x • D (ψ a) := by simp only [map_sum, map_smul]
      _ = fun w => ∑ a, wInner (ψ a) x * D (ψ a) w := by
          funext w
          simp [Finset.sum_apply]
  have hc : contr h y (D x) = fun v => ∑ a, wInner (ψ a) x * contr h y (D (ψ a)) v := by
    rw [hDx]
    exact contr_lin h y (fun a => wInner (ψ a) x) (fun a => D (ψ a))
  -- Cauchy-Schwarz on each word `v`, then sum over `v`
  have key : ∑ v, (∑ a, wInner (ψ a) x * contr h y (D (ψ a)) v) ^ 2
      ≤ (∑ a, wInner (ψ a) x ^ 2) * splitHS h y D ψ := by
    have hcs : ∀ v, (∑ a, wInner (ψ a) x * contr h y (D (ψ a)) v) ^ 2
        ≤ (∑ a, wInner (ψ a) x ^ 2) * ∑ a, (contr h y (D (ψ a)) v) ^ 2 :=
      fun v => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    calc ∑ v, (∑ a, wInner (ψ a) x * contr h y (D (ψ a)) v) ^ 2
        ≤ ∑ v, (∑ a, wInner (ψ a) x ^ 2) * ∑ a, (contr h y (D (ψ a)) v) ^ 2 :=
          Finset.sum_le_sum fun v _ => hcs v
      _ = (∑ a, wInner (ψ a) x ^ 2) * ∑ a, ∑ v, (contr h y (D (ψ a)) v) ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
      _ = (∑ a, wInner (ψ a) x ^ 2) * splitHS h y D ψ := by
          unfold splitHS tNormSq
          rfl
  have hS : 0 ≤ splitHS h y D ψ := splitHS_nonneg h y D ψ
  have hc2 : ∑ a, wInner (ψ a) x ^ 2 ≤ tNormSq x := onz_coef_sq_le hψ x
  calc tNormSq (contr h y (D x))
      = ∑ v, (∑ a, wInner (ψ a) x * contr h y (D (ψ a)) v) ^ 2 := by
          simp only [tNormSq, hc]
    _ ≤ (∑ a, wInner (ψ a) x ^ 2) * splitHS h y D ψ := key
    _ ≤ tNormSq x * splitHS h y D ψ := mul_le_mul_of_nonneg_right hc2 hS
    _ = splitHS h y D ψ * tNormSq x := mul_comm _ _

theorem hs_frame {Θ : Type*} [Fintype Θ] (μ : Θ → ι → ℝ) {s f k1 k : ℕ} (h : f + k1 = k) {K : ℝ}
    (hF : FrameBound μ f K) (D : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))
    (ψ : Fin s → (Fin k → ι) → ℝ) :
    eθ (fun θ => splitHS h (μ θ) D ψ) ≤ K * ∑ a, tNormSq (D (ψ a)) := by
  calc eθ (fun θ => splitHS h (μ θ) D ψ)
      = ∑ a, eθ (fun θ => tNormSq (contr h (μ θ) (D (ψ a)))) :=
          hs_eθ_sum Finset.univ (fun a θ => tNormSq (contr h (μ θ) (D (ψ a))))
    _ ≤ ∑ a, K * tNormSq (D (ψ a)) :=
          Finset.sum_le_sum fun a _ => eθ_tNormSq_contr μ h hF (D (ψ a))
    _ = K * ∑ a, tNormSq (D (ψ a)) := by rw [Finset.mul_sum]

theorem hs_budget {s k : ℕ} {ψ : Fin s → (Fin k → ι) → ℝ} (hψ : IsONZ ψ)
    (D : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)) {w Ns : ℝ}
    (hD : ∀ a, w * tNormSq (D (ψ a)) ≤ Ns ^ 2 * tNormSq (ψ a)) :
    w * ∑ a, tNormSq (D (ψ a)) ≤ Ns ^ 2 * s := by
  calc w * ∑ a, tNormSq (D (ψ a)) = ∑ a, w * tNormSq (D (ψ a)) := by rw [Finset.mul_sum]
    _ ≤ ∑ a, Ns ^ 2 * tNormSq (ψ a) := Finset.sum_le_sum fun a _ => hD a
    _ = Ns ^ 2 * ∑ a, tNormSq (ψ a) := by rw [Finset.mul_sum]
    _ ≤ Ns ^ 2 * ∑ _a : Fin s, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => tNormSq_le_one_of_onz hψ a) (sq_nonneg Ns)
    _ = Ns ^ 2 * s := by simp

end GwExponent.Algebra
