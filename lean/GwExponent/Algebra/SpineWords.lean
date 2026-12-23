-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs

/-!
# Words of concatenated blocks (package `SpineWords`)

Bookkeeping for tensors on words `Fin (a + b) → ι` split as `Fin.append u v`, the Cauchy-Schwarz bound for the
matched response of one block, and the reindexing from prefix words back to full words (`extW`).

Source: MLS.md sect. 4, proof of Lemma 4.1 ("product structure of `μ^{⊗Y_t} = μ^{⊗Y_{t-1}} ⊗ μ^{⊗X_t}`",
"`(Σ_k <z_k, μ^{⊗X_D}>²)^{1/2} ≤ ‖T‖ h^{|X_D|}`").

Proof plan.
* `sum_append`: the map `(u, v) ↦ Fin.append u v` is a bijection `(Fin a → ι) × (Fin b → ι) ≃ (Fin (a+b) → ι)`
  (`finSumFinEquiv`, `Equiv.sumArrowEquivProdArrow`; `Fin.append_left`, `Fin.append_right`, `Fin.addCases`);
  then `Fintype.sum_equiv` and `Fintype.sum_prod_type`.
* `prod_append`: `Fin.prod_univ_add` and `Fin.append_left`, `Fin.append_right`.
* `tEval_append`: unfold `tEval`, `sum_append`, `prod_append`.
* `sum_prod_sq`: `∑_w ∏_i y(w i)² = (∑_i y_i²)^n` by `Finset.prod_univ_sum` (`Fintype.piFinset_univ`), `mul_pow`/`sq`.
* `tEval_sq_le`: Cauchy-Schwarz `Finset.inner_mul_le_norm_mul_norm` or `Finset.sum_mul_sq_le_sq_mul_sq`, then
  `sum_prod_sq` and `pow_le_pow_left` with `0 ≤ ∑ y²`.
* `tEval_extW`, `tNormSq_extW`: `subst` the equality `n = j`; then `extW i0 w = w` (`funext`, `dif_pos c.isLt`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting a word of length `a + b` into its prefix of length `a` and its suffix of length `b`. -/
private def appendEq (a b : ℕ) : (Fin a → ι) × (Fin b → ι) ≃ (Fin (a + b) → ι) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i => w (Fin.castAdd b i), fun i => w (Fin.natAdd a i))
  left_inv p := by
    obtain ⟨u, v⟩ := p
    simp
  right_inv w := by
    funext i
    induction i using Fin.addCases with
    | left k => simp
    | right k => simp

omit [Fintype ι] [DecidableEq ι] in
/-- Extending a word of length `n` to length `n` changes nothing. -/
theorem extW_self (i0 : ι) {n : ℕ} (w : Fin n → ι) : extW (j := n) i0 w = w := by
  funext c
  simp [extW]

theorem sum_append {a b : ℕ} (F : (Fin (a + b) → ι) → ℝ) :
    ∑ w : Fin (a + b) → ι, F w = ∑ u : Fin a → ι, ∑ v : Fin b → ι, F (Fin.append u v) := by
  rw [← Fintype.sum_equiv (appendEq a b) (fun p => F (Fin.append p.1 p.2)) F (fun _ => rfl)]
  exact Fintype.sum_prod_type' (fun u v => F (Fin.append u v))

theorem prod_append {a b : ℕ} (y : ι → ℝ) (u : Fin a → ι) (v : Fin b → ι) :
    ∏ i, y (Fin.append u v i) = (∏ i, y (u i)) * ∏ i, y (v i) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem tEval_append {a b : ℕ} (F : (Fin (a + b) → ι) → ℝ) (y : ι → ℝ) :
    tEval F y = ∑ u : Fin a → ι, ∑ v : Fin b → ι,
      F (Fin.append u v) * ((∏ i, y (u i)) * ∏ i, y (v i)) := by
  unfold tEval
  rw [sum_append]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [prod_append]

theorem tNormSq_append {a b : ℕ} (F : (Fin (a + b) → ι) → ℝ) :
    tNormSq F = ∑ u : Fin a → ι, ∑ v : Fin b → ι, F (Fin.append u v) ^ 2 := by
  unfold tNormSq
  rw [sum_append]

theorem sum_prod_sq (n : ℕ) (y : ι → ℝ) :
    ∑ w : Fin n → ι, (∏ i, y (w i)) ^ 2 = (∑ i, y i ^ 2) ^ n := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset ι)) (fun _ j => y j ^ 2)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.prod_pow]

theorem tEval_sq_le {n : ℕ} (z : (Fin n → ι) → ℝ) {y : ι → ℝ} {h : ℝ} (hy : ∑ i, y i ^ 2 ≤ h ^ 2) :
    tEval z y ^ 2 ≤ tNormSq z * (h ^ 2) ^ n := by
  have hnn : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz : 0 ≤ tNormSq z := Finset.sum_nonneg fun w _ => sq_nonneg _
  calc tEval z y ^ 2 = (∑ w, z w * ∏ a, y (w a)) ^ 2 := rfl
    _ ≤ (∑ w, z w ^ 2) * ∑ w : Fin n → ι, (∏ a, y (w a)) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = tNormSq z * (∑ i, y i ^ 2) ^ n := by rw [sum_prod_sq]; rfl
    _ ≤ tNormSq z * (h ^ 2) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hy n) hz

theorem wInner_self {n : ℕ} (F : (Fin n → ι) → ℝ) : wInner F F = tNormSq F := by
  unfold wInner tNormSq
  simp only [sq]

theorem tEval_extW {j n : ℕ} (hn : n = j) (i0 : ι) (F : (Fin j → ι) → ℝ) (y : ι → ℝ) :
    tEval (fun w : Fin n → ι => F (extW i0 w)) y = tEval F y := by
  subst hn
  simp only [extW_self]

theorem tNormSq_extW {j n : ℕ} (hn : n = j) (i0 : ι) (F : (Fin j → ι) → ℝ) :
    tNormSq (fun w : Fin n → ι => F (extW i0 w)) = tNormSq F := by
  subst hn
  simp only [extW_self]

end GwExponent.Algebra
