-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs
import GwExponent.Algebra.SpineCore
import GwExponent.Algebra.SpineMatrix
import GwExponent.Algebra.SpineTail

/-!
# Fixed-letter train bound with general block test functions (package `SpXFixTrain`)

Source: SPINE2.md Lemma 2.4, proof ("States", "Transfer matrix", "Off E"), for one fixed assignment of the bond
letters. Orthonormal-or-zero bases `ψ t` (level `t`, words of length `pl ℓ t`) with the nesting representation, a
tensor `T` in `span(ψ D) ⊗ (words of length b)`, block test functions `g t` and final `gF`:
`|lamG ℓ D b g gF λ T| ≤ ‖b⁽⁰⁾‖ · ∏_{t<D} ‖coreG (ψ t) (ψ (t+1)) (g (t+1) λ)‖_F · ‖(⟨z_k, gF λ⟩)_k‖`,
`b⁽⁰⁾_k = ⟨ψ 0 k, g 0 λ⟩`, `z_k(v) = ∑_u ψ D k u T(u ++ v)`. This is Spine's `bvec_step` / `nsq_bvec_step` /
`tail_bound` with `tEval · μ` replaced by `wInner · g` (the proofs carry over verbatim: nothing in them uses that the
test function is a product `μ^{⊗}`).

Proof plan.
1. `bG t k := wInner (ψ t k) (prodG ℓ g λ t)`. Step: `bG (t+1) k' = ∑_k bG t k · coreG … k k'`
   (`hrep`, `prodG` at `t+1` splits over `Fin.append` (`Fin.append_left`/`Fin.append_right` as `castAdd`/`natAdd`),
   `Fintype.sum_prod_type`, `Fin.appendEquiv`-style reindexing `(Fin a → ι) × (Fin b → ι) ≃ (Fin (a+b) → ι)`;
   for ONZ `ψ t` use `onz_proj_append` to rewrite the core).
2. `nsq (bG (t+1)) ≤ frob (coreG …) · nsq (bG t)` (`nsq_mulVec_le_frob`, GoodTail).
3. Final block: `T (u ++ v) = ∑_k ψ D k u z_k v` (`onz_proj_append` with `hT`), so
   `lamG = ∑_k bG D k ⟨z_k, gF λ⟩`; Cauchy-Schwarz (`Finset.inner_mul_le_norm_mul_norm`).
4. Chain the steps by induction on `D` and take square roots (`Real.sqrt_le_sqrt`, `Real.sqrt_mul`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pure algebra: a double sum over `u, v` of a product of two pairings factors over the index `k`. -/
private theorem fx_alg {α β : Type*} [Fintype α] [Fintype β] {s : ℕ}
    (A : Fin s → α → ℝ) (P : α → ℝ) (B : Fin s → β → ℝ) (G : β → ℝ) :
    ∑ u : α, ∑ v : β, (∑ k, A k u * B k v) * (P u * G v)
      = ∑ k, (∑ u, A k u * P u) * (∑ v, B k v * G v) := by
  calc ∑ u : α, ∑ v : β, (∑ k, A k u * B k v) * (P u * G v)
      = ∑ u : α, ∑ v : β, ∑ k, A k u * P u * (B k v * G v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ u : α, ∑ k, ∑ v : β, A k u * P u * (B k v * G v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ k, ∑ u : α, ∑ v : β, A k u * P u * (B k v * G v) := Finset.sum_comm
    _ = ∑ k, (∑ u, A k u * P u) * (∑ v, B k v * G v) :=
        Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul_sum]

/-- Cauchy-Schwarz in the form `|∑_k x_k y_k| ≤ ‖x‖ ‖y‖` (with `nsq` the squared norm). -/
private theorem fx_cs {s : ℕ} (x y : Fin s → ℝ) :
    |∑ k, x k * y k| ≤ Real.sqrt (nsq x) * Real.sqrt (nsq y) := by
  have h : (∑ k, x k * y k) ^ 2 ≤ nsq x * nsq y := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  calc |∑ k, x k * y k| = Real.sqrt ((∑ k, x k * y k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (nsq x * nsq y) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (nsq x) * Real.sqrt (nsq y) :=
        Real.sqrt_mul (Finset.sum_nonneg fun k _ => sq_nonneg _) _

/-- The squared Frobenius norm is nonnegative. -/
private theorem fx_frob_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ frob A := by
  unfold frob
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

/-- One matrix step on coefficient vectors: `nsq (x ↦ M^T x) ≤ frob M · nsq x`. -/
private theorem fx_nsq_step {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → ℝ) :
    nsq (fun k' => ∑ k, x k * M k k') ≤ frob M * nsq x := by
  have hfun : (fun k' => ∑ k, x k * M k k') = Matrix.mulVec M.transpose x := by
    funext k'
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hfrob : frob M.transpose = frob M := by
    simp only [frob, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [hfun, ← hfrob]
  exact nsq_mulVec_le_frob _ _

/-- One train step: the block coefficients `⟨ψ_{t+1,k'}, prodG (t+1)⟩` are the core applied to `⟨ψ_{t,k}, prodG t⟩`. -/
private theorem fx_step {nb s : ℕ} {ℓ : ℕ → ℕ} (t : ℕ)
    (g : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ) (asg : Fin nb → ι)
    (ψ0 : Fin s → (Fin (pl ℓ t) → ι) → ℝ) (ψ1 : Fin s → (Fin (pl ℓ (t + 1)) → ι) → ℝ)
    (hψ0 : IsONZ ψ0)
    (hrep : ∀ k' : Fin s, ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, ψ1 k' (Fin.append u v) = ∑ k, ψ0 k u * R k v) (k' : Fin s) :
    wInner (ψ1 k') (prodG ℓ g asg (t + 1))
      = ∑ k, wInner (ψ0 k) (prodG ℓ g asg t)
          * coreG (a := pl ℓ t) (b := ℓ (t + 1)) ψ0 ψ1 (g (t + 1) asg) k k' := by
  have hp : ∀ (u : Fin (pl ℓ t) → ι) (v : Fin (ℓ (t + 1)) → ι),
      prodG ℓ g asg (t + 1) (Fin.append u v) = prodG ℓ g asg t u * g (t + 1) asg v := by
    intro u v
    simp only [prodG, Fin.append_left, Fin.append_right]
  have h1 : ∀ u v, ψ1 k' (Fin.append u v)
      = ∑ k, ψ0 k u * coreT (a := pl ℓ t) (b := ℓ (t + 1)) ψ0 ψ1 k k' v :=
    fun u v => onz_proj_append hψ0 (ψ1 k') (hrep k') u v
  calc wInner (ψ1 k') (prodG ℓ g asg (t + 1))
      = ∑ u : Fin (pl ℓ t) → ι, ∑ v : Fin (ℓ (t + 1)) → ι,
          ψ1 k' (Fin.append u v) * (prodG ℓ g asg t u * g (t + 1) asg v) := by
        unfold wInner
        refine (sum_append (a := pl ℓ t) (b := ℓ (t + 1))
          (fun w => ψ1 k' w * prodG ℓ g asg (t + 1) w)).trans ?_
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [hp]
    _ = ∑ u : Fin (pl ℓ t) → ι, ∑ v : Fin (ℓ (t + 1)) → ι,
          (∑ k, ψ0 k u * coreT (a := pl ℓ t) (b := ℓ (t + 1)) ψ0 ψ1 k k' v)
            * (prodG ℓ g asg t u * g (t + 1) asg v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [h1 u v]
    _ = ∑ k, (∑ u, ψ0 k u * prodG ℓ g asg t u)
          * (∑ v, coreT (a := pl ℓ t) (b := ℓ (t + 1)) ψ0 ψ1 k k' v * g (t + 1) asg v) :=
        fx_alg (fun k u => ψ0 k u) (prodG ℓ g asg t)
          (fun k v => coreT (a := pl ℓ t) (b := ℓ (t + 1)) ψ0 ψ1 k k' v) (g (t + 1) asg)
    _ = ∑ k, wInner (ψ0 k) (prodG ℓ g asg t)
          * coreG (a := pl ℓ t) (b := ℓ (t + 1)) ψ0 ψ1 (g (t + 1) asg) k k' :=
        Finset.sum_congr rfl fun k _ => rfl

/-- The final block contraction is the coefficient vector of the last level paired with `⟨z_k, gF⟩`. -/
private theorem fx_final {nb s : ℕ} (ℓ : ℕ → ℕ) (D b : ℕ)
    (g : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ) (gF : (Fin nb → ι) → (Fin b → ι) → ℝ)
    (asg : Fin nb → ι) (ψD : Fin s → (Fin (pl ℓ D) → ι) → ℝ) (hψD : IsONZ ψD)
    (T : (Fin (pl ℓ D + b) → ι) → ℝ)
    (hT : ∃ Q : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ k, ψD k u * Q k v) :
    lamG ℓ D b g gF asg T = ∑ k, wInner (ψD k) (prodG ℓ g asg D)
      * wInner (fun v => ∑ u, ψD k u * T (Fin.append u v)) (gF asg) := by
  have h1 : ∀ u v, T (Fin.append u v) = ∑ k, ψD k u * ∑ u', ψD k u' * T (Fin.append u' v) :=
    fun u v => onz_proj_append hψD T hT u v
  calc lamG ℓ D b g gF asg T
      = ∑ u : Fin (pl ℓ D) → ι, ∑ v : Fin b → ι,
          T (Fin.append u v) * (prodG ℓ g asg D u * gF asg v) := by
        unfold lamG
        refine (sum_append (a := pl ℓ D) (b := b)
          (fun w => T w * prodG ℓ g asg D (fun i => w (Fin.castAdd b i))
            * gF asg (fun i => w (Fin.natAdd (pl ℓ D) i)))).trans ?_
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          simp only [Fin.append_left, Fin.append_right, mul_assoc]
    _ = ∑ u : Fin (pl ℓ D) → ι, ∑ v : Fin b → ι,
          (∑ k, ψD k u * ∑ u', ψD k u' * T (Fin.append u' v)) * (prodG ℓ g asg D u * gF asg v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [h1 u v]
    _ = ∑ k, (∑ u, ψD k u * prodG ℓ g asg D u)
          * (∑ v, (∑ u', ψD k u' * T (Fin.append u' v)) * gF asg v) :=
        fx_alg (fun k u => ψD k u) (prodG ℓ g asg D)
          (fun k v => ∑ u', ψD k u' * T (Fin.append u' v)) (gF asg)
    _ = ∑ k, wInner (ψD k) (prodG ℓ g asg D)
          * wInner (fun v => ∑ u, ψD k u * T (Fin.append u v)) (gF asg) :=
        Finset.sum_congr rfl fun k _ => rfl

theorem fix_train {nb s D b : ℕ} (ℓ : ℕ → ℕ) (ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ)
    (hON : ∀ t ≤ D, IsONZ (ψ t))
    (hrep : ∀ t < D, ∀ k' : Fin s, ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, ψ (t + 1) k' (Fin.append u v) = ∑ k, ψ t k u * R k v)
    (g : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ) (gF : (Fin nb → ι) → (Fin b → ι) → ℝ)
    (asg : Fin nb → ι) (T : (Fin (pl ℓ D + b) → ι) → ℝ)
    (hT : ∃ Q : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ k, ψ D k u * Q k v) :
    |lamG ℓ D b g gF asg T| ≤
      Real.sqrt (nsq (fun k => wInner (ψ 0 k) (g 0 asg))) *
        (∏ t ∈ range D, Real.sqrt (frob (coreG (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (g (t + 1) asg)))) *
        Real.sqrt (nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v)) (gF asg))) := by
  -- block coefficients `⟨ψ n k, prodG n⟩` after `n` train steps, bounded by the product of core norms
  -- abbreviation for the per-block factor `√(frob core_t)`
  set F : ℕ → ℝ := fun t => Real.sqrt (frob (coreG (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1))
    (g (t + 1) asg))) with hF
  -- block coefficients `⟨ψ n k, prodG n⟩` after `n` train steps, bounded by the product of core norms
  have hchain : ∀ n, n ≤ D →
      nsq (fun k => wInner (ψ n k) (prodG ℓ g asg n))
        ≤ (∏ t ∈ range n, F t) ^ 2 * nsq (fun k => wInner (ψ 0 k) (g 0 asg)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.range_zero, Finset.prod_empty, one_pow, one_mul]
      exact le_rfl
    | succ n ih =>
      intro hn
      have hfun : (fun k' => wInner (ψ (n + 1) k') (prodG ℓ g asg (n + 1)))
          = fun k' => ∑ k, wInner (ψ n k) (prodG ℓ g asg n)
              * coreG (a := pl ℓ n) (b := ℓ (n + 1)) (ψ n) (ψ (n + 1)) (g (n + 1) asg) k k' :=
        funext fun k' => fx_step n g asg (ψ n) (ψ (n + 1)) (hON n (by omega)) (hrep n (by omega)) k'
      have hFn : F n ^ 2 = frob (coreG (a := pl ℓ n) (b := ℓ (n + 1)) (ψ n) (ψ (n + 1)) (g (n + 1) asg)) :=
        Real.sq_sqrt (fx_frob_nonneg _)
      calc nsq (fun k => wInner (ψ (n + 1) k) (prodG ℓ g asg (n + 1)))
          = nsq (fun k' => ∑ k, wInner (ψ n k) (prodG ℓ g asg n)
              * coreG (a := pl ℓ n) (b := ℓ (n + 1)) (ψ n) (ψ (n + 1)) (g (n + 1) asg) k k') :=
            congrArg nsq hfun
        _ ≤ frob (coreG (a := pl ℓ n) (b := ℓ (n + 1)) (ψ n) (ψ (n + 1)) (g (n + 1) asg))
              * nsq (fun k => wInner (ψ n k) (prodG ℓ g asg n)) :=
            fx_nsq_step _ _
        _ ≤ frob (coreG (a := pl ℓ n) (b := ℓ (n + 1)) (ψ n) (ψ (n + 1)) (g (n + 1) asg))
              * ((∏ t ∈ range n, F t) ^ 2 * nsq (fun k => wInner (ψ 0 k) (g 0 asg))) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (fx_frob_nonneg _)
        _ = (∏ t ∈ range (n + 1), F t) ^ 2 * nsq (fun k => wInner (ψ 0 k) (g 0 asg)) := by
            rw [Finset.prod_range_succ, mul_pow, hFn]
            ring
  have hP0 : 0 ≤ ∏ t ∈ range D, F t :=
    Finset.prod_nonneg fun t _ => Real.sqrt_nonneg _
  -- the last block coefficient norm, through the chain
  have hbG : Real.sqrt (nsq (fun k => wInner (ψ D k) (prodG ℓ g asg D)))
      ≤ (∏ t ∈ range D, F t) * Real.sqrt (nsq (fun k => wInner (ψ 0 k) (g 0 asg))) := by
    calc Real.sqrt (nsq (fun k => wInner (ψ D k) (prodG ℓ g asg D)))
        ≤ Real.sqrt ((∏ t ∈ range D, F t) ^ 2 * nsq (fun k => wInner (ψ 0 k) (g 0 asg))) :=
          Real.sqrt_le_sqrt (hchain D le_rfl)
      _ = Real.sqrt ((∏ t ∈ range D, F t) ^ 2)
            * Real.sqrt (nsq (fun k => wInner (ψ 0 k) (g 0 asg))) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (∏ t ∈ range D, F t) * Real.sqrt (nsq (fun k => wInner (ψ 0 k) (g 0 asg))) := by
          rw [Real.sqrt_sq hP0]
  rw [fx_final ℓ D b g gF asg (ψ D) (hON D le_rfl) T hT]
  refine le_trans (fx_cs _ _) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hbG (Real.sqrt_nonneg _)) ?_
  exact le_of_eq (by ring)

end GwExponent.Algebra
