-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs
import GwExponent.Algebra.ValWalshOrth
import GwExponent.Algebra.DbarGraph

/-!
# Xd: the Walsh coefficients of the sign-matrix determinant (package `XdBase`)

Source: MSR.md sect. 3 ("det_j (coefficients sign σ) ... matching-full"); CONJD.md sect. 1 (`det_j = ∑_σ sgn(σ) x^σ`).
On the sign cube, `det (sgn x(e(a,c)))` is the multilinear polynomial `∑_σ sign σ ∏_i x_{e(σ i, i)}`, so its Walsh
coefficient at `S` is `sign σ` if `S = e(graph σ)` and `0` otherwise.

Statements.
* `xd_detFn_expand`: `xdDetFn e x = ∑_σ sign σ · χ_{e(graph σ)}(x)`.
* `xd_walsh_detFn`: `walsh (xdDetFn e) S = ∑_σ [S = e(graph σ)] sign σ`.
* `xd_matchFull_det`: `XdMatchFull e (xdDetFn e)`.

Proof plan (about 100 lines).
* `xd_detFn_expand`: `unfold xdDetFn xdY; rw [Matrix.det_apply]`; termwise: `Units.smul_def`/`zsmul_eq_mul`
  (`(sign σ : ℤ) • r = (sign σ : ℝ) * r`, `Int.cast` of `±1`), and
  `∏ i, sgn (x (e (σ i, i))) = chi ((dbarGraph σ).map e) x`: `unfold chi dbarGraph`, `Finset.prod_map`,
  `Finset.prod_image` (the map `i ↦ (σ i, i)` is injective: second component).
* `xd_walsh_detFn`: rewrite the function with `funext xd_detFn_expand`, then `walsh_sum` (ValWalshOrth),
  `walsh_smul` (as `fun x => r * chi T x`), `walsh_chi`; `mul_ite`, `mul_one`, `mul_zero`.
* `xd_matchFull_det`: `intro S _; rw [xd_walsh_detFn]`. (→) if no `σ` has `S = e(graph σ)`, every summand is `0`.
  (←) for `S = e(graph σ0)`, `Finset.sum_eq_single σ0`: other `σ` give `e(graph σ) ≠ e(graph σ0)`
  (`Finset.map_inj`, `dbarGraph_injective`); the value `(sign σ0 : ℝ) = ±1 ≠ 0` (`Int.units_eq_one_or`, casts).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_detFn_expand (e : DLet J ↪ ι) (x : ι → Bool) :
    xdDetFn e x = ∑ σ : Equiv.Perm (Fin J),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * chi ((dbarGraph σ).map e) x := by
  unfold xdDetFn xdY
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : ∏ i, sgn (x (e (σ i, i))) = chi ((dbarGraph σ).map e) x := by
    unfold chi dbarGraph
    rw [Finset.prod_map, Finset.prod_image (fun i _ j _ hij => congrArg Prod.snd hij)]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [h]

theorem xd_walsh_detFn (e : DLet J ↪ ι) (S : Finset ι) :
    walsh (xdDetFn e) S = ∑ σ : Equiv.Perm (Fin J),
      if S = (dbarGraph σ).map e then (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) else 0 := by
  have hf : xdDetFn e = fun x => ∑ σ : Equiv.Perm (Fin J),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * chi ((dbarGraph σ).map e) x :=
    funext (xd_detFn_expand e)
  rw [hf]
  simp only [walsh_sum, walsh_smul, walsh_chi]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

theorem xd_matchFull_det (e : DLet J ↪ ι) : XdMatchFull e (xdDetFn e) := by
  unfold XdMatchFull
  intro S _
  rw [xd_walsh_detFn]
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    apply h
    exact Finset.sum_eq_zero fun σ _ => if_neg (hne σ)
  · rintro ⟨σ0, hσ0⟩
    rw [Finset.sum_eq_single σ0]
    · rw [if_pos hσ0]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h | h <;> simp [h]
    · intro σ _ hne
      rw [if_neg]
      intro hS
      exact hne (dbarGraph_injective (Finset.map_inj.1 (hS.symm.trans hσ0)))
    · intro h
      exact absurd (Finset.mem_univ σ0) h

end GwExponent.Algebra
