-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSymT
import GwExponent.Algebra.CircSpan

/-!
# Linear combinations of decompositions in a circuit's own spaces (package `TorusLin`)

Source: DEBORDER.md Thm 2 (b) proof ("`t_σ := ∑_q δ^q t_{q,σ}` is feasible, with cost `≤ ∑_q δ^q ν(P^{(q)})`"),
Thm 1 (b) proof ("scale by `δ^i`, add, and use the triangle inequality; Sym is linear").

Statements (circuit `C`, degree `j`, depth `d`; `AllDecomp` of part Nu: `P = Sym(∑_{c ∈ Ch_d(j)} t_c)`, `t_c ∈ V_c(C)`).
* `torus_ownSpace_lin`: `V_c(C)` is closed under finite linear combinations.
* `torus_allDecomp_lin`: decompositions of `P_q` of cost `M_q` give one of `∑_q a_q P_q` of cost `∑_q |a_q| M_q`.
* `torus_allDecomp_mono`, `torus_allDecomp_congr`, `torus_allDecomp_zero`: larger cost, pointwise equal tensor, `P = 0`.

Proof plan.
* `ownSpace_lin`: `ownSpace` is `InSpan …`; `inSpan_sum` with, for each `q`, `inSpan_mul_left`/`inSpan_mul_right`
  by the constant function `fun _ => a q` (`RowsDep ∅`, trivially; disjoint from anything), then `inSpan_congr`
  (`mul_comm`).
* `allDecomp_lin`: `choose! t ht using h` (per `q ∈ s` a family `t q : chains → tensor`); new family
  `c ↦ fun w => ∑_{q ∈ s} a q * t q c w`. Membership: `torus_ownSpace_lin`. Identity: `nu_symT_finsum` twice
  (sum over `c`, then over `q`), `Finset.sum_comm`, `symT` of `a * F` is `a * symT F` (`symT`, `Finset.mul_sum`,
  `mul_div_assoc`). Cost: `nu_tNorm_finsum_le`, `nu_tNorm_smul`, `Finset.sum_comm`, `Finset.mul_sum`,
  `mul_le_mul_of_nonneg_left` (`abs_nonneg`).
* `mono`: same witness, `le_trans`. `congr`: same witness, rewrite. `zero`: `t = 0`, `symT 0 = 0`
  (`Finset.sum_const_zero`, `zero_div`), `inSpan_zero`, `tNorm 0 = 0` (`Real.sqrt_zero`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- `symT` commutes with a constant factor: `Sym (a · F) = a · Sym F` pointwise. -/
private theorem symT_smul_apply (a : ℝ) (F : (Fin j → ι) → ℝ) (w : Fin j → ι) :
    symT (fun w' => a * F w') w = a * symT F w := by
  unfold symT
  rw [← mul_div_assoc, Finset.mul_sum]

theorem torus_ownSpace_lin (C : Circuit ι) (c : List (Finset (Fin j))) {α : Type*} (s : Finset α)
    (a : α → ℝ) (T : α → (Fin j → ι) → ℝ) (hT : ∀ q ∈ s, ownSpace C c (T q)) :
    ownSpace C c (fun w => ∑ q ∈ s, a q * T q w) := by
  unfold ownSpace at hT ⊢
  have hq : ∀ q ∈ s, InSpan (fun h _ => bondGen C (c.headD ∅) c.tail h) C.size (c.headD ∅)
      (fun w => a q * T q w) := fun q hq =>
    inSpan_mul_left _ (hT q hq) (B := ∅) (G := fun _ => a q) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  exact inSpan_sum _ s (fun q w => a q * T q w) hq

theorem torus_allDecomp_lin (C : Circuit ι) {d : ℕ} {α : Type*} (s : Finset α) (a : α → ℝ)
    (P : α → (Fin j → ι) → ℝ) (M : α → ℝ) (h : ∀ q ∈ s, AllDecomp C j d (P q) (M q)) :
    AllDecomp C j d (fun w => ∑ q ∈ s, a q * P q w) (∑ q ∈ s, |a q| * M q) := by
  unfold AllDecomp at h ⊢
  choose! t ht using h
  refine ⟨fun c w => ∑ q ∈ s, a q * t q c w, ?_, ?_, ?_⟩
  · intro c hc
    exact torus_ownSpace_lin C c s a (fun q w => t q c w) (fun q hq => (ht q hq).1 c hc)
  · intro w
    have hL : ∀ q ∈ s, a q * P q w = ∑ c ∈ chains j d, a q * symT (t q c) w := fun q hq => by
      rw [(ht q hq).2.1 w, nu_symT_finsum, Finset.mul_sum]
    have hR : ∀ c : List (Finset (Fin j)),
        symT (fun w' => ∑ q ∈ s, a q * t q c w') w = ∑ q ∈ s, a q * symT (t q c) w := fun c => by
      rw [nu_symT_finsum]
      exact Finset.sum_congr rfl fun q _ => symT_smul_apply _ _ _
    calc ∑ q ∈ s, a q * P q w
        = ∑ q ∈ s, ∑ c ∈ chains j d, a q * symT (t q c) w := Finset.sum_congr rfl hL
      _ = ∑ c ∈ chains j d, ∑ q ∈ s, a q * symT (t q c) w := Finset.sum_comm
      _ = symT (fun w' => ∑ c ∈ chains j d, ∑ q ∈ s, a q * t q c w') w := by
          rw [nu_symT_finsum]
          exact Finset.sum_congr rfl fun c _ => (hR c).symm
  · calc ∑ c ∈ chains j d, tNorm (fun w => ∑ q ∈ s, a q * t q c w)
        ≤ ∑ c ∈ chains j d, ∑ q ∈ s, |a q| * tNorm (t q c) := Finset.sum_le_sum fun c _ =>
          (nu_tNorm_finsum_le s (fun q w => a q * t q c w)).trans
            (le_of_eq (Finset.sum_congr rfl fun q _ => nu_tNorm_smul _ _))
      _ = ∑ q ∈ s, |a q| * ∑ c ∈ chains j d, tNorm (t q c) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]
      _ ≤ ∑ q ∈ s, |a q| * M q := Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_left (ht q hq).2.2 (abs_nonneg _)

theorem torus_allDecomp_mono (C : Circuit ι) {d : ℕ} {P : (Fin j → ι) → ℝ} {N N' : ℝ} (hNN : N ≤ N')
    (h : AllDecomp C j d P N) : AllDecomp C j d P N' := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, h2, h3.trans hNN⟩

theorem torus_allDecomp_congr (C : Circuit ι) {d : ℕ} {P P' : (Fin j → ι) → ℝ} {N : ℝ}
    (hP : ∀ w, P w = P' w) (h : AllDecomp C j d P N) : AllDecomp C j d P' N := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, fun w => (hP w).symm.trans (h2 w), h3⟩

theorem torus_allDecomp_zero (C : Circuit ι) (d : ℕ) : AllDecomp C j d (fun _ => 0) 0 := by
  refine ⟨fun _ _ => 0, fun c _ => ?_, fun w => ?_, ?_⟩
  · unfold ownSpace
    exact inSpan_zero _ _ _
  · simp [symT]
  · simp [tNorm, tNormSq]

end GwExponent.Algebra
