-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDeg
import GwExponent.Algebra.CutSplit

/-!
# The diagonal two-point form of a cut term (package `CircBDiag`)

For a tensor `T` on words `κ → ι'`, a cut `A ⊆ κ` and `π : ι' → ι` (for copy circuits `π = Prod.fst`):
* `diagB π A T x x = tEval T (sgn ∘ x ∘ π)` (the cube function of the term after setting all copies equal);
* two-point Walsh inversion `B x x' = ∑_{S,S'} walsh2 B S S' χ_S(x) χ_{S'}(x')`;
* if `T` has flattening rank `≤ R` across `A` (`CutRankLE A R T`), then the Walsh matrix of `diagB π A T` is a sum of
  `R` products `a_r(S) b_r(S')` with `a_r` supported on `|S| ≤ |A|` and `b_r` on `|S'| ≤ |Aᶜ|`.
This is CANCEL Thm B's `B_κ = ∑_r α_r ⊗ β_r` with `deg α_r ≤ |A_κ|`, `deg β_r ≤ |B_κ|`.
Source: CANCEL.md sect. 3, Thm B ("Diagonal" bullet and the first two lines of the proof).

Proof plan.
1. `diagB_diag`: `tEval_eq_flat` (CutSplit) with `y = sgn ∘ x ∘ π`; unfold `diagB`; `ring`.
2. `walsh2_inversion`: `walsh_inversion` (CutWalshMul) in `x'` for fixed `x`, then in `x` for the function
   `x ↦ walsh (B x ·) S'` (unfold `walsh2`), `Finset.sum_mul`, `Finset.sum_comm`, `ring`.
3. `walsh2_lowRank`: `flat_of_cutRank` (CutSplit) gives `u r a`, `v r b` with `flat = ∑_r u r a * v r b`. Put
   `α_r x = ∑_a u r a ∏_c sgn (x (π (a c)))`, `β_r x' = ∑_b v r b ∏_c sgn (x' (π (b c)))`; then
   `diagB π A T x x' = ∑_r α_r x * β_r x'` (`Finset.sum_mul_sum`, `Finset.sum_comm`). `walsh2` of this is
   `∑_r walsh α_r S * walsh β_r S'` (`walsh_sum`, `walsh_smul` twice, in the right order). Take
   `a r = walsh α_r`, `b r = walsh β_r`; supports: `degLE_sum`, `degLE_smul`, `degLE_prod_sgn` (CircBDeg) with
   `Fintype.card (SideA A) = A.card` (`card_sideA`) and `card_sideB`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ι' κ : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]

/-- `diagB` evaluated on the diagonal is the polynomial `tEval` at the signs `sgn ∘ x ∘ π`. -/
theorem diagB_diag (π : ι' → ι) (A : Finset κ) (T : (κ → ι') → ℝ) (x : ι → Bool) :
    diagB π A T x x = tEval T (fun z => sgn (x (π z))) := by
  exact (tEval_eq_flat A T (fun z => sgn (x (π z)))).symm

/-- Two-point Walsh inversion: `B x x' = ∑_{S,S'} walsh2 B S S' χ_S(x) χ_{S'}(x')`. -/
theorem walsh2_inversion (B : (ι → Bool) → (ι → Bool) → ℝ) (x x' : ι → Bool) :
    B x x' = ∑ S : Finset ι, ∑ S' : Finset ι, walsh2 B S S' * chi S x * chi S' x' := by
  have h1 : ∀ S' : Finset ι, walsh (fun y => B x y) S' = ∑ S : Finset ι, walsh2 B S S' * chi S x :=
    fun S' => walsh_inversion (fun z => walsh (fun y => B z y) S') x
  calc B x x' = ∑ S' : Finset ι, walsh (fun y => B x y) S' * chi S' x' :=
        walsh_inversion (fun y => B x y) x'
    _ = ∑ S' : Finset ι, ∑ S : Finset ι, walsh2 B S S' * chi S x * chi S' x' := by
        refine Finset.sum_congr rfl fun S' _ => ?_
        rw [h1 S', Finset.sum_mul]
    _ = ∑ S : Finset ι, ∑ S' : Finset ι, walsh2 B S S' * chi S x * chi S' x' := Finset.sum_comm

/-! ### Private helpers for `walsh2_lowRank` -/

/-- The row-`A` factor `α(x) = ∑_a u(a) ∏_{c ∈ A} sgn (x (π (a c)))` of a low-rank term. -/
private noncomputable def cbdi_alpha (π : ι' → ι) (A : Finset κ) (u : (SideA A → ι') → ℝ)
    (x : ι → Bool) : ℝ :=
  ∑ a : SideA A → ι', u a * ∏ c : SideA A, sgn (x (π (a c)))

/-- The row-`Aᶜ` factor `β(x) = ∑_b v(b) ∏_{c ∉ A} sgn (x (π (b c)))` of a low-rank term. -/
private noncomputable def cbdi_beta (π : ι' → ι) (A : Finset κ) (v : (SideB A → ι') → ℝ)
    (x : ι → Bool) : ℝ :=
  ∑ b : SideB A → ι', v b * ∏ c : SideB A, sgn (x (π (b c)))

/-- `cbdi_alpha` has Walsh degree at most `|A|`: it is a sum of products of `|A|` coordinate signs. -/
private lemma cbdi_alpha_degLE (π : ι' → ι) (A : Finset κ) (u : (SideA A → ι') → ℝ) :
    DegLE (cbdi_alpha π A u) A.card := by
  have h := degLE_sum (Finset.univ : Finset (SideA A → ι'))
    (F := fun a x => u a * ∏ c : SideA A, sgn (x (π (a c))))
    (d := Fintype.card (SideA A))
    (fun a _ => degLE_smul (u a) (degLE_prod_sgn (fun c : SideA A => π (a c))))
  rw [card_sideA] at h
  exact h

/-- `cbdi_beta` has Walsh degree at most `|Aᶜ|`. -/
private lemma cbdi_beta_degLE (π : ι' → ι) (A : Finset κ) (v : (SideB A → ι') → ℝ) :
    DegLE (cbdi_beta π A v) Aᶜ.card := by
  have h := degLE_sum (Finset.univ : Finset (SideB A → ι'))
    (F := fun b x => v b * ∏ c : SideB A, sgn (x (π (b c))))
    (d := Fintype.card (SideB A))
    (fun b _ => degLE_smul (v b) (degLE_prod_sgn (fun c : SideB A => π (b c))))
  rw [card_sideB] at h
  exact h

/-- Diagonal two-point form of a rank-`R` cut term as a sum of `R` products `α_r(x) β_r(x')`. -/
private lemma cbdi_diag (π : ι' → ι) (A : Finset κ) (T : (κ → ι') → ℝ) {R : ℕ}
    (u : Fin R → (SideA A → ι') → ℝ) (v : Fin R → (SideB A → ι') → ℝ)
    (huv : ∀ a b, flat A T a b = ∑ r, u r a * v r b) (x x' : ι → Bool) :
    diagB π A T x x' = ∑ r, cbdi_alpha π A (u r) x * cbdi_beta π A (v r) x' := by
  unfold diagB cbdi_alpha cbdi_beta
  calc _ = ∑ a : SideA A → ι', ∑ b : SideB A → ι', ∑ r : Fin R,
          (u r a * ∏ c : SideA A, sgn (x (π (a c)))) *
            (v r b * ∏ c : SideB A, sgn (x' (π (b c)))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [huv a b, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
    _ = ∑ a : SideA A → ι', ∑ r : Fin R, ∑ b : SideB A → ι', (u r a *
            ∏ c : SideA A, sgn (x (π (a c)))) * (v r b * ∏ c : SideB A, sgn (x' (π (b c)))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ r : Fin R, ∑ a : SideA A → ι', ∑ b : SideB A → ι', (u r a *
            ∏ c : SideA A, sgn (x (π (a c)))) * (v r b * ∏ c : SideB A, sgn (x' (π (b c)))) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => (Finset.sum_mul_sum _ _ _ _).symm

/-- The Walsh matrix of the diagonal two-point form is `∑_r (walsh α_r)(S) (walsh β_r)(S')`. -/
private lemma cbdi_walsh2 (π : ι' → ι) (A : Finset κ) (T : (κ → ι') → ℝ) {R : ℕ}
    (u : Fin R → (SideA A → ι') → ℝ) (v : Fin R → (SideB A → ι') → ℝ)
    (huv : ∀ a b, flat A T a b = ∑ r, u r a * v r b) (S S' : Finset ι) :
    walsh2 (diagB π A T) S S' =
      ∑ r, walsh (cbdi_alpha π A (u r)) S * walsh (cbdi_beta π A (v r)) S' := by
  have hinner : ∀ x : ι → Bool, walsh (fun x' => diagB π A T x x') S' =
      ∑ r, cbdi_alpha π A (u r) x * walsh (cbdi_beta π A (v r)) S' := by
    intro x
    have hfun : (fun x' => diagB π A T x x') =
        fun x' => ∑ r, cbdi_alpha π A (u r) x * cbdi_beta π A (v r) x' :=
      funext fun x' => cbdi_diag π A T u v huv x x'
    rw [hfun, walsh_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [walsh_smul]
  have hfun2 : (fun x => walsh (fun x' => diagB π A T x x') S') =
      fun x => ∑ r, walsh (cbdi_beta π A (v r)) S' * cbdi_alpha π A (u r) x := by
    funext x
    rw [hinner x]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  unfold walsh2
  rw [hfun2, walsh_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [walsh_smul]
  ring

theorem walsh2_lowRank (π : ι' → ι) (A : Finset κ) {R : ℕ} {T : (κ → ι') → ℝ}
    (hT : CutRankLE A R T) :
    ∃ a b : Fin R → Finset ι → ℝ,
      (∀ r S, A.card < S.card → a r S = 0) ∧ (∀ r S, Aᶜ.card < S.card → b r S = 0) ∧
        ∀ S S', walsh2 (diagB π A T) S S' = ∑ r, a r S * b r S' := by
  obtain ⟨u, v, huv⟩ := flat_of_cutRank A hT
  refine ⟨fun r S => walsh (cbdi_alpha π A (u r)) S, fun r S => walsh (cbdi_beta π A (v r)) S,
    ?_, ?_, ?_⟩
  · intro r S hS
    exact cbdi_alpha_degLE π A (u r) S hS
  · intro r S hS
    exact cbdi_beta_degLE π A (v r) S hS
  · intro S S'
    exact cbdi_walsh2 π A T u v huv S S'

end GwExponent.Algebra
