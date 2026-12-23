-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulDefs
import GwExponent.Algebra.NuSymT

/-!
# Sums of feasible decompositions (package `EulAssemble`, CONJS Thm 1' (iv))

Source: CONJS.md Thm 1' (iv): `t_σ := ∑_π t^π_σ` is feasible for `ν_C(∑_π E(π))` with cost `≤ ∑_π cost_π`.

Statements.
* `eul_ownSpace_zero`, `eul_ownSpace_add`, `eul_ownSpace_finsum`: `V_c` is a subspace (closure under `0`, `+`, finite sums).
* `eul_assemble`: `(∀ b ∈ B, OwnDecomp C j d (P b) (c b))` ⇒ `OwnDecomp C j d (∑_b P b) (∑_b c b)`.

Proof plan.
* `ownSpace`: unfold `ownSpace InSpan`; witnesses `Q = 0`, `Q₁ + Q₂`, `∑ Q_b` (`RowsDep` of sums: `Finset.sum_congr`);
  `Finset.sum_add_distrib`, `mul_add`, `Finset.mul_sum`, `Finset.sum_comm`. `finsum` by `Finset.induction_on`.
* `eul_assemble`: `classical`; `choose!` the witnesses `t b` (from the membership-guarded hypothesis, `Finset` version:
  first turn `h` into `∀ b, b ∈ B → …` and use `choose! t ht using h`); set `t' σ := ∑_{b ∈ B} t b σ`.
  Membership: `eul_ownSpace_finsum`. Equation: `nu_symT_finsum` and `Finset.sum_comm`. Cost: `nu_tNorm_finsum_le`,
  `Finset.sum_comm`, `Finset.sum_le_sum`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The zero tensor lies in the own space `V_c` (witness `Q = 0`). -/
theorem eul_ownSpace_zero (C : Circuit ι) {j : ℕ} (c : List (Finset (Fin j))) :
    ownSpace C c (fun _ => 0) := by
  unfold ownSpace InSpan RowsDep
  exact ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun _ => by simp⟩

/-- `V_c` is closed under addition (witnesses add pointwise; `RowsDep` is preserved). -/
theorem eul_ownSpace_add (C : Circuit ι) {j : ℕ} (c : List (Finset (Fin j))) {T T' : (Fin j → ι) → ℝ}
    (hT : ownSpace C c T) (hT' : ownSpace C c T') : ownSpace C c (fun w => T w + T' w) := by
  unfold ownSpace InSpan RowsDep at *
  obtain ⟨Q, hQ, hTQ⟩ := hT
  obtain ⟨Q', hQ', hTQ'⟩ := hT'
  refine ⟨fun h w => Q h w + Q' h w, fun h w w' hw => ?_, fun w => ?_⟩
  · simp only [hQ h w w' hw, hQ' h w w' hw]
  · simp only [hTQ w, hTQ' w, ← Finset.sum_add_distrib, mul_add]

/-- `V_c` is closed under finite sums (witnesses are summed over `B`). -/
theorem eul_ownSpace_finsum (C : Circuit ι) {j : ℕ} (c : List (Finset (Fin j))) {α : Type*} (B : Finset α)
    (T : α → (Fin j → ι) → ℝ) (hT : ∀ b ∈ B, ownSpace C c (T b)) : ownSpace C c (fun w => ∑ b ∈ B, T b w) := by
  unfold ownSpace InSpan RowsDep at *
  choose! Q hQ hTQ using hT
  refine ⟨fun h w => ∑ b ∈ B, Q b h w, fun h w w' hw => ?_, fun w => ?_⟩
  · exact Finset.sum_congr rfl fun b hb => hQ b hb h w w' hw
  · dsimp only
    rw [Finset.sum_congr rfl fun b hb => hTQ b hb w]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm

/-- Sum of decompositions: the witnesses `t b` are summed over `b ∈ B`, the costs add up. -/
theorem eul_assemble (C : Circuit ι) {j d : ℕ} {α : Type*} (B : Finset α) (P : α → (Fin j → ι) → ℝ) (c : α → ℝ)
    (h : ∀ b ∈ B, OwnDecomp C j d (P b) (c b)) :
    OwnDecomp C j d (fun w => ∑ b ∈ B, P b w) (∑ b ∈ B, c b) := by
  classical
  unfold OwnDecomp at *
  choose! t ht using h
  refine ⟨fun σ w => ∑ b ∈ B, t b σ w, fun σ hσ => ?_, fun w => ?_, ?_⟩
  · exact eul_ownSpace_finsum C _ B (fun b w => t b σ w) fun b hb => (ht b hb).1 σ hσ
  · have key : ∀ b ∈ B, ∀ w, P b w = symT (fun w' => ∑ σ ∈ shapes j d, t b σ w') w :=
      fun b hb => (ht b hb).2.1
    calc ∑ b ∈ B, P b w
        = ∑ b ∈ B, symT (fun w' => ∑ σ ∈ shapes j d, t b σ w') w :=
          Finset.sum_congr rfl fun b hb => key b hb w
      _ = symT (fun w' => ∑ σ ∈ shapes j d, ∑ b ∈ B, t b σ w') w := by
          rw [← nu_symT_finsum]
          congr 1
          funext w'
          exact Finset.sum_comm
  · calc ∑ σ ∈ shapes j d, tNorm (fun w => ∑ b ∈ B, t b σ w)
        ≤ ∑ σ ∈ shapes j d, ∑ b ∈ B, tNorm (t b σ) :=
          Finset.sum_le_sum fun σ _ => nu_tNorm_finsum_le B (fun b => t b σ)
      _ = ∑ b ∈ B, ∑ σ ∈ shapes j d, tNorm (t b σ) := Finset.sum_comm
      _ ≤ ∑ b ∈ B, c b := Finset.sum_le_sum fun b hb => (ht b hb).2.2

end GwExponent.Algebra
