-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: Vandermonde lower bound on a piece (`YbVandLB`)

Mathematics. On `yePiece 0 1 2 R c δ` (`k = 3`): `D = t₁ - t₀ ∈ [R, 2R]`, `α = t₂ - t₀`, `β = t₁ - t₂`, `α + β = D`,
`d = min(α, β) ∈ [δR, 2δR]`. Then `αβ = min(α,β) · max(α,β) ≥ d · D/2`, so
`|V| = D α β ≥ D² d / 2 ≥ R² · δR / 2 = δR³/2`. (Brief, item 2; checked numerically, minimum ratio 1.0046 at `δ = 1/2`.)

Proof plan (about 40 lines). Unfold `yePiece`, `yeNearDist`, `ybVand`; `obtain` the conjuncts. `hd : δ * R ≤ α ∧ δ * R ≤ β`
(`le_min_iff.1`). `ybVand t = -(D * α * β)` (`ring`), so `|ybVand t| = D * α * β` (`abs_neg`, `abs_of_nonneg`,
positivity from `hd`, `0 < δ * R`). Case `α ≤ β` (`le_total`): `β ≥ D/2`, so `α β ≥ δR · D/2`; case `β ≤ α`: symmetric.
Then `D α β ≥ D · δR · D/2 ≥ R · δR · R/2` by `nlinarith [mul_le_mul ...]` (or `gcongr` twice with `R ≤ D`).
-/

namespace GwExponent.Algebra

/-- AM-GM type bound: if `a ≤ α`, `a ≤ β` and `α + β = D`, then `a D ≤ 2 α β`. -/
private lemma yb_prod_ge {a α β D : ℝ} (hsum : α + β = D) (ha : a ≤ α) (hb : a ≤ β) (h0 : 0 ≤ a) :
    a * D ≤ 2 * (α * β) := by
  subst hsum
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α) (sub_nonneg.2 hb),
    mul_nonneg (by linarith : (0 : ℝ) ≤ β) (sub_nonneg.2 ha)]

/-- On a `k = 3` piece, `|V(t)| ≥ δR³/2`. -/
theorem yb_vand_lb {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {t : Fin 3 → ℝ}
    (ht : t ∈ yePiece (0 : Fin 3) 1 2 R c δ) : δ * R ^ 3 / 2 ≤ |ybVand t| := by
  obtain ⟨hord, hD1, -, -, -, -, hlo, -⟩ := ht
  obtain ⟨h02, h21⟩ := hord 2
  have hlo' : δ * R ≤ min (t 2 - t 0) (t 1 - t 2) := hlo
  obtain ⟨hα, hβ⟩ := le_min_iff.1 hlo'
  have hδR : 0 < δ * R := mul_pos hδ hR
  have hδR0 : 0 ≤ δ * R := hδR.le
  have hD0 : 0 ≤ t 1 - t 0 := by linarith
  have hprod : δ * R * (t 1 - t 0) ≤ 2 * ((t 2 - t 0) * (t 1 - t 2)) :=
    yb_prod_ge (by ring) hα hβ hδR0
  have hV : ybVand t = -((t 1 - t 0) * ((t 2 - t 0) * (t 1 - t 2))) := by
    unfold ybVand; ring
  have hnn : 0 ≤ (t 1 - t 0) * ((t 2 - t 0) * (t 1 - t 2)) :=
    mul_nonneg hD0 (mul_nonneg (by linarith) (by linarith))
  have hsq : R ^ 2 ≤ (t 1 - t 0) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hD1) (by linarith : (0 : ℝ) ≤ (t 1 - t 0) + R)]
  rw [hV, abs_neg, abs_of_nonneg hnn]
  nlinarith [mul_le_mul_of_nonneg_left hprod hD0, mul_le_mul_of_nonneg_left hsq hδR0]

end GwExponent.Algebra
