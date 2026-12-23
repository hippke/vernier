-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeProj

/-!
# Tensor products of two spans (package `TreeKron`, TREE Lemma 2.1 (ii) for two children)

For ONZ families `ψ1` (on `Fin k1`) and `ψ2` (on `Fin k2`) and `z` on `Fin (k1 + k2)`, put
`M_ab = ∑_{v1,v2} ψ1_a(v1) ψ2_b(v2) z(v1 ++ v2)`.
* `kron_bessel`: `∑_{a,b} M_ab² ≤ ‖z‖²`.
* `kron_expand`: if `z ∈ span G1 ⊗ span G2` with `G_i ⊆ span ψ_i`, then `z(v1 ++ v2) = ∑_{a,b} M_ab ψ1_a(v1) ψ2_b(v2)`.

Proof plan. Bessel twice: for fixed `b` the slice `z_b(v1) = ∑_{v2} ψ2_b(v2) z(v1 ++ v2)` gives
`∑_a ⟨ψ1_a, z_b⟩² ≤ ‖z_b‖²` (`onz_coef_sq_le`); and `∑_b ‖z_b‖² = ∑_{v1} ∑_b ⟨ψ2_b, z(v1 ++ ·)⟩² ≤
∑_{v1} ‖z(v1 ++ ·)‖² = ‖z‖²` (`Finset.sum_comm`, `onz_coef_sq_le`, `tNormSq_append` of SpineWords).
Expansion: write `G1 g1 = ∑_a A1 g1 a ψ1_a`, `G2 g2 = ∑_b A2 g2 b ψ2_b` (`onz_expand`), so
`z(v1 ++ v2) = ∑_{a,b} N_ab ψ1_a(v1) ψ2_b(v2)`; computing `M_ab` from this representation gives `M_ab = N_ab`
for the nonzero `ψ`'s (ONZ orthogonality, `wInner`), and terms with `ψ1_a = 0` or `ψ2_b = 0` vanish on both sides.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Gram coefficient: if `g = ∑ c_a' ψ_a'`, then `⟨ψ_a, g⟩ = c_a ⟨ψ_a, ψ_a⟩`. -/
private theorem tk_gram {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) (a : Fin s)
    (c : Fin s → ℝ) (g : (Fin n → ι) → ℝ) (hg : ∀ w, g w = ∑ a', c a' * ψ a' w) :
    wInner (ψ a) g = c a * wInner (ψ a) (ψ a) := by
  have h1 : wInner (ψ a) g = ∑ a', c a' * wInner (ψ a) (ψ a') := by
    unfold wInner
    simp only [hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [h1, Finset.sum_eq_single a]
  · intro a' _ ha'
    rw [hψ.1 a a' (Ne.symm ha'), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

omit [DecidableEq ι] in
/-- In an ONZ family, `⟨ψ_a, ψ_a⟩ ψ_a = ψ_a` pointwise: a zero member vanishes identically. -/
private theorem tk_self_mul {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) (a : Fin s)
    (w : Fin n → ι) : wInner (ψ a) (ψ a) * ψ a w = ψ a w := by
  rcases hψ.2 a with h | h
  · have hsum : ∑ w', ψ a w' * ψ a w' = 0 := h
    have hz : ψ a w = 0 := by
      have hnn : ∀ w' ∈ (Finset.univ : Finset (Fin n → ι)), 0 ≤ ψ a w' * ψ a w' :=
        fun w' _ => mul_self_nonneg _
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum w (Finset.mem_univ w))
    rw [h, hz, mul_zero]
  · rw [h, one_mul]

/-- Exchange of four nested finite sums. -/
private theorem tk_swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ x, ∑ y, ∑ u, ∑ v, F x y u v = ∑ u, ∑ v, ∑ x, ∑ y, F x y u v := by
  calc ∑ x, ∑ y, ∑ u, ∑ v, F x y u v = ∑ x, ∑ u, ∑ y, ∑ v, F x y u v :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u, ∑ x, ∑ y, ∑ v, F x y u v := Finset.sum_comm
    _ = ∑ u, ∑ x, ∑ v, ∑ y, F x y u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ x, ∑ y, F x y u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm

omit [DecidableEq ι] in
/-- Bilinear expansion of a double sum over a product of two spans. -/
private theorem tk_bilin {k1 k2 : ℕ} (p : (Fin k1 → ι) → ℝ) (q : (Fin k2 → ι) → ℝ)
    (A : (Fin k1 → ι) → ℝ) (B : (Fin k2 → ι) → ℝ) (c : ℝ) :
    ∑ v1, ∑ v2, p v1 * q v2 * (c * A v1 * B v2) = c * (∑ v1, p v1 * A v1) * (∑ v2, q v2 * B v2) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => by ring

theorem kron_bessel {k1 k2 s : ℕ} {ψ1 : Fin s → (Fin k1 → ι) → ℝ} {ψ2 : Fin s → (Fin k2 → ι) → ℝ}
    (h1 : IsONZ ψ1) (h2 : IsONZ ψ2) (z : (Fin (k1 + k2) → ι) → ℝ) :
    ∑ a, ∑ b, (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2)) ^ 2
      ≤ tNormSq z := by
  -- Bessel in `a` for each slice `b`, then Bessel in `b` for each row `v1`.
  have hslice : ∀ b : Fin s, ∑ a, (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι,
      ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2)) ^ 2
      ≤ ∑ v1 : Fin k1 → ι, (∑ v2 : Fin k2 → ι, ψ2 b v2 * z (Fin.append v1 v2)) ^ 2 := by
    intro b
    have hM : ∀ a : Fin s, (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι,
        ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2))
        = wInner (ψ1 a) (fun v1 => ∑ v2 : Fin k2 → ι, ψ2 b v2 * z (Fin.append v1 v2)) := by
      intro a
      simp only [wInner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => by ring
    simp only [hM]
    exact onz_coef_sq_le h1 (fun v1 => ∑ v2 : Fin k2 → ι, ψ2 b v2 * z (Fin.append v1 v2))
  have hcol : ∀ v1 : Fin k1 → ι, ∑ b : Fin s, (∑ v2 : Fin k2 → ι, ψ2 b v2 * z (Fin.append v1 v2)) ^ 2
      ≤ ∑ v2 : Fin k2 → ι, z (Fin.append v1 v2) ^ 2 := by
    intro v1
    exact onz_coef_sq_le h2 (fun v2 => z (Fin.append v1 v2))
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun b _ => hslice b) ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun v1 _ => hcol v1) ?_
  exact le_of_eq (tNormSq_append z).symm

theorem kron_expand {k1 k2 s : ℕ} {ψ1 : Fin s → (Fin k1 → ι) → ℝ} {ψ2 : Fin s → (Fin k2 → ι) → ℝ}
    (h1 : IsONZ ψ1) (h2 : IsONZ ψ2) {G1 : Fin s → (Fin k1 → ι) → ℝ} {G2 : Fin s → (Fin k2 → ι) → ℝ}
    (hG1 : ∀ g, InSpanG ψ1 (G1 g)) (hG2 : ∀ g, InSpanG ψ2 (G2 g)) {z : (Fin (k1 + k2) → ι) → ℝ}
    (hz : InSpan2 G1 G2 z) (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    z (Fin.append v1 v2) = ∑ a, ∑ b,
      (∑ v1' : Fin k1 → ι, ∑ v2' : Fin k2 → ι, ψ1 a v1' * ψ2 b v2' * z (Fin.append v1' v2')) *
        ψ1 a v1 * ψ2 b v2 := by
  obtain ⟨Cf, hC⟩ := hz
  have hG1' : ∀ g : Fin s, ∃ c : Fin s → ℝ, ∀ w, G1 g w = ∑ a, c a * ψ1 a w := hG1
  have hG2' : ∀ g : Fin s, ∃ c : Fin s → ℝ, ∀ w, G2 g w = ∑ b, c b * ψ2 b w := hG2
  choose c1 hc1 using hG1'
  choose c2 hc2 using hG2'
  -- `z` in the coefficient basis `ψ1_a ⊗ ψ2_b` (all words).
  have hzexp : ∀ v1 v2, z (Fin.append v1 v2) = ∑ g1, ∑ g2, ∑ a, ∑ b,
      Cf g1 g2 * c1 g1 a * c2 g2 b * (ψ1 a v1 * ψ2 b v2) := by
    intro v1 v2
    rw [hC v1 v2]
    refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => ?_
    rw [hc1 g1 v1, hc2 g2 v2]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- The Gram form `M a b` of `z` against the ONZ pair equals the coefficient double sum.
  have hM : ∀ a b, (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2))
      = ∑ g1, ∑ g2, Cf g1 g2 * (c1 g1 a * wInner (ψ1 a) (ψ1 a)) * (c2 g2 b * wInner (ψ2 b) (ψ2 b)) := by
    intro a b
    have h1' : ∀ g1, ∑ v1 : Fin k1 → ι, ψ1 a v1 * G1 g1 v1 = c1 g1 a * wInner (ψ1 a) (ψ1 a) :=
      fun g1 => tk_gram h1 a (c1 g1) (G1 g1) (hc1 g1)
    have h2' : ∀ g2, ∑ v2 : Fin k2 → ι, ψ2 b v2 * G2 g2 v2 = c2 g2 b * wInner (ψ2 b) (ψ2 b) :=
      fun g2 => tk_gram h2 b (c2 g2) (G2 g2) (hc2 g2)
    calc ∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2)
        = ∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ∑ g1, ∑ g2,
            ψ1 a v1 * ψ2 b v2 * (Cf g1 g2 * G1 g1 v1 * G2 g2 v2) := by
          refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => ?_
          rw [hC v1 v2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g1 _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ g1, ∑ g2, ∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι,
            ψ1 a v1 * ψ2 b v2 * (Cf g1 g2 * G1 g1 v1 * G2 g2 v2) :=
          tk_swap4 (fun v1 v2 g1 g2 => ψ1 a v1 * ψ2 b v2 * (Cf g1 g2 * G1 g1 v1 * G2 g2 v2))
      _ = ∑ g1, ∑ g2, Cf g1 g2 * (c1 g1 a * wInner (ψ1 a) (ψ1 a)) * (c2 g2 b * wInner (ψ2 b) (ψ2 b)) := by
          refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => ?_
          rw [tk_bilin (ψ1 a) (ψ2 b) (G1 g1) (G2 g2) (Cf g1 g2), h1' g1, h2' g2]
  rw [hzexp v1 v2]
  refine (tk_swap4 (fun g1 g2 a b => Cf g1 g2 * c1 g1 a * c2 g2 b * (ψ1 a v1 * ψ2 b v2))).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hM a b]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => ?_
  have e1 := tk_self_mul h1 a v1
  have e2 := tk_self_mul h2 b v2
  linear_combination (-(Cf g1 g2 * c1 g1 a * c2 g2 b * ψ2 b v2)) * e1
    + (-(Cf g1 g2 * c1 g1 a * c2 g2 b * wInner (ψ1 a) (ψ1 a) * ψ1 a v1)) * e2

end GwExponent.Algebra
