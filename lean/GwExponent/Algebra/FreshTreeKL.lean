-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeLR
import GwExponent.Algebra.FreshLinCond
import GwExponent.Algebra.FreshLogMoment
import GwExponent.Streaming.InfoBound

/-!
# The per-epoch reverse-KL bound (package `FreshTreeKL`)

Source: FRESH.md, proof: "Consequently the reverse KL of this transition, averaged over a uniform label, is at
most `C (Λ (S+1) + q β⁴ E₀ τ)`." Here with explicit constants and `log |O|` (nats) in place of `S + 1`:

  `(1/|Θ|) ∑_θ KL(law₀ T ‖ law_{μ_θ} T) ≤ 8 Λ log |O| + 1216 q β⁴ E₀ τ`,

for every decision tree `T : QTree ι O` that never re-reads, has depth `≤ q` (`1 ≤ q`), and means `|μ_θ j| ≤ β ≤ 1/2`
with `q β² ≤ 1/4`, `Λ` an operator-norm bound for the label-averaged second moments (as in `weak_block`).

Statements.
* `kl_tree_le_single`: for one label,
  `KL ≤ 4 ∑_t tLaw₀(t) (∑_j μ_j a_j(t))² + 1216 q β⁴ nR T`, `a_j(t) = condE0 T.eval (sgn ∘ (· j)) t`.
* `kl_tree_avg`: the averaged bound above.

Proof plan.
* `kl_tree_le_single`: `kl_tree_eq_phi`; for each `t` with nonempty fibre apply `BKA.phi_fiber_bound` with
  `S = fibre`, `w = nullLaw`, `L x = pathLR μ (T.path x)`, `u x = pathLin μ (T.path x)`, `R = L - 1 - u`
  (positivity of `L` as in `FreshTreeLR`); empty fibres contribute `0` (`tLaw = 0`). Sum over `t`:
  the first term is `4 ∑_t tLaw₀(t) condE0(u)(t)²` (`(∑ w u)²/m = m (∑ w u / m)²`, `BKA.sq_div_eq`) and
  `condE0(u) = ∑_j μ_j a_j` (`FreshLinCond.condE0_pathLin`); the second and third terms sum over all fibres to
  `4 E₀ R² ≤ 16 q β⁴ nR` (`expect_resid_tree`) and `4 E₀ (log L)⁴ ≤ 1200 q β⁴ nR`
  (`expect_log_pathLR_four`), using `∑_t ∑_{x ∈ fibre t} = ∑_x` (`Finset.sum_fiberwise`).
  Copy the per-fibre bookkeeping from the proof of `Streaming.block_kl` (`hfib`, `Streaming/BlockKL.lean`
  l. 703-774), which has exactly this shape with `blockLR` in place of `pathLR`.
* `kl_tree_avg`: sum `kl_tree_le_single` over `θ`, divide by `|Θ| > 0`; exchange `∑_θ ∑_t`
  (`Finset.sum_comm`); for each `t` apply `hΛ` to `a(t)`; then `Streaming.info_bound`
  (`∑_t tLaw₀(t) ∑_j a_j(t)² ≤ 2 log |O|`) and `Λ ≥ 0`; constants `4 · Λ · 2 = 8 Λ`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]

omit [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O] in
/-- A path likelihood ratio is positive when every `|μ j| ≤ 1/2`. -/
private lemma pathLR_pos (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (p : List (ι × Bool)) :
    0 < pathLR μ p := by
  unfold pathLR
  apply List.prod_pos
  intro a ha
  obtain ⟨jb, _, rfl⟩ := List.mem_map.mp ha
  exact BKA.one_add_mul_sgn_pos (hμ jb.1) jb.2

omit [Fintype O] in
/-- Per-fibre Jensen bound for `φ(Z)` on the fibre `H = t`: the summand of `kl_tree_le_single`.
The linear part is `condE0 (pathLin μ ∘ path)`, rewritten by `condE0_pathLin`, and the remainder
and quartic terms are the fibre sums of `nullLaw · R²` and `nullLaw · (log L)⁴`. -/
private lemma fibre_bound_tree (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (T : QTree ι O)
    (hT : ∀ x, (T.reads x).Nodup) (t : O) :
    tLaw nullLaw T.eval t *
        (condE0 T.eval (fun x => pathLR μ (T.path x)) t - 1 -
          Real.log (condE0 T.eval (fun x => pathLR μ (T.path x)) t)) ≤
      4 * (tLaw nullLaw T.eval t *
          (∑ j, μ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2) +
        4 * (∑ x ∈ univ.filter (fun x : ι → Bool => T.eval x = t),
          nullLaw x * (pathLR μ (T.path x) - 1 - pathLin μ (T.path x)) ^ 2) +
        4 * (∑ x ∈ univ.filter (fun x : ι → Bool => T.eval x = t),
          nullLaw x * (Real.log (pathLR μ (T.path x))) ^ 4) := by
  rw [← condE0_pathLin μ T hT t]
  rcases (univ.filter (fun x : ι → Bool => T.eval x = t)).eq_empty_or_nonempty with hS | hS
  · have h0 : tLaw nullLaw T.eval t = 0 := by
      unfold tLaw
      rw [hS]
      simp
    rw [h0]
    simp [hS]
  · have key := BKA.phi_fiber_bound (univ.filter (fun x : ι → Bool => T.eval x = t)) nullLaw
      (fun x _ => BKA.nullLaw_pos x) (fun x => pathLR μ (T.path x))
      (fun x => pathLin μ (T.path x))
      (fun x => pathLR μ (T.path x) - 1 - pathLin μ (T.path x))
      (fun x _ => pathLR_pos μ hμ _) (fun x _ => by ring) hS
    have hne : tLaw nullLaw T.eval t ≠ 0 :=
      (Finset.sum_pos (fun x _ => BKA.nullLaw_pos x) hS).ne'
    have hsq : tLaw nullLaw T.eval t * (condE0 T.eval (fun x => pathLin μ (T.path x)) t) ^ 2 =
        (∑ x ∈ univ.filter (fun x : ι → Bool => T.eval x = t),
          nullLaw x * pathLin μ (T.path x)) ^ 2 / tLaw nullLaw T.eval t :=
      (BKA.sq_div_eq _ (tLaw nullLaw T.eval t) hne).symm
    rw [hsq]
    exact key

/-- Integrated fibre sums: `∑_t ∑_{x ∈ fibre t} nullLaw x · f x = E₀ f`. -/
private lemma fibre_sum_eq (T : QTree ι O) (f : (ι → Bool) → ℝ) :
    ∑ t, ∑ x ∈ univ.filter (fun x : ι → Bool => T.eval x = t), nullLaw x * f x =
      GwExponent.Streaming.expect nullLaw f := by
  unfold GwExponent.Streaming.expect
  exact Finset.sum_fiberwise _ _ _

theorem kl_tree_le_single (μ : ι → ℝ) {β : ℝ} (hμ : ∀ j, |μ j| ≤ β) (hβ : β ≤ 1 / 2) {q : ℕ}
    (T : QTree ι O) (hT : ∀ x, (T.reads x).Nodup) (hq : T.depth ≤ q) (hq1 : 1 ≤ q)
    (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) :
    klFin (T.law (fun _ => 0)) (T.law μ) ≤
      4 * ∑ t, tLaw nullLaw T.eval t * (∑ j, μ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2 +
        1216 * q * β ^ 4 * T.nR := by
  have hμ2 : ∀ j, |μ j| ≤ 1 / 2 := fun j => (hμ j).trans hβ
  rw [kl_tree_eq_phi μ hμ2 T hT]
  have hsum := Finset.sum_le_sum
    (fun t (_ : t ∈ (univ : Finset O)) => fibre_bound_tree μ hμ2 T hT t)
  have hfinal : ∑ t, (4 * (tLaw nullLaw T.eval t *
          (∑ j, μ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2) +
        4 * (∑ x ∈ univ.filter (fun x : ι → Bool => T.eval x = t),
          nullLaw x * (pathLR μ (T.path x) - 1 - pathLin μ (T.path x)) ^ 2) +
        4 * (∑ x ∈ univ.filter (fun x : ι → Bool => T.eval x = t),
          nullLaw x * (Real.log (pathLR μ (T.path x))) ^ 4)) =
      4 * ∑ t, tLaw nullLaw T.eval t * (∑ j, μ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2 +
        4 * GwExponent.Streaming.expect nullLaw (fun x => (pathLR μ (T.path x) - 1 - pathLin μ (T.path x)) ^ 2) +
        4 * GwExponent.Streaming.expect nullLaw (fun x => Real.log (pathLR μ (T.path x)) ^ 4) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, fibre_sum_eq T (fun x => (pathLR μ (T.path x) - 1 - pathLin μ (T.path x)) ^ 2),
      fibre_sum_eq T (fun x => Real.log (pathLR μ (T.path x)) ^ 4)]
  rw [hfinal] at hsum
  have hR := expect_resid_tree μ hμ T hT hq hqβ
  have hL := expect_log_pathLR_four μ hμ hβ T hT hq hq1 hqβ
  linarith [hsum, hR, hL]

theorem kl_tree_avg {Θ : Type*} [Fintype Θ] [Nonempty Θ] (μ : Θ → ι → ℝ) {β : ℝ}
    (hμ : ∀ θ j, |μ θ j| ≤ β) (hβ : β ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    {q : ℕ} (T : QTree ι O) (hT : ∀ x, (T.reads x).Nodup) (hq : T.depth ≤ q) (hq1 : 1 ≤ q)
    (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) :
    (∑ θ, klFin (T.law (fun _ => 0)) (T.law (μ θ))) / Fintype.card Θ ≤
      8 * Λ * Real.log (Fintype.card O) + 1216 * q * β ^ 4 * T.nR := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hsingle : ∀ θ, klFin (T.law (fun _ => 0)) (T.law (μ θ)) ≤
      4 * ∑ t, tLaw nullLaw T.eval t * (∑ j, μ θ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2 +
        1216 * q * β ^ 4 * T.nR :=
    fun θ => kl_tree_le_single (μ θ) (hμ θ) hβ T hT hq hq1 hqβ
  have hsum1 : ∑ θ, klFin (T.law (fun _ => 0)) (T.law (μ θ)) ≤
      ∑ θ, (4 * ∑ t, tLaw nullLaw T.eval t * (∑ j, μ θ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2 +
        1216 * q * β ^ 4 * T.nR) :=
    Finset.sum_le_sum (fun θ _ => hsingle θ)
  have hsum2 : ∑ θ, (4 * ∑ t, tLaw nullLaw T.eval t * (∑ j, μ θ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2 +
        1216 * q * β ^ 4 * T.nR) =
      4 * ∑ t, ∑ θ, tLaw nullLaw T.eval t * (∑ j, μ θ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2 +
        Fintype.card Θ * (1216 * q * β ^ 4 * T.nR) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  -- per-epoch Λ bound for each label-sum, weighted by the null mass of the fibre
  have hkey : ∀ t, ∑ θ, (∑ j, μ θ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2 ≤
      Fintype.card Θ * (Λ * ∑ j, condE0 T.eval (fun x => sgn (x j)) t ^ 2) := by
    intro t
    have h := hΛ (fun j => condE0 T.eval (fun x => sgn (x j)) t)
    rw [div_le_iff₀ hN] at h
    linarith [h]
  have hX : ∑ t, ∑ θ, tLaw nullLaw T.eval t * (∑ j, μ θ j * condE0 T.eval (fun x => sgn (x j)) t) ^ 2 ≤
      ∑ t, tLaw nullLaw T.eval t * (Fintype.card Θ * (Λ * ∑ j, condE0 T.eval (fun x => sgn (x j)) t ^ 2)) := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [← Finset.mul_sum]
    have ht : 0 ≤ tLaw nullLaw T.eval t := Finset.sum_nonneg (fun x _ => (BKA.nullLaw_pos x).le)
    exact mul_le_mul_of_nonneg_left (hkey t) ht
  have hinfo := info_bound T.eval
  have hX2 : ∑ t, tLaw nullLaw T.eval t * (Fintype.card Θ * (Λ * ∑ j, condE0 T.eval (fun x => sgn (x j)) t ^ 2)) =
      Fintype.card Θ * Λ * ∑ t, tLaw nullLaw T.eval t * ∑ j, condE0 T.eval (fun x => sgn (x j)) t ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  have hX3 : Fintype.card Θ * Λ * ∑ t, tLaw nullLaw T.eval t * ∑ j, condE0 T.eval (fun x => sgn (x j)) t ^ 2 ≤
      Fintype.card Θ * Λ * (2 * Real.log (Fintype.card O)) :=
    mul_le_mul_of_nonneg_left hinfo (mul_nonneg hN.le hΛ0)
  rw [div_le_iff₀ hN]
  linarith [hsum1, hsum2, hX, hX2, hX3]

end QTree

end GwExponent.Algebra
