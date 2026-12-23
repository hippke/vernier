-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeKL
import GwExponent.Algebra.FreshKLChain

/-!
# Chain over epochs (package `FreshEpochKL`)

Source: FRESH.md, proof, last paragraph: "Sum by the reverse KL chain rule for the sequence of boundary states.
... The total number of fresh probes is at most `2n` even if many epochs are partially filled. The total remainder is
therefore `O(q β⁴ n)`."

Statements (`M : EpochMachine ι St`, `Fresh p`, `EpochDepth q`, `1 ≤ q`, `|μ_θ| ≤ β ≤ 1/2`, `q β² ≤ 1/4`, `hΛ`):
* `fresh_mono`: `Fresh p → p' ≤ p → Fresh p'`.
* `epoch_nodup`: for `e < p` and every input `x₀`, the epoch program started from the reachable boundary state
  `M.run e x₀` never re-reads (on any input).
* `law_tree_succ`: the boundary states form a Markov chain in the fresh semantics:
  `law (tree (e+1)) s' = ∑_s law (tree e) s · law (epoch e s) s'`.
* `nR_tree_le_card`: `nR (tree p) ≤ |ι|` (at most `|ι|` fresh reads in total).
* `epoch_kl`: `(1/|Θ|) ∑_θ KL(law₀ (tree p) ‖ law_θ (tree p)) ≤ 8 Λ p log |St| + 1216 q β⁴ nR (tree p)`.

Proof plan.
* `fresh_mono`: induction on `p - p'`; `tree (e+1) = (tree e).bind _`, `QTree.nodup_bind_left`.
* `epoch_nodup`: `Fresh (e+1)` (`fresh_mono`), `tree (e+1) = (tree e).bind (M.epoch e)`,
  `QTree.nodup_bind_right` with `x₀` (`M.run e x₀ = (tree e).eval x₀` by definition).
* `law_tree_succ`: `FreshLawBind.law_bind`.
* `nR_tree_le_card`: `FreshLogMoment.expect_length_eq` (nodup from `Fresh p`) and pointwise
  `(reads).length ≤ Fintype.card ι` (`List.Nodup.length_le_card`); `expect nullLaw` of a bounded function
  (`BKA.nullLaw_sum`, `BKA.nullLaw_pos`).
* `epoch_kl`: induction on `p` (with `fresh_mono`). `p = 0`: `tree 0` is a leaf, both laws are the same point
  mass, `klFin = 0` (`law_leaf`, `Real.log_one`/`div_self`), and `nR = 0`. Step `e → e+1`: rewrite both laws with
  `law_tree_succ` and apply `kl_comp_le` with `p = law₀ (tree e)`, `q = law_θ (tree e)`, `K s = law₀ (epoch e s)`,
  `L s = law_θ (epoch e s)` (nonnegativity `law_nonneg`, rows `sum_law`, absolute continuity `law_abs_cont`).
  Average over `θ` (`Finset.sum_comm`, `Finset.sum_div`); for `s` with `law₀ (tree e) s > 0` there is `x₀` with
  `M.run e x₀ = s` (`law_eq_tLaw`, `tLaw` positive ⇒ fibre nonempty), so `epoch_nodup` and
  `FreshTreeKL.kl_tree_avg` apply to `M.epoch e s` (depth `≤ q` by `EpochDepth`); for `law₀ = 0` the term is `0`.
  Then `∑_s law₀(tree e) s · (8 Λ log|St| + 1216 q β⁴ nR (epoch e s)) = 8 Λ log|St| + 1216 q β⁴ (nR (tree (e+1)) -
  nR (tree e))` (`sum_law`, `FreshLawBind.nR_bind`). Add to the IH (`push_cast`, `ring`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The finite divergence of a vector from itself vanishes (`0 log (0/0) = 0`, `x log 1 = 0` otherwise). -/
private lemma klFin_self_zero {A : Type*} [Fintype A] (p : A → ℝ) : klFin p p = 0 := by
  unfold klFin
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases eq_or_ne (p a) 0 with h | h
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

namespace EpochMachine

variable {ι St : Type*} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]

/-- Freshness is inherited by every earlier prefix: `tree (e+1)` is `(tree e).bind _`, so the reads of
`tree e` are a prefix of the reads of `tree (e+1)` (`QTree.nodup_bind_left`). -/
theorem fresh_mono (M : EpochMachine ι St) {p p' : ℕ} (h : p' ≤ p) (hF : M.Fresh p) :
    M.Fresh p' := by
  have step : ∀ e, M.Fresh (e + 1) → M.Fresh e := fun e hF' =>
    QTree.nodup_bind_left (M.tree e) (M.epoch e) hF'
  have key : ∀ k, M.Fresh (p' + k) → M.Fresh p' := by
    intro k
    induction k with
    | zero => exact fun h0 => h0
    | succ k ih => exact fun h1 => ih (step (p' + k) h1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact key k hF

/-- Within a fresh prefix, the epoch after `e < p` never re-reads a bit, from any reachable state. -/
theorem epoch_nodup (M : EpochMachine ι St) {p : ℕ} (hF : M.Fresh p) {e : ℕ} (he : e < p)
    (x₀ : ι → Bool) : ∀ y, ((M.epoch e (M.run e x₀)).reads y).Nodup := by
  have hF1 : M.Fresh (e + 1) := fresh_mono M (Nat.succ_le_of_lt he) hF
  exact QTree.nodup_bind_right (M.tree e) (M.epoch e) hF1 x₀

/-- The boundary-state law after `e + 1` epochs is the Markov composition of the law after `e` epochs
with the epoch kernel (`QTree.law_bind`). -/
theorem law_tree_succ (M : EpochMachine ι St) (μ : ι → ℝ) (e : ℕ) (s' : St) :
    (M.tree (e + 1)).law μ s' = ∑ s, (M.tree e).law μ s * (M.epoch e s).law μ s' := by
  exact QTree.law_bind μ (M.tree e) (M.epoch e) s'

/-- In a fresh prefix at most `|ι|` bits are read in expectation under the null law. -/
theorem nR_tree_le_card (M : EpochMachine ι St) {p : ℕ} (hF : M.Fresh p) :
    (M.tree p).nR ≤ Fintype.card ι := by
  rw [← QTree.expect_length_eq (M.tree p) hF]
  have hc : GwExponent.Streaming.expect (nullLaw (ι := ι)) (fun _ => (Fintype.card ι : ℝ)) =
      Fintype.card ι :=
    BKA.expect_const _
  rw [← hc]
  unfold GwExponent.Streaming.expect
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (BKA.nullLaw_pos x).le
  show (((M.tree p).reads x).length : ℝ) ≤ (Fintype.card ι : ℝ)
  have hl : ((M.tree p).reads x).length ≤ Fintype.card ι := (hF x).length_le_card
  exact_mod_cast hl

theorem epoch_kl (M : EpochMachine ι St) {p q : ℕ} (hF : M.Fresh p) (hD : M.EpochDepth q)
    (hq1 : 1 ≤ q) {Θ : Type*} [Fintype Θ] [Nonempty Θ] (μ : Θ → ι → ℝ) {β : ℝ}
    (hμ : ∀ θ j, |μ θ j| ≤ β) (hβ : β ≤ 1 / 2) (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2) :
    (∑ θ, klFin ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ))) / Fintype.card Θ ≤
      8 * Λ * p * Real.log (Fintype.card St) + 1216 * q * β ^ 4 * (M.tree p).nR := by
  have hc0 : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.2 Fintype.card_pos
  have hμ1 : ∀ θ j, |μ θ j| ≤ 1 := fun θ j => (hμ θ j).trans (by linarith)
  have hμh : ∀ θ j, |μ θ j| ≤ 1 / 2 := fun θ j => (hμ θ j).trans hβ
  revert hF
  induction p with
  | zero =>
    intro _
    -- `tree 0` is a leaf: both laws are the same point mass, the divergence vanishes
    have e : ∀ ν : ι → ℝ, (M.tree 0).law ν = fun b => if M.init = b then 1 else 0 :=
      fun ν => funext fun b => QTree.law_leaf ν M.init b
    have hn : (M.tree 0).nR = 0 := rfl
    simp [e, hn, klFin_self_zero]
  | succ p ih =>
    intro hF
    have hFp : M.Fresh p := fresh_mono M (Nat.le_succ p) hF
    have IH := ih hFp
    -- Step 1: the reverse-KL chain rule for the epoch transition, label by label
    have hstep : ∀ θ, klFin ((M.tree (p + 1)).law (fun _ => 0)) ((M.tree (p + 1)).law (μ θ)) ≤
        klFin ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ)) +
          ∑ s, (M.tree p).law (fun _ => 0) s *
            klFin ((M.epoch p s).law (fun _ => 0)) ((M.epoch p s).law (μ θ)) := by
      intro θ
      have hc := kl_comp_le ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ))
        (fun s => (M.epoch p s).law (fun _ => 0)) (fun s => (M.epoch p s).law (μ θ))
        (fun s => QTree.law_nonneg _ (fun _ => by norm_num) _ s)
        (fun s => QTree.law_nonneg _ (hμ1 θ) _ s)
        (fun s b => QTree.law_nonneg _ (fun _ => by norm_num) _ b)
        (fun s b => QTree.law_nonneg _ (hμ1 θ) _ b)
        (fun s h => QTree.law_abs_cont (μ θ) (hμh θ) _ s h)
        (fun s b h => QTree.law_abs_cont (μ θ) (hμh θ) _ b h)
        (fun s => QTree.sum_law _ _)
      have e1 : ∀ ν : ι → ℝ, (M.tree (p + 1)).law ν =
          fun b => ∑ s, (M.tree p).law ν s * (M.epoch p s).law ν b :=
        fun ν => funext fun b => QTree.law_bind ν (M.tree p) (M.epoch p) b
      rw [e1 (fun _ => 0), e1 (μ θ)]
      exact hc
    -- Step 2: sum over labels and exchange the sums
    have hsum := Finset.sum_le_sum (fun θ (_ : θ ∈ (univ : Finset Θ)) => hstep θ)
    rw [Finset.sum_add_distrib] at hsum
    have hswap : ∑ θ, ∑ s, (M.tree p).law (fun _ => 0) s *
          klFin ((M.epoch p s).law (fun _ => 0)) ((M.epoch p s).law (μ θ)) =
        ∑ s, (M.tree p).law (fun _ => 0) s *
          ∑ θ, klFin ((M.epoch p s).law (fun _ => 0)) ((M.epoch p s).law (μ θ)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [hswap] at hsum
    -- Step 3: for each boundary state `s`, the label-averaged epoch divergence is bounded
    have hterm : ∀ s, (M.tree p).law (fun _ => 0) s *
        ((∑ θ, klFin ((M.epoch p s).law (fun _ => 0)) ((M.epoch p s).law (μ θ))) /
          Fintype.card Θ) ≤
        (M.tree p).law (fun _ => 0) s *
          (8 * Λ * Real.log (Fintype.card St) + 1216 * q * β ^ 4 * (M.epoch p s).nR) := by
      intro s
      rcases eq_or_lt_of_le (QTree.law_nonneg (fun _ => (0 : ℝ)) (fun _ => by norm_num)
          (M.tree p) s) with h0 | hpos
      · rw [← h0]
        simp
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        -- a positive null mass means the state `s` is reached by some input `x₀`
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, (M.tree p).eval x₀ = s := by
          by_contra hne
          simp only [not_exists] at hne
          have hz : (M.tree p).law (fun _ => 0) s = 0 := by
            rw [QTree.law_eq_tLaw (fun _ => (0 : ℝ)) (M.tree p) hFp s]
            unfold tLaw
            exact Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 (hne x)
          linarith
        have hnd : ∀ y, ((M.epoch p s).reads y).Nodup := by
          subst hx₀
          exact epoch_nodup M hF (Nat.lt_succ_self p) x₀
        exact QTree.kl_tree_avg μ hμ hβ hΛ0 hΛ (M.epoch p s) hnd (hD p s) hq1 hqβ
    -- Step 4: the weighted sum of the bounds is the bound for the new tree
    have hdivs : (∑ s, (M.tree p).law (fun _ => 0) s *
          ∑ θ, klFin ((M.epoch p s).law (fun _ => 0)) ((M.epoch p s).law (μ θ))) /
          (Fintype.card Θ : ℝ) =
        ∑ s, (M.tree p).law (fun _ => 0) s *
          ((∑ θ, klFin ((M.epoch p s).law (fun _ => 0)) ((M.epoch p s).law (μ θ))) /
            Fintype.card Θ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => mul_div_assoc _ _ _
    have hsumY : ∑ s, (M.tree p).law (fun _ => 0) s *
        (8 * Λ * Real.log (Fintype.card St) + 1216 * q * β ^ 4 * (M.epoch p s).nR) =
        8 * Λ * Real.log (Fintype.card St) + 1216 * q * β ^ 4 *
          ∑ s, (M.tree p).law (fun _ => 0) s * (M.epoch p s).nR := by
      have h1 := QTree.sum_law (fun _ => (0 : ℝ)) (M.tree p)
      have h2 : ∑ s, (M.tree p).law (fun _ => 0) s *
          (1216 * q * β ^ 4 * (M.epoch p s).nR) =
          1216 * q * β ^ 4 * ∑ s, (M.tree p).law (fun _ => 0) s * (M.epoch p s).nR := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      have h3 : ∑ s, (M.tree p).law (fun _ => 0) s *
          (8 * Λ * Real.log (Fintype.card St) + 1216 * q * β ^ 4 * (M.epoch p s).nR) =
          (∑ s, (M.tree p).law (fun _ => 0) s) * (8 * Λ * Real.log (Fintype.card St)) +
          ∑ s, (M.tree p).law (fun _ => 0) s * (1216 * q * β ^ 4 * (M.epoch p s).nR) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h3, h2, h1, one_mul]
    have hnR : (M.tree (p + 1)).nR = (M.tree p).nR +
        ∑ s, (M.tree p).law (fun _ => 0) s * (M.epoch p s).nR :=
      QTree.nR_bind (M.tree p) (M.epoch p)
    -- Step 5: divide the labelled sum, then close with the induction hypothesis
    have hdiv : (∑ θ, klFin ((M.tree (p + 1)).law (fun _ => 0)) ((M.tree (p + 1)).law (μ θ))) /
        (Fintype.card Θ : ℝ) ≤
        ((∑ θ, klFin ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ))) +
          ∑ s, (M.tree p).law (fun _ => 0) s *
            ∑ θ, klFin ((M.epoch p s).law (fun _ => 0)) ((M.epoch p s).law (μ θ))) /
          (Fintype.card Θ : ℝ) :=
      div_le_div_of_nonneg_right hsum hc0.le
    rw [add_div, hdivs] at hdiv
    have hY := Finset.sum_le_sum (fun s (_ : s ∈ (univ : Finset St)) => hterm s)
    push_cast
    rw [hnR]
    linarith [hdiv, hY, hsumY, IH]

end EpochMachine

end GwExponent.Algebra
