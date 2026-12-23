-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.WeakBlock

/-!
# Label-averaged reverse KL of a rectangle transcript (package `PipeStreamKL`)

Source: the proof of `GwExponent.Streaming.weak_block` (`Streaming/WeakBlock.lean`, step `hKL` inside the private
`weak_block_aux_body`, lines 384-418). The public theorem `weak_block` states only an *acceptance gap* for a
label-independent function `g` of the transcript; its proof bounds the stronger quantity

  `(1/|Θ|) ∑_θ KL(P₀^H ‖ P_θ^H) ≤ 8 Λ log|T| + 116 ∑_b v_b²`,

which is exactly the reverse planted divergence `κ(H)` of COMPOSE Def. 1.1 (uniform prior, no coins). This package
re-exposes it as a public theorem (no new mathematics).

Proof plan. Copy from `Streaming/WeakBlock.lean` the private lemmas used by `hKL` (`one_add_mul_sgn_pos`,
`prodLaw_pos`, `nullLaw_pos`, `sum_prod_bool`, `sum_prodLaw`, `nullLaw_mul_blockLR`, `blockLR_pos`, `sum_fibre_comp`,
`tLaw_eq_zero_of_pos`, `sum_tLaw_null_one`, `sum_tLaw_one`, `sum_tLaw_condE0`, `condE0_pos`, `kl_pointwise`,
`sum_tLaw_blockLR_sub_one`, `klFin_eq_sum_blocks`, `block_energy`, `kl_blocks_le`; lines 31-350) under new private
names (or inside a `namespace PipeStreamKLAux`), then copy the `hKL` block verbatim (it uses the public
`block_kl` and `info_bound`) and divide by `|Θ| > 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helper lemmas (copies of the private lemmas of `Streaming/WeakBlock.lean`) -/

namespace PipeStreamKLAux

/-- A one-bit factor `1 + μ sgn b` is positive when `|μ| ≤ 1/2`. -/
private lemma one_add_mul_sgn_pos {μ : ℝ} (hμ : |μ| ≤ 1 / 2) (b : Bool) :
    0 < 1 + μ * sgn b := by
  have h := abs_le.mp hμ
  cases b <;> simp [sgn] <;> linarith [h.1, h.2]

/-- The product law of means `μ` is strictly positive when all `|μ j| ≤ 1/2`. -/
private lemma prodLaw_pos {μ : ι → ℝ} (hμ : ∀ j, |μ j| ≤ 1 / 2) (x : ι → Bool) :
    0 < prodLaw μ x :=
  Finset.prod_pos fun j _ => div_pos (one_add_mul_sgn_pos (hμ j) (x j)) two_pos

/-- The null law is strictly positive. -/
private lemma nullLaw_pos (x : ι → Bool) : 0 < nullLaw x :=
  prodLaw_pos (μ := fun _ : ι => (0 : ℝ)) (fun _ => by norm_num) x

/-- Sums of products of one-coordinate weights that sum to one per coordinate. -/
private lemma sum_prod_bool (f : ι → Bool → ℝ) (hf : ∀ j, f j true + f j false = 1) :
    ∑ x : ι → Bool, ∏ j, f j (x j) = 1 := by
  have h : ∏ j, ∑ b : Bool, f j b = ∑ x : ι → Bool, ∏ j, f j (x j) :=
    Fintype.prod_sum (fun j b => f j b)
  rw [← h]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  exact hf j

/-- Product laws sum to one, for any means. -/
private lemma sum_prodLaw (μ : ι → ℝ) : ∑ x, prodLaw μ x = 1 := by
  unfold prodLaw
  refine sum_prod_bool (fun j b => (1 + μ j * sgn b) / 2) fun j => ?_
  have h1 : sgn true = 1 := by simp [sgn]
  have h2 : sgn false = -1 := by simp [sgn]
  simp only [h1, h2]
  ring

/-- The null law times a block likelihood ratio is the product law with the means of the
coordinates outside the block switched off. -/
private lemma nullLaw_mul_blockLR (μ : ι → ℝ) (B : Finset ι) (x : ι → Bool) :
    nullLaw x * blockLR μ B x = prodLaw (fun j => if j ∈ B then μ j else 0) x := by
  unfold nullLaw prodLaw blockLR
  beta_reduce
  have hB : ∏ j ∈ B, (1 + μ j * sgn (x j)) = ∏ j, if j ∈ B then 1 + μ j * sgn (x j) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hB, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The block likelihood ratio is positive when all `|μ j| ≤ 1/2`. -/
private lemma blockLR_pos {μ : ι → ℝ} (hμ : ∀ j, |μ j| ≤ 1 / 2) (B : Finset ι) (x : ι → Bool) :
    0 < blockLR μ B x :=
  Finset.prod_pos fun j _ => one_add_mul_sgn_pos (hμ j) (x j)

/-- Summing over `x` is summing over the fibres of a transcript. -/
private lemma sum_fibre_comp {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T)
    (f : (ι → Bool) → ℝ) :
    ∑ x, f x = ∑ t, ∑ x ∈ univ.filter (fun x => H x = t), f x :=
  (Finset.sum_fiberwise univ H f).symm

/-- The transcript law of the null sums to one. -/
private lemma sum_tLaw_null_one {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T) :
    ∑ t, tLaw nullLaw H t = 1 :=
  (sum_fibre_comp H nullLaw).symm.trans (sum_prodLaw (fun _ : ι => (0 : ℝ)))

/-- The null conditional expectation, weighted by the transcript law, gives the null expectation. -/
private lemma sum_tLaw_condE0 {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T)
    (f : (ι → Bool) → ℝ) :
    ∑ t, tLaw nullLaw H t * condE0 H f t = ∑ x, nullLaw x * f x := by
  rw [sum_fibre_comp H (fun x => nullLaw x * f x)]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold condE0
  by_cases h : tLaw nullLaw H t = 0
  · have hz : ∀ x ∈ univ.filter (fun x => H x = t), nullLaw x = 0 := by
      unfold tLaw at h
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => (nullLaw_pos x).le)).mp h
    rw [h, zero_mul]
    exact (Finset.sum_eq_zero fun x hx => absurd (hz x hx) (nullLaw_pos x).ne').symm
  · rw [mul_div_cancel₀ _ h]

/-- The null conditional expectation of a positive function is positive on a non-null transcript. -/
private lemma condE0_pos {T : Type*} [DecidableEq T] (H : (ι → Bool) → T) {F : (ι → Bool) → ℝ}
    (hF : ∀ x, 0 < F x) (t : T) (hp : 0 < tLaw nullLaw H t) : 0 < condE0 H F t := by
  unfold condE0
  refine div_pos ?_ hp
  have hne : (univ.filter (fun x => H x = t)).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := nullLaw) hp.ne'
  exact Finset.sum_pos (fun x _ => mul_pos (nullLaw_pos x) (hF x)) hne

/-- Pointwise identity behind the reverse-divergence formula. -/
private lemma kl_pointwise {κ : Type*} [Fintype κ] (p : ℝ) (Z : κ → ℝ) (hZ : ∀ b, 0 < Z b)
    (hp : 0 < p) :
    p * Real.log (p / (p * ∏ b, Z b)) =
      ∑ b, p * (Z b - 1 - Real.log (Z b)) - ∑ b, p * (Z b - 1) := by
  have hprod : 0 < ∏ b, Z b := Finset.prod_pos fun b _ => hZ b
  have hp' : p ≠ 0 := hp.ne'
  have hprod' : ∏ b, Z b ≠ 0 := hprod.ne'
  have h1 : p / (p * ∏ b, Z b) = (∏ b, Z b)⁻¹ := by field_simp
  have h2 : ∑ b, p * (Z b - 1 - Real.log (Z b)) - ∑ b, p * (Z b - 1) =
      ∑ b, -(p * Real.log (Z b)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1, Real.log_inv, Real.log_prod (fun b _ => (hZ b).ne'), h2, mul_neg, Finset.mul_sum,
    Finset.sum_neg_distrib]

/-- Sum over a block: the weighted transcript average of the block likelihood ratio minus one
vanishes. -/
private lemma sum_tLaw_blockLR_sub_one {T : Type*} [Fintype T]
    [DecidableEq T] (H : (ι → Bool) → T) (μ : ι → ℝ) (B : Finset ι) :
    ∑ t, tLaw nullLaw H t * (condE0 H (blockLR μ B) t - 1) = 0 := by
  have h1 : ∑ t, tLaw nullLaw H t * condE0 H (blockLR μ B) t = 1 := by
    rw [sum_tLaw_condE0]
    simp_rw [nullLaw_mul_blockLR]
    exact sum_prodLaw _
  have h2 := sum_tLaw_null_one (ι := ι) H
  calc ∑ t, tLaw nullLaw H t * (condE0 H (blockLR μ B) t - 1)
      = ∑ t, tLaw nullLaw H t * condE0 H (blockLR μ B) t - ∑ t, tLaw nullLaw H t := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = 0 := by rw [h1, h2, sub_self]

/-- Reverse divergence of a rectangle transcript as a sum over the blocks. -/
private lemma klFin_eq_sum_blocks {κ T : Type*} [Fintype κ] [DecidableEq κ] [Fintype T]
    [DecidableEq T] (blk : ι → κ) (H : (ι → Bool) → T) (hH : RectTranscript blk H) (μ : ι → ℝ)
    (hμ : ∀ j, |μ j| ≤ 1 / 2) :
    klFin (tLaw nullLaw H) (tLaw (prodLaw μ) H) =
      ∑ b, ∑ t, tLaw nullLaw H t *
        (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1 -
          Real.log (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t)) := by
  have hterm : ∀ t, tLaw nullLaw H t * Real.log (tLaw nullLaw H t / tLaw (prodLaw μ) H t) =
      ∑ b, tLaw nullLaw H t *
        (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1 -
          Real.log (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t)) -
      ∑ b, tLaw nullLaw H t *
        (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1) := by
    intro t
    rcases (show (0 : ℝ) ≤ tLaw nullLaw H t from
      Finset.sum_nonneg fun x _ => (nullLaw_pos x).le).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hq := rect_factor blk H hH μ t
      have hZ : ∀ b, 0 < condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t :=
        fun b => condE0_pos H (blockLR_pos hμ _ ) t hpos
      rw [hq]
      have := kl_pointwise (tLaw nullLaw H t)
        (fun b => condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t) hZ hpos
      rw [this]
  unfold klFin
  have hB : ∀ b : κ, ∑ t, tLaw nullLaw H t *
      (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1) = 0 :=
    fun b => sum_tLaw_blockLR_sub_one H μ (univ.filter (fun j => blk j = b))
  calc ∑ t, tLaw nullLaw H t * Real.log (tLaw nullLaw H t / tLaw (prodLaw μ) H t)
      = ∑ t, ∑ b, tLaw nullLaw H t *
          (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1 -
            Real.log (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t)) -
        ∑ t, ∑ b, tLaw nullLaw H t *
          (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => hterm t
    _ = ∑ b, ∑ t, tLaw nullLaw H t *
          (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1 -
            Real.log (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t)) -
        ∑ b, ∑ t, tLaw nullLaw H t *
          (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1) := by
        congr 1 <;> exact Finset.sum_comm
    _ = ∑ b, ∑ t, tLaw nullLaw H t *
          (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t - 1 -
            Real.log (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t)) := by
        rw [Finset.sum_congr rfl fun b _ => hB b, Finset.sum_const_zero, sub_zero]

/-- Averages of squares dominate squares of averages. -/
private lemma avg_sq_le {Θ : Type*} [Fintype Θ] [Nonempty Θ] (d : Θ → ℝ) :
    ((∑ θ, d θ) / (Fintype.card Θ : ℝ)) ^ 2 ≤ (∑ θ, d θ ^ 2) / (Fintype.card Θ : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Θ)) (f := d)
  rw [Finset.card_univ] at h
  rw [div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
  nlinarith [mul_le_mul_of_nonneg_right h hN.le]

/-- Block energies: the label average of the squared block sums is controlled by `Λ`. -/
private lemma block_energy {κ Θ : Type*} [Fintype κ] [DecidableEq κ] [Fintype Θ] [Nonempty Θ]
    (blk : ι → κ) (μ : Θ → ι → ℝ) {Λ : ℝ}
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (a : ι → ℝ) :
    ∑ θ, ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b), μ θ j * a j) ^ 2 ≤
      (Fintype.card Θ : ℝ) * (Λ * ∑ j, a j ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  let c : κ → ι → ℝ := fun b j => if blk j = b then a j else 0
  have hc1 : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j * a j =
      ∑ j, μ θ j * c b j := by
    intro θ b
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases h : blk j = b <;> simp [c, h]
  have hc2 : ∀ j, ∑ b, c b j ^ 2 = a j ^ 2 := by
    intro j
    rw [Finset.sum_eq_single (blk j)]
    · simp [c]
    · intro b _ hb
      simp [c, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsum : ∑ b, ∑ j, c b j ^ 2 = ∑ j, a j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hc2 j
  calc ∑ θ, ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b), μ θ j * a j) ^ 2
      = ∑ b, ∑ θ, (∑ j, μ θ j * c b j) ^ 2 := by
        rw [Finset.sum_comm]
        simp only [hc1]
    _ ≤ ∑ b, (Fintype.card Θ : ℝ) * (Λ * ∑ j, c b j ^ 2) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have h := hΛ (c b)
        rw [div_le_iff₀ hN] at h
        linarith [mul_comm (Λ * ∑ j, c b j ^ 2) (Fintype.card Θ : ℝ)]
    _ = (Fintype.card Θ : ℝ) * (Λ * ∑ j, a j ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]

/-- The reverse divergence of one label, block by block, against the weak-block estimate
`block_kl`. -/
private lemma kl_blocks_le {κ T : Type*} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (blk : ι → κ) (H : (ι → Bool) → T) (hH : RectTranscript blk H) (μ : ι → ℝ)
    (hμ : ∀ j, |μ j| ≤ 1 / 2) (v : κ → ℝ)
    (hv : ∀ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ j ^ 2 ≤ v b) (hv1 : ∀ b, v b ≤ 1) :
    klFin (tLaw nullLaw H) (tLaw (prodLaw μ) H) ≤
      ∑ t, tLaw nullLaw H t * (4 * ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
          μ j * condE0 H (fun x => sgn (x j)) t) ^ 2) + 116 * ∑ b, v b ^ 2 := by
  have e1 : ∑ b, 4 * ∑ t, tLaw nullLaw H t * (∑ j ∈ univ.filter (fun j => blk j = b),
      μ j * condE0 H (fun x => sgn (x j)) t) ^ 2 =
      ∑ t, tLaw nullLaw H t * (4 * ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
        μ j * condE0 H (fun x => sgn (x j)) t) ^ 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ b, 116 * v b ^ 2 = 116 * ∑ b, v b ^ 2 := by
    rw [Finset.mul_sum]
  rw [klFin_eq_sum_blocks blk H hH μ hμ]
  calc ∑ b, ∑ t, tLaw nullLaw H t * (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t
          - 1 - Real.log (condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t))
      ≤ ∑ b, (4 * ∑ t, tLaw nullLaw H t * (∑ j ∈ univ.filter (fun j => blk j = b),
          μ j * condE0 H (fun x => sgn (x j)) t) ^ 2 + 116 * v b ^ 2) :=
        Finset.sum_le_sum fun b _ => block_kl H μ hμ _ (hv b) (hv1 b)
    _ = _ := by
        rw [Finset.sum_add_distrib, e1, e2]

end PipeStreamKLAux

open PipeStreamKLAux

theorem rect_avg_kl {κ Θ T : Type*} [Fintype κ] [DecidableEq κ] [Fintype Θ] [Nonempty Θ]
    [Fintype T] [DecidableEq T] (blk : ι → κ) (H : (ι → Bool) → T) (hH : RectTranscript blk H)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤ v b)
    (hv1 : ∀ b, v b ≤ 1) :
    (∑ θ, klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H)) / Fintype.card Θ ≤
      8 * Λ * Real.log (Fintype.card T) + 116 * ∑ b, v b ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hp0 : ∀ t, 0 ≤ tLaw nullLaw H t := fun t =>
    Finset.sum_nonneg fun x _ => (nullLaw_pos x).le
  -- label-averaged reverse divergence
  have hKL : ∑ θ, klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) ≤
      (Fintype.card Θ : ℝ) * (8 * Λ * Real.log (Fintype.card T) + 116 * ∑ b, v b ^ 2) := by
    have hkey : ∀ t, ∑ θ, ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
        μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2 ≤
        (Fintype.card Θ : ℝ) * (Λ * ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2) :=
      fun t => block_energy blk μ hΛ (fun j => condE0 H (fun x => sgn (x j)) t)
    have e3 : ∑ θ, ∑ t, tLaw nullLaw H t * (4 * ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
        μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2) =
        ∑ t, tLaw nullLaw H t * (4 * ∑ θ, ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
          μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hA : ∑ t, tLaw nullLaw H t * (4 * ∑ θ, ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
        μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2) ≤
        ∑ t, tLaw nullLaw H t * (4 * ((Fintype.card Θ : ℝ) * (Λ *
          ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2))) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (by linarith [hkey t]) (hp0 t)
    have hI : ∑ t, tLaw nullLaw H t * (4 * ((Fintype.card Θ : ℝ) * (Λ *
          ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2))) =
        (4 * (Fintype.card Θ : ℝ) * Λ) * ∑ t, tLaw nullLaw H t *
          ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hI2 : (4 * (Fintype.card Θ : ℝ) * Λ) * ∑ t, tLaw nullLaw H t *
          ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2 ≤
        (4 * (Fintype.card Θ : ℝ) * Λ) * (2 * Real.log (Fintype.card T)) :=
      mul_le_mul_of_nonneg_left (info_bound H)
        (mul_nonneg (mul_nonneg (by norm_num) hN.le) hΛ0)
    have hsumKL : ∑ θ, klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) ≤
        ∑ θ, (∑ t, tLaw nullLaw H t * (4 * ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
          μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2) + 116 * ∑ b, v b ^ 2) :=
      Finset.sum_le_sum fun θ _ => kl_blocks_le blk H hH (μ θ) (hμ θ) v (hv θ) hv1
    rw [Finset.sum_add_distrib, e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumKL
    have hfin : (4 * (Fintype.card Θ : ℝ) * Λ) * (2 * Real.log (Fintype.card T)) =
        (Fintype.card Θ : ℝ) * (8 * Λ * Real.log (Fintype.card T)) := by ring
    nlinarith [hsumKL, hA, hI, hI2, hfin]
  rw [div_le_iff₀ hN]
  nlinarith [hKL]

end GwExponent.Algebra
