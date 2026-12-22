-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.WeakBlock
import GwExponent.Streaming.Simulation
import GwExponent.Streaming.ChirpLambda
import GwExponent.Streaming.Truncate

/-!
# Streaming lower bound: `p · S = Ω(n / h¹⁰)` for the Boolean chirp problem

Any deterministic `p`-pass streaming machine with state set `St` (`S = log₂ |St|` bits), scanning a
fixed duplicate-free order of the `2n` sign bits and reaching acceptance gap `Δ` between the chirp
mixture and fair signs, satisfies `c n / h¹⁰ ≤ p · S` (`n = m³`). With `S` polylogarithmic and
`h = (log n)^a`, the work `p · 2n` is `n^{2-o(1)}`, i.e. depth exponent `12 - o(1)`.
Randomised machines (public coins, the order may depend on the coins) follow from the
deterministic case (`streaming_bound_seeded`).

Proof plan for `streaming_bound`. Put `n = m³`, `β = h/√n` (`β ≤ 1/2` since `h⁴ ≤ c n`), choose
`w = c₂/h²` and chunk length `q = ⌊c₁ n/h⁴⌋` with small constants depending on `Δ`.
1. `trunc_tv` (averaged over labels): switching off the `≤ 2nw + 1` central times changes the mixture
   acceptance by `≤ √((2nw+1) β²) ≤ Δ/4`; the null is unchanged.
2. Blocks: consecutive chunks of `q` positions of `order`, plus chunks of `≤ q` of the unread
   coordinates; `K ≤ 4n/q + 2` blocks, `switches ≤ K - 1`, `v_b = q β² ≤ 1`,
   `∑ v_b² ≤ K q² β⁴ ≤ 4 c₁ + 2 c₁²`.
3. `stream_transcript` gives a rectangle transcript with `log |T| ≤ p K log |St|`;
   `chirp_lambda` gives `Λ ≤ 300 h⁶/(c₂² n)`; `weak_block` yields
   `(3Δ/4)² ≤ 1200 h⁶ p K log|St| / (c₂² n) + 100 (4c₁ + 2c₁²)`; rearrange.
-/

open Finset

namespace GwExponent.Streaming

/-- Switch count along a list whose labels are weakly increasing, plus the first label, is at
most the largest label. -/
private lemma switches_add_le {α : Type*} {K : ℕ} (blk : α → Fin K) (M : ℕ) :
    ∀ (l : List α) (a : α),
      List.Pairwise (fun x y => (blk x).val ≤ (blk y).val) (a :: l) →
      (∀ x ∈ a :: l, (blk x).val ≤ M) →
      ((((a :: l).zip (a :: l).tail).filter (fun ab => decide (blk ab.1 ≠ blk ab.2))).length
        + (blk a).val ≤ M) := by
  intro l
  induction l with
  | nil =>
    intro a _ hM
    simpa using hM a (by simp)
  | cons b u ih =>
    intro a hP hM
    have hP' := List.pairwise_cons.1 hP
    have hab : (blk a).val ≤ (blk b).val := hP'.1 b (by simp)
    have hbu : List.Pairwise (fun x y => (blk x).val ≤ (blk y).val) (b :: u) := hP'.2
    have ih' := ih b hbu (fun x hx => hM x (by simp [hx]))
    have hzip : ((a :: b :: u).zip (a :: b :: u).tail) = (a, b) :: ((b :: u).zip u) := by
      simp
    have hzip' : ((b :: u).zip (b :: u).tail) = (b :: u).zip u := by simp
    rw [hzip, List.filter_cons]
    rw [hzip'] at ih'
    split_ifs with hc
    · have hne : blk a ≠ blk b := by simpa using hc
      have hlt : (blk a).val < (blk b).val :=
        lt_of_le_of_ne hab (fun e => hne (Fin.ext e))
      simp only [List.length_cons]
      omega
    · have heq : blk a = blk b := by simpa using hc
      rw [heq]
      omega

/-- Block labels for a scan order: consecutive chunks of `q` positions of `order` (and of the
unread coordinates) form the blocks; the labels are weakly increasing along `order`. -/
private lemma block_partition {ι : Type*} [Fintype ι] [DecidableEq ι] (order : List ι)
    (hnd : order.Nodup) {q : ℕ} (hq : 1 ≤ q) :
    ∃ blk : ι → Fin (2 * Fintype.card ι / q + 1),
      (∀ b, (univ.filter (fun j => blk j = b)).card ≤ q) ∧
      switches blk order + 1 ≤ 2 * Fintype.card ι / q + 1 := by
  classical
  set N := Fintype.card ι with hN
  let e : ι → ℕ := fun j => (Fintype.equivFin ι j : ℕ)
  have he : Function.Injective e := fun a b h => (Fintype.equivFin ι).injective (Fin.ext h)
  have heN : ∀ j, e j < N := fun j => (Fintype.equivFin ι j).isLt
  let ρ : ι → ℕ := fun j => if j ∈ order then order.idxOf j else order.length + e j
  have hρle : ∀ j, ρ j ≤ 2 * N := by
    intro j
    have hlen : order.length ≤ N := hnd.length_le_card
    simp only [ρ]
    split_ifs with hj
    · have := List.idxOf_lt_length_of_mem hj
      omega
    · have := heN j
      omega
  have hρinj : Function.Injective ρ := by
    intro a b hab
    simp only [ρ] at hab
    by_cases ha : a ∈ order <;> by_cases hb : b ∈ order
    · simp only [ha, hb, if_true] at hab
      exact (List.idxOf_inj ha).1 hab
    · have := List.idxOf_lt_length_of_mem ha
      simp only [ha, hb, if_true, if_false] at hab
      omega
    · have := List.idxOf_lt_length_of_mem hb
      simp only [ha, hb, if_true, if_false] at hab
      omega
    · simp only [ha, hb, if_false] at hab
      exact he (by omega)
  let blk : ι → Fin (2 * N / q + 1) := fun j =>
    ⟨ρ j / q, Nat.lt_succ_of_le (Nat.div_le_div_right (hρle j))⟩
  have hblk : ∀ j, (blk j).val = ρ j / q := fun j => rfl
  refine ⟨blk, ?_, ?_⟩
  · intro b
    have hcard : (univ.filter (fun j => blk j = b)).card ≤ (Finset.Ico (b.val * q) (b.val * q + q)).card := by
      refine Finset.card_le_card_of_injOn ρ ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hdiv : ρ j / q = b.val := by rw [← hblk, hj]
        have h1 := Nat.div_add_mod (ρ j) q
        have h2 := Nat.mod_lt (ρ j) (show 0 < q by omega)
        rw [hdiv] at h1
        have h3 : b.val * q = q * b.val := Nat.mul_comm _ _
        simp only [Finset.mem_coe, Finset.mem_Ico]
        constructor <;> omega
      · intro a _ b' _ hab'
        exact hρinj hab'
    simpa using hcard
  · cases order with
    | nil => simp [switches]
    | cons a l =>
      have hPw : List.Pairwise (fun x y => (blk x).val ≤ (blk y).val) (a :: l) := by
        have key : ∀ k (hk : k < (a :: l).length), ρ (a :: l)[k] = k := by
          intro k hk
          simp only [ρ]
          rw [if_pos (List.getElem_mem hk)]
          exact hnd.idxOf_getElem k hk
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [hblk]
        rw [key i hi, key j hj]
        exact Nat.div_le_div_right (le_of_lt hij)
      have hM : ∀ x ∈ a :: l, (blk x).val ≤ 2 * N / q := fun x _ => by
        have := (blk x).isLt
        omega
      have := switches_add_le blk (2 * N / q) l a hPw hM
      simp only [switches]
      have := (blk a).isLt
      omega


/-- The retained times `|t_l| < w` form a set of at most `2nw + 1` indices (`n = m³`). -/
private lemma card_ctime_le (m : ℕ) (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w) :
    ((univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w)).card : ℝ) ≤
      2 * ((m : ℝ) ^ 3 * w) + 1 := by
  classical
  set S := univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w) with hSdef
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (m : ℝ) ^ 3 * w := by positivity
    linarith
  · set a := S.min' hne with ha
    set b := S.max' hne with hb
    have hmemA : a ∈ S := S.min'_mem hne
    have hmemB : b ∈ S := S.max'_mem hne
    have hab : a ≤ b := S.min'_le b hmemB
    have hsub : S ⊆ Finset.Icc a b := fun l hl =>
      Finset.mem_Icc.2 ⟨S.min'_le l hl, S.le_max' l hl⟩
    have hc1 : S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
    have hc2 : (Finset.Icc a b).card = b.val + 1 - a.val := by
      simp [Fin.card_Icc]
    have hab' : a.val ≤ b.val := Fin.le_iff_val_le_val.1 hab
    have hA : |ctime m a| < w := by
      have := hmemA
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hB : |ctime m b| < w := by
      have := hmemB
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hdiff : ctime m b - ctime m a = ((b.val : ℝ) - a.val) / (m : ℝ) ^ 3 := by
      unfold ctime
      field_simp
      ring
    have hlt : ((b.val : ℝ) - a.val) < 2 * w * (m : ℝ) ^ 3 := by
      have h1 := abs_lt.1 hA
      have h2 := abs_lt.1 hB
      have h3 : ((b.val : ℝ) - a.val) / (m : ℝ) ^ 3 < 2 * w := by
        rw [← hdiff]; linarith
      rw [div_lt_iff₀ hn] at h3
      linarith
    have hcast : ((b.val + 1 - a.val : ℕ) : ℝ) = (b.val : ℝ) - a.val + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      ring
    have hS : (S.card : ℝ) ≤ (b.val : ℝ) - a.val + 1 := by
      rw [← hcast, ← hc2]
      exact_mod_cast hc1
    nlinarith [hS, hlt]

/-- Each sign mean has square at most `h²/n`. -/
private lemma sq_chirpMean_le (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m) :
    chirpMean m h θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  unfold chirpMean
  have hn : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  rw [mul_pow, div_pow, Real.sq_sqrt hn]
  have hnn : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by positivity
  split_ifs
  · exact mul_le_of_le_one_right hnn (Real.cos_sq_le_one _)
  · exact mul_le_of_le_one_right hnn (Real.sin_sq_le_one _)

/-- The retained coordinates carry at most `2 (2nw + 1) h²/n` of squared mean. -/
private lemma sum_retained_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {w : ℝ} (hw : 0 < w) (θ : Label m) :
    ∑ j ∈ univ.filter (fun j : CIdx m => |ctime m j.1| < w), chirpMean m h θ j ^ 2 ≤
      2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) := by
  classical
  set Z := univ.filter (fun j : CIdx m => |ctime m j.1| < w) with hZ
  set S := univ.filter (fun l : Fin (m ^ 3) => |ctime m l| < w) with hS
  have hsub : Z ⊆ S ×ˢ (univ : Finset (Fin 2)) := by
    intro j hj
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_product, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj, trivial⟩
  have hZcard : (Z.card : ℝ) ≤ 2 * S.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast (by omega : Z.card ≤ 2 * S.card)
  have hS' := card_ctime_le m hm hw
  have hsum : ∑ j ∈ Z, chirpMean m h θ j ^ 2 ≤ ∑ j ∈ Z, h ^ 2 / (m : ℝ) ^ 3 :=
    Finset.sum_le_sum (fun j _ => sq_chirpMean_le m h θ j)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hnn : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    positivity
  calc ∑ j ∈ Z, chirpMean m h θ j ^ 2 ≤ (Z.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := hsum
    _ ≤ (2 * (2 * ((m : ℝ) ^ 3 * w) + 1 )) * (h ^ 2 / (m : ℝ) ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ hnn
        linarith


/-- Sign means are at most `1/2` in modulus once `h²/n ≤ 1/4`. -/
private lemma abs_chirpMean_le' (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4) : |chirpMean m h θ j| ≤ 1 / 2 := by
  have h1 := sq_chirpMean_le m h θ j
  nlinarith [sq_abs (chirpMean m h θ j), abs_nonneg (chirpMean m h θ j)]

/-- Truncated means have square at most `h²/n`. -/
private lemma sq_truncMean_le (m : ℕ) (h w : ℝ) (θ : Label m) (j : CIdx m) :
    truncMean m h w θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  unfold truncMean
  split_ifs
  · have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0]
    positivity
  · exact sq_chirpMean_le _ _ _ _

/-- Truncated means have modulus at most `1/2` once `h²/n ≤ 1/4`. -/
private lemma abs_truncMean_le (m : ℕ) (h w : ℝ) (θ : Label m) (j : CIdx m)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4) : |truncMean m h w θ j| ≤ 1 / 2 := by
  unfold truncMean
  split_ifs
  · norm_num
  · exact abs_chirpMean_le' m h θ j hβ

/-- Mixture averages move by at most `√X` when the retained squared means sum to at most `X`. -/
private lemma mix_trunc_close (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4)
    {w : ℝ} (hw : 0 < w) (f : (CIdx m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {X : ℝ}
    (hX : 2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) ≤ X) :
    |mixExpect (chirpMean m h) f - mixExpect (truncMean m h w) f| ≤ Real.sqrt X := by
  classical
  have hpt : ∀ θ : Label m, |expect (prodLaw (chirpMean m h θ)) f -
      expect (prodLaw (truncMean m h w θ)) f| ≤ Real.sqrt X := by
    intro θ
    have htv := trunc_tv (chirpMean m h θ) (fun j => abs_chirpMean_le' m h θ j hβ)
      (univ.filter (fun j : CIdx m => |ctime m j.1| < w)) f hf
    have hfun : (fun j => if j ∈ univ.filter (fun j : CIdx m => |ctime m j.1| < w) then 0
        else chirpMean m h θ j) = truncMean m h w θ := by
      funext j
      simp [truncMean]
    rw [hfun] at htv
    exact htv.trans (Real.sqrt_le_sqrt ((sum_retained_le m hm h hw θ).trans hX))
  have hne : Nonempty (Label m) :=
    ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) _⟩, ⟨0, pow_pos (by omega) _⟩)⟩
  have hcard : (0 : ℝ) < (Fintype.card (Label m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold mixExpect
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard,
    div_le_iff₀ hcard]
  calc |∑ θ, (expect (prodLaw (chirpMean m h θ)) f - expect (prodLaw (truncMean m h w θ)) f)|
      ≤ ∑ θ, |expect (prodLaw (chirpMean m h θ)) f -
          expect (prodLaw (truncMean m h w θ)) f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _θ : Label m, Real.sqrt X := Finset.sum_le_sum (fun θ _ => hpt θ)
    _ = Real.sqrt X * (Fintype.card (Label m) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- A block of at most `q` coordinates, each with squared mean at most `B ≥ 0`, carries
squared mean at most `q B`. -/
private lemma sum_block_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (μ : ι → ℝ)
    (blk : ι → κ) (q : ℕ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j, μ j ^ 2 ≤ B)
    (hq : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ q) (b : κ) :
    ∑ j ∈ univ.filter (fun j => blk j = b), μ j ^ 2 ≤ q * B := by
  have hsum : ∑ j ∈ univ.filter (fun j => blk j = b), μ j ^ 2 ≤
      ∑ _j ∈ univ.filter (fun j => blk j = b), B := Finset.sum_le_sum (fun j _ => hB j)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : ((univ.filter (fun j => blk j = b)).card : ℝ) ≤ q := by exact_mod_cast hq b
  nlinarith


/-- Real arithmetic: the block parameter `β² = h²/n` is at most `1/4` and at most `D`. -/
private lemma aux_beta (h n c D : ℝ) (hh : 1 ≤ h) (hn : 1 ≤ n) (hc : 0 ≤ c) (hc16 : c ≤ 1 / 16)
    (hcD : c ≤ D ^ 2) (hD : 0 ≤ D) (hhc : h ^ 4 ≤ c * n) :
    h ^ 2 / n ≤ 1 / 4 ∧ h ^ 2 / n ≤ D := by
  have hnpos : 0 < n := by linarith
  have hcn : c * n ≤ 1 / 16 * n := mul_le_mul_of_nonneg_right hc16 hnpos.le
  have h2nn : 0 ≤ h ^ 2 := by positivity
  have h1 : (h ^ 2) ^ 2 ≤ (n / 4) ^ 2 := by nlinarith
  have h2 : h ^ 2 ≤ n / 4 := by nlinarith
  have hβ : h ^ 2 / n ≤ 1 / 4 := by rw [div_le_iff₀ hnpos]; linarith
  refine ⟨hβ, ?_⟩
  have hb0 : 0 ≤ h ^ 2 / n := by positivity
  have h3 : (h ^ 2 / n) ^ 2 ≤ c := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : c * n ≤ c * n ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- Real arithmetic for the block count `K ≤ 10 h⁴ / c₁`. -/
private lemma aux_K (K q n c h4 : ℝ) (hq : 0 < q) (hn : 0 < n) (hK : 0 ≤ K) (hKn : K * q ≤ 4 * n)
    (hqn : q ≤ n) (hcq : c * n ≤ 2 * q * h4) (hh4 : 0 ≤ h4) : (K + 1) * c ≤ 10 * h4 := by
  have h1 : (K + 1) * q ≤ 5 * n := by nlinarith
  have h2 : (K + 1) * (c * n) ≤ (K + 1) * (2 * q * h4) :=
    mul_le_mul_of_nonneg_left hcq (by linarith)
  have h4' : 2 * h4 * ((K + 1) * q) ≤ 2 * h4 * (5 * n) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : (K + 1) * c * n ≤ (10 * h4) * n := by nlinarith
  exact le_of_mul_le_mul_right h5 hn

/-- Real arithmetic: the retained-block variance `100 K (qβ²)²` is at most `500 c₁`. -/
private lemma aux_KQ (K q n β2 c₁ : ℝ) (hK : 0 ≤ K) (hq : 0 ≤ q) (hn : 0 < n) (hβ : 0 ≤ β2)
    (hKq : K * q ≤ 5 * n) (hqβ : q * β2 ^ 2 * n ≤ c₁) :
    100 * (K * (q * β2) ^ 2) ≤ 500 * c₁ := by
  have hqb : 0 ≤ q * β2 ^ 2 := by positivity
  have h1 : K * q * (q * β2 ^ 2) ≤ 5 * n * (q * β2 ^ 2) :=
    mul_le_mul_of_nonneg_right hKq hqb
  have e : K * (q * β2) ^ 2 = K * q * (q * β2 ^ 2) := by ring
  rw [e]
  nlinarith

/-- Final real arithmetic of the streaming bound. -/
private lemma aux_final (Δ c c₁ c₂ n H10 Y lam Kr : ℝ) (hΔ : 0 < Δ) (hc₁pos : 0 < c₁)
    (hc₁Δ : c₁ ≤ Δ ^ 2 / 2000) (hc₂pos : 0 < c₂) (hcA : c * 38400 ≤ Δ ^ 2 * c₁ * c₂ ^ 2)
    (hn : 0 < n) (hY : 0 ≤ Y) (hKr : 0 ≤ Kr)
    (hE : (3 * Δ / 4) ^ 2 ≤ lam * (Kr * Y) + 500 * c₁)
    (hΛK : lam * Kr * (c₁ * c₂ ^ 2) * n ≤ 12000 * H10) :
    c * n ≤ H10 * Y := by
  have hZ : 0 ≤ n * c₁ * c₂ ^ 2 := by positivity
  have hE' : (3 * Δ / 4) ^ 2 * (n * c₁ * c₂ ^ 2) ≤
      (lam * (Kr * Y) + 500 * c₁) * (n * c₁ * c₂ ^ 2) :=
    mul_le_mul_of_nonneg_right hE hZ
  have h1 : lam * (Kr * Y) * (n * c₁ * c₂ ^ 2) ≤ 12000 * H10 * Y := by
    have e : lam * (Kr * Y) * (n * c₁ * c₂ ^ 2) = Y * (lam * Kr * (c₁ * c₂ ^ 2) * n) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hΛK hY
    linarith
  have h2 : 500 * c₁ * (n * c₁ * c₂ ^ 2) ≤ Δ ^ 2 / 4 * (n * c₁ * c₂ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hZ
  have h3 : Δ ^ 2 * (n * c₁ * c₂ ^ 2) ≤ 38400 * H10 * Y := by
    nlinarith
  have h4 : c * 38400 * n ≤ Δ ^ 2 * c₁ * c₂ ^ 2 * n :=
    mul_le_mul_of_nonneg_right hcA hn.le
  have h5 : 38400 * (c * n) ≤ 38400 * (H10 * Y) := by
    nlinarith
  linarith




theorem streaming_bound {Δ : ℝ} (hΔ : 0 < Δ) : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (h : ℝ), 1 ≤ h → h ^ 4 ≤ c * (m : ℝ) ^ 3 →
      ∀ {St : Type} [Fintype St] [DecidableEq St] (M : Machine (CIdx m) St)
        (order : List (CIdx m)), order.Nodup → ∀ p : ℕ,
        Δ ≤ chirpGap m h M order p →
          c * (m : ℝ) ^ 3 / h ^ 10 ≤ p * Real.logb 2 (Fintype.card St) := by
  classical
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = min 1 (Δ ^ 2 / 2000) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = min (Δ ^ 2 / 128) (1 / 2) := ⟨_, rfl⟩
  have hc₁pos : 0 < c₁ := by
    rw [hc₁]; apply lt_min one_pos; positivity
  have hc₁le1 : c₁ ≤ 1 := by rw [hc₁]; exact min_le_left _ _
  have hc₁Δ : c₁ ≤ Δ ^ 2 / 2000 := by rw [hc₁]; exact min_le_right _ _
  have hc₂pos : 0 < c₂ := by
    rw [hc₂]; apply lt_min
    · positivity
    · norm_num
  have hc₂Δ : c₂ ≤ Δ ^ 2 / 128 := by rw [hc₂]; exact min_le_left _ _
  have hc₂le : c₂ ≤ 1 / 2 := by rw [hc₂]; exact min_le_right _ _
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      c = min (min (1 / 16) c₁) (min ((Δ ^ 2 / 64) ^ 2) (Δ ^ 2 * c₁ * c₂ ^ 2 / 38400)) :=
    ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    apply lt_min (lt_min (by norm_num) hc₁pos)
    apply lt_min
    · positivity
    · positivity
  have hc16 : c ≤ 1 / 16 := by
    rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hcc₁ : c ≤ c₁ := by
    rw [hc]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hcΔ : c ≤ (Δ ^ 2 / 64) ^ 2 := by
    rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcA : c * 38400 ≤ Δ ^ 2 * c₁ * c₂ ^ 2 := by
    have : c ≤ Δ ^ 2 * c₁ * c₂ ^ 2 / 38400 := by
      rw [hc]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith [this]
  refine ⟨c, hcpos, ?_⟩
  intro m h hh hhc St _ _ M order hnd p hgap
  unfold chirpGap at hgap
  have : Nonempty St := ⟨M.init⟩
  have hh0 : 0 < h := by linarith
  have hh4 : 1 ≤ h ^ 4 := one_le_pow₀ hh
  have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hhc
      linarith
    · exact h0
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have : Nonempty (Label m) :=
    ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) _⟩, ⟨0, pow_pos (by omega) _⟩)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (m : ℝ) ^ 3 := ⟨_, rfl⟩
  rw [← hn] at hhc ⊢
  have hn1 : 1 ≤ n := by rw [hn]; exact one_le_pow₀ hmR
  have hnpos : 0 < n := by linarith
  -- block parameter β² = h²/n
  obtain ⟨β2, hβ2⟩ : ∃ β2 : ℝ, β2 = h ^ 2 / n := ⟨_, rfl⟩
  have hβ2nn : 0 ≤ β2 := by rw [hβ2]; positivity
  obtain ⟨hβ2le, hβ2Δ⟩ := aux_beta h n c (Δ ^ 2 / 64) hh hn1 hcpos.le hc16 hcΔ
    (by positivity) hhc
  rw [← hβ2] at hβ2le hβ2Δ
  -- the chunk length q
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌊c₁ * n / h ^ 4⌋₊ := ⟨_, rfl⟩
  have hx1 : 1 ≤ c₁ * n / h ^ 4 := by
    rw [one_le_div (by positivity)]
    exact (hhc.trans (mul_le_mul_of_nonneg_right hcc₁ hnpos.le))
  have hq1 : 1 ≤ q := by
    rw [hq]; exact Nat.le_floor (by simpa using hx1)
  have hqx : (q : ℝ) ≤ c₁ * n / h ^ 4 := by
    rw [hq]; exact Nat.floor_le (by positivity)
  have hxq : c₁ * n / h ^ 4 < q + 1 := by
    rw [hq]; exact Nat.lt_floor_add_one _
  have hq0 : (0 : ℝ) < q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have hqh4 : (q : ℝ) * h ^ 4 ≤ c₁ * n := (le_div_iff₀ (by positivity)).1 hqx
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hcq : c₁ * n ≤ 2 * q * h ^ 4 := by
    have : c₁ * n / h ^ 4 ≤ 2 * q := by linarith
    exact (div_le_iff₀ (by positivity)).1 this
  have hqn : (q : ℝ) ≤ n := by
    have : c₁ * n ≤ n := mul_le_of_le_one_left hnpos.le hc₁le1
    have h4n : (q : ℝ) * 1 ≤ q * h ^ 4 := mul_le_mul_of_nonneg_left hh4 hq0.le
    nlinarith
  -- the blocks
  obtain ⟨blk, hblkq, hswK⟩ := block_partition order hnd hq1
  have hcardCI : Fintype.card (CIdx m) = m ^ 3 * 2 := by
    simp [Fintype.card_prod]
  have hcd : ((2 * Fintype.card (CIdx m) / q : ℕ) : ℝ) ≤ 4 * n / q := by
    have h1 := Nat.cast_div_le (α := ℝ) (m := 2 * Fintype.card (CIdx m)) (n := q)
    have h2 : ((2 * Fintype.card (CIdx m) : ℕ) : ℝ) = 4 * n := by
      rw [hcardCI, hn]; push_cast; ring
    rw [h2] at h1
    exact h1
  have hKn : ((2 * Fintype.card (CIdx m) / q : ℕ) : ℝ) * q ≤ 4 * n :=
    (le_div_iff₀ hq0).1 hcd
  have hKc := aux_K ((2 * Fintype.card (CIdx m) / q : ℕ) : ℝ) q n c₁ (h ^ 4) hq0 hnpos
    (by positivity) hKn hqn hcq (by positivity)
  obtain ⟨Kr, hKr⟩ : ∃ K : ℝ, K = ((2 * Fintype.card (CIdx m) / q + 1 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  have hKeq : ((2 * Fintype.card (CIdx m) / q + 1 : ℕ) : ℝ) =
      ((2 * Fintype.card (CIdx m) / q : ℕ) : ℝ) + 1 := by push_cast; ring
  have hKc' : Kr * c₁ ≤ 10 * h ^ 4 := by
    rw [hKr, hKeq]; exact hKc
  have hKq : Kr * q ≤ 5 * n := by
    rw [hKr, hKeq]
    nlinarith
  -- the transcript of the blocked run
  obtain ⟨H, hH, g, hg⟩ := stream_transcript M order blk p
  obtain ⟨gR, hgR_def⟩ : ∃ gR : (Fin (p * (switches blk order + 1)) → St) → ℝ,
      gR = fun t => if g t = true then 1 else 0 := ⟨_, rfl⟩
  have hgR : ∀ t, 0 ≤ gR t ∧ gR t ≤ 1 := by
    intro t
    rw [hgR_def]
    dsimp only
    split_ifs <;> norm_num
  have hacc : (fun x => gR (H x)) = M.acc order p := by
    funext x
    rw [hgR_def, Machine.acc, hg x]
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = c₂ / h ^ 2 := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; positivity
  have hw1 : w ≤ 1 / 2 := by
    rw [hw]; exact (div_le_self hc₂pos.le hh2).trans hc₂le
  have hhne : h ≠ 0 := hh0.ne'
  have hnne : n ≠ 0 := hnpos.ne'
  have hΛeq : h ^ 2 / (m : ℝ) ^ 3 = β2 := by rw [hβ2, hn]
  have hβm : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := by rw [hΛeq]; linarith
  have hqβ : (q : ℝ) * β2 ≤ 1 := by
    have hh24 : h ^ 2 ≤ h ^ 4 := by
      rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring]
      exact le_mul_of_one_le_right (by positivity) hh2
    have hqh2 : (q : ℝ) * h ^ 2 ≤ q * h ^ 4 := mul_le_mul_of_nonneg_left hh24 hq0.le
    have hqn' : (q : ℝ) * h ^ 2 ≤ n := by
      have : c₁ * n ≤ n := mul_le_of_le_one_left hnpos.le hc₁le1
      linarith
    rw [hβ2, ← mul_div_assoc, div_le_one hnpos]
    exact hqn'
  have hWB := weak_block blk H hH (truncMean m h w)
    (fun θ j => abs_truncMean_le m h w θ j hβm) (Λ := 300 * β2 / w ^ 2)
    (by positivity)
    (fun a => by
      have := chirp_lambda m hm h hwpos hw1 a
      rw [hΛeq] at this
      exact this)
    (fun _ => (q : ℝ) * β2)
    (fun θ b => sum_block_le (truncMean m h w θ) blk q hβ2nn
      (fun j => (sq_truncMean_le m h w θ j).trans hΛeq.le) hblkq b)
    (fun _ => hqβ) gR hgR
  rw [hacc] at hWB
  have hlogT : Real.log ((Fintype.card (Fin (p * (switches blk order + 1)) → St) : ℕ) : ℝ) =
      ((p * (switches blk order + 1) : ℕ) : ℝ) * Real.log (Fintype.card St) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  rw [hlogT] at hWB
  have hsum : ∑ b : Fin (2 * Fintype.card (CIdx m) / q + 1), ((fun _ => (q : ℝ) * β2) b) ^ 2 =
      Kr * ((q : ℝ) * β2) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hKr]
  rw [hsum] at hWB
  have hL0 : 0 ≤ Real.log (Fintype.card St) := by
    apply Real.log_nonneg
    exact_mod_cast Fintype.card_pos
  have hPK : ((p * (switches blk order + 1) : ℕ) : ℝ) ≤ (p : ℝ) * Kr := by
    have h1 : p * (switches blk order + 1) ≤ p * (2 * Fintype.card (CIdx m) / q + 1) :=
      Nat.mul_le_mul_left p hswK
    have h2 : ((p * (switches blk order + 1) : ℕ) : ℝ) ≤
        ((p * (2 * Fintype.card (CIdx m) / q + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hKr]
    calc _ ≤ _ := h2
      _ = (p : ℝ) * ((2 * Fintype.card (CIdx m) / q + 1 : ℕ) : ℝ) := by push_cast; ring
  have hPL : ((p * (switches blk order + 1) : ℕ) : ℝ) * Real.log (Fintype.card St) ≤
      Kr * ((p : ℝ) * Real.log (Fintype.card St)) := by
    calc _ ≤ ((p : ℝ) * Kr) * Real.log (Fintype.card St) :=
          mul_le_mul_of_nonneg_right hPK hL0
      _ = _ := by ring
  have hlam0 : 0 ≤ 4 * (300 * β2 / w ^ 2) := by positivity
  have hPLb := mul_le_mul_of_nonneg_left hPL hlam0
  -- the truncation step
  have hacc_b : ∀ x, 0 ≤ M.acc order p x ∧ M.acc order p x ≤ 1 := fun x => by
    unfold Machine.acc
    split_ifs <;> norm_num
  have hXb : 2 * (2 * ((m : ℝ) ^ 3 * w) + 1) * (h ^ 2 / (m : ℝ) ^ 3) ≤ (Δ / 4) ^ 2 := by
    rw [hΛeq, ← hn]
    have e1 : 2 * (2 * (n * w) + 1) * β2 = 4 * (n * w * β2) + 2 * β2 := by ring
    have e2 : n * w * β2 = c₂ := by
      rw [hw, hβ2]
      field_simp
    have e3 : (Δ / 4) ^ 2 = Δ ^ 2 / 16 := by ring
    rw [e1, e2, e3]
    linarith
  have hmix := mix_trunc_close m hm h hβm hwpos (M.acc order p) hacc_b (X := (Δ / 4) ^ 2) hXb
  rw [Real.sqrt_sq (by positivity)] at hmix
  obtain ⟨hm1, hm2⟩ := abs_le.1 hmix
  have hGlow : 3 * Δ / 4 ≤ mixExpect (truncMean m h w) (M.acc order p) -
      expect nullLaw (M.acc order p) := by
    linarith
  have hG2 := pow_le_pow_left₀ (by positivity) hGlow 2
  -- the variance term
  have hKβ : 100 * (Kr * ((q : ℝ) * β2) ^ 2) ≤ 500 * c₁ := by
    have hqβ2n : (q : ℝ) * β2 ^ 2 * n ≤ c₁ := by
      have e : β2 ^ 2 * n = h ^ 4 / n := by
        rw [hβ2]; field_simp
      calc (q : ℝ) * β2 ^ 2 * n = q * (β2 ^ 2 * n) := by ring
        _ = q * h ^ 4 / n := by rw [e]; ring
        _ ≤ c₁ * n / n := div_le_div_of_nonneg_right hqh4 hnpos.le
        _ = c₁ := by field_simp
    have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
    exact aux_KQ Kr q n β2 c₁ hKr0 hq0.le hnpos hβ2nn hKq hqβ2n
  -- the chirp-scale term
  have hlamc : 4 * (300 * β2 / w ^ 2) * c₂ ^ 2 = 1200 * β2 * h ^ 4 := by
    rw [hw]; field_simp; ring
  have hβn : β2 * n = h ^ 2 := by rw [hβ2]; field_simp
  have hΛK : 4 * (300 * β2 / w ^ 2) * Kr * (c₁ * c₂ ^ 2) * n ≤ 12000 * h ^ 10 := by
    calc 4 * (300 * β2 / w ^ 2) * Kr * (c₁ * c₂ ^ 2) * n
        = (4 * (300 * β2 / w ^ 2) * c₂ ^ 2) * (Kr * c₁) * n := by ring
      _ = 1200 * β2 * h ^ 4 * (Kr * c₁) * n := by rw [hlamc]
      _ ≤ 1200 * β2 * h ^ 4 * (10 * h ^ 4) * n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKc' (by positivity)) hnpos.le
      _ = 12000 * (β2 * n) * h ^ 8 := by ring
      _ = 12000 * h ^ 10 := by rw [hβn]; ring
  have hE : (3 * Δ / 4) ^ 2 ≤
      4 * (300 * β2 / w ^ 2) * (Kr * ((p : ℝ) * Real.log (Fintype.card St))) + 500 * c₁ := by
    linarith [hG2, hWB, hPLb, hKβ]
  have hfin := aux_final Δ c c₁ c₂ n (h ^ 10) ((p : ℝ) * Real.log (Fintype.card St))
    (4 * (300 * β2 / w ^ 2)) Kr hΔ hc₁pos hc₁Δ hc₂pos hcA hnpos
    (mul_nonneg (Nat.cast_nonneg p) hL0) (by rw [hKr]; positivity) hE hΛK
  -- conclusion
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.log (Fintype.card St) ≤ Real.logb 2 (Fintype.card St) := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    exact mul_le_of_le_one_right hL0 hlog2
  rw [div_le_iff₀ (by positivity)]
  have hpL : (p : ℝ) * Real.log (Fintype.card St) ≤ p * Real.logb 2 (Fintype.card St) :=
    mul_le_mul_of_nonneg_left hlogb (Nat.cast_nonneg p)
  calc c * n ≤ h ^ 10 * ((p : ℝ) * Real.log (Fintype.card St)) := hfin
    _ = ((p : ℝ) * Real.log (Fintype.card St)) * h ^ 10 := by ring
    _ ≤ ((p : ℝ) * Real.logb 2 (Fintype.card St)) * h ^ 10 :=
        mul_le_mul_of_nonneg_right hpL (by positivity)

/-- Public-coin randomised machines: the machine and the scan order may depend on a seed `ω`
drawn with weights `r`. -/
theorem streaming_bound_seeded {Δ : ℝ} (hΔ : 0 < Δ) : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (h : ℝ), 1 ≤ h → h ^ 4 ≤ c * (m : ℝ) ^ 3 →
      ∀ {St Ω : Type} [Fintype St] [DecidableEq St] [Fintype Ω] (r : Ω → ℝ),
        (∀ ω, 0 ≤ r ω) → ∑ ω, r ω = 1 →
        ∀ (M : Ω → Machine (CIdx m) St) (order : Ω → List (CIdx m)), (∀ ω, (order ω).Nodup) →
        ∀ p : ℕ, Δ ≤ ∑ ω, r ω * chirpGap m h (M ω) (order ω) p →
          c * (m : ℝ) ^ 3 / h ^ 10 ≤ p * Real.logb 2 (Fintype.card St) := by
  obtain ⟨c, hc, hcb⟩ := streaming_bound hΔ
  refine ⟨c, hc, ?_⟩
  intro m h hh hhc St Ω _ _ _ r hr0 hr1 M order hnd p hgap
  -- some seed has a gap at least Δ, since the weighted average of the gaps is at least Δ
  obtain ⟨ω, hω⟩ : ∃ ω, Δ ≤ chirpGap m h (M ω) (order ω) p := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨ω0, hω0⟩ : ∃ ω, 0 < r ω := by
      by_contra hne
      push_neg at hne
      have h0 : ∑ ω, r ω = 0 :=
        Finset.sum_eq_zero (fun ω _ => le_antisymm (hne ω) (hr0 ω))
      linarith
    have hlt : ∑ ω, r ω * chirpGap m h (M ω) (order ω) p < ∑ ω, r ω * Δ :=
      Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hcon ω).le (hr0 ω))
        ⟨ω0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon ω0) hω0⟩
    rw [← Finset.sum_mul, hr1, one_mul] at hlt
    linarith
  exact hcb m h hh hhc (M ω) (order ω) (hnd ω) p hω

end GwExponent.Streaming
