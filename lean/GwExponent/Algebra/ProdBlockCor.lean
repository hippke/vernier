-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdBlock
import GwExponent.Algebra.ProdChi2Chirp

/-!
# ATTACK2 Cor 1.2: block window for products, chirp (package `ProdBlockCor`)

Blocks `B_t` (`t ∈ s ≠ ∅`, pairwise disjoint) whose letters lie in sample sets `S_t`; `Z` depends only on the union
and is centred in each block. Then at every chirp label
  `|u_Z(θ)| ≤ σ_Z ∏_t √(e^{h² |S_t| / n} - 1)`                                     (`chirp_block_bound`),
and if the blocks in `s' ⊆ s` are short (`4 h² |S_t| ≤ n`):
  `u_Z(θ)² ≤ σ_Z² · 0.29^{|s'|} · e^{h² ∑_{t ∈ s \ s'} |S_t| / n}`                  (`chirp_block_short`).
So a detector with `|u_Z(θ)| ≥ c σ_Z` at one label (mean shift, spread, any label average) has
`c² ≤ 0.29^{#short blocks} e^{(energy of the long blocks)}`; with all blocks short, `c² ≤ 0.29^T`
(`chirp_block_adv`). (Bounding the long blocks by `e^{h²}` would cost a factor `e^{L^{2a}}`, superpolynomial in `n`.)
Every sum of products of centred block factors satisfies the hypotheses (`chirp_sumprod_bound`).
Source: ATTACK2.md Cor 1.2 (i)-(iv). Deviation: (ii)-(iv) are stated as the one inequality `chirp_block_adv`
(equal blocks, trees with `2^d` leaves and segments of length `n^{-δ}` are instances with all blocks short).

Proof plan.
1. `chirp_block_bound`: `block_shift_bound` and, factorwise, `Real.sqrt_le_sqrt` of `chirp_blockChi2_le`
   (`Finset.prod_le_prod`, factors `≥ 0`).
2. `chirp_block_short`: square step 1 (`sq_abs`, `mul_pow`, `Finset.prod_pow`, `Real.sq_sqrt`, `e^x - 1 ≥ 0` for
   `x ≥ 0`). Split `∏_s = ∏_{s'} · ∏_{s \ s'}` (`Finset.prod_sdiff`). On `s'`: `exp_sub_one_le`
   (`x_t = h²|S_t|/m³ ≤ 1/4`), `Finset.prod_le_pow_card`. On `s \ s'`: `e^x - 1 ≤ e^x`, `∏ e^{x_t} = e^{∑ x_t}`
   (`Real.exp_sum`, `Finset.mul_sum`, `Finset.sum_div`).
3. `chirp_block_adv`: `c² σ² ≤ u² ≤ σ² · …` (`sq_le_sq'`/`pow_le_pow_left₀`), divide by `σ² > 0`.
4. `chirp_sumprod_bound`: `Z = ∑_r w_r ∏_t centre(g r t)`. `DepOn (s.biUnion B) Z`: each product by `depOn_prod`
   (`depOn_centre`), sums/scalings of `DepOn` functions are `DepOn` (unfold). `CentredIn (B t) Z` for `t ∈ s`:
   `centredIn_sum`, `centredIn_smul`, `centredIn_prod_centre`. Then step 1.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [DecidableEq κ] {α : Type*}

/-- Scaling a function that depends only on `A` keeps the dependence on `A`. -/
private theorem depOn_smul_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Finset ι} (c : ℝ)
    {q : (ι → Bool) → ℝ} (hq : DepOn A q) : DepOn A (fun x => c * q x) := by
  intro x x' hx
  show c * q x = c * q x'
  rw [hq x x' hx]

/-- A finite sum of functions that depend only on `A` depends only on `A`. -/
private theorem depOn_sum_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} {A : Finset ι}
    (rs : Finset β) (f : β → (ι → Bool) → ℝ) (hf : ∀ r ∈ rs, DepOn A (f r)) :
    DepOn A (fun x => ∑ r ∈ rs, f r x) := by
  intro x x' hx
  exact Finset.sum_congr rfl fun r hr => hf r hr x x' hx

theorem chirp_block_bound (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (s : Finset κ) (hs : s.Nonempty)
    (B : κ → Finset (CIdx m)) (hdisj : (s : Set κ).PairwiseDisjoint B) (S : κ → Finset (Fin (m ^ 3)))
    (hBS : ∀ t ∈ s, ∀ i ∈ B t, i.1 ∈ S t) (Z : (CIdx m → Bool) → ℝ) (hZ : DepOn (s.biUnion B) Z)
    (hFI : ∀ t ∈ s, CentredIn (B t) Z) (θ : Label m) :
    |shift (chirpMean m h) Z θ| ≤
      Real.sqrt (nullVar Z) * ∏ t ∈ s, Real.sqrt (Real.exp (h ^ 2 * (S t).card / (m : ℝ) ^ 3) - 1) := by
  refine (block_shift_bound (chirpMean m h) s hs B hdisj Z hZ hFI θ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine Finset.prod_le_prod₀ (fun t _ => Real.sqrt_nonneg _) ?_
  intro t ht
  exact Real.sqrt_le_sqrt (chirp_blockChi2_le m hm h θ (B t) (S t) (fun i hi => hBS t ht i hi))

theorem chirp_block_short (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (s s' : Finset κ) (hs : s.Nonempty) (hs' : s' ⊆ s)
    (B : κ → Finset (CIdx m)) (hdisj : (s : Set κ).PairwiseDisjoint B) (S : κ → Finset (Fin (m ^ 3)))
    (hBS : ∀ t ∈ s, ∀ i ∈ B t, i.1 ∈ S t) (hshort : ∀ t ∈ s', 4 * h ^ 2 * (S t).card ≤ (m : ℝ) ^ 3)
    (Z : (CIdx m → Bool) → ℝ) (hZ : DepOn (s.biUnion B) Z) (hFI : ∀ t ∈ s, CentredIn (B t) Z) (θ : Label m) :
    shift (chirpMean m h) Z θ ^ 2 ≤
      nullVar Z * (29 / 100 : ℝ) ^ s'.card * Real.exp (h ^ 2 * (∑ t ∈ s \ s', ((S t).card : ℝ)) / (m : ℝ) ^ 3) := by
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hxnn : ∀ t : κ, 0 ≤ h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3 := fun t => by positivity
  -- `a t = e^{x_t} - 1 ≥ 0` with `x_t = h² |S_t| / m³ ≥ 0`
  have key : ∀ t : κ, 0 ≤ Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1 := fun t => by
    linarith [Real.add_one_le_exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3), hxnn t]
  -- step 1 squared: `shift² ≤ σ² ∏_s a_t`
  have hbound := chirp_block_bound m hm h s hs B hdisj S hBS Z hZ hFI θ
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (nullVar_nonneg Z)] at h1
  have hP2 : (∏ t ∈ s, Real.sqrt (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1)) ^ 2
      = ∏ t ∈ s, (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun t _ => Real.sq_sqrt (key t)
  rw [hP2] at h1
  -- split the product over `s` into `s \ s'` (long blocks) and `s'` (short blocks)
  have hsplit : ∏ t ∈ s, (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1)
      = (∏ t ∈ s \ s', (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1))
        * ∏ t ∈ s', (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1) :=
    (Finset.prod_sdiff hs').symm
  rw [hsplit] at h1
  -- short blocks: `x_t ≤ 1/4`, so `a_t ≤ 29/100`
  have hx_le : ∀ t ∈ s', h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3 ≤ 1 / 4 := fun t ht => by
    rw [div_le_iff₀ hn]
    linarith [hshort t ht]
  have hB0 : ∏ t ∈ s', (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1)
      ≤ (29 / 100 : ℝ) ^ s'.card := by
    calc ∏ t ∈ s', (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1)
        ≤ ∏ t ∈ s', (29 / 100 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => key t) (fun t ht => exp_sub_one_le (hx_le t ht))
      _ = (29 / 100 : ℝ) ^ s'.card := Finset.prod_const _
  have hB0nn : 0 ≤ ∏ t ∈ s', (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1) :=
    Finset.prod_nonneg fun t _ => key t
  -- long blocks: `a_t ≤ e^{x_t}` and `∏ e^{x_t} = e^{∑ x_t}`
  have hA : ∏ t ∈ s \ s', (Real.exp (h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3) - 1)
      ≤ Real.exp (h ^ 2 * (∑ t ∈ s \ s', ((S t).card : ℝ)) / (m : ℝ) ^ 3) := by
    have hsum : h ^ 2 * (∑ t ∈ s \ s', ((S t).card : ℝ)) / (m : ℝ) ^ 3
        = ∑ t ∈ s \ s', h ^ 2 * ((S t).card : ℝ) / (m : ℝ) ^ 3 := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hsum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => key t) (fun t _ => by linarith)
  have hmul := mul_le_mul hA hB0 hB0nn (Real.exp_nonneg _)
  have hfin := mul_le_mul_of_nonneg_left hmul (nullVar_nonneg Z)
  refine h1.trans (le_trans hfin (le_of_eq ?_))
  ring

theorem chirp_block_adv (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (s s' : Finset κ) (hs : s.Nonempty) (hs' : s' ⊆ s)
    (B : κ → Finset (CIdx m)) (hdisj : (s : Set κ).PairwiseDisjoint B) (S : κ → Finset (Fin (m ^ 3)))
    (hBS : ∀ t ∈ s, ∀ i ∈ B t, i.1 ∈ S t) (hshort : ∀ t ∈ s', 4 * h ^ 2 * (S t).card ≤ (m : ℝ) ^ 3)
    (Z : (CIdx m → Bool) → ℝ) (hZ : DepOn (s.biUnion B) Z) (hFI : ∀ t ∈ s, CentredIn (B t) Z)
    (hσ : 0 < nullVar Z) {c : ℝ} (θ : Label m) (hdet : c * Real.sqrt (nullVar Z) ≤ |shift (chirpMean m h) Z θ|)
    (hc : 0 ≤ c) :
    c ^ 2 ≤ (29 / 100 : ℝ) ^ s'.card * Real.exp (h ^ 2 * (∑ t ∈ s \ s', ((S t).card : ℝ)) / (m : ℝ) ^ 3) := by
  have hs2 := chirp_block_short m hm h s s' hs hs' B hdisj S hBS hshort Z hZ hFI θ
  -- the detector inequality squared: `c² σ² ≤ shift²`
  have h2 : (c * Real.sqrt (nullVar Z)) ^ 2 ≤ |shift (chirpMean m h) Z θ| ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc (Real.sqrt_nonneg _)) hdet 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (nullVar_nonneg Z)] at h2
  have h3 : nullVar Z * c ^ 2 ≤
      nullVar Z * ((29 / 100 : ℝ) ^ s'.card * Real.exp (h ^ 2 * (∑ t ∈ s \ s', ((S t).card : ℝ)) / (m : ℝ) ^ 3)) := by
    calc nullVar Z * c ^ 2 = c ^ 2 * nullVar Z := mul_comm _ _
      _ ≤ nullVar Z * (29 / 100 : ℝ) ^ s'.card * Real.exp (h ^ 2 * (∑ t ∈ s \ s', ((S t).card : ℝ)) / (m : ℝ) ^ 3) :=
          h2.trans hs2
      _ = nullVar Z * ((29 / 100 : ℝ) ^ s'.card * Real.exp (h ^ 2 * (∑ t ∈ s \ s', ((S t).card : ℝ)) / (m : ℝ) ^ 3)) := by
          ring
  exact le_of_mul_le_mul_left h3 hσ

theorem chirp_sumprod_bound (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (s : Finset κ) (hs : s.Nonempty)
    (B : κ → Finset (CIdx m)) (hdisj : (s : Set κ).PairwiseDisjoint B) (S : κ → Finset (Fin (m ^ 3)))
    (hBS : ∀ t ∈ s, ∀ i ∈ B t, i.1 ∈ S t) (rs : Finset α) (w : α → ℝ) (g : α → κ → (CIdx m → Bool) → ℝ)
    (hg : ∀ r ∈ rs, ∀ t ∈ s, DepOn (B t) (g r t)) (θ : Label m) :
    |shift (chirpMean m h) (fun x => ∑ r ∈ rs, w r * ∏ t ∈ s, centre (g r t) x) θ| ≤
      Real.sqrt (nullVar (fun x => ∑ r ∈ rs, w r * ∏ t ∈ s, centre (g r t) x)) *
        ∏ t ∈ s, Real.sqrt (Real.exp (h ^ 2 * (S t).card / (m : ℝ) ^ 3) - 1) := by
  -- the detector is `DepOn` the union of the blocks and centred in each block
  have hZ : DepOn (s.biUnion B) (fun x => ∑ r ∈ rs, w r * ∏ t ∈ s, centre (g r t) x) :=
    depOn_sum_aux rs _ fun r hr =>
      depOn_smul_aux (w r)
        (depOn_prod s B (fun t => centre (g r t)) fun t ht => depOn_centre (hg r hr t ht))
  have hFI : ∀ t ∈ s, CentredIn (B t) (fun x => ∑ r ∈ rs, w r * ∏ t' ∈ s, centre (g r t') x) :=
    fun t ht => centredIn_sum rs _ fun r hr =>
      centredIn_smul (w r) (centredIn_prod_centre s B hdisj (g r) (fun t' ht' => hg r hr t' ht') ht)
  exact chirp_block_bound m hm h s hs B hdisj S hBS _ hZ hFI θ

end GwExponent.Algebra
