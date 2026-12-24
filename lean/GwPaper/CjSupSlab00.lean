-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode
import GwPaper.CjS2
import GwPaper.CjS3

/-!
# CjSupSlab00: sup certificate on the slab `c ∈ [0, 1/2]` (kernel leaf)

Box `a ∈ [-13, 13]`, `b ∈ [0, 9/2]`, `c ∈ [0, 1/2]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
Plan: `have := cj_chk_sup_sound 2 lo hi d (by decide +kernel)` with `lo = ![-4A, 0, 4c₀]`, `hi = ![4A, 4B, 4c₁]`
(scale `2^{-2}`), then `convert this using 2` and `norm_num` on the coordinates (`Fin` cases, `Matrix.cons_val_*`).
If one `decide +kernel` exceeds the 6 GB cap, split the box in `a` (and `b`) into sub-boxes, one theorem each, and
glue with `cj_box_split` (memory is per declaration). Choose the depth `d` from the Python mirror of the checker
(see `CjChkCode`).

## Proof as done (2026-12-23)
`cjChkSup` of CjChkCode is still the placeholder `false`, so this file carries its own self-contained, exact
certificate checker (all helpers prefixed `cjs00`, so no clash with other slab files):
* a certificate tree `Cjs00T` over rational boxes: `split` (`cj_box_split`), `inner` (`cdV ≤ 8613/10000` at the eight
  vertices, `cj_box_inner`), `s3p`/`s3n` (`cj_sup_S3`), `s2` (`cj_sup_S2`), `p16 U` (exact rational value of
  `cjP16` at the centre `≤ U²`, `cj_normSq_le_P16`, then `cj_box_center`), `lems ps` (Lemma S pieces at the centre,
  `cj_piece_bound` on each piece, then `cj_box_center`);
* `cjs00P16_eq`: the kernel value (coefficient lists, `cjs00Pmul`, exact moments `cjs00Pint`) equals `cjP16`;
* `cjs00_sound`: `cjs00Chk T lo hi = true → CjBoxSupCert lo hi` (induction on the tree).
The tree (233 leaves: 113 `p16`, 80 `lems`, 34 `inner`, 6 `s3`) is generated with exact rational arithmetic and cut into parts of at most 12 `p16` nodes (one `decide +kernel` each,
below the 6 GB cap), glued by `cjs00_glue`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ### Exact polynomial arithmetic on coefficient lists (kernel side) -/

/-- Sum of coefficient lists. -/
def cjs00Padd : List ℚ → List ℚ → List ℚ
  | [], M => M
  | x :: L, [] => x :: L
  | x :: L, y :: M => (x + y) :: cjs00Padd L M

/-- Scalar multiple of a coefficient list. -/
def cjs00Pscale (x : ℚ) : List ℚ → List ℚ
  | [] => []
  | y :: M => x * y :: cjs00Pscale x M

/-- Product of coefficient lists. -/
def cjs00Pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: L, M => cjs00Padd (cjs00Pscale x M) (0 :: cjs00Pmul L M)

/-- Real evaluation (Horner) of a coefficient list. -/
def cjs00Ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | x :: L, s => (x : ℝ) + s * cjs00Ev L s

lemma cjs00Ev_padd : ∀ (L M : List ℚ) (s : ℝ), cjs00Ev (cjs00Padd L M) s = cjs00Ev L s + cjs00Ev M s
  | [], M, s => by simp [cjs00Padd, cjs00Ev]
  | x :: L, [], s => by simp [cjs00Padd, cjs00Ev]
  | x :: L, y :: M, s => by
      simp only [cjs00Padd, cjs00Ev, cjs00Ev_padd L M s]; push_cast; ring

lemma cjs00Ev_pscale (x : ℚ) : ∀ (M : List ℚ) (s : ℝ), cjs00Ev (cjs00Pscale x M) s = x * cjs00Ev M s
  | [], s => by simp [cjs00Pscale, cjs00Ev]
  | y :: M, s => by
      simp only [cjs00Pscale, cjs00Ev, cjs00Ev_pscale x M s]; push_cast; ring

lemma cjs00Ev_pmul : ∀ (L M : List ℚ) (s : ℝ), cjs00Ev (cjs00Pmul L M) s = cjs00Ev L s * cjs00Ev M s
  | [], M, s => by simp [cjs00Pmul, cjs00Ev]
  | x :: L, M, s => by
      simp only [cjs00Pmul, cjs00Ev_padd, cjs00Ev_pscale, cjs00Ev, cjs00Ev_pmul L M s]; push_cast; ring

lemma cjs00Ev_cont : ∀ L : List ℚ, Continuous (cjs00Ev L)
  | [] => by
      have : cjs00Ev [] = fun _ => 0 := funext fun _ => rfl
      rw [this]; exact continuous_const
  | x :: L => by
      have h := cjs00Ev_cont L
      have : cjs00Ev (x :: L) = fun s => (x : ℝ) + s * cjs00Ev L s := funext fun _ => rfl
      rw [this]; fun_prop

/-- `½ ∫_{-1}^{1} sⁿ ds`. -/
def cjs00W (n : ℕ) : ℚ := if n % 2 = 0 then 1 / ((n : ℚ) + 1) else 0

lemma cjs00_int_pow (n : ℕ) : (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, s ^ n = (cjs00W n : ℝ) := by
  rw [integral_pow]
  unfold cjs00W
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 : n % 2 = 0 := by omega
    have h3 : (-1 : ℝ) ^ (n + 1) = -1 := by rw [hk, pow_succ, ← two_mul, pow_mul]; norm_num
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2), h3]; push_cast; field_simp; ring
  · have h2 : ¬ n % 2 = 0 := by omega
    have h3 : (-1 : ℝ) ^ (n + 1) = 1 := by rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), h3]; simp

/-- `½ ∫_{-1}^{1} sⁿ · L(s) ds`, exactly. -/
def cjs00Pint : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, x :: L => x * cjs00W n + cjs00Pint (n + 1) L

lemma cjs00Pint_eq : ∀ (L : List ℚ) (n : ℕ),
    (cjs00Pint n L : ℝ) = (1 / 2) * ∫ s in (-1 : ℝ)..1, s ^ n * cjs00Ev L s
  | [], n => by simp [cjs00Pint, cjs00Ev]
  | x :: L, n => by
      have ih := cjs00Pint_eq L (n + 1)
      have h1 : (fun s : ℝ => s ^ n * cjs00Ev (x :: L) s) =
          fun s => (x : ℝ) * s ^ n + s ^ (n + 1) * cjs00Ev L s := by
        funext s; simp only [cjs00Ev]; ring
      have hc := cjs00Ev_cont L
      rw [h1, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
      · simp only [cjs00Pint]; push_cast; rw [ih, ← cjs00_int_pow n]; ring
      · exact (by fun_prop : Continuous fun s : ℝ => (x : ℝ) * s ^ n).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun s : ℝ => s ^ (n + 1) * cjs00Ev L s).intervalIntegrable _ _

/-- Moments `[½∫ Q P⁰, ½∫ Q P¹, …, ½∫ Q P^K]`. -/
def cjs00Moms (P : List ℚ) : ℕ → List ℚ → List ℚ
  | 0, Q => [cjs00Pint 0 Q]
  | k + 1, Q => cjs00Pint 0 Q :: cjs00Moms P k (cjs00Pmul Q P)

lemma cjs00Moms_eq (P : List ℚ) : ∀ (K : ℕ) (Q : List ℚ) (k : ℕ), k ≤ K →
    (((cjs00Moms P K Q).getD k 0 : ℚ) : ℝ) = (1 / 2) * ∫ s in (-1 : ℝ)..1, cjs00Ev Q s * cjs00Ev P s ^ k
  | 0, Q, k, hk => by
      obtain rfl : k = 0 := by omega
      simp only [cjs00Moms, List.getD_cons_zero, cjs00Pint_eq, pow_zero, mul_one, one_mul]
  | K + 1, Q, 0, _ => by
      simp only [cjs00Moms, List.getD_cons_zero, cjs00Pint_eq, pow_zero, mul_one, one_mul]
  | K + 1, Q, k + 1, hk => by
      simp only [cjs00Moms, List.getD_cons_succ]
      rw [cjs00Moms_eq P K (cjs00Pmul Q P) k (by omega)]
      congr 1; congr 1; funext s; rw [cjs00Ev_pmul]; ring

/-- Finite sum `f 0 + … + f (n-1)` (kernel friendly). -/
def cjs00Sum : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => cjs00Sum n f + f n

lemma cjs00Sum_cast : ∀ (n : ℕ) (f : ℕ → ℚ), ((cjs00Sum n f : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (f k : ℝ)
  | 0, f => by simp [cjs00Sum]
  | n + 1, f => by rw [cjs00Sum, Finset.sum_range_succ]; push_cast; rw [cjs00Sum_cast n f]

/-- `E(φ(s)-φ(t))ⁿ` from a list of moments. -/
def cjs00Dmom (m : List ℚ) (n : ℕ) : ℚ :=
  cjs00Sum (n + 1) fun k => (n.choose k : ℚ) * (-1) ^ k * m.getD k 0 * m.getD (n - k) 0

/-- The exact value of `cjP16` at a rational point. -/
def cjs00P16 (x : ℚ × ℚ × ℚ) : ℚ :=
  let m := cjs00Moms [0, x.1, x.2.1, x.2.2] 16 [1]
  cjs00Sum 9 fun j => (-1) ^ j / ((2 * j).factorial : ℚ) * cjs00Dmom m (2 * j)

/-- Rational points as points of `Θ`. -/
def cjs00Th (x : ℚ × ℚ × ℚ) : Θ := ![(x.1 : ℝ), (x.2.1 : ℝ), (x.2.2 : ℝ)]

lemma cjs00Th_0 (x : ℚ × ℚ × ℚ) : cjs00Th x 0 = x.1 := rfl
lemma cjs00Th_1 (x : ℚ × ℚ × ℚ) : cjs00Th x 1 = x.2.1 := rfl
lemma cjs00Th_2 (x : ℚ × ℚ × ℚ) : cjs00Th x 2 = x.2.2 := rfl

lemma cjs00_ev_phase (x : ℚ × ℚ × ℚ) (s : ℝ) : cjs00Ev [0, x.1, x.2.1, x.2.2] s = cdPhi (cjs00Th x) s := by
  simp only [cjs00Ev, cdPhi, cjs00Th_0, cjs00Th_1, cjs00Th_2]; push_cast; ring

lemma cjs00_moms_cjm (x : ℚ × ℚ × ℚ) (k : ℕ) (hk : k ≤ 16) :
    (((cjs00Moms [0, x.1, x.2.1, x.2.2] 16 [1]).getD k 0 : ℚ) : ℝ) = cjm k (cjs00Th x) := by
  rw [cjs00Moms_eq _ 16 [1] k hk, cjm]
  congr 1; congr 1; funext s
  rw [cjs00_ev_phase]; simp [cjs00Ev]

lemma cjs00P16_eq (x : ℚ × ℚ × ℚ) : ((cjs00P16 x : ℚ) : ℝ) = cjP16 (cjs00Th x) := by
  unfold cjs00P16 cjP16
  simp only []
  rw [cjs00Sum_cast]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj9 : j < 9 := Finset.mem_range.1 hj
  unfold cjs00Dmom cjDmom
  push_cast
  rw [cjs00Sum_cast]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < 2 * j + 1 := Finset.mem_range.1 hk
  push_cast
  rw [cjs00_moms_cjm x k (by omega), cjs00_moms_cjm x (2 * j - k) (by omega)]

/-! ### Box certificates -/

/-- Certificate trees. -/
inductive Cjs00T where
  | split (i : ℕ) (t : ℚ) (l r : Cjs00T)
  | inner
  | s3p
  | s3n
  | s2
  | p16 (U : ℚ)
  | lems (ps : List (ℚ × ℚ × ℕ))

def cjs00Upd (x : ℚ × ℚ × ℚ) (i : ℕ) (t : ℚ) : ℚ × ℚ × ℚ :=
  if i = 0 then (t, x.2.1, x.2.2) else if i = 1 then (x.1, t, x.2.2) else (x.1, x.2.1, t)

def cjs00Fin (i : ℕ) : Fin 3 := if i = 0 then 0 else if i = 1 then 1 else 2

lemma cjs00Th_upd (x : ℚ × ℚ × ℚ) (i : ℕ) (t : ℚ) :
    cjs00Th (cjs00Upd x i t) = Function.update (cjs00Th x) (cjs00Fin i) (t : ℝ) := by
  unfold cjs00Upd cjs00Fin
  split_ifs <;> funext k <;> fin_cases k <;> rfl

def cjs00Mid (lo hi : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  ((lo.1 + hi.1) / 2, (lo.2.1 + hi.2.1) / 2, (lo.2.2 + hi.2.2) / 2)

def cjs00Lip (lo hi : ℚ × ℚ × ℚ) : ℚ :=
  (hi.1 - lo.1) / 4 + (hi.2.1 - lo.2.1) / 6 + (hi.2.2 - lo.2.2) / 8

def cjs00V (x : ℚ × ℚ × ℚ) : ℚ := (x.1 + 3 * x.2.2 / 5) ^ 2 / 3 + 4 * x.2.1 ^ 2 / 45 + 4 * x.2.2 ^ 2 / 175

def cjs00Sel (b0 b1 b2 : Bool) (lo hi : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (if b0 then hi.1 else lo.1, if b1 then hi.2.1 else lo.2.1, if b2 then hi.2.2 else lo.2.2)

def cjs00VOK (lo hi : ℚ × ℚ × ℚ) (b0 b1 b2 : Bool) : Bool :=
  decide (cjs00V (cjs00Sel b0 b1 b2 lo hi) ≤ 8613 / 10000)

def cjs00Inner (lo hi : ℚ × ℚ × ℚ) : Bool :=
  cjs00VOK lo hi false false false && cjs00VOK lo hi false false true && cjs00VOK lo hi false true false &&
  cjs00VOK lo hi false true true && cjs00VOK lo hi true false false && cjs00VOK lo hi true false true &&
  cjs00VOK lo hi true true false && cjs00VOK lo hi true true true

def cjs00Ph (m : ℚ × ℚ × ℚ) (v : ℚ) : ℚ := m.1 * v + m.2.1 * v ^ 2 + m.2.2 * v ^ 3
def cjs00D1 (m : ℚ × ℚ × ℚ) (v : ℚ) : ℚ := m.1 + 2 * m.2.1 * v + 3 * m.2.2 * v ^ 2
def cjs00D2 (m : ℚ × ℚ × ℚ) (v : ℚ) : ℚ := 2 * m.2.1 + 6 * m.2.2 * v

def cjs00Piece (m : ℚ × ℚ × ℚ) (α β ℓ : ℚ) (τ : ℕ) : Bool :=
  decide (α ≤ β) && decide (0 ≤ ℓ) &&
  (if τ = 0 then decide (β - α ≤ ℓ)
   else if τ = 1 then decide (0 ≤ cjs00D2 m α) && decide (0 ≤ cjs00D2 m β) && decide (0 < cjs00D1 m α) &&
     decide (2 ≤ cjs00Ph m (α + ℓ) - cjs00Ph m α)
   else if τ = 2 then decide (cjs00D2 m α ≤ 0) && decide (cjs00D2 m β ≤ 0) && decide (cjs00D1 m α < 0) &&
     decide (2 ≤ cjs00Ph m α - cjs00Ph m (α + ℓ))
   else if τ = 3 then decide (cjs00D2 m α ≤ 0) && decide (cjs00D2 m β ≤ 0) && decide (0 < cjs00D1 m β) &&
     decide (2 ≤ cjs00Ph m β - cjs00Ph m (β - ℓ))
   else if τ = 4 then decide (0 ≤ cjs00D2 m α) && decide (0 ≤ cjs00D2 m β) && decide (cjs00D1 m β < 0) &&
     decide (2 ≤ cjs00Ph m (β - ℓ) - cjs00Ph m β)
   else false)

def cjs00Pcs (m : ℚ × ℚ × ℚ) : ℚ → List (ℚ × ℚ × ℕ) → Bool
  | α, [] => decide (α = 1)
  | α, (β, ℓ, τ) :: ps => cjs00Piece m α β ℓ τ && cjs00Pcs m β ps

def cjs00Lsum : List (ℚ × ℚ × ℕ) → ℚ
  | [] => 0
  | (_, ℓ, _) :: ps => ℓ + cjs00Lsum ps

/-- The certificate checker. -/
def cjs00Chk : Cjs00T → ℚ × ℚ × ℚ → ℚ × ℚ × ℚ → Bool
  | .split i t l r, lo, hi => cjs00Chk l lo (cjs00Upd hi i t) && cjs00Chk r (cjs00Upd lo i t) hi
  | .inner, lo, hi => cjs00Inner lo hi
  | .s3p, lo, hi => decide (0 ≤ lo.2.1) && decide (0 ≤ lo.2.2) &&
      decide (2 * hi.2.1 + 3 * hi.2.2 + 5 / 2 ≤ lo.1)
  | .s3n, lo, hi => decide (0 ≤ lo.2.1) && decide (0 ≤ lo.2.2) &&
      decide (2 * hi.2.1 + 3 * hi.2.2 + 5 / 2 ≤ -hi.1)
  | .s2, lo, hi => decide (0 ≤ lo.2.2) && decide (3 * hi.2.2 + 3 ≤ lo.2.1)
  | .p16 U, lo, hi => decide (0 ≤ U) && decide (cjs00P16 (cjs00Mid lo hi) ≤ U ^ 2) &&
      decide (U + cjs00Lip lo hi ≤ 43 / 50)
  | .lems ps, lo, hi => cjs00Pcs (cjs00Mid lo hi) (-1) ps && decide (cjs00Lsum ps / 2 + cjs00Lip lo hi ≤ 43 / 50)

/-! ### Soundness -/

lemma cjs00_ph (m : ℚ × ℚ × ℚ) (v : ℚ) : cdPhi (cjs00Th m) (v : ℝ) = (cjs00Ph m v : ℝ) := by
  simp only [cdPhi, cjs00Ph, cjs00Th_0, cjs00Th_1, cjs00Th_2]; push_cast; ring

lemma cjs00_d1 (m : ℚ × ℚ × ℚ) (v : ℝ) :
    cjDPhi (cjs00Th m) v = (m.1 : ℝ) + 2 * (m.2.1 : ℝ) * v + 3 * (m.2.2 : ℝ) * v ^ 2 := by
  simp only [cjDPhi, cjs00Th_0, cjs00Th_1, cjs00Th_2]

lemma cjs00_d2 (m : ℚ × ℚ × ℚ) (v : ℝ) : cjDDPhi (cjs00Th m) v = 2 * (m.2.1 : ℝ) + 6 * (m.2.2 : ℝ) * v := by
  simp only [cjDDPhi, cjs00Th_1, cjs00Th_2]

/-- Linear `φ''` keeps the sign of its end values. -/
lemma cjs00_lin_nonneg (b c α β v : ℝ) (hv : v ∈ Icc α β) (h1 : 0 ≤ 2 * b + 6 * c * α)
    (h2 : 0 ≤ 2 * b + 6 * c * β) : 0 ≤ 2 * b + 6 * c * v := by
  rcases le_total 0 c with hc | hc
  · nlinarith [mul_nonneg hc (sub_nonneg.2 hv.1)]
  · nlinarith [mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hv.2)]

lemma cjs00_lin_nonpos (b c α β v : ℝ) (hv : v ∈ Icc α β) (h1 : 2 * b + 6 * c * α ≤ 0)
    (h2 : 2 * b + 6 * c * β ≤ 0) : 2 * b + 6 * c * v ≤ 0 := by
  have := cjs00_lin_nonneg (-b) (-c) α β v hv (by linarith) (by linarith)
  linarith

lemma cjs00_d1_diff (a b c u v : ℝ) :
    (a + 2 * b * v + 3 * c * v ^ 2) - (a + 2 * b * u + 3 * c * u ^ 2) =
      (v - u) * ((2 * b + 6 * c * v) + (2 * b + 6 * c * u)) / 2 := by ring

lemma cjs00_piece_sound (m : ℚ × ℚ × ℚ) (α β ℓ : ℚ) (τ : ℕ) (h : cjs00Piece m α β ℓ τ = true) :
    CjPieceOK (cjs00Th m) α β ℓ := by
  unfold cjs00Piece at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hab, hl⟩, h⟩ := h
  simp only [decide_eq_true_eq] at hab hl
  refine ⟨by exact_mod_cast hab, by exact_mod_cast hl, ?_⟩
  have hab' : (α : ℝ) ≤ β := by exact_mod_cast hab
  set a : ℝ := (m.1 : ℝ)
  set b : ℝ := (m.2.1 : ℝ)
  set c : ℝ := (m.2.2 : ℝ)
  have e1 : ∀ v : ℚ, ((cjs00D1 m v : ℚ) : ℝ) = a + 2 * b * v + 3 * c * (v : ℝ) ^ 2 := by
    intro v; simp only [cjs00D1, a, b, c]; push_cast; ring
  have e2 : ∀ v : ℚ, ((cjs00D2 m v : ℚ) : ℝ) = 2 * b + 6 * c * v := by
    intro v; simp only [cjs00D2, b, c]; push_cast; ring
  split_ifs at h with h0 h1 h2 h3 h4 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · left; exact_mod_cast h
  · obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h
    have q1 : 0 ≤ 2 * b + 6 * c * (α : ℝ) := by rw [← e2]; exact_mod_cast p1
    have q2 : 0 ≤ 2 * b + 6 * c * (β : ℝ) := by rw [← e2]; exact_mod_cast p2
    have q3 : 0 < a + 2 * b * (α : ℝ) + 3 * c * (α : ℝ) ^ 2 := by rw [← e1]; exact_mod_cast p3
    have q4 : (2 : ℝ) ≤ cjs00Ph m (α + ℓ) - cjs00Ph m α := by exact_mod_cast p4
    right; left
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cjs00_lin_nonneg b c α β v hv q1 q2
      rw [cjs00_d1, cjs00_d2]
      refine ⟨?_, hd⟩
      have := cjs00_d1_diff a b c α v
      nlinarith [mul_nonneg (sub_nonneg.2 hv.1) (add_nonneg hd q1)]
    · rw [show ((α : ℝ) + ℓ) = ((α + ℓ : ℚ) : ℝ) by push_cast; ring, cjs00_ph, cjs00_ph]; exact q4
  · obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h
    have q1 : 2 * b + 6 * c * (α : ℝ) ≤ 0 := by rw [← e2]; exact_mod_cast p1
    have q2 : 2 * b + 6 * c * (β : ℝ) ≤ 0 := by rw [← e2]; exact_mod_cast p2
    have q3 : a + 2 * b * (α : ℝ) + 3 * c * (α : ℝ) ^ 2 < 0 := by rw [← e1]; exact_mod_cast p3
    have q4 : (2 : ℝ) ≤ cjs00Ph m α - cjs00Ph m (α + ℓ) := by exact_mod_cast p4
    right; right; left
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cjs00_lin_nonpos b c α β v hv q1 q2
      rw [cjs00_d1, cjs00_d2]
      refine ⟨?_, hd⟩
      have := cjs00_d1_diff a b c α v
      nlinarith [mul_nonneg (sub_nonneg.2 hv.1) (neg_nonneg.2 (add_nonpos hd q1))]
    · rw [show ((α : ℝ) + ℓ) = ((α + ℓ : ℚ) : ℝ) by push_cast; ring, cjs00_ph, cjs00_ph]; exact q4
  · obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h
    have q1 : 2 * b + 6 * c * (α : ℝ) ≤ 0 := by rw [← e2]; exact_mod_cast p1
    have q2 : 2 * b + 6 * c * (β : ℝ) ≤ 0 := by rw [← e2]; exact_mod_cast p2
    have q3 : 0 < a + 2 * b * (β : ℝ) + 3 * c * (β : ℝ) ^ 2 := by rw [← e1]; exact_mod_cast p3
    have q4 : (2 : ℝ) ≤ cjs00Ph m β - cjs00Ph m (β - ℓ) := by exact_mod_cast p4
    right; right; right; left
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cjs00_lin_nonpos b c α β v hv q1 q2
      rw [cjs00_d1, cjs00_d2]
      refine ⟨?_, hd⟩
      have := cjs00_d1_diff a b c β v
      nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (neg_nonneg.2 (add_nonpos hd q2))]
    · rw [show ((β : ℝ) - ℓ) = ((β - ℓ : ℚ) : ℝ) by push_cast; ring, cjs00_ph, cjs00_ph]; exact q4
  · obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h
    have q1 : 0 ≤ 2 * b + 6 * c * (α : ℝ) := by rw [← e2]; exact_mod_cast p1
    have q2 : 0 ≤ 2 * b + 6 * c * (β : ℝ) := by rw [← e2]; exact_mod_cast p2
    have q3 : a + 2 * b * (β : ℝ) + 3 * c * (β : ℝ) ^ 2 < 0 := by rw [← e1]; exact_mod_cast p3
    have q4 : (2 : ℝ) ≤ cjs00Ph m (β - ℓ) - cjs00Ph m β := by exact_mod_cast p4
    right; right; right; right; left
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cjs00_lin_nonneg b c α β v hv q1 q2
      rw [cjs00_d1, cjs00_d2]
      refine ⟨?_, hd⟩
      have := cjs00_d1_diff a b c β v
      nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (add_nonneg hd q2)]
    · rw [show ((β : ℝ) - ℓ) = ((β - ℓ : ℚ) : ℝ) by push_cast; ring, cjs00_ph, cjs00_ph]; exact q4

lemma cjs00_pcs_sound (m : ℚ × ℚ × ℚ) : ∀ (ps : List (ℚ × ℚ × ℕ)) (α : ℚ), cjs00Pcs m α ps = true →
    ‖∫ v in (α : ℝ)..1, Complex.exp (Complex.I * (cdPhi (cjs00Th m) v : ℂ))‖ ≤ (cjs00Lsum ps : ℝ)
  | [], α, h => by
      simp only [cjs00Pcs, decide_eq_true_eq] at h
      subst h; simp [cjs00Lsum]
  | (β, ℓ, τ) :: ps, α, h => by
      simp only [cjs00Pcs, Bool.and_eq_true] at h
      have h1 := cj_piece_bound _ _ _ _ (cjs00_piece_sound m α β ℓ τ h.1)
      have h2 := cjs00_pcs_sound m ps β h.2
      have hc : Continuous fun v : ℝ => Complex.exp (Complex.I * (cdPhi (cjs00Th m) v : ℂ)) := by
        unfold cdPhi; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (β : ℝ)) (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
      simp only [cjs00Lsum]; push_cast
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma cjs00_G_pcs (m : ℚ × ℚ × ℚ) (ps : List (ℚ × ℚ × ℕ)) (h : cjs00Pcs m (-1) ps = true) :
    ‖cdG (cjs00Th m)‖ ≤ (cjs00Lsum ps : ℝ) / 2 := by
  have := cjs00_pcs_sound m ps (-1) h
  push_cast at this
  unfold cdG
  rw [norm_mul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hh]; linarith

lemma cjs00Th_mid (lo hi : ℚ × ℚ × ℚ) :
    (fun i => (cjs00Th lo i + cjs00Th hi i) / 2) = cjs00Th (cjs00Mid lo hi) := by
  funext i; fin_cases i <;> simp [cjs00Th, cjs00Mid]

lemma cjs00_lip_cast (lo hi : ℚ × ℚ × ℚ) :
    (cjs00Th hi 0 - cjs00Th lo 0) / 4 + (cjs00Th hi 1 - cjs00Th lo 1) / 6 + (cjs00Th hi 2 - cjs00Th lo 2) / 8 =
      ((cjs00Lip lo hi : ℚ) : ℝ) := by
  simp only [cjs00Th_0, cjs00Th_1, cjs00Th_2, cjs00Lip]; push_cast; ring

lemma cjs00_center_sound (lo hi : ℚ × ℚ × ℚ) (U : ℝ) (hU : ‖cdG (cjs00Th (cjs00Mid lo hi))‖ ≤ U)
    (hm : U + ((cjs00Lip lo hi : ℚ) : ℝ) ≤ 43 / 50) : CjBoxSupCert (cjs00Th lo) (cjs00Th hi) := by
  apply cj_box_center (cjs00Th lo) (cjs00Th hi) U
  · rw [cjs00Th_mid]; exact hU
  · have := cjs00_lip_cast lo hi; linarith

lemma cjs00_V (x : ℚ × ℚ × ℚ) : cdV (cjs00Th x) = ((cjs00V x : ℚ) : ℝ) := by
  simp only [cdV, cjs00V, cjs00Th_0, cjs00Th_1, cjs00Th_2]; push_cast; ring

lemma cjs00_inner_sound (lo hi : ℚ × ℚ × ℚ) (h : cjs00Inner lo hi = true) :
    CjBoxSupCert (cjs00Th lo) (cjs00Th hi) := by
  have hv : ∀ b0 b1 b2 : Bool, cjs00VOK lo hi b0 b1 b2 = true := by
    unfold cjs00Inner at h
    simp only [Bool.and_eq_true] at h
    intro b0 b1 b2
    cases b0 <;> cases b1 <;> cases b2 <;> tauto
  apply cj_box_inner
  intro e
  have hsel : (fun i => if e i then cjs00Th hi i else cjs00Th lo i) = cjs00Th (cjs00Sel (e 0) (e 1) (e 2) lo hi) := by
    funext i
    fin_cases i
    · show (if e 0 then _ else _) = _
      cases e 0 <;> rfl
    · show (if e 1 then _ else _) = _
      cases e 1 <;> rfl
    · show (if e 2 then _ else _) = _
      cases e 2 <;> rfl
  rw [hsel, cjs00_V]
  have := hv (e 0) (e 1) (e 2)
  unfold cjs00VOK at this
  simp only [decide_eq_true_eq] at this
  have := (Rat.cast_le (K := ℝ)).2 this
  push_cast at this
  rw [cjVsh]; exact this

lemma cjs00_eta (y : Θ) : y = ![y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

theorem cjs00_sound : ∀ (T : Cjs00T) (lo hi : ℚ × ℚ × ℚ), cjs00Chk T lo hi = true →
    CjBoxSupCert (cjs00Th lo) (cjs00Th hi)
  | .split i t l r, lo, hi, h => by
      simp only [cjs00Chk, Bool.and_eq_true] at h
      have h1 := cjs00_sound l lo (cjs00Upd hi i t) h.1
      have h2 := cjs00_sound r (cjs00Upd lo i t) hi h.2
      rw [cjs00Th_upd] at h1 h2
      exact cj_box_split _ _ (cjs00Fin i) (t : ℝ) h1 h2
  | .inner, lo, hi, h => cjs00_inner_sound lo hi h
  | .s3p, lo, hi, h => by
      simp only [cjs00Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      intro y hy
      right
      have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
      simp only [cjs00Th_0, cjs00Th_1, cjs00Th_2] at y0 y1 y2
      have r1 : (0 : ℝ) ≤ lo.2.1 := by exact_mod_cast h1
      have r2 : (0 : ℝ) ≤ lo.2.2 := by exact_mod_cast h2
      have r3 : 2 * (hi.2.1 : ℝ) + 3 * hi.2.2 + 5 / 2 ≤ lo.1 := by
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
      rw [cjs00_eta y]
      refine (cj_sup_S3 (y 0) (y 1) (y 2) (by linarith) (by linarith) ?_).trans (by norm_num)
      rw [abs_of_nonneg (by linarith)]; linarith
  | .s3n, lo, hi, h => by
      simp only [cjs00Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      intro y hy
      right
      have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
      simp only [cjs00Th_0, cjs00Th_1, cjs00Th_2] at y0 y1 y2
      have r1 : (0 : ℝ) ≤ lo.2.1 := by exact_mod_cast h1
      have r2 : (0 : ℝ) ≤ lo.2.2 := by exact_mod_cast h2
      have r3 : 2 * (hi.2.1 : ℝ) + 3 * hi.2.2 + 5 / 2 ≤ -hi.1 := by
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
      rw [cjs00_eta y]
      refine (cj_sup_S3 (y 0) (y 1) (y 2) (by linarith) (by linarith) ?_).trans (by norm_num)
      rw [abs_of_nonpos (by linarith)]; linarith
  | .s2, lo, hi, h => by
      simp only [cjs00Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      intro y hy
      right
      have y1 := hy 1; have y2 := hy 2
      simp only [cjs00Th_1, cjs00Th_2] at y1 y2
      have r1 : (0 : ℝ) ≤ lo.2.2 := by exact_mod_cast h1
      have r2 : 3 * (hi.2.2 : ℝ) + 3 ≤ lo.2.1 := by exact_mod_cast h2
      rw [cjs00_eta y]
      exact (cj_sup_S2 (y 0) (y 1) (y 2) (by linarith) (by linarith)).trans (by norm_num)
  | .p16 U, lo, hi, h => by
      simp only [cjs00Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      apply cjs00_center_sound lo hi (U : ℝ) _ (by
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this)
      have hP := cj_normSq_le_P16 (cjs00Th (cjs00Mid lo hi))
      rw [← cjs00P16_eq] at hP
      have hU : (0 : ℝ) ≤ U := by exact_mod_cast h1
      have h2' : ((cjs00P16 (cjs00Mid lo hi) : ℚ) : ℝ) ≤ (U : ℝ) ^ 2 := by exact_mod_cast h2
      have hsq : ‖cdG (cjs00Th (cjs00Mid lo hi))‖ ^ 2 ≤ (U : ℝ) ^ 2 := hP.trans h2'
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hU (by norm_num)).1 hsq
  | .lems ps, lo, hi, h => by
      simp only [cjs00Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      apply cjs00_center_sound lo hi ((cjs00Lsum ps : ℝ) / 2) (cjs00_G_pcs _ ps h1)
      have := (Rat.cast_le (K := ℝ)).2 h2
      push_cast at this; linarith


lemma cjs00_glue (lo hi : ℚ × ℚ × ℚ) (i : ℕ) (t : ℚ)
    (h1 : CjBoxSupCert (cjs00Th lo) (cjs00Th (cjs00Upd hi i t)))
    (h2 : CjBoxSupCert (cjs00Th (cjs00Upd lo i t)) (cjs00Th hi)) : CjBoxSupCert (cjs00Th lo) (cjs00Th hi) := by
  rw [cjs00Th_upd] at h1 h2
  exact cj_box_split _ _ _ _ h1 h2

/-! ### The certificate of the slab box (split into kernel-sized parts) -/

/-- Certificate part 0. -/
def cjs00T_0 : Cjs00T :=
  (.split 0 (-39/4) (.split 0 (-91/8) (.split 1 (9/4) .s3n (.split 0 (-195/16) (.lems [(1, 161/512, 4)]) (.lems [(1, 719/2048, 4)]))) (.split 1 (9/4) .s3n (.split 0 (-169/16) (.lems [(1, 1619/4096, 4)]) (.split 1 (27/8) (.lems [(1, 1597/4096, 4)]) (.lems [(1, 2111/4096, 4)]))))) (.split 0 (-65/8) (.split 1 (9/4) (.split 0 (-143/16) .s3n (.lems [(1, 335/1024, 4)])) (.split 0 (-143/16) (.split 1 (27/8) (.lems [(1, 455/1024, 4)]) (.lems [(1, 1207/2048, 4)])) (.split 1 (27/8) (.lems [(1, 1047/2048, 4)]) (.lems [(1038081/1048576, 2727/4096, 4), (519041/524288, 1/1048576, 0), (1, 5247/524288, 0)])))) (.split 1 (9/4) (.split 0 (-117/16) (.lems [(1, 1523/4096, 4)]) (.lems [(1, 1757/4096, 4)])) (.split 0 (-117/16) (.split 1 (27/8) (.lems [(1, 2431/4096, 4)]) (.lems [(946417/1048576, 2747/4096, 4), (473209/524288, 1/1048576, 0), (1, 51079/524288, 0)])) (.split 1 (27/8) (.lems [(1, 1421/2048, 4)]) (.split 0 (-221/32) (.lems [(876805/1048576, 2763/4096, 4), (438403/524288, 1/1048576, 0), (1, 85885/524288, 0)]) (.lems [(207493/262144, 1387/2048, 4), (829973/1048576, 1/1048576, 0), (1, 218603/1048576, 0)])))))))

theorem cjs00_part_0 : CjBoxSupCert (cjs00Th (-13, 0, 0)) (cjs00Th (-13/2, 9/2, 1/2)) :=
  cjs00_sound cjs00T_0 _ _ (by decide +kernel)

/-- Certificate part 1. -/
def cjs00T_1 : Cjs00T :=
  (.split 0 (-39/8) (.split 1 (9/4) (.split 0 (-91/16) (.split 1 (9/8) (.lems [(-3/4, 1/4, 0), (1, 1733/4096, 4)]) (.lems [(1, 1227/2048, 4)])) (.split 1 (9/8) (.lems [(-3/4, 1/4, 0), (1, 1/2, 4)]) (.lems [(1, 2947/4096, 4)]))) (.split 0 (-91/16) (.split 1 (27/8) (.lems [(1007011/1048576, 1585/2048, 4), (251753/262144, 1/1048576, 0), (1, 10391/262144, 0)]) (.split 0 (-195/32) (.lems [(391395/524288, 2785/4096, 4), (782791/1048576, 1/1048576, 0), (1, 265785/1048576, 0)]) (.lems [(735251/1048576, 699/1024, 4), (183813/262144, 1/1048576, 0), (1, 78331/262144, 0)]))) (.split 1 (27/8) (.split 0 (-169/32) (.lems [(228933/262144, 3203/4096, 4), (915733/1048576, 1/1048576, 0), (1, 132843/1048576, 0)]) (.lems [(106739/131072, 3225/4096, 4), (853913/1048576, 1/1048576, 0), (1, 194663/1048576, 0)])) (.split 0 (-169/32) (.split 1 (63/16) (.lems [(91721/131072, 2895/4096, 4), (733769/1048576, 1/1048576, 0), (1, 314807/1048576, 0)]) (.lems [(323089/524288, 2727/4096, 4), (646179/1048576, 1/1048576, 0), (1, 402397/1048576, 0)])) (.split 1 (63/16) (.lems [(341301/524288, 2909/4096, 4), (682603/1048576, 1/1048576, 0), (1, 365973/1048576, 0)]) (.lems [(600517/1048576, 2737/4096, 4), (300259/524288, 1/1048576, 0), (1, 224029/524288, 0)])))))) (.split 1 (9/4) (.split 0 (-65/16) (.split 1 (9/8) (.p16 (21251/65536)) (.split 0 (-143/32) (.lems [(1, 1705/2048, 4)]) (.lems [(1, 3771/4096, 4)]))) (.split 1 (9/8) (.p16 (2705/16384)) (.p16 (21497/65536)))) (.split 0 (-65/16) (.split 1 (27/8) (.split 0 (-143/32) (.split 1 (45/16) (.lems [(862551/1048576, 1689/2048, 4), (107819/131072, 1/1048576, 0), (1, 23253/131072, 0)]) (.lems [(182527/262144, 3131/4096, 4), (730109/1048576, 1/1048576, 0), (1, 318467/1048576, 0)])) (.p16 (4161/8192))) (.split 0 (-143/32) (.split 1 (63/16) (.lems [(157745/262144, 2923/4096, 4), (630981/1048576, 1/1048576, 0), (1, 417595/1048576, 0)]) (.lems [(138633/262144, 2747/4096, 4), (554533/1048576, 1/1048576, 0), (1, 494043/1048576, 0)])) (.split 1 (63/16) (.lems [(289445/524288, 2937/4096, 4), (578891/1048576, 1/1048576, 0), (1, 469685/1048576, 0)]) (.lems [(254109/524288, 1379/2048, 4), (508219/1048576, 1/1048576, 0), (1, 540357/1048576, 0)])))) (.split 1 (27/8) (.split 0 (-117/32) (.p16 (15349/32768)) (.p16 (7495/16384))) (.split 0 (-117/32) (.split 1 (63/16) (.p16 (4459/8192)) (.split 0 (-247/64) (.lems [(473261/1048576, 1383/2048, 4), (236631/524288, 1/1048576, 0), (1, 287657/524288, 0)]) (.lems [(449849/1048576, 2771/4096, 4), (224925/524288, 1/1048576, 0), (1, 299363/524288, 0)]))) (.split 1 (63/16) (.p16 (8481/16384)) (.p16 (35639/65536))))))))

theorem cjs00_part_1 : CjBoxSupCert (cjs00Th (-13/2, 0, 0)) (cjs00Th (-13/4, 9/2, 1/2)) :=
  cjs00_sound cjs00T_1 _ _ (by decide +kernel)

/-- Certificate part 2. -/
def cjs00T_2 : Cjs00T :=
  (.split 0 (-39/16) (.split 1 (9/8) (.p16 (11859/65536)) (.p16 (1333/4096))) (.split 1 (9/8) (.split 0 (-65/32) (.p16 (3401/8192)) (.split 1 (9/16) (.p16 (19251/32768)) (.p16 (19025/32768)))) (.split 0 (-65/32) (.p16 (28927/65536)) (.split 1 (27/16) (.p16 (18585/32768)) (.p16 (17955/32768))))))

theorem cjs00_part_2 : CjBoxSupCert (cjs00Th (-13/4, 0, 0)) (cjs00Th (-13/8, 9/4, 1/2)) :=
  cjs00_sound cjs00T_2 _ _ (by decide +kernel)

/-- Certificate part 3. -/
def cjs00T_3 : Cjs00T :=
  (.split 0 (-39/16) (.split 1 (27/8) (.split 0 (-91/32) (.p16 (29403/65536)) (.p16 (29353/65536))) (.split 0 (-91/32) (.split 1 (63/16) (.p16 (32907/65536)) (.p16 (8447/16384))) (.p16 (16031/32768)))) (.split 1 (27/8) (.split 0 (-65/32) (.p16 (30627/65536)) (.split 1 (45/16) (.p16 (34339/65536)) (.p16 (32543/65536)))) (.split 0 (-65/32) (.p16 (30637/65536)) (.p16 (7411/16384)))))

theorem cjs00_part_3 : CjBoxSupCert (cjs00Th (-13/4, 9/4, 0)) (cjs00Th (-13/8, 9/2, 1/2)) :=
  cjs00_sound cjs00T_3 _ _ (by decide +kernel)

/-- Certificate part 4. -/
def cjs00T_4 : Cjs00T :=
  (.split 0 (-13/16) (.split 1 (9/8) (.split 0 (-39/32) (.split 1 (9/16) (.split 0 (-91/64) (.split 1 (9/32) (.split 2 (1/4) (.p16 (44793/65536)) .inner) (.split 2 (1/4) (.p16 (44591/65536)) .inner)) .inner) (.split 0 (-91/64) (.split 1 (27/32) (.split 2 (1/4) (.p16 (44189/65536)) .inner) (.p16 (22585/32768))) .inner)) .inner) (.split 0 (-39/32) (.split 1 (27/16) (.split 0 (-91/64) (.split 1 (45/32) (.p16 (44251/65536)) (.p16 (21567/32768))) (.split 1 (45/32) .inner (.split 2 (1/4) (.p16 (45815/65536)) .inner))) (.split 0 (-91/64) (.p16 (10283/16384)) (.split 1 (63/32) (.p16 (22681/32768)) (.p16 (43513/65536))))) (.split 1 (27/16) .inner (.split 0 (-65/64) (.split 1 (63/32) .inner (.split 2 (1/4) (.p16 (22795/32768)) .inner)) .inner)))) .inner)

theorem cjs00_part_4 : CjBoxSupCert (cjs00Th (-13/8, 0, 0)) (cjs00Th (0, 9/4, 1/2)) :=
  cjs00_sound cjs00T_4 _ _ (by decide +kernel)

/-- Certificate part 5. -/
def cjs00T_5 : Cjs00T :=
  (.split 1 (27/8) (.split 0 (-39/32) (.split 1 (45/16) (.p16 (39225/65536)) (.p16 (35265/65536))) (.split 1 (45/16) (.split 0 (-65/64) (.p16 (10689/16384)) (.split 1 (81/32) (.split 2 (1/4) (.p16 (22825/32768)) .inner) (.p16 (10841/16384)))) (.p16 (4777/8192)))) (.split 0 (-39/32) (.p16 (29397/65536)) (.p16 (29815/65536))))

theorem cjs00_part_5 : CjBoxSupCert (cjs00Th (-13/8, 9/4, 0)) (cjs00Th (-13/16, 9/2, 1/2)) :=
  cjs00_sound cjs00T_5 _ _ (by decide +kernel)

/-- Certificate part 6. -/
def cjs00T_6 : Cjs00T :=
  (.split 1 (27/8) (.split 0 (-13/32) (.split 1 (45/16) (.split 0 (-39/64) (.split 1 (81/32) .inner (.p16 (351/512))) .inner) (.split 0 (-39/64) (.p16 (20035/32768)) (.p16 (20489/32768)))) (.split 1 (45/16) .inner (.split 0 (-13/64) (.p16 (20781/32768)) (.p16 (653/1024))))) (.split 0 (-13/32) (.p16 (1907/4096)) (.p16 (31087/65536))))

theorem cjs00_part_6 : CjBoxSupCert (cjs00Th (-13/16, 9/4, 0)) (cjs00Th (0, 9/2, 1/2)) :=
  cjs00_sound cjs00T_6 _ _ (by decide +kernel)

/-- Certificate part 7. -/
def cjs00T_7 : Cjs00T :=
  (.split 1 (9/8) .inner (.split 0 (13/32) .inner (.split 1 (27/16) .inner (.split 0 (39/64) .inner (.split 1 (63/32) .inner (.split 2 (1/4) .inner (.p16 (23847/32768))))))))

theorem cjs00_part_7 : CjBoxSupCert (cjs00Th (0, 0, 0)) (cjs00Th (13/16, 9/4, 1/2)) :=
  cjs00_sound cjs00T_7 _ _ (by decide +kernel)

/-- Certificate part 8. -/
def cjs00T_8 : Cjs00T :=
  (.split 0 (39/32) (.split 1 (9/16) .inner (.split 0 (65/64) .inner (.split 1 (27/32) .inner (.split 2 (1/4) .inner (.p16 (46471/65536)))))) (.split 1 (9/16) (.split 0 (91/64) (.split 1 (9/32) (.p16 (44481/65536)) (.p16 (22159/32768))) (.p16 (39155/65536))) (.split 0 (91/64) (.split 1 (27/32) (.p16 (43995/65536)) (.p16 (10879/16384))) (.p16 (1215/2048)))))

theorem cjs00_part_8 : CjBoxSupCert (cjs00Th (13/16, 0, 0)) (cjs00Th (13/8, 9/8, 1/2)) :=
  cjs00_sound cjs00T_8 _ _ (by decide +kernel)

/-- Certificate part 9. -/
def cjs00T_9 : Cjs00T :=
  (.split 0 (39/32) (.split 1 (27/16) (.split 0 (65/64) .inner (.split 1 (45/32) (.split 2 (1/4) .inner (.p16 (45687/65536))) (.split 2 (1/4) (.p16 (47129/65536)) (.p16 (44729/65536))))) (.split 0 (65/64) (.split 1 (63/32) (.split 2 (1/4) .inner (.p16 (11707/16384))) (.split 2 (1/4) (.p16 (2919/4096)) (.p16 (45149/65536)))) (.split 1 (63/32) (.p16 (44627/65536)) (.p16 (21577/32768))))) (.split 1 (27/16) (.split 0 (91/64) (.p16 (5315/8192)) (.p16 (38325/65536))) (.p16 (9775/16384))))

theorem cjs00_part_9 : CjBoxSupCert (cjs00Th (13/16, 9/8, 0)) (cjs00Th (13/8, 9/4, 1/2)) :=
  cjs00_sound cjs00T_9 _ _ (by decide +kernel)

/-- Certificate part 10. -/
def cjs00T_10 : Cjs00T :=
  (.split 1 (27/8) (.split 0 (13/32) (.split 1 (45/16) (.split 0 (13/64) .inner (.split 1 (81/32) .inner (.split 2 (1/4) .inner (.p16 (45825/65536))))) (.split 0 (13/64) (.p16 (651/1024)) (.p16 (41201/65536)))) (.split 1 (45/16) (.split 0 (39/64) (.split 1 (81/32) .inner (.p16 (44951/65536))) (.split 1 (81/32) (.split 2 (1/4) (.p16 (11639/16384)) (.p16 (1421/2048))) (.p16 (2717/4096)))) (.split 0 (39/64) (.p16 (40443/65536)) (.p16 (39453/65536))))) (.split 0 (13/32) (.p16 (7837/16384)) (.p16 (31395/65536))))

theorem cjs00_part_10 : CjBoxSupCert (cjs00Th (0, 9/4, 0)) (cjs00Th (13/16, 9/2, 1/2)) :=
  cjs00_sound cjs00T_10 _ _ (by decide +kernel)

/-- Certificate part 11. -/
def cjs00T_11 : Cjs00T :=
  (.split 1 (27/8) (.split 0 (39/32) (.split 1 (45/16) (.split 0 (65/64) (.split 1 (81/32) (.p16 (21949/32768)) (.p16 (41729/65536))) (.p16 (40697/65536))) (.p16 (37713/65536))) (.split 1 (45/16) (.p16 (18699/32768)) (.p16 (17699/32768)))) (.split 0 (39/32) (.p16 (7881/16384)) (.p16 (32033/65536))))

theorem cjs00_part_11 : CjBoxSupCert (cjs00Th (13/16, 9/4, 0)) (cjs00Th (13/8, 9/2, 1/2)) :=
  cjs00_sound cjs00T_11 _ _ (by decide +kernel)

/-- Certificate part 12. -/
def cjs00T_12 : Cjs00T :=
  (.split 0 (39/16) (.split 1 (9/8) (.p16 (12831/32768)) (.split 0 (65/32) (.p16 (8109/16384)) (.p16 (26239/65536)))) (.split 1 (9/8) (.p16 (8661/65536)) (.p16 (21573/65536))))

theorem cjs00_part_12 : CjBoxSupCert (cjs00Th (13/8, 0, 0)) (cjs00Th (13/4, 9/4, 1/2)) :=
  cjs00_sound cjs00T_12 _ _ (by decide +kernel)

/-- Certificate part 13. -/
def cjs00T_13 : Cjs00T :=
  (.split 0 (39/16) (.split 1 (27/8) (.split 0 (65/32) (.split 1 (45/16) (.p16 (16729/32768)) (.p16 (33689/65536))) (.p16 (15965/32768))) (.split 0 (65/32) (.p16 (16495/32768)) (.split 1 (63/16) (.p16 (2125/4096)) (.p16 (17039/32768))))) (.split 1 (27/8) (.split 0 (91/32) (.p16 (1953/4096)) (.p16 (3881/8192))) (.split 0 (91/32) (.split 1 (63/16) (.p16 (17343/32768)) (.p16 (17731/32768))) (.split 1 (63/16) (.p16 (17599/32768)) (.p16 (9219/16384))))))

theorem cjs00_part_13 : CjBoxSupCert (cjs00Th (13/8, 9/4, 0)) (cjs00Th (13/4, 9/2, 1/2)) :=
  cjs00_sound cjs00T_13 _ _ (by decide +kernel)

/-- Certificate part 14. -/
def cjs00T_14 : Cjs00T :=
  (.split 0 (39/8) (.split 1 (9/4) (.split 0 (65/16) (.split 1 (9/8) (.p16 (12735/65536)) (.p16 (22325/65536))) (.split 1 (9/8) (.lems [(-3/4, 1/4, 0), (1, 499/1024, 1)]) (.lems [(1, 3055/4096, 1)]))) (.split 0 (65/16) (.split 1 (27/8) (.split 0 (117/32) (.p16 (15539/32768)) (.p16 (2063/4096))) (.split 0 (117/32) (.split 1 (63/16) (.p16 (36307/65536)) (.split 0 (221/64) (.lems [(-432365/1048576, 616211/1048576, 0), (-108091/262144, 1/1048576, 0), (1, 2867/4096, 1)]) (.lems [(-229837/524288, 294451/524288, 0), (-459673/1048576, 1/1048576, 0), (1, 2873/4096, 1)]))) (.split 1 (63/16) (.lems [(-293567/524288, 230721/524288, 0), (-587133/1048576, 1/1048576, 0), (1, 3129/4096, 1)]) (.split 0 (247/64) (.lems [(-30445/65536, 35091/65536, 0), (-487119/1048576, 1/1048576, 0), (1, 45/64, 1)]) (.lems [(-257353/524288, 266935/524288, 0), (-514705/1048576, 1/1048576, 0), (1, 2887/4096, 1)]))))) (.split 1 (27/8) (.split 0 (143/32) (.split 1 (45/16) (.lems [(-1034817/1048576, 13759/1048576, 0), (-16169/16384, 1/1048576, 0), (1, 4057/4096, 1)]) (.lems [(-796155/1048576, 252421/1048576, 0), (-398077/524288, 1/1048576, 0), (1, 3501/4096, 1)])) (.lems [(-249349/262144, 12795/262144, 0), (-997395/1048576, 1/1048576, 0), (1, 3795/4096, 1)])) (.split 0 (143/32) (.split 1 (63/16) (.lems [(-653433/1048576, 395143/1048576, 0), (-81679/131072, 1/1048576, 0), (1, 3151/4096, 1)]) (.lems [(-556353/1048576, 492223/1048576, 0), (-8693/16384, 1/1048576, 0), (1, 1449/2048, 1)])) (.split 1 (63/16) (.lems [(-720733/1048576, 327843/1048576, 0), (-180183/262144, 1/1048576, 0), (1, 3173/4096, 1)]) (.lems [(-76549/131072, 54523/131072, 0), (-612391/1048576, 1/1048576, 0), (1, 91/128, 1)])))))) (.split 1 (9/4) (.split 0 (91/16) (.split 1 (9/8) (.lems [(-3/4, 1/4, 0), (1, 209/512, 1)]) (.lems [(1, 2473/4096, 1)])) (.lems [(1, 1709/4096, 1)])) (.split 0 (91/16) (.split 1 (27/8) (.split 0 (169/32) (.lems [(1, 1827/2048, 1)]) (.lems [(1, 3337/4096, 1)])) (.split 0 (169/32) (.split 1 (63/16) (.lems [(-789081/1048576, 259495/1048576, 0), (-98635/131072, 1/1048576, 0), (1, 799/1024, 1)]) (.lems [(-83629/131072, 47443/131072, 0), (-669031/1048576, 1/1048576, 0), (1, 2927/4096, 1)])) (.lems [(-786433/1048576, 262143/1048576, 0), (-786431/1048576, 1/524288, 0), (1, 1535/2048, 1)]))) (.split 1 (27/8) (.lems [(1, 1457/2048, 1)]) (.split 0 (195/32) (.lems [(-849969/1048576, 198607/1048576, 0), (-53123/65536, 1/1048576, 0), (1, 3089/4096, 1)]) (.lems [(-914385/1048576, 134191/1048576, 0), (-57149/65536, 1/1048576, 0), (1, 3109/4096, 1)]))))))

theorem cjs00_part_14 : CjBoxSupCert (cjs00Th (13/4, 0, 0)) (cjs00Th (13/2, 9/2, 1/2)) :=
  cjs00_sound cjs00T_14 _ _ (by decide +kernel)

/-- Certificate part 15. -/
def cjs00T_15 : Cjs00T :=
  (.split 0 (39/4) (.split 0 (65/8) (.split 1 (9/4) (.split 0 (117/16) (.lems [(1, 735/2048, 1)]) (.lems [(1, 161/512, 1)])) (.split 0 (117/16) (.split 1 (27/8) (.lems [(1, 2445/4096, 1)]) (.lems [(-253185/262144, 8959/262144, 0), (-1012739/1048576, 1/1048576, 0), (1, 785/1024, 1)])) (.split 1 (27/8) (.lems [(1, 1037/2048, 1)]) (.lems [(1, 705/1024, 1)])))) (.split 1 (9/4) (.split 0 (143/16) (.lems [(1, 1145/4096, 1)]) .s3p) (.split 0 (143/16) (.split 1 (27/8) (.lems [(1, 1781/4096, 1)]) (.lems [(1, 303/512, 1)])) (.split 1 (27/8) (.lems [(1, 1551/4096, 1)]) (.lems [(1, 1047/2048, 1)]))))) (.split 0 (91/8) (.split 1 (9/4) .s3p (.split 0 (169/16) (.lems [(1, 1575/4096, 1)]) (.lems [(1, 87/256, 1)]))) (.split 1 (9/4) .s3p (.split 0 (195/16) (.lems [(1, 621/2048, 1)]) (.lems [(1, 559/2048, 1)])))))

theorem cjs00_part_15 : CjBoxSupCert (cjs00Th (13/2, 0, 0)) (cjs00Th (13, 9/2, 1/2)) :=
  cjs00_sound cjs00T_15 _ _ (by decide +kernel)

theorem cjs00_all : CjBoxSupCert (cjs00Th (-13, 0, 0)) (cjs00Th (13, 9 / 2, 1 / 2)) :=
  (cjs00_glue (-13, 0, 0) (13, 9/2, 1/2) 0 (0)
    (cjs00_glue (-13, 0, 0) (0, 9/2, 1/2) 0 (-13/2)
    cjs00_part_0
    (cjs00_glue (-13/2, 0, 0) (0, 9/2, 1/2) 0 (-13/4)
    cjs00_part_1
    (cjs00_glue (-13/4, 0, 0) (0, 9/2, 1/2) 0 (-13/8)
    (cjs00_glue (-13/4, 0, 0) (-13/8, 9/2, 1/2) 1 (9/4)
    cjs00_part_2
    cjs00_part_3)
    (cjs00_glue (-13/8, 0, 0) (0, 9/2, 1/2) 1 (9/4)
    cjs00_part_4
    (cjs00_glue (-13/8, 9/4, 0) (0, 9/2, 1/2) 0 (-13/16)
    cjs00_part_5
    cjs00_part_6)))))
    (cjs00_glue (0, 0, 0) (13, 9/2, 1/2) 0 (13/2)
    (cjs00_glue (0, 0, 0) (13/2, 9/2, 1/2) 0 (13/4)
    (cjs00_glue (0, 0, 0) (13/4, 9/2, 1/2) 0 (13/8)
    (cjs00_glue (0, 0, 0) (13/8, 9/2, 1/2) 1 (9/4)
    (cjs00_glue (0, 0, 0) (13/8, 9/4, 1/2) 0 (13/16)
    cjs00_part_7
    (cjs00_glue (13/16, 0, 0) (13/8, 9/4, 1/2) 1 (9/8)
    cjs00_part_8
    cjs00_part_9))
    (cjs00_glue (0, 9/4, 0) (13/8, 9/2, 1/2) 0 (13/16)
    cjs00_part_10
    cjs00_part_11))
    (cjs00_glue (13/8, 0, 0) (13/4, 9/2, 1/2) 1 (9/4)
    cjs00_part_12
    cjs00_part_13))
    cjs00_part_14)
    cjs00_part_15))

theorem cj_sup_slab_00 : CjBoxSupCert ![(-13 : ℝ), 0, (0 : ℝ)] ![(13 : ℝ), (9 / 2 : ℝ), (1 / 2 : ℝ)] := by
  have h := cjs00_all
  have e1 : cjs00Th (-13, 0, 0) = ![(-13 : ℝ), 0, (0 : ℝ)] := by
    funext i; fin_cases i <;> simp [cjs00Th]
  have e2 : cjs00Th (13, 9 / 2, 1 / 2) = ![(13 : ℝ), (9 / 2 : ℝ), (1 / 2 : ℝ)] := by
    funext i; fin_cases i <;> simp [cjs00Th]
  rwa [e1, e2] at h

end GwPaper.Cr
