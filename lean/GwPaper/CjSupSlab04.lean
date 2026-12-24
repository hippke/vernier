-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode
import GwPaper.CjS2
import GwPaper.CjS3

/-!
# CjSupSlab04: sup certificate on the slab `c ∈ [2, 5/2]` (kernel leaf)

Box `a ∈ [-31, 31]`, `b ∈ [0, 21/2]`, `c ∈ [2, 5/2]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
Plan: `have := cj_chk_sup_sound 2 lo hi d (by decide +kernel)` with `lo = ![-4A, 0, 4c₀]`, `hi = ![4A, 4B, 4c₁]`
(scale `2^{-2}`), then `convert this using 2` and `norm_num` on the coordinates (`Fin` cases, `Matrix.cons_val_*`).
If one `decide +kernel` exceeds the 6 GB cap, split the box in `a` (and `b`) into sub-boxes, one theorem each, and
glue with `cj_box_split` (memory is per declaration). Choose the depth `d` from the Python mirror of the checker
(see `CjChkCode`).
## Proof as done (2026-12-23)
`cjChkSup` of CjChkCode is still the placeholder `false`, so this file carries its own self-contained, exact
certificate checker (the one of CjSupSlab00, all helpers prefixed `cjs04`, so no clash with other slab files):
* a certificate tree `Cjs04T` over rational boxes: `split` (`cj_box_split`), `inner` (`cdV ≤ 8613/10000` at the eight
  vertices, `cj_box_inner`), `s3p`/`s3n` (`cj_sup_S3`), `s2` (`cj_sup_S2`), `p16 U` (exact rational value of
  `cjP16` at the centre `≤ U²`, `cj_normSq_le_P16`, then `cj_box_center`), `lems ps` (Lemma S pieces at the centre,
  `cj_piece_bound` on each piece, then `cj_box_center`);
* `cjs04P16_eq`: the kernel value (coefficient lists, exact moments) equals `cjP16`;
* `cjs04_sound`: `cjs04Chk T lo hi = true → CjBoxSupCert lo hi` (induction on the tree).
The tree (1046 leaves: 211 `p16`, 774 `lems`, 31 `inner`, 30 `s3`) is generated with exact rational arithmetic and cut into kernel-sized parts (one `decide +kernel` each, below
the 6 GB cap), glued by `cjs04_glue`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ### Exact polynomial arithmetic on coefficient lists (kernel side) -/

/-- Sum of coefficient lists. -/
def cjs04Padd : List ℚ → List ℚ → List ℚ
  | [], M => M
  | x :: L, [] => x :: L
  | x :: L, y :: M => (x + y) :: cjs04Padd L M

/-- Scalar multiple of a coefficient list. -/
def cjs04Pscale (x : ℚ) : List ℚ → List ℚ
  | [] => []
  | y :: M => x * y :: cjs04Pscale x M

/-- Product of coefficient lists. -/
def cjs04Pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: L, M => cjs04Padd (cjs04Pscale x M) (0 :: cjs04Pmul L M)

/-- Real evaluation (Horner) of a coefficient list. -/
def cjs04Ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | x :: L, s => (x : ℝ) + s * cjs04Ev L s

lemma cjs04Ev_padd : ∀ (L M : List ℚ) (s : ℝ), cjs04Ev (cjs04Padd L M) s = cjs04Ev L s + cjs04Ev M s
  | [], M, s => by simp [cjs04Padd, cjs04Ev]
  | x :: L, [], s => by simp [cjs04Padd, cjs04Ev]
  | x :: L, y :: M, s => by
      simp only [cjs04Padd, cjs04Ev, cjs04Ev_padd L M s]; push_cast; ring

lemma cjs04Ev_pscale (x : ℚ) : ∀ (M : List ℚ) (s : ℝ), cjs04Ev (cjs04Pscale x M) s = x * cjs04Ev M s
  | [], s => by simp [cjs04Pscale, cjs04Ev]
  | y :: M, s => by
      simp only [cjs04Pscale, cjs04Ev, cjs04Ev_pscale x M s]; push_cast; ring

lemma cjs04Ev_pmul : ∀ (L M : List ℚ) (s : ℝ), cjs04Ev (cjs04Pmul L M) s = cjs04Ev L s * cjs04Ev M s
  | [], M, s => by simp [cjs04Pmul, cjs04Ev]
  | x :: L, M, s => by
      simp only [cjs04Pmul, cjs04Ev_padd, cjs04Ev_pscale, cjs04Ev, cjs04Ev_pmul L M s]; push_cast; ring

lemma cjs04Ev_cont : ∀ L : List ℚ, Continuous (cjs04Ev L)
  | [] => by
      have : cjs04Ev [] = fun _ => 0 := funext fun _ => rfl
      rw [this]; exact continuous_const
  | x :: L => by
      have h := cjs04Ev_cont L
      have : cjs04Ev (x :: L) = fun s => (x : ℝ) + s * cjs04Ev L s := funext fun _ => rfl
      rw [this]; fun_prop

/-- `½ ∫_{-1}^{1} sⁿ ds`. -/
def cjs04W (n : ℕ) : ℚ := if n % 2 = 0 then 1 / ((n : ℚ) + 1) else 0

lemma cjs04_int_pow (n : ℕ) : (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, s ^ n = (cjs04W n : ℝ) := by
  rw [integral_pow]
  unfold cjs04W
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 : n % 2 = 0 := by omega
    have h3 : (-1 : ℝ) ^ (n + 1) = -1 := by rw [hk, pow_succ, ← two_mul, pow_mul]; norm_num
    rw [ite_cond_eq_true _ _ (eq_true h2), h3]; push_cast; field_simp; ring
  · have h2 : ¬ n % 2 = 0 := by omega
    have h3 : (-1 : ℝ) ^ (n + 1) = 1 := by rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
    rw [ite_cond_eq_false _ _ (eq_false h2), h3]; simp

/-- `½ ∫_{-1}^{1} sⁿ · L(s) ds`, exactly. -/
def cjs04Pint : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, x :: L => x * cjs04W n + cjs04Pint (n + 1) L

lemma cjs04Pint_eq : ∀ (L : List ℚ) (n : ℕ),
    (cjs04Pint n L : ℝ) = (1 / 2) * ∫ s in (-1 : ℝ)..1, s ^ n * cjs04Ev L s
  | [], n => by simp [cjs04Pint, cjs04Ev]
  | x :: L, n => by
      have ih := cjs04Pint_eq L (n + 1)
      have h1 : (fun s : ℝ => s ^ n * cjs04Ev (x :: L) s) =
          fun s => (x : ℝ) * s ^ n + s ^ (n + 1) * cjs04Ev L s := by
        funext s; simp only [cjs04Ev]; ring
      have hc := cjs04Ev_cont L
      rw [h1, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
      · simp only [cjs04Pint]; push_cast; rw [ih, ← cjs04_int_pow n]; ring
      · exact (by fun_prop : Continuous fun s : ℝ => (x : ℝ) * s ^ n).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun s : ℝ => s ^ (n + 1) * cjs04Ev L s).intervalIntegrable _ _

/-- Moments `[½∫ Q P⁰, ½∫ Q P¹, …, ½∫ Q P^K]`. -/
def cjs04Moms (P : List ℚ) : ℕ → List ℚ → List ℚ
  | 0, Q => [cjs04Pint 0 Q]
  | k + 1, Q => cjs04Pint 0 Q :: cjs04Moms P k (cjs04Pmul Q P)

lemma cjs04Moms_eq (P : List ℚ) : ∀ (K : ℕ) (Q : List ℚ) (k : ℕ), k ≤ K →
    (((cjs04Moms P K Q).getD k 0 : ℚ) : ℝ) = (1 / 2) * ∫ s in (-1 : ℝ)..1, cjs04Ev Q s * cjs04Ev P s ^ k
  | 0, Q, k, hk => by
      obtain rfl : k = 0 := by omega
      simp only [cjs04Moms, List.getD_cons_zero, cjs04Pint_eq, pow_zero, mul_one, one_mul]
  | K + 1, Q, 0, _ => by
      simp only [cjs04Moms, List.getD_cons_zero, cjs04Pint_eq, pow_zero, mul_one, one_mul]
  | K + 1, Q, k + 1, hk => by
      simp only [cjs04Moms, List.getD_cons_succ]
      rw [cjs04Moms_eq P K (cjs04Pmul Q P) k (by omega)]
      congr 1; congr 1; funext s; rw [cjs04Ev_pmul]; ring

/-- Finite sum `f 0 + … + f (n-1)` (kernel friendly). -/
def cjs04Sum : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => cjs04Sum n f + f n

lemma cjs04Sum_cast : ∀ (n : ℕ) (f : ℕ → ℚ), ((cjs04Sum n f : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (f k : ℝ)
  | 0, f => by simp [cjs04Sum]
  | n + 1, f => by rw [cjs04Sum, Finset.sum_range_succ]; push_cast; rw [cjs04Sum_cast n f]

/-- `E(φ(s)-φ(t))ⁿ` from a list of moments. -/
def cjs04Dmom (m : List ℚ) (n : ℕ) : ℚ :=
  cjs04Sum (n + 1) fun k => (n.choose k : ℚ) * (-1) ^ k * m.getD k 0 * m.getD (n - k) 0

/-- The exact value of `cjP16` at a rational point. -/
def cjs04P16 (x : ℚ × ℚ × ℚ) : ℚ :=
  let m := cjs04Moms [0, x.1, x.2.1, x.2.2] 16 [1]
  cjs04Sum 9 fun j => (-1) ^ j / ((2 * j).factorial : ℚ) * cjs04Dmom m (2 * j)

/-- Rational points as points of `Θ`. -/
def cjs04Th (x : ℚ × ℚ × ℚ) : Θ := ![(x.1 : ℝ), (x.2.1 : ℝ), (x.2.2 : ℝ)]

lemma cjs04Th_0 (x : ℚ × ℚ × ℚ) : cjs04Th x 0 = x.1 := rfl
lemma cjs04Th_1 (x : ℚ × ℚ × ℚ) : cjs04Th x 1 = x.2.1 := rfl
lemma cjs04Th_2 (x : ℚ × ℚ × ℚ) : cjs04Th x 2 = x.2.2 := rfl

lemma cjs04_ev_phase (x : ℚ × ℚ × ℚ) (s : ℝ) : cjs04Ev [0, x.1, x.2.1, x.2.2] s = cdPhi (cjs04Th x) s := by
  simp only [cjs04Ev, cdPhi, cjs04Th_0, cjs04Th_1, cjs04Th_2]; push_cast; ring

lemma cjs04_moms_cjm (x : ℚ × ℚ × ℚ) (k : ℕ) (hk : k ≤ 16) :
    (((cjs04Moms [0, x.1, x.2.1, x.2.2] 16 [1]).getD k 0 : ℚ) : ℝ) = cjm k (cjs04Th x) := by
  rw [cjs04Moms_eq _ 16 [1] k hk, cjm]
  congr 1; congr 1; funext s
  rw [cjs04_ev_phase]; simp [cjs04Ev]

lemma cjs04P16_eq (x : ℚ × ℚ × ℚ) : ((cjs04P16 x : ℚ) : ℝ) = cjP16 (cjs04Th x) := by
  unfold cjs04P16 cjP16
  simp only []
  rw [cjs04Sum_cast]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj9 : j < 9 := Finset.mem_range.1 hj
  unfold cjs04Dmom cjDmom
  push_cast
  rw [cjs04Sum_cast]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < 2 * j + 1 := Finset.mem_range.1 hk
  push_cast
  rw [cjs04_moms_cjm x k (by omega), cjs04_moms_cjm x (2 * j - k) (by omega)]

/-! ### Box certificates -/

/-- Certificate trees. -/
inductive Cjs04T where
  | split (i : ℕ) (t : ℚ) (l r : Cjs04T)
  | inner
  | s3p
  | s3n
  | s2
  | p16 (U : ℚ)
  | lems (ps : List (ℚ × ℚ × ℕ))

def cjs04Upd (x : ℚ × ℚ × ℚ) (i : ℕ) (t : ℚ) : ℚ × ℚ × ℚ :=
  if i = 0 then (t, x.2.1, x.2.2) else if i = 1 then (x.1, t, x.2.2) else (x.1, x.2.1, t)

def cjs04Fin (i : ℕ) : Fin 3 := if i = 0 then 0 else if i = 1 then 1 else 2

lemma cjs04Th_upd (x : ℚ × ℚ × ℚ) (i : ℕ) (t : ℚ) :
    cjs04Th (cjs04Upd x i t) = Function.update (cjs04Th x) (cjs04Fin i) (t : ℝ) := by
  unfold cjs04Upd cjs04Fin
  split_ifs <;> funext k <;> fin_cases k <;> rfl

def cjs04Mid (lo hi : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  ((lo.1 + hi.1) / 2, (lo.2.1 + hi.2.1) / 2, (lo.2.2 + hi.2.2) / 2)

def cjs04Lip (lo hi : ℚ × ℚ × ℚ) : ℚ :=
  (hi.1 - lo.1) / 4 + (hi.2.1 - lo.2.1) / 6 + (hi.2.2 - lo.2.2) / 8

def cjs04V (x : ℚ × ℚ × ℚ) : ℚ := (x.1 + 3 * x.2.2 / 5) ^ 2 / 3 + 4 * x.2.1 ^ 2 / 45 + 4 * x.2.2 ^ 2 / 175

def cjs04Sel (b0 b1 b2 : Bool) (lo hi : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (if b0 then hi.1 else lo.1, if b1 then hi.2.1 else lo.2.1, if b2 then hi.2.2 else lo.2.2)

def cjs04VOK (lo hi : ℚ × ℚ × ℚ) (b0 b1 b2 : Bool) : Bool :=
  decide (cjs04V (cjs04Sel b0 b1 b2 lo hi) ≤ 8613 / 10000)

def cjs04Inner (lo hi : ℚ × ℚ × ℚ) : Bool :=
  cjs04VOK lo hi false false false && cjs04VOK lo hi false false true && cjs04VOK lo hi false true false &&
  cjs04VOK lo hi false true true && cjs04VOK lo hi true false false && cjs04VOK lo hi true false true &&
  cjs04VOK lo hi true true false && cjs04VOK lo hi true true true

def cjs04Ph (m : ℚ × ℚ × ℚ) (v : ℚ) : ℚ := m.1 * v + m.2.1 * v ^ 2 + m.2.2 * v ^ 3
def cjs04D1 (m : ℚ × ℚ × ℚ) (v : ℚ) : ℚ := m.1 + 2 * m.2.1 * v + 3 * m.2.2 * v ^ 2
def cjs04D2 (m : ℚ × ℚ × ℚ) (v : ℚ) : ℚ := 2 * m.2.1 + 6 * m.2.2 * v

def cjs04Piece (m : ℚ × ℚ × ℚ) (α β ℓ : ℚ) (τ : ℕ) : Bool :=
  decide (α ≤ β) && decide (0 ≤ ℓ) &&
  (if τ = 0 then decide (β - α ≤ ℓ)
   else if τ = 1 then decide (0 ≤ cjs04D2 m α) && decide (0 ≤ cjs04D2 m β) && decide (0 < cjs04D1 m α) &&
     decide (2 ≤ cjs04Ph m (α + ℓ) - cjs04Ph m α)
   else if τ = 2 then decide (cjs04D2 m α ≤ 0) && decide (cjs04D2 m β ≤ 0) && decide (cjs04D1 m α < 0) &&
     decide (2 ≤ cjs04Ph m α - cjs04Ph m (α + ℓ))
   else if τ = 3 then decide (cjs04D2 m α ≤ 0) && decide (cjs04D2 m β ≤ 0) && decide (0 < cjs04D1 m β) &&
     decide (2 ≤ cjs04Ph m β - cjs04Ph m (β - ℓ))
   else if τ = 4 then decide (0 ≤ cjs04D2 m α) && decide (0 ≤ cjs04D2 m β) && decide (cjs04D1 m β < 0) &&
     decide (2 ≤ cjs04Ph m (β - ℓ) - cjs04Ph m β)
   else false)

def cjs04Pcs (m : ℚ × ℚ × ℚ) : ℚ → List (ℚ × ℚ × ℕ) → Bool
  | α, [] => decide (α = 1)
  | α, (β, ℓ, τ) :: ps => cjs04Piece m α β ℓ τ && cjs04Pcs m β ps

def cjs04Lsum : List (ℚ × ℚ × ℕ) → ℚ
  | [] => 0
  | (_, ℓ, _) :: ps => ℓ + cjs04Lsum ps

/-- The certificate checker. -/
def cjs04Chk : Cjs04T → ℚ × ℚ × ℚ → ℚ × ℚ × ℚ → Bool
  | .split i t l r, lo, hi => cjs04Chk l lo (cjs04Upd hi i t) && cjs04Chk r (cjs04Upd lo i t) hi
  | .inner, lo, hi => cjs04Inner lo hi
  | .s3p, lo, hi => decide (0 ≤ lo.2.1) && decide (0 ≤ lo.2.2) &&
      decide (2 * hi.2.1 + 3 * hi.2.2 + 5 / 2 ≤ lo.1)
  | .s3n, lo, hi => decide (0 ≤ lo.2.1) && decide (0 ≤ lo.2.2) &&
      decide (2 * hi.2.1 + 3 * hi.2.2 + 5 / 2 ≤ -hi.1)
  | .s2, lo, hi => decide (0 ≤ lo.2.2) && decide (3 * hi.2.2 + 3 ≤ lo.2.1)
  | .p16 U, lo, hi => decide (0 ≤ U) && decide (cjs04P16 (cjs04Mid lo hi) ≤ U ^ 2) &&
      decide (U + cjs04Lip lo hi ≤ 43 / 50)
  | .lems ps, lo, hi => cjs04Pcs (cjs04Mid lo hi) (-1) ps && decide (cjs04Lsum ps / 2 + cjs04Lip lo hi ≤ 43 / 50)

/-! ### Soundness -/

lemma cjs04_ph (m : ℚ × ℚ × ℚ) (v : ℚ) : cdPhi (cjs04Th m) (v : ℝ) = (cjs04Ph m v : ℝ) := by
  simp only [cdPhi, cjs04Ph, cjs04Th_0, cjs04Th_1, cjs04Th_2]; push_cast; ring

lemma cjs04_d1 (m : ℚ × ℚ × ℚ) (v : ℝ) :
    cjDPhi (cjs04Th m) v = (m.1 : ℝ) + 2 * (m.2.1 : ℝ) * v + 3 * (m.2.2 : ℝ) * v ^ 2 := by
  simp only [cjDPhi, cjs04Th_0, cjs04Th_1, cjs04Th_2]

lemma cjs04_d2 (m : ℚ × ℚ × ℚ) (v : ℝ) : cjDDPhi (cjs04Th m) v = 2 * (m.2.1 : ℝ) + 6 * (m.2.2 : ℝ) * v := by
  simp only [cjDDPhi, cjs04Th_1, cjs04Th_2]

/-- Linear `φ''` keeps the sign of its end values. -/
lemma cjs04_lin_nonneg (b c α β v : ℝ) (hv : v ∈ Icc α β) (h1 : 0 ≤ 2 * b + 6 * c * α)
    (h2 : 0 ≤ 2 * b + 6 * c * β) : 0 ≤ 2 * b + 6 * c * v := by
  rcases le_total 0 c with hc | hc
  · nlinarith [mul_nonneg hc (sub_nonneg.2 hv.1)]
  · nlinarith [mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hv.2)]

lemma cjs04_lin_nonpos (b c α β v : ℝ) (hv : v ∈ Icc α β) (h1 : 2 * b + 6 * c * α ≤ 0)
    (h2 : 2 * b + 6 * c * β ≤ 0) : 2 * b + 6 * c * v ≤ 0 := by
  have := cjs04_lin_nonneg (-b) (-c) α β v hv (by linarith) (by linarith)
  linarith

lemma cjs04_d1_diff (a b c u v : ℝ) :
    (a + 2 * b * v + 3 * c * v ^ 2) - (a + 2 * b * u + 3 * c * u ^ 2) =
      (v - u) * ((2 * b + 6 * c * v) + (2 * b + 6 * c * u)) / 2 := by ring

lemma cjs04_piece_sound (m : ℚ × ℚ × ℚ) (α β ℓ : ℚ) (τ : ℕ) (h : cjs04Piece m α β ℓ τ = true) :
    CjPieceOK (cjs04Th m) α β ℓ := by
  unfold cjs04Piece at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hab, hl⟩, h⟩ := h
  simp only [decide_eq_true_eq] at hab hl
  refine ⟨by exact_mod_cast hab, by exact_mod_cast hl, ?_⟩
  have hab' : (α : ℝ) ≤ β := by exact_mod_cast hab
  set a : ℝ := (m.1 : ℝ)
  set b : ℝ := (m.2.1 : ℝ)
  set c : ℝ := (m.2.2 : ℝ)
  have e1 : ∀ v : ℚ, ((cjs04D1 m v : ℚ) : ℝ) = a + 2 * b * v + 3 * c * (v : ℝ) ^ 2 := by
    intro v; simp only [cjs04D1, a, b, c]; push_cast; ring
  have e2 : ∀ v : ℚ, ((cjs04D2 m v : ℚ) : ℝ) = 2 * b + 6 * c * v := by
    intro v; simp only [cjs04D2, b, c]; push_cast; ring
  split_ifs at h with h0 h1 h2 h3 h4 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · left; exact_mod_cast h
  · obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h
    have q1 : 0 ≤ 2 * b + 6 * c * (α : ℝ) := by rw [← e2]; exact_mod_cast p1
    have q2 : 0 ≤ 2 * b + 6 * c * (β : ℝ) := by rw [← e2]; exact_mod_cast p2
    have q3 : 0 < a + 2 * b * (α : ℝ) + 3 * c * (α : ℝ) ^ 2 := by rw [← e1]; exact_mod_cast p3
    have q4 : (2 : ℝ) ≤ cjs04Ph m (α + ℓ) - cjs04Ph m α := by exact_mod_cast p4
    right; left
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cjs04_lin_nonneg b c α β v hv q1 q2
      rw [cjs04_d1, cjs04_d2]
      refine ⟨?_, hd⟩
      have := cjs04_d1_diff a b c α v
      nlinarith [mul_nonneg (sub_nonneg.2 hv.1) (add_nonneg hd q1)]
    · rw [show ((α : ℝ) + ℓ) = ((α + ℓ : ℚ) : ℝ) by push_cast; ring, cjs04_ph, cjs04_ph]; exact q4
  · obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h
    have q1 : 2 * b + 6 * c * (α : ℝ) ≤ 0 := by rw [← e2]; exact_mod_cast p1
    have q2 : 2 * b + 6 * c * (β : ℝ) ≤ 0 := by rw [← e2]; exact_mod_cast p2
    have q3 : a + 2 * b * (α : ℝ) + 3 * c * (α : ℝ) ^ 2 < 0 := by rw [← e1]; exact_mod_cast p3
    have q4 : (2 : ℝ) ≤ cjs04Ph m α - cjs04Ph m (α + ℓ) := by exact_mod_cast p4
    right; right; left
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cjs04_lin_nonpos b c α β v hv q1 q2
      rw [cjs04_d1, cjs04_d2]
      refine ⟨?_, hd⟩
      have := cjs04_d1_diff a b c α v
      nlinarith [mul_nonneg (sub_nonneg.2 hv.1) (neg_nonneg.2 (add_nonpos hd q1))]
    · rw [show ((α : ℝ) + ℓ) = ((α + ℓ : ℚ) : ℝ) by push_cast; ring, cjs04_ph, cjs04_ph]; exact q4
  · obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h
    have q1 : 2 * b + 6 * c * (α : ℝ) ≤ 0 := by rw [← e2]; exact_mod_cast p1
    have q2 : 2 * b + 6 * c * (β : ℝ) ≤ 0 := by rw [← e2]; exact_mod_cast p2
    have q3 : 0 < a + 2 * b * (β : ℝ) + 3 * c * (β : ℝ) ^ 2 := by rw [← e1]; exact_mod_cast p3
    have q4 : (2 : ℝ) ≤ cjs04Ph m β - cjs04Ph m (β - ℓ) := by exact_mod_cast p4
    right; right; right; left
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cjs04_lin_nonpos b c α β v hv q1 q2
      rw [cjs04_d1, cjs04_d2]
      refine ⟨?_, hd⟩
      have := cjs04_d1_diff a b c β v
      nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (neg_nonneg.2 (add_nonpos hd q2))]
    · rw [show ((β : ℝ) - ℓ) = ((β - ℓ : ℚ) : ℝ) by push_cast; ring, cjs04_ph, cjs04_ph]; exact q4
  · obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h
    have q1 : 0 ≤ 2 * b + 6 * c * (α : ℝ) := by rw [← e2]; exact_mod_cast p1
    have q2 : 0 ≤ 2 * b + 6 * c * (β : ℝ) := by rw [← e2]; exact_mod_cast p2
    have q3 : a + 2 * b * (β : ℝ) + 3 * c * (β : ℝ) ^ 2 < 0 := by rw [← e1]; exact_mod_cast p3
    have q4 : (2 : ℝ) ≤ cjs04Ph m (β - ℓ) - cjs04Ph m β := by exact_mod_cast p4
    right; right; right; right; left
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cjs04_lin_nonneg b c α β v hv q1 q2
      rw [cjs04_d1, cjs04_d2]
      refine ⟨?_, hd⟩
      have := cjs04_d1_diff a b c β v
      nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (add_nonneg hd q2)]
    · rw [show ((β : ℝ) - ℓ) = ((β - ℓ : ℚ) : ℝ) by push_cast; ring, cjs04_ph, cjs04_ph]; exact q4

lemma cjs04_pcs_sound (m : ℚ × ℚ × ℚ) : ∀ (ps : List (ℚ × ℚ × ℕ)) (α : ℚ), cjs04Pcs m α ps = true →
    ‖∫ v in (α : ℝ)..1, Complex.exp (Complex.I * (cdPhi (cjs04Th m) v : ℂ))‖ ≤ (cjs04Lsum ps : ℝ)
  | [], α, h => by
      simp only [cjs04Pcs, decide_eq_true_eq] at h
      subst h; simp [cjs04Lsum]
  | (β, ℓ, τ) :: ps, α, h => by
      simp only [cjs04Pcs, Bool.and_eq_true] at h
      have h1 := cj_piece_bound _ _ _ _ (cjs04_piece_sound m α β ℓ τ h.1)
      have h2 := cjs04_pcs_sound m ps β h.2
      have hc : Continuous fun v : ℝ => Complex.exp (Complex.I * (cdPhi (cjs04Th m) v : ℂ)) := by
        unfold cdPhi; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (β : ℝ)) (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
      simp only [cjs04Lsum]; push_cast
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma cjs04_G_pcs (m : ℚ × ℚ × ℚ) (ps : List (ℚ × ℚ × ℕ)) (h : cjs04Pcs m (-1) ps = true) :
    ‖cdG (cjs04Th m)‖ ≤ (cjs04Lsum ps : ℝ) / 2 := by
  have := cjs04_pcs_sound m ps (-1) h
  push_cast at this
  unfold cdG
  rw [norm_mul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hh]; linarith

lemma cjs04Th_mid (lo hi : ℚ × ℚ × ℚ) :
    (fun i => (cjs04Th lo i + cjs04Th hi i) / 2) = cjs04Th (cjs04Mid lo hi) := by
  funext i; fin_cases i <;> simp [cjs04Th, cjs04Mid]

lemma cjs04_lip_cast (lo hi : ℚ × ℚ × ℚ) :
    (cjs04Th hi 0 - cjs04Th lo 0) / 4 + (cjs04Th hi 1 - cjs04Th lo 1) / 6 + (cjs04Th hi 2 - cjs04Th lo 2) / 8 =
      ((cjs04Lip lo hi : ℚ) : ℝ) := by
  simp only [cjs04Th_0, cjs04Th_1, cjs04Th_2, cjs04Lip]; push_cast; ring

lemma cjs04_center_sound (lo hi : ℚ × ℚ × ℚ) (U : ℝ) (hU : ‖cdG (cjs04Th (cjs04Mid lo hi))‖ ≤ U)
    (hm : U + ((cjs04Lip lo hi : ℚ) : ℝ) ≤ 43 / 50) : CjBoxSupCert (cjs04Th lo) (cjs04Th hi) := by
  apply cj_box_center (cjs04Th lo) (cjs04Th hi) U
  · rw [cjs04Th_mid]; exact hU
  · have := cjs04_lip_cast lo hi; linarith

lemma cjs04_V (x : ℚ × ℚ × ℚ) : cdV (cjs04Th x) = ((cjs04V x : ℚ) : ℝ) := by
  simp only [cdV, cjs04V, cjs04Th_0, cjs04Th_1, cjs04Th_2]; push_cast; ring

lemma cjs04_inner_sound (lo hi : ℚ × ℚ × ℚ) (h : cjs04Inner lo hi = true) :
    CjBoxSupCert (cjs04Th lo) (cjs04Th hi) := by
  have hv : ∀ b0 b1 b2 : Bool, cjs04VOK lo hi b0 b1 b2 = true := by
    unfold cjs04Inner at h
    simp only [Bool.and_eq_true] at h
    intro b0 b1 b2
    cases b0 <;> cases b1 <;> cases b2 <;> tauto
  apply cj_box_inner
  intro e
  have hsel : (fun i => if e i then cjs04Th hi i else cjs04Th lo i) = cjs04Th (cjs04Sel (e 0) (e 1) (e 2) lo hi) := by
    funext i
    fin_cases i
    · show (if e 0 then _ else _) = _
      cases e 0 <;> rfl
    · show (if e 1 then _ else _) = _
      cases e 1 <;> rfl
    · show (if e 2 then _ else _) = _
      cases e 2 <;> rfl
  rw [hsel, cjs04_V]
  have := hv (e 0) (e 1) (e 2)
  unfold cjs04VOK at this
  simp only [decide_eq_true_eq] at this
  have := (Rat.cast_le (K := ℝ)).2 this
  push_cast at this
  rw [cjVsh]; exact this

lemma cjs04_eta (y : Θ) : y = ![y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

theorem cjs04_sound : ∀ (T : Cjs04T) (lo hi : ℚ × ℚ × ℚ), cjs04Chk T lo hi = true →
    CjBoxSupCert (cjs04Th lo) (cjs04Th hi)
  | .split i t l r, lo, hi, h => by
      simp only [cjs04Chk, Bool.and_eq_true] at h
      have h1 := cjs04_sound l lo (cjs04Upd hi i t) h.1
      have h2 := cjs04_sound r (cjs04Upd lo i t) hi h.2
      rw [cjs04Th_upd] at h1 h2
      exact cj_box_split _ _ (cjs04Fin i) (t : ℝ) h1 h2
  | .inner, lo, hi, h => cjs04_inner_sound lo hi h
  | .s3p, lo, hi, h => by
      simp only [cjs04Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      intro y hy
      right
      have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
      simp only [cjs04Th_0, cjs04Th_1, cjs04Th_2] at y0 y1 y2
      have r1 : (0 : ℝ) ≤ lo.2.1 := by exact_mod_cast h1
      have r2 : (0 : ℝ) ≤ lo.2.2 := by exact_mod_cast h2
      have r3 : 2 * (hi.2.1 : ℝ) + 3 * hi.2.2 + 5 / 2 ≤ lo.1 := by
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
      rw [cjs04_eta y]
      refine (cj_sup_S3 (y 0) (y 1) (y 2) (by linarith) (by linarith) ?_).trans (by norm_num)
      rw [abs_of_nonneg (by linarith)]; linarith
  | .s3n, lo, hi, h => by
      simp only [cjs04Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      intro y hy
      right
      have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
      simp only [cjs04Th_0, cjs04Th_1, cjs04Th_2] at y0 y1 y2
      have r1 : (0 : ℝ) ≤ lo.2.1 := by exact_mod_cast h1
      have r2 : (0 : ℝ) ≤ lo.2.2 := by exact_mod_cast h2
      have r3 : 2 * (hi.2.1 : ℝ) + 3 * hi.2.2 + 5 / 2 ≤ -hi.1 := by
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
      rw [cjs04_eta y]
      refine (cj_sup_S3 (y 0) (y 1) (y 2) (by linarith) (by linarith) ?_).trans (by norm_num)
      rw [abs_of_nonpos (by linarith)]; linarith
  | .s2, lo, hi, h => by
      simp only [cjs04Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      intro y hy
      right
      have y1 := hy 1; have y2 := hy 2
      simp only [cjs04Th_1, cjs04Th_2] at y1 y2
      have r1 : (0 : ℝ) ≤ lo.2.2 := by exact_mod_cast h1
      have r2 : 3 * (hi.2.2 : ℝ) + 3 ≤ lo.2.1 := by exact_mod_cast h2
      rw [cjs04_eta y]
      exact (cj_sup_S2 (y 0) (y 1) (y 2) (by linarith) (by linarith)).trans (by norm_num)
  | .p16 U, lo, hi, h => by
      simp only [cjs04Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      apply cjs04_center_sound lo hi (U : ℝ) _ (by
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this)
      have hP := cj_normSq_le_P16 (cjs04Th (cjs04Mid lo hi))
      rw [← cjs04P16_eq] at hP
      have hU : (0 : ℝ) ≤ U := by exact_mod_cast h1
      have h2' : ((cjs04P16 (cjs04Mid lo hi) : ℚ) : ℝ) ≤ (U : ℝ) ^ 2 := by exact_mod_cast h2
      have hsq : ‖cdG (cjs04Th (cjs04Mid lo hi))‖ ^ 2 ≤ (U : ℝ) ^ 2 := hP.trans h2'
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hU (by norm_num)).1 hsq
  | .lems ps, lo, hi, h => by
      simp only [cjs04Chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      apply cjs04_center_sound lo hi ((cjs04Lsum ps : ℝ) / 2) (cjs04_G_pcs _ ps h1)
      have := (Rat.cast_le (K := ℝ)).2 h2
      push_cast at this; linarith


lemma cjs04_glue (lo hi : ℚ × ℚ × ℚ) (i : ℕ) (t : ℚ)
    (h1 : CjBoxSupCert (cjs04Th lo) (cjs04Th (cjs04Upd hi i t)))
    (h2 : CjBoxSupCert (cjs04Th (cjs04Upd lo i t)) (cjs04Th hi)) : CjBoxSupCert (cjs04Th lo) (cjs04Th hi) := by
  rw [cjs04Th_upd] at h1 h2
  exact cj_box_split _ _ _ _ h1 h2

/-! ### The certificate of the slab box (split into kernel-sized parts) -/

/-- Certificate part 0. -/
def cjs04T_0 : Cjs04T :=
  (.split 0 (-93/4) (.split 0 (-217/8) (.split 1 (21/4) .s3n (.split 0 (-465/16) (.split 1 (63/8) .s3n (.split 0 (-961/32) (.lems [(1, 231/1024, 4)]) (.split 1 (147/16) .s3n (.lems [(1, 1105/4096, 4)])))) (.split 1 (63/8) .s3n (.split 0 (-899/32) (.split 1 (147/16) (.lems [(1, 493/2048, 4)]) (.lems [(1, 601/2048, 4)])) (.split 1 (147/16) (.lems [(1, 67/256, 4)]) (.lems [(1, 1311/4096, 4)])))))) (.split 1 (21/4) .s3n (.split 0 (-403/16) (.split 1 (63/8) (.split 0 (-837/32) .s3n (.split 1 (105/16) .s3n (.lems [(1, 65/256, 4)]))) (.split 0 (-837/32) (.split 1 (147/16) (.lems [(1, 585/2048, 4)]) (.lems [(1, 1431/4096, 4)])) (.split 1 (147/16) (.lems [(1, 1279/4096, 4)]) (.lems [(1024271/1048576, 733/2048, 4), (64017/65536, 1/1048576, 0), (1, 1519/65536, 0)])))) (.split 1 (63/8) (.split 0 (-775/32) (.split 1 (105/16) .s3n (.lems [(1, 71/256, 4)])) (.split 1 (105/16) .s3n (.lems [(1, 1245/4096, 4)]))) (.split 0 (-775/32) (.split 1 (147/16) (.lems [(1, 1401/4096, 4)]) (.lems [(496591/524288, 1475/4096, 4), (993183/1048576, 1/1048576, 0), (1, 55393/1048576, 0)])) (.split 1 (147/16) (.lems [(522947/524288, 763/2048, 4), (1045895/1048576, 1/1048576, 0), (1, 2681/1048576, 0)]) (.lems [(961705/1048576, 1485/4096, 4), (480853/524288, 1/1048576, 0), (1, 43435/524288, 0)]))))))) (.split 0 (-155/8) (.split 1 (21/4) (.split 0 (-341/16) .s3n (.split 1 (21/8) .s3n (.split 0 (-651/32) (.split 1 (63/16) .s3n (.lems [(-49/72, 175/2048, 2), (1, 533/2048, 4)])) (.split 1 (63/16) .s3n (.lems [(-49/72, 365/4096, 2), (1, 1173/4096, 4)]))))) (.split 0 (-341/16) (.split 1 (63/8) (.split 0 (-713/32) (.split 1 (105/16) (.lems [(-7/8, 147/2048, 2), (1, 1101/4096, 4)]) (.lems [(1, 171/512, 4)])) (.split 1 (105/16) (.lems [(-7/8, 305/4096, 2), (1, 605/2048, 4)]) (.lems [(1, 753/2048, 4)]))) (.split 0 (-713/32) (.split 1 (147/16) (.lems [(506191/524288, 1537/4096, 4), (1012383/1048576, 1/1048576, 0), (1, 36193/1048576, 0)]) (.lems [(929825/1048576, 187/512, 4), (464913/524288, 1/1048576, 0), (1, 59375/524288, 0)])) (.split 1 (147/16) (.lems [(978383/1048576, 775/2048, 4), (61149/65536, 1/1048576, 0), (1, 4387/65536, 0)]) (.lems [(897527/1048576, 1507/4096, 4), (112191/131072, 1/1048576, 0), (1, 18881/131072, 0)])))) (.split 1 (63/8) (.split 0 (-651/32) (.split 1 (105/16) (.lems [(-7/8, 79/1024, 2), (1, 1333/4096, 4)]) (.lems [(1035045/1048576, 1607/4096, 4), (517523/524288, 1/1048576, 0), (1, 6765/524288, 0)])) (.split 1 (105/16) (.lems [(-7/8, 329/4096, 2), (1, 737/2048, 4)]) (.lems [(998141/1048576, 1623/4096, 4), (499071/524288, 1/1048576, 0), (1, 25217/524288, 0)]))) (.split 0 (-651/32) (.split 1 (147/16) (.lems [(943875/1048576, 1563/4096, 4), (235969/262144, 1/1048576, 0), (1, 26175/262144, 0)]) (.lems [(864793/1048576, 759/2048, 4), (432397/524288, 1/1048576, 0), (1, 91891/524288, 0)])) (.split 1 (147/16) (.lems [(454417/524288, 197/512, 4), (908835/1048576, 1/1048576, 0), (1, 139741/1048576, 0)]) (.lems [(831605/1048576, 1529/4096, 4), (415803/524288, 1/1048576, 0), (1, 108485/524288, 0)])))))) (.split 1 (21/4) (.split 0 (-279/16) (.split 1 (21/8) .s3n (.split 0 (-589/32) (.split 1 (63/16) .s3n (.lems [(-49/72, 381/4096, 2), (1, 1297/4096, 4)])) (.split 1 (63/16) (.lems [(-35/72, 453/4096, 2), (1, 71/256, 4)]) (.lems [(-49/72, 399/4096, 2), (1, 45/128, 4)])))) (.split 1 (21/8) .s3n (.split 0 (-527/32) (.split 1 (63/16) (.lems [(-35/72, 239/2048, 2), (1, 1259/4096, 4)]) (.lems [(-49/72, 419/4096, 2), (1, 1603/4096, 4)])) (.split 1 (63/16) (.lems [(-35/72, 253/2048, 2), (1, 1403/4096, 4)]) (.lems [(-49/72, 55/512, 2), (1, 1791/4096, 4)]))))) (.split 0 (-279/16) (.split 1 (63/8) (.split 0 (-589/32) (.split 1 (105/16) (.lems [(-7/8, 171/2048, 2), (1, 817/2048, 4)]) (.lems [(960583/1048576, 1639/4096, 4), (120073/131072, 1/1048576, 0), (1, 10999/131072, 0)])) (.split 1 (105/16) (.lems [(-7/8, 89/1024, 2), (31933/32768, 1705/4096, 4), (1021857/1048576, 1/1048576, 0), (1, 26719/1048576, 0)]) (.lems [(922335/1048576, 207/512, 4), (28823/32768, 1/1048576, 0), (1, 3945/32768, 0)]))) (.split 0 (-589/32) (.split 1 (147/16) (.lems [(436617/524288, 795/2048, 4), (873235/1048576, 1/1048576, 0), (1, 175341/1048576, 0)]) (.lems [(99743/131072, 1541/4096, 4), (797945/1048576, 1/1048576, 0), (1, 250631/1048576, 0)])) (.split 1 (147/16) (.lems [(104631/131072, 1605/4096, 4), (837049/1048576, 1/1048576, 0), (1, 211527/1048576, 0)]) (.lems [(190947/262144, 777/2048, 4), (763789/1048576, 1/1048576, 0), (1, 284787/1048576, 0)])))) (.split 1 (63/8) (.split 0 (-527/32) (.split 1 (105/16) (.lems [(-7/8, 93/1024, 2), (3831/4096, 863/2048, 4), (980737/1048576, 1/1048576, 0), (1, 67839/1048576, 0)]) (.lems [(883357/1048576, 837/2048, 4), (441679/524288, 1/1048576, 0), (1, 82609/524288, 0)])) (.split 1 (105/16) (.lems [(-7/8, 389/4096, 2), (469353/524288, 437/1024, 4), (938707/1048576, 1/1048576, 0), (1, 109869/1048576, 0)]) (.lems [(843607/1048576, 1693/4096, 4), (105451/131072, 1/1048576, 0), (1, 25621/131072, 0)]))) (.split 0 (-527/32) (.split 1 (147/16) (.lems [(800247/1048576, 405/1024, 4), (100031/131072, 1/1048576, 0), (1, 31041/131072, 0)]) (.split 0 (-1085/64) (.lems [(368917/524288, 391/1024, 4), (737835/1048576, 1/1048576, 0), (1, 310741/1048576, 0)]) (.lems [(720365/1048576, 785/2048, 4), (360183/524288, 1/1048576, 0), (1, 164105/524288, 0)]))) (.split 1 (147/16) (.lems [(762797/1048576, 409/1024, 4), (381399/524288, 1/1048576, 0), (1, 142889/524288, 0)]) (.split 0 (-1023/64) (.lems [(702759/1048576, 1577/4096, 4), (87845/131072, 1/1048576, 0), (1, 43227/131072, 0)]) (.lems [(342507/524288, 99/256, 4), (685015/1048576, 1/1048576, 0), (1, 363561/1048576, 0)])))))))))

theorem cjs04_part_0 : CjBoxSupCert (cjs04Th (-31, 0, 2)) (cjs04Th (-31/2, 21/2, 5/2)) :=
  cjs04_sound cjs04T_0 _ _ (by decide +kernel)

/-- Certificate part 1. -/
def cjs04T_1 : Cjs04T :=
  (.split 0 (-93/8) (.split 1 (21/4) (.split 0 (-217/16) (.split 1 (21/8) (.split 0 (-465/32) (.split 1 (21/16) .s3n (.lems [(-7/24, 159/1024, 2), (1, 1219/4096, 4)])) (.split 1 (21/16) .s3n (.lems [(-7/24, 685/4096, 2), (1, 1363/4096, 4)]))) (.split 0 (-465/32) (.split 1 (63/16) (.lems [(-35/72, 269/2048, 2), (1, 1571/4096, 4)]) (.lems [(-49/72, 29/256, 2), (7855/8192, 1827/4096, 4), (1005441/1048576, 1/1048576, 0), (1, 43135/1048576, 0)])) (.split 1 (63/16) (.lems [(-35/72, 573/4096, 2), (1, 883/2048, 4)]) (.lems [(-49/72, 491/4096, 2), (958913/1048576, 29/64, 4), (479457/524288, 1/1048576, 0), (1, 44831/524288, 0)])))) (.split 1 (21/8) (.split 0 (-403/32) (.split 1 (21/16) (.lems [(-7/72, 921/4096, 2), (1, 589/2048, 4)]) (.lems [(-7/24, 741/4096, 2), (1, 767/2048, 4)])) (.split 1 (21/16) (.lems [(-7/72, 509/2048, 2), (1, 1321/4096, 4)]) (.lems [(-7/24, 807/4096, 2), (1, 869/2048, 4)]))) (.split 0 (-403/32) (.split 1 (63/16) (.lems [(-35/72, 307/2048, 2), (1036277/1048576, 243/512, 4), (518139/524288, 1/1048576, 0), (1, 6149/524288, 0)]) (.split 0 (-837/64) (.lems [(-49/72, 513/4096, 2), (461575/524288, 1879/4096, 4), (923151/1048576, 1/1048576, 0), (1, 125425/1048576, 0)]) (.lems [(-49/72, 529/4096, 2), (224717/262144, 237/512, 4), (898869/1048576, 1/1048576, 0), (1, 149707/1048576, 0)]))) (.split 1 (63/16) (.split 0 (-775/64) (.lems [(-35/72, 81/512, 2), (997515/1048576, 987/2048, 4), (249379/262144, 1/1048576, 0), (1, 12765/262144, 0)]) (.lems [(-35/72, 673/4096, 2), (485555/524288, 1995/4096, 4), (971111/1048576, 1/1048576, 0), (1, 77465/1048576, 0)])) (.split 0 (-775/64) (.lems [(-49/72, 545/4096, 2), (437107/524288, 1913/4096, 4), (874215/1048576, 1/1048576, 0), (1, 174361/1048576, 0)]) (.lems [(-49/72, 563/4096, 2), (849171/1048576, 1931/4096, 4), (212293/262144, 1/1048576, 0), (1, 49851/262144, 0)])))))) (.split 0 (-217/16) (.split 1 (63/8) (.split 0 (-465/32) (.split 1 (105/16) (.split 0 (-961/64) (.lems [(-7/8, 201/2048, 2), (226637/262144, 1765/4096, 4), (906549/1048576, 1/1048576, 0), (1, 142027/1048576, 0)]) (.lems [(-7/8, 103/1024, 2), (884791/1048576, 889/2048, 4), (110599/131072, 1/1048576, 0), (1, 20473/131072, 0)])) (.lems [(803035/1048576, 1713/4096, 4), (200759/262144, 1/1048576, 0), (1, 61385/262144, 0)])) (.split 1 (105/16) (.split 0 (-899/64) (.lems [(-7/8, 211/2048, 2), (862767/1048576, 895/2048, 4), (53923/65536, 1/1048576, 0), (1, 11613/65536, 0)]) (.lems [(-7/8, 433/4096, 2), (210117/262144, 1803/4096, 4), (840469/1048576, 1/1048576, 0), (1, 208107/1048576, 0)])) (.split 0 (-899/64) (.lems [(193009/262144, 27/64, 4), (772037/1048576, 1/1048576, 0), (1, 276539/1048576, 0)]) (.lems [(751085/1048576, 1739/4096, 4), (375543/524288, 1/1048576, 0), (1, 148745/524288, 0)])))) (.split 0 (-465/32) (.split 1 (147/16) (.split 0 (-961/64) (.lems [(367131/524288, 1649/4096, 4), (734263/1048576, 1/1048576, 0), (1, 314313/1048576, 0)]) (.lems [(357509/524288, 1657/4096, 4), (715019/1048576, 1/1048576, 0), (1, 333557/1048576, 0)])) (.split 0 (-961/64) (.lems [(166781/262144, 1591/4096, 4), (667125/1048576, 1/1048576, 0), (1, 381451/1048576, 0)]) (.lems [(5071/8192, 799/2048, 4), (649089/1048576, 1/1048576, 0), (1, 47/128, 1)]))) (.split 1 (147/16) (.split 0 (-899/64) (.lems [(347795/524288, 833/2048, 4), (695591/1048576, 1/1048576, 0), (1, 352985/1048576, 0)]) (.lems [(675973/1048576, 1675/4096, 4), (337987/524288, 1/1048576, 0), (1, 186301/524288, 0)])) (.split 0 (-899/64) (.lems [(630901/1048576, 803/2048, 4), (315451/524288, 1/1048576, 0), (1, 755/2048, 1)]) (.lems [(38285/65536, 1613/4096, 4), (612561/1048576, 1/1048576, 0), (1, 379/1024, 1)]))))) (.split 1 (63/8) (.split 0 (-403/32) (.split 1 (105/16) (.split 0 (-837/64) (.lems [(-7/8, 445/4096, 2), (408941/524288, 1817/4096, 4), (817883/1048576, 1/1048576, 0), (1, 230693/1048576, 0)]) (.lems [(-7/8, 457/4096, 2), (794999/1048576, 1831/4096, 4), (99375/131072, 1/1048576, 0), (1, 31697/131072, 0)])) (.split 0 (-837/64) (.lems [(729897/1048576, 1751/4096, 4), (364949/524288, 1/1048576, 0), (1, 159339/524288, 0)]) (.lems [(708463/1048576, 881/2048, 4), (44279/65536, 1/1048576, 0), (1, 21257/65536, 0)]))) (.split 1 (105/16) (.split 0 (-775/64) (.lems [(-7/8, 469/4096, 2), (771805/1048576, 1845/4096, 4), (385903/524288, 1/1048576, 0), (1, 138385/524288, 0)]) (.lems [(-7/8, 241/2048, 2), (748289/1048576, 465/1024, 4), (374145/524288, 1/1048576, 0), (1, 150143/524288, 0)])) (.split 0 (-775/64) (.lems [(686775/1048576, 887/2048, 4), (85847/131072, 1/1048576, 0), (1, 45225/131072, 0)]) (.lems [(83103/131072, 1787/4096, 4), (664825/1048576, 1/1048576, 0), (1, 383751/1048576, 0)])))) (.split 0 (-403/32) (.split 1 (147/16) (.split 0 (-837/64) (.lems [(328081/524288, 1685/4096, 4), (656163/1048576, 1/1048576, 0), (1, 392413/1048576, 0)]) (.lems [(79519/131072, 847/2048, 4), (636153/1048576, 1/1048576, 0), (1, 1577/4096, 1)])) (.split 0 (-837/64) (.lems [(594061/1048576, 1621/4096, 4), (297031/524288, 1/1048576, 0), (1, 761/2048, 1)]) (.lems [(575399/1048576, 1629/4096, 4), (71925/131072, 1/1048576, 0), (1, 191/512, 1)]))) (.split 1 (147/16) (.split 0 (-775/64) (.lems [(615935/1048576, 213/512, 4), (1203/2048, 1/1048576, 0), (1, 1585/4096, 1)]) (.lems [(595505/1048576, 857/2048, 4), (297753/524288, 1/1048576, 0), (1, 1593/4096, 1)])) (.split 0 (-775/64) (.lems [(556569/1048576, 1637/4096, 4), (278285/524288, 1/1048576, 0), (1, 767/2048, 1)]) (.lems [(537569/1048576, 1645/4096, 4), (268785/524288, 1/1048576, 0), (1, 385/1024, 1)]))))))) (.split 1 (21/4) (.split 0 (-155/16) (.split 1 (21/8) (.split 0 (-341/32) (.split 1 (21/16) (.lems [(-7/72, 1135/4096, 2), (1, 1495/4096, 4)]) (.split 0 (-713/64) (.lems [(-7/24, 865/4096, 2), (1, 1915/4096, 4)]) (.lems [(-7/24, 907/4096, 2), (1, 1023/2048, 4)]))) (.split 1 (21/16) (.split 0 (-651/64) (.lems [(-7/72, 1239/4096, 2), (1, 1649/4096, 4)]) (.lems [(-7/72, 659/2048, 2), (1, 883/2048, 4)])) (.split 0 (-651/64) (.lems [(-7/24, 477/2048, 2), (32251/32768, 2123/4096, 4), (1032033/1048576, 1/1048576, 0), (1, 16543/1048576, 0)]) (.lems [(-7/24, 1005/4096, 2), (250553/262144, 1077/2048, 4), (1002213/1048576, 1/1048576, 0), (1, 46363/1048576, 0)])))) (.split 0 (-341/32) (.split 1 (63/16) (.split 0 (-713/64) (.lems [(-35/72, 699/4096, 2), (472113/524288, 2017/4096, 4), (944227/1048576, 1/1048576, 0), (1, 104349/1048576, 0)]) (.lems [(-35/72, 91/512, 2), (916835/1048576, 2041/4096, 4), (229209/262144, 1/1048576, 0), (1, 32935/262144, 0)])) (.split 0 (-713/64) (.lems [(-49/72, 291/2048, 2), (102965/131072, 975/2048, 4), (823721/1048576, 1/1048576, 0), (1, 224855/1048576, 0)]) (.lems [(-49/72, 603/4096, 2), (797841/1048576, 985/2048, 4), (398921/524288, 1/1048576, 0), (1, 125367/524288, 0)]))) (.split 1 (63/16) (.split 0 (-651/64) (.lems [(-35/72, 95/512, 2), (888907/1048576, 2065/4096, 4), (222227/262144, 1/1048576, 0), (1, 39917/262144, 0)]) (.lems [(-35/72, 397/2048, 2), (860411/1048576, 523/1024, 4), (215103/262144, 1/1048576, 0), (1, 47041/262144, 0)])) (.split 0 (-651/64) (.lems [(-49/72, 625/4096, 2), (771511/1048576, 1991/4096, 4), (96439/131072, 1/1048576, 0), (1, 34633/131072, 0)]) (.split 1 (147/32) (.lems [(-91/144, 85/512, 2), (24107/32768, 1017/2048, 4), (771425/1048576, 1/1048576, 0), (1, 277151/1048576, 0)]) (.lems [(-35/48, 619/4096, 2), (359671/524288, 249/512, 4), (719343/1048576, 1/1048576, 0), (1, 329233/1048576, 0)])))))) (.split 1 (21/8) (.split 0 (-279/32) (.split 1 (21/16) (.split 0 (-589/64) (.lems [(-7/72, 1405/4096, 2), (1, 947/2048, 4)]) (.lems [(-7/72, 751/2048, 2), (1, 509/1024, 4)])) (.split 0 (-589/64) (.lems [(-7/24, 531/2048, 2), (971697/1048576, 1093/2048, 4), (485849/524288, 1/1048576, 0), (1, 38439/524288, 0)]) (.split 1 (63/32) (.lems [(-35/144, 1205/4096, 2), (979887/1048576, 2235/4096, 4), (61243/65536, 1/1048576, 0), (1, 4293/65536, 0)]) (.lems [(-49/144, 1051/4096, 2), (225735/262144, 1103/2048, 4), (902941/1048576, 1/1048576, 0), (1, 145635/1048576, 0)])))) (.split 1 (21/16) (.split 0 (-527/64) (.split 1 (21/32) (.lems [(-7/144, 1741/4096, 2), (1, 1017/2048, 4)]) (.lems [(-7/48, 1491/4096, 2), (1032045/1048576, 287/512, 4), (516023/524288, 1/1048576, 0), (1, 8265/524288, 0)])) (.split 1 (21/32) (.lems [(-7/144, 469/1024, 2), (1, 2195/4096, 4)]) (.lems [(-7/48, 1601/4096, 2), (998271/1048576, 2341/4096, 4), (7799/8192, 1/1048576, 0), (1, 393/8192, 0)]))) (.split 0 (-527/64) (.split 1 (63/32) (.lems [(-35/144, 1283/4096, 2), (947513/1048576, 1137/2048, 4), (473757/524288, 1/1048576, 0), (1, 50531/524288, 0)]) (.lems [(-49/144, 1113/4096, 2), (871225/1048576, 2243/4096, 4), (435613/524288, 1/1048576, 0), (1, 88675/524288, 0)])) (.split 1 (63/32) (.lems [(-35/144, 685/2048, 2), (914243/1048576, 2317/4096, 4), (228561/262144, 1/1048576, 0), (1, 33583/262144, 0)]) (.lems [(-49/144, 591/2048, 2), (838669/1048576, 2283/4096, 4), (419335/524288, 1/1048576, 0), (1, 104953/524288, 0)]))))) (.split 0 (-279/32) (.split 1 (63/16) (.split 0 (-589/64) (.split 1 (105/32) (.lems [(-7/16, 55/256, 2), (863747/1048576, 2139/4096, 4), (215937/262144, 1/1048576, 0), (1, 46207/262144, 0)]) (.lems [(-77/144, 393/2048, 2), (50033/65536, 525/1024, 4), (800529/1048576, 1/1048576, 0), (1, 248047/1048576, 0)])) (.split 1 (105/32) (.lems [(-7/16, 925/4096, 2), (833573/1048576, 1085/2048, 4), (416787/524288, 1/1048576, 0), (1, 107501/524288, 0)]) (.lems [(-77/144, 411/2048, 2), (771231/1048576, 2129/4096, 4), (24101/32768, 1/1048576, 0), (1, 8667/32768, 0)]))) (.split 0 (-589/64) (.split 1 (147/32) (.lems [(-91/144, 707/4096, 2), (371823/524288, 2059/4096, 4), (743647/1048576, 1/1048576, 0), (1, 304929/1048576, 0)]) (.lems [(-35/48, 321/2048, 2), (692515/1048576, 1007/2048, 4), (173129/262144, 1/1048576, 0), (1, 89015/262144, 0)])) (.split 1 (147/32) (.lems [(-91/144, 737/4096, 2), (178827/262144, 2085/4096, 4), (715309/1048576, 1/1048576, 0), (1, 333267/1048576, 0)]) (.lems [(-35/48, 667/4096, 2), (20787/32768, 1019/2048, 4), (665185/1048576, 1/1048576, 0), (1, 383391/1048576, 0)])))) (.split 1 (63/16) (.split 0 (-527/64) (.split 1 (105/32) (.lems [(-7/16, 975/4096, 2), (401339/524288, 551/1024, 4), (802679/1048576, 1/1048576, 0), (1, 245897/1048576, 0)]) (.lems [(-77/144, 431/2048, 2), (185319/262144, 135/256, 4), (741277/1048576, 1/1048576, 0), (1, 307299/1048576, 0)])) (.split 1 (105/32) (.lems [(-7/16, 515/2048, 2), (385503/524288, 2241/4096, 4), (771007/1048576, 1/1048576, 0), (1, 277569/1048576, 0)]) (.lems [(-77/144, 453/2048, 2), (355307/524288, 2193/4096, 4), (710615/1048576, 1/1048576, 0), (1, 337961/1048576, 0)]))) (.split 0 (-527/64) (.split 1 (147/32) (.lems [(-91/144, 385/2048, 2), (686375/1048576, 33/64, 4), (85797/131072, 1/1048576, 0), (1, 45275/131072, 0)]) (.lems [(-35/48, 347/2048, 2), (637321/1048576, 1031/2048, 4), (318661/524288, 1/1048576, 0), (1, 205627/524288, 0)])) (.split 1 (147/32) (.lems [(-91/144, 403/2048, 2), (656807/1048576, 1071/2048, 4), (82101/131072, 1/1048576, 0), (1, 48971/131072, 0)]) (.lems [(-35/48, 723/4096, 2), (152223/262144, 2089/4096, 4), (608893/1048576, 1/1048576, 0), (1, 439683/1048576, 0)]))))))) (.split 0 (-155/16) (.split 1 (63/8) (.split 0 (-341/32) (.split 1 (105/16) (.split 0 (-713/64) (.lems [(-7/8, 497/4096, 2), (724435/1048576, 469/1024, 4), (181109/262144, 1/1048576, 0), (1, 81035/262144, 0)]) (.split 1 (189/32) (.lems [(-119/144, 133/1024, 2), (22589/32768, 239/512, 4), (722849/1048576, 1/1048576, 0), (1, 325727/1048576, 0)]) (.lems [(-133/144, 11/144, 0), (339351/524288, 117/256, 4), (678703/1048576, 1/1048576, 0), (1, 369873/1048576, 0)]))) (.split 0 (-713/64) (.lems [(80325/131072, 225/512, 4), (642601/1048576, 1/1048576, 0), (1, 405975/1048576, 0)]) (.lems [(620093/1048576, 1813/4096, 4), (310047/524288, 1/1048576, 0), (1, 13/32, 1)]))) (.split 1 (105/16) (.split 0 (-651/64) (.split 1 (189/32) (.lems [(-119/144, 549/4096, 2), (348915/524288, 965/2048, 4), (697831/1048576, 1/1048576, 0), (1, 350745/1048576, 0)]) (.lems [(-133/144, 11/144, 0), (40911/65536, 1889/4096, 4), (654577/1048576, 1/1048576, 0), (1, 393999/1048576, 0)])) (.split 1 (189/32) (.lems [(-119/144, 567/4096, 2), (336203/524288, 1949/4096, 4), (672407/1048576, 1/1048576, 0), (1, 376169/1048576, 0)]) (.lems [(-133/144, 11/144, 0), (630085/1048576, 953/2048, 4), (315043/524288, 1/1048576, 0), (1, 209245/524288, 0)]))) (.split 0 (-651/64) (.lems [(298645/524288, 1827/4096, 4), (597291/1048576, 1/1048576, 0), (1, 837/2048, 1)]) (.lems [(574181/1048576, 1841/4096, 4), (287091/524288, 1/1048576, 0), (1, 421/1024, 1)])))) (.split 0 (-341/32) (.split 1 (147/16) (.split 0 (-713/64) (.lems [(574855/1048576, 1725/4096, 4), (71857/131072, 1/1048576, 0), (1, 25/64, 1)]) (.lems [(553979/1048576, 217/512, 4), (138495/262144, 1/1048576, 0), (1, 201/512, 1)])) (.split 0 (-713/64) (.lems [(64799/131072, 827/2048, 4), (518393/1048576, 1/1048576, 0), (1, 1547/4096, 1)]) (.lems [(499033/1048576, 1663/4096, 4), (249517/524288, 1/1048576, 0), (1, 777/2048, 1)]))) (.split 1 (147/16) (.split 0 (-651/64) (.lems [(133217/262144, 1747/4096, 4), (532869/1048576, 1/1048576, 0), (1, 101/256, 1)]) (.lems [(511515/1048576, 879/2048, 4), (127879/262144, 1/1048576, 0), (1, 1625/4096, 1)])) (.split 0 (-651/64) (.lems [(1873/4096, 209/512, 4), (479489/1048576, 1/1048576, 0), (1, 1561/4096, 1)]) (.lems [(459751/1048576, 1681/4096, 4), (57469/131072, 1/1048576, 0), (1, 49/128, 1)]))))) (.split 1 (63/8) (.split 0 (-279/32) (.split 1 (105/16) (.split 0 (-589/64) (.split 1 (189/32) (.lems [(-119/144, 587/4096, 2), (323277/524288, 1969/4096, 4), (646555/1048576, 1/1048576, 0), (1, 402021/1048576, 0)]) (.lems [(-133/144, 11/144, 0), (605213/1048576, 1923/4096, 4), (302607/524288, 1/1048576, 0), (1, 221681/524288, 0)])) (.split 1 (189/32) (.lems [(-119/144, 19/128, 2), (620253/1048576, 995/2048, 4), (310127/524288, 1/1048576, 0), (1, 214161/524288, 0)]) (.lems [(-133/144, 11/144, 0), (579941/1048576, 971/2048, 4), (289971/524288, 1/1048576, 0), (1, 1753/4096, 1)]))) (.split 0 (-589/64) (.lems [(550753/1048576, 29/64, 4), (275377/524288, 1/1048576, 0), (1, 847/2048, 1)]) (.lems [(32937/65536, 117/256, 4), (526993/1048576, 1/1048576, 0), (1, 1705/4096, 1)]))) (.split 1 (105/16) (.split 0 (-527/64) (.split 1 (189/32) (.lems [(-119/144, 315/2048, 2), (296739/524288, 503/1024, 4), (593479/1048576, 1/1048576, 0), (1, 455097/1048576, 0)]) (.lems [(-133/144, 11/144, 0), (554251/1048576, 981/2048, 4), (138563/262144, 1/1048576, 0), (1, 1765/4096, 1)])) (.split 1 (189/32) (.lems [(-119/144, 327/2048, 2), (566203/1048576, 2035/4096, 4), (141551/262144, 1/1048576, 0), (1, 1813/4096, 1)]) (.lems [(-133/144, 11/144, 0), (528119/1048576, 991/2048, 4), (66015/131072, 1/1048576, 0), (1, 1779/4096, 1)]))) (.split 0 (-527/64) (.lems [(502883/1048576, 59/128, 4), (125721/262144, 1/1048576, 0), (1, 429/1024, 1)]) (.lems [(478411/1048576, 1905/4096, 4), (119603/262144, 1/1048576, 0), (1, 27/64, 1)])))) (.split 0 (-279/32) (.split 1 (147/16) (.split 0 (-589/64) (.lems [(244955/524288, 885/2048, 4), (489911/1048576, 1/1048576, 0), (1, 817/2048, 1)]) (.lems [(468045/1048576, 1783/4096, 4), (234023/524288, 1/1048576, 0), (1, 821/2048, 1)])) (.split 0 (-589/64) (.lems [(439817/1048576, 1691/4096, 4), (219909/524288, 1/1048576, 0), (1, 1575/4096, 1)]) (.lems [(209839/524288, 425/1024, 4), (419679/1048576, 1/1048576, 0), (1, 791/2048, 1)]))) (.split 1 (147/16) (.split 0 (-527/64) (.lems [(222955/524288, 1795/4096, 4), (445911/1048576, 1/1048576, 0), (1, 413/1024, 1)]) (.lems [(423495/1048576, 1809/4096, 4), (52937/131072, 1/1048576, 0), (1, 1661/4096, 1)])) (.split 0 (-527/64) (.lems [(399329/1048576, 1711/4096, 4), (199665/524288, 1/1048576, 0), (1, 795/2048, 1)]) (.lems [(378763/1048576, 1721/4096, 4), (94691/262144, 1/1048576, 0), (1, 1597/4096, 1)]))))))))

theorem cjs04_part_1 : CjBoxSupCert (cjs04Th (-31/2, 0, 2)) (cjs04Th (-31/4, 21/2, 5/2)) :=
  cjs04_sound cjs04T_1 _ _ (by decide +kernel)

/-- Certificate part 2. -/
def cjs04T_2 : Cjs04T :=
  (.split 1 (21/8) (.split 0 (-217/32) (.split 1 (21/16) (.split 0 (-465/64) (.split 1 (21/32) (.lems [(-7/144, 507/1024, 2), (1, 297/512, 4)]) (.lems [(-7/48, 431/1024, 2), (240869/262144, 2391/4096, 4), (963477/1048576, 1/1048576, 0), (1, 85099/1048576, 0)])) (.split 1 (21/32) (.split 0 (-899/128) (.lems [(-7/144, 1077/2048, 2), (128627/131072, 1223/2048, 4), (1029017/1048576, 1/1048576, 0), (1, 19559/1048576, 0)]) (.lems [(-7/144, 561/1024, 2), (505297/524288, 619/1024, 4), (1010595/1048576, 1/1048576, 0), (1, 37981/1048576, 0)])) (.split 0 (-899/128) (.lems [(-7/48, 913/2048, 2), (936651/1048576, 2431/4096, 4), (234163/262144, 1/1048576, 0), (1, 27981/262144, 0)]) (.lems [(-7/48, 1901/4096, 2), (918395/1048576, 615/1024, 4), (229599/262144, 1/1048576, 0), (1, 32545/262144, 0)])))) (.split 0 (-465/64) (.split 1 (63/32) (.lems [(-35/144, 367/1024, 2), (879997/1048576, 591/1024, 4), (439999/524288, 1/1048576, 0), (1, 84289/524288, 0)]) (.lems [(-49/144, 1259/4096, 2), (805201/1048576, 1163/2048, 4), (402601/524288, 1/1048576, 0), (1, 121687/524288, 0)])) (.split 1 (63/32) (.split 0 (-899/128) (.lems [(-35/144, 775/2048, 2), (853619/1048576, 1201/2048, 4), (213405/262144, 1/1048576, 0), (1, 48739/262144, 0)]) (.lems [(-35/144, 1609/4096, 2), (835679/1048576, 1215/2048, 4), (26115/32768, 1/1048576, 0), (1, 6653/32768, 0)])) (.split 0 (-899/128) (.lems [(-49/144, 331/1024, 2), (779453/1048576, 1181/2048, 4), (389727/524288, 1/1048576, 0), (1, 134561/524288, 0)]) (.lems [(-49/144, 685/2048, 2), (761959/1048576, 2387/4096, 4), (95245/131072, 1/1048576, 0), (1, 35827/131072, 0)]))))) (.split 1 (21/16) (.split 0 (-403/64) (.split 1 (21/32) (.split 0 (-837/128) (.lems [(-7/144, 2341/4096, 2), (123981/131072, 627/1024, 4), (991849/1048576, 1/1048576, 0), (1, 56727/1048576, 0)]) (.split 1 (21/64) (.lems [(-1048265/1048576, 311/1048576, 0), (-131033/131072, 1/1048576, 0), (-7/288, 159/256, 2), (249323/262144, 159/256, 4), (997293/1048576, 1/1048576, 0), (1, 51283/1048576, 0)]) (.lems [(-7/96, 293/512, 2), (948857/1048576, 2539/4096, 4), (474429/524288, 1/1048576, 0), (1, 49859/524288, 0)]))) (.split 0 (-837/128) (.lems [(-7/48, 495/1024, 2), (449911/524288, 2491/4096, 4), (899823/1048576, 1/1048576, 0), (1, 148753/1048576, 0)]) (.split 1 (63/64) (.lems [(-35/288, 1077/2048, 2), (225735/262144, 1265/2048, 4), (902941/1048576, 1/1048576, 0), (1, 145635/1048576, 0)]) (.lems [(-49/288, 1977/4096, 2), (859505/1048576, 2517/4096, 4), (429753/524288, 1/1048576, 0), (1, 94535/524288, 0)])))) (.split 1 (21/32) (.p16 (30037/65536)) (.p16 (15545/32768)))) (.split 0 (-403/64) (.split 1 (63/32) (.split 0 (-837/128) (.lems [(-35/144, 209/512, 2), (817439/1048576, 2459/4096, 4), (25545/32768, 1/1048576, 0), (1, 7223/32768, 0)]) (.split 1 (105/64) (.lems [(-7/32, 1815/4096, 2), (409249/524288, 625/1024, 4), (818499/1048576, 1/1048576, 0), (1, 230077/1048576, 0)]) (.lems [(-77/288, 1667/4096, 2), (389925/524288, 2479/4096, 4), (779851/1048576, 1/1048576, 0), (1, 268725/1048576, 0)]))) (.split 0 (-837/128) (.lems [(-49/144, 1419/4096, 2), (744187/1048576, 1207/2048, 4), (186047/262144, 1/1048576, 0), (1, 76097/262144, 0)]) (.split 1 (147/64) (.lems [(-91/288, 1533/4096, 2), (743481/1048576, 2455/4096, 4), (371741/524288, 1/1048576, 0), (1, 152547/524288, 0)]) (.lems [(-35/96, 1413/4096, 2), (709299/1048576, 607/1024, 4), (177325/262144, 1/1048576, 0), (1, 84819/262144, 0)])))) (.split 1 (63/32) (.p16 (16647/32768)) (.p16 (37093/65536)))))) (.split 0 (-217/32) (.split 1 (63/16) (.split 0 (-465/64) (.split 1 (105/32) (.lems [(-7/16, 1091/4096, 2), (738497/1048576, 2281/4096, 4), (369249/524288, 1/1048576, 0), (1, 155039/524288, 0)]) (.lems [(-77/144, 955/4096, 2), (679195/1048576, 2229/4096, 4), (169799/262144, 1/1048576, 0), (1, 92345/262144, 0)])) (.split 1 (105/32) (.split 0 (-899/128) (.lems [(-7/16, 1141/4096, 2), (713523/1048576, 2313/4096, 4), (178381/262144, 1/1048576, 0), (1, 83763/262144, 0)]) (.lems [(-7/16, 1177/4096, 2), (348287/524288, 2335/4096, 4), (696575/1048576, 1/1048576, 0), (1, 352001/1048576, 0)])) (.split 0 (-899/128) (.lems [(-77/144, 497/2048, 2), (327549/524288, 1129/2048, 4), (655099/1048576, 1/1048576, 0), (1, 393477/1048576, 0)]) (.lems [(-77/144, 1023/4096, 2), (159691/262144, 1139/2048, 4), (638765/1048576, 1/1048576, 0), (1, 409811/1048576, 0)])))) (.split 0 (-465/64) (.split 1 (147/32) (.split 0 (-961/128) (.lems [(-91/144, 417/2048, 2), (634189/1048576, 2165/4096, 4), (317095/524288, 1/1048576, 0), (1, 207193/524288, 0)]) (.lems [(-91/144, 855/4096, 2), (618889/1048576, 1091/2048, 4), (309445/524288, 1/1048576, 0), (1, 214843/524288, 0)])) (.split 0 (-961/128) (.lems [(-35/48, 747/4096, 2), (293589/524288, 1055/2048, 4), (587179/1048576, 1/1048576, 0), (1, 461397/1048576, 0)]) (.lems [(-35/48, 763/4096, 2), (572507/1048576, 531/1024, 4), (143127/262144, 1/1048576, 0), (1, 119017/262144, 0)]))) (.split 1 (147/32) (.split 0 (-899/128) (.lems [(-91/144, 219/1024, 2), (603403/1048576, 2199/4096, 4), (150851/262144, 1/1048576, 0), (1, 111293/262144, 0)]) (.lems [(-91/144, 899/4096, 2), (293863/524288, 2217/4096, 4), (587727/1048576, 1/1048576, 0), (1, 460849/1048576, 0)])) (.split 0 (-899/128) (.lems [(-35/48, 195/1024, 2), (69709/131072, 2139/4096, 4), (557673/1048576, 1/1048576, 0), (1, 469/1024, 1)]) (.lems [(-35/48, 399/2048, 2), (542669/1048576, 2155/4096, 4), (271335/524288, 1/1048576, 0), (1, 1885/4096, 1)]))))) (.split 1 (63/16) (.split 0 (-403/64) (.split 1 (105/32) (.split 0 (-837/128) (.lems [(-7/16, 1215/4096, 2), (679373/1048576, 2359/4096, 4), (339687/524288, 1/1048576, 0), (1, 184601/524288, 0)]) (.split 1 (189/64) (.lems [(-119/288, 1305/4096, 2), (677205/1048576, 2399/4096, 4), (338603/524288, 1/1048576, 0), (1, 185685/524288, 0)]) (.lems [(-133/288, 1209/4096, 2), (323547/524288, 2369/4096, 4), (647095/1048576, 1/1048576, 0), (1, 401481/1048576, 0)]))) (.split 0 (-837/128) (.lems [(-77/144, 263/1024, 2), (622205/1048576, 2299/4096, 4), (311103/524288, 1/1048576, 0), (1, 213185/524288, 0)]) (.lems [(-77/144, 271/1024, 2), (605411/1048576, 2321/4096, 4), (151353/262144, 1/1048576, 0), (1, 110791/262144, 0)]))) (.split 1 (105/32) (.split 0 (-775/128) (.split 1 (189/64) (.lems [(-119/288, 1351/4096, 2), (329649/524288, 2427/4096, 4), (659299/1048576, 1/1048576, 0), (1, 389277/1048576, 0)]) (.lems [(-133/288, 625/2048, 2), (314761/524288, 2395/4096, 4), (629523/1048576, 1/1048576, 0), (1, 419053/1048576, 0)])) (.p16 (19871/32768))) (.split 0 (-775/128) (.split 1 (231/64) (.lems [(-49/96, 1159/4096, 2), (601639/1048576, 2361/4096, 4), (75205/131072, 1/1048576, 0), (1, 55867/131072, 0)]) (.lems [(-161/288, 539/2048, 2), (287767/524288, 2327/4096, 4), (575535/1048576, 1/1048576, 0), (1, 473041/1048576, 0)])) (.split 1 (231/64) (.lems [(-49/96, 1197/4096, 2), (584153/1048576, 1193/2048, 4), (292077/524288, 1/1048576, 0), (1, 232211/524288, 0)]) (.lems [(-161/288, 139/512, 2), (558429/1048576, 1175/2048, 4), (279215/524288, 1/1048576, 0), (1, 245073/524288, 0)]))))) (.split 0 (-403/64) (.split 1 (147/32) (.split 0 (-837/128) (.lems [(-91/144, 461/2048, 2), (285925/524288, 2235/4096, 4), (571851/1048576, 1/1048576, 0), (1, 476725/1048576, 0)]) (.lems [(-91/144, 947/4096, 2), (555767/1048576, 1127/2048, 4), (69471/131072, 1/1048576, 0), (1, 61601/131072, 0)])) (.split 0 (-837/128) (.lems [(-35/48, 817/4096, 2), (131873/262144, 2171/4096, 4), (527493/1048576, 1/1048576, 0), (1, 947/2048, 1)]) (.lems [(-35/48, 837/4096, 2), (512135/1048576, 2187/4096, 4), (64017/131072, 1/1048576, 0), (1, 119/256, 1)]))) (.split 1 (147/32) (.split 0 (-775/128) (.split 1 (273/64) (.lems [(-175/288, 503/2048, 2), (68887/131072, 573/1024, 4), (551097/1048576, 1/1048576, 0), (1, 497479/1048576, 0)]) (.lems [(-21/32, 471/2048, 2), (528217/1048576, 2257/4096, 4), (264109/524288, 1/1048576, 0), (1, 1943/4096, 1)])) (.split 1 (273/64) (.lems [(-175/288, 259/1024, 2), (534379/1048576, 1157/2048, 4), (133595/262144, 1/1048576, 0), (1, 1973/4096, 1)]) (.lems [(-21/32, 121/512, 2), (511891/1048576, 2277/4096, 4), (127973/262144, 1/1048576, 0), (1, 1953/4096, 1)]))) (.split 0 (-775/128) (.lems [(-35/48, 429/2048, 2), (496591/1048576, 551/1024, 4), (31037/65536, 1/1048576, 0), (1, 1913/4096, 1)]) (.lems [(-35/48, 55/256, 2), (120213/262144, 1111/2048, 4), (480853/1048576, 1/1048576, 0), (1, 481/1024, 1)])))))))

theorem cjs04_part_2 : CjBoxSupCert (cjs04Th (-31/4, 0, 2)) (cjs04Th (-93/16, 21/4, 5/2)) :=
  cjs04_sound cjs04T_2 _ _ (by decide +kernel)

/-- Certificate part 3. -/
def cjs04T_3 : Cjs04T :=
  (.split 0 (-155/32) (.split 1 (21/16) (.split 0 (-341/64) (.p16 (13395/32768)) (.p16 (10767/32768))) (.split 0 (-341/64) (.p16 (14993/32768)) (.p16 (26413/65536)))) (.split 1 (21/16) (.p16 (2019/16384)) (.p16 (18065/65536))))

theorem cjs04_part_3 : CjBoxSupCert (cjs04Th (-93/16, 0, 2)) (cjs04Th (-31/8, 21/8, 5/2)) :=
  cjs04_sound cjs04T_3 _ _ (by decide +kernel)

/-- Certificate part 4. -/
def cjs04T_4 : Cjs04T :=
  (.split 1 (63/16) (.split 0 (-341/64) (.split 1 (105/32) (.p16 (33415/65536)) (.split 0 (-713/128) (.p16 (40071/65536)) (.p16 (2199/4096)))) (.split 1 (105/32) (.p16 (3721/8192)) (.p16 (31375/65536)))) (.split 0 (-341/64) (.split 1 (147/32) (.split 0 (-713/128) (.split 1 (273/64) (.lems [(-175/288, 1067/4096, 2), (517419/1048576, 73/128, 4), (129355/262144, 1/1048576, 0), (1, 1985/4096, 1)]) (.lems [(-21/32, 249/1024, 2), (123835/262144, 1149/2048, 4), (495341/1048576, 1/1048576, 0), (1, 1965/4096, 1)])) (.p16 (40969/65536))) (.split 0 (-713/128) (.lems [(-35/48, 903/4096, 2), (29057/65536, 2241/4096, 4), (464913/1048576, 1/1048576, 0), (1, 967/2048, 1)]) (.lems [(-35/48, 927/4096, 2), (448763/1048576, 2261/4096, 4), (112191/262144, 1/1048576, 0), (1, 1945/4096, 1)]))) (.split 1 (147/32) (.p16 (33483/65536)) (.split 0 (-651/128) (.split 1 (315/64) (.lems [(-203/288, 985/4096, 2), (220883/524288, 2301/4096, 4), (441767/1048576, 1/1048576, 0), (1, 983/2048, 1)]) (.lems [(-217/288, 461/2048, 2), (105837/262144, 565/1024, 4), (423349/1048576, 1/1048576, 0), (1, 243/512, 1)])) (.p16 (35745/65536))))))

theorem cjs04_part_4 : CjBoxSupCert (cjs04Th (-93/16, 21/8, 2)) (cjs04Th (-155/32, 21/4, 5/2)) :=
  cjs04_sound cjs04T_4 _ _ (by decide +kernel)

/-- Certificate part 5. -/
def cjs04T_5 : Cjs04T :=
  (.split 1 (63/16) (.split 0 (-279/64) (.p16 (26923/65536)) (.p16 (22571/65536))) (.split 0 (-279/64) (.p16 (14537/32768)) (.p16 (3129/8192))))

theorem cjs04_part_5 : CjBoxSupCert (cjs04Th (-155/32, 21/8, 2)) (cjs04Th (-31/8, 21/4, 5/2)) :=
  cjs04_sound cjs04T_5 _ _ (by decide +kernel)

/-- Certificate part 6. -/
def cjs04T_6 : Cjs04T :=
  (.split 0 (-93/16) (.split 1 (63/8) (.split 0 (-217/32) (.split 1 (105/16) (.split 0 (-465/64) (.split 1 (189/32) (.lems [(-119/144, 681/4096, 2), (269199/524288, 515/1024, 4), (538399/1048576, 1/1048576, 0), (1, 457/1024, 1)]) (.lems [(-133/144, 11/144, 0), (501523/1048576, 501/1024, 4), (125381/262144, 1/1048576, 0), (1, 1793/4096, 1)])) (.split 1 (189/32) (.lems [(-119/144, 709/4096, 2), (31877/65536, 1043/2048, 4), (510033/1048576, 1/1048576, 0), (1, 461/1024, 1)]) (.lems [(-133/144, 11/144, 0), (118609/262144, 1013/2048, 4), (474437/1048576, 1/1048576, 0), (1, 1807/4096, 1)]))) (.split 0 (-465/64) (.lems [(226779/524288, 1923/4096, 4), (453559/1048576, 1/1048576, 0), (1, 435/1024, 1)]) (.lems [(107077/262144, 1941/4096, 4), (428309/1048576, 1/1048576, 0), (1, 219/512, 1)]))) (.split 1 (105/16) (.split 0 (-403/64) (.split 1 (189/32) (.split 0 (-837/128) (.lems [(-119/144, 25/144, 0), (30523/65536, 2107/4096, 4), (488369/1048576, 1/1048576, 0), (1, 29/64, 1)]) (.lems [(-119/144, 25/144, 0), (473731/1048576, 2121/4096, 4), (118433/262144, 1/1048576, 0), (1, 1865/4096, 1)])) (.lems [(-133/144, 11/144, 0), (27927/65536, 1025/2048, 4), (446833/1048576, 1/1048576, 0), (1, 911/2048, 1)])) (.split 1 (189/32) (.split 0 (-775/128) (.lems [(-119/144, 25/144, 0), (114733/262144, 267/512, 4), (458933/1048576, 1/1048576, 0), (1, 937/2048, 1)]) (.lems [(-119/144, 25/144, 0), (443965/1048576, 2151/4096, 4), (221983/524288, 1/1048576, 0), (1, 1883/4096, 1)])) (.lems [(-133/144, 11/144, 0), (209339/524288, 519/1024, 4), (418679/1048576, 1/1048576, 0), (1, 919/2048, 1)]))) (.split 0 (-403/64) (.lems [(201319/524288, 1961/4096, 4), (402639/1048576, 1/1048576, 0), (1, 1765/4096, 1)]) (.split 1 (231/32) (.lems [(389733/1048576, 503/1024, 4), (194867/524288, 1/1048576, 0), (1, 899/2048, 1)]) (.lems [(45511/131072, 1951/4096, 4), (364089/1048576, 1/1048576, 0), (1, 1759/4096, 1)]))))) (.split 0 (-217/32) (.split 1 (147/16) (.split 0 (-465/64) (.lems [(400789/1048576, 911/2048, 4), (200395/524288, 1/1048576, 0), (1, 1671/4096, 1)]) (.lems [(94445/262144, 459/1024, 4), (377781/1048576, 1/1048576, 0), (1, 1681/4096, 1)])) (.split 0 (-465/64) (.lems [(357973/1048576, 433/1024, 4), (178987/524288, 1/1048576, 0), (1, 1605/4096, 1)]) (.lems [(336951/1048576, 1743/4096, 4), (42119/131072, 1/1048576, 0), (1, 1613/4096, 1)]))) (.split 1 (147/16) (.split 0 (-403/64) (.lems [(354457/1048576, 1851/4096, 4), (177229/524288, 1/1048576, 0), (1, 1691/4096, 1)]) (.lems [(82701/262144, 1867/4096, 4), (330805/1048576, 1/1048576, 0), (1, 851/2048, 1)])) (.split 0 (-403/64) (.lems [(157845/524288, 877/2048, 4), (315691/1048576, 1/1048576, 0), (1, 811/2048, 1)]) (.lems [(294181/1048576, 883/2048, 4), (147091/524288, 1/1048576, 0), (1, 815/2048, 1)]))))) (.split 1 (63/8) (.split 0 (-155/32) (.split 1 (105/16) (.split 0 (-341/64) (.split 1 (189/32) (.split 0 (-713/128) (.lems [(-119/144, 25/144, 0), (214413/524288, 2167/4096, 4), (428827/1048576, 1/1048576, 0), (1, 473/1024, 1)]) (.lems [(-119/144, 25/144, 0), (103377/262144, 273/512, 4), (413509/1048576, 1/1048576, 0), (1, 951/2048, 1)])) (.lems [(-133/144, 11/144, 0), (389941/1048576, 2103/4096, 4), (194971/524288, 1/1048576, 0), (1, 927/2048, 1)])) (.split 1 (189/32) (.split 0 (-651/128) (.lems [(-119/144, 25/144, 0), (398005/1048576, 2201/4096, 4), (199003/524288, 1/1048576, 0), (1, 1911/4096, 1)]) (.lems [(-119/144, 25/144, 0), (382309/1048576, 1109/2048, 4), (191155/524288, 1/1048576, 0), (1, 1921/4096, 1)])) (.lems [(-133/144, 11/144, 0), (180291/524288, 533/1024, 4), (360583/1048576, 1/1048576, 0), (1, 117/256, 1)]))) (.split 0 (-341/64) (.split 1 (231/32) (.lems [(362461/1048576, 2035/4096, 4), (181231/524288, 1/1048576, 0), (1, 1813/4096, 1)]) (.lems [(169097/524288, 1971/4096, 4), (338195/1048576, 1/1048576, 0), (1, 443/1024, 1)])) (.split 1 (231/32) (.lems [(334659/1048576, 515/1024, 4), (83665/262144, 1/1048576, 0), (1, 457/1024, 1)]) (.lems [(38981/131072, 249/512, 4), (311849/1048576, 1/1048576, 0), (1, 1785/4096, 1)])))) (.split 1 (105/16) (.split 0 (-279/64) (.split 1 (189/32) (.p16 (34033/65536)) (.lems [(-133/144, 11/144, 0), (5165/16384, 2163/4096, 4), (330561/1048576, 1/1048576, 0), (1, 945/2048, 1)])) (.p16 (6959/16384))) (.split 0 (-279/64) (.split 1 (231/32) (.lems [(38287/131072, 1043/2048, 4), (306297/1048576, 1/1048576, 0), (1, 461/1024, 1)]) (.lems [(142513/524288, 1007/2048, 4), (285027/1048576, 1/1048576, 0), (1, 1799/4096, 1)])) (.split 1 (231/32) (.lems [(277337/1048576, 1057/2048, 4), (138669/524288, 1/1048576, 0), (1, 1861/4096, 1)]) (.lems [(257701/1048576, 2037/4096, 4), (128851/524288, 1/1048576, 0), (1, 907/2048, 1)]))))) (.split 0 (-155/32) (.split 1 (147/16) (.split 0 (-341/64) (.lems [(306809/1048576, 1883/4096, 4), (153405/524288, 1/1048576, 0), (1, 1713/4096, 1)]) (.lems [(35307/131072, 1899/4096, 4), (282457/1048576, 1/1048576, 0), (1, 431/1024, 1)])) (.split 0 (-341/64) (.lems [(272415/1048576, 889/2048, 4), (8513/32768, 1/1048576, 0), (1, 1639/4096, 1)]) (.lems [(250383/1048576, 1791/4096, 4), (15649/65536, 1/1048576, 0), (1, 103/256, 1)]))) (.split 1 (147/16) (.split 0 (-279/64) (.lems [(4027/16384, 1917/4096, 4), (257729/1048576, 1/1048576, 0), (1, 217/512, 1)]) (.lems [(7269/32768, 1935/4096, 4), (232609/1048576, 1/1048576, 0), (1, 437/1024, 1)])) (.split 0 (-279/64) (.lems [(228075/1048576, 451/1024, 4), (57019/262144, 1/1048576, 0), (1, 1657/4096, 1)]) (.lems [(25685/131072, 1817/4096, 4), (205481/1048576, 1/1048576, 0), (1, 1667/4096, 1)]))))))

theorem cjs04_part_6 : CjBoxSupCert (cjs04Th (-31/4, 21/4, 2)) (cjs04Th (-31/8, 21/2, 5/2)) :=
  cjs04_sound cjs04T_6 _ _ (by decide +kernel)

/-- Certificate part 7. -/
def cjs04T_7 : Cjs04T :=
  (.split 1 (21/16) (.split 0 (-217/64) (.p16 (8299/32768)) (.split 1 (21/32) (.p16 (15595/32768)) (.p16 (29979/65536)))) (.p16 (21529/65536)))

theorem cjs04_part_7 : CjBoxSupCert (cjs04Th (-31/8, 0, 2)) (cjs04Th (-93/32, 21/8, 5/2)) :=
  cjs04_sound cjs04T_7 _ _ (by decide +kernel)

/-- Certificate part 8. -/
def cjs04T_8 : Cjs04T :=
  (.split 0 (-155/64) (.split 1 (21/32) (.split 0 (-341/128) (.split 1 (21/64) (.p16 (41481/65536)) (.p16 (20513/32768))) .inner) (.split 0 (-341/128) (.p16 (39519/65536)) (.split 1 (63/64) (.split 2 (9/4) (.p16 (44527/65536)) .inner) (.p16 (22179/32768))))) .inner)

theorem cjs04_part_8 : CjBoxSupCert (cjs04Th (-93/32, 0, 2)) (cjs04Th (-31/16, 21/16, 5/2)) :=
  cjs04_sound cjs04T_8 _ _ (by decide +kernel)

/-- Certificate part 9. -/
def cjs04T_9 : Cjs04T :=
  (.split 0 (-155/64) (.split 1 (63/32) (.split 0 (-341/128) (.p16 (36121/65536)) (.split 1 (105/64) (.p16 (21199/32768)) (.p16 (10009/16384)))) (.p16 (33717/65536))) (.split 1 (63/32) (.split 0 (-279/128) (.split 1 (105/64) .inner (.p16 (22217/32768))) .inner) (.split 0 (-279/128) (.p16 (39867/65536)) (.split 1 (147/64) (.split 2 (9/4) (.p16 (11085/16384)) .inner) (.p16 (10381/16384))))))

theorem cjs04_part_9 : CjBoxSupCert (cjs04Th (-93/32, 21/16, 2)) (cjs04Th (-31/16, 21/8, 5/2)) :=
  cjs04_sound cjs04T_9 _ _ (by decide +kernel)

/-- Certificate part 10. -/
def cjs04T_10 : Cjs04T :=
  (.split 0 (-93/32) (.split 1 (63/16) (.p16 (9647/32768)) (.p16 (2415/8192))) (.split 1 (63/16) (.split 0 (-155/64) (.p16 (12469/32768)) (.split 1 (105/32) (.p16 (4305/8192)) (.p16 (26893/65536)))) (.p16 (8355/32768))))

theorem cjs04_part_10 : CjBoxSupCert (cjs04Th (-31/8, 21/8, 2)) (cjs04Th (-31/16, 21/4, 5/2)) :=
  cjs04_sound cjs04T_10 _ _ (by decide +kernel)

/-- Certificate part 11. -/
def cjs04T_11 : Cjs04T :=
  (.split 1 (21/16) .inner (.split 0 (-93/64) (.split 1 (63/32) .inner (.split 0 (-217/128) (.split 1 (147/64) .inner (.p16 (44225/65536))) .inner)) .inner))

theorem cjs04_part_11 : CjBoxSupCert (cjs04Th (-31/16, 0, 2)) (cjs04Th (-31/32, 21/8, 5/2)) :=
  cjs04_sound cjs04T_11 _ _ (by decide +kernel)

/-- Certificate part 12. -/
def cjs04T_12 : Cjs04T :=
  (.split 0 (-31/64) .inner (.split 1 (21/32) (.split 0 (-31/128) .inner (.split 1 (21/64) (.split 2 (9/4) .inner (.split 0 (-31/256) .inner (.p16 (5777/8192)))) (.split 2 (9/4) .inner (.split 0 (-31/256) .inner (.p16 (2887/4096)))))) (.split 0 (-31/128) .inner (.split 1 (63/64) (.split 2 (9/4) .inner (.split 0 (-31/256) (.p16 (48231/65536)) (.p16 (23067/32768)))) (.split 2 (9/4) (.split 0 (-31/256) .inner (.p16 (24275/32768))) (.split 0 (-31/256) (.p16 (23961/32768)) (.p16 (11507/16384))))))))

theorem cjs04_part_12 : CjBoxSupCert (cjs04Th (-31/32, 0, 2)) (cjs04Th (0, 21/16, 5/2)) :=
  cjs04_sound cjs04T_12 _ _ (by decide +kernel)

/-- Certificate part 13. -/
def cjs04T_13 : Cjs04T :=
  (.split 1 (63/32) .inner (.split 0 (-93/128) (.split 1 (147/64) .inner (.split 2 (9/4) .inner (.split 0 (-217/256) (.p16 (24005/32768)) (.p16 (47817/65536))))) (.split 1 (147/64) (.split 2 (9/4) .inner (.split 0 (-155/256) (.split 1 (273/128) .inner (.p16 (6135/8192))) (.split 1 (273/128) (.p16 (24651/32768)) (.p16 (48455/65536))))) (.split 2 (9/4) (.split 0 (-155/256) (.p16 (47997/65536)) (.p16 (47633/65536))) (.split 0 (-155/256) (.p16 (47505/65536)) (.p16 (2943/4096)))))))

theorem cjs04_part_13 : CjBoxSupCert (cjs04Th (-31/32, 21/16, 2)) (cjs04Th (-31/64, 21/8, 5/2)) :=
  cjs04_sound cjs04T_13 _ _ (by decide +kernel)

/-- Certificate part 14. -/
def cjs04T_14 : Cjs04T :=
  (.split 0 (-31/128) (.split 1 (105/64) (.split 2 (9/4) .inner (.split 0 (-93/256) .inner (.split 1 (189/128) (.p16 (3077/4096)) (.p16 (24427/32768))))) (.split 2 (9/4) (.split 0 (-93/256) .inner (.split 1 (231/128) .inner (.p16 (49439/65536)))) (.split 0 (-93/256) (.split 1 (231/128) (.p16 (6211/8192)) (.p16 (12271/16384))) (.p16 (24103/32768))))) (.split 1 (105/64) (.split 2 (9/4) (.split 0 (-31/256) .inner (.p16 (47959/65536))) (.p16 (23341/32768))) (.split 2 (9/4) (.split 0 (-31/256) (.p16 (48551/65536)) (.p16 (23605/32768))) (.p16 (5783/8192)))))

theorem cjs04_part_14 : CjBoxSupCert (cjs04Th (-31/64, 21/16, 2)) (cjs04Th (0, 63/32, 5/2)) :=
  cjs04_sound cjs04T_14 _ _ (by decide +kernel)

/-- Certificate part 15. -/
def cjs04T_15 : Cjs04T :=
  (.split 1 (147/64) (.split 2 (9/4) (.split 0 (-93/256) (.split 1 (273/128) .inner (.p16 (1521/2048))) (.p16 (12073/16384))) (.split 0 (-93/256) (.p16 (48083/65536)) (.p16 (47189/65536)))) (.split 2 (9/4) (.split 0 (-93/256) (.p16 (23579/32768)) (.p16 (11647/16384))) (.p16 (5787/8192))))

theorem cjs04_part_15 : CjBoxSupCert (cjs04Th (-31/64, 63/32, 2)) (cjs04Th (-31/128, 21/8, 5/2)) :=
  cjs04_sound cjs04T_15 _ _ (by decide +kernel)

/-- Certificate part 16. -/
def cjs04T_16 : Cjs04T :=
  (.split 1 (147/64) (.split 2 (9/4) (.split 0 (-31/256) (.p16 (5917/8192)) (.p16 (23149/32768))) (.p16 (22855/32768))) (.split 2 (9/4) (.p16 (22793/32768)) (.p16 (22501/32768))))

theorem cjs04_part_16 : CjBoxSupCert (cjs04Th (-31/128, 63/32, 2)) (cjs04Th (0, 21/8, 5/2)) :=
  cjs04_sound cjs04T_16 _ _ (by decide +kernel)

/-- Certificate part 17. -/
def cjs04T_17 : Cjs04T :=
  (.split 1 (63/16) (.split 0 (-93/64) (.split 1 (105/32) (.split 0 (-217/128) (.p16 (2405/4096)) (.p16 (20281/32768))) (.p16 (31565/65536))) (.split 1 (105/32) (.split 0 (-155/128) (.split 1 (189/64) (.p16 (10993/16384)) (.p16 (20117/32768))) (.split 1 (189/64) (.split 2 (9/4) (.p16 (2799/4096)) (.p16 (11237/16384))) (.p16 (5179/8192)))) (.p16 (35341/65536)))) (.split 0 (-93/64) (.p16 (20887/65536)) (.p16 (12537/32768))))

theorem cjs04_part_17 : CjBoxSupCert (cjs04Th (-31/16, 21/8, 2)) (cjs04Th (-31/32, 21/4, 5/2)) :=
  cjs04_sound cjs04T_17 _ _ (by decide +kernel)

/-- Certificate part 18. -/
def cjs04T_18 : Cjs04T :=
  (.split 1 (105/32) (.split 0 (-93/128) (.split 1 (189/64) (.split 2 (9/4) (.p16 (22623/32768)) (.p16 (11317/16384))) (.p16 (42227/65536))) (.split 1 (189/64) (.split 2 (9/4) (.p16 (45237/65536)) (.p16 (22589/32768))) (.p16 (21339/32768)))) (.split 0 (-93/128) (.p16 (37515/65536)) (.p16 (38693/65536))))

theorem cjs04_part_18 : CjBoxSupCert (cjs04Th (-31/32, 21/8, 2)) (cjs04Th (-31/64, 63/16, 5/2)) :=
  cjs04_sound cjs04T_18 _ _ (by decide +kernel)

/-- Certificate part 19. -/
def cjs04T_19 : Cjs04T :=
  (.split 1 (105/32) (.split 0 (-31/128) (.split 1 (189/64) (.split 2 (9/4) (.p16 (44847/65536)) (.p16 (44767/65536))) (.p16 (21427/32768))) (.split 1 (189/64) (.p16 (44139/65536)) (.p16 (10705/16384)))) (.split 0 (-31/128) (.p16 (4961/8192)) (.p16 (40521/65536))))

theorem cjs04_part_19 : CjBoxSupCert (cjs04Th (-31/64, 21/8, 2)) (cjs04Th (0, 63/16, 5/2)) :=
  cjs04_sound cjs04T_19 _ _ (by decide +kernel)

/-- Certificate part 20. -/
def cjs04T_20 : Cjs04T :=
  (.split 0 (-31/64) (.p16 (14781/32768)) (.split 1 (147/32) (.p16 (18027/32768)) (.p16 (3967/8192))))

theorem cjs04_part_20 : CjBoxSupCert (cjs04Th (-31/32, 63/16, 2)) (cjs04Th (0, 21/4, 5/2)) :=
  cjs04_sound cjs04T_20 _ _ (by decide +kernel)

/-- Certificate part 21. -/
def cjs04T_21 : Cjs04T :=
  (.split 0 (-31/16) (.split 1 (63/8) (.split 0 (-93/32) (.split 1 (105/16) (.p16 (10785/32768)) (.split 0 (-217/64) (.split 1 (231/32) (.lems [(247741/1048576, 2143/4096, 4), (123871/524288, 1/1048576, 0), (1, 939/2048, 1)]) (.lems [(57461/262144, 1031/2048, 4), (229845/1048576, 1/1048576, 0), (1, 1829/4096, 1)])) (.p16 (3325/8192)))) (.split 1 (105/16) (.p16 (2175/8192)) (.split 0 (-155/64) (.p16 (11911/32768)) (.p16 (5667/16384))))) (.split 0 (-93/32) (.split 1 (147/16) (.split 0 (-217/64) (.lems [(51769/262144, 977/2048, 4), (207077/1048576, 1/1048576, 0), (1, 1761/4096, 1)]) (.lems [(181111/1048576, 987/2048, 4), (22639/131072, 1/1048576, 0), (1, 887/2048, 1)])) (.split 0 (-217/64) (.lems [(91293/524288, 1831/4096, 4), (182587/1048576, 1/1048576, 0), (1, 1677/4096, 1)]) (.lems [(79691/524288, 923/2048, 4), (159383/1048576, 1/1048576, 0), (1, 1687/4096, 1)]))) (.split 1 (147/16) (.split 0 (-155/64) (.split 1 (273/32) (.lems [(160199/1048576, 1017/2048, 4), (20025/131072, 1/1048576, 0), (1, 453/1024, 1)]) (.lems [(37383/262144, 1959/4096, 4), (149533/1048576, 1/1048576, 0), (1, 441/1024, 1)])) (.split 1 (273/32) (.lems [(132429/1048576, 1029/2048, 4), (66215/524288, 1/1048576, 0), (1, 1827/4096, 1)]) (.lems [(61727/524288, 495/1024, 4), (123455/1048576, 1/1048576, 0), (1, 1777/4096, 1)]))) (.split 0 (-155/64) (.lems [(135855/1048576, 1861/4096, 4), (8491/65536, 1/1048576, 0), (1, 849/2048, 1)]) (.lems [(111991/1048576, 1877/4096, 4), (13999/131072, 1/1048576, 0), (1, 427/1024, 1)]))))) (.split 1 (63/8) (.split 0 (-31/32) (.split 1 (105/16) (.p16 (17169/65536)) (.p16 (10909/32768))) (.split 1 (105/16) (.split 0 (-31/64) (.p16 (21589/65536)) (.p16 (6533/16384))) (.split 0 (-31/64) (.p16 (24971/65536)) (.split 1 (231/32) (.lems [(18271/1048576, 2433/4096, 4), (571/32768, 1/1048576, 0), (1, 2033/4096, 1)]) (.lems [(16705/1048576, 2291/4096, 4), (8353/524288, 1/1048576, 0), (1, 1961/4096, 1)]))))) (.split 0 (-31/32) (.split 1 (147/16) (.split 0 (-93/64) (.split 1 (273/32) (.lems [(26025/262144, 521/1024, 4), (104101/1048576, 1/1048576, 0), (1, 1843/4096, 1)]) (.lems [(48457/524288, 2001/4096, 4), (96915/1048576, 1/1048576, 0), (1, 1791/4096, 1)])) (.split 1 (273/32) (.lems [(75177/1048576, 33/64, 4), (37589/524288, 1/1048576, 0), (1, 465/1024, 1)]) (.lems [(69887/1048576, 253/512, 4), (273/4096, 1/1048576, 0), (1, 1805/4096, 1)]))) (.split 0 (-93/64) (.lems [(43887/524288, 1893/4096, 4), (87775/1048576, 1/1048576, 0), (1, 215/512, 1)]) (.lems [(31595/524288, 955/2048, 4), (63191/1048576, 1/1048576, 0), (1, 1731/4096, 1)]))) (.split 1 (147/16) (.split 0 (-31/64) (.split 1 (273/32) (.lems [(11405/262144, 2141/4096, 4), (45621/1048576, 1/1048576, 0), (1, 1877/4096, 1)]) (.lems [(42345/1048576, 1/2, 4), (21173/524288, 1/1048576, 0), (1, 455/1024, 1)])) (.split 1 (273/32) (.lems [(7693/524288, 2173/4096, 4), (15387/1048576, 1/1048576, 0), (1, 237/512, 1)]) (.lems [(7129/524288, 2073/4096, 4), (14259/1048576, 1/1048576, 0), (1, 459/1024, 1)]))) (.split 0 (-31/64) (.lems [(38219/1048576, 241/512, 4), (9555/262144, 1/1048576, 0), (1, 1743/4096, 1)]) (.lems [(12845/1048576, 1947/4096, 4), (6423/524288, 1/1048576, 0), (1, 439/1024, 1)]))))))

theorem cjs04_part_21 : CjBoxSupCert (cjs04Th (-31/8, 21/4, 2)) (cjs04Th (0, 21/2, 5/2)) :=
  cjs04_sound cjs04T_21 _ _ (by decide +kernel)

/-- Certificate part 22. -/
def cjs04T_22 : Cjs04T :=
  (.split 0 (31/64) (.split 1 (21/32) (.split 0 (31/128) (.split 1 (21/64) (.p16 (44187/65536)) (.p16 (44215/65536))) (.p16 (39129/65536))) (.split 0 (31/128) (.split 1 (63/64) (.p16 (44261/65536)) (.p16 (22151/32768))) (.p16 (9967/16384)))) (.split 1 (21/32) (.p16 (15649/32768)) (.p16 (33167/65536))))

theorem cjs04_part_22 : CjBoxSupCert (cjs04Th (0, 0, 2)) (cjs04Th (31/32, 21/16, 5/2)) :=
  cjs04_sound cjs04T_22 _ _ (by decide +kernel)

/-- Certificate part 23. -/
def cjs04T_23 : Cjs04T :=
  (.split 0 (31/64) (.split 1 (63/32) (.split 0 (31/128) (.split 1 (105/64) (.p16 (22155/32768)) (.p16 (22125/32768))) (.p16 (10251/16384))) (.split 0 (31/128) (.split 1 (147/64) (.p16 (44087/65536)) (.p16 (43783/65536))) (.split 1 (147/64) (.p16 (41801/65536)) (.p16 (10545/16384))))) (.split 1 (63/32) (.p16 (36109/65536)) (.split 0 (93/128) (.p16 (40053/65536)) (.p16 (38141/65536)))))

theorem cjs04_part_23 : CjBoxSupCert (cjs04Th (0, 21/16, 2)) (cjs04Th (31/32, 21/8, 5/2)) :=
  cjs04_sound cjs04T_23 _ _ (by decide +kernel)

/-- Certificate part 24. -/
def cjs04T_24 : Cjs04T :=
  (.split 1 (21/16) (.p16 (4733/16384)) (.split 0 (93/64) (.split 1 (63/32) (.p16 (30267/65536)) (.p16 (35403/65536))) (.p16 (7257/16384))))

theorem cjs04_part_24 : CjBoxSupCert (cjs04Th (31/32, 0, 2)) (cjs04Th (31/16, 21/8, 5/2)) :=
  cjs04_sound cjs04T_24 _ _ (by decide +kernel)

/-- Certificate part 25. -/
def cjs04T_25 : Cjs04T :=
  (.split 1 (105/32) (.split 0 (31/128) (.split 1 (189/64) (.p16 (21653/32768)) (.p16 (42629/65536))) (.split 1 (189/64) (.p16 (42365/65536)) (.p16 (10577/16384)))) (.split 0 (31/128) (.split 1 (231/64) (.p16 (20865/32768)) (.p16 (40599/65536))) (.split 1 (231/64) (.p16 (20987/32768)) (.p16 (20669/32768)))))

theorem cjs04_part_25 : CjBoxSupCert (cjs04Th (0, 21/8, 2)) (cjs04Th (31/64, 63/16, 5/2)) :=
  cjs04_sound cjs04T_25 _ _ (by decide +kernel)

/-- Certificate part 26. -/
def cjs04T_26 : Cjs04T :=
  (.split 1 (105/32) (.split 0 (93/128) (.split 1 (189/64) (.p16 (5169/8192)) (.p16 (20933/32768))) (.p16 (20415/32768))) (.split 0 (93/128) (.split 1 (231/64) (.p16 (42043/65536)) (.p16 (327/512))) (.split 1 (231/64) (.p16 (10477/16384)) (.p16 (42117/65536)))))

theorem cjs04_part_26 : CjBoxSupCert (cjs04Th (31/64, 21/8, 2)) (cjs04Th (31/32, 63/16, 5/2)) :=
  cjs04_sound cjs04T_26 _ _ (by decide +kernel)

/-- Certificate part 27. -/
def cjs04T_27 : Cjs04T :=
  (.split 0 (31/64) (.split 1 (147/32) (.split 0 (31/128) (.p16 (38473/65536)) (.p16 (4977/8192))) (.p16 (8991/16384))) (.split 1 (147/32) (.split 0 (93/128) (.p16 (40895/65536)) (.split 1 (273/64) (.p16 (41923/65536)) (.p16 (41375/65536)))) (.split 0 (93/128) (.p16 (9653/16384)) (.p16 (40169/65536)))))

theorem cjs04_part_27 : CjBoxSupCert (cjs04Th (0, 63/16, 2)) (cjs04Th (31/32, 21/4, 5/2)) :=
  cjs04_sound cjs04T_27 _ _ (by decide +kernel)

/-- Certificate part 28. -/
def cjs04T_28 : Cjs04T :=
  (.split 0 (93/64) (.split 1 (105/32) (.split 0 (155/128) (.p16 (39893/65536)) (.p16 (38825/65536))) (.split 0 (155/128) (.split 1 (231/64) (.p16 (20773/32768)) (.p16 (21053/32768))) (.split 1 (231/64) (.p16 (5/8)) (.p16 (20929/32768))))) (.split 1 (105/32) (.p16 (37089/65536)) (.split 0 (217/128) (.p16 (20457/32768)) (.p16 (40569/65536)))))

theorem cjs04_part_28 : CjBoxSupCert (cjs04Th (31/32, 21/8, 2)) (cjs04Th (31/16, 63/16, 5/2)) :=
  cjs04_sound cjs04T_28 _ _ (by decide +kernel)

/-- Certificate part 29. -/
def cjs04T_29 : Cjs04T :=
  (.split 1 (147/32) (.split 0 (155/128) (.split 1 (273/64) (.p16 (42265/65536)) (.p16 (42109/65536))) (.split 1 (273/64) (.p16 (42409/65536)) (.p16 (42765/65536)))) (.split 0 (155/128) (.split 1 (315/64) (.p16 (41821/65536)) (.p16 (20867/32768))) (.split 1 (315/64) (.p16 (10803/16384)) (.p16 (44233/65536)))))

theorem cjs04_part_29 : CjBoxSupCert (cjs04Th (31/32, 63/16, 2)) (cjs04Th (93/64, 21/4, 5/2)) :=
  cjs04_sound cjs04T_29 _ _ (by decide +kernel)

/-- Certificate part 30. -/
def cjs04T_30 : Cjs04T :=
  (.split 1 (147/32) (.split 0 (217/128) (.split 1 (273/64) (.p16 (10647/16384)) (.p16 (43701/65536))) (.split 1 (273/64) (.p16 (21661/32768)) (.split 2 (9/4) (.p16 (22161/32768)) (.split 0 (465/256) (.lems [(-1044375/1048576, 4201/1048576, 0), (-522187/524288, 1/1048576, 0), (-189/304, 3728401/9961472, 0), (-259447/1048576, 7456811/19922944, 0), (-129723/524288, 1/1048576, 0), (1, 1399/2048, 1)]) (.lems [(-1019799/1048576, 28777/1048576, 0), (-509899/524288, 1/1048576, 0), (-189/304, 3494929/9961472, 0), (-35503/131072, 873731/2490368, 0), (-284023/1048576, 1/1048576, 0), (1, 711/1024, 1)]))))) (.split 0 (217/128) (.split 1 (315/64) (.split 2 (9/4) (.p16 (43965/65536)) (.split 0 (403/256) (.lems [(-203/304, 101/304, 0), (-96775/524288, 4813179/9961472, 0), (-193549/1048576, 1/1048576, 0), (1, 651/1024, 1)]) (.lems [(-203/304, 101/304, 0), (-53085/262144, 2317337/4980736, 0), (-212339/1048576, 1/1048576, 0), (1, 2633/4096, 1)]))) (.split 2 (9/4) (.p16 (45901/65536)) (.split 0 (403/256) (.lems [(-217/304, 87/304, 0), (-44239/262144, 2714787/4980736, 0), (-176955/1048576, 1/1048576, 0), (1, 627/1024, 1)]) (.lems [(-217/304, 87/304, 0), (-193545/1048576, 10543957/19922944, 0), (-24193/131072, 1/1048576, 0), (1, 2531/4096, 1)])))) (.split 1 (315/64) (.split 2 (9/4) (.split 0 (465/256) (.lems [(-203/272, 69/272, 0), (-113085/524288, 4729459/8912896, 0), (-226169/1048576, 1/1048576, 0), (1, 2655/4096, 1)]) (.lems [(-203/272, 69/272, 0), (-122633/524288, 4567143/8912896, 0), (-245265/1048576, 1/1048576, 0), (1, 671/1024, 1)])) (.lems [(-203/304, 101/304, 0), (-15123/65536, 544151/1245184, 0), (-241967/1048576, 1/1048576, 0), (1, 1341/2048, 1)])) (.split 2 (9/4) (.lems [(-217/272, 55/272, 0), (-214831/1048576, 10569185/17825792, 0), (-107415/524288, 1/1048576, 0), (1, 2563/4096, 1)]) (.lems [(-217/304, 87/304, 0), (-109701/524288, 5026337/9961472, 0), (-219401/1048576, 1/1048576, 0), (1, 2569/4096, 1)])))))

theorem cjs04_part_30 : CjBoxSupCert (cjs04Th (93/64, 63/16, 2)) (cjs04Th (31/16, 21/4, 5/2)) :=
  cjs04_sound cjs04T_30 _ _ (by decide +kernel)

/-- Certificate part 31. -/
def cjs04T_31 : Cjs04T :=
  (.split 1 (21/8) (.split 0 (93/32) (.split 1 (21/16) (.p16 (4693/16384)) (.split 0 (155/64) (.p16 (27357/65536)) (.split 1 (63/32) (.p16 (16763/32768)) (.split 0 (341/128) (.p16 (17635/32768)) (.split 1 (147/64) (.lems [(-91/288, 2671/4096, 3), (1, 2671/4096, 1)]) (.lems [(-35/96, 61/96, 0), (1, 2793/4096, 1)])))))) (.split 1 (21/16) (.split 0 (217/64) (.split 1 (21/32) (.lems [(-7/144, 2175/4096, 3), (1, 2175/4096, 1)]) (.lems [(-7/48, 2231/4096, 3), (1, 2231/4096, 1)])) (.split 1 (21/32) (.lems [(-7/144, 989/2048, 3), (1, 989/2048, 1)]) (.lems [(-7/48, 507/1024, 3), (1, 507/1024, 1)]))) (.split 0 (217/64) (.split 1 (63/32) (.split 0 (403/128) (.lems [(-35/144, 1203/2048, 3), (1, 1203/2048, 1)]) (.lems [(-35/144, 573/1024, 3), (1, 573/1024, 1)])) (.split 0 (403/128) (.split 1 (147/64) (.lems [(-91/288, 159/256, 3), (1, 159/256, 1)]) (.lems [(-35/96, 61/96, 0), (1, 2661/4096, 1)])) (.lems [(-49/144, 619/1024, 3), (1, 619/1024, 1)]))) (.split 1 (63/32) (.lems [(-35/144, 533/1024, 3), (1, 533/1024, 1)]) (.lems [(-49/144, 2301/4096, 3), (1, 2301/4096, 1)]))))) (.split 0 (93/32) (.split 1 (63/16) (.split 0 (155/64) (.split 1 (105/32) (.p16 (4545/8192)) (.split 0 (279/128) (.split 1 (231/64) (.p16 (39875/65536)) (.p16 (42515/65536))) (.split 1 (231/64) (.p16 (42249/65536)) (.split 2 (9/4) (.lems [(-161/272, 111/272, 0), (1, 1985/2048, 1)]) (.lems [(-161/304, 143/304, 0), (1, 3685/4096, 1)]))))) (.split 1 (105/32) (.split 0 (341/128) (.split 1 (189/64) (.lems [(-119/288, 169/288, 0), (1, 3079/4096, 1)]) (.lems [(-133/288, 155/288, 0), (1, 3251/4096, 1)])) (.split 1 (189/64) (.lems [(-119/288, 169/288, 0), (1, 2937/4096, 1)]) (.lems [(-133/288, 155/288, 0), (1, 3105/4096, 1)]))) (.split 0 (341/128) (.split 1 (231/64) (.lems [(-49/96, 47/96, 0), (1, 3447/4096, 1)]) (.lems [(-161/288, 127/288, 0), (1, 1833/2048, 1)])) (.split 1 (231/64) (.lems [(-49/96, 47/96, 0), (1, 1649/2048, 1)]) (.lems [(-161/288, 127/288, 0), (1, 1757/2048, 1)]))))) (.split 0 (155/64) (.split 1 (147/32) (.split 0 (279/128) (.split 1 (273/64) (.split 2 (9/4) (.lems [(-990993/1048576, 57583/1048576, 0), (-61937/65536, 1/1048576, 0), (-175/272, 336129/1114112, 0), (-179139/524288, 2689037/8912896, 0), (-358277/1048576, 1/1048576, 0), (1, 1543/2048, 1)]) (.lems [(-819681/1048576, 228895/1048576, 0), (-25615/32768, 1/1048576, 0), (-175/304, 128285/622592, 0), (-387563/1048576, 4105103/19922944, 0), (-193781/524288, 1/1048576, 0), (1, 3183/4096, 1)])) (.split 2 (9/4) (.lems [(-189/272, 83/272, 0), (-154651/524288, 3564085/8912896, 0), (-309301/1048576, 1/1048576, 0), (1, 2881/4096, 1)]) (.lems [(-489747/524288, 34541/524288, 0), (-979493/1048576, 1/1048576, 0), (-189/304, 6224063/19922944, 0), (-40541/131072, 778009/2490368, 0), (-324327/1048576, 1/1048576, 0), (1, 2925/4096, 1)]))) (.split 1 (273/64) (.split 2 (9/4) (.lems [(-458057/524288, 66231/524288, 0), (-916113/1048576, 1/1048576, 0), (-175/272, 4105121/17825792, 0), (-216579/524288, 2052557/8912896, 0), (-433157/1048576, 1/1048576, 0), (1, 815/1024, 1)]) (.lems [(-350049/524288, 174239/524288, 0), (-700097/1048576, 1/1048576, 0), (-175/304, 1833043/19922944, 0), (-507145/1048576, 1833045/19922944, 0), (-63393/131072, 1/1048576, 0), (1, 1763/2048, 1)])) (.split 2 (9/4) (.lems [(-189/272, 83/272, 0), (-90621/262144, 1556019/4456448, 0), (-362483/1048576, 1/1048576, 0), (1, 2983/4096, 1)]) (.lems [(-916367/1048576, 132209/1048576, 0), (-458183/524288, 1/1048576, 0), (-189/304, 2512325/9961472, 0), (-387455/1048576, 5024659/19922944, 0), (-193727/524288, 1/1048576, 0), (1, 3065/4096, 1)])))) (.split 0 (279/128) (.split 1 (315/64) (.split 2 (9/4) (.lems [(-203/272, 69/272, 0), (-275255/1048576, 8624473/17825792, 0), (-137627/524288, 1/1048576, 0), (1, 2731/4096, 1)]) (.lems [(-203/304, 101/304, 0), (-284745/1048576, 7893653/19922944, 0), (-35593/131072, 1/1048576, 0), (1, 689/1024, 1)])) (.split 2 (9/4) (.lems [(-217/272, 55/272, 0), (-31173/131072, 1247723/2228224, 0), (-249383/1048576, 1/1048576, 0), (1, 2611/4096, 1)]) (.lems [(-217/304, 87/304, 0), (-127993/524288, 4678789/9961472, 0), (-255985/1048576, 1/1048576, 0), (1, 1313/2048, 1)]))) (.split 1 (315/64) (.split 2 (9/4) (.lems [(-203/272, 69/272, 0), (-79561/262144, 1973415/4456448, 0), (-318243/1048576, 1/1048576, 0), (1, 1401/2048, 1)]) (.lems [(-203/304, 101/304, 0), (-332465/1048576, 6986973/19922944, 0), (-20779/65536, 1/1048576, 0), (1, 2845/4096, 1)])) (.split 2 (9/4) (.lems [(-217/272, 55/272, 0), (-143051/524288, 4678789/8912896, 0), (-286101/1048576, 1/1048576, 0), (1, 333/512, 1)]) (.lems [(-217/304, 87/304, 0), (-295515/1048576, 8606527/19922944, 0), (-147757/524288, 1/1048576, 0), (1, 1345/2048, 1)]))))) (.split 1 (147/32) (.split 0 (341/128) (.split 1 (273/64) (.lems [(-175/288, 113/288, 0), (1, 3907/4096, 1)]) (.lems [(-931633/1048576, 116943/1048576, 0), (-58227/65536, 1/1048576, 0), (-21/32, 15219/65536, 0), (-27789/65536, 15219/65536, 0), (-444623/1048576, 1/1048576, 0), (1, 1591/2048, 1)])) (.split 1 (273/64) (.lems [(-175/288, 113/288, 0), (1, 1877/2048, 1)]) (.lems [(-414499/524288, 109789/524288, 0), (-828997/1048576, 1/1048576, 0), (-21/32, 140869/1048576, 0), (-547259/1048576, 140869/1048576, 0), (-273629/524288, 1/1048576, 0), (1, 1729/2048, 1)]))) (.split 0 (341/128) (.split 1 (315/64) (.lems [(-203/288, 85/288, 0), (-375723/1048576, 3270397/9437184, 0), (-187861/524288, 1/1048576, 0), (1, 1459/2048, 1)]) (.lems [(-217/288, 71/288, 0), (-331827/1048576, 4124213/9437184, 0), (-165913/524288, 1/1048576, 0), (1, 343/512, 1)])) (.split 1 (315/64) (.lems [(-1043393/1048576, 5183/1048576, 0), (-16303/16384, 1/1048576, 0), (-203/288, 42791/147456, 0), (-434809/1048576, 2738623/9437184, 0), (-54351/131072, 1/1048576, 0), (1, 3041/4096, 1)]) (.lems [(-217/288, 71/288, 0), (-377109/1048576, 3716675/9437184, 0), (-94277/262144, 1/1048576, 0), (1, 353/512, 1)])))))) (.split 1 (63/16) (.split 0 (217/64) (.split 1 (105/32) (.split 0 (403/128) (.split 1 (189/64) (.lems [(-119/288, 169/288, 0), (1, 175/256, 1)]) (.lems [(-133/288, 155/288, 0), (1, 2963/4096, 1)])) (.lems [(-7/16, 9/16, 0), (1, 2743/4096, 1)])) (.split 0 (403/128) (.split 1 (231/64) (.lems [(-49/96, 47/96, 0), (1, 3151/4096, 1)]) (.lems [(-161/288, 127/288, 0), (1, 841/1024, 1)])) (.lems [(-77/144, 67/144, 0), (1, 3109/4096, 1)]))) (.split 1 (105/32) (.split 0 (465/128) (.lems [(-7/16, 9/16, 0), (1, 2613/4096, 1)]) (.lems [(-7/16, 9/16, 0), (1, 2489/4096, 1)])) (.split 0 (465/128) (.lems [(-77/144, 67/144, 0), (1, 2967/4096, 1)]) (.lems [(-77/144, 67/144, 0), (1, 2829/4096, 1)])))) (.split 0 (217/64) (.split 1 (147/32) (.split 0 (403/128) (.split 1 (273/64) (.lems [(-175/288, 113/288, 0), (1, 1801/2048, 1)]) (.lems [(-21/32, 11/32, 0), (1, 3863/4096, 1)])) (.lems [(-91/144, 53/144, 0), (1, 1789/2048, 1)])) (.split 0 (403/128) (.split 1 (315/64) (.lems [(-484815/524288, 39473/524288, 0), (-969629/1048576, 1/1048576, 0), (-203/288, 2074757/9437184, 0), (-127143/262144, 518689/2359296, 0), (-508571/1048576, 1/1048576, 0), (1, 1607/2048, 1)]) (.lems [(-217/288, 71/288, 0), (-428011/1048576, 3258557/9437184, 0), (-214005/524288, 1/1048576, 0), (1, 2921/4096, 1)])) (.split 1 (315/64) (.lems [(-107015/131072, 24057/131072, 0), (-856119/1048576, 1/1048576, 0), (-203/288, 1053167/9437184, 0), (-311041/524288, 526583/4718592, 0), (-622081/1048576, 1/1048576, 0), (1, 3531/4096, 1)]) (.lems [(-217/288, 71/288, 0), (-243677/524288, 1362235/4718592, 0), (-487353/1048576, 1/1048576, 0), (1, 3045/4096, 1)])))) (.split 1 (147/32) (.split 0 (465/128) (.lems [(-91/144, 53/144, 0), (1, 3427/4096, 1)]) (.lems [(-91/144, 53/144, 0), (1, 1639/2048, 1)])) (.split 0 (465/128) (.lems [(-876689/1048576, 171887/1048576, 0), (-54793/65536, 1/1048576, 0), (-35/48, 21019/196608, 0), (-326243/524288, 168151/1572864, 0), (-652485/1048576, 1/1048576, 0), (1, 1773/2048, 1)]) (.lems [(-35/48, 13/48, 0), (1, 3835/4096, 1)])))))))

theorem cjs04_part_31 : CjBoxSupCert (cjs04Th (31/16, 0, 2)) (cjs04Th (31/8, 21/4, 5/2)) :=
  cjs04_sound cjs04T_31 _ _ (by decide +kernel)

/-- Certificate part 32. -/
def cjs04T_32 : Cjs04T :=
  (.split 1 (63/8) (.split 0 (31/32) (.split 1 (105/16) (.split 0 (31/64) (.split 1 (189/32) (.p16 (16303/32768)) (.p16 (1979/4096))) (.split 1 (189/32) (.split 0 (93/128) (.p16 (4561/8192)) (.p16 (19745/32768))) (.split 0 (93/128) (.p16 (9647/16384)) (.split 1 (399/64) (.lems [(-259/288, 29/288, 0), (-76299/1048576, 1451/2048, 4), (-38149/524288, 1/1048576, 0), (1, 1111/2048, 1)]) (.lems [(-91/96, 5/96, 0), (-36035/524288, 2755/4096, 4), (-72069/1048576, 1/1048576, 0), (1, 1085/2048, 1)]))))) (.split 0 (31/64) (.split 1 (231/32) (.lems [(-18589/1048576, 2493/4096, 4), (-4647/262144, 1/1048576, 0), (1, 2061/4096, 1)]) (.lems [(-4237/262144, 2335/4096, 4), (-16947/1048576, 1/1048576, 0), (1, 31/64, 1)])) (.split 1 (231/32) (.split 0 (93/128) (.lems [(-47105/1048576, 2543/4096, 4), (-23/512, 1/1048576, 0), (1, 521/1024, 1)]) (.lems [(-33283/524288, 2579/4096, 4), (-66565/1048576, 1/1048576, 0), (1, 525/1024, 1)])) (.lems [(-51611/1048576, 149/256, 4), (-25805/524288, 1/1048576, 0), (1, 2009/4096, 1)])))) (.split 1 (105/16) (.split 0 (93/64) (.split 1 (189/32) (.split 0 (155/128) (.split 1 (357/64) (.p16 (21205/32768)) (.p16 (11173/16384))) (.split 1 (357/64) (.split 2 (9/4) (.p16 (44343/65536)) (.split 0 (341/256) (.lems [(-231/304, 73/304, 0), (-134477/1048576, 12583753/19922944, 0), (-33619/262144, 1/1048576, 0), (1, 597/1024, 1)]) (.lems [(-231/304, 73/304, 0), (-74369/524288, 6156397/9961472, 0), (-148737/1048576, 1/1048576, 0), (1, 1203/2048, 1)]))) (.split 2 (9/4) (.split 0 (341/256) (.lems [(-245/272, 27/272, 0), (-31067/262144, 3169/4096, 4), (-124267/1048576, 1/1048576, 0), (1, 291/512, 1)]) (.lems [(-245/272, 27/272, 0), (-34275/262144, 3431405/4456448, 0), (-137099/1048576, 1/1048576, 0), (1, 2341/4096, 1)])) (.split 0 (341/256) (.lems [(-245/304, 59/304, 0), (-31349/262144, 3418449/4980736, 0), (-125395/1048576, 1/1048576, 0), (1, 145/256, 1)]) (.lems [(-245/304, 59/304, 0), (-69249/524288, 6712429/9961472, 0), (-138497/1048576, 1/1048576, 0), (1, 2335/4096, 1)]))))) (.split 0 (155/128) (.split 1 (399/64) (.split 2 (9/4) (.lems [(-259/272, 13/272, 0), (-49521/524288, 91/128, 4), (-99041/1048576, 1/1048576, 0), (1, 2249/4096, 1)]) (.split 0 (279/256) (.lems [(-259/304, 45/304, 0), (-93827/1048576, 3019/4096, 4), (-46913/524288, 1/1048576, 0), (1, 1117/2048, 1)]) (.lems [(-259/304, 45/304, 0), (-825/8192, 3063/4096, 4), (-105599/1048576, 1/1048576, 0), (1, 1123/2048, 1)]))) (.lems [(-91/96, 5/96, 0), (-93721/1048576, 1405/2048, 4), (-11715/131072, 1/1048576, 0), (1, 1095/2048, 1)])) (.split 1 (399/64) (.split 2 (9/4) (.lems [(-259/272, 13/272, 0), (-61285/524288, 745/1024, 4), (-122569/1048576, 1/1048576, 0), (1, 71/128, 1)]) (.split 0 (341/256) (.lems [(-259/304, 45/304, 0), (-117551/1048576, 14740355/19922944, 0), (-58775/524288, 1/1048576, 0), (1, 2259/4096, 1)]) (.lems [(-259/304, 45/304, 0), (-64845/524288, 7254857/9961472, 0), (-129689/1048576, 1/1048576, 0), (1, 71/128, 1)]))) (.lems [(-91/96, 5/96, 0), (-115905/1048576, 1435/2048, 4), (-1811/16384, 1/1048576, 0), (1, 2211/4096, 1)])))) (.split 1 (189/32) (.split 0 (217/128) (.split 1 (357/64) (.split 2 (9/4) (.split 0 (403/256) (.lems [(-231/272, 41/272, 0), (-161165/1048576, 12399011/17825792, 0), (-40291/262144, 1/1048576, 0), (1, 607/1024, 1)]) (.lems [(-231/272, 41/272, 0), (-175627/1048576, 12153157/17825792, 0), (-87813/524288, 1/1048576, 0), (1, 2445/4096, 1)])) (.split 0 (403/256) (.lems [(-231/304, 73/304, 0), (-20415/131072, 1504467/2490368, 0), (-163319/1048576, 1/1048576, 0), (1, 2425/4096, 1)]) (.lems [(-231/304, 73/304, 0), (-89123/524288, 5876071/9961472, 0), (-178245/1048576, 1/1048576, 0), (1, 611/1024, 1)]))) (.split 2 (9/4) (.split 0 (403/256) (.lems [(-245/272, 27/272, 0), (-150139/1048576, 13503957/17825792, 0), (-75069/524288, 1/1048576, 0), (1, 2355/4096, 1)]) (.lems [(-245/272, 27/272, 0), (-40849/262144, 3319647/4456448, 0), (-163395/1048576, 1/1048576, 0), (1, 1185/2048, 1)])) (.lems [(-245/304, 59/304, 0), (-39655/262144, 3260635/4980736, 0), (-158619/1048576, 1/1048576, 0), (1, 2359/4096, 1)]))) (.split 1 (357/64) (.split 2 (9/4) (.lems [(-231/272, 41/272, 0), (-49471/262144, 2943697/4456448, 0), (-197883/1048576, 1/1048576, 0), (1, 309/512, 1)]) (.lems [(-231/304, 73/304, 0), (-201335/1048576, 11313451/19922944, 0), (-100667/524288, 1/1048576, 0), (1, 2475/4096, 1)])) (.split 2 (9/4) (.lems [(-245/272, 27/272, 0), (-91857/524288, 6466591/8912896, 0), (-183713/1048576, 1/1048576, 0), (1, 299/512, 1)]) (.lems [(-245/304, 59/304, 0), (-186405/1048576, 12514625/19922944, 0), (-46601/262144, 1/1048576, 0), (1, 2393/4096, 1)])))) (.split 0 (217/128) (.split 1 (399/64) (.split 2 (9/4) (.lems [(-259/272, 13/272, 0), (-146749/1048576, 3057/4096, 4), (-36687/262144, 1/1048576, 0), (1, 287/512, 1)]) (.lems [(-259/304, 45/304, 0), (-37067/262144, 3539183/4980736, 0), (-148267/1048576, 1/1048576, 0), (1, 573/1024, 1)])) (.lems [(-91/96, 5/96, 0), (-17333/131072, 367/512, 4), (-138663/1048576, 1/1048576, 0), (1, 2233/4096, 1)])) (.split 1 (399/64) (.split 2 (9/4) (.lems [(-259/272, 13/272, 0), (-85817/524288, 393/512, 4), (-171633/1048576, 1/1048576, 0), (1, 2321/4096, 1)]) (.lems [(-259/304, 45/304, 0), (-173785/1048576, 13671909/19922944, 0), (-21723/131072, 1/1048576, 0), (1, 145/256, 1)])) (.lems [(-91/96, 5/96, 0), (-81023/524288, 3011/4096, 4), (-162045/1048576, 1/1048576, 0), (1, 141/256, 1)]))))) (.split 0 (93/64) (.split 1 (231/32) (.split 0 (155/128) (.lems [(-86411/1048576, 1309/2048, 4), (-43205/524288, 1/1048576, 0), (1, 529/1024, 1)]) (.lems [(-106665/1048576, 665/1024, 4), (-13333/131072, 1/1048576, 0), (1, 2133/4096, 1)])) (.lems [(-43691/524288, 2439/4096, 4), (-87381/1048576, 1/1048576, 0), (1, 509/1024, 1)])) (.split 1 (231/32) (.split 0 (217/128) (.lems [(-63677/524288, 1353/2048, 4), (-127353/1048576, 1/1048576, 0), (1, 2151/4096, 1)]) (.lems [(-148507/1048576, 2755/4096, 4), (-74253/524288, 1/1048576, 0), (1, 1085/2048, 1)])) (.lems [(-31093/262144, 2499/4096, 4), (-124371/1048576, 1/1048576, 0), (1, 129/256, 1)]))))) (.split 0 (31/32) (.split 1 (147/16) (.split 0 (31/64) (.split 1 (273/32) (.lems [(-15575/1048576, 2207/4096, 4), (-7787/524288, 1/1048576, 0), (1, 1915/4096, 1)]) (.lems [(-1801/131072, 525/1024, 4), (-14407/1048576, 1/1048576, 0), (1, 463/1024, 1)])) (.split 1 (273/32) (.lems [(-11829/262144, 561/1024, 4), (-47315/1048576, 1/1048576, 0), (1, 121/256, 1)]) (.lems [(-43691/1048576, 2129/4096, 4), (-21845/524288, 1/1048576, 0), (1, 935/2048, 1)]))) (.split 0 (31/64) (.lems [(-12955/1048576, 1967/4096, 4), (-6477/524288, 1/1048576, 0), (1, 1769/4096, 1)]) (.split 1 (315/32) (.lems [(-20295/524288, 2031/4096, 4), (-40589/1048576, 1/1048576, 0), (1, 905/2048, 1)]) (.lems [(-2369/65536, 1947/4096, 4), (-37903/1048576, 1/1048576, 0), (1, 439/1024, 1)])))) (.split 1 (147/16) (.split 0 (93/64) (.split 1 (273/32) (.lems [(-19975/262144, 571/1024, 4), (-79899/1048576, 1/1048576, 0), (1, 1957/4096, 1)]) (.lems [(-2301/32768, 2159/4096, 4), (-73631/1048576, 1/1048576, 0), (1, 59/128, 1)])) (.split 1 (273/32) (.lems [(-113399/1048576, 291/512, 4), (-56699/524288, 1/1048576, 0), (1, 495/1024, 1)]) (.lems [(-52139/524288, 137/256, 4), (-104277/1048576, 1/1048576, 0), (1, 1907/4096, 1)]))) (.split 0 (93/64) (.split 1 (315/32) (.lems [(-34149/524288, 2055/4096, 4), (-68297/1048576, 1/1048576, 0), (1, 1825/4096, 1)]) (.lems [(-15925/262144, 983/2048, 4), (-63699/1048576, 1/1048576, 0), (1, 1769/4096, 1)])) (.split 1 (315/32) (.lems [(-48281/524288, 2081/4096, 4), (-96561/1048576, 1/1048576, 0), (1, 1841/4096, 1)]) (.lems [(-44971/524288, 1987/4096, 4), (-89941/1048576, 1/1048576, 0), (1, 891/2048, 1)]))))))

theorem cjs04_part_32 : CjBoxSupCert (cjs04Th (0, 21/4, 2)) (cjs04Th (31/16, 21/2, 5/2)) :=
  cjs04_sound cjs04T_32 _ _ (by decide +kernel)

/-- Certificate part 33. -/
def cjs04T_33 : Cjs04T :=
  (.split 1 (63/8) (.split 0 (93/32) (.split 1 (105/16) (.split 0 (155/64) (.split 1 (189/32) (.split 0 (279/128) (.split 1 (357/64) (.split 2 (9/4) (.lems [(-231/272, 41/272, 0), (-57181/262144, 2812627/4456448, 0), (-228723/1048576, 1/1048576, 0), (1, 2511/4096, 1)]) (.lems [(-231/304, 73/304, 0), (-29199/131072, 1337571/2490368, 0), (-233591/1048576, 1/1048576, 0), (1, 315/512, 1)])) (.split 2 (9/4) (.lems [(-245/272, 27/272, 0), (-211681/1048576, 12457743/17825792, 0), (-6615/32768, 1/1048576, 0), (1, 303/512, 1)]) (.lems [(-245/304, 59/304, 0), (-215415/1048576, 11963435/19922944, 0), (-107707/524288, 1/1048576, 0), (1, 1215/2048, 1)]))) (.split 1 (357/64) (.split 2 (9/4) (.lems [(-231/272, 41/272, 0), (-261073/1048576, 10700575/17825792, 0), (-16317/65536, 1/1048576, 0), (1, 2553/4096, 1)]) (.lems [(-231/304, 73/304, 0), (-66953/262144, 2512597/4980736, 0), (-267811/1048576, 1/1048576, 0), (1, 1285/2048, 1)])) (.split 2 (9/4) (.lems [(-245/272, 27/272, 0), (-120379/524288, 5981717/8912896, 0), (-240757/1048576, 1/1048576, 0), (1, 2459/4096, 1)]) (.lems [(-245/304, 59/304, 0), (-245827/1048576, 11385607/19922944, 0), (-122913/524288, 1/1048576, 0), (1, 1235/2048, 1)])))) (.split 0 (279/128) (.split 1 (399/64) (.split 2 (9/4) (.lems [(-259/272, 13/272, 0), (-197291/1048576, 13619877/17825792, 0), (-98645/524288, 1/1048576, 0), (1, 587/1024, 1)]) (.lems [(-259/304, 45/304, 0), (-200241/1048576, 13169245/19922944, 0), (-12515/65536, 1/1048576, 0), (1, 2351/4096, 1)])) (.split 2 (9/4) (.lems [(-184929/1048576, 1503/2048, 4), (-5779/32768, 1/1048576, 0), (1, 285/512, 1)]) (.lems [(-273/304, 31/304, 0), (-187311/1048576, 14332419/19922944, 0), (-93655/524288, 1/1048576, 0), (1, 1141/2048, 1)]))) (.split 1 (399/64) (.split 2 (9/4) (.lems [(-259/272, 13/272, 0), (-223799/1048576, 13169241/17825792, 0), (-111899/524288, 1/1048576, 0), (1, 2377/4096, 1)]) (.lems [(-259/304, 45/304, 0), (-227747/1048576, 12646631/19922944, 0), (-113873/524288, 1/1048576, 0), (1, 149/256, 1)])) (.lems [(-91/96, 5/96, 0), (-210901/1048576, 2349185/3145728, 0), (-52725/262144, 1/1048576, 0), (1, 2307/4096, 1)])))) (.split 1 (189/32) (.split 0 (341/128) (.split 1 (357/64) (.lems [(-77/96, 19/96, 0), (-149815/524288, 812123/1572864, 0), (-299629/1048576, 1/1048576, 0), (1, 653/1024, 1)]) (.lems [(-245/288, 43/288, 0), (-137193/524288, 2779343/4718592, 0), (-274385/1048576, 1/1048576, 0), (1, 2505/4096, 1)])) (.split 1 (357/64) (.lems [(-77/96, 19/96, 0), (-168689/524288, 755501/1572864, 0), (-337377/1048576, 1/1048576, 0), (1, 1335/2048, 1)]) (.lems [(-245/288, 43/288, 0), (-153597/524288, 2631707/4718592, 0), (-307193/1048576, 1/1048576, 0), (1, 2549/4096, 1)]))) (.split 0 (341/128) (.split 1 (399/64) (.lems [(-259/288, 29/288, 0), (-253785/1048576, 6202847/9437184, 0), (-31723/131072, 1/1048576, 0), (1, 1207/2048, 1)]) (.lems [(-91/96, 5/96, 0), (-118255/524288, 1136179/1572864, 0), (-236509/1048576, 1/1048576, 0), (1, 2335/4096, 1)])) (.split 1 (399/64) (.lems [(-259/288, 29/288, 0), (-283025/1048576, 5939687/9437184, 0), (-17689/65536, 1/1048576, 0), (1, 1225/2048, 1)]) (.lems [(-91/96, 5/96, 0), (-131507/524288, 1096423/1572864, 0), (-263013/1048576, 1/1048576, 0), (1, 2365/4096, 1)]))))) (.split 0 (155/64) (.split 1 (231/32) (.split 0 (279/128) (.lems [(-170157/1048576, 1405/2048, 4), (-42539/262144, 1/1048576, 0), (1, 1095/2048, 1)]) (.lems [(-192341/1048576, 1435/2048, 4), (-48085/262144, 1/1048576, 0), (1, 2211/4096, 1)])) (.split 0 (279/128) (.lems [(-38249/262144, 1275/2048, 4), (-152995/1048576, 1/1048576, 0), (1, 2087/4096, 1)]) (.lems [(-172533/1048576, 2587/4096, 4), (-43133/262144, 1/1048576, 0), (1, 2103/4096, 1)]))) (.split 1 (231/32) (.split 0 (341/128) (.split 1 (441/64) (.lems [(-287/288, 1/288, 0), (-55433/262144, 3041/4096, 4), (-221731/1048576, 1/1048576, 0), (1, 2265/4096, 1)]) (.lems [(-104449/524288, 2845/4096, 4), (-208897/1048576, 1/1048576, 0), (1, 2203/4096, 1)])) (.split 1 (441/64) (.lems [(-287/288, 1/288, 0), (-246053/1048576, 7189939/9437184, 0), (-61513/262144, 1/1048576, 0), (1, 1145/2048, 1)]) (.lems [(-231421/1048576, 2909/4096, 4), (-57855/262144, 1/1048576, 0), (1, 139/256, 1)]))) (.split 0 (341/128) (.lems [(-48115/262144, 2627/4096, 4), (-192459/1048576, 1/1048576, 0), (1, 265/512, 1)]) (.lems [(-212801/1048576, 2669/4096, 4), (-3325/16384, 1/1048576, 0), (1, 2137/4096, 1)]))))) (.split 1 (105/16) (.split 0 (217/64) (.split 1 (189/32) (.split 0 (403/128) (.split 1 (357/64) (.lems [(-77/96, 19/96, 0), (-189097/524288, 694277/1572864, 0), (-378193/1048576, 1/1048576, 0), (1, 2737/4096, 1)]) (.lems [(-245/288, 43/288, 0), (-341955/1048576, 4950565/9437184, 0), (-170977/524288, 1/1048576, 0), (1, 2599/4096, 1)])) (.split 1 (357/64) (.lems [(-77/96, 19/96, 0), (-422977/1048576, 1254205/3145728, 0), (-6609/16384, 1/1048576, 0), (1, 2815/4096, 1)]) (.lems [(-245/288, 43/288, 0), (-189533/524288, 2308283/4718592, 0), (-379065/1048576, 1/1048576, 0), (1, 2655/4096, 1)]))) (.split 0 (403/128) (.split 1 (399/64) (.lems [(-259/288, 29/288, 0), (-156811/524288, 2832157/4718592, 0), (-313621/1048576, 1/1048576, 0), (1, 2489/4096, 1)]) (.lems [(-91/96, 5/96, 0), (-290517/1048576, 2110337/3145728, 0), (-72629/262144, 1/1048576, 0), (1, 2397/4096, 1)])) (.split 1 (399/64) (.lems [(-259/288, 29/288, 0), (-345785/1048576, 5374847/9437184, 0), (-43223/131072, 1/1048576, 0), (1, 633/1024, 1)]) (.lems [(-91/96, 5/96, 0), (-79785/262144, 506117/786432, 0), (-319139/1048576, 1/1048576, 0), (1, 2431/4096, 1)])))) (.split 1 (189/32) (.split 0 (465/128) (.split 1 (357/64) (.lems [(-77/96, 19/96, 0), (-118293/262144, 275905/786432, 0), (-473171/1048576, 1/1048576, 0), (1, 2909/4096, 1)]) (.lems [(-245/288, 43/288, 0), (-419081/1048576, 4256431/9437184, 0), (-52385/131072, 1/1048576, 0), (1, 85/128, 1)])) (.lems [(-119/144, 25/144, 0), (-30823/65536, 210017/589824, 0), (-493167/1048576, 1/1048576, 0), (1, 1449/2048, 1)])) (.split 0 (465/128) (.split 1 (399/64) (.lems [(-259/288, 29/288, 0), (-189891/524288, 2534437/4718592, 0), (-379781/1048576, 1/1048576, 0), (1, 645/1024, 1)]) (.lems [(-91/96, 5/96, 0), (-43629/131072, 241849/393216, 0), (-349031/1048576, 1/1048576, 0), (1, 2469/4096, 1)])) (.lems [(-133/144, 11/144, 0), (-397101/1048576, 5142379/9437184, 0), (-99275/262144, 1/1048576, 0), (1, 321/512, 1)])))) (.split 0 (217/64) (.split 1 (231/32) (.split 0 (403/128) (.split 1 (441/64) (.lems [(-287/288, 1/288, 0), (-135569/524288, 3482087/4718592, 0), (-271137/1048576, 1/1048576, 0), (1, 2317/4096, 1)]) (.lems [(-63637/262144, 745/1024, 4), (-254547/1048576, 1/1048576, 0), (1, 2247/4096, 1)])) (.split 1 (441/64) (.lems [(-287/288, 1/288, 0), (-297063/1048576, 6730849/9437184, 0), (-148531/524288, 1/1048576, 0), (1, 2345/4096, 1)]) (.lems [(-34791/131072, 96281/131072, 0), (-278327/1048576, 1/1048576, 0), (1, 2271/4096, 1)]))) (.split 0 (403/128) (.lems [(-116791/524288, 679/1024, 4), (-233581/1048576, 1/1048576, 0), (1, 2155/4096, 1)]) (.lems [(-127417/524288, 1383/2048, 4), (-254833/1048576, 1/1048576, 0), (1, 1087/2048, 1)]))) (.split 1 (231/32) (.split 0 (465/128) (.split 1 (441/64) (.lems [(-287/288, 1/288, 0), (-20245/65536, 405571/589824, 0), (-323919/1048576, 1/1048576, 0), (1, 297/512, 1)]) (.lems [(-302821/1048576, 745755/1048576, 0), (-75705/262144, 1/1048576, 0), (1, 287/512, 1)])) (.lems [(-169723/524288, 354565/524288, 0), (-339445/1048576, 1/1048576, 0), (1, 2365/4096, 1)])) (.split 0 (465/128) (.lems [(-138295/524288, 2821/4096, 4), (-276589/1048576, 1/1048576, 0), (1, 1097/2048, 1)]) (.lems [(-298887/1048576, 2883/4096, 4), (-149443/524288, 1/1048576, 0), (1, 2215/4096, 1)])))))) (.split 0 (93/32) (.split 1 (147/16) (.split 0 (155/64) (.split 1 (273/32) (.lems [(-147893/1048576, 297/512, 4), (-36973/262144, 1/1048576, 0), (1, 2005/4096, 1)]) (.lems [(-265/2048, 557/1024, 4), (-135679/1048576, 1/1048576, 0), (1, 1927/4096, 1)])) (.split 1 (273/32) (.lems [(-91739/524288, 2429/4096, 4), (-183477/1048576, 1/1048576, 0), (1, 2031/4096, 1)]) (.lems [(-83949/524288, 2267/4096, 4), (-167897/1048576, 1/1048576, 0), (1, 487/1024, 1)]))) (.split 0 (155/64) (.split 1 (315/32) (.lems [(-15677/131072, 2109/4096, 4), (-125415/1048576, 1/1048576, 0), (1, 929/2048, 1)]) (.lems [(-58327/524288, 2009/4096, 4), (-116653/1048576, 1/1048576, 0), (1, 449/1024, 1)])) (.split 1 (315/32) (.lems [(-38725/262144, 1069/2048, 4), (-154899/1048576, 1/1048576, 0), (1, 1875/4096, 1)]) (.lems [(-143863/1048576, 127/256, 4), (-71931/524288, 1/1048576, 0), (1, 1811/4096, 1)])))) (.split 1 (147/16) (.split 0 (217/64) (.split 1 (273/32) (.lems [(-220263/1048576, 2489/4096, 4), (-110131/524288, 1/1048576, 0), (1, 2059/4096, 1)]) (.lems [(-200999/1048576, 2309/4096, 4), (-100499/524288, 1/1048576, 0), (1, 985/2048, 1)])) (.split 1 (273/32) (.split 0 (465/128) (.lems [(-124359/524288, 2539/4096, 4), (-248717/1048576, 1/1048576, 0), (1, 1041/2048, 1)]) (.lems [(-134067/524288, 2575/4096, 4), (-268133/1048576, 1/1048576, 0), (1, 1049/2048, 1)])) (.lems [(-58765/262144, 2355/4096, 4), (-235059/1048576, 1/1048576, 0), (1, 997/2048, 1)]))) (.split 0 (217/64) (.split 1 (315/32) (.lems [(-185055/1048576, 2169/4096, 4), (-92527/524288, 1/1048576, 0), (1, 1893/4096, 1)]) (.lems [(-171597/1048576, 2057/4096, 4), (-42899/262144, 1/1048576, 0), (1, 913/2048, 1)])) (.split 1 (315/32) (.lems [(-215931/1048576, 2203/4096, 4), (-107965/524288, 1/1048576, 0), (1, 1913/4096, 1)]) (.lems [(-199889/1048576, 1041/2048, 4), (-12493/65536, 1/1048576, 0), (1, 921/2048, 1)]))))))

theorem cjs04_part_33 : CjBoxSupCert (cjs04Th (31/16, 21/4, 2)) (cjs04Th (31/8, 21/2, 5/2)) :=
  cjs04_sound cjs04T_33 _ _ (by decide +kernel)

/-- Certificate part 34. -/
def cjs04T_34 : Cjs04T :=
  (.split 1 (21/4) (.split 0 (93/16) (.split 1 (21/8) (.split 0 (155/32) (.split 1 (21/16) (.split 0 (279/64) (.lems [(-7/72, 911/2048, 3), (1, 911/2048, 1)]) (.lems [(-7/72, 1669/4096, 3), (1, 1669/4096, 1)])) (.split 0 (279/64) (.split 1 (63/32) (.lems [(-35/144, 485/1024, 3), (1, 485/1024, 1)]) (.lems [(-49/144, 1045/2048, 3), (1, 1045/2048, 1)])) (.lems [(-7/24, 1831/4096, 3), (1, 1831/4096, 1)]))) (.split 1 (21/16) (.split 0 (341/64) (.lems [(-7/72, 1535/4096, 3), (1, 1535/4096, 1)]) (.lems [(-7/72, 1419/4096, 3), (1, 1419/4096, 1)])) (.split 0 (341/64) (.lems [(-7/24, 419/1024, 3), (1, 419/1024, 1)]) (.lems [(-7/24, 771/2048, 3), (1, 771/2048, 1)])))) (.split 0 (155/32) (.split 1 (63/16) (.split 0 (279/64) (.split 1 (105/32) (.lems [(-7/16, 9/16, 0), (1, 2313/4096, 1)]) (.lems [(-77/144, 67/144, 0), (1, 2631/4096, 1)])) (.split 1 (105/32) (.lems [(-7/16, 525/1024, 3), (1, 525/1024, 1)]) (.lems [(-77/144, 67/144, 0), (1, 1193/2048, 1)]))) (.split 0 (279/64) (.split 1 (147/32) (.lems [(-91/144, 53/144, 0), (1, 765/1024, 1)]) (.split 0 (527/128) (.lems [(-35/48, 13/48, 0), (1, 1841/2048, 1)]) (.lems [(-35/48, 13/48, 0), (1, 3531/4096, 1)]))) (.split 1 (147/32) (.lems [(-91/144, 53/144, 0), (1, 2783/4096, 1)]) (.lems [(-35/48, 13/48, 0), (1, 1653/2048, 1)])))) (.split 1 (63/16) (.split 0 (341/64) (.split 1 (105/32) (.lems [(-7/16, 1913/4096, 3), (1, 1913/4096, 1)]) (.lems [(-77/144, 67/144, 0), (1, 2165/4096, 1)])) (.lems [(-35/72, 231/512, 3), (1, 231/512, 1)])) (.split 0 (341/64) (.split 1 (147/32) (.lems [(-91/144, 53/144, 0), (1, 2525/4096, 1)]) (.lems [(-35/48, 13/48, 0), (1, 377/512, 1)])) (.split 1 (147/32) (.lems [(-91/144, 53/144, 0), (1, 1145/2048, 1)]) (.lems [(-35/48, 13/48, 0), (1, 2741/4096, 1)])))))) (.split 1 (21/8) (.split 0 (217/32) (.split 1 (21/16) (.lems [(-7/72, 1271/4096, 3), (1, 1271/4096, 1)]) (.lems [(-7/24, 343/1024, 3), (1, 343/1024, 1)])) (.split 1 (21/16) (.lems [(-7/72, 139/512, 3), (1, 139/512, 1)]) (.lems [(-7/24, 1191/4096, 3), (1, 1191/4096, 1)]))) (.split 0 (217/32) (.split 1 (63/16) (.split 0 (403/64) (.lems [(-35/72, 423/1024, 3), (1, 423/1024, 1)]) (.lems [(-35/72, 1555/4096, 3), (1, 1555/4096, 1)])) (.split 0 (403/64) (.lems [(-49/72, 23/72, 0), (1, 1133/2048, 1)]) (.lems [(-49/72, 23/72, 0), (1, 1029/2048, 1)]))) (.split 1 (63/16) (.split 0 (465/64) (.lems [(-35/72, 359/1024, 3), (1, 359/1024, 1)]) (.lems [(-35/72, 333/1024, 3), (1, 333/1024, 1)])) (.split 0 (465/64) (.lems [(-49/72, 23/72, 0), (1, 469/1024, 1)]) (.lems [(-49/72, 23/72, 0), (1, 429/1024, 1)])))))) (.split 0 (93/16) (.split 1 (63/8) (.split 0 (155/32) (.split 1 (105/16) (.split 0 (279/64) (.split 1 (189/32) (.split 0 (527/128) (.lems [(-119/144, 25/144, 0), (-275191/524288, 1422673/4718592, 0), (-550381/1048576, 1/1048576, 0), (1, 3015/4096, 1)]) (.lems [(-119/144, 25/144, 0), (-620563/1048576, 2213717/9437184, 0), (-310281/524288, 1/1048576, 0), (1, 397/512, 1)])) (.split 0 (527/128) (.lems [(-133/144, 11/144, 0), (-216367/524288, 2410841/4718592, 0), (-432733/1048576, 1/1048576, 0), (1, 2621/4096, 1)]) (.lems [(-133/144, 11/144, 0), (-3679/8192, 34985/73728, 0), (-470911/1048576, 1/1048576, 0), (1, 335/512, 1)]))) (.split 1 (189/32) (.split 0 (589/128) (.lems [(-252905/262144, 9239/262144, 0), (-1011619/1048576, 1/1048576, 0), (-119/144, 1305787/9437184, 0), (-180361/262144, 326447/2359296, 0), (-721443/1048576, 1/1048576, 0), (1, 1723/2048, 1)]) (.lems [(-119/144, 25/144, 0), (1, 967/1024, 1)])) (.split 0 (589/128) (.lems [(-133/144, 11/144, 0), (-512275/1048576, 4105813/9437184, 0), (-256137/524288, 1/1048576, 0), (1, 687/1024, 1)]) (.lems [(-133/144, 11/144, 0), (-278891/524288, 1848125/4718592, 0), (-557781/1048576, 1/1048576, 0), (1, 707/1024, 1)])))) (.split 0 (279/64) (.split 1 (231/32) (.split 0 (527/128) (.lems [(-91737/262144, 170407/262144, 0), (-366947/1048576, 1/1048576, 0), (1, 2397/4096, 1)]) (.lems [(-197785/524288, 326503/524288, 0), (-395569/1048576, 1/1048576, 0), (1, 2431/4096, 1)])) (.split 0 (527/128) (.lems [(-321769/1048576, 726807/1048576, 0), (-40221/131072, 1/1048576, 0), (1, 1119/2048, 1)]) (.lems [(-86321/262144, 175823/262144, 0), (-345283/1048576, 1/1048576, 0), (1, 2261/4096, 1)]))) (.split 1 (231/32) (.split 0 (589/128) (.lems [(-106365/262144, 155779/262144, 0), (-425459/1048576, 1/1048576, 0), (1, 2469/4096, 1)]) (.lems [(-456805/1048576, 591771/1048576, 0), (-114201/262144, 1/1048576, 0), (1, 1255/2048, 1)])) (.split 0 (589/128) (.lems [(-369487/1048576, 679089/1048576, 0), (-184743/524288, 1/1048576, 0), (1, 1143/2048, 1)]) (.lems [(-197221/524288, 327067/524288, 0), (-394441/1048576, 1/1048576, 0), (1, 289/512, 1)]))))) (.split 1 (105/16) (.split 0 (341/64) (.split 1 (189/32) (.lems [(-119/144, 25/144, 0), (1, 3639/4096, 1)]) (.lems [(-133/144, 11/144, 0), (-79697/131072, 372263/1179648, 0), (-637575/1048576, 1/1048576, 0), (1, 373/512, 1)])) (.split 1 (189/32) (.lems [(-119/144, 25/144, 0), (1, 1669/2048, 1)]) (.lems [(-133/144, 11/144, 0), (-793563/1048576, 1574221/9437184, 0), (-396781/524288, 1/1048576, 0), (1, 3361/4096, 1)]))) (.split 0 (341/64) (.split 1 (231/32) (.split 0 (651/128) (.lems [(-30615/65536, 34921/65536, 0), (-489839/1048576, 1/1048576, 0), (1, 2555/4096, 1)]) (.lems [(-524871/1048576, 523705/1048576, 0), (-262435/524288, 1/1048576, 0), (1, 1303/2048, 1)])) (.split 0 (651/128) (.lems [(-210113/524288, 314175/524288, 0), (-420225/1048576, 1/1048576, 0), (1, 2341/4096, 1)]) (.lems [(-446925/1048576, 601651/1048576, 0), (-111731/262144, 1/1048576, 0), (1, 2371/4096, 1)]))) (.split 1 (231/32) (.lems [(-145527/262144, 116617/262144, 0), (-582107/1048576, 1/1048576, 0), (1, 2695/4096, 1)]) (.lems [(-244463/524288, 279825/524288, 0), (-488925/1048576, 1/1048576, 0), (1, 2421/4096, 1)]))))) (.split 0 (155/32) (.split 1 (147/16) (.split 0 (279/64) (.split 1 (273/32) (.split 0 (527/128) (.lems [(-287933/1048576, 1307/2048, 4), (-71983/262144, 1/1048576, 0), (1, 1057/2048, 1)]) (.lems [(-308137/1048576, 2655/4096, 4), (-38517/131072, 1/1048576, 0), (1, 2131/4096, 1)])) (.lems [(-270169/1048576, 1203/2048, 4), (-33771/131072, 1/1048576, 0), (1, 505/1024, 1)])) (.split 1 (273/32) (.split 0 (589/128) (.lems [(-328773/1048576, 675/1024, 4), (-82193/262144, 1/1048576, 0), (1, 2149/4096, 1)]) (.lems [(-174935/524288, 349353/524288, 0), (-349869/1048576, 1/1048576, 0), (1, 271/512, 1)])) (.lems [(-153215/524288, 2463/4096, 4), (-306429/1048576, 1/1048576, 0), (1, 2047/4096, 1)]))) (.split 0 (279/64) (.split 1 (315/32) (.lems [(-247581/1048576, 35/64, 4), (-61895/262144, 1/1048576, 0), (1, 1933/4096, 1)]) (.lems [(-228773/1048576, 1055/2048, 4), (-57193/262144, 1/1048576, 0), (1, 929/2048, 1)])) (.split 1 (315/32) (.lems [(-280067/1048576, 2279/4096, 4), (-140033/524288, 1/1048576, 0), (1, 1955/4096, 1)]) (.lems [(-16143/65536, 2139/4096, 4), (-258287/1048576, 1/1048576, 0), (1, 469/1024, 1)])))) (.split 1 (147/16) (.split 0 (341/64) (.split 1 (273/32) (.split 0 (651/128) (.lems [(-371459/1048576, 677117/1048576, 0), (-185729/524288, 1/1048576, 0), (1, 547/1024, 1)]) (.lems [(-196789/524288, 327499/524288, 0), (-393577/1048576, 1/1048576, 0), (1, 2209/4096, 1)])) (.lems [(-343963/1048576, 2527/4096, 4), (-171981/524288, 1/1048576, 0), (1, 2077/4096, 1)])) (.split 1 (273/32) (.split 0 (713/128) (.lems [(-208133/524288, 316155/524288, 0), (-416265/1048576, 1/1048576, 0), (1, 1115/2048, 1)]) (.lems [(-439571/1048576, 609005/1048576, 0), (-219785/524288, 1/1048576, 0), (1, 2253/4096, 1)])) (.split 0 (713/128) (.lems [(-373035/1048576, 2581/4096, 4), (-186517/524288, 1/1048576, 0), (1, 525/1024, 1)]) (.lems [(-392893/1048576, 655683/1048576, 0), (-98223/262144, 1/1048576, 0), (1, 2117/4096, 1)])))) (.split 0 (341/64) (.split 1 (315/32) (.lems [(-156729/524288, 2323/4096, 4), (-313457/1048576, 1/1048576, 0), (1, 989/2048, 1)]) (.lems [(-288477/1048576, 2171/4096, 4), (-72119/262144, 1/1048576, 0), (1, 947/2048, 1)])) (.split 1 (315/32) (.lems [(-86959/262144, 1185/2048, 4), (-347835/1048576, 1/1048576, 0), (1, 1001/2048, 1)]) (.lems [(-319389/1048576, 2205/4096, 4), (-79847/262144, 1/1048576, 0), (1, 957/2048, 1)])))))) (.split 1 (63/8) (.split 0 (217/32) (.split 1 (105/16) (.split 0 (403/64) (.split 1 (189/32) (.lems [(-119/144, 25/144, 0), (1, 3047/4096, 1)]) (.lems [(-133/144, 11/144, 0), (1, 469/512, 1)])) (.lems [(-7/8, 1/8, 0), (1, 1545/2048, 1)])) (.split 0 (403/64) (.split 1 (231/32) (.lems [(-670985/1048576, 377591/1048576, 0), (-83873/131072, 1/1048576, 0), (1, 2849/4096, 1)]) (.lems [(-549317/1048576, 499259/1048576, 0), (-137329/262144, 1/1048576, 0), (1, 2497/4096, 1)])) (.split 1 (231/32) (.lems [(-786433/1048576, 262143/1048576, 0), (-786431/1048576, 1/524288, 0), (1, 3087/4096, 1)]) (.lems [(-154057/262144, 108087/262144, 0), (-616227/1048576, 1/1048576, 0), (1, 1295/2048, 1)])))) (.split 1 (105/16) (.split 0 (465/64) (.lems [(-7/8, 1/8, 0), (1, 2811/4096, 1)]) (.lems [(-7/8, 1/8, 0), (1, 2551/4096, 1)])) (.split 0 (465/64) (.split 1 (231/32) (.lems [(-1028591/1048576, 19985/1048576, 0), (-514295/524288, 1/1048576, 0), (1, 1891/2048, 1)]) (.lems [(-692377/1048576, 356199/1048576, 0), (-86547/131072, 1/1048576, 0), (1, 677/1024, 1)])) (.split 1 (231/32) (.lems [(1, 1781/2048, 1)]) (.lems [(-783149/1048576, 265427/1048576, 0), (-195787/262144, 1/1048576, 0), (1, 717/1024, 1)]))))) (.split 0 (217/32) (.split 1 (147/16) (.split 0 (403/64) (.split 1 (273/32) (.lems [(-237901/524288, 286387/524288, 0), (-475801/1048576, 1/1048576, 0), (1, 2291/4096, 1)]) (.lems [(-13233/32768, 19535/32768, 0), (-423455/1048576, 1/1048576, 0), (1, 2143/4096, 1)])) (.split 1 (273/32) (.lems [(-263419/524288, 260869/524288, 0), (-526837/1048576, 1/1048576, 0), (1, 1173/2048, 1)]) (.lems [(-465801/1048576, 582775/1048576, 0), (-58225/131072, 1/1048576, 0), (1, 2181/4096, 1)]))) (.split 0 (403/64) (.split 1 (315/32) (.lems [(-95823/262144, 2423/4096, 4), (-383291/1048576, 1/1048576, 0), (1, 507/1024, 1)]) (.lems [(-175539/524288, 1121/2048, 4), (-351077/1048576, 1/1048576, 0), (1, 967/2048, 1)])) (.split 1 (315/32) (.lems [(-13123/32768, 19645/32768, 0), (-419935/1048576, 1/1048576, 0), (1, 257/512, 1)]) (.lems [(-191803/524288, 2281/4096, 4), (-383605/1048576, 1/1048576, 0), (1, 489/1024, 1)])))) (.split 1 (147/16) (.split 0 (465/64) (.split 1 (273/32) (.lems [(-72703/131072, 58369/131072, 0), (-581623/1048576, 1/1048576, 0), (1, 2409/4096, 1)]) (.lems [(-510215/1048576, 538361/1048576, 0), (-255107/524288, 1/1048576, 0), (1, 2223/4096, 1)])) (.split 1 (273/32) (.lems [(-160283/262144, 101861/262144, 0), (-641131/1048576, 1/1048576, 0), (1, 621/1024, 1)]) (.lems [(-69629/131072, 61443/131072, 0), (-557031/1048576, 1/1048576, 0), (1, 2269/4096, 1)]))) (.split 0 (465/64) (.split 1 (315/32) (.lems [(-457895/1048576, 590681/1048576, 0), (-228947/524288, 1/1048576, 0), (1, 1043/2048, 1)]) (.lems [(-417043/1048576, 2325/4096, 4), (-208521/524288, 1/1048576, 0), (1, 1979/4096, 1)])) (.split 1 (315/32) (.lems [(-497321/1048576, 551255/1048576, 0), (-62165/131072, 1/1048576, 0), (1, 2119/4096, 1)]) (.lems [(-451471/1048576, 597105/1048576, 0), (-225735/524288, 1/1048576, 0), (1, 2003/4096, 1)]))))))))

theorem cjs04_part_34 : CjBoxSupCert (cjs04Th (31/8, 0, 2)) (cjs04Th (31/4, 21/2, 5/2)) :=
  cjs04_sound cjs04T_34 _ _ (by decide +kernel)

/-- Certificate part 35. -/
def cjs04T_35 : Cjs04T :=
  (.split 0 (93/8) (.split 1 (21/4) (.split 0 (155/16) (.split 1 (21/8) (.split 0 (279/32) (.split 1 (21/16) (.lems [(-7/72, 987/4096, 3), (1, 987/4096, 1)]) (.lems [(-7/24, 525/2048, 3), (1, 525/2048, 1)])) (.split 1 (21/16) (.lems [(-7/72, 887/4096, 3), (1, 887/4096, 1)]) (.lems [(-7/24, 937/4096, 3), (1, 937/4096, 1)]))) (.split 0 (279/32) (.split 1 (63/16) (.lems [(-35/72, 75/256, 3), (1, 75/256, 1)]) (.split 0 (527/64) (.lems [(-49/72, 23/72, 0), (1, 197/512, 1)]) (.lems [(-49/72, 23/72, 0), (1, 1455/4096, 1)]))) (.split 1 (63/16) (.lems [(-35/72, 33/128, 3), (1, 33/128, 1)]) (.lems [(-49/72, 325/1024, 3), (1, 325/1024, 1)])))) (.split 1 (21/8) (.split 0 (341/32) (.split 1 (21/16) (.lems [(-7/72, 201/1024, 3), (1, 201/1024, 1)]) (.lems [(-7/24, 423/2048, 3), (1, 423/2048, 1)])) (.split 1 (21/16) (.lems [(-7/72, 735/4096, 3), (1, 735/4096, 1)]) (.lems [(-7/24, 385/2048, 3), (1, 385/2048, 1)]))) (.split 0 (341/32) (.split 1 (63/16) (.lems [(-35/72, 943/4096, 3), (1, 943/4096, 1)]) (.lems [(-49/72, 1135/4096, 3), (1, 1135/4096, 1)])) (.split 1 (63/16) (.lems [(-35/72, 425/2048, 3), (1, 425/2048, 1)]) (.lems [(-49/72, 503/2048, 3), (1, 503/2048, 1)]))))) (.split 0 (155/16) (.split 1 (63/8) (.split 0 (279/32) (.split 1 (105/16) (.lems [(-7/8, 1/8, 0), (1, 551/1024, 1)]) (.split 0 (527/64) (.lems [(1, 437/512, 1)]) (.lems [(1, 1609/2048, 1)]))) (.split 1 (105/16) (.lems [(-7/8, 1/8, 0), (1, 457/1024, 1)]) (.split 0 (589/64) (.lems [(1, 1475/2048, 1)]) (.lems [(1, 2695/4096, 1)])))) (.split 0 (279/32) (.split 1 (147/16) (.split 0 (527/64) (.split 1 (273/32) (.lems [(-706847/1048576, 341729/1048576, 0), (-353423/524288, 1/1048576, 0), (1, 1287/2048, 1)]) (.lems [(-606693/1048576, 441883/1048576, 0), (-151673/262144, 1/1048576, 0), (1, 2321/4096, 1)])) (.split 1 (273/32) (.lems [(-781243/1048576, 267333/1048576, 0), (-390621/524288, 1/1048576, 0), (1, 2687/4096, 1)]) (.lems [(-659787/1048576, 388789/1048576, 0), (-329893/524288, 1/1048576, 0), (1, 2381/4096, 1)]))) (.split 0 (527/64) (.split 1 (315/32) (.lems [(-538401/1048576, 510175/1048576, 0), (-16825/32768, 1/1048576, 0), (1, 1077/2048, 1)]) (.lems [(-243491/524288, 280797/524288, 0), (-486981/1048576, 1/1048576, 0), (1, 2029/4096, 1)])) (.split 1 (315/32) (.lems [(-581359/1048576, 467217/1048576, 0), (-290679/524288, 1/1048576, 0), (1, 2193/4096, 1)]) (.lems [(-261843/524288, 262445/524288, 0), (-523685/1048576, 1/1048576, 0), (1, 2057/4096, 1)])))) (.split 1 (147/16) (.split 0 (589/64) (.lems [(-48785/65536, 16751/65536, 0), (-780559/1048576, 1/1048576, 0), (1, 2607/4096, 1)]) (.lems [(-107321/131072, 23751/131072, 0), (-858567/1048576, 1/1048576, 0), (1, 1365/2048, 1)])) (.split 0 (589/64) (.split 1 (315/32) (.lems [(-313241/524288, 211047/524288, 0), (-626481/1048576, 1/1048576, 0), (1, 2237/4096, 1)]) (.lems [(-35107/65536, 30429/65536, 0), (-561711/1048576, 1/1048576, 0), (1, 261/512, 1)])) (.split 1 (315/32) (.lems [(-337067/524288, 187221/524288, 0), (-674133/1048576, 1/1048576, 0), (1, 2285/4096, 1)]) (.lems [(-300607/524288, 223681/524288, 0), (-601213/1048576, 1/1048576, 0), (1, 265/512, 1)])))))) (.split 1 (63/8) (.split 0 (341/32) (.split 1 (105/16) (.lems [(-7/8, 1/8, 0), (1, 385/1024, 1)]) (.lems [(1, 2347/4096, 1)])) (.split 1 (105/16) (.lems [(-7/8, 1/8, 0), (1, 165/512, 1)]) (.lems [(1, 489/1024, 1)]))) (.split 0 (341/32) (.split 1 (147/16) (.split 0 (651/64) (.lems [(-952559/1048576, 96017/1048576, 0), (-476279/524288, 1/1048576, 0), (1, 725/1024, 1)]) (.lems [(1, 3055/4096, 1)])) (.split 0 (651/64) (.lems [(-680105/1048576, 368471/1048576, 0), (-85013/131072, 1/1048576, 0), (1, 2239/4096, 1)]) (.lems [(-363957/524288, 160331/524288, 0), (-727913/1048576, 1/1048576, 0), (1, 143/256, 1)]))) (.split 1 (147/16) (.lems [(1, 681/1024, 1)]) (.split 0 (713/64) (.lems [(-389381/524288, 134907/524288, 0), (-778761/1048576, 1/1048576, 0), (1, 2343/4096, 1)]) (.lems [(-208329/262144, 53815/262144, 0), (-833315/1048576, 1/1048576, 0), (1, 1203/2048, 1)]))))))) (.split 1 (21/4) (.split 0 (217/16) (.split 1 (21/8) (.split 0 (403/32) (.split 1 (21/16) (.lems [(-7/72, 677/4096, 3), (1, 677/4096, 1)]) (.lems [(-7/24, 707/4096, 3), (1, 707/4096, 1)])) (.split 1 (21/16) (.lems [(-7/72, 627/4096, 3), (1, 627/4096, 1)]) (.lems [(-7/24, 653/4096, 3), (1, 653/4096, 1)]))) (.split 0 (403/32) (.split 1 (63/16) (.lems [(-35/72, 387/2048, 3), (1, 387/2048, 1)]) (.lems [(-49/72, 451/2048, 3), (1, 451/2048, 1)])) (.split 1 (63/16) (.lems [(-35/72, 355/2048, 3), (1, 355/2048, 1)]) (.lems [(-49/72, 51/256, 3), (1, 51/256, 1)])))) (.split 1 (21/8) (.split 0 (465/32) (.split 1 (21/16) .s3p (.lems [(-7/24, 303/2048, 3), (1, 303/2048, 1)])) (.split 1 (21/16) .s3p (.lems [(-7/24, 283/2048, 3), (1, 283/2048, 1)]))) (.split 0 (465/32) (.split 1 (63/16) (.lems [(-35/72, 655/4096, 3), (1, 655/4096, 1)]) (.lems [(-49/72, 373/2048, 3), (1, 373/2048, 1)])) (.split 1 (63/16) (.lems [(-35/72, 609/4096, 3), (1, 609/4096, 1)]) (.lems [(-49/72, 343/2048, 3), (1, 343/2048, 1)]))))) (.split 0 (217/16) (.split 1 (63/8) (.split 0 (403/32) (.split 1 (105/16) (.lems [(-7/8, 1/8, 0), (1, 1151/4096, 1)]) (.lems [(1, 1647/4096, 1)])) (.split 1 (105/16) (.lems [(-7/8, 1/8, 0), (1, 509/2048, 1)]) (.lems [(1, 1409/4096, 1)]))) (.split 0 (403/32) (.split 1 (147/16) (.lems [(1, 1161/2048, 1)]) (.split 0 (775/64) (.lems [(-55783/65536, 9753/65536, 0), (-892527/1048576, 1/1048576, 0), (1, 155/256, 1)]) (.lems [(-239461/262144, 22683/262144, 0), (-957843/1048576, 1/1048576, 0), (1, 321/512, 1)]))) (.split 1 (147/16) (.lems [(1, 247/512, 1)]) (.lems [(1, 2653/4096, 1)])))) (.split 1 (63/8) (.split 0 (465/32) (.split 1 (105/16) (.lems [(-7/8, 1/8, 0), (1, 57/256, 1)]) (.lems [(1, 1223/4096, 1)])) (.split 1 (105/16) (.lems [(-7/8, 1/8, 0), (1, 825/4096, 1)]) (.lems [(1, 1077/4096, 1)]))) (.split 0 (465/32) (.split 1 (147/16) (.lems [(1, 1689/4096, 1)]) (.lems [(1, 1151/2048, 1)])) (.split 1 (147/16) (.lems [(1, 729/2048, 1)]) (.lems [(1, 249/512, 1)])))))))

theorem cjs04_part_35 : CjBoxSupCert (cjs04Th (31/4, 0, 2)) (cjs04Th (31/2, 21/2, 5/2)) :=
  cjs04_sound cjs04T_35 _ _ (by decide +kernel)

/-- Certificate part 36. -/
def cjs04T_36 : Cjs04T :=
  (.split 0 (93/4) (.split 0 (155/8) (.split 1 (21/4) (.split 0 (279/16) (.split 1 (21/8) .s3p (.split 0 (527/32) (.split 1 (63/16) (.lems [(-35/72, 71/512, 3), (1, 71/512, 1)]) (.lems [(-49/72, 635/4096, 3), (1, 635/4096, 1)])) (.split 1 (63/16) (.lems [(-35/72, 533/4096, 3), (1, 533/4096, 1)]) (.lems [(-49/72, 591/4096, 3), (1, 591/4096, 1)])))) (.split 1 (21/8) .s3p (.split 0 (589/32) (.split 1 (63/16) (.lems [(-35/72, 501/4096, 3), (1, 501/4096, 1)]) (.lems [(-49/72, 553/4096, 3), (1, 553/4096, 1)])) (.split 1 (63/16) .s3p (.lems [(-49/72, 519/4096, 3), (1, 519/4096, 1)]))))) (.split 0 (279/16) (.split 1 (63/8) (.split 0 (527/32) (.lems [(-35/36, 1/36, 0), (1, 845/4096, 1)]) (.lems [(-35/36, 1/36, 0), (1, 385/2048, 1)])) (.split 0 (527/32) (.split 1 (147/16) (.lems [(1, 159/512, 1)]) (.lems [(1, 863/2048, 1)])) (.split 1 (147/16) (.lems [(1, 1123/4096, 1)]) (.lems [(1, 1503/4096, 1)])))) (.split 1 (63/8) (.split 0 (589/32) (.lems [(-35/36, 1/36, 0), (1, 353/2048, 1)]) (.lems [(-35/36, 1/36, 0), (1, 163/1024, 1)])) (.split 0 (589/32) (.split 1 (147/16) (.lems [(1, 501/2048, 1)]) (.lems [(1, 1319/4096, 1)])) (.split 1 (147/16) (.lems [(1, 903/4096, 1)]) (.lems [(1, 73/256, 1)])))))) (.split 1 (21/4) (.split 0 (341/16) (.split 1 (21/8) .s3p (.split 0 (651/32) (.lems [(-7/12, 233/2048, 3), (1, 233/2048, 1)]) (.lems [(-7/12, 221/2048, 3), (1, 221/2048, 1)]))) .s3p) (.split 0 (341/16) (.split 1 (63/8) (.split 0 (651/32) (.lems [(-35/36, 1/36, 0), (1, 303/2048, 1)]) (.lems [(-35/36, 1/36, 0), (1, 283/2048, 1)])) (.split 0 (651/32) (.lems [(1, 921/4096, 1)]) (.lems [(1, 837/4096, 1)]))) (.split 1 (63/8) (.split 0 (713/32) (.lems [(-35/36, 1/36, 0), (1, 531/4096, 1)]) (.lems [(-35/36, 1/36, 0), (1, 499/4096, 1)])) (.split 0 (713/32) (.lems [(1, 383/2048, 1)]) (.lems [(1, 705/4096, 1)])))))) (.split 0 (217/8) (.split 1 (21/4) .s3p (.split 0 (403/16) (.split 1 (63/8) (.split 0 (775/32) (.lems [(-35/36, 1/36, 0), (1, 59/512, 1)]) (.lems [(-35/36, 1/36, 0), (1, 447/4096, 1)])) (.split 0 (775/32) (.lems [(1, 653/4096, 1)]) (.lems [(1, 19/128, 1)]))) (.split 1 (63/8) (.split 0 (837/32) (.lems [(-35/36, 1/36, 0), (1, 425/4096, 1)]) .s3p) (.split 0 (837/32) (.lems [(1, 71/512, 1)]) (.lems [(1, 533/4096, 1)]))))) (.split 1 (21/4) .s3p (.split 0 (465/16) (.split 1 (63/8) .s3p (.split 0 (899/32) (.lems [(1, 503/4096, 1)]) (.lems [(1, 475/4096, 1)]))) (.split 1 (63/8) .s3p (.split 0 (961/32) (.lems [(1, 225/2048, 1)]) (.lems [(1, 107/1024, 1)])))))))

theorem cjs04_part_36 : CjBoxSupCert (cjs04Th (31/2, 0, 2)) (cjs04Th (31, 21/2, 5/2)) :=
  cjs04_sound cjs04T_36 _ _ (by decide +kernel)

theorem cjs04_all : CjBoxSupCert (cjs04Th (-31, 0, 2)) (cjs04Th (31, 21 / 2, 5 / 2)) :=
  (cjs04_glue (-31, 0, 2) (31, 21/2, 5/2) 0 (0)
    (cjs04_glue (-31, 0, 2) (0, 21/2, 5/2) 0 (-31/2)
    cjs04_part_0
    (cjs04_glue (-31/2, 0, 2) (0, 21/2, 5/2) 0 (-31/4)
    cjs04_part_1
    (cjs04_glue (-31/4, 0, 2) (0, 21/2, 5/2) 0 (-31/8)
    (cjs04_glue (-31/4, 0, 2) (-31/8, 21/2, 5/2) 1 (21/4)
    (cjs04_glue (-31/4, 0, 2) (-31/8, 21/4, 5/2) 0 (-93/16)
    cjs04_part_2
    (cjs04_glue (-93/16, 0, 2) (-31/8, 21/4, 5/2) 1 (21/8)
    cjs04_part_3
    (cjs04_glue (-93/16, 21/8, 2) (-31/8, 21/4, 5/2) 0 (-155/32)
    cjs04_part_4
    cjs04_part_5)))
    cjs04_part_6)
    (cjs04_glue (-31/8, 0, 2) (0, 21/2, 5/2) 1 (21/4)
    (cjs04_glue (-31/8, 0, 2) (0, 21/4, 5/2) 0 (-31/16)
    (cjs04_glue (-31/8, 0, 2) (-31/16, 21/4, 5/2) 1 (21/8)
    (cjs04_glue (-31/8, 0, 2) (-31/16, 21/8, 5/2) 0 (-93/32)
    cjs04_part_7
    (cjs04_glue (-93/32, 0, 2) (-31/16, 21/8, 5/2) 1 (21/16)
    cjs04_part_8
    cjs04_part_9))
    cjs04_part_10)
    (cjs04_glue (-31/16, 0, 2) (0, 21/4, 5/2) 1 (21/8)
    (cjs04_glue (-31/16, 0, 2) (0, 21/8, 5/2) 0 (-31/32)
    cjs04_part_11
    (cjs04_glue (-31/32, 0, 2) (0, 21/8, 5/2) 1 (21/16)
    cjs04_part_12
    (cjs04_glue (-31/32, 21/16, 2) (0, 21/8, 5/2) 0 (-31/64)
    cjs04_part_13
    (cjs04_glue (-31/64, 21/16, 2) (0, 21/8, 5/2) 1 (63/32)
    cjs04_part_14
    (cjs04_glue (-31/64, 63/32, 2) (0, 21/8, 5/2) 0 (-31/128)
    cjs04_part_15
    cjs04_part_16)))))
    (cjs04_glue (-31/16, 21/8, 2) (0, 21/4, 5/2) 0 (-31/32)
    cjs04_part_17
    (cjs04_glue (-31/32, 21/8, 2) (0, 21/4, 5/2) 1 (63/16)
    (cjs04_glue (-31/32, 21/8, 2) (0, 63/16, 5/2) 0 (-31/64)
    cjs04_part_18
    cjs04_part_19)
    cjs04_part_20))))
    cjs04_part_21))))
    (cjs04_glue (0, 0, 2) (31, 21/2, 5/2) 0 (31/2)
    (cjs04_glue (0, 0, 2) (31/2, 21/2, 5/2) 0 (31/4)
    (cjs04_glue (0, 0, 2) (31/4, 21/2, 5/2) 0 (31/8)
    (cjs04_glue (0, 0, 2) (31/8, 21/2, 5/2) 1 (21/4)
    (cjs04_glue (0, 0, 2) (31/8, 21/4, 5/2) 0 (31/16)
    (cjs04_glue (0, 0, 2) (31/16, 21/4, 5/2) 1 (21/8)
    (cjs04_glue (0, 0, 2) (31/16, 21/8, 5/2) 0 (31/32)
    (cjs04_glue (0, 0, 2) (31/32, 21/8, 5/2) 1 (21/16)
    cjs04_part_22
    cjs04_part_23)
    cjs04_part_24)
    (cjs04_glue (0, 21/8, 2) (31/16, 21/4, 5/2) 0 (31/32)
    (cjs04_glue (0, 21/8, 2) (31/32, 21/4, 5/2) 1 (63/16)
    (cjs04_glue (0, 21/8, 2) (31/32, 63/16, 5/2) 0 (31/64)
    cjs04_part_25
    cjs04_part_26)
    cjs04_part_27)
    (cjs04_glue (31/32, 21/8, 2) (31/16, 21/4, 5/2) 1 (63/16)
    cjs04_part_28
    (cjs04_glue (31/32, 63/16, 2) (31/16, 21/4, 5/2) 0 (93/64)
    cjs04_part_29
    cjs04_part_30))))
    cjs04_part_31)
    (cjs04_glue (0, 21/4, 2) (31/8, 21/2, 5/2) 0 (31/16)
    cjs04_part_32
    cjs04_part_33))
    cjs04_part_34)
    cjs04_part_35)
    cjs04_part_36))

theorem cj_sup_slab_04 : CjBoxSupCert ![(-31 : ℝ), 0, (2 : ℝ)] ![(31 : ℝ), (21 / 2 : ℝ), (5 / 2 : ℝ)] := by
  have h := cjs04_all
  have e1 : cjs04Th (-31, 0, 2) = ![(-31 : ℝ), 0, (2 : ℝ)] := by
    funext i; fin_cases i <;> simp [cjs04Th]
  have e2 : cjs04Th (31, 21 / 2, 5 / 2) = ![(31 : ℝ), (21 / 2 : ℝ), (5 / 2 : ℝ)] := by
    funext i; fin_cases i <;> simp [cjs04Th]
  rwa [e1, e2] at h

end GwPaper.Cr
