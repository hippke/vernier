-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmBoxLb
import GwPaper.CmBoxInt
import GwPaper.CmBoxSplit

/-!
# CmFarSlab6: far integrals on the quarter slab `c ∈ [24, 28]` (package; kernel leaf)

Budgets (quarter): `∫_{cmFar ∩ slab} ‖G‖^20 ≤ 3 / 25`, `‖G‖^32 ≤ 1 / 2500`; float prototype (full space = 4 × quarter,
tolerance 1e-3/1e-5): 0.3548 and 0.0007173 with 1805 boxes, i.e. quarter 0.0887 and
0.000179; the budgets are ≥ 1.3 × these.

## Proof (self-contained; does not use `CmChkFar`)
The leaf is a plain integral fact, so this file carries its own small kernel checker (`cm6*`, integers only) and its
soundness proof, built from `cm_box_split`, `cm_box_lint` and `cm_box_sup_pieces` (+ `CmBoxPiece`):
* Box `B` = integer corners at scale `S = 2^14` (`Cm6Bx`, real box `cmBox (cm6Lo S B) (cm6Hi S B)`).
* Leaf (`cm6L`): candidate breakpoints `-1 ≤ s_a ≤ s_b ≤ v_m ≤ v_p ≤ r_lo ≤ r_hi ≤ 1` on the grid `v = P/N`, `N = 2^12`,
  exactly as `LbBox` of the float prototype (integer bisection; candidates need no proof). Each piece is then
  *tested* (`cm6Ok`: the corner conditions of a monotone `CmBoxPiece` disjunct, scaled to integers by `cm6_lmin`/
  `cm6_lmax`); a piece that fails gets the trivial length `β - α`. The walk `cm6PW` gives a partition with
  `∑ ℓ = L/N`, so `‖G‖ ≤ L/(2N)` on the box (`cm6_leaf`); fallback `‖G‖ ≤ 1` (`cm6_one`).
* Leaf integral `vol · (L/2N)^m` with exact numerators over `S³ (2N)^m` (`cm6_lf`; empty box gives 0); no rounding.
* Tree (`cm6W`): certificate bits (preorder, lowest bit first, 1 = halve, 0 = leaf), halving rule of the float prototype
  (`cm6Dir`); soundness `cm6_walk` by induction on the fuel, gluing with `cm6_glue` (`cm_box_split`).
* Certificate: from the exact Python mirror: adaptive
  refinement with tolerances `2^-12` (power 20) and `2^-18` (power 32) relative to the denominators: 765 leaf boxes,
  sums 0.08983 (≤ 3/25) and 0.0001727 (≤ 1/2500). Split into 11 sub-box declarations (`cm6_s*`, one `decide +kernel`
  each, ≤ 180 leaves, ≈ 2 GB kernel memory each), glued in `cm6_root`.
* All helper declarations are private. All of the slab lies in `cmFar` (`cdV ≥ 4c²/175 > 6`), so no far-empty test is needed; the bound holds for
  `T ∩ box` with any `T`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Integer box `[a0,a1] × [b0,b1] × [c0,c1]` (numerators at scale `S`). -/
private structure Cm6Bx where
  a0 : ℤ
  a1 : ℤ
  b0 : ℤ
  b1 : ℤ
  c0 : ℤ
  c1 : ℤ

/-- Numerator of the minimum of `q · y` over the box. -/
private def cm6Mn (B : Cm6Bx) (q0 q1 q2 : ℤ) : ℤ :=
  q0 * (if 0 ≤ q0 then B.a0 else B.a1) + q1 * (if 0 ≤ q1 then B.b0 else B.b1) +
    q2 * (if 0 ≤ q2 then B.c0 else B.c1)

/-- Numerator of the maximum of `q · y` over the box. -/
private def cm6Mx (B : Cm6Bx) (q0 q1 q2 : ℤ) : ℤ :=
  q0 * (if 0 ≤ q0 then B.a1 else B.a0) + q1 * (if 0 ≤ q1 then B.b1 else B.b0) +
    q2 * (if 0 ≤ q2 then B.c1 else B.c0)

private def cm6DCn (B : Cm6Bx) (N P : ℤ) : ℤ := cm6Mn B (N * N) (2 * P * N) (3 * P * P)
private def cm6DCx (B : Cm6Bx) (N P : ℤ) : ℤ := cm6Mx B (N * N) (2 * P * N) (3 * P * P)
private def cm6DDn (B : Cm6Bx) (N P : ℤ) : ℤ := cm6Mn B 0 (2 * N) (6 * P)
private def cm6DDx (B : Cm6Bx) (N P : ℤ) : ℤ := cm6Mx B 0 (2 * N) (6 * P)
private def cm6ICn (B : Cm6Bx) (N X Y : ℤ) : ℤ :=
  cm6Mn B ((Y - X) * N * N) ((Y * Y - X * X) * N) (Y * Y * Y - X * X * X)
private def cm6ICx (B : Cm6Bx) (N X Y : ℤ) : ℤ :=
  cm6Mx B ((Y - X) * N * N) ((Y * Y - X * X) * N) (Y * Y * Y - X * X * X)

/-- Piece test (types 2-5 = the monotone disjuncts of `CmBoxPiece`), all at `v = P/N`, box at scale `S`. -/
private def cm6Ok (B : Cm6Bx) (N S : ℤ) (ty : ℕ) (a b l : ℤ) : Bool :=
  decide (0 ≤ l) &&
  match ty with
  | 2 => decide (0 < cm6DCn B N a) && decide (0 ≤ cm6DDn B N a) && decide (0 ≤ cm6DDn B N b) &&
      decide (2 * N * N * N * S ≤ cm6ICn B N a (a + l))
  | 3 => decide (cm6DCx B N a < 0) && decide (cm6DDx B N a ≤ 0) && decide (cm6DDx B N b ≤ 0) &&
      decide (2 * N * N * N * S ≤ -cm6ICx B N a (a + l))
  | 4 => decide (0 < cm6DCn B N b) && decide (cm6DDx B N a ≤ 0) && decide (cm6DDx B N b ≤ 0) &&
      decide (2 * N * N * N * S ≤ cm6ICn B N (b - l) b)
  | 5 => decide (cm6DCx B N b < 0) && decide (0 ≤ cm6DDn B N a) && decide (0 ≤ cm6DDn B N b) &&
      decide (2 * N * N * N * S ≤ -cm6ICx B N (b - l) b)
  | _ => false

/-- Walk along the candidate pieces `(β, ℓ, type)` from `α`; the sum of the effective lengths (numerators over `N`). -/
private def cm6PW (B : Cm6Bx) (N S : ℤ) : ℤ → List (ℤ × ℤ × ℕ) → Option ℤ
  | a, [] => if a = N then some 0 else none
  | a, (b, l, ty) :: ps =>
      if a ≤ b then (cm6PW B N S b ps).map (fun s => (if cm6Ok B N S ty a b l then l else b - a) + s)
      else none

/-- Bisection (candidates only; no soundness needed). -/
private def cm6Bis (f : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi => if f ((lo + hi) / 2) then cm6Bis f n lo ((lo + hi) / 2) else cm6Bis f n ((lo + hi) / 2) hi

/-- Sublevel part of the piece test (candidates only). -/
private def cm6IcOk (B : Cm6Bx) (N S : ℤ) (ty : ℕ) (a b l : ℤ) : Bool :=
  match ty with
  | 2 => decide (2 * N * N * N * S ≤ cm6ICn B N a (a + l))
  | 3 => decide (2 * N * N * N * S ≤ -cm6ICx B N a (a + l))
  | 4 => decide (2 * N * N * N * S ≤ cm6ICn B N (b - l) b)
  | 5 => decide (2 * N * N * N * S ≤ -cm6ICx B N (b - l) b)
  | _ => false

/-- Candidate sublevel length of a monotone piece. -/
private def cm6Sub (B : Cm6Bx) (N S : ℤ) (n : ℕ) (ty : ℕ) (a b : ℤ) : ℤ :=
  if cm6IcOk B N S ty a b (b - a) then (cm6Bis (fun l => cm6IcOk B N S ty a b l) n 0 (b - a)).2 else b - a

/-- Candidate piece list (mirror of the prototype's `LbBox` on the grid `v = P/N`). -/
private def cm6Cand (B : Cm6Bx) (N S : ℤ) (n : ℕ) : List (ℤ × ℤ × ℕ) :=
  let vp : ℤ := if 0 < B.c1 then max (-N) (-((B.b0 * N) / (3 * B.c1))) else -N
  let vm0 : ℤ := if 0 < B.c0 then max (-N) (min N ((-B.b1 * N) / (3 * B.c0))) else -N
  let vm : ℤ := min vm0 vp
  let rlo : ℤ := if 0 ≤ cm6DCx B N vp then vp else if cm6DCx B N N < 0 then N else
    (cm6Bis (fun P => decide (0 ≤ cm6DCx B N P)) n vp N).1
  let rhi : ℤ := if 0 < cm6DCn B N vp then vp else if cm6DCn B N N ≤ 0 then N else
    (cm6Bis (fun P => decide (0 < cm6DCn B N P)) n vp N).2
  let sa : ℤ := if cm6DCn B N (-N) ≤ 0 then -N else if 0 < cm6DCn B N vm then vm else
    (cm6Bis (fun P => decide (cm6DCn B N P ≤ 0)) n (-N) vm).1
  let sb : ℤ := if cm6DCx B N (-N) < 0 then -N else if 0 ≤ cm6DCx B N vm then vm else
    (cm6Bis (fun P => decide (cm6DCx B N P < 0)) n (-N) vm).2
  [(sa, cm6Sub B N S n 4 (-N) sa, 4), (sb, sb - sa, 1), (vm, cm6Sub B N S n 3 sb vm, 3), (vp, vp - vm, 1),
   (rlo, cm6Sub B N S n 5 vp rlo, 5), (rhi, rhi - rlo, 1), (N, cm6Sub B N S n 2 rhi N, 2)]

/-- Leaf bound: `‖G‖ ≤ cm6L / (2N)` on the box. -/
private def cm6L (B : Cm6Bx) (N S : ℤ) (n : ℕ) : ℕ :=
  match cm6PW B N S (-N) (cm6Cand B N S n) with
  | some s => if s ≤ 2 * N then s.toNat else (2 * N).toNat
  | none => (2 * N).toNat

private def cm6Val (B : Cm6Bx) : Bool := decide (B.a0 ≤ B.a1) && decide (B.b0 ≤ B.b1) && decide (B.c0 ≤ B.c1)

private def cm6Vol (B : Cm6Bx) : ℕ := ((B.a1 - B.a0) * (B.b1 - B.b0) * (B.c1 - B.c0)).toNat

/-- Leaf contribution (numerators over `S³ (2N)^20`, `S³ (2N)^32`). -/
private def cm6Lf (N S : ℤ) (n : ℕ) (B : Cm6Bx) : ℕ × ℕ :=
  if cm6Val B then (cm6Vol B * cm6L B N S n ^ 20, cm6Vol B * cm6L B N S n ^ 32) else (0, 0)

/-- Split direction and halves (prototype rule `2 wa, 3 wb, 4 wc`). -/
private def cm6Dir (B : Cm6Bx) : ℕ :=
  if 3 * (B.b1 - B.b0) ≤ 2 * (B.a1 - B.a0) ∧ 4 * (B.c1 - B.c0) ≤ 2 * (B.a1 - B.a0) then 0
  else if 4 * (B.c1 - B.c0) ≤ 3 * (B.b1 - B.b0) then 1 else 2

private def cm6H1 (B : Cm6Bx) : Cm6Bx :=
  match cm6Dir B with
  | 0 => { B with a1 := (B.a0 + B.a1) / 2 }
  | 1 => { B with b1 := (B.b0 + B.b1) / 2 }
  | _ => { B with c1 := (B.c0 + B.c1) / 2 }

private def cm6H2 (B : Cm6Bx) : Cm6Bx :=
  match cm6Dir B with
  | 0 => { B with a0 := (B.a0 + B.a1) / 2 }
  | 1 => { B with b0 := (B.b0 + B.b1) / 2 }
  | _ => { B with c0 := (B.c0 + B.c1) / 2 }

/-- Tree walk along the certificate `c` (preorder bits, lowest first: 1 = split, 0 = leaf); returns the two sums
and the unread rest of the certificate. -/
private def cm6W (N S : ℤ) (n : ℕ) : ℕ → Cm6Bx → ℕ → ℕ × ℕ × ℕ
  | 0, B, c => ((cm6Lf N S n B).1, (cm6Lf N S n B).2, c / 2)
  | f + 1, B, c =>
      if c % 2 = 1 then
        ((cm6W N S n f (cm6H1 B) (c / 2)).1 + (cm6W N S n f (cm6H2 B) (cm6W N S n f (cm6H1 B) (c / 2)).2.2).1,
         (cm6W N S n f (cm6H1 B) (c / 2)).2.1 + (cm6W N S n f (cm6H2 B) (cm6W N S n f (cm6H1 B) (c / 2)).2.2).2.1,
         (cm6W N S n f (cm6H2 B) (cm6W N S n f (cm6H1 B) (c / 2)).2.2).2.2)
      else ((cm6Lf N S n B).1, (cm6Lf N S n B).2, c / 2)

private def cm6Root : Cm6Bx := ⟨-336 * 16384, 336 * 16384, 0, 112 * 16384, 24 * 16384, 28 * 16384⟩

/-! ## Soundness -/

/-- Real point with integer numerators at scale `S`. -/
private def cm6RB (S x y z : ℤ) : Θ := ![(x : ℝ) / S, (y : ℝ) / S, (z : ℝ) / S]

private def cm6Lo (S : ℤ) (B : Cm6Bx) : Θ := cm6RB S B.a0 B.b0 B.c0
private def cm6Hi (S : ℤ) (B : Cm6Bx) : Θ := cm6RB S B.a1 B.b1 B.c1

private theorem cm6_divnn (q : ℤ) (D : ℝ) (hD : 0 < D) : (0 ≤ (q : ℝ) / D) ↔ 0 ≤ q := by
  rw [le_div_iff₀ hD, zero_mul]
  constructor <;> intro h <;> exact_mod_cast h

private theorem cm6_lmin (S : ℤ) (B : Cm6Bx) (q0 q1 q2 : ℤ) (D : ℝ) (hD : 0 < D) (hS : 0 < (S : ℝ)) :
    cmLmin (cm6Lo S B) (cm6Hi S B) ![(q0 : ℝ) / D, (q1 : ℝ) / D, (q2 : ℝ) / D] =
      (cm6Mn B q0 q1 q2 : ℝ) / (D * S) := by
  unfold cmLmin cm6Mn
  rw [Fin.sum_univ_three]
  simp only [cm6Lo, cm6Hi, cm6RB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, cm6_divnn _ _ hD]
  push_cast
  split_ifs <;> field_simp

private theorem cm6_lmax (S : ℤ) (B : Cm6Bx) (q0 q1 q2 : ℤ) (D : ℝ) (hD : 0 < D) (hS : 0 < (S : ℝ)) :
    cmLmax (cm6Lo S B) (cm6Hi S B) ![(q0 : ℝ) / D, (q1 : ℝ) / D, (q2 : ℝ) / D] =
      (cm6Mx B q0 q1 q2 : ℝ) / (D * S) := by
  unfold cmLmax cm6Mx
  rw [Fin.sum_univ_three]
  simp only [cm6Lo, cm6Hi, cm6RB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, cm6_divnn _ _ hD]
  push_cast
  split_ifs <;> field_simp

private theorem cm6_dc (N P : ℤ) (hN : (N : ℝ) ≠ 0) :
    cmDC ((P : ℝ) / N) = ![((N * N : ℤ) : ℝ) / (N * N), ((2 * P * N : ℤ) : ℝ) / (N * N),
      ((3 * P * P : ℤ) : ℝ) / (N * N)] := by
  funext i; fin_cases i <;> simp [cmDC] <;> field_simp <;> ring

private theorem cm6_ddc (N P : ℤ) (hN : (N : ℝ) ≠ 0) :
    cmDDC ((P : ℝ) / N) = ![((0 : ℤ) : ℝ) / N, ((2 * N : ℤ) : ℝ) / N, ((6 * P : ℤ) : ℝ) / N] := by
  funext i; fin_cases i <;> simp [cmDDC] <;> field_simp <;> ring

private theorem cm6_ic (N X Y : ℤ) (hN : (N : ℝ) ≠ 0) :
    cmIC ((X : ℝ) / N) ((Y : ℝ) / N) = ![(((Y - X) * N * N : ℤ) : ℝ) / (N * N * N),
      (((Y * Y - X * X) * N : ℤ) : ℝ) / (N * N * N), ((Y * Y * Y - X * X * X : ℤ) : ℝ) / (N * N * N)] := by
  funext i; fin_cases i <;> simp [cmIC] <;> field_simp <;> ring

private theorem cm6_dcn (S N P : ℤ) (B : Cm6Bx) (hN : 0 < (N : ℝ)) (hS : 0 < (S : ℝ)) :
    cmLmin (cm6Lo S B) (cm6Hi S B) (cmDC ((P : ℝ) / N)) = (cm6DCn B N P : ℝ) / (N * N * S) := by
  rw [cm6_dc N P hN.ne', cm6_lmin S B _ _ _ _ (by positivity) hS]; rfl

private theorem cm6_dcx (S N P : ℤ) (B : Cm6Bx) (hN : 0 < (N : ℝ)) (hS : 0 < (S : ℝ)) :
    cmLmax (cm6Lo S B) (cm6Hi S B) (cmDC ((P : ℝ) / N)) = (cm6DCx B N P : ℝ) / (N * N * S) := by
  rw [cm6_dc N P hN.ne', cm6_lmax S B _ _ _ _ (by positivity) hS]; rfl

private theorem cm6_ddn (S N P : ℤ) (B : Cm6Bx) (hN : 0 < (N : ℝ)) (hS : 0 < (S : ℝ)) :
    cmLmin (cm6Lo S B) (cm6Hi S B) (cmDDC ((P : ℝ) / N)) = (cm6DDn B N P : ℝ) / (N * S) := by
  rw [cm6_ddc N P hN.ne', cm6_lmin S B _ _ _ _ hN hS]; rfl

private theorem cm6_ddx (S N P : ℤ) (B : Cm6Bx) (hN : 0 < (N : ℝ)) (hS : 0 < (S : ℝ)) :
    cmLmax (cm6Lo S B) (cm6Hi S B) (cmDDC ((P : ℝ) / N)) = (cm6DDx B N P : ℝ) / (N * S) := by
  rw [cm6_ddc N P hN.ne', cm6_lmax S B _ _ _ _ hN hS]; rfl

private theorem cm6_icn (S N X Y : ℤ) (B : Cm6Bx) (hN : 0 < (N : ℝ)) (hS : 0 < (S : ℝ)) :
    cmLmin (cm6Lo S B) (cm6Hi S B) (cmIC ((X : ℝ) / N) ((Y : ℝ) / N)) =
      (cm6ICn B N X Y : ℝ) / (N * N * N * S) := by
  rw [cm6_ic N X Y hN.ne', cm6_lmin S B _ _ _ _ (by positivity) hS]; rfl

private theorem cm6_icx (S N X Y : ℤ) (B : Cm6Bx) (hN : 0 < (N : ℝ)) (hS : 0 < (S : ℝ)) :
    cmLmax (cm6Lo S B) (cm6Hi S B) (cmIC ((X : ℝ) / N) ((Y : ℝ) / N)) =
      (cm6ICx B N X Y : ℝ) / (N * N * N * S) := by
  rw [cm6_ic N X Y hN.ne', cm6_lmax S B _ _ _ _ (by positivity) hS]; rfl

private theorem cm6_addN (a l N : ℤ) : (a : ℝ) / N + (l : ℝ) / N = ((a + l : ℤ) : ℝ) / N := by
  push_cast; ring

private theorem cm6_subN (b l N : ℤ) : (b : ℝ) / N - (l : ℝ) / N = ((b - l : ℤ) : ℝ) / N := by
  push_cast; ring

/-- A passed piece test gives the box-uniform piece condition. -/
private theorem cm6_ok_sound (B : Cm6Bx) (N S : ℤ) (ty : ℕ) (a b l : ℤ) (hN : 0 < N) (hS : 0 < S) (hab : a ≤ b)
    (h : cm6Ok B N S ty a b l = true) :
    CmBoxPiece (cm6Lo S B) (cm6Hi S B) ((a : ℝ) / N) ((b : ℝ) / N) ((l : ℝ) / N) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have hD3 : 0 < (N : ℝ) * N * N * S := by positivity
  have hD2 : 0 < (N : ℝ) * N * S := by positivity
  have hD1 : 0 < (N : ℝ) * S := by positivity
  unfold cm6Ok at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hab) hN'.le,
    div_nonneg (by exact_mod_cast hl) hN'.le, ?_⟩
  rcases ty with _ | _ | _ | _ | _ | _ | ty
  · simp at h
  · simp at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    right; left
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cm6_dcn S N a B hN' hS']; exact div_pos (by exact_mod_cast h1) hD2
    · rw [cm6_ddn S N a B hN' hS']; exact div_nonneg (by exact_mod_cast h2) hD1.le
    · rw [cm6_ddn S N b B hN' hS']; exact div_nonneg (by exact_mod_cast h3) hD1.le
    · rw [cm6_addN, cm6_icn S N a (a + l) B hN' hS', le_div_iff₀ hD3]
      have h5 : ((2 * N * N * N * S : ℤ) : ℝ) ≤ ((cm6ICn B N a (a + l) : ℤ) : ℝ) := by exact_mod_cast h4
      push_cast at h5; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    right; right; left
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cm6_dcx S N a B hN' hS']; exact div_neg_of_neg_of_pos (by exact_mod_cast h1) hD2
    · rw [cm6_ddx S N a B hN' hS']; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hD1.le
    · rw [cm6_ddx S N b B hN' hS']; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3) hD1.le
    · rw [cm6_addN, cm6_icx S N a (a + l) B hN' hS', ← neg_div, le_div_iff₀ hD3]
      have : (2 * N * N * N * S : ℤ) ≤ -cm6ICx B N a (a + l) := h4
      have h5 : ((2 * N * N * N * S : ℤ) : ℝ) ≤ ((-cm6ICx B N a (a + l) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h5; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    right; right; right; left
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cm6_dcn S N b B hN' hS']; exact div_pos (by exact_mod_cast h1) hD2
    · rw [cm6_ddx S N a B hN' hS']; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hD1.le
    · rw [cm6_ddx S N b B hN' hS']; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3) hD1.le
    · rw [cm6_subN, cm6_icn S N (b - l) b B hN' hS', le_div_iff₀ hD3]
      have h5 : ((2 * N * N * N * S : ℤ) : ℝ) ≤ ((cm6ICn B N (b - l) b : ℤ) : ℝ) := by exact_mod_cast h4
      push_cast at h5; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    right; right; right; right; left
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cm6_dcx S N b B hN' hS']; exact div_neg_of_neg_of_pos (by exact_mod_cast h1) hD2
    · rw [cm6_ddn S N a B hN' hS']; exact div_nonneg (by exact_mod_cast h2) hD1.le
    · rw [cm6_ddn S N b B hN' hS']; exact div_nonneg (by exact_mod_cast h3) hD1.le
    · rw [cm6_subN, cm6_icx S N (b - l) b B hN' hS', ← neg_div, le_div_iff₀ hD3]
      have h5 : ((2 * N * N * N * S : ℤ) : ℝ) ≤ ((-cm6ICx B N (b - l) b : ℤ) : ℝ) := by exact_mod_cast h4
      push_cast at h5; linarith
  · simp at h

/-- Effective piece: the claimed length if the test passes, else the trivial length. -/
private theorem cm6_eff_sound (B : Cm6Bx) (N S : ℤ) (ty : ℕ) (a b l : ℤ) (hN : 0 < N) (hS : 0 < S) (hab : a ≤ b) :
    CmBoxPiece (cm6Lo S B) (cm6Hi S B) ((a : ℝ) / N) ((b : ℝ) / N)
      (((if cm6Ok B N S ty a b l then l else b - a : ℤ) : ℝ) / N) ∧
      0 ≤ (if cm6Ok B N S ty a b l then l else b - a) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  split_ifs with h
  · refine ⟨cm6_ok_sound B N S ty a b l hN hS hab h, ?_⟩
    unfold cm6Ok at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  · refine ⟨⟨div_le_div_of_nonneg_right (by exact_mod_cast hab) hN'.le,
      div_nonneg (by push_cast; linarith [(show (a : ℝ) ≤ b by exact_mod_cast hab)]) hN'.le, Or.inl ?_⟩, by omega⟩
    push_cast; rw [sub_div]

/-- The piece walk yields a partition of `[a/N, 1]` into box-uniform pieces. -/
private theorem cm6_pw (B : Cm6Bx) (N S : ℤ) (hN : 0 < N) (hS : 0 < S) :
    ∀ (ps : List (ℤ × ℤ × ℕ)) (a s : ℤ), cm6PW B N S a ps = some s →
      0 ≤ s ∧ ∃ n : ℕ, ∃ p ℓ : ℕ → ℝ, p 0 = (a : ℝ) / N ∧ p n = 1 ∧
        (∀ k < n, CmBoxPiece (cm6Lo S B) (cm6Hi S B) (p k) (p (k + 1)) (ℓ k)) ∧
        ∑ k ∈ Finset.range n, ℓ k = (s : ℝ) / N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  intro ps
  induction ps with
  | nil =>
    intro a s h
    simp only [cm6PW] at h
    split_ifs at h with ha
    simp only [Option.some.injEq] at h
    subst ha; subst h
    refine ⟨le_refl _, 0, fun _ => 1, fun _ => 0, ?_, rfl, fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    · field_simp
    · simp
  | cons hd ps ih =>
    intro a s h
    obtain ⟨b, l, ty⟩ := hd
    simp only [cm6PW] at h
    by_cases hab : a ≤ b
    swap
    · rw [if_neg hab] at h; simp at h
    rw [if_pos hab] at h
    rcases hps : cm6PW B N S b ps with _ | s'
    · rw [hps] at h; simp at h
    · rw [hps] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨hs', n, p, ℓ, hp0, hpn, hok, hsum⟩ := ih b s' hps
      obtain ⟨hpiece, he⟩ := cm6_eff_sound B N S ty a b l hN hS hab
      refine ⟨by rw [← h]; exact add_nonneg he hs', n + 1, fun k => if k = 0 then (a : ℝ) / N else p (k - 1),
        fun k => if k = 0 then (((if cm6Ok B N S ty a b l then l else b - a : ℤ) : ℝ) / N) else ℓ (k - 1),
        by simp, by simp [hpn], ?_, ?_⟩
      · intro k hk
        rcases k with _ | k
        · simp only [if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
          rw [hp0]; exact hpiece
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
          exact hok k (by omega)
      · rw [Finset.sum_range_succ']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel, if_true]
        rw [hsum, ← h]; push_cast; ring

private theorem cm6_one (lo hi : Θ) : CmBoxSup lo hi 1 := by
  have := cm_box_sup_pieces lo hi 1 (fun k => if k = 0 then -1 else 1) (fun _ => 2) (by simp) (by simp)
    (fun k hk => by
      have : k = 0 := by omega
      subst this
      refine ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩)
  simpa using this

private theorem cm6_toNat2 (N : ℤ) (hN : 0 < N) : (((2 * N).toNat : ℕ) : ℝ) = 2 * N := by
  have h := Int.toNat_of_nonneg (show 0 ≤ 2 * N by omega)
  have : (((2 * N).toNat : ℤ) : ℝ) = ((2 * N : ℤ) : ℝ) := by rw [h]
  push_cast at this; exact this

/-- Leaf bound: `‖G‖ ≤ cm6L/(2N)` on the box. -/
private theorem cm6_leaf (B : Cm6Bx) (N S : ℤ) (n : ℕ) (hN : 0 < N) (hS : 0 < S) :
    CmBoxSup (cm6Lo S B) (cm6Hi S B) ((cm6L B N S n : ℝ) / (2 * N)) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hone : (((2 * N).toNat : ℕ) : ℝ) / (2 * N) = 1 := by
    rw [cm6_toNat2 N hN]; field_simp
  unfold cm6L
  rcases hpw : cm6PW B N S (-N) (cm6Cand B N S n) with _ | s
  · simp only; rw [hone]; exact cm6_one _ _
  · simp only
    split_ifs with hs
    · obtain ⟨hs0, m, p, ℓ, hp0, hpm, hok, hsum⟩ := cm6_pw B N S hN hS _ _ _ hpw
      have h1 := cm_box_sup_pieces (cm6Lo S B) (cm6Hi S B) m p ℓ
        (by rw [hp0]; push_cast; field_simp) hpm hok
      rw [hsum] at h1
      have : ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by
        have h := Int.toNat_of_nonneg hs0
        have : (((s.toNat : ℕ) : ℤ) : ℝ) = ((s : ℤ) : ℝ) := by rw [h]
        push_cast at this; exact this
      rw [this]
      convert h1 using 1; field_simp
    · rw [hone]; exact cm6_one _ _

private theorem cm6_lfm (T : Set Θ) (B : Cm6Bx) (N S : ℤ) (n m : ℕ) (hN : 0 < N) (hS : 0 < S) :
    ∫⁻ y in T ∩ cmBox (cm6Lo S B) (cm6Hi S B), cmF m y ≤
      ENNReal.ofReal (((if cm6Val B then cm6Vol B * cm6L B N S n ^ m else 0 : ℕ) : ℝ) /
        ((S : ℝ) ^ 3 * (2 * N) ^ m)) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  by_cases hv : cm6Val B = true
  · rw [if_pos hv]
    unfold cm6Val at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨ha, hb⟩, hc⟩ := hv
    have hlo : ∀ i, cm6Lo S B i ≤ cm6Hi S B i := by
      intro i
      fin_cases i <;> simp [cm6Lo, cm6Hi, cm6RB] <;>
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by assumption)) hS'.le
    have hU : 0 ≤ (cm6L B N S n : ℝ) / (2 * N) := by positivity
    refine (cm_box_lint T _ _ _ m hlo hU (cm6_leaf B N S n hN hS)).trans (le_of_eq (congrArg _ ?_))
    have hvol : ((cm6Vol B : ℕ) : ℝ) = ((B.a1 - B.a0 : ℤ) : ℝ) * ((B.b1 - B.b0 : ℤ) : ℝ) *
        ((B.c1 - B.c0 : ℤ) : ℝ) := by
      unfold cm6Vol
      have h0 : 0 ≤ (B.a1 - B.a0) * (B.b1 - B.b0) * (B.c1 - B.c0) := by
        apply mul_nonneg; apply mul_nonneg <;> omega
        omega
      have h := Int.toNat_of_nonneg h0
      have : ((((B.a1 - B.a0) * (B.b1 - B.b0) * (B.c1 - B.c0)).toNat : ℤ) : ℝ) =
          (((B.a1 - B.a0) * (B.b1 - B.b0) * (B.c1 - B.c0) : ℤ) : ℝ) := by rw [h]
      push_cast at this ⊢; exact this
    unfold cmBoxVol
    rw [Fin.prod_univ_three]
    simp only [cm6Lo, cm6Hi, cm6RB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    rw [hvol]
    push_cast
    rw [div_pow]
    field_simp
  · rw [if_neg hv]
    have hempty : cmBox (cm6Lo S B) (cm6Hi S B) = ∅ := by
      unfold cm6Val at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or] at hv
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      simp only [cmBox, Set.mem_setOf_eq] at hy
      have h0 := hy 0
      have h1 := hy 1
      have h2 := hy 2
      simp only [cm6Lo, cm6Hi, cm6RB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      have e : ∀ x z : ℤ, (x : ℝ) / S ≤ (z : ℝ) / S → x ≤ z := by
        intro x z hxz
        have := (div_le_div_iff_of_pos_right hS').1 hxz
        exact_mod_cast this
      rcases hv with (hv | hv) | hv
      · exact hv (e _ _ (h0.1.trans h0.2))
      · exact hv (e _ _ (h1.1.trans h1.2))
      · exact hv (e _ _ (h2.1.trans h2.2))
    rw [hempty, Set.inter_empty]
    simp

private theorem cm6_lf (T : Set Θ) (B : Cm6Bx) (N S : ℤ) (n : ℕ) (hN : 0 < N) (hS : 0 < S) :
    (∫⁻ y in T ∩ cmBox (cm6Lo S B) (cm6Hi S B), cmF 20 y ≤
      ENNReal.ofReal (((cm6Lf N S n B).1 : ℝ) / ((S : ℝ) ^ 3 * (2 * N) ^ 20))) ∧
    ∫⁻ y in T ∩ cmBox (cm6Lo S B) (cm6Hi S B), cmF 32 y ≤
      ENNReal.ofReal (((cm6Lf N S n B).2 : ℝ) / ((S : ℝ) ^ 3 * (2 * N) ^ 32)) := by
  have h20 := cm6_lfm T B N S n 20 hN hS
  have h32 := cm6_lfm T B N S n 32 hN hS
  unfold cm6Lf
  by_cases hv : cm6Val B = true
  · rw [if_pos hv] at h20 h32 ⊢; exact ⟨h20, h32⟩
  · rw [if_neg hv] at h20 h32 ⊢; exact ⟨h20, h32⟩

private theorem cm6_upd (S x y z t : ℤ) :
    Function.update (cm6RB S x y z) 0 ((t : ℝ) / S) = cm6RB S t y z ∧
    Function.update (cm6RB S x y z) 1 ((t : ℝ) / S) = cm6RB S x t z ∧
    Function.update (cm6RB S x y z) 2 ((t : ℝ) / S) = cm6RB S x y t := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [cm6RB, Function.update]

private theorem cm6_split (T : Set Θ) (B : Cm6Bx) (S : ℤ) (m : ℕ) :
    ∫⁻ y in T ∩ cmBox (cm6Lo S B) (cm6Hi S B), cmF m y ≤
      (∫⁻ y in T ∩ cmBox (cm6Lo S (cm6H1 B)) (cm6Hi S (cm6H1 B)), cmF m y) +
        ∫⁻ y in T ∩ cmBox (cm6Lo S (cm6H2 B)) (cm6Hi S (cm6H2 B)), cmF m y := by
  rcases hd : cm6Dir B with _ | _ | d
  · have := cm_box_split T (cm6Lo S B) (cm6Hi S B) 0 (((B.a0 + B.a1) / 2 : ℤ) / (S : ℝ)) m
    simp only [cm6H1, cm6H2, hd]
    rw [cm6Lo, cm6Hi, (cm6_upd S _ _ _ _).1, (cm6_upd S _ _ _ _).1] at this
    exact this
  · have := cm_box_split T (cm6Lo S B) (cm6Hi S B) 1 (((B.b0 + B.b1) / 2 : ℤ) / (S : ℝ)) m
    simp only [cm6H1, cm6H2, hd]
    rw [cm6Lo, cm6Hi, (cm6_upd S _ _ _ _).2.1, (cm6_upd S _ _ _ _).2.1] at this
    exact this
  · have := cm_box_split T (cm6Lo S B) (cm6Hi S B) 2 (((B.c0 + B.c1) / 2 : ℤ) / (S : ℝ)) m
    simp only [cm6H1, cm6H2, hd]
    rw [cm6Lo, cm6Hi, (cm6_upd S _ _ _ _).2.2, (cm6_upd S _ _ _ _).2.2] at this
    exact this

/-- Bound predicate for a box. -/
private def Cm6Bd (T : Set Θ) (N S : ℤ) (B : Cm6Bx) (X Y : ℕ) : Prop :=
  (∫⁻ y in T ∩ cmBox (cm6Lo S B) (cm6Hi S B), cmF 20 y ≤
      ENNReal.ofReal ((X : ℝ) / ((S : ℝ) ^ 3 * (2 * N) ^ 20))) ∧
    ∫⁻ y in T ∩ cmBox (cm6Lo S B) (cm6Hi S B), cmF 32 y ≤
      ENNReal.ofReal ((Y : ℝ) / ((S : ℝ) ^ 3 * (2 * N) ^ 32))

private theorem cm6_glue (T : Set Θ) (N S : ℤ) (B : Cm6Bx) (X1 Y1 X2 Y2 : ℕ) (hN : 0 < N) (hS : 0 < S)
    (h1 : Cm6Bd T N S (cm6H1 B) X1 Y1) (h2 : Cm6Bd T N S (cm6H2 B) X2 Y2) :
    Cm6Bd T N S B (X1 + X2) (Y1 + Y2) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  constructor
  · refine (cm6_split T B S 20).trans ((add_le_add h1.1 h2.1).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; ring
  · refine (cm6_split T B S 32).trans ((add_le_add h1.2 h2.2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; ring

private theorem cm6_mono (T : Set Θ) (N S : ℤ) (B : Cm6Bx) (X Y X' Y' : ℕ) (hN : 0 < N) (hS : 0 < S)
    (h : Cm6Bd T N S B X Y) (hX : X ≤ X') (hY : Y ≤ Y') : Cm6Bd T N S B X' Y' := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  refine ⟨h.1.trans (ENNReal.ofReal_le_ofReal ?_), h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩ <;>
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by assumption)) (by positivity)

/-- Soundness of the certificate walk. -/
private theorem cm6_walk (T : Set Θ) (N S : ℤ) (n : ℕ) (hN : 0 < N) (hS : 0 < S) :
    ∀ (f : ℕ) (B : Cm6Bx) (c : ℕ),
      Cm6Bd T N S B (cm6W N S n f B c).1 (cm6W N S n f B c).2.1 := by
  intro f
  induction f with
  | zero => intro B c; exact cm6_lf T B N S n hN hS
  | succ f ih =>
    intro B c
    simp only [cm6W]
    split_ifs with hc
    · exact cm6_glue T N S B _ _ _ _ hN hS (ih _ _) (ih _ _)
    · exact cm6_lf T B N S n hN hS

/-- Kernel test for one sub-box. -/
private def cm6Ck (N S : ℤ) (n f : ℕ) (B : Cm6Bx) (c X Y : ℕ) : Bool :=
  decide ((cm6W N S n f B c).1 ≤ X) && decide ((cm6W N S n f B c).2.1 ≤ Y)

private theorem cm6_ck (T : Set Θ) (N S : ℤ) (n f : ℕ) (B : Cm6Bx) (c X Y : ℕ) (hN : 0 < N) (hS : 0 < S)
    (h : cm6Ck N S n f B c X Y = true) : Cm6Bd T N S B X Y := by
  unfold cm6Ck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact cm6_mono T N S B _ _ X Y hN hS (cm6_walk T N S n hN hS f B c) h.1 h.2

private theorem cm6_hN : (0 : ℤ) < 4096 := by norm_num
private theorem cm6_hS : (0 : ℤ) < 16384 := by norm_num

set_option maxHeartbeats 4000000 in
/-- Sub-box 0 (9 leaves). -/
private theorem cm6_s0 : cm6Ck 4096 16384 13 38 (cm6H1 (cm6H1 cm6Root)) 18887 4576227544785539065462118055532110518404515042830967059167893094108534806076725210906624 10038387131455427484490467930399852968204161517872394104499206792015554326629583903267012309594501837979494128739220469567595741184 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 1 (16 leaves). -/
private theorem cm6_s1 : cm6Ck 4096 16384 13 37 (cm6H1 (cm6H2 (cm6H1 cm6Root))) 208823703 4149297187599075965396649955625859738840523575159354347443233843482204164499920518119424 13008733982457477586478656009648768368521856324545181752977201133436912179555963105788546576714392191606971190265672613009318477824 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 2 (21 leaves). -/
private theorem cm6_s2 : cm6Ck 4096 16384 13 35 (cm6H1 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))) 219686269839 11835235195781872852400551880307605175713655177986420610219825590279713436658483213631488 175726820071515225599840308933805906206956411223708029916625092284466198423332347206694126194986808109997382482730068372514205073408 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 3 (62 leaves). -/
private theorem cm6_s3 : cm6Ck 4096 16384 13 33 (cm6H1 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))) 1710356588523400392532081602240592191 46344324547342490745591501720281568623899049773790549667292245473536340108876613754552320 2536574914086218938552908192932356357502108425738192517001517124775633896161222092749593001412313148181049869520635139249507286384640 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 4 (107 leaves). -/
private theorem cm6_s4 : cm6Ck 4096 16384 13 31 (cm6H1 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))))) 1974212751630791480133617253674710299295333652657322154815953215 97007738971011556504138921074774295910905889840535590289566972134103263696235002696040448 16367671112428717704319958150964155083992862236463330096759423757446098626998325260992631684082378335742805615074624261015568528703488 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 5 (126 leaves). -/
private theorem cm6_s5 : cm6Ck 4096 16384 13 31 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))))) 349455734511390660347336800986178922053938296278256134504636706226595664383 143086666030515187845627680451172192614468294166138501492774895270958828270302165150466048 34948383057160206645665517637586570464531257768557553028513587809593225892890461525854614058431803042095599861574578078801980385394688 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 6 (41 leaves). -/
private theorem cm6_s6 : cm6Ck 4096 16384 13 31 (cm6H1 (cm6H2 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))))) 351554125047148694522463 40188688900789086567310293011102900235855819328188265841370238767650614356095144546009088 4355011167576112071188165841798145641734598944711636145709398710436901058478058032548984071984781653510870848055408349523249450713088 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 7 (180 leaves). -/
private theorem cm6_s7 : cm6Ck 4096 16384 13 31 (cm6H2 (cm6H2 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))))) 175332390498371827434616180032827844200346434526541204047810158542030253269512601617220770925063496434607359 192766230227834634963456904563354694560621081682079651715658908989709550440174295072112640 48101060359280641775635196657658222074003434346010955123354258495382453303809782126979492583318389851654303871026766324016961300725760 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 8 (40 leaves). -/
private theorem cm6_s8 : cm6Ck 4096 16384 13 34 (cm6H2 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root)))))) 96389755695424562147095 34149481219653791475759790249455025377373384926683319013701762371908672203524862948409344 3411337298020906471647197821837651275434000347158864803493021510282063744902964961717921388869977578384908525027788711242754051538944 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 9 (6 leaves). -/
private theorem cm6_s9 : cm6Ck 4096 16384 13 36 (cm6H2 (cm6H2 (cm6H2 (cm6H1 cm6Root)))) 199 2688708788199147731720207407518913194425874055254383461831044223036161365098752532021248 8762966747332041494434144782511565315995378647426781082989405481148998158064485915352763323418502531829365338292091072189728555008 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Sub-box 10 (157 leaves). -/
private theorem cm6_s10 : cm6Ck 4096 16384 13 39 (cm6H2 cm6Root) 2484316676909061547456551007797887864240528016189704850981515617157847206891384250137873157631 155152151220524567174354053764914186638113702680560039827541829152999171465158621753507840 18585007177565494234303356243944459179349478687285290106415224336182306207276660127876377759750493575079474472880706432129479863173120 = true := by
  decide +kernel

/-- The whole slab box (glued sub-boxes). -/
private theorem cm6_root : Cm6Bd cmFar 4096 16384 cm6Root 731944749834036950891218672134039352588621790249207043326568848911773054312700587395776512 128512581994051058013477544124377926169407418563639374208103522649789750393605056508850716996254851389320426276300534348506781714481152 :=
  cm6_mono cmFar 4096 16384 cm6Root _ _ 731944749834036950891218672134039352588621790249207043326568848911773054312700587395776512 128512581994051058013477544124377926169407418563639374208103522649789750393605056508850716996254851389320426276300534348506781714481152 cm6_hN cm6_hS
  (cm6_glue cmFar 4096 16384 cm6Root _ _ _ _ cm6_hN cm6_hS
    (cm6_glue cmFar 4096 16384 (cm6H1 cm6Root) _ _ _ _ cm6_hN cm6_hS
    (cm6_ck cmFar 4096 16384 13 38 (cm6H1 (cm6H1 cm6Root)) 18887 4576227544785539065462118055532110518404515042830967059167893094108534806076725210906624 10038387131455427484490467930399852968204161517872394104499206792015554326629583903267012309594501837979494128739220469567595741184 cm6_hN cm6_hS cm6_s0)
    (cm6_glue cmFar 4096 16384 (cm6H2 (cm6H1 cm6Root)) _ _ _ _ cm6_hN cm6_hS
    (cm6_ck cmFar 4096 16384 13 37 (cm6H1 (cm6H2 (cm6H1 cm6Root))) 208823703 4149297187599075965396649955625859738840523575159354347443233843482204164499920518119424 13008733982457477586478656009648768368521856324545181752977201133436912179555963105788546576714392191606971190265672613009318477824 cm6_hN cm6_hS cm6_s1)
    (cm6_glue cmFar 4096 16384 (cm6H2 (cm6H2 (cm6H1 cm6Root))) _ _ _ _ cm6_hN cm6_hS
    (cm6_glue cmFar 4096 16384 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root)))) _ _ _ _ cm6_hN cm6_hS
    (cm6_ck cmFar 4096 16384 13 35 (cm6H1 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))) 219686269839 11835235195781872852400551880307605175713655177986420610219825590279713436658483213631488 175726820071515225599840308933805906206956411223708029916625092284466198423332347206694126194986808109997382482730068372514205073408 cm6_hN cm6_hS cm6_s2)
    (cm6_glue cmFar 4096 16384 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))) _ _ _ _ cm6_hN cm6_hS
    (cm6_glue cmFar 4096 16384 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root)))))) _ _ _ _ cm6_hN cm6_hS
    (cm6_ck cmFar 4096 16384 13 33 (cm6H1 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))) 1710356588523400392532081602240592191 46344324547342490745591501720281568623899049773790549667292245473536340108876613754552320 2536574914086218938552908192932356357502108425738192517001517124775633896161222092749593001412313148181049869520635139249507286384640 cm6_hN cm6_hS cm6_s3)
    (cm6_glue cmFar 4096 16384 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))) _ _ _ _ cm6_hN cm6_hS
    (cm6_glue cmFar 4096 16384 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root)))))))) _ _ _ _ cm6_hN cm6_hS
    (cm6_ck cmFar 4096 16384 13 31 (cm6H1 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))))) 1974212751630791480133617253674710299295333652657322154815953215 97007738971011556504138921074774295910905889840535590289566972134103263696235002696040448 16367671112428717704319958150964155083992862236463330096759423757446098626998325260992631684082378335742805615074624261015568528703488 cm6_hN cm6_hS cm6_s4)
    (cm6_ck cmFar 4096 16384 13 31 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))))) 349455734511390660347336800986178922053938296278256134504636706226595664383 143086666030515187845627680451172192614468294166138501492774895270958828270302165150466048 34948383057160206645665517637586570464531257768557553028513587809593225892890461525854614058431803042095599861574578078801980385394688 cm6_hN cm6_hS cm6_s5))
    (cm6_glue cmFar 4096 16384 (cm6H2 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root)))))))) _ _ _ _ cm6_hN cm6_hS
    (cm6_ck cmFar 4096 16384 13 31 (cm6H1 (cm6H2 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))))) 351554125047148694522463 40188688900789086567310293011102900235855819328188265841370238767650614356095144546009088 4355011167576112071188165841798145641734598944711636145709398710436901058478058032548984071984781653510870848055408349523249450713088 cm6_hN cm6_hS cm6_s6)
    (cm6_ck cmFar 4096 16384 13 31 (cm6H2 (cm6H2 (cm6H2 (cm6H1 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root))))))))) 175332390498371827434616180032827844200346434526541204047810158542030253269512601617220770925063496434607359 192766230227834634963456904563354694560621081682079651715658908989709550440174295072112640 48101060359280641775635196657658222074003434346010955123354258495382453303809782126979492583318389851654303871026766324016961300725760 cm6_hN cm6_hS cm6_s7))))
    (cm6_ck cmFar 4096 16384 13 34 (cm6H2 (cm6H2 (cm6H1 (cm6H2 (cm6H2 (cm6H1 cm6Root)))))) 96389755695424562147095 34149481219653791475759790249455025377373384926683319013701762371908672203524862948409344 3411337298020906471647197821837651275434000347158864803493021510282063744902964961717921388869977578384908525027788711242754051538944 cm6_hN cm6_hS cm6_s8)))
    (cm6_ck cmFar 4096 16384 13 36 (cm6H2 (cm6H2 (cm6H2 (cm6H1 cm6Root)))) 199 2688708788199147731720207407518913194425874055254383461831044223036161365098752532021248 8762966747332041494434144782511565315995378647426781082989405481148998158064485915352763323418502531829365338292091072189728555008 cm6_hN cm6_hS cm6_s9))))
    (cm6_ck cmFar 4096 16384 13 39 (cm6H2 cm6Root) 2484316676909061547456551007797887864240528016189704850981515617157847206891384250137873157631 155152151220524567174354053764914186638113702680560039827541829152999171465158621753507840 18585007177565494234303356243944459179349478687285290106415224336182306207276660127876377759750493575079474472880706432129479863173120 cm6_hN cm6_hS cm6_s10))
  le_rfl le_rfl

private theorem cm6_slab_eq : cmSlab 6 = cmBox (cm6Lo 16384 cm6Root) (cm6Hi 16384 cm6Root) := by
  unfold cmSlab
  congr 1 <;> funext i <;> fin_cases i <;> simp [cm6Lo, cm6Hi, cm6RB, cm6Root, cmAM, cmBM] <;> norm_num

theorem cm_far_slab_6 :
    (∫⁻ y in cmFar ∩ cmSlab 6, cmF 20 y ≤ ENNReal.ofReal (3 / 25)) ∧
      ∫⁻ y in cmFar ∩ cmSlab 6, cmF 32 y ≤ ENNReal.ofReal (1 / 2500) := by
  rw [cm6_slab_eq]
  obtain ⟨h1, h2⟩ := cm6_root
  constructor
  · exact h1.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  · exact h2.trans (ENNReal.ofReal_le_ofReal (by norm_num))

end GwPaper.Cr
