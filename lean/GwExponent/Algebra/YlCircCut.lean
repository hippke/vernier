-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlCut1D

/-!
# A good offset of the cube grid: few cut wires (package `YlCircCut`)

Source: LOCALITY.md sect. 1: "A related circuit statement follows by an identical shift of a grid of boxes ... The
probability that a wire is cut is at most its length divided by the side."

Statements (`s ≥ 1`, offsets `o ∈ [0, s)^d`).
* `yl_cut_box`: `#{o : cube_o(a) ≠ cube_o(b)} · s ≤ s^d · |a - b|₁` (union bound over the coordinates and
  `yl_cut1d` in each).
* `yl_good_offset_circ`: some offset cuts at most `wireLen / s` wires: `|cutW s o| · s ≤ wireLen`.

Proof plan.
* `yl_cut_box`: the filter is contained in `⋃_i {o : (a i - o i)/s ≠ (b i - o i)/s}` (if all coordinates agree the cubes
  agree, `funext`); `Finset.card_biUnion_le`. For fixed `i`, the indicator depends on `o i` only: by
  `Finset.prod_univ_sum` / `Finset.sum_prod_piFinset` (`∑_{o ∈ piFinset t} ∏_k f k (o k) = ∏_k ∑_{a ∈ t k} f k a`
  with `f k = if k = i then g else 1`) its count is `s^(d-1) · #{t < s : ...} ≤ s^(d-1) |a i - b i|` (`yl_cut1d`);
  multiply by `s` (`s^(d-1) · s = s^d` for `d ≥ 1`; for `d = 0` the filter is empty since `Fin 0 → ℤ` is a
  subsingleton); sum over `i` (`ylL1`, `Finset.mul_sum`).
* `yl_good_offset_circ`: double counting over the box `P = piFinset (fun _ => range s)` (card `s^d`):
  `∑_{o ∈ P} |cutW s o| · s = ∑_w #{o ∈ P : w cut} · s ≤ ∑_w s^d len(w) = s^d · wireLen` (`Finset.sum_comm`,
  `Finset.card_eq_sum_ones`, `Finset.sum_filter`, `yl_cut_box` with `a = srcPos w`, `b = dstPos w`); since
  `∑_{o ∈ P} wireLen = s^d wireLen`, `Finset.exists_le_of_sum_le` (P nonempty) gives an `o ∈ P` with
  `|cutW s o| · s ≤ wireLen`; use the offset `fun i => (o i : ℤ)`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} {d : ℕ}

/-- Count of offsets in the box whose `i`-th coordinate satisfies a predicate. -/
theorem yl_box_count (s : ℕ) (i : Fin d) (P : ℕ → Prop) [DecidablePred P] :
    ((Fintype.piFinset (fun _ : Fin d => range s)).filter (fun o : Fin d → ℕ => P (o i))).card =
      ((range s).filter P).card * s ^ (d - 1) := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : Fin d => range s)
    (fun k (t : ℕ) => if k = i then (if P t then 1 else 0) else 1)
  have h2 : ∀ o : Fin d → ℕ, (∏ k : Fin d, (if k = i then (if P (o k) then 1 else 0) else 1 : ℕ)) =
      if P (o i) then 1 else 0 := by
    intro o
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp only [h2] at h1
  rw [Finset.card_filter, ← h1, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
  have h3 : ∀ k : Fin d, k ≠ i → (∑ j ∈ range s, if k = i then (if P j then 1 else 0) else 1 : ℕ) = s := by
    intro k hk; simp [hk]
  rw [Finset.prod_congr rfl (fun k hk => h3 k (Finset.ne_of_mem_erase hk)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp [Finset.sum_boole]



theorem yl_cut_box (s : ℕ) (hs : 1 ≤ s) (a b : Fin d → ℤ) :
    ((Fintype.piFinset (fun _ : Fin d => range s)).filter
      (fun o : Fin d → ℕ => ylCube s (fun i => (o i : ℤ)) a ≠ ylCube s (fun i => (o i : ℤ)) b)).card * s ≤
        s ^ d * ylL1 a b := by
  classical
  set P := Fintype.piFinset (fun _ : Fin d => range s)
  have hsub : P.filter (fun o : Fin d → ℕ => ylCube s (fun i => (o i : ℤ)) a ≠ ylCube s (fun i => (o i : ℤ)) b) ⊆
      (univ : Finset (Fin d)).biUnion (fun i => P.filter (fun o : Fin d → ℕ =>
        (a i - (o i : ℤ)) / (s : ℤ) ≠ (b i - (o i : ℤ)) / (s : ℤ))) := by
    intro o ho
    simp only [mem_filter] at ho
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    by_contra hcon
    push Not at hcon
    apply ho.2
    funext i
    exact hcon i ho.1
  have hcard : ∀ i : Fin d, (P.filter (fun o : Fin d → ℕ =>
        (a i - (o i : ℤ)) / (s : ℤ) ≠ (b i - (o i : ℤ)) / (s : ℤ))).card ≤ (a i - b i).natAbs * s ^ (d - 1) := by
    intro i
    rw [yl_box_count s i (fun t : ℕ => (a i - (t : ℤ)) / (s : ℤ) ≠ (b i - (t : ℤ)) / (s : ℤ))]
    exact Nat.mul_le_mul_right _ (yl_cut1d s hs (a i) (b i))
  calc _ ≤ (∑ i : Fin d, (P.filter (fun o : Fin d → ℕ =>
        (a i - (o i : ℤ)) / (s : ℤ) ≠ (b i - (o i : ℤ)) / (s : ℤ))).card) * s :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ (∑ i : Fin d, (a i - b i).natAbs * s ^ (d - 1)) * s :=
        Nat.mul_le_mul_right _ (sum_le_sum fun i _ => hcard i)
    _ = ∑ i : Fin d, (a i - b i).natAbs * s ^ d := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        have : d = (d - 1) + 1 := by have := i.pos; omega
        conv_rhs => rw [this, pow_succ]
        ring
    _ = s ^ d * ylL1 a b := by
        rw [ylL1, mul_sum]
        exact sum_congr rfl fun i _ => mul_comm _ _


theorem yl_good_offset_circ (C : YlLayout ι d) (s : ℕ) (hs : 1 ≤ s) :
    ∃ o : Fin d → ℤ, (C.cutW s o).card * s ≤ C.wireLen := by
  classical
  set P := Fintype.piFinset (fun _ : Fin d => range s)
  have hne : P.Nonempty := ⟨fun _ => 0, by simp [P]; omega⟩
  have hPc : P.card = s ^ d := by simp [P]
  have key : ∑ o ∈ P, (C.cutW s (fun i => (o i : ℤ))).card * s ≤ ∑ _o ∈ P, C.wireLen := by
    have h1 : ∑ o ∈ P, (C.cutW s (fun i => (o i : ℤ))).card * s =
        ∑ w : C.Wire, (P.filter (fun o : Fin d → ℕ => ylCube s (fun i => (o i : ℤ)) (C.srcPos w) ≠
          ylCube s (fun i => (o i : ℤ)) (C.dstPos w))).card * s := by
      simp only [YlLayout.cutW, card_filter, sum_mul]
      rw [sum_comm]
    rw [h1, sum_const, hPc, smul_eq_mul, YlLayout.wireLen, mul_sum]
    exact sum_le_sum fun w _ => yl_cut_box s hs _ _
  obtain ⟨o, _, ho⟩ := exists_le_of_sum_le hne key
  exact ⟨fun i => (o i : ℤ), ho⟩

end GwExponent.Algebra
