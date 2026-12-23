-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXKappa

/-!
# Moment-cumulant formula over patterns (package `SpXMomCum`)

Source: SPINE2.md Lemma 2.2, proof (moment-cumulant formula, vanishing of mixed cumulants, free letters, expansion
`κ_b(m) = ∑_e κ_{b,e} m^e`). For every position set `s`, word `w` and `μ`:
`∑_{P ∈ patsFrom s} κ_P ∏_{(B,e) ∈ P} blkF μ w B e = ∏_l μ_l^{[#(s ∩ w⁻¹ l) odd]}`.
The blocks on which `w` is not constant contribute `0` (that is the vanishing of joint cumulants of independent
coordinates); the sum over `e ∈ admE |B|` rebuilds `κ_{|B|}(μ_l)`.

Proof plan (strong induction on the fuel `n` in `patsN n s`, `s.card ≤ n`).
1. `s = ∅`: both sides `1` (`patsN`: `{[]}`; `momW` with empty filters: every count `0`).
2. `s` nonempty, `a0 = s.min' h`, `l0 = w a0`. Unfold `patsN (n+1) s`; `Finset.sum_biUnion` (pairwise disjoint:
   different first blocks / different `e` give different heads, `List.cons` injective) and `sum_image`.
3. `blkF μ w B e = if (∀ a ∈ B, w a = l0) then μ l0 ^ e else 0` for `a0 ∈ B` (only `l = l0` survives).
   So only `B ⊆ F0 := s.filter (w · = l0)` contribute.
4. `∑_{e ∈ admE |B|} kapC |B| e * μ l0 ^ e = (kapP |B|).eval (μ l0)` (`Polynomial.eval_eq_sum_range`;
   the terms outside `admE` vanish by `kapC_eq_zero_of_lt`, `kapC_parity`, and `kapC_values` for `b = 1, e = 0`).
5. Induction hypothesis on `s \ B` (`card` drops since `a0 ∈ B`): `momW μ (s \ B) w`.
   `momW μ (s \ B) w = (∏_{l ≠ l0} …) · μ l0^{[(#F0 - #B) odd]}` (`Finset.filter_sdiff`, `card_sdiff`).
6. Group `B` by `k + 1 = #B`: there are `C(#F0 - 1, k)` sets `B ⊆ F0` with `a0 ∈ B`, `#B = k + 1`
   (`Finset.card_powersetCard` on `F0.erase a0`, map `insert a0`).
7. `∑_{k < #F0} C(#F0 - 1, k) κ_{k+1}(m) M_{#F0-1-k}(m) = M_{#F0}(m)` is `kapP_succ (#F0 - 1)` evaluated at
   `m = μ l0` (the `k = #F0 - 1` term is `κ_{#F0} · M_0`). Multiply by `∏_{l ≠ l0}` (`Finset.prod_erase_mul`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- A block containing `a0` has test factor `μ(w a0)^e` if `w` is constant on it, and `0` otherwise. -/
theorem blkF_of_mem (μ : ι → ℝ) (w : Fin D → ι) {B : Finset (Fin D)} {a0 : Fin D} (ha : a0 ∈ B) (e : ℕ) :
    blkF μ w B e = if ∀ a ∈ B, w a = w a0 then μ (w a0) ^ e else 0 := by
  unfold blkF
  rw [Finset.sum_eq_single (w a0)]
  · intro l _ hl
    rw [if_neg]
    intro hall
    exact hl (hall a0 ha).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coefficient sum over admissible exponents rebuilds the cumulant polynomial at `m`. -/
theorem sum_admE_kapC (b : ℕ) (m : ℝ) :
    ∑ e ∈ admE b, kapC b e * m ^ e = (kapP b).eval m := by
  -- the terms of `range (b+1)` outside `admE b` vanish
  have h1 : ∑ e ∈ admE b, kapC b e * m ^ e = ∑ e ∈ range (b + 1), kapC b e * m ^ e := by
    apply Finset.sum_subset (filter_subset _ _)
    intro e he hnot
    by_cases hp : e % 2 = b % 2
    · have himp : ¬ (b = 1 → e = 1) := fun h => hnot (mem_filter.mpr ⟨he, hp, h⟩)
      obtain ⟨rfl, he1⟩ := not_imp.mp himp
      have he0 : e = 0 := by
        have := Finset.mem_range.mp he
        omega
      subst he0
      simp [kapC_values.2.1]
    · simp [kapC_parity (b := b) (e := e) hp]
  -- the cumulant polynomial has no coefficients beyond `b`
  have h2 : (kapP b).eval m = ∑ e ∈ range (b + 1), kapC b e * m ^ e := by
    rw [Polynomial.eval_eq_sum_range' (n := (kapP b).natDegree + b + 1) (by omega)]
    symm
    apply Finset.sum_subset
    · exact Finset.range_subset_range.mpr (by omega)
    · intro e _ he
      rw [Finset.mem_range, not_lt] at he
      have hz : kapC b e = 0 := kapC_eq_zero_of_lt (by omega)
      rw [hz, zero_mul]
  rw [h1, h2]

/-- Moment-cumulant identity for the polynomials `κ` and `M` (`kapP_succ` in coefficient-free form). -/
theorem sum_choose_kapP_momP (n : ℕ) :
    ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℝ) • (kapP (k + 1) * momP (n - k)) = momP (n + 1) := by
  have h := kapP_succ n
  rw [Finset.sum_range_succ]
  have h0 : momP (n - n) = 1 := by simp [momP]
  rw [h0, Nat.choose_self, mul_one]
  simp only [Nat.cast_one, one_smul]
  rw [h]
  ring

/-- Splitting of `patsN` at the least element of a nonempty set. -/
theorem sum_patsN_succ (n : ℕ) (f : List (Finset (Fin D) × ℕ) → ℝ) (s : Finset (Fin D)) (h : s.Nonempty) :
    ∑ P ∈ patsN (n + 1) s, f P =
      ∑ B ∈ s.powerset.filter (fun B => s.min' h ∈ B), ∑ e ∈ admE B.card,
        ∑ Q ∈ patsN n (s \ B), f ((B, e) :: Q) := by
  rw [patsN, dif_pos h, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.sum_image]
      intro Q _ Q' _ hQ
      exact List.cons_injective hQ
    · intro e _ e' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro P hP hP'
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨Q', _, hQ'⟩ := Finset.mem_image.mp hP'
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hQ'
      exact hne hQ'.1.symm
  · intro B _ B' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨e, _, hP⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨e', _, hP'⟩ := Finset.mem_biUnion.mp hP'
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q', _, hQ'⟩ := Finset.mem_image.mp hP'
    simp only [List.cons.injEq, Prod.mk.injEq] at hQ'
    exact hne hQ'.1.1.symm

/-- The moment of a word is split at one letter `l0`: the other letters times the moment of `l0`. -/
theorem momW_split (μ : ι → ℝ) (w : Fin D → ι) (s : Finset (Fin D)) (l0 : ι) :
    momW μ s w = (∏ l ∈ univ.erase l0, if (s.filter (fun a => w a = l)).card % 2 = 1 then μ l else 1) *
      (momP (s.filter (fun a => w a = l0)).card).eval (μ l0) := by
  unfold momW
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ l0), mul_comm]
  congr 1
  by_cases hc : (s.filter (fun a => w a = l0)).card % 2 = 1 <;> simp [momP, hc]

/-- Moment of the word after removing a block on which `w` is constant with value `l0`. -/
theorem momW_sdiff (μ : ι → ℝ) (w : Fin D → ι) (s B : Finset (Fin D)) (hBs : B ⊆ s) (l0 : ι)
    (hB : ∀ a ∈ B, w a = l0) :
    momW μ (s \ B) w = (∏ l ∈ univ.erase l0, if (s.filter (fun a => w a = l)).card % 2 = 1 then μ l else 1) *
      (momP ((s.filter (fun a => w a = l0)).card - B.card)).eval (μ l0) := by
  rw [momW_split μ w (s \ B) l0]
  have hsub : B ⊆ s.filter (fun a => w a = l0) := fun a ha => mem_filter.mpr ⟨hBs ha, hB a ha⟩
  have hF2 : (s \ B).filter (fun a => w a = l0) = (s.filter (fun a => w a = l0)) \ B := by
    ext a
    simp only [mem_filter, mem_sdiff]
    tauto
  congr 1
  · apply Finset.prod_congr rfl
    intro l hl
    have hne : l ≠ l0 := Finset.ne_of_mem_erase hl
    have hF1 : (s \ B).filter (fun a => w a = l) = s.filter (fun a => w a = l) := by
      ext a
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, fun hBa => hne ?_⟩, h3⟩
        exact h3.symm.trans (hB a hBa)
    rw [hF1]
  · rw [hF2, Finset.card_sdiff_of_subset hsub]

/-- Binomial identity over the sets through `a0` (SPINE2 Lemma 2.2, the sum over blocks). -/
theorem sum_kapP_momP (F : Finset (Fin D)) (a0 : Fin D) (ha : a0 ∈ F) (m : ℝ) :
    ∑ B ∈ F.powerset.filter (fun B => a0 ∈ B), (kapP B.card).eval m * (momP (F.card - B.card)).eval m
      = (momP F.card).eval m := by
  obtain ⟨n, hn⟩ : ∃ n, F.card = n + 1 :=
    ⟨F.card - 1, by have := Finset.card_pos.mpr ⟨a0, ha⟩; omega⟩
  have himg : F.powerset.filter (fun B => a0 ∈ B) = (F.erase a0).powerset.image (insert a0) := by
    ext B
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hB, haB⟩
      exact ⟨B.erase a0, Finset.erase_subset_erase a0 hB, Finset.insert_erase haB⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨Finset.insert_subset_iff.mpr ⟨ha, hT.trans (Finset.erase_subset _ _)⟩,
        Finset.mem_insert_self _ _⟩
  have hnot : ∀ T ∈ (F.erase a0).powerset, a0 ∉ T := fun T hT h =>
    (mem_erase.mp (mem_powerset.mp hT h)).1 rfl
  have hinj : Set.InjOn (insert a0) ((F.erase a0).powerset : Set (Finset (Fin D))) := by
    intro T hT T' hT' heq
    have h1 := congrArg (fun X => X.erase a0) heq
    rwa [Finset.erase_insert (hnot T hT), Finset.erase_insert (hnot T' hT')] at h1
  rw [himg, Finset.sum_image hinj]
  have hcard : (F.erase a0).card = n := by
    rw [Finset.card_erase_of_mem ha, hn]
    rfl
  have hsum : ∀ T ∈ (F.erase a0).powerset,
      (kapP (insert a0 T).card).eval m * (momP (F.card - (insert a0 T).card)).eval m =
        (kapP (T.card + 1)).eval m * (momP (n - T.card)).eval m := by
    intro T hT
    rw [Finset.card_insert_of_notMem (hnot T hT), hn]
    simp only [Nat.add_sub_add_right]
  rw [Finset.sum_congr rfl hsum]
  refine (Finset.sum_powerset_apply_card
    (fun k : ℕ => (kapP (k + 1)).eval m * (momP (n - k)).eval m)).trans ?_
  rw [hcard, hn]
  have hpoly := congrArg (Polynomial.evalRingHom m) (sum_choose_kapP_momP n)
  rw [map_sum] at hpoly
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, Polynomial.eval_mul, smul_eq_mul] at hpoly
  rw [← hpoly]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [nsmul_eq_mul]

/-- Block sum of the cumulant weights against the block test factor. -/
theorem sum_blk_kapC (a0 : Fin D) (μ : ι → ℝ) (w : Fin D → ι) (B : Finset (Fin D)) (ha : a0 ∈ B) :
    ∑ e ∈ admE B.card, kapC B.card e * blkF μ w B e =
      if ∀ a ∈ B, w a = w a0 then (kapP B.card).eval (μ (w a0)) else 0 := by
  by_cases h : ∀ a ∈ B, w a = w a0
  · rw [if_pos h, ← sum_admE_kapC]
    exact Finset.sum_congr rfl (fun e _ => by rw [blkF_of_mem μ w ha, if_pos h])
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun e _ => by rw [blkF_of_mem μ w ha, if_neg h, mul_zero])

/-- Moment-cumulant formula for a word, by induction on the fuel `n` with `s.card ≤ n`. -/
theorem momcum_fuel (μ : ι → ℝ) (w : Fin D → ι) (n : ℕ) (s : Finset (Fin D)) (hs : s.card ≤ n) :
    ∑ P ∈ patsN n s, patKap P * patF μ w P = momW μ s w := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    subst hs0
    simp [patsN, momW, patKap, patF]
  | succ n ih =>
    by_cases hne : s.Nonempty
    · rw [sum_patsN_succ n _ s hne]
      have hterm : ∀ B ∈ s.powerset.filter (fun B => s.min' hne ∈ B),
          ∑ e ∈ admE B.card, ∑ Q ∈ patsN n (s \ B),
            patKap ((B, e) :: Q) * patF μ w ((B, e) :: Q) =
          (if ∀ a ∈ B, w a = w (s.min' hne) then (kapP B.card).eval (μ (w (s.min' hne))) else 0) *
            momW μ (s \ B) w := by
        intro B hB
        have haB : s.min' hne ∈ B := (mem_filter.mp hB).2
        have hBs : B ⊆ s := mem_powerset.mp (mem_filter.mp hB).1
        have hcard : (s \ B).card ≤ n := by
          rw [Finset.card_sdiff_of_subset hBs]
          have := Finset.card_pos.mpr ⟨_, haB⟩
          omega
        calc ∑ e ∈ admE B.card, ∑ Q ∈ patsN n (s \ B),
              patKap ((B, e) :: Q) * patF μ w ((B, e) :: Q)
            = ∑ e ∈ admE B.card, kapC B.card e * blkF μ w B e * momW μ (s \ B) w := by
              refine Finset.sum_congr rfl (fun e _ => ?_)
              rw [← ih (s \ B) hcard, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun Q _ => ?_)
              simp only [patKap, patF, List.map_cons, List.prod_cons]
              ring
          _ = (∑ e ∈ admE B.card, kapC B.card e * blkF μ w B e) * momW μ (s \ B) w := by
              rw [Finset.sum_mul]
          _ = (if ∀ a ∈ B, w a = w (s.min' hne) then (kapP B.card).eval (μ (w (s.min' hne))) else 0) *
              momW μ (s \ B) w := by
              rw [sum_blk_kapC (s.min' hne) μ w B haB]
      refine (Finset.sum_congr rfl hterm).trans ?_
      have hF : ∀ B ∈ s.powerset.filter (fun B => s.min' hne ∈ B),
          (if ∀ a ∈ B, w a = w (s.min' hne) then (kapP B.card).eval (μ (w (s.min' hne))) else 0) *
            momW μ (s \ B) w =
          (∏ l ∈ univ.erase (w (s.min' hne)), if (s.filter (fun a => w a = l)).card % 2 = 1 then μ l else 1) *
            (if ∀ a ∈ B, w a = w (s.min' hne) then
              (kapP B.card).eval (μ (w (s.min' hne))) *
                (momP ((s.filter (fun a => w a = w (s.min' hne))).card - B.card)).eval (μ (w (s.min' hne)))
              else 0) := by
        intro B hB
        have hBs : B ⊆ s := mem_powerset.mp (mem_filter.mp hB).1
        by_cases hc : ∀ a ∈ B, w a = w (s.min' hne)
        · rw [if_pos hc, if_pos hc, momW_sdiff μ w s B hBs _ hc]
          ring
        · rw [if_neg hc, if_neg hc]
          simp
      rw [Finset.sum_congr rfl hF, ← Finset.mul_sum, momW_split μ w s (w (s.min' hne))]
      congr 1
      rw [← Finset.sum_filter]
      have hFset : (s.powerset.filter (fun B => s.min' hne ∈ B)).filter
          (fun B => ∀ a ∈ B, w a = w (s.min' hne)) =
          (s.filter (fun a => w a = w (s.min' hne))).powerset.filter (fun B => s.min' hne ∈ B) := by
        ext B
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨⟨hBs, haB⟩, hc⟩
          exact ⟨fun a ha => mem_filter.mpr ⟨hBs ha, hc a ha⟩, haB⟩
        · rintro ⟨hBF, haB⟩
          exact ⟨⟨fun a ha => (mem_filter.mp (hBF ha)).1, haB⟩, fun a ha => (mem_filter.mp (hBF ha)).2⟩
      rw [hFset]
      exact sum_kapP_momP (s.filter (fun a => w a = w (s.min' hne))) (s.min' hne)
        (mem_filter.mpr ⟨Finset.min'_mem s hne, rfl⟩) (μ (w (s.min' hne)))
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hs0
      simp [patsN, momW, patKap, patF]

theorem momcum (μ : ι → ℝ) (w : Fin D → ι) (s : Finset (Fin D)) :
    ∑ P ∈ patsFrom s, patKap P * patF μ w P = momW μ s w := by
  exact momcum_fuel μ w s.card s le_rfl

end GwExponent.Algebra
