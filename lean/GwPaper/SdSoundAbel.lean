-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdSumLemmas

/-!
# Sd: the dual clauses (U_miss, suffix, prefix, final bound) in real numbers (package)

Scales: `SC = wDen · 2^40`, `w = wN / wDen`, `u = -uN / 2^40`, `sAct = sZ / 2^40`, `ν_j = nuN_j / SC`,
`U_miss = -UN / SC`, `D_neg = -DnegN / SC`, `Λ = LN / (LD · SC)`. So `w · u = -(wN uN) / SC`,
`w · sAct = wN sZ / SC`, and every integer clause of `sdCheck` divided by `SC` (or multiplied by the
positive `Λ`) is the corresponding real clause of `S2CertAt`.

Proof plans (all: unfold, cast, `sd_mkRat_cast`, `sdSumN_cast`/`sdSumZ_cast`, `List.sum_map_mul_right`/
`List.sum_map_div`-type rewriting `(l.map (fun e => g e / SC)).sum = (l.map g).sum / SC`
(`List.sum_map_div_const` or induction), `div_le_div_iff_of_pos_right`):
* `sd_umiss_real`: `w · u = -(wN · uN)/SC` termwise; the list sum is `-(sdSumN (wN·uN))/SC ≥ -UN/SC`.
* `sd_suffix_real`: termwise `w · sAct = (wN · sZ)/SC` inside the `if`; the integer inequality
  `nuSuf - DnegN ≤ sdSufRhs` cast to `ℝ` and divided by `SC > 0`. Note `sdSufRhs` sums
  `if a ≤ r ≤ b then wN sZ else 0` over all edges, i.e. the filtered sum (`sd`-style `List.sum_map_ite`).
* `sd_prefix_real`: `(nuPre / SC) ≤ (LN / (LD SC)) · (4 mb)` ⇔ `nuPre · LD ≤ LN · 4 mb` (`field_simp`,
  `div_le_iff₀`).
* `sd_final_real`: `sdCheckFinal` is `200 Cn LN < LD (99 Σν - 100 UN - 100 DnegN - 10 SC)` in `ℤ`; cast to `ℝ`,
  `lt_div_iff₀` (Λ > 0), `field_simp`, `linarith`/`nlinarith` after clearing denominators
  (`(1 - 1/100) = 99/100`, `(1 - 9/10) = 1/10`).
-/

namespace GwPaper.Sg

/-- The `mkRat` edge fields as real numbers on the common scale `SC`. -/
private theorem sd_umiss_term (c : SdCert) (hw : 0 < c.wDen) (e : SdEdge) :
    (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.u : ℚ) : ℝ) = -((e.wN * e.uN : ℕ) : ℝ) / (c.SC : ℝ) := by
  have hw' : (c.wDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  simp only [SdEdge.toEdgeQ]
  rw [sd_mkRat_cast _ _ (by positivity)]
  simp only [SdCert.SC]
  push_cast
  field_simp

private theorem sd_umiss_list (c : SdCert) (hw : 0 < c.wDen) (l : List SdEdge) :
    (l.map (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.u : ℚ) : ℝ))).sum =
      -((sdSumN (fun e : SdEdge => e.wN * e.uN) l : ℕ) : ℝ) / (c.SC : ℝ) := by
  induction l with
  | nil => simp [sdSumN]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, sdSumN, ih, sd_umiss_term c hw x]
    push_cast
    ring

private theorem sd_suffix_term (c : SdCert) (hw : 0 < c.wDen) (e : SdEdge) :
    (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.sAct : ℚ) : ℝ) = ((e.wN : ℤ) * e.sZ : ℤ) / (c.SC : ℝ) := by
  have hw' : (c.wDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  simp only [SdEdge.toEdgeQ]
  rw [sd_mkRat_cast _ _ (by positivity)]
  simp only [SdCert.SC]
  push_cast
  field_simp

private theorem sd_suffix_list (c : SdCert) (hw : 0 < c.wDen) (r : ℕ) (l : List SdEdge) :
    ((l.filter (fun e => Nat.ble e.a r && Nat.ble r e.b)).map
        (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.sAct : ℚ) : ℝ))).sum =
      ((sdSumZ (fun e : SdEdge => if Nat.ble e.a r && Nat.ble r e.b then (e.wN : ℤ) * e.sZ else 0) l : ℤ) : ℝ)
        / (c.SC : ℝ) := by
  induction l with
  | nil => simp [sdSumZ]
  | cons x xs ih =>
    by_cases hp : (Nat.ble x.a r && Nat.ble r x.b) = true
    · simp only [List.filter_cons, hp, ite_true, List.map_cons, List.sum_cons, sdSumZ, ih,
        sd_suffix_term c hw x]
      push_cast
      ring
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, ite_false, zero_add, sdSumZ]
      exact ih

theorem sd_umiss_real (c : SdCert) (hw : 0 < c.wDen)
    (h : sdSumN (fun e : SdEdge => e.wN * e.uN) c.edges ≤ c.UN) :
    -(c.UN : ℝ) / c.SC ≤
      (c.edges.map (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.u : ℚ) : ℝ))).sum := by
  rw [sd_umiss_list c hw c.edges]
  have hS : ((sdSumN (fun e : SdEdge => e.wN * e.uN) c.edges : ℕ) : ℝ) ≤ (c.UN : ℝ) := by
    exact_mod_cast h
  have hSC : (0 : ℝ) < (c.SC : ℝ) := by
    unfold SdCert.SC
    push_cast
    have : (0 : ℝ) < c.wDen := by exact_mod_cast hw
    positivity
  exact div_le_div_of_nonneg_right (neg_le_neg hS) hSC.le

theorem sd_suffix_real (c : SdCert) (hw : 0 < c.wDen) (r : ℕ)
    (h : ((sdSumN id (c.nuN.drop r) : ℕ) : ℤ) - (c.DnegN : ℤ) ≤ sdSufRhs c.edges r) :
    ((sdSumN id (c.nuN.drop r) : ℕ) : ℝ) / c.SC + -(c.DnegN : ℝ) / c.SC ≤
      ((c.edges.filter (fun e => Nat.ble e.a r && Nat.ble r e.b)).map
        (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.sAct : ℚ) : ℝ))).sum := by
  rw [sd_suffix_list c hw r c.edges]
  unfold sdSufRhs at h
  have h2 : ((sdSumN id (c.nuN.drop r) : ℕ) : ℝ) - (c.DnegN : ℝ) ≤
      ((sdSumZ (fun e : SdEdge => if Nat.ble e.a r && Nat.ble r e.b then (e.wN : ℤ) * e.sZ else 0)
        c.edges : ℤ) : ℝ) := by
    exact_mod_cast h
  have hSC : (0 : ℝ) < (c.SC : ℝ) := by
    unfold SdCert.SC
    push_cast
    have : (0 : ℝ) < c.wDen := by exact_mod_cast hw
    positivity
  have e : ((sdSumN id (c.nuN.drop r) : ℕ) : ℝ) / c.SC + -(c.DnegN : ℝ) / c.SC =
      (((sdSumN id (c.nuN.drop r) : ℕ) : ℝ) - (c.DnegN : ℝ)) / c.SC := by ring
  rw [e]
  exact div_le_div_of_nonneg_right h2 hSC.le

theorem sd_prefix_real (c : SdCert) (hw : 0 < c.wDen) (hLD : 0 < c.LD) (r : ℕ)
    (h : sdSumN id (c.nuN.take (r + 1)) * c.LD ≤ c.LN * (4 * c.mbs.getD r 0)) :
    ((sdSumN id (c.nuN.take (r + 1)) : ℕ) : ℝ) / c.SC ≤
      (c.LN : ℝ) / (c.LD * c.SC) * (4 * (c.mbs.getD r 0 : ℝ)) := by
  have h' : ((sdSumN id (c.nuN.take (r + 1)) : ℕ) : ℝ) * (c.LD : ℝ) ≤
      (c.LN : ℝ) * (4 * (c.mbs.getD r 0 : ℝ)) := by
    exact_mod_cast h
  have hSC : (0 : ℝ) < (c.SC : ℝ) := by
    unfold SdCert.SC
    push_cast
    have : (0 : ℝ) < c.wDen := by exact_mod_cast hw
    positivity
  have hLDr : (0 : ℝ) < (c.LD : ℝ) := by exact_mod_cast hLD
  have e : (c.LN : ℝ) / (c.LD * c.SC) * (4 * (c.mbs.getD r 0 : ℝ)) =
      ((c.LN : ℝ) * (4 * (c.mbs.getD r 0 : ℝ))) / ((c.LD : ℝ) * c.SC) := by ring
  rw [e, div_le_div_iff₀ hSC (mul_pos hLDr hSC)]
  have := mul_le_mul_of_nonneg_right h' hSC.le
  nlinarith [this]

theorem sd_final_real (c : SdCert) (hw : 0 < c.wDen) (hLN : 0 < c.LN) (hLD : 0 < c.LD)
    (h : sdCheckFinal c = true) :
    2 * (c.Cn : ℝ) <
      ((1 - 1 / 100) * (((sdSumN id c.nuN : ℕ) : ℝ) / c.SC) + -(c.UN : ℝ) / c.SC + -(c.DnegN : ℝ) / c.SC -
        (1 - 9 / 10)) / ((c.LN : ℝ) / (c.LD * c.SC)) := by
  simp only [sdCheckFinal, decide_eq_true_eq] at h
  have h' : (200 * (c.Cn : ℝ) * (c.LN : ℝ)) <
      (c.LD : ℝ) * (99 * ((sdSumN id c.nuN : ℕ) : ℝ) - 100 * (c.UN : ℝ) - 100 * (c.DnegN : ℝ) -
        10 * (c.SC : ℝ)) := by
    exact_mod_cast h
  have hSC : (0 : ℝ) < (c.SC : ℝ) := by
    unfold SdCert.SC
    push_cast
    have : (0 : ℝ) < c.wDen := by exact_mod_cast hw
    positivity
  have hLNr : (0 : ℝ) < (c.LN : ℝ) := by exact_mod_cast hLN
  have hLDr : (0 : ℝ) < (c.LD : ℝ) := by exact_mod_cast hLD
  have hX : (1 - 1 / 100) * (((sdSumN id c.nuN : ℕ) : ℝ) / c.SC) + -(c.UN : ℝ) / c.SC +
      -(c.DnegN : ℝ) / c.SC - (1 - 9 / 10) =
      (99 * ((sdSumN id c.nuN : ℕ) : ℝ) - 100 * (c.UN : ℝ) - 100 * (c.DnegN : ℝ) - 10 * (c.SC : ℝ)) /
        (100 * (c.SC : ℝ)) := by
    field_simp
    ring
  rw [hX, div_div_eq_mul_div, lt_div_iff₀ hLNr]
  have e2 : (99 * ((sdSumN id c.nuN : ℕ) : ℝ) - 100 * (c.UN : ℝ) - 100 * (c.DnegN : ℝ) - 10 * (c.SC : ℝ)) /
        (100 * (c.SC : ℝ)) * ((c.LD : ℝ) * (c.SC : ℝ)) =
      (c.LD : ℝ) * (99 * ((sdSumN id c.nuN : ℕ) : ℝ) - 100 * (c.UN : ℝ) - 100 * (c.DnegN : ℝ) -
        10 * (c.SC : ℝ)) / 100 := by
    field_simp
  rw [e2]
  linarith

end GwPaper.Sg
