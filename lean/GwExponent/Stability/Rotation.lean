-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Lemmas

/-!
# Rotating towards a good direction enters the event and avoids the veto

Deterministic. With `xₜ = cos t • x + sin t • z` and `score_rotate`:
for `t ≤ v = h/(16L²) ≤ 1/(16 L⁴)`, every score changes by less than `h/4`
(`sin² t · 2L² ≤ t h/8`, `2|sin t cos t ⟪g, z⟫| ≤ 2 t L² ≤ h/8`), and every near gate of the
clause gains at least `t/(8L²)` (`2 sin t cos t /(4L²) ≥ 0.49 t/L²` minus `t h/8 ≤ t/(8L²)`), hence
at least `δ` for `t ≥ u = 8L²δ`. Near gates then pass at `xₜ`; the other gates of the clause had
slack `> h`. If `xₜ` passed a clause of `A`, then `x` would pass it with relaxation `h/4 ≤ h`.
-/

namespace GwExponent

/-- Elementary bounds for a small positive angle `0 < t ≤ 1/16`: `3t/4 ≤ sin t`, `sin t ≤ t`
and `3/4 ≤ cos t`. -/
private lemma small_angle_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 16) :
    3 / 4 * t ≤ Real.sin t ∧ Real.sin t ≤ t ∧ 3 / 4 ≤ Real.cos t := by
  have ht2 : t ^ 2 ≤ 1 / 256 := by nlinarith
  refine ⟨?_, Real.sin_le ht0.le, ?_⟩
  · have h1 := Real.sin_gt_sub_cube ht0
    nlinarith [mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ 1 / 4 - t ^ 2 / 6)]
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith

/-- The two rotation error terms: the `sin² t` term is at most `t h / 8` and the cross term
`2 sin t cos t ⟪A x, z⟫` is at most `h / 8` in absolute value, when `16 L² t ≤ h`. -/
private lemma rot_terms_abs {d : ℕ} (g : Gate d) (x z : Sp d) {L h t : ℝ}
    (hsz : |g.score z| ≤ L ^ 2) (hsx : |g.score x| ≤ L ^ 2)
    (hG : |inner ℝ (g.grad x) z| ≤ L ^ 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 16) (htL : 16 * L ^ 2 * t ≤ h) :
    |Real.sin t ^ 2 * (g.score z - g.score x)| ≤ t * h / 8 ∧
      |2 * Real.sin t * Real.cos t * inner ℝ (g.grad x) z| ≤ h / 8 := by
  obtain ⟨hs1, hs2, hc1⟩ := small_angle_bounds ht0 ht1
  have hs0 : 0 ≤ Real.sin t := by linarith
  have hcabs : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hsabs : |Real.sin t| ≤ t := by rw [abs_of_nonneg hs0]; exact hs2
  have hza : |g.score z - g.score x| ≤ 2 * L ^ 2 := by
    have h1 := abs_le.mp hsz
    have h2 := abs_le.mp hsx
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hL2h : 2 * t * L ^ 2 ≤ h / 8 := by linarith
  constructor
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hs2sq : Real.sin t ^ 2 ≤ t ^ 2 := by nlinarith
    calc Real.sin t ^ 2 * |g.score z - g.score x| ≤ t ^ 2 * (2 * L ^ 2) :=
          mul_le_mul hs2sq hza (abs_nonneg _) (sq_nonneg _)
      _ = t * (2 * t * L ^ 2) := by ring
      _ ≤ t * (h / 8) := mul_le_mul_of_nonneg_left hL2h ht0.le
      _ = t * h / 8 := by ring
  · have hsc : |Real.sin t * Real.cos t| ≤ t := by
      rw [abs_mul]
      calc |Real.sin t| * |Real.cos t| ≤ t * 1 := mul_le_mul hsabs hcabs (abs_nonneg _) ht0.le
        _ = t := mul_one t
    have e : |2 * Real.sin t * Real.cos t * inner ℝ (g.grad x) z| =
        2 * |Real.sin t * Real.cos t| * |inner ℝ (g.grad x) z| := by
      rw [show 2 * Real.sin t * Real.cos t * inner ℝ (g.grad x) z =
          2 * (Real.sin t * Real.cos t) * inner ℝ (g.grad x) z by ring]
      rw [abs_mul, abs_mul, abs_two]
    rw [e]
    calc 2 * |Real.sin t * Real.cos t| * |inner ℝ (g.grad x) z| ≤ 2 * t * L ^ 2 :=
          mul_le_mul (by linarith) hG (abs_nonneg _) (by linarith)
      _ ≤ h / 8 := hL2h

/-- Deviation bound: for a rotation by `0 < t ≤ 1/16` with `16 L² t ≤ h`, every score changes by
at most `h / 4`. -/
private lemma rot_dev_abs {d : ℕ} (g : Gate d) (x z : Sp d) {L h t : ℝ}
    (hsz : |g.score z| ≤ L ^ 2) (hsx : |g.score x| ≤ L ^ 2)
    (hG : |inner ℝ (g.grad x) z| ≤ L ^ 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 16) (htL : 16 * L ^ 2 * t ≤ h) (hh : 0 ≤ h) :
    |g.score (Real.cos t • x + Real.sin t • z) - g.score x| ≤ h / 4 := by
  obtain ⟨k1, k2⟩ := rot_terms_abs g x z hsz hsx hG ht0 ht1 htL
  have th : t * h ≤ 1 * h := mul_le_mul_of_nonneg_right (by linarith) hh
  rw [score_rotate]
  have a1 := abs_le.mp k1
  have a2 := abs_le.mp k2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Near-gate gain: if `⟪A x, z⟫ ≥ 1/(4L²)`, `L² h ≤ 1` and `8 L² δ ≤ t`, then the score of the
rotated point exceeds the score at `x` by at least `δ`. -/
private lemma rot_gain {d : ℕ} (g : Gate d) (x z : Sp d) {L h t δ : ℝ} (hLpos : 0 < L ^ 2)
    (hsz : |g.score z| ≤ L ^ 2) (hsx : |g.score x| ≤ L ^ 2)
    (hG : |inner ℝ (g.grad x) z| ≤ L ^ 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 16) (htL : 16 * L ^ 2 * t ≤ h) (hLh : L ^ 2 * h ≤ 1)
    (hnear : 1 / (4 * L ^ 2) ≤ inner ℝ (g.grad x) z) (htδ : 8 * L ^ 2 * δ ≤ t) :
    δ ≤ g.score (Real.cos t • x + Real.sin t • z) - g.score x := by
  obtain ⟨k1, -⟩ := rot_terms_abs g x z hsz hsx hG ht0 ht1 htL
  obtain ⟨hs1, -, hc1⟩ := small_angle_bounds ht0 ht1
  have hs0 : 0 ≤ Real.sin t := by linarith
  have hc0 : 0 ≤ Real.cos t := by linarith
  have hsc9 : 9 * t ≤ 16 * (Real.sin t * Real.cos t) := by
    nlinarith [mul_le_mul hs1 hc1 (by norm_num) hs0]
  have hsc0 : 0 ≤ Real.sin t * Real.cos t := mul_nonneg hs0 hc0
  have hG1 : 1 ≤ inner ℝ (g.grad x) z * (4 * L ^ 2) := by
    rwa [div_le_iff₀ (by positivity)] at hnear
  have hG2 : 4 * (Real.sin t * Real.cos t) ≤
      16 * L ^ 2 * (Real.sin t * Real.cos t) * inner ℝ (g.grad x) z := by
    nlinarith [mul_le_mul_of_nonneg_left hG1 (by linarith : (0 : ℝ) ≤ 4 * (Real.sin t * Real.cos t))]
  have F1 := (abs_le.mp k1).1
  have P1 : 8 * L ^ 2 * (-(t * h / 8)) ≤
      8 * L ^ 2 * (Real.sin t ^ 2 * (g.score z - g.score x)) :=
    mul_le_mul_of_nonneg_left F1 (by positivity)
  have P2 : t * (L ^ 2 * h) ≤ t * 1 := mul_le_mul_of_nonneg_left hLh ht0.le
  rw [score_rotate]
  have key : 8 * L ^ 2 * δ ≤ 8 * L ^ 2 *
      (Real.sin t ^ 2 * (g.score z - g.score x) +
        2 * Real.sin t * Real.cos t * inner ℝ (g.grad x) z) := by
    nlinarith [P1, P2, hG2, hsc9, htδ]
  exact le_of_mul_le_mul_left key (by positivity)

/-- The rotation-avoids-veto statement. -/
theorem rotation_keeps {d : ℕ} {ι : Type*} (bank : ι → Gate d) (c : Finset ι) (A : PosEvent ι)
    (x z : Sp d) {δ h L : ℝ} (hL : 2 ≤ L) (hδ : 0 < δ) (hδh : δ ≤ h) (hhL : h ≤ L⁻¹ ^ 2)
    (huv : 8 * L ^ 2 * δ ≤ h / (16 * L ^ 2))
    (hpass : ∀ i ∈ c, (bank i).Pass δ x)
    (hnear : ∀ i ∈ c, |(bank i).score x - (bank i).b| ≤ h →
      1 / (4 * L ^ 2) ≤ inner ℝ ((bank i).grad x) z)
    (hzb : ∀ i, |(bank i).score z| ≤ L ^ 2 ∧ |inner ℝ ((bank i).grad x) z| ≤ L ^ 2)
    (hxb : ∀ i, |(bank i).score x| ≤ L ^ 2)
    (hveto : x ∉ A.set bank h) :
    ∀ t ∈ Set.Icc (8 * L ^ 2 * δ) (h / (16 * L ^ 2)),
      (∀ i ∈ c, (bank i).Pass 0 (Real.cos t • x + Real.sin t • z)) ∧
        Real.cos t • x + Real.sin t • z ∉ A.set bank 0 := by
  intro t ht
  obtain ⟨htδ, hthi⟩ := ht
  have hL0 : 0 < L := by linarith
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  have hLpos : 0 < L ^ 2 := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htδ
  have hh0 : 0 < h := lt_of_lt_of_le hδ hδh
  have htL : 16 * L ^ 2 * t ≤ h := by
    rw [le_div_iff₀ (by positivity)] at hthi
    linarith
  have hLh : L ^ 2 * h ≤ 1 := by
    have h1 : L ^ 2 * h ≤ L ^ 2 * (L⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hhL hLpos.le
    have h2 : L ^ 2 * (L⁻¹ ^ 2) = 1 := by field_simp
    linarith
  have hh1 : h ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hL2 hh0.le]
  have ht1 : t ≤ 1 / 16 := by nlinarith [mul_le_mul_of_nonneg_right hL2 ht0.le]
  have hdev : ∀ i, |(bank i).score (Real.cos t • x + Real.sin t • z) - (bank i).score x| ≤ h / 4 :=
    fun i => rot_dev_abs (bank i) x z (hzb i).1 (hxb i) (hzb i).2 ht0 ht1 htL hh0.le
  have hstep : ∀ i ∈ c, (bank i).Pass 0 (Real.cos t • x + Real.sin t • z) := by
    intro i hi
    have hp : (bank i).b - δ ≤ (bank i).score x := hpass i hi
    have hdi := abs_le.mp (hdev i)
    unfold Gate.Pass
    by_cases hnr : |(bank i).score x - (bank i).b| ≤ h
    · have hgain := rot_gain (bank i) x z hLpos (hzb i).1 (hxb i) (hzb i).2 ht0 ht1 htL hLh
        (hnear i hi hnr) htδ
      linarith
    · rw [not_le] at hnr
      rcases lt_abs.mp hnr with h1 | h1
      · linarith [hdi.1, hdi.2]
      · exfalso
        linarith
  refine ⟨hstep, ?_⟩
  intro hmem
  apply hveto
  simp only [PosEvent.set, Set.mem_ofPred_eq, PosEvent.Holds] at hmem ⊢
  obtain ⟨c', hc', hall⟩ := hmem
  refine ⟨c', hc', fun j hj => ?_⟩
  have hj0 : (bank j).b - 0 ≤ (bank j).score (Real.cos t • x + Real.sin t • z) := hall j hj
  have hdj := abs_le.mp (hdev j)
  unfold Gate.Pass
  linarith [hdj.1, hdj.2]

end GwExponent
