-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoChirpInst
import GwExponent.Algebra.YoChirpAsymp
import GwExponent.Algebra.YoLabelTV
import GwExponent.Algebra.YoShiftAvg
import GwExponent.Algebra.YoHit
import GwExponent.Algebra.YoCap
import GwExponent.Algebra.YoCoin

/-!
# Part Yo, headline theorems: replacing each Gaussian sample by one sign bit

Sources: `ONE_BIT.md`, `BOOLEAN.md` (design, deviations and the list of what stays
informal: the design report). Data: real vectors `y : ι → ℝ` with law
`N(μ, I)` (`gShift μ`, null `gNull ι`), or sign vectors `x : ι → Bool` with the product law `prodLaw a` of means `a`
(null `nullLaw`). Tests are randomised: functions with values in `[0,1]` (measurable on the Gaussian side).
No named hypotheses.

1. `yo_main_sign_to_gauss` (signs → Gaussian, any finite index set): for `L ≥ 1` and every measurable Gaussian test
   `g`, the sign test `simTest L g` (run `g` on the output of the PRODUCT kernel `clipKer`, density
   `φ(y)(1 + u clip(y,-L,L)/L)` per sign) has values in `[0,1]`, the SAME null acceptance as `g` under `N(0, I)`, and
   for all `μ` with `|μⱼ| L ≤ 1/2`: `|E_{signs with means Lμ}(simTest) - P_{N(μ,I)}(g)| ≤ ½ √(exp(2S) - 1)`,
   `S = 2(e-2) ∑ μⱼ⁴ + 8 e^{-L²/2}/L² ∑ μⱼ²`. `yo_main_sign_to_gauss_set`: the same for acceptance sets.
   `yo_main_err1_small`: the error is `≤ √S` when `S ≤ 1/2`.
2. `yo_main_kernel`: `clipKer L b` is a probability measure with density `φ(y)(1 + sgn b · clip(y,-L,L)/L)`.
3. `yo_main_gauss_to_sign` (Gaussian → signs): for every sign test `f`, the Gaussian test `f ∘ signVec` (take signs) is
   measurable with values in `[0,1]`, has the SAME null acceptance, and for `|μⱼ| ≤ 1/2`:
   `|P_{N(√(π/2) μ, I)}(f ∘ signVec) - E_{prodLaw μ}(f)| ≤ ½ √(exp(π²/108 ∑ μⱼ⁶) - 1)`.
   `yo_main_sign_mean_cubic`: `|2Φ(√(π/2) x) - 1 - x| ≤ (π/12)|x|³`.
4. `yo_main_chirp_explicit`: the Boolean chirp problem (`n = m³`, `n²` labels, sign amplitude `0 ≤ h ≤ √n/2`):
   both maps with the explicit errors `yoChirpErr1 m h L`, `yoChirpErr2 m h`, label by label and for the uniform
   label mixtures.
5. `yo_main_chirp_equiv`: for every `a ≥ 0` and `ε > 0`, for all large `m`, with `h = (log n)^a`, `L = 2√(log n)`:
   every Gaussian test at amplitude `h/L` becomes a sign test at amplitude `h` with the same null acceptance and mixture
   acceptance within `ε`; every sign test at amplitude `h` becomes a Gaussian test at amplitude `√(π/2) h` with the same
   null acceptance and mixture acceptance within `ε`. (Statistical equivalence up to the polylogarithmic amplitude factor
   `√(π/2) · 2√(log n)`; operation counts are NOT part of the statement.)
6. Label side: `yo_main_label_tv` (TV continuity of the sign law in a real label), `yo_main_offgrid_gap` (a gap
   `≥ Δ/2` at `θ` gives a gap `≥ Δ/4` on the sup-norm ball of radius `Δ/(4h)`), `yo_main_good_fraction`
   (`≥ (Δ/2) N` labels carry gap `≥ Δ/2`), `yo_main_shift` (random cubic-phase shifts of Gaussian data: null
   unchanged, power = average power over shifted labels), `yo_main_hit_prob` (a uniform shift on a box hits a union of
   separated cubes with probability `≥ |G| (2r)³ / vol(box)`), `yo_main_chirp_coin_round` (coin rounding).
7. `yo_main_cost_cap`: alarm on timeout at a cap `K` with `E₀ W ≤ η K` raises the null size by at most `η` and does not
   lower the acceptance under any law.

Proof plan. 1: `yo_simTest_mem`, `yo_expect_null_simTest`, `yo_sign_to_gauss_err` (with `L ≥ 1 > 0`).
Set version: `g = A.indicator 1` (`measurable_one.indicator hA`, values in `{0,1}`), `integral_indicator_one`,
`gProb`, `measureReal_def`. Small error: `yo_errfun_small` with `2S ≤ 1` (`√(2S/2) = √S`), `unfold yoErr1`.
2: `yo_clipKer_isProb`, `yo_clipKer_density`. 3: `measurable_comp_signVec`, range from `hf01`,
`yo_integral_signVec_null`, `yo_gauss_to_sign_err`; `yo_gSignMean_cubic`. 4: `yo_chirp_sign_to_gauss`,
`yo_chirp_sign_to_gauss_mix`, `yo_chirp_gauss_to_sign`, `yo_chirp_gauss_to_sign_mix`. 5: `yo_chirp_asymp a ha hε`
gives `M` and the four conditions; then 4 and the null statements of 1 and 3 (`yoL m ≥ 1 > 0`).
6: `yo_chirp_label_tv`, `yo_offgrid_gap`, `yo_good_fraction`, `yo_shiftTest_*`, `yo_hit_prob`, `yo_chirp_coin_round`.
7: `yo_capTest_mem`, `yo_capTest_measurable`, `yo_cap_power`, `yo_cap_null`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

/-! ### 1-3. The two maps, generic -/

theorem yo_main_sign_to_gauss {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ} (hL : 1 ≤ L)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    (∀ x, 0 ≤ simTest L g x ∧ simTest L g x ≤ 1) ∧
      expect nullLaw (simTest L g) = ∫ y, g y ∂(gNull ι) ∧
      ∀ μ : ι → ℝ, (∀ j, |μ j| * L ≤ 1 / 2) →
        |expect (prodLaw (fun j => L * μ j)) (simTest L g) - ∫ y, g y ∂(gShift μ)| ≤ yoErr1 L μ := by
  have hL0 : 0 < L := by linarith
  refine ⟨fun x => yo_simTest_mem hL0 g hg hg01 x,
    yo_expect_null_simTest hL0 g hg hg01, fun μ hμ => yo_sign_to_gauss_err hL g hg hg01 μ hμ⟩

theorem yo_main_sign_to_gauss_set {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ} (hL : 1 ≤ L)
    (A : Set (ι → ℝ)) (hA : MeasurableSet A) :
    (∀ x, 0 ≤ simTest L (A.indicator 1) x ∧ simTest L (A.indicator 1) x ≤ 1) ∧
      expect nullLaw (simTest L (A.indicator 1)) = gProb (gNull ι) A ∧
      ∀ μ : ι → ℝ, (∀ j, |μ j| * L ≤ 1 / 2) →
        |expect (prodLaw (fun j => L * μ j)) (simTest L (A.indicator 1)) - gProb (gShift μ) A| ≤
          yoErr1 L μ := by
  have hL0 : 0 < L := by linarith
  have hmeas : Measurable (A.indicator (1 : (ι → ℝ) → ℝ)) := measurable_one.indicator hA
  have hI01 : ∀ y, 0 ≤ A.indicator (1 : (ι → ℝ) → ℝ) y ∧ A.indicator (1 : (ι → ℝ) → ℝ) y ≤ 1 := by
    intro y
    by_cases hy : y ∈ A <;> simp [hy]
  have hind : ∀ P : Measure (ι → ℝ), ∫ y, A.indicator (1 : (ι → ℝ) → ℝ) y ∂P = gProb P A := by
    intro P
    rw [integral_indicator_one hA]
    rfl
  have hmain := yo_main_sign_to_gauss hL (A.indicator (1 : (ι → ℝ) → ℝ)) hmeas hI01
  refine ⟨hmain.1, hmain.2.1.trans (hind _), fun μ hμ => ?_⟩
  have h3 := hmain.2.2 μ hμ
  rw [hind (gShift μ)] at h3
  exact h3

theorem yo_main_err1_small {ι : Type*} [Fintype ι] (L : ℝ) (μ : ι → ℝ) (h0 : 0 ≤ yoS L μ)
    (h1 : yoS L μ ≤ 1 / 2) : yoErr1 L μ ≤ Real.sqrt (yoS L μ) := by
  have h := yo_errfun_small (S := 2 * yoS L μ) (by linarith) (by linarith)
  unfold yoErr1
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

theorem yo_main_kernel {L : ℝ} (hL : 0 < L) (b : Bool) :
    IsProbabilityMeasure (clipKer L b) ∧
      clipKer L b = volume.withDensity
        (fun y => ENNReal.ofReal (gaussianPDFReal 0 1 y * (1 + sgn b * clipL L y / L))) := by
  exact ⟨yo_clipKer_isProb hL b, yo_clipKer_density hL b⟩

theorem yo_main_gauss_to_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Measurable (fun y : ι → ℝ => f (signVec y)) ∧
      (∀ y : ι → ℝ, 0 ≤ f (signVec y) ∧ f (signVec y) ≤ 1) ∧
      ∫ y, f (signVec y) ∂(gNull ι) = expect nullLaw f ∧
      ∀ μ : ι → ℝ, (∀ j, |μ j| ≤ 1 / 2) →
        |∫ y, f (signVec y) ∂(gShift (fun j => Real.sqrt (Real.pi / 2) * μ j)) - expect (prodLaw μ) f| ≤
          yoErr2 μ := by
  exact ⟨measurable_comp_signVec f, fun y => hf01 (signVec y), yo_integral_signVec_null f,
    fun μ hμ => yo_gauss_to_sign_err f hf01 μ hμ⟩

theorem yo_main_sign_mean_cubic (x : ℝ) :
    |gSignMean (Real.sqrt (Real.pi / 2) * x) - x| ≤ Real.pi / 12 * |x| ^ 3 := by
  exact yo_gSignMean_cubic x

/-! ### 4-5. The Boolean chirp problem -/

theorem yo_main_chirp_explicit (m : ℕ) {h L : ℝ} (hL : 1 ≤ L) (h0 : 0 ≤ h)
    (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) :
    (∀ g : (CIdx m → ℝ) → ℝ, Measurable g → (∀ y, 0 ≤ g y ∧ g y ≤ 1) →
      (∀ θ : Label m, |expect (prodLaw (chirpMean m h θ)) (simTest L g) -
          ∫ y, g y ∂(gShift (chirpMean m (h / L) θ))| ≤ yoChirpErr1 m h L) ∧
      |mixExpect (chirpMean m h) (simTest L g) -
          (∑ θ : Label m, ∫ y, g y ∂(gShift (chirpMean m (h / L) θ))) / (Fintype.card (Label m) : ℝ)| ≤
        yoChirpErr1 m h L) ∧
    (∀ f : (CIdx m → Bool) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ θ : Label m, |∫ y, f (signVec y) ∂(gShift (chirpMean m (Real.sqrt (Real.pi / 2) * h) θ)) -
          expect (prodLaw (chirpMean m h θ)) f| ≤ yoChirpErr2 m h) ∧
      |(∑ θ : Label m, ∫ y, f (signVec y) ∂(gShift (chirpMean m (Real.sqrt (Real.pi / 2) * h) θ))) /
            (Fintype.card (Label m) : ℝ) - mixExpect (chirpMean m h) f| ≤ yoChirpErr2 m h) := by
  refine ⟨fun g hg hg01 => ⟨fun θ => yo_chirp_sign_to_gauss m hL h0 hh g hg hg01 θ,
      yo_chirp_sign_to_gauss_mix m hL h0 hh g hg hg01⟩,
    fun f hf01 => ⟨fun θ => yo_chirp_gauss_to_sign m h0 hh f hf01 θ,
      yo_chirp_gauss_to_sign_mix m h0 hh f hf01⟩⟩

theorem yo_main_chirp_equiv (a : ℝ) (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      (∀ g : (CIdx m → ℝ) → ℝ, Measurable g → (∀ y, 0 ≤ g y ∧ g y ≤ 1) →
        (∀ x, 0 ≤ simTest (yoL m) g x ∧ simTest (yoL m) g x ≤ 1) ∧
        expect nullLaw (simTest (yoL m) g) = ∫ y, g y ∂(gNull (CIdx m)) ∧
        |mixExpect (chirpMean m (yoH a m)) (simTest (yoL m) g) -
            (∑ θ : Label m, ∫ y, g y ∂(gShift (chirpMean m (yoH a m / yoL m) θ))) /
              (Fintype.card (Label m) : ℝ)| ≤ ε) ∧
      (∀ f : (CIdx m → Bool) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        ∫ y, f (signVec y) ∂(gNull (CIdx m)) = expect nullLaw f ∧
        |(∑ θ : Label m,
              ∫ y, f (signVec y) ∂(gShift (chirpMean m (Real.sqrt (Real.pi / 2) * yoH a m) θ))) /
              (Fintype.card (Label m) : ℝ) - mixExpect (chirpMean m (yoH a m)) f| ≤ ε) := by
  obtain ⟨M, hM⟩ := yo_chirp_asymp a ha hε
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨hL1, hH0, hHh, hE1, hE2⟩ := hM m hm
  have hL0 : 0 < yoL m := by linarith
  constructor
  · intro g hg hg01
    refine ⟨fun x => yo_simTest_mem hL0 g hg hg01 x, yo_expect_null_simTest hL0 g hg hg01, ?_⟩
    exact (yo_chirp_sign_to_gauss_mix m hL1 hH0 hHh g hg hg01).trans hE1
  · intro f hf01
    refine ⟨yo_integral_signVec_null f, ?_⟩
    exact (yo_chirp_gauss_to_sign_mix m hH0 hHh f hf01).trans hE2

/-! ### 6. The label side -/

theorem yo_main_label_tv (m : ℕ) {h r : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (θ θ' : ℝ × ℝ × ℝ) (hr : ‖θ - θ'‖ ≤ r) (f : (CIdx m → Bool) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |expect (prodLaw (chirpMeanR m h θ')) f - expect (prodLaw (chirpMeanR m h θ)) f| ≤ yoLabelErr h r := by
  exact yo_chirp_label_tv m h0 hh θ θ' hr f hf01

theorem yo_main_grid_eq (m : ℕ) (h : ℝ) (θ : Label m) : chirpMean m h θ = chirpMeanR m h (labelR θ) := by
  exact yo_chirpMean_eq_R m h θ

theorem yo_main_offgrid_gap (m : ℕ) {h Δ : ℝ} (h0 : 0 < h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (θ θ' : ℝ × ℝ × ℝ) (hr : ‖θ - θ'‖ ≤ Δ / (4 * h))
    (f : (CIdx m → Bool) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hgap : Δ / 2 ≤ expect (prodLaw (chirpMeanR m h θ)) f - expect nullLaw f) :
    Δ / 4 ≤ expect (prodLaw (chirpMeanR m h θ')) f - expect nullLaw f := by
  exact yo_offgrid_gap m h0 hh hΔ0 hΔ1 θ θ' hr f hf01 hgap

theorem yo_main_good_fraction {Θ : Type*} [Fintype Θ] (G : Θ → ℝ) (hG : ∀ θ, G θ ≤ 1) {Δ : ℝ} (hΔ : 0 < Δ)
    (havg : Δ * (Fintype.card Θ : ℝ) ≤ ∑ θ, G θ) :
    Δ / 2 * (Fintype.card Θ : ℝ) ≤ ((Finset.univ.filter (fun θ => Δ / 2 ≤ G θ)).card : ℝ) := by
  exact yo_good_fraction G hG hΔ havg

theorem yo_main_shift (m : ℕ) (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    Measurable (shiftTest m ν g) ∧ (∀ y, 0 ≤ shiftTest m ν g y ∧ shiftTest m ν g y ≤ 1) ∧
      ∫ y, shiftTest m ν g y ∂(gNull (CIdx m)) = ∫ y, g y ∂(gNull (CIdx m)) ∧
      ∀ (h : ℝ) (θ : ℝ × ℝ × ℝ), ∫ y, shiftTest m ν g y ∂(gShift (chirpMeanR m h θ)) =
        ∫ s, (∫ y, g y ∂(gShift (chirpMeanR m h (θ + s)))) ∂ν := by
  exact ⟨yo_shiftTest_measurable m ν g hg, fun y => yo_shiftTest_mem m ν g hg hg01 y,
    yo_shiftTest_null m ν g hg hg01, fun h θ => yo_shiftTest_chirp m ν g hg hg01 h θ⟩

theorem yo_main_hit_prob (θ₀ : ℝ × ℝ × ℝ) {a₁ a₂ a₃ l₁ l₂ l₃ r : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hl₃ : 0 < l₃) (hr : 0 < r) (G : Finset (ℝ × ℝ × ℝ))
    (hsub : ∀ c ∈ G, ∀ s : ℝ × ℝ × ℝ, θ₀ + s ∈ cubeR c r → s ∈ labelBox a₁ a₂ a₃ l₁ l₂ l₃)
    (hsep : ∀ c ∈ G, ∀ c' ∈ G, c ≠ c' → 2 * r < ‖c - c'‖) :
    (G.card : ℝ) * (2 * r) ^ 3 / (l₁ * l₂ * l₃) ≤
      ((ProbabilityTheory.cond (volume : Measure (ℝ × ℝ × ℝ)) (labelBox a₁ a₂ a₃ l₁ l₂ l₃))
        {s | θ₀ + s ∈ ⋃ c ∈ G, cubeR c r}).toReal := by
  exact yo_hit_prob θ₀ hl₁ hl₂ hl₃ hr G hsub hsep

theorem yo_main_chirp_coin_round (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (h0 : 0 ≤ h)
    (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (θ : Label m) (b : CIdx m → ℝ) (hb : ∀ j, |b j| ≤ 1)
    (hab : ∀ j, |chirpMean m h θ j - b j| ≤ 2 / ((m : ℝ) ^ 3) ^ 3) :
    tvFin (prodLaw (chirpMean m h θ)) (prodLaw b) ≤ 2 / ((m : ℝ) ^ 3) ^ 2 := by
  exact yo_chirp_coin_round m hm h0 hh θ b hb hab

/-! ### 7. The cost cap -/

theorem yo_main_cost_cap {Ω : Type*} [MeasurableSpace Ω] (a W : Ω → ℝ) {K η : ℝ} (hK : 0 < K)
    (ha01 : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (ha : Measurable a) (hW : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω) :
    Measurable (capTest a W K) ∧ (∀ ω, 0 ≤ capTest a W K ω ∧ capTest a W K ω ≤ 1) ∧
      (∀ ω, min (W ω) K ≤ K) ∧
      (∀ P₁ : Measure Ω, IsProbabilityMeasure P₁ → ∫ ω, a ω ∂P₁ ≤ ∫ ω, capTest a W K ω ∂P₁) ∧
      (∀ P₀ : Measure Ω, IsProbabilityMeasure P₀ → Integrable W P₀ → ∫ ω, W ω ∂P₀ ≤ η * K →
        ∫ ω, capTest a W K ω ∂P₀ ≤ ∫ ω, a ω ∂P₀ + η) := by
  refine ⟨yo_capTest_measurable K ha hW, fun ω => yo_capTest_mem a W K ha01 ω,
    fun ω => yo_cap_cost W K ω, ?_, ?_⟩
  · intro P₁ hP₁
    have := hP₁
    exact yo_cap_power P₁ a W K ha01 ha hW
  · intro P₀ hP₀ hWi hWK
    have := hP₀
    exact yo_cap_null P₀ a W hK ha01 ha hW hW0 hWi hWK

end GwExponent.Algebra
