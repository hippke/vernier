-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqTrue
import GwExponent.Algebra.XqGW
import GwExponent.Algebra.XqChirp

/-!
# Part Xq: headline theorems (threshold tests of arbitrary symmetric quadratic forms)

Source: `CROSSCORR.md` (Thm CC, Cor CC), `TREESHARED.md` sect. 4-6.
Every theorem here is `exact` of the package theorem of the same content (named in its docstring).

* `xq_main_test` (Thm CC (i)), `xq_main_null`, `xq_main_proxy_pos`: per test, Gaussian data `γ d`, any real symmetric `A`.
* `xq_main_footprint` (Thm CC (ii)): footprint mass `≤ F (1/(a0² s⋆^j) + (2t/ε)^j + (8t²a0/ε)^j)` from the PSD
  pair-response moment `∫ ν^j ≤ F` (the hypothesis shape of `exponent_twelve`).
* `xq_main_search` (Cor CC): `E₀[cost] ≥ (1-α)(π - e^{5ε/2} α̂)/xqMass F j Θ H Λ ε`.
* `xq_main_search_true` (interface to part Xr), `xq_main_search_psd` (PSD searches).
* `xq_main_twelve` (`c_δ D^{12-δ}`), `xq_main_twelve_gw` (GW family), `xq_main_search_chirp` (chirp twin).
-/

open MeasureTheory Finset GwExponent.Streaming
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Λs : Type*} [MeasurableSpace Λs]

/-- Thm CC (i): off its footprint, a threshold test of ANY real symmetric form has detection probability at most `e^{5ε/2}` times its semi-Chernoff proxy. (`xq_test_bound`) -/
theorem xq_main_test (hA : A.IsHermitian) {a0 t η ε H Λ : ℝ} (ha0 : 0 ≤ a0) (ht : 0 ≤ t)
    (hta : 4 * t * a0 ≤ 1) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ)
    (hp : Real.exp (-Λ) ≤ xqProxy hA a0 t η) {v : Sp d} (hv : ‖v‖ ^ 2 ≤ H)
    (hfoot : ¬ xqFoot hA a0 t ε (xqSStar ε H Λ) v) :
    γ d {x | η ≤ qf A (x + v)} ≤ ENNReal.ofReal (Real.exp (5 * ε / 2) * xqProxy hA a0 t η) := by
  exact xq_test_bound (hA := hA) (a0 := a0) (t := t) (η := η) (ε := ε) (H := H) (Λ := Λ) (ha0 := ha0) (ht := ht) (hta := hta) (hε := hε) (hεH := hεH) (hεΛ := hεΛ) (hp := hp) (v := v) (hv := hv) (hfoot := hfoot)

/-- The proxy dominates the null pass probability. (`xq_null_le_proxy`) -/
theorem xq_main_null (hA : A.IsHermitian) {a0 t : ℝ} (ha0 : 0 ≤ a0) (ht : 0 ≤ t)
    (hta : 4 * t * a0 ≤ 1) (η : ℝ) :
    γ d {x | η ≤ qf A x} ≤ ENNReal.ofReal (xqProxy hA a0 t η) := by
  exact xq_null_le_proxy (hA := hA) (a0 := a0) (t := t) (ha0 := ha0) (ht := ht) (hta := hta) (η := η)

/-- The proxy is positive (so `Λ = ln(1/p̂)` is always admissible). (`xq_proxy_pos`) -/
theorem xq_main_proxy_pos (hA : A.IsHermitian) {a0 t : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1) (η : ℝ) :
    0 < xqProxy hA a0 t η := by
  exact xq_proxy_pos (hA := hA) (a0 := a0) (t := t) (ht := ht) (hta := hta) (η := η)

/-- Thm CC (ii): footprint mass from the PSD pair-response moment of order `j`. (`xq_footprint_mass`) -/
theorem xq_main_footprint (μ : Measure Λs) (s : Λs → Sp d) (hs : Measurable s) {j : ℕ} {F : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (hA1 : frob2 A = 1) {a0 t ε sStar : ℝ}
    (ha0 : 0 < a0) (ht : 0 < t) (hta : 4 * t * a0 ≤ 1) (hε : 0 < ε) (hsStar : 0 < sStar) :
    μ {l | xqFoot hA a0 t ε sStar (s l)} ≤
      ENNReal.ofReal (F * (1 / (a0 ^ 2 * sStar ^ j) + (2 * t / ε) ^ j + (8 * t ^ 2 * a0 / ε) ^ j)) := by
  exact xq_footprint_mass (μ := μ) (s := s) (hs := hs) (j := j) (F := F) (hF := hF) (hfoot := hfoot) (A := A) (hA := hA) (hA1 := hA1) (a0 := a0) (t := t) (ε := ε) (sStar := sStar) (ha0 := ha0) (ht := ht) (hta := hta) (hε := hε) (hsStar := hsStar)

/-- Cor CC: search bound for adaptive positive-activation searches with arbitrary symmetric gates (proxy form). (`xq_search_bound`) -/
theorem xq_main_search {Λs : Type*} [MeasurableSpace Λs] (S : XqSearch d ι) (μ : Measure Λs)
    [IsProbabilityMeasure μ] (s : Λs → Sp d) (hs : Measurable s) (j : ℕ) (t : ι → ℝ)
    {F H Λ ε Θ α αh π : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (hH : ∀ l, ‖s l‖ ^ 2 ≤ H) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ) (hΘ : 0 ≤ Θ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ Θ)
    (hΛ : ∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i))
    (hαh : ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA0 : γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α)
    (hpow : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal ((1 - α) * (π - Real.exp (5 * ε / 2) * αh) / xqMass F j Θ H Λ ε) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xq_search_bound (Λs := Λs) (S := S) (μ := μ) (s := s) (hs := hs) (j := j) (t := t) (F := F) (H := H) (Λ := Λ) (ε := ε) (Θ := Θ) (α := α) (αh := αh) (π := π) (hF := hF) (hfoot := hfoot) (hH := hH) (hε := hε) (hεH := hεH) (hεΛ := hεΛ) (hΘ := hΘ) (ht := ht) (hΛ := hΛ) (hαh := hαh) (hα0 := hα0) (hα1 := hα1) (hA0 := hA0) (hpow := hpow)

/-- Interface to part Xr: the search bound with true null pass probabilities, given `p̂ ≤ C p` per unconditional gate. (`xq_search_true`) -/
theorem xq_main_search_true {Λs : Type*} [MeasurableSpace Λs] (S : XqSearch d ι) (μ : Measure Λs)
    [IsProbabilityMeasure μ] (s : Λs → Sp d) (hs : Measurable s) (j : ℕ) (t : ι → ℝ)
    {F H Λ ε Θ α αt π C : ℝ} (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (hH : ∀ l, ‖s l‖ ^ 2 ≤ H) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ) (hΘ : 0 ≤ Θ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ Θ)
    (hcmp : ∀ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ C * (γ d {x | (S.bank i).Pass 0 x}).toReal)
    (hΛ : ∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (γ d {x | (S.bank i).Pass 0 x}).toReal)
    (hαt : ∑ i ∈ S.uncond, (γ d {x | (S.bank i).Pass 0 x}).toReal ≤ αt) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA0 : γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α)
    (hpow : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal ((1 - α) * (π - Real.exp (5 * ε / 2) * (C * αt)) / xqMass F j Θ H Λ ε) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xq_search_true (Λs := Λs) (S := S) (μ := μ) (s := s) (hs := hs) (j := j) (t := t) (F := F) (H := H) (Λ := Λ) (ε := ε) (Θ := Θ) (α := α) (αt := αt) (π := π) (C := C) (hF := hF) (hC := hC) (hfoot := hfoot) (hH := hH) (hε := hε) (hεH := hεH) (hεΛ := hεΛ) (hΘ := hΘ) (ht := ht) (hcmp := hcmp) (hΛ := hΛ) (hαt := hαt) (hα0 := hα0) (hα1 := hα1) (hA0 := hA0) (hpow := hpow)

/-- The same bound for the PSD searches of `exponent_twelve` (via `Search.toXq`). (`xq_search_psd`) -/
theorem xq_main_search_psd {Λs : Type*} [MeasurableSpace Λs] (S : Search d ι) (μ : Measure Λs)
    [IsProbabilityMeasure μ] (s : Λs → Sp d) (hs : Measurable s) (j : ℕ) (t : ι → ℝ)
    {F H Λ ε Θ α αh π : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (hH : ∀ l, ‖s l‖ ^ 2 ≤ H) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ) (hΘ : 0 ≤ Θ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ Θ)
    (hΛ : ∀ i ∈ S.toXq.uncond, Real.exp (-Λ) ≤ (S.bank i).toXq.proxy (t i))
    (hαh : ∑ i ∈ S.toXq.uncond, (S.bank i).toXq.proxy (t i) ≤ αh) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA0 : γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α)
    (hpow : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal ((1 - α) * (π - Real.exp (5 * ε / 2) * αh) / xqMass F j Θ H Λ ε) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xq_search_psd (Λs := Λs) (S := S) (μ := μ) (s := s) (hs := hs) (j := j) (t := t) (F := F) (H := H) (Λ := Λ) (ε := ε) (Θ := Θ) (α := α) (αh := αh) (π := π) (hF := hF) (hfoot := hfoot) (hH := hH) (hε := hε) (hεH := hεH) (hεΛ := hεΛ) (hΘ := hΘ) (ht := ht) (hΛ := hΛ) (hαh := hαh) (hα0 := hα0) (hα1 := hα1) (hA0 := hA0) (hpow := hpow)

/-- Asymptotic form: `E₀[cost] ≥ c_δ D^{12-δ}` under the footprint hypothesis of `exponent_twelve` (generic order `j`) with polylogarithmic `H`, `Λ`, `t`. (`xq_twelve`) -/
theorem xq_main_twelve (j : ℕ) (c C₀ : ℝ) {α αh π ε δ : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α < 1)
    (hπ : Real.exp (5 * ε / 2) * αh < π) (hδ : 0 < δ) :
    ∃ D₀ cδ : ℝ, 0 < cδ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (S : XqSearch d ι)
        (Λs : Type) [MeasurableSpace Λs] (μ : Measure Λs) [IsProbabilityMeasure μ] (s : Λs → Sp d)
        (t : ι → ℝ) (H Λ : ℝ),
        Measurable s →
        (∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        (∀ l, ‖s l‖ ^ 2 ≤ H) → 2 * ε ≤ H → H ≤ Real.log D ^ c →
        ε < Λ → Λ ≤ Real.log D ^ c →
        (∀ i, 0 < t i ∧ t i ≤ Real.log D ^ c) →
        (∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i)) →
        ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh →
        γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ →
        ENNReal.ofReal (cδ * D ^ (12 - δ)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xq_twelve (j := j) (c := c) (C₀ := C₀) (α := α) (αh := αh) (π := π) (ε := ε) (δ := δ) (hε := hε) (hα0 := hα0) (hα := hα) (hπ := hπ) (hδ := hδ)

/-- GW cubic-chirp instance (hypotheses of `exponent_twelve_gw_footprint` only, plus the search hypotheses). (`xq_twelve_gw`) -/
theorem xq_main_twelve_gw (c κmax CT : ℝ) {α αh π ε δ : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α < 1)
    (hπ : Real.exp (5 * ε / 2) * αh < π) (hδ : 0 < δ) :
    ∃ D₀ cδ : ℝ, 0 < cδ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (tt : Fin n → ℝ) (B κ : ℝ), 0 < B → 0 ≤ κ → κ ≤ κmax → 0 ≤ CT →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        (∀ Kc : Matrix (Fin n) (Fin n) ℂ,
          ∫⁻ lam, ‖discResponse tt B Kc lam‖ₑ ^ 6 ∂μ ≤
            ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3)) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : XqSearch d ι) (t : ι → ℝ) (H Λ : ℝ),
        (n : ℝ) * κmax / (D ^ 2 * B) ≤ H → 2 * ε ≤ H → H ≤ Real.log D ^ c →
        ε < Λ → Λ ≤ Real.log D ^ c →
        (∀ i, 0 < t i ∧ t i ≤ Real.log D ^ c) →
        (∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i)) →
        ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh →
        γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U tt B D κ lam)} ∂μ →
        ENNReal.ofReal (cδ * D ^ (12 - δ)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xq_twelve_gw (c := c) (κmax := κmax) (CT := CT) (α := α) (αh := αh) (π := π) (ε := ε) (δ := δ) (hε := hε) (hα0 := hα0) (hα := hα) (hπ := hπ) (hδ := hδ)

/-- Gaussian twin of the Boolean chirp: `m⁶/polylog` tests, no hypothesis on the chirp. (`xq_search_chirp`) -/
theorem xq_main_search_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : XqSearch (Fintype.card (CIdx m)) ι) (t : ι → ℝ) {Λ ε Θ α αh π : ℝ}
    (hε : 0 < ε) (hεh : 2 * ε ≤ h ^ 2) (hεΛ : ε < Λ) (hΘ : 0 ≤ Θ) (ht : ∀ i, 0 < t i ∧ t i ≤ Θ)
    (hΛ : ∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i))
    (hαh : ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA0 : γ _ (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α)
    (hpow : ENNReal.ofReal π ≤
      ∫⁻ θ, γ _ {x | S.alarm (x + xqChirpSig m h θ)} ∂(xqUnif (Label m))) :
    ENNReal.ofReal ((1 - α) * (π - Real.exp (5 * ε / 2) * αh) /
        xqMass (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) 8 Θ (h ^ 2) Λ ε) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ _) := by
  exact xq_search_chirp (m := m) (hm := hm) (h := h) (ι := ι) (S := S) (t := t) (Λ := Λ) (ε := ε) (Θ := Θ) (α := α) (αh := αh) (π := π) (hε := hε) (hεh := hεh) (hεΛ := hεΛ) (hΘ := hΘ) (ht := ht) (hΛ := hΛ) (hαh := hαh) (hα0 := hα0) (hα1 := hα1) (hA0 := hA0) (hpow := hpow)

end GwExponent.Algebra
