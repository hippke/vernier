-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlTapeGen
import GwExponent.Algebra.YlTapeAsymp
import GwExponent.Algebra.YlCircGen
import GwExponent.Algebra.YlCircAsymp

/-!
# Part `Yl`: headline theorems (one-tape machines and fixed circuit layouts)

Source: `LOCALITY.md` sect. 1 (and sect. 3 for the scope), on the communication lemma of
`STREAMING.md` (Lean: `Streaming.weak_block`, `NuSketchChirpCore.nus_chirp_rect`). Paper sentence: "one-tape machines with polylogarithmic state need
`n^{2-o(1)}` steps, and fixed three-dimensional circuit layouts need total wire length `n^{4/3-o(1)}`" (Boolean chirp
problem; with `n = D^{6+o(1)}` for depth `D` the latter is `D^{8-o(1)}`).

Models (`YlDefs`): `YlTape` = one head with finite state set `St` on an unbounded tape over an arbitrary alphabet, input
signs at fixed cells (at most `D` per cell), moves of at most one cell, arbitrary transitions, halting with an
output; randomised machines are finite mixtures. `YlLayout` = gates with arbitrary Boolean functions at fixed sites
of `ℤ^d`, input terminals at fixed sites (at most `D` per site), one bit per wire, evaluation in topological order,
total Manhattan wire length `wireLen`. `n = m³`, `h ≥ 1`, `rereadC` from `RereadDefs`,
`ylTapeC Δ = Δ³ rereadC(Δ/3)/345600`. No hypothesis on the chirp remains.

1. `yl_onetape_generic`: generic signal family (hypotheses of `weak_block`): for every interval length `q` and budget
   `C`, `gap ≤ 2√(4Λ(C log(2|St|+1) + log 3) + 100 D q B²|ι|) + E₀W/(q(C+1))`.
2. `yl_onetape_chirp`: `ylTapeC Δ n²/(D h¹⁰) ≤ (log₂|St| + 1) E₀W` for `D h⁴ ≤ Δ² n/14400`, `h⁶ ≤ rereadC(Δ/3) n/4`.
   `yl_onetape_chirp_exists`: the same with one constant `c` and the single condition `D h⁶ ≤ c n`.
3. `yl_onetape_rand`: randomised machines (average gap `≥ Δ`), constant `(Δ/2) ylTapeC(Δ/2)`.
4. `yl_onetape_asymp`: `log₂|St| ≤ (log n)^b`, `≤ (log n)^b` signs per cell, `h = (log n)^a`: `E₀W ≥ n^{2-ε}` for large `n`.
5. `yl_layout_generic`: generic signal family: `gap² ≤ 4Λ(wireLen/s + 1) log 2 + 100 D s^d B²|ι|` for every side `s`.
6. `yl_layout_chirp`: `s (rereadC Δ n/h⁶ - 1) ≤ wireLen` for every side `s` with `D s^d h⁴ ≤ Δ² n/1600`;
   `yl_layout_chirp_rpow`: `wireLen ≥ (rereadC Δ/4) (Δ² n/(1600 D h⁴))^{1/d} n/h⁶`; `yl_layout_3d`: `d = 3`.
7. `yl_layout_asymp` (`d ≥ 1`): `wireLen ≥ n^{1+1/d-ε}`; `yl_layout_asymp3`: `wireLen ≥ n^{4/3-ε}` in `ℤ³`.

All are closed by `exact` (or `simpa` for `yl_layout_3d`) from the package theorems.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- **One-tape machines, generic signal family.** -/
theorem yl_onetape_generic {ι St Γ Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]
    [Fintype Θ] [Nonempty Θ] (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ θ j, μ θ j ^ 2 ≤ B)
    (M : YlTape ι St Γ) (hM : M.Halts) (D : ℕ) (hD : M.DensityLe D) (q : ℕ) (hq : 1 ≤ q)
    (hDqB : ((D * q : ℕ) : ℝ) * B ≤ 1) (C : ℕ) :
    mixExpect μ M.acc - expect nullLaw M.acc ≤
      2 * Real.sqrt (4 * Λ * ((C : ℝ) * Real.log (2 * Fintype.card St + 1) + Real.log 3) +
          100 * ((D * q : ℕ) : ℝ) * B ^ 2 * Fintype.card ι) +
        expect nullLaw (fun x => (M.haltTime x : ℝ)) / ((q : ℝ) * ((C : ℝ) + 1)) :=
  yl_tape_generic μ hμ hΛ0 hΛ hB0 hB M hM D hD q hq hDqB C

/-- **One-tape machines on the Boolean chirp** (LOCALITY.md sect. 1, boxed bound). -/
theorem yl_onetape_chirp {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (D : ℕ) (hD1 : 1 ≤ D) (hDh : (D : ℝ) * h ^ 4 ≤ Δ ^ 2 / 14400 * (m : ℝ) ^ 3)
    (hh6 : h ^ 6 ≤ rereadC (Δ / 3) / 4 * (m : ℝ) ^ 3)
    {St Γ : Type*} [Fintype St] [DecidableEq St] (M : YlTape (CIdx m) St Γ) (hM : M.Halts)
    (hD : M.DensityLe D) (hgap : Δ ≤ mixExpect (chirpMean m h) M.acc - expect nullLaw M.acc) :
    ylTapeC Δ * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) ≤
      (Real.logb 2 (Fintype.card St) + 1) * expect nullLaw (fun x => (M.haltTime x : ℝ)) :=
  yl_tape_chirp hΔ hΔ1 m hm h hh D hD1 hDh hh6 M hM hD hgap

/-- **One-tape machines on the Boolean chirp, one constant.** -/
theorem yl_onetape_chirp_exists {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (h : ℝ) (D : ℕ), 1 ≤ m → 1 ≤ h → 1 ≤ D → (D : ℝ) * h ^ 6 ≤ c * (m : ℝ) ^ 3 →
      ∀ {St Γ : Type} [Fintype St] [DecidableEq St] (M : YlTape (CIdx m) St Γ), M.Halts → M.DensityLe D →
        Δ ≤ mixExpect (chirpMean m h) M.acc - expect nullLaw M.acc →
          c * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) ≤
            (Real.logb 2 (Fintype.card St) + 1) * expect nullLaw (fun x => (M.haltTime x : ℝ)) :=
  yl_tape_chirp_exists hΔ hΔ1

/-- **Randomised one-tape machines on the Boolean chirp.** -/
theorem yl_onetape_rand {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (D : ℕ) (hD1 : 1 ≤ D) (hDh : (D : ℝ) * h ^ 4 ≤ (Δ / 2) ^ 2 / 14400 * (m : ℝ) ^ 3)
    (hh6 : h ^ 6 ≤ rereadC (Δ / 2 / 3) / 4 * (m : ℝ) ^ 3)
    {St Γ Ω : Type*} [Fintype St] [DecidableEq St] [Fintype Ω] (r : Ω → ℝ) (hr0 : ∀ ω, 0 ≤ r ω)
    (hr1 : ∑ ω, r ω = 1) (M : Ω → YlTape (CIdx m) St Γ) (hM : ∀ ω, (M ω).Halts)
    (hD : ∀ ω, (M ω).DensityLe D)
    (hgap : Δ ≤ ∑ ω, r ω * (mixExpect (chirpMean m h) (M ω).acc - expect nullLaw (M ω).acc)) :
    Δ / 2 * ylTapeC (Δ / 2) * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) ≤
      (Real.logb 2 (Fintype.card St) + 1) *
        ∑ ω, r ω * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) :=
  yl_tape_rand hΔ hΔ1 m hm h hh D hD1 hDh hh6 r hr0 hr1 M hM hD hgap

/-- **One-tape machines with polylogarithmic state need `n^{2-o(1)}` steps.** -/
theorem yl_onetape_asymp {Δ a b ε : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ {St Γ Ω : Type} [Fintype St] [DecidableEq St] [Fintype Ω] (r : Ω → ℝ), (∀ ω, 0 ≤ r ω) →
        ∑ ω, r ω = 1 → ∀ (M : Ω → YlTape (CIdx m) St Γ), (∀ ω, (M ω).Halts) →
        (∀ ω p, ((univ.filter (fun j => (M ω).pos j = p)).card : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ b) →
        Real.logb 2 (Fintype.card St) ≤ Real.log ((m : ℝ) ^ 3) ^ b →
        Δ ≤ ∑ ω, r ω * (mixExpect (chirpMean m (hPow a m)) (M ω).acc - expect nullLaw (M ω).acc) →
          ((m : ℝ) ^ 3) ^ (2 - ε) ≤ ∑ ω, r ω * expect nullLaw (fun x => ((M ω).haltTime x : ℝ)) :=
  yl_tape_asymp hΔ hΔ1 ha hb hε

/-- **Fixed circuit layouts, generic signal family.** -/
theorem yl_layout_generic {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ θ j, μ θ j ^ 2 ≤ B)
    (C : YlLayout ι d) (D : ℕ) (hD : C.DensityLe D) (s : ℕ) (hs : 1 ≤ s)
    (hDsB : ((D * s ^ d : ℕ) : ℝ) * B ≤ 1) :
    (mixExpect μ C.acc - expect nullLaw C.acc) ^ 2 ≤
      4 * Λ * (((C.wireLen : ℝ) / s + 1) * Real.log 2) +
        100 * ((D * s ^ d : ℕ) : ℝ) * B ^ 2 * Fintype.card ι :=
  yl_circ_generic μ hμ hΛ0 hΛ hB0 hB C D hD s hs hDsB

/-- **Fixed circuit layouts on the Boolean chirp, side form.** -/
theorem yl_layout_chirp {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {d : ℕ} (C : YlLayout (CIdx m) d) (D : ℕ)
    (hD : C.DensityLe D) (s : ℕ) (hs : 1 ≤ s)
    (hDs : ((D * s ^ d : ℕ) : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3)
    (hgap : Δ ≤ mixExpect (chirpMean m h) C.acc - expect nullLaw C.acc) :
    (s : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 - 1) ≤ C.wireLen :=
  yl_circ_chirp hΔ hΔ1 m hm h hh hβ C D hD s hs hDs hgap

/-- **Fixed circuit layouts on the Boolean chirp, closed form** `wireLen ≳ n^{1+1/d}/h^{6+4/d}`. -/
theorem yl_layout_chirp_rpow {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    {d : ℕ} (hd : 1 ≤ d) (C : YlLayout (CIdx m) d) (D : ℕ) (hD1 : 1 ≤ D) (hD : C.DensityLe D)
    (hX : 1600 * (D : ℝ) * h ^ 4 ≤ Δ ^ 2 * (m : ℝ) ^ 3) (hh6 : 2 * h ^ 6 ≤ rereadC Δ * (m : ℝ) ^ 3)
    (hgap : Δ ≤ mixExpect (chirpMean m h) C.acc - expect nullLaw C.acc) :
    rereadC Δ / 4 * (Δ ^ 2 * (m : ℝ) ^ 3 / (1600 * (D : ℝ) * h ^ 4)) ^ ((1 : ℝ) / d) *
        ((m : ℝ) ^ 3 / h ^ 6) ≤ C.wireLen :=
  yl_circ_chirp_rpow hΔ hΔ1 m hm h hh hd C D hD1 hD hX hh6 hgap

/-- **Three-dimensional layouts on the Boolean chirp** `wireLen ≳ n^{4/3}/h^{22/3}`. -/
theorem yl_layout_3d {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (C : YlLayout (CIdx m) 3) (D : ℕ) (hD1 : 1 ≤ D) (hD : C.DensityLe D)
    (hX : 1600 * (D : ℝ) * h ^ 4 ≤ Δ ^ 2 * (m : ℝ) ^ 3) (hh6 : 2 * h ^ 6 ≤ rereadC Δ * (m : ℝ) ^ 3)
    (hgap : Δ ≤ mixExpect (chirpMean m h) C.acc - expect nullLaw C.acc) :
    rereadC Δ / 4 * (Δ ^ 2 * (m : ℝ) ^ 3 / (1600 * (D : ℝ) * h ^ 4)) ^ ((1 : ℝ) / 3) *
        ((m : ℝ) ^ 3 / h ^ 6) ≤ C.wireLen := by
  have := yl_circ_chirp_rpow hΔ hΔ1 m hm h hh (d := 3) (by norm_num) C D hD1 hD hX hh6 hgap
  simpa using this

/-- **Fixed layouts in `ℤ^d` need wire length `n^{1+1/d-o(1)}`.** -/
theorem yl_layout_asymp {Δ a b ε : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ C : YlLayout (CIdx m) d,
      (∀ p, ((univ.filter (fun j => C.ipos j = p)).card : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ b) →
      Δ ≤ mixExpect (chirpMean m (hPow a m)) C.acc - expect nullLaw C.acc →
        ((m : ℝ) ^ 3) ^ (1 + 1 / (d : ℝ) - ε) ≤ C.wireLen :=
  yl_circ_asymp hΔ hΔ1 ha hb hε d hd

/-- **Fixed three-dimensional layouts need wire length `n^{4/3-o(1)}`.** -/
theorem yl_layout_asymp3 {Δ a b ε : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ C : YlLayout (CIdx m) 3,
      (∀ p, ((univ.filter (fun j => C.ipos j = p)).card : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ b) →
      Δ ≤ mixExpect (chirpMean m (hPow a m)) C.acc - expect nullLaw C.acc →
        ((m : ℝ) ^ 3) ^ ((4 : ℝ) / 3 - ε) ≤ C.wireLen :=
  yl_circ_asymp3 hΔ hΔ1 ha hb hε

end GwExponent.Algebra
