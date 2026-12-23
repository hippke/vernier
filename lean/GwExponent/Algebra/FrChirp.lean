-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrThm
import GwExponent.Algebra.TreeChirp

/-!
# Thm R for the chirp, `b = 8` (package `FrChirp`)

Source: MSR.md sect. 5, Thm R with BLOCKSYS Cor 2's chirp parameters: `r > N ε^{10} / (1024 K C0 N0^{10} H⁴ jhi²
(7 jhi + 24))` (here `+ 32`, Tree's exact count; and `N0` enters through `ε/N0`, so the factor is `N0^{10}`).

Statement. `m ≥ 1`, labels `chirpMean m h` (`h > 0`); detector `f` on `CIdx m` with `σ > 0`, `(c, K)`-spread
(`c, K > 0`), (L8), (U); `jhi ≥ 8`; `H ≥ 1` with `h^g ≤ H √(g!)` for `g < 32`; comparison `q` with (i)
`E_θ |∑_{8}^{jhi} (f_j - q_j)(μ_θ)| ≤ cσ/16` and (ii) `N0 ≥ 1`, `‖q_j‖² ≤ N0² σ²` on `[8, jhi]`; any admissible
`δ` (`IsSrRule 8 jhi δ`). Then
`m⁶ ε^{10} < 4 · 729 · 256 · Cbox8 · K · N0^{10} · sr_δ(q) · H⁴ · jhi² · (7 jhi + 32)` (`ε = treeEps c jhi`).

Proof plan. As `sr_size_bound_chirp8` (SrChirp.lean) with `fr_size_bound … f q … hclose hN0 hnorm hδ` in place of
`sr_size_bound`: `hF` from `chirp_frame_uncond` (`convert … using 1; ring`), `hμ` from `chirp_normSq`,
`kLeaf 8 = 32`, `treeTau_eight jhi 1 H (ε/N0 ≥ 0)`; then `(ε/N0)^{10} = ε^{10}/N0^{10}` (`div_pow`) and the same
`lt_div_iff₀`/`field_simp` manipulation (`N0^{10} > 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem fr_size_bound_chirp8 (m : ℕ) (hm : 1 ≤ m) {h c K H : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (f q : (CIdx m → Bool) → ℝ) (hσ : 0 < nullVar f) (hsp : IsSpread (chirpMean m h) f c K) {jhi : ℕ}
    (hj : 8 ≤ jhi) (hH1 : 1 ≤ H) (hH : ∀ g, g < 32 → h ^ g ≤ H * Real.sqrt (g.factorial : ℝ))
    (hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart f j (chirpMean m h θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart f j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar f) / 8)
    (hclose : eθ (fun θ => |∑ j ∈ Icc 8 jhi, (degPart f j (chirpMean m h θ) - degPart q j (chirpMean m h θ))|) ≤
      c * Real.sqrt (nullVar f) / 16)
    {N0 : ℝ} (hN0 : 1 ≤ N0) (hnorm : ∀ j ∈ Icc 8 jhi, degNormSq q j ≤ N0 ^ 2 * nullVar f)
    {δ : Finset (CIdx m) → SrDatum (CIdx m)} (hδ : IsSrRule 8 jhi δ) :
    (m : ℝ) ^ 6 * treeEps c jhi ^ 10 < 4 * 729 * 256 * (Cbox8 : ℝ) * K * N0 ^ 10 * srDim δ 8 jhi (walshT q) *
      H ^ 4 * (jhi : ℝ) ^ 2 * (7 * jhi + 32) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hε : (0 : ℝ) < treeEps c jhi ^ 10 := pow_pos (treeEps_pos hc hj) 10
  have hN0pos : (0 : ℝ) < N0 := lt_of_lt_of_le one_pos hN0
  -- the chirp frame bound in the form `C0 * h ^ (2 ℓ)` with `C0 = 729 Cbox8 / m⁶`
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  have hF : ∀ ℓ : ℕ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    convert chirp_frame_uncond m hm h ℓ hℓ using 1
    ring
  have hμ : ∀ θ, ∑ i, chirpMean m h θ i ^ 2 ≤ h ^ 2 := fun θ => (chirp_normSq m hm h θ).le
  -- the leaf bound `kLeaf 8 = 32`
  have hk : kLeaf 8 = 32 := by norm_num [kLeaf]
  have hH' : ∀ g, g < kLeaf 8 → h ^ g ≤ H * Real.sqrt (g.factorial : ℝ) := by
    intro g hg
    rw [hk] at hg
    exact hH g hg
  have key := fr_size_bound (chirpMean m h) hh hμ hC0 hF hc hK f q hσ hsp (b := 8) (jhi := jhi) le_rfl hj hH1
    hH' hL8 hU hclose hN0 hnorm hδ
  rw [treeTau_eight jhi 1 H (div_nonneg (treeEps_pos hc hj).le hN0pos.le), hk] at key
  have hε0 : treeEps c jhi ≠ 0 := (treeEps_pos hc hj).ne'
  have hN0ne : N0 ≠ 0 := hN0pos.ne'
  have hHne : H ≠ 0 := (lt_of_lt_of_le one_pos hH1).ne'
  have hjne : (jhi : ℝ) ≠ 0 := by
    have : (8 : ℝ) ≤ jhi := by exact_mod_cast hj
    linarith [show (0 : ℝ) < jhi by linarith]
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have key2 : (1 : ℝ) < (4 * 729 * 256 * (Cbox8 : ℝ) * K * N0 ^ 10 * srDim δ 8 jhi (walshT q) *
      H ^ 4 * (jhi : ℝ) ^ 2 * (7 * jhi + 32)) / ((m : ℝ) ^ 6 * treeEps c jhi ^ 10) := by
    convert key using 1
    field_simp
    push_cast
    ring
  exact (one_lt_div (mul_pos hm6 hε)).mp key2

end GwExponent.Algebra
