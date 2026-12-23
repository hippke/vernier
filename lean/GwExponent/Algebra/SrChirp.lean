-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrThm
import GwExponent.Algebra.TreeChirp

/-!
# The chirp instance of the split-rank bound, `b = 8` (package `SrChirp`)

Source: BLOCKSYS.md sect. 2, Cor 2 (finite part) and sect. 8, Thm 9 with `b = 8`, `N_0 = N_b = 1`; the chirp
frame bound is `chirp_frame_uncond` (Unconditional.lean), no hypothesis on the chirp.

Statement. `m ≥ 1`, labels `chirpMean m h` (`h > 0`); any cube function `f` on `CIdx m` with `σ > 0`,
`(c, K)`-spread (`c, K > 0`); `jhi ≥ 8`; `H ≥ 1` with `h^f ≤ H √(f!)` for `f < 32`; tails (L8), (U); any admissible
rule `δ` (`IsSrRule 8 jhi δ`). Then
`m⁶ ε^{10} < 4 · 729 · 256 · Cbox8 · K · sr_δ · H⁴ · jhi² · (7 jhi + 32)` (`ε = treeEps c jhi`), i.e.
`sr_δ > N ε^{10} / (1024 K C0 H⁴ jhi² (7 jhi + 32))` with `N C0 = 729 Cbox8 / m⁶ · N` absorbed as in TreeChirp.

Proof plan. As `tree_size_bound_chirp` + `tree_size_bound_chirp8` (TreeChirp) with `sr_size_bound` in place of
`tree_size_bound` and `Ns = 1`: `hF` from `chirp_frame_uncond` (`convert … using 1; ring`), `hμ` from
`chirp_normSq`; `kLeaf 8 = 32` (`norm_num [kLeaf]`), `treeTau_eight jhi 1 H _` (TreeEps) for `τ` at `b = 8`;
`1 ^ 4 = 1`; then `lt_div_iff₀`/`field_simp` as in TreeChirp.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem sr_size_bound_chirp8 (m : ℕ) (hm : 1 ≤ m) {h c K H : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (f : (CIdx m → Bool) → ℝ) (hσ : 0 < nullVar f) (hsp : IsSpread (chirpMean m h) f c K) {jhi : ℕ}
    (hj : 8 ≤ jhi) (hH1 : 1 ≤ H) (hH : ∀ f, f < 32 → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ))
    (hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart f j (chirpMean m h θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart f j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar f) / 8)
    {δ : Finset (CIdx m) → SrDatum (CIdx m)} (hδ : IsSrRule 8 jhi δ) :
    (m : ℝ) ^ 6 * treeEps c jhi ^ 10 < 4 * 729 * 256 * (Cbox8 : ℝ) * K * srDim δ 8 jhi (walshT f) * H ^ 4 *
      (jhi : ℝ) ^ 2 * (7 * jhi + 32) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hε : (0 : ℝ) < treeEps c jhi ^ 10 := pow_pos (treeEps_pos hc hj) 10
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
  have key := sr_size_bound (chirpMean m h) hh hμ hC0 hF hc hK f hσ hsp (b := 8) (jhi := jhi) le_rfl hj hH1
    hH' hL8 hU hδ
  rw [treeTau_eight jhi 1 H (treeEps_pos hc hj).le, hk] at key
  have key2 : (1 : ℝ) < (4 * 729 * 256 * (Cbox8 : ℝ) * K * srDim δ 8 jhi (walshT f) * H ^ 4 *
      (jhi : ℝ) ^ 2 * (7 * jhi + 32)) / ((m : ℝ) ^ 6 * treeEps c jhi ^ 10) := by
    convert key using 1
    field_simp
    push_cast
    ring
  exact (one_lt_div (mul_pos hm6 hε)).mp key2

end GwExponent.Algebra
