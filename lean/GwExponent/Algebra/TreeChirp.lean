-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeThm
import GwExponent.Algebra.Unconditional

/-!
# Chirp instance of Thm B (package `TreeChirp`)

No hypothesis on the chirp: the frame bound is `chirp_frame_uncond` (`C0 = 729 Cbox8 / m⁶`) and `∑ μ² = h²` is
`chirp_normSq`. General `b ≥ 8`, and the explicit `b = 8` form:
`m⁶ ε^{10} < 4 · 729 · 256 · Cbox8 · K · s · N_s⁴ · H⁴ · jhi² · (7 jhi + 32)` (TREE: `s > N ε^{10} / (1024 K C0 N_s⁴ H⁴
jhi² (7 jhi + 24))`; here `k_L = 32` sets are counted instead of `24`).

Proof plan. `tree_size_bound` with `μ = chirpMean m h`, `C0 = 729 Cbox8 / m⁶` (`chirp_frame_uncond`, `ring` to the
form `C0 * h^(2ℓ)`), `(chirp_normSq m hm h θ).le`; multiply by `m⁶ > 0` (`one_lt_div`, as SpineChirp).
`b = 8`: `treeTau_eight`, `kLeaf 8 = 32`, `treeEps_pos`; clear denominators (`div_lt_iff₀`, `field_simp`, `nlinarith`
or `lt_div_iff₀` after rewriting `4 K (…) C0 / τ`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tree_size_bound_chirp (m : ℕ) (hm : 1 ≤ m) {h c K Ns H : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (C : Circuit (CIdx m)) (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi)
    (hNs : 1 ≤ Ns) (hH1 : 1 ≤ H) (hH : ∀ f, f < kLeaf b → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ))
    (hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hTS : TreeS C b jhi Ns) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K *
      ((7 * jhi + kLeaf b) * C.size * Ns ^ 2 / treeTau b jhi Ns H (treeEps c jhi)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  -- the chirp frame bound in the form `C0 * h ^ (2 ℓ)` with `C0 = 729 Cbox8 / m⁶`
  have hF : ∀ ℓ : ℕ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    convert chirp_frame_uncond m hm h ℓ hℓ using 1
    ring
  have hμ : ∀ θ, ∑ i, chirpMean m h θ i ^ 2 ≤ h ^ 2 := fun θ => (chirp_normSq m hm h θ).le
  have key := tree_size_bound (chirpMean m h) hh hμ hC0 hF hc hK C hC hσ hsp hb hj hNs hH1 hH hL8 hU hTS
  -- `4 K (...) C0 / τ = (4 · 729 Cbox8 K (...) / τ) / m⁶`, then `1 < Y / m⁶ ↔ m⁶ < Y`
  have key2 : (1 : ℝ) < 4 * 729 * (Cbox8 : ℝ) * K *
      ((7 * jhi + kLeaf b) * C.size * Ns ^ 2 / treeTau b jhi Ns H (treeEps c jhi)) / (m : ℝ) ^ 6 := by
    convert key using 1
    ring
  exact (one_lt_div hm6).mp key2

theorem tree_size_bound_chirp8 (m : ℕ) (hm : 1 ≤ m) {h c K Ns H : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (C : Circuit (CIdx m)) (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {jhi : ℕ} (hj : 8 ≤ jhi)
    (hNs : 1 ≤ Ns) (hH1 : 1 ≤ H) (hH : ∀ f, f < 32 → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ))
    (hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hTS : TreeS C 8 jhi Ns) :
    (m : ℝ) ^ 6 * treeEps c jhi ^ 10 < 4 * 729 * 256 * (Cbox8 : ℝ) * K * C.size * Ns ^ 4 * H ^ 4 *
      (jhi : ℝ) ^ 2 * (7 * jhi + 32) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hε : (0 : ℝ) < treeEps c jhi ^ 10 := pow_pos (treeEps_pos hc hj) 10
  have hk : ((kLeaf 8 : ℕ) : ℝ) = 32 := by norm_num [kLeaf]
  have key := tree_size_bound_chirp m hm hh hc hK C hC hσ hsp (b := 8) le_rfl hj hNs hH1 hH hL8 hU hTS
  rw [hk, treeTau_eight jhi Ns H (treeEps_pos hc hj).le] at key
  have key2 : (m : ℝ) ^ 6 < 4 * 729 * 256 * (Cbox8 : ℝ) * K * C.size * Ns ^ 4 * H ^ 4 *
      (jhi : ℝ) ^ 2 * (7 * jhi + 32) / treeEps c jhi ^ 10 := by
    convert key using 1
    field_simp
  exact (lt_div_iff₀ hε).mp key2

end GwExponent.Algebra
