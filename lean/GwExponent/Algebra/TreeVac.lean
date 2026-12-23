-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs

/-!
# Hypothesis (S) is consistent (package `TreeVac`, vacuity check)

If all node spaces on `[k_L, jhi]` are `0` (e.g. a circuit of formal degree `< k_L`), the zero maps form a split system
for every `N_s`. So `SplitSys` is not contradictory by itself; nontrivial instances (products on disjoint supports,
`N_s = 1` at the product split) are checked numerically (`tree_numerics/split_prod.py`).

Proof plan. Unfold `SplitSys`; `x ∈ span 0` gives `x = 0` (`funext`, `simp`), `tEval 0 = 0`, `map_zero`;
`IsSplit1`: `⟨Nat.add_sub_of_le (f ≤ k), 0, by simp⟩` (`f ≤ b + 6 < kLeaf b ≤ k`); `IsSplit2`:
`f + (k1 + (k - f - k1)) = k` by `omega` from `k1 ≤ k - f - 8`, `Q = 0`; norms `0 ≤ N_s² ‖x‖²`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem splitSys_zero {s : ℕ} (G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ) (b jhi : ℕ) (Ns : ℝ)
    (hG : ∀ k, kLeaf b ≤ k → k ≤ jhi → ∀ g, G k g = 0) :
    SplitSys G b jhi Ns (fun _ _ => 0) (fun _ _ _ => 0) := by
  unfold SplitSys
  intro k hk1 hk2 x hx
  obtain ⟨c, hc⟩ := hx
  have hx0 : x = 0 := by
    funext w
    rw [hc w]
    simp [hG k hk1 hk2]
  subst hx0
  refine ⟨?_, ?_, ?_⟩
  · intro y
    simp [tEval]
  · intro f hf
    have hfb : f ≤ k := by
      have := (Finset.mem_Icc.mp hf).2
      unfold kLeaf at hk1
      omega
    refine ⟨?_, ?_⟩
    · unfold IsSplit1
      refine ⟨Nat.add_sub_of_le hfb, 0, ?_⟩
      intro u v
      simp
    · simp [tNormSq]
  · intro f hf k1 hk1'
    have hfb : f < b := Finset.mem_range.mp hf
    have hk1'' := Finset.mem_Icc.mp hk1'
    have hkL : 2 * b + 16 ≤ k := hk1
    have hh : f + (k1 + (k - f - k1)) = k := by omega
    refine ⟨?_, ?_⟩
    · unfold IsSplit2
      refine ⟨hh, 0, ?_⟩
      intro u v1 v2
      simp
    · simp [tNormSq]

end GwExponent.Algebra
