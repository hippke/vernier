-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# IbGeomTail: geometric tail bounds for nonnegative series (package)

Generic lemmas (no GW content), used by `IbLrBounds`, `IbChiTail`, `IbSqTail`.
For `f : ℕ → ℝ` and a ratio `0 ≤ ρ < 1` with `f (n+1) ≤ ρ f n` for all `n ≥ J`:
* `ib_geom_le`: `f (J + i) ≤ ρ^i f J`;
* `ib_summable_of_ratio`: `f ≥ 0` is summable;
* `ib_tsum_le_of_dom`: if `f ≥ 0` is summable, `f n ≤ g n` for `n ≥ J` and `g (n+1) ≤ ρ g n` for `n ≥ J`, then
  `Σ' f ≤ Σ_{n<J} f n + g J/(1-ρ)`;
* `ib_tsum_le_of_ratio`: the case `g = f`;
* `ib_sum_le_tsum`: partial sums of a nonnegative summable series are `≤` its sum.

## Proof plan
1. `ib_geom_le`: induction on `i`. `i = 0`: `simp`. Step: `f (J + (i+1)) = f ((J + i) + 1) ≤ ρ * f (J + i)`
   (hypothesis at `n = J + i`, `Nat.le_add_right`), then `mul_le_mul_of_nonneg_left ih hρ0` and `pow_succ`; `ring_nf`/`linarith`.
   (No nonnegativity of `f` is needed.)
2. `ib_summable_of_ratio`: `(summable_nat_add_iff J).1` applied to `fun i => f (i + J)`;
   `Summable.of_nonneg_of_le (fun i => hf0 _) (fun i => (by rw [add_comm]; exact ib_geom_le ..))
   ((summable_geometric_of_lt_one hρ0 hρ1).mul_right (f J))`.
3. `ib_tsum_le_of_dom`: `rw [← hfs.sum_add_tsum_nat_add J]`, `gcongr` (or `add_le_add_left`);
   `∑' i, f (i + J) ≤ ∑' i, ρ^i * g J` by `Summable.tsum_le_tsum` with the pointwise bound
   `f (i + J) ≤ g (i + J) ≤ ρ^i g J` (`hfg`, `ib_geom_le` for `g`; `add_comm`), summability of the left side
   `(summable_nat_add_iff J).2 hfs` and of the right side `(summable_geometric_of_lt_one hρ0 hρ1).mul_right _`;
   then `tsum_mul_right`, `tsum_geometric_of_lt_one hρ0 hρ1` and `div_eq_mul_inv`/`mul_comm`.
4. `ib_tsum_le_of_ratio`: `ib_tsum_le_of_dom hf0 (ib_summable_of_ratio hf0 hρ0 hρ1 hf) (fun _ _ => le_rfl) hρ0 hρ1 hf`.
5. `ib_sum_le_tsum`: `hfs.sum_le_tsum (range J) (fun i _ => hf0 i)`.
-/

open Finset

namespace GwPaper.Ik

theorem ib_geom_le {f : ℕ → ℝ} {ρ : ℝ} {J : ℕ} (hρ0 : 0 ≤ ρ)
    (hf : ∀ n, J ≤ n → f (n + 1) ≤ ρ * f n) (i : ℕ) :
    f (J + i) ≤ ρ ^ i * f J := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : f (J + (i + 1)) ≤ ρ * f (J + i) := by
      rw [← add_assoc]
      exact hf (J + i) (Nat.le_add_right J i)
    calc f (J + (i + 1)) ≤ ρ * f (J + i) := h1
      _ ≤ ρ * (ρ ^ i * f J) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (i + 1) * f J := by ring

theorem ib_summable_of_ratio {f : ℕ → ℝ} {ρ : ℝ} {J : ℕ} (hf0 : ∀ n, 0 ≤ f n) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hf : ∀ n, J ≤ n → f (n + 1) ≤ ρ * f n) :
    Summable f := by
  have hJ : Summable (fun i : ℕ => f (i + J)) := by
    refine Summable.of_nonneg_of_le (fun i => hf0 _) (fun i => ?_)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_right (f J))
    show f (i + J) ≤ ρ ^ i * f J
    rw [add_comm]
    exact ib_geom_le hρ0 hf i
  exact (summable_nat_add_iff J).1 hJ

theorem ib_tsum_le_of_dom {f g : ℕ → ℝ} {ρ : ℝ} {J : ℕ} (hf0 : ∀ n, 0 ≤ f n) (hfs : Summable f)
    (hfg : ∀ n, J ≤ n → f n ≤ g n) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hg : ∀ n, J ≤ n → g (n + 1) ≤ ρ * g n) :
    ∑' n, f n ≤ ∑ n ∈ range J, f n + g J / (1 - ρ) := by
  have hfs' : Summable (fun i : ℕ => f (i + J)) := (summable_nat_add_iff J).2 hfs
  have key : ∑' i : ℕ, f (i + J) ≤ ∑' i : ℕ, ρ ^ i * g J := by
    refine hfs'.tsum_le_tsum (fun i => ?_)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_right _)
    have h1 : f (i + J) ≤ g (i + J) := hfg _ (Nat.le_add_left J i)
    have h2 : g (J + i) ≤ ρ ^ i * g J := ib_geom_le hρ0 hg i
    rw [add_comm J i] at h2
    exact h1.trans h2
  have hsum : ∑' n, f n = ∑ n ∈ range J, f n + ∑' i, f (i + J) :=
    (hfs.sum_add_tsum_nat_add J).symm
  have hgeo : ∑' i : ℕ, ρ ^ i * g J = g J / (1 - ρ) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]
    ring
  rw [hsum]
  linarith

theorem ib_tsum_le_of_ratio {f : ℕ → ℝ} {ρ : ℝ} {J : ℕ} (hf0 : ∀ n, 0 ≤ f n) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hf : ∀ n, J ≤ n → f (n + 1) ≤ ρ * f n) :
    ∑' n, f n ≤ ∑ n ∈ range J, f n + f J / (1 - ρ) := by
  exact ib_tsum_le_of_dom hf0 (ib_summable_of_ratio hf0 hρ0 hρ1 hf) (fun _ _ => le_rfl) hρ0 hρ1 hf

theorem ib_sum_le_tsum {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfs : Summable f) (J : ℕ) :
    ∑ n ∈ range J, f n ≤ ∑' n, f n := by
  exact hfs.sum_le_tsum (range J) (fun i _ => hf0 i)

end GwPaper.Ik
