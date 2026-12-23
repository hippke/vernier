-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdThmD
import GwExponent.Algebra.SrBasic

/-!
# Xd: Theorem D in terms of `srDim` and `srRank` (package `XdRankGen`; generic headline)

Source: MSR.md sect. 3, Theorem D, "hence `sr_δ(P_j) ≥ (∑_{k ∈ W_κ} 1/binom(j,k))^(-1)`", and the split rank
`sr = min_δ sr_δ` (BLOCKSYS sect. 2; Lean: `srRank`, SrDefs, the notion of `srRank_lower_asymp`).

Statements (`1 ≤ b`, `f` matching-full at degree `J`, `J ≤ jhi`, `kLeaf b ≤ κ < J`), with
`S := ∑_{k ∈ dbarWin 8 b κ} k! (J-k)!` (so `S / J! = ∑_{k ∈ W} 1/binom(J,k)`, MSR's window sum `S_W`):
* `xd_srDim_ge`: `J! ≤ srDim δ b jhi (walshT f) · S` for every admissible rule `δ`.
* `xd_srRank_ge`: `J! ≤ srRank b jhi f · S`, i.e. `sr(f) ≥ 1 / S_W`.

Proof plan (about 50 lines).
* `xd_srDim_ge`: `xd_thmD`, then `Finset.sum_le_sum` termwise with
  `finrank (srClosure … k) ≤ srDim δ b jhi (walshT f)`: `Finset.le_sup (f := fun k => finrank …)` at `k ∈ Icc 8 jhi`
  (`k ∈ dbarWin 8 b κ` gives `8 ≤ k ≤ κ < J ≤ jhi`: `simp [dbarWin] at hk; omega`), and `Nat.mul_le_mul_right`;
  finally `Finset.mul_sum`.
* `xd_srRank_ge`: `obtain ⟨δ, hδ, hEq⟩ := srRank_spec hb f` (SrBasic); `rw [← hEq]`; `xd_srDim_ge`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_srDim_ge {δ : Finset ι → SrDatum ι} {b jhi κ : ℕ} (hb : 1 ≤ b) (hδ : IsSrRule b jhi δ)
    (e : DLet J ↪ ι) (f : (ι → Bool) → ℝ) (hmf : XdMatchFull e f) (hJ : J ≤ jhi)
    (hκ1 : kLeaf b ≤ κ) (hκ2 : κ < J) :
    J.factorial ≤ srDim δ b jhi (walshT f) *
      ∑ k ∈ dbarWin 8 b κ, k.factorial * (J - k).factorial := by
  have hthm := xd_thmD (ι := ι) hb hδ e f hmf hJ hκ1 hκ2
  rw [Finset.mul_sum]
  refine hthm.trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := hk
  simp only [dbarWin, Finset.mem_filter, Finset.mem_range] at hk'
  have hkI : k ∈ Icc 8 jhi := by
    simp only [Finset.mem_Icc]
    omega
  have hle : Module.finrank ℝ (srClosure δ b jhi (walshT f) k) ≤ srDim δ b jhi (walshT f) :=
    Finset.le_sup (f := fun k => Module.finrank ℝ (srClosure δ b jhi (walshT f) k)) hkI
  exact Nat.mul_le_mul hle le_rfl

theorem xd_srRank_ge {b jhi κ : ℕ} (hb : 1 ≤ b)
    (e : DLet J ↪ ι) (f : (ι → Bool) → ℝ) (hmf : XdMatchFull e f) (hJ : J ≤ jhi)
    (hκ1 : kLeaf b ≤ κ) (hκ2 : κ < J) :
    J.factorial ≤ srRank b jhi f * ∑ k ∈ dbarWin 8 b κ, k.factorial * (J - k).factorial := by
  obtain ⟨δ, hδ, hEq⟩ := srRank_spec (ι := ι) hb f
  rw [← hEq]
  exact xd_srDim_ge hb hδ e f hmf hJ hκ1 hκ2

end GwExponent.Algebra
