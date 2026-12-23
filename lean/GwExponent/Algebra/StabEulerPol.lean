-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabEuler
import GwExponent.Algebra.StabSup
import GwExponent.Algebra.NuSymT

/-!
# Balanced-product identity, polarised form, and the one-level bound (package `StabEulerPol`)

Source: STABLE.md Prop 2.1 (`P_j = ∑_{Bal_j} E(π; ka, kb)`) and the first inequality of Cor 2.3 in triangle form
(`‖P_j‖ ≤ ∑_{Bal} ‖E‖ ≤ s · |Bal| · max ‖E‖`; the frame family / `ν` part of Cor 2.3 is not formalised).

Proof plan. `polTensor C j = (polI j).run C univ = polMap j (toPoly C) univ` (`polI_run_eq`) `= polMap j (hc j (toPoly C)) univ`
(`stab_polMap_univ_hc`); rewrite with `stab_euler_poly` and `stab_polMap_sum` (twice). Norms: `nu_tNorm_finsum_le` (NuSymT) twice;
each `tNorm (Epi …) ≤ stabNum` for `t < size`, `(ka,kb) ∈ balSet j` (`ka + kb ≤ j` from the filter; `stab_bound_num`); `Finset.sum_le_card_nsmul`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem stab_euler_pol (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) :
    polTensor C j = fun w => ∑ t ∈ range C.size, ∑ q ∈ balSet j, Epi C j t q.1 q.2 w := by
  have h1 : polTensor C j = polMap j (toPoly C) univ := congrFun (polI_run_eq j C) univ
  rw [h1, stab_polMap_univ_hc, stab_euler_poly C hj]
  funext w
  simp only [stab_polMap_sum, Epi]

theorem stab_one_level (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) :
    tNorm (polTensor C j) ≤ ∑ t ∈ range C.size, ∑ q ∈ balSet j, tNorm (Epi C j t q.1 q.2) := by
  rw [stab_euler_pol C hj]
  exact (nu_tNorm_finsum_le (range C.size) (fun t w => ∑ q ∈ balSet j, Epi C j t q.1 q.2 w)).trans
    (Finset.sum_le_sum fun t _ => nu_tNorm_finsum_le (balSet j) (fun q w => Epi C j t q.1 q.2 w))

theorem stab_one_level_num (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) :
    tNorm (polTensor C j) ≤ C.size * (balSet j).card * stabNum C j := by
  refine (stab_one_level C hj).trans ?_
  have hin : ∀ t ∈ range C.size, ∑ q ∈ balSet j, tNorm (Epi C j t q.1 q.2) ≤
      (balSet j).card • stabNum C j := by
    intro t ht
    apply Finset.sum_le_card_nsmul
    rintro ⟨ka, kb⟩ hq
    have hk : ka + kb ≤ j := (mem_filter.1 hq).2.2.2.2
    exact (stab_bound_num C j).2 t (mem_range.1 ht) ka kb hk
  refine (Finset.sum_le_card_nsmul _ _ _ hin).trans ?_
  rw [card_range, nsmul_eq_mul, nsmul_eq_mul]
  exact le_of_eq (by ring)

end GwExponent.Algebra
