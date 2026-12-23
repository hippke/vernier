-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellRectProd
import GwExponent.Algebra.CellNullProd
import GwExponent.Algebra.CellLR

/-!
# One transcript value of the dropping lemma (package `CellDropTerm`)

Source: CELL.md Thm 5.1 proof, bullets 2-4 (`difference = E₀[r_a ∏_c φ_c]`, `|difference| ≤ ρ ∏_c ‖φ_c‖₂`,
`∏_c E₀ φ_c² ≤ E₀[L_B² 1_R]`), for data that read only the row block `B`.

`cell_drop_term`: let `H` be a cell-rectangle partition of `B` (in the application `H = (I, leaf_a)`), `t` a value,
`r` a function reading only `B` with `InjBound B col r ρ`. Then
  `|E_μ[1[H = t] · r]| ≤ ρ · (E₀[(blockLR μ B)² · 1[H = t]])^{1/2}`   (any real `μ`).

Proof plan. `cell_expect_dep` (the integrand reads only `B`): `E_μ[1[H=t] r] = E₀[L_B 1[H=t] r]`.
`cell_rect_indicator`: `1[H = t] = ∏_c ψ_c`, `ψ_c ∈ {0,1}` local. `cell_blockLR_cells`: `L_B = ∏_c L_{D_c}`.
So the integrand is `r · ∏_c φ_c` with `φ_c = L_{D_c} ψ_c` local (`cell_blockLR_dep`; product of local functions is local).
`InjBound` gives `≤ ρ ∏_c ‖φ_c‖₂`; `cell_l2Null_prod`: `∏_c ‖φ_c‖₂ = ‖∏_c φ_c‖₂ = (E₀[L_B² ∏_c ψ_c²])^{1/2}`
and `ψ_c² = ψ_c` (`rcases` on the `0 ∨ 1` alternative), `∏_c ψ_c = 1[H = t]`. `mul_comm`, `Finset.prod_mul_distrib`, `mul_pow`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem cell_drop_term [Nonempty κ] (B : Finset ι) (col : ι → κ) {T : Type*} [DecidableEq T]
    (H : (ι → Bool) → T) (hH : CellPartition B col H) (r : (ι → Bool) → ℝ) (hr : CellDep B r) {ρ : ℝ}
    (hρ : InjBound B col r ρ) (μ : ι → ℝ) (t : T) :
    |expect (prodLaw μ) (fun x => (if H x = t then 1 else 0) * r x)| ≤
      ρ * Real.sqrt (expect nullLaw (fun x => blockLR μ B x ^ 2 * (if H x = t then 1 else 0))) := by
  -- cell-local factors `ψ_c` of the indicator and `f_c = L_{D_c} ψ_c` of the block likelihood ratio
  obtain ⟨ψ, hψdep, hψ01, hψprod⟩ := cell_rect_indicator B col H hH t
  obtain ⟨f, hf_def⟩ : ∃ f : κ → (ι → Bool) → ℝ,
      ∀ c x, f c x = blockLR μ (cellSet B col c) x * ψ c x := ⟨_, fun _ _ => rfl⟩
  have hfdep : ∀ c, CellDep (cellSet B col c) (f c) := by
    intro c x y hxy
    rw [hf_def c x, hf_def c y, cell_blockLR_dep B col μ c x y hxy, hψdep c x y hxy]
  -- the integrand reads only `B`
  have hFdep : CellDep B (fun x => (if H x = t then (1 : ℝ) else 0) * r x) := by
    intro x y hxy
    have hHxy : H x = H y := hH.1 x y hxy
    have hrxy : r x = r y := hr x y hxy
    simp only [hHxy, hrxy]
  -- pointwise: the integrand times the block likelihood ratio is `r ∏_c f_c`
  have hprodf : ∀ x, ∏ c, f c x = blockLR μ B x * (if H x = t then (1 : ℝ) else 0) := by
    intro x
    rw [hψprod x]
    simp only [hf_def]
    rw [Finset.prod_mul_distrib, cell_blockLR_cells B col μ x]
  have hpt1 : ∀ x, blockLR μ B x * ((if H x = t then (1 : ℝ) else 0) * r x) = r x * ∏ c, f c x := by
    intro x
    rw [hprodf x]
    ring
  -- the squared product is the squared block likelihood ratio on the fibre
  have hpt2 : ∀ x, (∏ c, f c x) ^ 2 = blockLR μ B x ^ 2 * (if H x = t then (1 : ℝ) else 0) := by
    intro x
    rw [hprodf x]
    split_ifs <;> simp
  have hE : expect (prodLaw μ) (fun x => (if H x = t then (1 : ℝ) else 0) * r x) =
      expect nullLaw (fun x => r x * ∏ c, f c x) := by
    rw [cell_expect_dep B μ _ hFdep]
    simp only [GwExponent.Streaming.expect]
    exact Finset.sum_congr rfl fun x _ => by rw [hpt1 x, mul_comm (nullLaw x)]
  have hmain := hρ f hfdep
  rw [← cell_l2Null_prod B col f hfdep] at hmain
  rw [hE]
  refine hmain.trans (le_of_eq ?_)
  unfold l2Null
  simp only [hpt2]

end GwExponent.Algebra
