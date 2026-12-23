-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellTwoPassLayer
import GwExponent.Algebra.CellAssembly

/-!
# Two passes in two arbitrary orders, generic laws (package `CellTwoPass`, CELL.md Cor 6.2 before the chirp step)

Source: CELL.md Cor 6.2: a machine with `S`-bit state, pass 1 in one order (chunks = rows), pass 2 in another order
(columns), whose pass-1 chunk maps have, for every start state, a cell-rectangle partition with `≤ 2^s` atoms and
remainder `≤ ρ`.

* `cell_two_pass`: with `NI` atoms per partition, `N₂ = |St|^{switches + 1}` pass-2 transcripts,
  `|gap| ≤ √(4 Λ log(NI^K N₂) + 100 Σ_c v_c²) + K (1/2) ρ |St| √(NI N₂) (1 + e^{w/2})`.
* `cell_two_pass_hyb`: the hybrid form (mixture gap within the remainder term of a coin average of gaps of rectangle
  transcripts into `(Fin K → Fin NI) × (Fin (switches+1) → St)`), used by `CellChirp`.

Proof plan. `cell_twopass_layer` gives `T`; `part b σ = Classical.choose (hI b (M.prevSt σ b))` (a `Fin NI`-valued
cell-rectangle partition of `rowSet b = univ.filter (row · = some b)`, rewriting with `T.row = row`, `T.col = col`), with
`hρ` from `Classical.choose_spec` and `T.msg b σ = M.chunkMap b (M.prevSt σ b)`. Then `cell_two_layer` resp.
`cell_two_layer_hyb` with `ρ_b = ρ`, `w_b = w`; `Fintype.card_fin`, `Fintype.card_fun`; `Finset.sum_const`, `card_univ`.
For `cell_two_pass_hyb` the transcripts are those of `cell_hyb_final` (state them as an existential over a coin-indexed
family: weights `coinW`, rectangle maps `H u`, decisions `G u`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem cell_two_pass [Nonempty κ] {Θ St : Type*} [Fintype Θ] [Nonempty Θ] [Fintype St] [DecidableEq St]
    {K NI : ℕ} (M : TwoPass ι St K) (row : ι → Option (Fin K)) (hrow : ∀ b, ∀ j ∈ M.chunks b, row j = some b)
    (col : ι → κ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hI : ∀ b σ, ∃ I : (ι → Bool) → Fin NI, CellPartition (univ.filter (fun j => row j = some b)) col I ∧
      ∀ a, InjBound (univ.filter (fun j => row j = some b)) col (cellRem I (M.chunkMap b σ) a) ρ)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ c, ∑ j ∈ univ.filter (fun j => col j = c), μ θ j ^ 2 ≤ v c)
    (hv1 : ∀ c, v c ≤ 1) (w : ℝ) (hw : ∀ θ b, ∑ j ∈ univ.filter (fun j => row j = some b), μ θ j ^ 2 ≤ w) :
    |mixExpect μ M.acc - expect nullLaw M.acc| ≤
      Real.sqrt (4 * Λ * Real.log ((NI : ℝ) ^ K * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) +
        100 * ∑ c, v c ^ 2) +
      K * (1 / 2 * ρ * Fintype.card St * Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) *
        (1 + Real.exp (w / 2))) := by
  obtain ⟨T, hrow_eq, hcol_eq, hmsg, hWF, g, hg, hacc⟩ := cell_twopass_layer M row hrow col
  have hM : M.acc = T.acc g := funext hacc
  have hrs : ∀ b, T.rowSet b = univ.filter (fun j => row j = some b) := fun b => by
    simp only [TwoLayer.rowSet, hrow_eq]
  choose I hIpart hIrem using hI
  obtain ⟨part, hpart, hρ⟩ : ∃ part : Fin K → (Fin K → Option St) → (ι → Bool) → Fin NI,
      (∀ b σ, CellPartition (T.rowSet b) T.col (part b σ)) ∧
        ∀ b σ a, InjBound (T.rowSet b) T.col (cellRem (part b σ) (T.msg b σ) a) ρ :=
    ⟨fun b σ => I b (M.prevSt σ b), fun b σ => by
      rw [hrs b, hcol_eq]; exact hIpart b (M.prevSt σ b),
     fun b σ a => by
      rw [hrs b, hcol_eq, hmsg b σ]; exact hIrem b (M.prevSt σ b) a⟩
  have hw' : ∀ θ b, ∑ j ∈ T.rowSet b, μ θ j ^ 2 ≤ (fun _ => w) b := fun θ b => by
    rw [hrs b]; exact hw θ b
  have hv' : ∀ θ c, ∑ j ∈ univ.filter (fun j => T.col j = c), μ θ j ^ 2 ≤ v c := fun θ c => by
    rw [hcol_eq]; exact hv θ c
  have key := TwoLayer.cell_two_layer T hWF part hpart (fun _ => ρ) (fun _ => hρ0) hρ μ hμ hΛ0 hΛ v hv' hv1
    (fun _ => w) hw' g hg
  rw [hM]
  refine key.trans (le_of_eq ?_)
  simp only [Fintype.card_fin, Fintype.card_fun, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow]

theorem cell_two_pass_hyb [Nonempty κ] {Θ St : Type*} [Fintype Θ] [Nonempty Θ] [Fintype St] [DecidableEq St]
    {K NI : ℕ} (M : TwoPass ι St K) (row : ι → Option (Fin K)) (hrow : ∀ b, ∀ j ∈ M.chunks b, row j = some b)
    (col : ι → κ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hI : ∀ b σ, ∃ I : (ι → Bool) → Fin NI, CellPartition (univ.filter (fun j => row j = some b)) col I ∧
      ∀ a, InjBound (univ.filter (fun j => row j = some b)) col (cellRem I (M.chunkMap b σ) a) ρ)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1) (w : ℝ)
    (hw : ∀ θ b, ∑ j ∈ univ.filter (fun j => row j = some b), μ θ j ^ 2 ≤ w) :
    ∃ (U : Type) (_ : Fintype U) (W : U → ℝ)
      (H : U → (ι → Bool) → (Fin K → Fin NI) × (Fin (switches col M.order₂ + 1) → St))
      (G : U → (Fin K → Fin NI) × (Fin (switches col M.order₂ + 1) → St) → ℝ),
      (∀ u, 0 ≤ W u) ∧ ∑ u, W u = 1 ∧ (∀ u, RectTranscript col (H u)) ∧ (∀ u t, 0 ≤ G u t ∧ G u t ≤ 1) ∧
      |(mixExpect μ M.acc - expect nullLaw M.acc) -
          ∑ u, W u * (mixExpect μ (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x)))| ≤
        K * (1 / 2 * ρ * Fintype.card St *
          Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) * (1 + Real.exp (w / 2))) := by
  obtain ⟨T, hrow_eq, hcol_eq, hmsg, hWF, g, hg, hacc⟩ := cell_twopass_layer M row hrow col
  have hM : M.acc = T.acc g := funext hacc
  have hrs : ∀ b, T.rowSet b = univ.filter (fun j => row j = some b) := fun b => by
    simp only [TwoLayer.rowSet, hrow_eq]
  choose I hIpart hIrem using hI
  obtain ⟨part, hpart, hρ⟩ : ∃ part : Fin K → (Fin K → Option St) → (ι → Bool) → Fin NI,
      (∀ b σ, CellPartition (T.rowSet b) T.col (part b σ)) ∧
        ∀ b σ a, InjBound (T.rowSet b) T.col (cellRem (part b σ) (T.msg b σ) a) ρ :=
    ⟨fun b σ => I b (M.prevSt σ b), fun b σ => by
      rw [hrs b, hcol_eq]; exact hIpart b (M.prevSt σ b),
     fun b σ a => by
      rw [hrs b, hcol_eq, hmsg b σ]; exact hIrem b (M.prevSt σ b) a⟩
  have hw' : ∀ θ b, ∑ j ∈ T.rowSet b, μ θ j ^ 2 ≤ (fun _ => w) b := fun θ b => by
    rw [hrs b]; exact hw θ b
  have hyb := TwoLayer.cell_two_layer_hyb T hWF part hpart (fun _ => ρ) (fun _ => hρ0) hρ μ hμ (fun _ => w) hw'
    g hg
  -- Per coin table: the rectangle transcript and the decision of the hybrid, from `cell_hyb_final`.
  choose hRect G hG01 hGeq using fun u => TwoLayer.cell_hyb_final T hWF part hpart g hg u
  obtain ⟨H, hH⟩ : ∃ H : (Fin K → (Fin K → Option St) → Fin NI → St) → (ι → Bool) →
      (Fin K → Fin NI) × (Fin (switches col M.order₂ + 1) → St),
      ∀ u x, H u x = ((fun b : Fin K => part b (T.hybStage part K u x b) x),
        T.leaf (T.hybStage part K u x K) x) :=
    ⟨fun u x => ((fun b : Fin K => part b (T.hybStage part K u x b) x),
        T.leaf (T.hybStage part K u x K) x), fun _ _ => rfl⟩
  have hRectH : ∀ u, RectTranscript col (H u) := fun u => by
    have h := hRect u
    rw [hcol_eq] at h
    rw [funext (hH u)]
    exact h
  have hGH : ∀ u x, G u (H u x) = T.hybAcc part g K u x := fun u x => by
    rw [hH u x]; exact (hGeq u x).symm
  have hsum : ∀ u, (mixExpect μ (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x))) =
      mixExpect μ (T.hybAcc part g K u) - expect nullLaw (T.hybAcc part g K u) := fun u => by
    simp only [hGH u]
  -- The coin tables form a finite type in universe 0 (`U : Type`): index them by `Fin` through an equivalence.
  obtain ⟨e, -⟩ : ∃ e : Fin (Fintype.card (Fin K → (Fin K → Option St) → Fin NI → St)) ≃
      (Fin K → (Fin K → Option St) → Fin NI → St), True := ⟨(Fintype.equivFin _).symm, trivial⟩
  refine ⟨Fin (Fintype.card (Fin K → (Fin K → Option St) → Fin NI → St)), inferInstance,
    fun u => T.coinW part (e u), fun u => H (e u), fun u t => G (e u) t,
    fun u => TwoLayer.cell_coinW_nonneg T part (e u), ?_, fun u => hRectH (e u), fun u t => hG01 (e u) t, ?_⟩
  · exact (Equiv.sum_comp e (fun v => T.coinW part v)).trans (TwoLayer.cell_coinW_sum T part)
  · rw [hM]
    beta_reduce
    have hsumE : ∑ u, T.coinW part (e u) * (mixExpect μ (fun x => G (e u) (H (e u) x)) -
        expect nullLaw (fun x => G (e u) (H (e u) x))) =
        ∑ v, T.coinW part v * (mixExpect μ (T.hybAcc part g K v) - expect nullLaw (T.hybAcc part g K v)) := by
      refine Eq.trans ?_ (Equiv.sum_comp e (fun v => T.coinW part v *
        (mixExpect μ (T.hybAcc part g K v) - expect nullLaw (T.hybAcc part g K v))))
      exact Finset.sum_congr rfl (fun u _ => by rw [hsum (e u)])
    rw [hsumE]
    refine hyb.trans (le_of_eq ?_)
    simp only [Fintype.card_fin, Fintype.card_fun, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow]

end GwExponent.Algebra
