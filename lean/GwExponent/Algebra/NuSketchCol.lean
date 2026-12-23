-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchRect
import GwExponent.Algebra.NuSketchProt
import GwExponent.Streaming.WeakBlock

/-!
# TL Thm 2.1 and Cor 2.2: a column-local first layer can be re-cut (package `NuSketchCol`)

Source: TL.md Thm 2.1 (if the row layer's output `G_1 = Φ(ω, U)` is a function of statistics `ω_c` local to the
column blocks, then `(U, G_1, G_2)` is a function of the transcript of a protocol over the columns) and Cor 2.2
(row messages that are functions of cell statistics `ψ_{bc}`). Lean form (as in the other streaming parts): the
acceptance gap, not KL; entropies `H_0` replaced by log-cardinalities (upper bounds); `ST(1)` is
`Streaming.weak_block` (constants `4 Λ`, `100 ∑ v_b²`); the public value (coins `U`, `G_1`) is the protocol parameter.

Statements (weak-block hypotheses on `μ`: `|μ| ≤ 1/2`, `Λ`-bound, block energies `v_b ≤ 1`).
* `nus_col_local` (Thm 2.1): `ω_c` column-local with values in `Aω`, `G_1 = Φ(ω)`, `G_2` the transcript of a local
  protocol over the columns with public value `G_1`; any decision `g(ω, G_2) ∈ [0,1]`:
  `gap² ≤ 4 Λ (|κ| log|Aω| + ∑_i log K_i) + 100 ∑ v_b²`.
* `nus_cell_local` (Cor 2.2): rows `rb : ι → ρ`, cell statistics `ψ_{bc}` (reading only `D_{bc}`), row-layer
  output `G_1 = Φ(ψ)`; then `gap² ≤ 4 Λ (|κ| |ρ| log|Aψ| + ∑_i log K_i) + 100 ∑ v_b²`.

Proof plan.
* `nus_col_local`: `H x := ((fun b => ω b x), P.trans (Φ (fun b => ω b x)) x)`; rectangular by `nus_rect_seq'` with
  `nus_rect_local` and `nus_bprot_rect`. `weak_block blk H hH μ hμ hΛ0 hΛ v hv hv1 g hg`. Cardinality:
  `Fintype.card_prod`, `Fintype.card_fun`, `nus_bprot_card`; all factors are `≥ 1` (the type is inhabited by
  `H (fun _ => true)`, so `Fintype.card_pos`; a zero factor would make the product type empty), `Real.log_mul`,
  `Real.log_pow`, `Real.log_prod` (`Finset.prod_ne_zero_iff`).
* `nus_cell_local`: `nus_col_local` with `Aω = ρ → Aψ`, `ω c x = fun b => ψ b c x` (column-local because
  `blk j = c` and agreement on column `c` gives agreement on every cell `(b, c)`), `Φ' ω = Φ (fun b c => ω c b)`;
  `Fintype.card_fun`, `Real.log_pow`, `mul_assoc`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Θ : Type*} [Fintype Θ] [Nonempty Θ]

omit [Fintype ι] [DecidableEq ι] in
/-- Logarithm of the size of a transcript space `(κ → Aω) × ∏ i, Fin (K i)`: the product of the alphabet sizes,
so the log splits into `|κ| log |Aω|` and `∑ i, log K i`. Positivity of the cardinality keeps every factor nonzero. -/
private lemma nus_log_card (P : BProt ι κ A) (Aω : Type*) [Fintype Aω] [DecidableEq Aω]
    (hpos : 0 < Fintype.card ((κ → Aω) × ((i : Fin P.R) → Fin (P.K i)))) :
    Real.log (Fintype.card ((κ → Aω) × ((i : Fin P.R) → Fin (P.K i))) : ℝ) =
      (Fintype.card κ : ℝ) * Real.log (Fintype.card Aω) + ∑ i, Real.log (P.K i) := by
  rw [Fintype.card_prod, Fintype.card_fun, nus_bprot_card] at hpos ⊢
  have hne : Fintype.card Aω ^ Fintype.card κ * ∏ i, P.K i ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
  have h1' : (Fintype.card Aω : ℝ) ^ Fintype.card κ ≠ 0 := by exact_mod_cast h1
  have h2' : ((∏ i, P.K i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2
  have hK : ∀ i ∈ (univ : Finset (Fin P.R)), (P.K i : ℝ) ≠ 0 := by
    intro i _
    exact_mod_cast Finset.prod_ne_zero_iff.mp h2 i (mem_univ i)
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul h1' h2', Real.log_pow, Nat.cast_prod, Real.log_prod hK]

theorem nus_col_local (blk : ι → κ) {Aω : Type*} [Fintype Aω] [DecidableEq Aω] (ω : κ → (ι → Bool) → Aω)
    (hω : ∀ b (x y : ι → Bool), (∀ j, blk j = b → x j = y j) → ω b x = ω b y)
    {A : Type*} (Φ : (κ → Aω) → A) (P : BProt ι κ A) (hP : P.Local blk)
    (g : (κ → Aω) × ((i : Fin P.R) → Fin (P.K i)) → ℝ) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤ v b)
    (hv1 : ∀ b, v b ≤ 1) :
    (mixExpect μ (fun x => g ((fun b => ω b x), P.trans (Φ (fun b => ω b x)) x)) -
        expect nullLaw (fun x => g ((fun b => ω b x), P.trans (Φ (fun b => ω b x)) x))) ^ 2 ≤
      4 * Λ * ((Fintype.card κ : ℝ) * Real.log (Fintype.card Aω) + ∑ i, Real.log (P.K i)) +
        100 * ∑ b, v b ^ 2 := by
  have hT : 0 < Fintype.card ((κ → Aω) × ((i : Fin P.R) → Fin (P.K i))) :=
    Fintype.card_pos_iff.mpr ⟨((fun b => ω b (fun _ => true)), P.trans (Φ (fun b => ω b (fun _ => true))) (fun _ => true))⟩
  have hH : RectTranscript blk (fun x => ((fun b => ω b x), P.trans (Φ (fun b => ω b x)) x)) :=
    nus_rect_seq' blk (fun x b => ω b x) (nus_rect_local blk ω hω) Φ (fun a x => P.trans a x)
      (fun a => nus_bprot_rect P blk hP a)
  have key := weak_block blk (fun x => ((fun b => ω b x), P.trans (Φ (fun b => ω b x)) x)) hH μ hμ hΛ0 hΛ v hv hv1
    g hg
  exact le_trans key (le_of_eq (by rw [nus_log_card P Aω hT]))

theorem nus_cell_local (blk : ι → κ) {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (rb : ι → ρ)
    {Aψ : Type*} [Fintype Aψ] [DecidableEq Aψ] (ψ : ρ → κ → (ι → Bool) → Aψ)
    (hψ : ∀ b c (x y : ι → Bool), (∀ j, rb j = b → blk j = c → x j = y j) → ψ b c x = ψ b c y)
    {A : Type*} (Φ : (ρ → κ → Aψ) → A) (P : BProt ι κ A) (hP : P.Local blk)
    (g : (ρ → κ → Aψ) → ((i : Fin P.R) → Fin (P.K i)) → ℝ) (hg : ∀ s t, 0 ≤ g s t ∧ g s t ≤ 1)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤ v b)
    (hv1 : ∀ b, v b ≤ 1) :
    (mixExpect μ (fun x => g (fun b c => ψ b c x) (P.trans (Φ (fun b c => ψ b c x)) x)) -
        expect nullLaw (fun x => g (fun b c => ψ b c x) (P.trans (Φ (fun b c => ψ b c x)) x))) ^ 2 ≤
      4 * Λ * ((Fintype.card κ : ℝ) * ((Fintype.card ρ : ℝ) * Real.log (Fintype.card Aψ)) +
        ∑ i, Real.log (P.K i)) + 100 * ∑ b, v b ^ 2 := by
  have hω : ∀ c (x y : ι → Bool), (∀ j, blk j = c → x j = y j) →
      (fun b => ψ b c x) = (fun b => ψ b c y) := by
    intro c x y h
    funext b
    exact hψ b c x y (fun j _ hj => h j hj)
  have hg' : ∀ t : (κ → ρ → Aψ) × ((i : Fin P.R) → Fin (P.K i)),
      0 ≤ g (fun b c => t.1 c b) t.2 ∧ g (fun b c => t.1 c b) t.2 ≤ 1 :=
    fun t => hg _ t.2
  have key := nus_col_local blk (fun c x b => ψ b c x) hω (fun w => Φ (fun b c => w c b)) P hP
    (fun t => g (fun b c => t.1 c b) t.2) hg' μ hμ hΛ0 hΛ v hv hv1
  have hlog : Real.log (Fintype.card (ρ → Aψ) : ℝ) = (Fintype.card ρ : ℝ) * Real.log (Fintype.card Aψ) := by
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]
  exact le_trans key (le_of_eq (by rw [hlog]))

end GwExponent.Algebra
