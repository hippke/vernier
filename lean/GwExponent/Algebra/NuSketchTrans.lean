-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchPass
import GwExponent.Algebra.NuSketchBlk

/-!
# A TL Cor 2.3 machine is a rectangle transcript of cost `MMachine.cost` (package `NuSketchTrans`)

Source: TL.md Cor 2.3 proof step 3 (simulation by a protocol over the chunks: sketch passes write per-chunk partial
sketches, stream passes in the common order write the state at chunk changes; the decision is a function of the
board). Generic blocks `blk` of at most `ℓ` coordinates; the order `π` is arbitrary.

Statement `nus_transcript`: there are a finite type `T`, a rectangular `H : (ι → Bool) → T` with
`log₂|T| ≤ Mm.cost blk π ℓ` and `g` with `Mm.run π x = g (H x)`.

Proof plan. Induction on the pass list from the end (`List.reverseRecOn`; `MMachine.run` is a `foldl`, so
`run (ps ++ [p]) = p.apply π x (run ps)`, `List.foldl_append`). Base: `T = Unit`, `nus_rect_const`, `log₂ 1 = 0`.
Step with `(T, H, g)` for `ps`:
* `p = sketch r M W F`: `choose` `Hσ, gσ` from `nus_sketch_transcript r M ℓ (W σ) blk hℓ` for every `σ`;
  `H' x = (H x, H_{g (H x)} x)` (`nus_rect_seq'` with `φ = g`), `g' (t, u) = F (g t) (g_{g t} u)`;
  `|T'| = |T| (2ℓM+1)^{|κ| r}` (`Fintype.card_prod`, `Fintype.card_fun`, `Fintype.card_fin`).
* `p = stream step rev`: `L = if rev then π.reverse else π`, `nus_pass_transcript step L blk σ` for every `σ`
  (choose), `switches blk L = switches blk π` (`nus_switches_reverse`); `|T'| = |T| |St|^{switches + 1}`.
Logs: `Real.logb_mul` (both factors `≥ 1`: types inhabited by `H (fun _ => true)`), `Real.logb_pow`,
`List.map_append`, `List.sum_append`, `MPass.cost`. The existential packs `T` with its instances
(`⟨T × _, inferInstance, inferInstance, H', …⟩`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- One pass, for every start state `σ`: a rectangle transcript `Hq σ` with a read-out `G σ` of the end state, and
its size is at most the pass cost. The transcript type `Q` does not depend on `σ`. -/
private lemma nus_pass_step {ι St κ : Type} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]
    [Fintype κ] [DecidableEq κ] (p : MPass ι St) (π : List ι) (blk : ι → κ) (ℓ : ℕ)
    (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ) (s0 : St) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (Hq : St → (ι → Bool) → Q),
      (∀ σ, RectTranscript blk (Hq σ)) ∧
      ∃ G : St → Q → St, (∀ σ x, p.apply π x σ = G σ (Hq σ x)) ∧
        0 < Fintype.card Q ∧ Real.logb 2 (Fintype.card Q) ≤ MPass.cost blk π ℓ p := by
  cases p with
  | sketch r M W F =>
    choose Hs hHs gs hgs using fun σ => nus_sketch_transcript r M ℓ (W σ) blk hℓ
    refine ⟨κ → Fin r → Fin (2 * ℓ * M + 1), inferInstance, inferInstance, Hs, hHs,
      fun σ u => F σ (gs σ u), fun σ x => congrArg (F σ) (hgs σ x), ?_, ?_⟩
    · exact Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩
    · have hc : Fintype.card (κ → Fin r → Fin (2 * ℓ * M + 1))
          = (2 * ℓ * M + 1) ^ (Fintype.card κ * r) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, Fintype.card_fin,
          Nat.mul_comm (Fintype.card κ) r]
      rw [hc]
      simp only [MPass.cost]
      rw [Nat.cast_pow, Real.logb_pow]
      push_cast
      exact le_of_eq (by ring)
  | stream step rev =>
    choose Hs hHs gs hgs using fun σ =>
      nus_pass_transcript step (if rev then π.reverse else π) blk σ
    refine ⟨Fin (switches blk (if rev then π.reverse else π) + 1) → St, inferInstance, inferInstance, Hs, hHs,
      gs, fun σ x => hgs σ x, ?_, ?_⟩
    · exact Fintype.card_pos_iff.mpr ⟨fun _ => s0⟩
    · have hs : switches blk (if rev then π.reverse else π) = switches blk π := by
        cases rev <;> simp [nus_switches_reverse]
      rw [Fintype.card_fun, Fintype.card_fin, hs]
      simp only [MPass.cost, Nat.cast_pow, Real.logb_pow]
      exact le_refl _

/-- Induction over the pass list (from the end), with a fixed initial state: the whole run is a rectangle transcript
of cost at most the sum of the pass costs, and its end state is a function of the transcript. -/
private lemma nus_passes_transcript {ι St κ : Type} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]
    [Fintype κ] [DecidableEq κ] (init : St) (π : List ι) (blk : ι → κ) (ℓ : ℕ)
    (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ) (ps : List (MPass ι St)) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (H : (ι → Bool) → T), RectTranscript blk H ∧
      Real.logb 2 (Fintype.card T) ≤ (ps.map (MPass.cost blk π ℓ)).sum ∧
      ∃ g : T → St, ∀ x, ps.foldl (fun σ P => P.apply π x σ) init = g (H x) := by
  induction ps using List.reverseRecOn with
  | nil =>
    exact ⟨PUnit, inferInstance, inferInstance, fun _ => PUnit.unit, nus_rect_const blk _,
      by simp, fun _ => init, fun _ => rfl⟩
  | append_singleton ps p ih =>
    obtain ⟨T, _, _, H, hH, hlog, g, hg⟩ := ih
    obtain ⟨Q, _, _, Hq, hHq, G, hG, hQpos, hQlog⟩ :=
      nus_pass_step p π blk ℓ hℓ (g (H (fun _ => true)))
    have hT : (Fintype.card T : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨H (fun _ => true)⟩).ne'
    have hQ : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
    refine ⟨T × Q, inferInstance, inferInstance, fun x => (H x, Hq (g (H x)) x),
      nus_rect_seq' blk H hH g Hq hHq, ?_, fun tu => G (g tu.1) tu.2, ?_⟩
    · rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul hT hQ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact add_le_add hlog hQlog
    · intro x
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hg x]
      exact hG _ x

theorem nus_transcript {ι St κ : Type} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]
    [Fintype κ] [DecidableEq κ] (Mm : MMachine ι St) (π : List ι) (blk : ι → κ) (ℓ : ℕ)
    (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (H : (ι → Bool) → T), RectTranscript blk H ∧
      Real.logb 2 (Fintype.card T) ≤ Mm.cost blk π ℓ ∧ ∃ g : T → St, ∀ x, Mm.run π x = g (H x) := by
  obtain ⟨T, hT1, hT2, H, hH, hlog, g, hg⟩ := nus_passes_transcript Mm.init π blk ℓ hℓ Mm.passes
  exact ⟨T, hT1, hT2, H, hH, hlog, g, fun x => hg x⟩

end GwExponent.Algebra
