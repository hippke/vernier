-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs
import GwExponent.Algebra.NuSketchPass

/-!
# A two-pass machine is a two-layer protocol (package `CellTwoPassLayer`)

Source: CELL.md Cor 6.2 proof ("Take K = k, L = kS (pass-2 boundary states), A = 2^S"): rows = pass-1 chunks, row
messages = states after each chunk, column protocol = pass 2 cut at the column changes of `order₂`.

`cell_twopass_layer`: for a two-pass machine `M` whose pass-1 chunk `b` lies in row `b` (`hrow`) and any column map
`col`, there is a well-formed two-layer protocol with rows `row`, columns `col`, row messages
`msg b σ = M.chunkMap b (M.prevSt σ b)`, leaves in `Fin (switches col M.order₂ + 1) → St`, and a decision in `{0, 1}`
whose acceptance equals `M.acc`.

Proof plan. Leaf: `nus_pass_transcript M.step₂ M.order₂ col s` gives, for every start state `s`, a rectangle transcript
`H_s` and `g_s` with `foldl = g_s ∘ H_s`; choose them (`Classical.choose`) and put `leaf σ x = H_{last σ} x` with
`last σ = if K = 0 then M.init else (σ ⟨K-1, _⟩).getD M.init`, decision `g σ l = if M.accept (g_{last σ} l) then 1 else 0`.
WF: `chunkMap b s` reads only the coordinates of `M.chunks b ⊆ rowSet b` (induction on the list, `List.foldl`);
`hrow`. Acceptance: `(T.stage x (n+1)) ⟨n,_⟩ = some (state after n+1 chunks)` and `last (T.board x) = M.pass1 x`
(induction on `n`, `List.finRange_succ_last`/`List.foldl_append`, `Function.update_same`, `Function.update_noteq`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Helper lemmas -/

/-- Congruence of a pass-1 chunk fold: inputs agreeing on the chunk give the same state. -/
private lemma tp_foldl_congr {St : Type*} {K : ℕ} (M : TwoPass ι St K) (L : List ι) (x y : ι → Bool) (s : St) :
    (∀ j ∈ L, x j = y j) →
      L.foldl (fun s j => M.step₁ s j (x j)) s = L.foldl (fun s j => M.step₁ s j (y j)) s := by
  induction L generalizing s with
  | nil => intro _; rfl
  | cons a L ih =>
    intro h
    simp only [List.foldl_cons]
    rw [h a (by simp)]
    exact ih _ (fun j hj => h j (by simp [hj]))

/-- The pass-1 state after the first `n` chunks (`n ≤ K`; beyond `K` it is the full pass-1 state). -/
private def tpPre {St : Type*} {K : ℕ} (M : TwoPass ι St K) (x : ι → Bool) (n : ℕ) : St :=
  ((List.finRange K).take n).foldl (fun s b => M.chunkMap b s x) M.init

/-- Zero chunks: the initial state. -/
private lemma tpPre_zero {St : Type*} {K : ℕ} (M : TwoPass ι St K) (x : ι → Bool) : tpPre M x 0 = M.init := by
  simp [tpPre]

/-- One more chunk `n < K`: apply the chunk map of row `n`. -/
private lemma tpPre_succ {St : Type*} {K : ℕ} (M : TwoPass ι St K) (x : ι → Bool) (n : ℕ) (h : n < K) :
    tpPre M x (n + 1) = M.chunkMap ⟨n, h⟩ (tpPre M x n) x := by
  unfold tpPre
  rw [List.take_add_one]
  have hget : (List.finRange K)[n]? = some ⟨n, h⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_finRange]
    rfl
  rw [hget]
  simp [List.foldl_append]

/-- All `K` chunks: the full pass-1 state. -/
private lemma tpPre_full {St : Type*} {K : ℕ} (M : TwoPass ι St K) (x : ι → Bool) :
    tpPre M x K = M.pass1 x := by
  unfold tpPre TwoPass.pass1
  rw [List.take_of_length_le (by simp)]

/-- Row `n` of the board: after `n` rows, row `b < n` holds the state after chunks `0, …, b`. -/
private lemma tp_stage_spec {St Lf : Type*} {K : ℕ} (M : TwoPass ι St K) (T : TwoLayer ι κ St Lf K)
    (hmsg : ∀ b σ x, T.msg b σ x = M.chunkMap b (M.prevSt σ b) x) (x : ι → Bool) :
    ∀ n, n ≤ K → ∀ b : Fin K, b.val < n → T.stage x n b = some (tpPre M x (b.val + 1)) := by
  intro n
  induction n with
  | zero => intro _ b hb; exact absurd hb (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn b hb
    have hnK : n < K := by omega
    have ih' := ih (by omega)
    rw [TwoLayer.stage, dif_pos hnK]
    by_cases hbn : b.val < n
    · have hne : b ≠ ⟨n, hnK⟩ := by
        intro h
        subst h
        simp at hbn
      rw [Function.update_of_ne hne]
      exact ih' b hbn
    · have hbeq : b = ⟨n, hnK⟩ := Fin.ext (by simp; omega)
      subst hbeq
      rw [Function.update_self]
      simp only [hmsg]
      congr 1
      rw [show (⟨n, hnK⟩ : Fin K).val + 1 = n + 1 from rfl, tpPre_succ M x n hnK]
      congr 1
      unfold TwoPass.prevSt
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp [tpPre_zero]
      · rw [dif_neg (by simp; omega)]
        have h1 := ih' ⟨n - 1, by omega⟩ (by simp; omega)
        have e : n - 1 + 1 = n := by omega
        simp only [Fin.val_mk] at h1
        rw [e] at h1
        rw [h1]
        rfl

theorem cell_twopass_layer {St : Type*} {K : ℕ} (M : TwoPass ι St K) (row : ι → Option (Fin K))
    (hrow : ∀ b, ∀ j ∈ M.chunks b, row j = some b) (col : ι → κ) :
    ∃ T : TwoLayer ι κ St (Fin (switches col M.order₂ + 1) → St) K,
      T.row = row ∧ T.col = col ∧ (∀ b σ, T.msg b σ = M.chunkMap b (M.prevSt σ b)) ∧ T.WF ∧
        ∃ g : (Fin K → Option St) → (Fin (switches col M.order₂ + 1) → St) → ℝ,
          (∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1) ∧ ∀ x, M.acc x = T.acc g x := by
  -- Pass 2 from each start state: a rectangle transcript `H s` and an end-state map `G s`.
  choose H hH G hG using fun s : St => nus_pass_transcript M.step₂ M.order₂ col s
  -- The state of the last row (the pass-1 end state, read off the board).
  let last : (Fin K → Option St) → St := fun σ =>
    if h : K = 0 then M.init else (σ ⟨K - 1, by omega⟩).getD M.init
  let T : TwoLayer ι κ St (Fin (switches col M.order₂ + 1) → St) K :=
    ⟨row, col, fun b σ x => M.chunkMap b (M.prevSt σ b) x, fun σ x => H (last σ) x⟩
  have hmsg : ∀ b σ x, T.msg b σ x = M.chunkMap b (M.prevSt σ b) x := fun _ _ _ => rfl
  have hlast : ∀ x, last (T.board x) = M.pass1 x := by
    intro x
    rw [← tpPre_full]
    by_cases hK : K = 0
    · subst hK
      simp [last, tpPre_zero]
    · simp only [last, dif_neg hK]
      have h1 := tp_stage_spec M T hmsg x K le_rfl ⟨K - 1, by omega⟩ (by simp; omega)
      have h2 : T.board x ⟨K - 1, by omega⟩ = some (tpPre M x (K - 1 + 1)) := h1
      rw [h2, show K - 1 + 1 = K by omega]
      rfl
  refine ⟨T, rfl, rfl, fun _ _ => rfl, ⟨?_, ?_⟩,
    fun σ l => if M.accept (G (last σ) l) then 1 else 0, ?_, ?_⟩
  · -- row messages read only their row
    intro b σ y z hyz
    show M.chunkMap b (M.prevSt σ b) y = M.chunkMap b (M.prevSt σ b) z
    unfold TwoPass.chunkMap
    apply tp_foldl_congr
    intro j hj
    apply hyz
    simp [T, TwoLayer.rowSet, hrow b j hj]
  · -- every column leaf is a rectangle transcript
    intro σ
    exact hH (last σ)
  · intro σ l
    dsimp only
    split_ifs <;> norm_num
  · intro x
    have key : G (M.pass1 x) (H (M.pass1 x) x) = M.run x := (hG _ x).symm
    show (if M.accept (M.run x) then (1 : ℝ) else 0) =
      (if M.accept (G (last (T.board x)) (H (last (T.board x)) x)) then 1 else 0)
    rw [hlast x, key]

end GwExponent.Algebra
