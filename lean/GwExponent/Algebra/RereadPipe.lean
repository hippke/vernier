-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadChirpSwitch
import GwExponent.Algebra.RereadOBasic

/-!
# Multi-stage, multi-order streaming pipelines (package `RereadPipe`)

Source: PIPE2.md Thm 2.1 ("a two-order streaming pipeline ... H = S ln 2 · ∑_t c_{i(t)}(P, R)"): the bound is governed by
the sum over passes of the switch numbers `c_t = switches + 1` of the pass orders. Here a pipeline is any list of stages
`(M_t, L_t)` (one pass of the streaming machine `M_t` over the order `L_t`, common state type, state handed on), so
two-order pipelines, passes in reverse orders, and different machines per stage are all covered. No duplicate-freeness
of the orders is needed.

Statements (`n = m³`, constants as in `RereadChirpSwitch`).
* `pipeline_switch_bound`: for `S ≠ []`, blocks of at most `ℓ` coordinates with `ℓ h⁴ ≤ (Δ²/1600) n`, gap `≥ Δ`:
  `rereadC Δ · n/h⁶ ≤ (∑_t (switches blk L_t + 1) + 1) · log₂ |St|`.
* `multipass_switch_bound`: an ordinary `p`-pass machine (`Streaming.Machine`, any order, `p ≥ 1`) with
  `Δ ≤ chirpGap m h M order p` has `rereadC Δ · n/h⁶ ≤ (p (switches blk order + 1) + 1) · log₂ |St|`.

Proof plan.
* `pipeline_switch_bound`: `chirp_switch_bound` for `O = pipeline init S accept`; `pipeline_reads` turns `O.reads` into
  `(S.map Prod.snd).flatten`; `switches_flatten_le` (the list `S.map Prod.snd` is nonempty) gives
  `switches + 2 ≤ ∑ (switches + 1) + 1` (`List.map_map`); multiply by `log₂ |St| ≥ 0` (`Real.logb_nonneg`,
  `|St| ≥ 1` from `init`), `Nat.cast_le`, `le_trans`.
* `multipass_switch_bound`: `pipeline_replicate_acc` identifies `chirpGap m h M order p` with
  `oGap (chirpMean m h) (pipeline M.init (List.replicate p (M, order)) M.accept)` (`chirpGap`, `oGap`, `funext`);
  `pipeline_switch_bound` with `S = List.replicate p (M, order)` (`List.replicate_succ_ne_nil`), and
  `(List.replicate p (M, order)).map f = List.replicate p (f (M, order))`, `List.sum_replicate`, `smul_eq_mul`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem pipeline_switch_bound {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (init : St) (S : List (Machine (CIdx m) St × List (CIdx m))) (hS : S ≠ []) (accept : St → Bool)
    (hgap : Δ ≤ oGap (chirpMean m h) (OMachine.pipeline init S accept)) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      (((S.map (fun ML => switches blk ML.2 + 1)).sum + 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) := by
  have hbase := chirp_switch_bound hΔ hΔ1 m hm h hh hβ blk ℓ hℓ hℓh (OMachine.pipeline init S accept) hgap
  rw [OMachine.pipeline_reads] at hbase
  -- the stage orders are nonempty, so the flattened switch count is controlled by the per-stage sums
  have hne : S.map Prod.snd ≠ [] := fun h0 => hS (List.map_eq_nil_iff.mp h0)
  have hsw := switches_flatten_le blk (S.map Prod.snd) hne
  have hsum : ((S.map Prod.snd).map (fun L => switches blk L + 1)).sum =
      (S.map (fun ML => switches blk ML.2 + 1)).sum := by
    simp [List.map_map, Function.comp_def]
  have hnat : switches blk (S.map Prod.snd).flatten + 2 ≤ (S.map (fun ML => switches blk ML.2 + 1)).sum + 1 := by
    omega
  have hcast : ((switches blk (S.map Prod.snd).flatten + 2 : ℕ) : ℝ) ≤
      (((S.map (fun ML => switches blk ML.2 + 1)).sum + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hcard : (1 : ℝ) ≤ (Fintype.card St : ℝ) := by
    have : Nonempty St := ⟨init⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card St)
  have hL : 0 ≤ Real.logb 2 (Fintype.card St) := Real.logb_nonneg (by norm_num) hcard
  exact le_trans hbase (mul_le_mul_of_nonneg_right hcast hL)

theorem multipass_switch_bound {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ)
    (hh : 1 ≤ h) (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (M : Machine (CIdx m) St) (order : List (CIdx m)) (p : ℕ) (hp : 1 ≤ p)
    (hgap : Δ ≤ chirpGap m h M order p) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      ((p * (switches blk order + 1) + 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) := by
  -- the one-machine chirp gap is the gap of the `p`-fold pipeline of `(M, order)`
  have hacc : (OMachine.pipeline M.init (List.replicate p (M, order)) M.accept).acc =
      M.acc order p :=
    funext (fun x => OMachine.pipeline_replicate_acc M order p x)
  have hgap' : Δ ≤ oGap (chirpMean m h) (OMachine.pipeline M.init (List.replicate p (M, order)) M.accept) := by
    have heq : oGap (chirpMean m h) (OMachine.pipeline M.init (List.replicate p (M, order)) M.accept) =
        chirpGap m h M order p := by
      unfold oGap chirpGap
      rw [hacc]
    rw [heq]
    exact hgap
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hS : List.replicate (q + 1) (M, order) ≠ [] := List.replicate_succ_ne_nil
  have hbase := pipeline_switch_bound hΔ hΔ1 m hm h hh hβ blk ℓ hℓ hℓh M.init (List.replicate (q + 1) (M, order))
    hS M.accept hgap'
  have hsum : ((List.replicate (q + 1) (M, order)).map (fun ML => switches blk ML.2 + 1)).sum =
      (q + 1) * (switches blk order + 1) := by
    simp [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [hsum] at hbase
  exact hbase

end GwExponent.Algebra
