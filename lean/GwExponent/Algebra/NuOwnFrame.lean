-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuDefs
import GwExponent.Algebra.SpineBridge
import GwExponent.Algebra.SpineBlocks
import GwExponent.Algebra.SpineChainSpan
import GwExponent.Algebra.SpineConj
import GwExponent.Algebra.SpineWords

/-!
# The circuit's own space of a shape lies in one train frame of bond `s` (package `NuOwnFrame`)

Source: NORMN.md sect. 1 ("By MLS Lemma 3.1 (c), the chain `c_σ` carries nested spaces `W_{c_σ,1} ⊇ … ⊇ W_{c_σ,d}`
with dims `≤ s`, blocks of `≥ 8` rows, and `T_{c_σ} ∈ V_σ := W_{c_σ,1} ⊗ H_{[j] \ S_1}`. Lemma 4.1 (iii) holds for
every element of `V_σ`"), Consequence (i) of Thm 3 ("the circuit's own family is one admissible 𝓕, `r = s`").

Statement `nu_own_frame`: for `c ∈ Ch_d(j)`, `1 ≤ d`, `8 · 3^d ≤ j`, there is a valid train frame `F` with bond
`C.size`, `d` levels, and `ownSpace C (canonChain j (shapeOf c)) ⊆ V_F`.

Proof plan (the construction in the docstring of `SpineShape`, without `train_level`).
If `ι` is empty: take `D = d - 1`, `ℓ = blk σ`, `b = j - pl ℓ D`, `e = finCongr _`, `G = 0`; `Valid` holds since
`blk_ge_eight` gives the block sizes and the nesting holds with `R = 0`; `Mem` holds vacuously because
`Fin (pl ℓ D) → ι` is empty (`pl ℓ D ≥ 8 > 0`), `IsEmpty` of the function type (`Pi.isEmpty`-style: `isEmpty_fun`).
Otherwise fix `i0 : ι`. `σ = shapeOf c`, `ℓ = blk σ`, `D = d - 1`, `b = j - pl ℓ D` (`pl ℓ D = σ_1 ≤ j` by `pl_blk`,
`shape_le`), `e = finCongr (h : pl ℓ D + b = j)`,
`G t g a := bondGen C (iseg j (pl ℓ t)) (canonChain j (σ.drop (d - t))) g (extW i0 a)` (`g : Fin C.size`, cast to ℕ).
* `Valid.1`: `blk_ge_eight hc hj t (t < d)`.
* `Valid.2` (`t < D`): `bondGen_inSpan` (row sets have `≥ 2` rows: `chain_sets_two` on `canonChain_mem hc`),
  `bondGen_rowsDep`, `prefix_rep` with `a = pl ℓ t`, `b = ℓ (t+1)` (`pl ℓ (t+1) = pl ℓ t + ℓ (t+1)` is definitional),
  and the identification of the level-`t` set of the canonical chain with `iseg j (pl ℓ t)` (`pl_blk`, `canonChain`,
  `List.drop` bookkeeping: `List.drop_eq_getElem_cons`, `List.getD_eq_getElem`).
* `Mem`: `T ∈ ownSpace` is `InSpan (bondGen C (iseg j σ_1) (canonChain j σ.tail)) C.size (iseg j σ_1) T`
  (`canonChain j σ = iseg j σ_1 :: canonChain j σ.tail`, `List.map_cons`, `σ ≠ []` from `chains_length` and `d ≥ 1`);
  `prefix_rep` with `a = pl ℓ D = σ_1`, `b`, gives `T (extW i0 (Fin.append u v)) = ∑_h U h (extW i0 u) R h v`; and
  `extW i0 w = fun c => w ((finCongr _).symm c)` for words of length exactly `j` (unfold `extW`, `dif_pos c.isLt`,
  `finCongr_symm_apply`, `Fin.cast`), so this is `F.Mem T` (reindex `Fin C.size` vs `range C.size`:
  `Finset.sum_range` / `Fin.sum_univ_eq_sum_range`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first block is a lower bound for every prefix length: `ℓ 0 ≤ pl ℓ t`. -/
private theorem nu_pl_ge (ℓ : ℕ → ℕ) (t : ℕ) : ℓ 0 ≤ pl ℓ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => show ℓ 0 ≤ pl ℓ t + ℓ (t + 1); omega

/-- At every level `t < d` the chain of shape `shapeOf c` is `S_t :: rest_t`, with `S_t = iseg j (pl (blk σ) t)`. -/
private theorem nu_canon_drop {j d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (t : ℕ) (ht : t < d) :
    canonChain j ((shapeOf c).drop (d - 1 - t)) =
      iseg j (pl (blk (shapeOf c)) t) :: canonChain j ((shapeOf c).drop (d - t)) := by
  have hlen : (shapeOf c).length = d := by simp [shapeOf, chains_length hc]
  have hlt : d - 1 - t < (shapeOf c).length := by omega
  rw [pl_blk hc t ht, show d - t = d - 1 - t + 1 by omega, List.drop_eq_getElem_cons hlt,
    List.getD_eq_getElem _ _ hlt]
  rfl

theorem nu_own_frame (C : Circuit ι) {j d : ℕ} (hd : 1 ≤ d) (hj : 8 * 3 ^ d ≤ j)
    {c : List (Finset (Fin j))} (hc : c ∈ chains j d) :
    ∃ F : TFrame ι j C.size, F.Valid ∧ F.D + 1 = d ∧
      ∀ T : (Fin j → ι) → ℝ, ownSpace C (canonChain j (shapeOf c)) T → F.Mem T := by
  have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hj2 : 2 * 3 ^ d ≤ j := by omega
  have hcan : canonChain j (shapeOf c) ∈ chains j d := canonChain_mem hc
  have hpl_le : ∀ t, t < d → pl (blk (shapeOf c)) t ≤ j := fun t ht => by
    rw [pl_blk hc t ht]
    exact shape_le hc _
  have hpl0 : pl (blk (shapeOf c)) (d - 1) ≤ j := hpl_le (d - 1) (by omega)
  have hn : pl (blk (shapeOf c)) (d - 1) + (j - pl (blk (shapeOf c)) (d - 1)) = j := by omega
  have hℓ8 : ∀ t, t < d → 8 ≤ blk (shapeOf c) t := fun t ht => blk_ge_eight hc hj t ht
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · -- no letters: the bond generators are zero, and every word-indexed condition is vacuous
    have hpos : 0 < pl (blk (shapeOf c)) (d - 1) := by
      have h8 := hℓ8 0 (by omega)
      have := nu_pl_ge (blk (shapeOf c)) (d - 1)
      omega
    refine ⟨⟨d - 1, blk (shapeOf c), j - pl (blk (shapeOf c)) (d - 1), finCongr hn,
      fun _ _ _ => 0⟩, ?_, ?_, ?_⟩
    · unfold TFrame.Valid
      dsimp only
      exact ⟨fun t ht => hℓ8 t (by omega), fun t _ g => ⟨fun _ _ => 0, fun u v => by simp⟩⟩
    · show d - 1 + 1 = d
      omega
    · intro T _
      unfold TFrame.Mem
      dsimp only
      exact ⟨fun _ _ => 0, fun u _ => (IsEmpty.false (u ⟨0, hpos⟩)).elim⟩
  · -- fix a letter `i0` and take the bond generators of the initial-segment chains of shape `shapeOf c`
    have hS_mem : ∀ t, t < d → iseg j (pl (blk (shapeOf c)) t) ∈ canonChain j (shapeOf c) := by
      intro t ht
      have hlt : d - 1 - t < (shapeOf c).length := by simp [shapeOf, chains_length hc]; omega
      rw [pl_blk hc t ht]
      have hmem : (shapeOf c).getD (d - 1 - t) 0 ∈ shapeOf c := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem _
      exact List.mem_map_of_mem (f := iseg j) hmem
    have hS_two : ∀ t, t < d → 2 ≤ (iseg j (pl (blk (shapeOf c)) t)).card :=
      fun t ht => chain_sets_two hcan hj2 _ (hS_mem t ht)
    refine ⟨⟨d - 1, blk (shapeOf c), j - pl (blk (shapeOf c)) (d - 1), finCongr hn,
      fun t g a => bondGen C (iseg j (pl (blk (shapeOf c)) t))
        (canonChain j ((shapeOf c).drop (d - t))) g.val (extW (j := j) i0 a)⟩, ?_, ?_, ?_⟩
    · unfold TFrame.Valid
      dsimp only
      refine ⟨fun t ht => hℓ8 t (by omega), fun t ht g => ?_⟩
      have hr : canonChain j ((shapeOf c).drop (d - (t + 1))) =
          iseg j (pl (blk (shapeOf c)) t) :: canonChain j ((shapeOf c).drop (d - t)) := by
        rw [show d - (t + 1) = d - 1 - t by omega]
        exact nu_canon_drop hc t (by omega)
      obtain ⟨R, hR⟩ := prefix_rep (j := j) (a := pl (blk (shapeOf c)) t)
        (b := blk (shapeOf c) (t + 1)) (s := C.size) (hpl_le (t + 1) (by omega)) i0
        (fun h => bondGen C (iseg j (pl (blk (shapeOf c)) t)) (canonChain j ((shapeOf c).drop (d - t))) h)
        (bondGen C (iseg j (pl (blk (shapeOf c)) (t + 1))) (canonChain j ((shapeOf c).drop (d - (t + 1)))) g.val)
        (fun h => bondGen_rowsDep C _ _ h)
        (by rw [hr]; exact bondGen_inSpan C _ (hS_two t (by omega)) _ g.val)
      exact ⟨R, fun u v => hR u v⟩
    · show d - 1 + 1 = d
      omega
    · intro T hT
      unfold TFrame.Mem
      dsimp only
      have hc0 : canonChain j (shapeOf c) = iseg j (pl (blk (shapeOf c)) (d - 1)) ::
          canonChain j ((shapeOf c).drop (d - (d - 1))) := by
        have h0 := nu_canon_drop hc (d - 1) (by omega)
        rwa [show d - 1 - (d - 1) = 0 by omega, List.drop_zero] at h0
      have hown : InSpan (fun h _ => bondGen C (iseg j (pl (blk (shapeOf c)) (d - 1)))
          (canonChain j ((shapeOf c).drop (d - (d - 1)))) h) C.size
          (iseg j (pl (blk (shapeOf c)) (d - 1))) T := by
        have h1 := hT
        unfold ownSpace at h1
        rw [hc0] at h1
        exact h1
      obtain ⟨Q, hQ⟩ := prefix_rep (j := j) (a := pl (blk (shapeOf c)) (d - 1))
        (b := j - pl (blk (shapeOf c)) (d - 1)) (s := C.size) (by omega) i0
        (fun h => bondGen C (iseg j (pl (blk (shapeOf c)) (d - 1)))
          (canonChain j ((shapeOf c).drop (d - (d - 1)))) h) T
        (fun h => bondGen_rowsDep C _ _ h) hown
      refine ⟨Q, fun u v => ?_⟩
      have hw : (fun c' : Fin j => Fin.append u v ((finCongr hn).symm c')) =
          extW (j := j) i0 (Fin.append u v) := by
        funext c'
        have hc'lt := c'.isLt
        unfold extW
        rw [dif_pos (show c'.val < pl (blk (shapeOf c)) (d - 1) + (j - pl (blk (shapeOf c)) (d - 1)) by omega)]
        congr 1
      show T (fun c' => Fin.append u v ((finCongr hn).symm c')) =
        ∑ g : Fin C.size, bondGen C (iseg j (pl (blk (shapeOf c)) (d - 1)))
          (canonChain j ((shapeOf c).drop (d - (d - 1)))) g.val (extW (j := j) i0 u) * Q g v
      rw [hw, hQ u v]

end GwExponent.Algebra
