-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineConj

/-!
# Block lengths of a chain shape (package `SpineBlocks`)

For a chain of shape `σ = [n_1, …, n_d]` (`n_0 := j`): the bottom-up blocks are `blk σ 0 = n_d` and
`blk σ t = n_{d-t} - n_{d-t+1}`; their prefix sums are `pl (blk σ) t = n_{d-t}` (`t < d`); and if `8 · 3^d ≤ j`
every block has length `≥ 8` (MLS Thm 4.2 proof: `|S_d| > j/3^d ≥ 8`, `|S_{u-1} \ S_u| ≥ |S_{u-1}|/3 > j/3^u ≥ 8`).
Also `|S_t| ≥ 2` for every chain set when `2 · 3^d ≤ j` (needed by `SpineChainSpan`), and the shape entries
are strictly decreasing.

Proof plan. `chainsFrom_spec` facts (SpineConj) turned into statements on `σ.getD t 0`
(`List.getD_eq_getElem`, `List.getElem_map`); `n_t > j / 3^t` by induction on `t` (`3 n_t > n_{t-1}`), in the
form `j < 3^t · n_t` (`pow_succ`, `Nat.mul_lt_mul`); then `n_d ≥ 9 > 8` from `8 · 3^d ≤ j < 3^d n_d`, and
`n_{t-1} - n_t ≥ n_{t-1}/3` from `3 n_t ≤ 2 n_{t-1}`, i.e. `3 (n_{t-1} - n_t) ≥ n_{t-1} > j/3^{t-1}`; `omega` after
providing the products. `pl_blk`: induction on `t`, `Nat.sub_add_cancel` with monotonicity.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- One level of `chainsFrom`: a chain of depth `d + 1` is a set `S ⊆ U` with `n0 < 3|S| ≤ 2 n0`
followed by a chain of depth `d` below `S`. -/
private theorem mem_chainsFrom_succ {d n0 : ℕ} {U : Finset (Fin j)} {c : List (Finset (Fin j))} :
    c ∈ chainsFrom (d + 1) n0 U ↔ ∃ S ∈ U.powerset, (n0 < 3 * S.card ∧ 3 * S.card ≤ 2 * n0) ∧
      ∃ r ∈ chainsFrom d S.card S, S :: r = c := by
  rw [chainsFrom]
  simp [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Structure of `chainsFrom`: length `d`, all sets inside `U`, and the size conditions along the
sequence `n0 :: shape` (each entry is less than three times the next and at most twice the previous). -/
private theorem chainsFrom_spec : ∀ (d n0 : ℕ) (U : Finset (Fin j)) (c : List (Finset (Fin j))),
    c ∈ chainsFrom d n0 U → c.length = d ∧ (∀ S ∈ c, S ⊆ U) ∧
      ∀ t, t < d → (n0 :: shapeOf c).getD t 0 < 3 * (n0 :: shapeOf c).getD (t + 1) 0 ∧
        3 * (n0 :: shapeOf c).getD (t + 1) 0 ≤ 2 * (n0 :: shapeOf c).getD t 0 := by
  intro d
  induction d with
  | zero =>
    intro n0 U c hc
    rw [chainsFrom, Finset.mem_singleton] at hc
    subst hc
    simp
  | succ d ih =>
    intro n0 U c hc
    obtain ⟨S, hSU, ⟨h1, h2⟩, r, hr, rfl⟩ := mem_chainsFrom_succ.1 hc
    obtain ⟨hlen, hsub, hshape⟩ := ih S.card S r hr
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro T hT
      rcases List.mem_cons.1 hT with rfl | hT
      · exact Finset.mem_powerset.1 hSU
      · exact (hsub T hT).trans (Finset.mem_powerset.1 hSU)
    · intro t ht
      cases t with
      | zero => simp [shapeOf]; exact ⟨h1, h2⟩
      | succ t =>
        have := hshape t (by omega)
        simpa [shapeOf] using this

/-- Spine chains of depth `d` on `j` rows: the length, the size bound `|S| ≤ j`, and the size conditions
along `j :: shape`. -/
private theorem chains_spec {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) :
    c.length = d ∧ (∀ S ∈ c, S.card ≤ j) ∧
      ∀ t, t < d → (j :: shapeOf c).getD t 0 < 3 * (j :: shapeOf c).getD (t + 1) 0 ∧
        3 * (j :: shapeOf c).getD (t + 1) 0 ≤ 2 * (j :: shapeOf c).getD t 0 := by
  obtain ⟨h1, _, h3⟩ := chainsFrom_spec d j univ c hc
  refine ⟨h1, fun S _ => ?_, h3⟩
  simpa using Finset.card_le_univ S

/-- Growth along a sequence: if `X t < 3 X (t+1)` for `t < d`, then `X 0 < 3^(t+1) X (t+1)` for `t < d`. -/
private theorem lower_aux (X : ℕ → ℕ) (d : ℕ) (h : ∀ t, t < d → X t < 3 * X (t + 1)) :
    ∀ t, t < d → X 0 < 3 ^ (t + 1) * X (t + 1) := by
  intro t
  induction t with
  | zero => intro ht; simpa using h 0 ht
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := h (t + 1) ht
    have hp : 0 < 3 ^ (t + 1) := by positivity
    calc X 0 < 3 ^ (t + 1) * X (t + 1) := h1
      _ < 3 ^ (t + 1) * (3 * X (t + 1 + 1)) := Nat.mul_lt_mul_of_pos_left h2 hp
      _ = 3 ^ (t + 1 + 1) * X (t + 1 + 1) := by ring

/-- Lower bound on the shape entries: `j < 3^(t+1) · |S_{t+1}|` for every chain level `t < d`. -/
theorem shape_lower {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (t : ℕ) (ht : t < d) :
    j < 3 ^ (t + 1) * (shapeOf c).getD t 0 := by
  obtain ⟨_, _, h3⟩ := chains_spec hc
  have key := lower_aux (fun k => (j :: shapeOf c).getD k 0) d (fun t ht => (h3 t ht).1) t ht
  simpa using key

theorem shape_anti {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (t : ℕ) (ht : t + 1 < d) :
    (shapeOf c).getD t 0 < 3 * (shapeOf c).getD (t + 1) 0 ∧
      3 * (shapeOf c).getD (t + 1) 0 ≤ 2 * (shapeOf c).getD t 0 := by
  obtain ⟨_, _, h3⟩ := chains_spec hc
  simpa using h3 (t + 1) ht

/-- Every entry of the shape of `c` is the size of a chain set, so it is at least `2` once `2 · 3^d ≤ j`. -/
theorem chain_sets_two {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (hj : 2 * 3 ^ d ≤ j)
    (S : Finset (Fin j)) (hS : S ∈ c) : 2 ≤ S.card := by
  obtain ⟨hlen, _, _⟩ := chains_spec hc
  obtain ⟨i, hi, hiS⟩ := List.getElem_of_mem hS
  have hσ : (shapeOf c).getD i 0 = S.card := by
    rw [List.getD_eq_getElem _ _ (by simp [shapeOf]; omega)]
    simp [shapeOf, hiS]
  have hid : i < d := by omega
  have hlow := shape_lower hc i hid
  have hpow : 3 ^ (i + 1) ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_contra hcon
  have hle : 3 ^ (i + 1) * (shapeOf c).getD i 0 ≤ 3 ^ d * 2 :=
    Nat.mul_le_mul hpow (by omega)
  linarith

theorem blk_ge_eight {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (hj : 8 * 3 ^ d ≤ j)
    (t : ℕ) (ht : t < d) : 8 ≤ blk (shapeOf c) t := by
  obtain ⟨hlen, _, _⟩ := chains_spec hc
  have hlen' : (shapeOf c).length = d := by simpa [shapeOf] using hlen
  unfold blk
  rw [hlen']
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · -- bottom block: `blk σ 0 = n_d`, and `n_d > 8` since `8 · 3^d ≤ j < 3^d n_d`
    have hz : (shapeOf c).getD d 0 = 0 := List.getD_eq_default _ _ (by omega)
    simp only [Nat.sub_zero] at hz ⊢
    rw [hz, Nat.sub_zero]
    have key := shape_lower hc (d - 1) (by omega)
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1] at key
    have : 8 < (shapeOf c).getD (d - 1) 0 := by
      by_contra hcon
      push_neg at hcon
      have := Nat.mul_le_mul_left (3 ^ d) hcon
      linarith
    omega
  · -- inner blocks: `n_{u} - n_{u+1} ≥ n_u / 3` with `n_u > 8 · 3^t ≥ 24`, where `u = d - 1 - t`
    obtain ⟨u, hu⟩ : ∃ u, u = d - 1 - t := ⟨_, rfl⟩
    have hd : d = u + 1 + t := by omega
    have hut : d - t = u + 1 := by omega
    have hut' : d - 1 - t = u := by omega
    rw [hut', hut]
    have hlow := shape_lower hc u (by omega)
    have hanti := shape_anti hc u (by omega)
    have h3t : 3 ≤ 3 ^ t := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) htpos
    have hj' : 8 * (3 ^ (u + 1) * 3 ^ t) ≤ j := by
      rw [← pow_add, ← hd]; exact hj
    have hbig : 8 * 3 ^ t < (shapeOf c).getD u 0 := by
      have h' : 3 ^ (u + 1) * (8 * 3 ^ t) < 3 ^ (u + 1) * (shapeOf c).getD u 0 := by
        linarith
      exact lt_of_mul_lt_mul_left h' (Nat.zero_le _)
    omega

/-- Prefix sums of the blocks telescope to the entries of the shape: `pl (blk σ) t = n_{d-t}`. -/
theorem pl_blk {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (t : ℕ) (ht : t < d) :
    pl (blk (shapeOf c)) t = (shapeOf c).getD (d - 1 - t) 0 := by
  obtain ⟨hlen, _, _⟩ := chains_spec hc
  have hlen' : (shapeOf c).length = d := by simpa [shapeOf] using hlen
  have hmono : ∀ k, k + 1 < d → (shapeOf c).getD (k + 1) 0 ≤ (shapeOf c).getD k 0 := by
    intro k hk
    have := shape_anti hc k hk
    omega
  have hzero : (shapeOf c).getD d 0 = 0 := List.getD_eq_default _ _ (by omega)
  suffices H : ∀ s, s < d → pl (blk (shapeOf c)) s = (shapeOf c).getD (d - 1 - s) 0 from H t ht
  intro t
  induction t with
  | zero =>
    intro _
    show blk (shapeOf c) 0 = _
    unfold blk
    rw [hlen']
    simp only [Nat.sub_zero, hzero]
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hm := hmono (d - 2 - t) (by omega)
    have e1 : d - 2 - t + 1 = d - 1 - t := by omega
    have e2 : d - 1 - (t + 1) = d - 2 - t := by omega
    have e3 : d - (t + 1) = d - 1 - t := by omega
    rw [e1] at hm
    show pl (blk (shapeOf c)) t + blk (shapeOf c) (t + 1) = _
    rw [hprev]
    unfold blk
    rw [hlen', e2, e3]
    omega

/-- Every entry of the shape is at most `j`. -/
theorem shape_le {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (t : ℕ) :
    (shapeOf c).getD t 0 ≤ j := by
  obtain ⟨hlen, hsz, _⟩ := chains_spec hc
  by_cases ht : t < d
  · have htc : t < c.length := by omega
    have hcard := hsz _ (List.getElem_mem htc)
    have hlt : t < (shapeOf c).length := by simp [shapeOf]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    simpa [shapeOf] using hcard
  · rw [List.getD_eq_default _ _ (by simp [shapeOf]; omega)]
    exact Nat.zero_le _

end GwExponent.Algebra
