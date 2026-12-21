-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# A path-wise hitting lemma for tree-constrained adaptive search (finite model)

Pathwise adaptive hitting bound. 

Nodes `V` (finite), labels `Y` (finite), label configuration `y : V → Y`. Leaves `Lf` (finite); the planted leaf `U`
is uniform on `Lf`. `path u k` is the level-`k` node on the path of leaf `u` (levels `0 .. K-1`). A deterministic
adaptive prober chooses the next node from the list of (node, label) pairs seen so far. It is *tree-constrained* along
paths (`Descends`): a level-`j` path node is probed only at or after the probe of its level-`k` ancestor, `k ≤ j`.

Model assumption `HCIPath` (path-wise H-CI): for every leaf `u` and level `k`, every function of the labels that
ignores the labels of the path nodes of `u` at levels `≥ k` has H1|U=u expectation equal to the H0 expectation
weighted by `Λ k u`, the likelihood ratio of the labels of the path nodes at levels `< k`.

Main result `pathwise_hit`: for thresholds `l k ≥ 0`,
 P1(the level-(K-1) path node of U is probed within C steps)
 ≤ (1/|Lf|) Σ_{k<K} l_k m_k C + P1(l_k < Λ_k(U) for every k < K),
with `m k` a bound on the number of leaves below one level-`k` node.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Pathwise

/-- A deterministic adaptive prober on nodes `V` with labels `Y`. -/
structure Prober (V Y : Type*) where
  next : List (V × Y) → V

variable {V Y Lf : Type*}

/-- Transcript after `k` probes. -/
def history (P : Prober V Y) (y : V → Y) : ℕ → List (V × Y)
  | 0 => []
  | k + 1 => history P y k ++ [(P.next (history P y k), y (P.next (history P y k)))]

/-- Node probed at step `k` (from 0). -/
def cellAt (P : Prober V Y) (y : V → Y) (k : ℕ) : V := P.next (history P y k)

variable [DecidableEq V]

/-- Nodes probed in the first `C` steps. -/
def probed (P : Prober V Y) (y : V → Y) (C : ℕ) : Finset V := (range C).image (cellAt P y)

/-- The path nodes of leaf `u` at levels `k ≤ j < K`. -/
def deep (path : Lf → ℕ → V) (K : ℕ) (u : Lf) (k : ℕ) : Finset V :=
  ((range K).filter (fun j => k ≤ j)).image (path u)

/-- Tree constraint along paths: a level-`j` path node is probed only at or after its level-`k` ancestor. -/
def Descends (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) : Prop :=
  ∀ (y : V → Y) (u : Lf) (k j : ℕ), k ≤ j → j < K → ∀ s, cellAt P y s = path u j →
    ∃ s' ≤ s, cellAt P y s' = path u k

/-! ## The run only depends on the labels of probed nodes -/

lemma history_congr (P : Prober V Y) (y y' : V → Y) (t : ℕ)
    (h : ∀ s < t, y' (cellAt P y s) = y (cellAt P y s)) :
    ∀ s ≤ t, history P y' s = history P y s := by
  intro s hs
  induction s with
  | zero => rfl
  | succ s ih =>
    have ih' := ih (by omega)
    have hc : y' (P.next (history P y s)) = y (P.next (history P y s)) := h s (by omega)
    simp only [history, ih', hc]

lemma mem_deep {path : Lf → ℕ → V} {K : ℕ} {u : Lf} {k : ℕ} {v : V} :
    v ∈ deep path K u k ↔ ∃ j, (j < K ∧ k ≤ j) ∧ path u j = v := by
  simp [deep, mem_image, mem_filter, mem_range]

lemma mem_probed {P : Prober V Y} {y : V → Y} {C : ℕ} {v : V} :
    v ∈ probed P y C ↔ ∃ s < C, cellAt P y s = v := by
  simp [probed, mem_image, mem_range]

/-- Hit events are nested along the path. -/
lemma hit_mono (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hD : Descends P path K)
    (y : V → Y) (u : Lf) (C : ℕ) {k j : ℕ} (hkj : k ≤ j) (hj : j < K)
    (h : path u j ∈ probed P y C) : path u k ∈ probed P y C := by
  rw [mem_probed] at h ⊢
  obtain ⟨s, hs, hsj⟩ := h
  obtain ⟨s', hs', hs'k⟩ := hD y u k j hkj hj s hsj
  exact ⟨s', by omega, hs'k⟩

/-- Virtual-run step: whether the level-`k` path node of `u` is probed does not depend on the labels of the
path nodes of `u` at levels `≥ k`. -/
lemma hit_of_agree (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hD : Descends P path K)
    (y y' : V → Y) (u : Lf) (C k : ℕ) (_hk : k < K)
    (hag : ∀ v ∉ deep path K u k, y' v = y v)
    (h : path u k ∈ probed P y C) : path u k ∈ probed P y' C := by
  classical
  rw [mem_probed] at h ⊢
  have hex : ∃ s, cellAt P y s = path u k := by
    obtain ⟨s, _, hs⟩ := h; exact ⟨s, hs⟩
  obtain ⟨s0, hs0, hmin⟩ : ∃ s0, cellAt P y s0 = path u k ∧ ∀ s, cellAt P y s = path u k → s0 ≤ s :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min' hex hs⟩
  have hs0C : s0 < C := by
    obtain ⟨s, hsC, hs⟩ := h
    have := hmin s hs
    omega
  have hbefore : ∀ s < s0, y' (cellAt P y s) = y (cellAt P y s) := by
    intro s hs
    apply hag
    intro hmem
    obtain ⟨j, ⟨hjK, hkj⟩, hj⟩ := mem_deep.mp hmem
    obtain ⟨s', hs', hs'k⟩ := hD y u k j hkj hjK s hj.symm
    have := hmin s' hs'k
    omega
  have hh := history_congr P y y' s0 hbefore s0 le_rfl
  refine ⟨s0, hs0C, ?_⟩
  unfold cellAt at hs0 ⊢
  rw [hh]
  exact hs0

lemma hit_blind (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hD : Descends P path K)
    (y y' : V → Y) (u : Lf) (C k : ℕ) (hk : k < K)
    (hag : ∀ v ∉ deep path K u k, y' v = y v) :
    path u k ∈ probed P y' C ↔ path u k ∈ probed P y C :=
  ⟨hit_of_agree P path K hD y' y u C k hk (fun v hv => (hag v hv).symm),
   hit_of_agree P path K hD y y' u C k hk hag⟩

/-! ## Laws and the path-wise H-CI hypothesis -/

variable [Fintype V] [Fintype Y] [Fintype Lf]

/-- Path-wise H-CI: a function of the labels that ignores the path labels of `u` at levels `≥ k` has the same
expectation under H1 given `U = u` as under H0 reweighted by `Λ k u` (likelihood ratio of the path labels at
levels `< k`). -/
def HCIPath (L1 : Lf → (V → Y) → ℝ) (L0 : (V → Y) → ℝ) (Λ : ℕ → Lf → (V → Y) → ℝ)
    (path : Lf → ℕ → V) (K : ℕ) : Prop :=
  ∀ u k, k < K → ∀ H : (V → Y) → ℝ, (∀ y y', (∀ v ∉ deep path K u k, y' v = y v) → H y' = H y) →
    ∑ y, L1 u y * H y = ∑ y, L0 y * Λ k u y * H y

/-- `Λ k u` depends only on labels outside the deep path nodes (levels `< k`). -/
def LamBlind (Λ : ℕ → Lf → (V → Y) → ℝ) (path : Lf → ℕ → V) (K : ℕ) : Prop :=
  ∀ u k (y y' : V → Y), k < K → (∀ v ∉ deep path K u k, y' v = y v) → Λ k u y' = Λ k u y

/-- P1(the level-`k` path node of the planted leaf is probed within `C` steps). -/
noncomputable def hitP (P : Prober V Y) (path : Lf → ℕ → V) (L1 : Lf → (V → Y) → ℝ) (C k : ℕ) : ℝ :=
  (Fintype.card Lf : ℝ)⁻¹ * ∑ u, ∑ y, L1 u y * (if path u k ∈ probed P y C then 1 else 0)

/-- P1(the path evidence clears every barrier): `l k < Λ k U` for all `k < K`. -/
noncomputable def barrierP (L1 : Lf → (V → Y) → ℝ) (Λ : ℕ → Lf → (V → Y) → ℝ) (l : ℕ → ℝ) (K : ℕ) : ℝ :=
  (Fintype.card Lf : ℝ)⁻¹ * ∑ u, ∑ y, L1 u y * (if ∀ k < K, l k < Λ k u y then 1 else 0)

/-! ## Counting: at most `m k * C` leaves have a probed level-`k` ancestor -/

lemma count_leaves (path : Lf → ℕ → V) (k : ℕ) (m : ℝ)
    (hm : ∀ v, ((univ.filter (fun u => path u k = v)).card : ℝ) ≤ m) (hm0 : 0 ≤ m)
    (S : Finset V) (C : ℕ) (hS : S.card ≤ C) :
    ∑ u : Lf, (if path u k ∈ S then (1 : ℝ) else 0) ≤ m * C := by
  have h1 : ∀ u : Lf, (if path u k ∈ S then (1 : ℝ) else 0) = ∑ v ∈ S, (if path u k = v then (1 : ℝ) else 0) := by
    intro u
    rw [sum_ite_eq]
  simp only [h1]
  rw [sum_comm]
  calc ∑ v ∈ S, ∑ u : Lf, (if path u k = v then (1 : ℝ) else 0)
      = ∑ v ∈ S, ((univ.filter (fun u => path u k = v)).card : ℝ) := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_boole]
    _ ≤ ∑ v ∈ S, m := sum_le_sum fun v _ => hm v
    _ = S.card * m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hm0
    _ = m * C := by ring

lemma card_probed_le (P : Prober V Y) (y : V → Y) (C : ℕ) : (probed P y C).card ≤ C :=
  card_image_le.trans (by simp)

/-! ## The pointwise union step -/

lemma indicator_split (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hK : 0 < K) (hD : Descends P path K)
    (Λ : ℕ → Lf → (V → Y) → ℝ) (l : ℕ → ℝ) (C : ℕ) (u : Lf) (y : V → Y) :
    (if path u (K - 1) ∈ probed P y C then (1 : ℝ) else 0)
      ≤ ∑ k ∈ range K, (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        + (if ∀ k < K, l k < Λ k u y then 1 else 0) := by
  have hnn : 0 ≤ ∑ k ∈ range K, (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0) :=
    sum_nonneg fun k _ => by split_ifs <;> norm_num
  by_cases hb : ∀ k < K, l k < Λ k u y
  · rw [if_pos hb]
    split_ifs <;> linarith
  · rw [if_neg hb]
    push_neg at hb
    obtain ⟨k, hkK, hk⟩ := hb
    by_cases hh : path u (K - 1) ∈ probed P y C
    · rw [if_pos hh]
      have hhk : path u k ∈ probed P y C := hit_mono P path K hD y u C (by omega) (by omega) hh
      have : (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0) = 1 := if_pos ⟨hhk, hk⟩
      have hle : (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
          ≤ ∑ k ∈ range K, (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0) :=
        single_le_sum (f := fun k => (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0))
          (fun k _ => by split_ifs <;> norm_num) (mem_range.mpr hkK)
      linarith
    · rw [if_neg hh]
      linarith

/-! ## Main theorem -/

/-- **Path-wise hitting lemma.** For a tree-constrained adaptive prober with budget `C`, under path-wise H-CI,
for all thresholds `l k ≥ 0`:
`P1(hit level K-1) ≤ (1/|Lf|) Σ_{k<K} l_k m_k C + P1(l_k < Λ_k(U) for all k < K)`. -/
theorem pathwise_hit (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hK : 0 < K) (hD : Descends P path K)
    (L1 : Lf → (V → Y) → ℝ) (L0 : (V → Y) → ℝ) (Λ : ℕ → Lf → (V → Y) → ℝ)
    (hL1 : ∀ u y, 0 ≤ L1 u y) (hL0 : ∀ y, 0 ≤ L0 y) (hL0sum : ∑ y, L0 y = 1)
    (hΛ : ∀ k u y, 0 ≤ Λ k u y) (hci : HCIPath L1 L0 Λ path K) (hblind : LamBlind Λ path K)
    (l m : ℕ → ℝ) (hl : ∀ k, 0 ≤ l k) (hm0 : ∀ k, 0 ≤ m k)
    (hm : ∀ k v, ((univ.filter (fun u => path u k = v)).card : ℝ) ≤ m k) (C : ℕ) :
    hitP P path L1 C (K - 1)
      ≤ (Fintype.card Lf : ℝ)⁻¹ * ∑ k ∈ range K, l k * m k * C + barrierP L1 Λ l K := by
  -- one level: change of measure, then counting
  have hstep : ∀ k ∈ range K,
      ∑ u, ∑ y, L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        ≤ l k * m k * C := by
    intro k hk
    have hkK : k < K := mem_range.mp hk
    have hcm : ∀ u, ∑ y, L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        = ∑ y, L0 y * Λ k u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0) := by
      intro u
      exact hci u k hkK (fun y => if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        (fun y y' hag => by
          simp only [hit_blind P path K hD y y' u C k hkK hag, hblind u k y y' hkK hag])
    simp only [hcm]
    calc ∑ u, ∑ y, L0 y * Λ k u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        ≤ ∑ u, ∑ y, L0 y * (l k * (if path u k ∈ probed P y C then (1 : ℝ) else 0)) := by
          refine sum_le_sum fun u _ => sum_le_sum fun y _ => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hL0 y)
          by_cases h1 : path u k ∈ probed P y C
          · by_cases h2 : Λ k u y ≤ l k
            · rw [if_pos ⟨h1, h2⟩, if_pos h1]; linarith
            · rw [if_neg (fun h => h2 h.2), if_pos h1]; linarith [hl k]
          · rw [if_neg (fun h => h1 h.1), if_neg h1]; simp
      _ = ∑ y, L0 y * (l k * ∑ u, (if path u k ∈ probed P y C then (1 : ℝ) else 0)) := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [← mul_sum, ← mul_sum]
      _ ≤ ∑ y, L0 y * (l k * (m k * C)) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hL0 y)
          exact mul_le_mul_of_nonneg_left
            (count_leaves path k (m k) (hm k) (hm0 k) (probed P y C) C (card_probed_le P y C)) (hl k)
      _ = l k * m k * C := by
          rw [← sum_mul, hL0sum, one_mul]; ring
  -- union over levels, pointwise
  have hsplit : ∑ u, ∑ y, L1 u y * (if path u (K - 1) ∈ probed P y C then (1 : ℝ) else 0)
      ≤ ∑ k ∈ range K, ∑ u, ∑ y, L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        + ∑ u, ∑ y, L1 u y * (if ∀ k < K, l k < Λ k u y then 1 else 0) := by
    calc ∑ u, ∑ y, L1 u y * (if path u (K - 1) ∈ probed P y C then (1 : ℝ) else 0)
        ≤ ∑ u, ∑ y, L1 u y * (∑ k ∈ range K, (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
            + (if ∀ k < K, l k < Λ k u y then 1 else 0)) :=
          sum_le_sum fun u _ => sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (indicator_split P path K hK hD Λ l C u y) (hL1 u y)
      _ = _ := by
          have hex : ∀ F : Lf → (V → Y) → ℕ → ℝ,
              ∑ u, ∑ y, ∑ k ∈ range K, F u y k = ∑ k ∈ range K, ∑ u, ∑ y, F u y k := by
            intro F
            calc ∑ u, ∑ y, ∑ k ∈ range K, F u y k = ∑ u, ∑ k ∈ range K, ∑ y, F u y k :=
                  sum_congr rfl fun u _ => sum_comm
              _ = ∑ k ∈ range K, ∑ u, ∑ y, F u y k := sum_comm
          simp only [mul_add, sum_add_distrib, mul_sum]
          congr 1
          exact hex (fun u y k => L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0))
  have hN : 0 ≤ (Fintype.card Lf : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  unfold hitP barrierP
  calc (Fintype.card Lf : ℝ)⁻¹ * ∑ u, ∑ y, L1 u y * (if path u (K - 1) ∈ probed P y C then (1 : ℝ) else 0)
      ≤ (Fintype.card Lf : ℝ)⁻¹ * (∑ k ∈ range K, ∑ u, ∑ y,
            L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
          + ∑ u, ∑ y, L1 u y * (if ∀ k < K, l k < Λ k u y then 1 else 0)) :=
        mul_le_mul_of_nonneg_left hsplit hN
    _ ≤ (Fintype.card Lf : ℝ)⁻¹ * (∑ k ∈ range K, l k * m k * C
          + ∑ u, ∑ y, L1 u y * (if ∀ k < K, l k < Λ k u y then 1 else 0)) := by
        refine mul_le_mul_of_nonneg_left ?_ hN
        linarith [sum_le_sum hstep]
    _ = _ := by ring

/-! ## Sharper form: levels are disjoint, so the per-level probe counts add up to at most `C` -/

/-- The level-`k` nodes. -/
def lev (path : Lf → ℕ → V) (k : ℕ) : Finset V := univ.image (fun u => path u k)

/-- Number of level-`k` nodes probed within `C` steps. -/
def cnt (P : Prober V Y) (path : Lf → ℕ → V) (y : V → Y) (C k : ℕ) : ℕ := (probed P y C ∩ lev path k).card

lemma count_leaves' (path : Lf → ℕ → V) (k : ℕ) (m : ℝ)
    (hm : ∀ v, ((univ.filter (fun u => path u k = v)).card : ℝ) ≤ m) (S : Finset V) :
    ∑ u : Lf, (if path u k ∈ S then (1 : ℝ) else 0) ≤ m * S.card := by
  have h1 : ∀ u : Lf, (if path u k ∈ S then (1 : ℝ) else 0) = ∑ v ∈ S, (if path u k = v then (1 : ℝ) else 0) := by
    intro u
    rw [sum_ite_eq]
  simp only [h1]
  rw [sum_comm]
  calc ∑ v ∈ S, ∑ u : Lf, (if path u k = v then (1 : ℝ) else 0)
      = ∑ v ∈ S, ((univ.filter (fun u => path u k = v)).card : ℝ) := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_boole]
    _ ≤ ∑ v ∈ S, m := sum_le_sum fun v _ => hm v
    _ = m * S.card := by rw [sum_const, nsmul_eq_mul]; ring

lemma sum_cnt_le (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ)
    (hdisj : ∀ k j u u', k ≠ j → path u k ≠ path u' j) (y : V → Y) (C : ℕ) :
    ∑ k ∈ range K, (cnt P path y C k : ℝ) ≤ C := by
  have hpd : (↑(range K) : Set ℕ).PairwiseDisjoint (fun k => probed P y C ∩ lev path k) := by
    intro k _ j _ hkj
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [lev, mem_inter, mem_image, mem_univ, true_and] at hv hv'
    obtain ⟨u, hu⟩ := hv.2
    obtain ⟨u', hu'⟩ := hv'.2
    exact hdisj k j u u' hkj (hu.trans hu'.symm)
  have hcard : ((range K).biUnion (fun k => probed P y C ∩ lev path k)).card
      = ∑ k ∈ range K, (probed P y C ∩ lev path k).card := card_biUnion hpd
  have hsub : (range K).biUnion (fun k => probed P y C ∩ lev path k) ⊆ probed P y C := by
    intro v hv
    simp only [mem_biUnion, mem_inter] at hv
    obtain ⟨_, _, hv, _⟩ := hv
    exact hv
  have h1 : ∑ k ∈ range K, cnt P path y C k ≤ C := by
    unfold cnt
    rw [← hcard]
    exact (card_le_card hsub).trans (card_probed_le P y C)
  exact_mod_cast h1

/-- **Path-wise hitting lemma, per-level form.**
`P1(hit level K-1) ≤ (1/|Lf|) E0[Σ_{k<K} l_k m_k c_k] + P1(barrier)`, `c_k` the number of probed level-`k` nodes. -/
theorem pathwise_hit_levels (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hK : 0 < K)
    (hD : Descends P path K)
    (L1 : Lf → (V → Y) → ℝ) (L0 : (V → Y) → ℝ) (Λ : ℕ → Lf → (V → Y) → ℝ)
    (hL1 : ∀ u y, 0 ≤ L1 u y) (hL0 : ∀ y, 0 ≤ L0 y)
    (hci : HCIPath L1 L0 Λ path K) (hblind : LamBlind Λ path K)
    (l m : ℕ → ℝ) (hl : ∀ k, 0 ≤ l k)
    (hm : ∀ k v, ((univ.filter (fun u => path u k = v)).card : ℝ) ≤ m k) (C : ℕ) :
    hitP P path L1 C (K - 1)
      ≤ (Fintype.card Lf : ℝ)⁻¹ * ∑ y, L0 y * ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ)
        + barrierP L1 Λ l K := by
  have hstep : ∀ k ∈ range K,
      ∑ u, ∑ y, L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        ≤ ∑ y, L0 y * (l k * m k * (cnt P path y C k : ℝ)) := by
    intro k hk
    have hkK : k < K := mem_range.mp hk
    have hcm : ∀ u, ∑ y, L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        = ∑ y, L0 y * Λ k u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0) := by
      intro u
      exact hci u k hkK (fun y => if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        (fun y y' hag => by
          simp only [hit_blind P path K hD y y' u C k hkK hag, hblind u k y y' hkK hag])
    simp only [hcm]
    calc ∑ u, ∑ y, L0 y * Λ k u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        ≤ ∑ u, ∑ y, L0 y * (l k * (if path u k ∈ probed P y C ∩ lev path k then (1 : ℝ) else 0)) := by
          refine sum_le_sum fun u _ => sum_le_sum fun y _ => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hL0 y)
          have hlev : path u k ∈ lev path k := mem_image.mpr ⟨u, mem_univ _, rfl⟩
          by_cases h1 : path u k ∈ probed P y C
          · have h1' : path u k ∈ probed P y C ∩ lev path k := mem_inter.mpr ⟨h1, hlev⟩
            by_cases h2 : Λ k u y ≤ l k
            · rw [if_pos ⟨h1, h2⟩, if_pos h1']; linarith
            · rw [if_neg (fun h => h2 h.2), if_pos h1']; linarith [hl k]
          · have h1' : path u k ∉ probed P y C ∩ lev path k := fun h => h1 (mem_inter.mp h).1
            rw [if_neg (fun h => h1 h.1), if_neg h1']; simp
      _ = ∑ y, L0 y * (l k * ∑ u, (if path u k ∈ probed P y C ∩ lev path k then (1 : ℝ) else 0)) := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [← mul_sum, ← mul_sum]
      _ ≤ ∑ y, L0 y * (l k * (m k * (cnt P path y C k : ℝ))) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hL0 y)
          exact mul_le_mul_of_nonneg_left (count_leaves' path k (m k) (hm k) _) (hl k)
      _ = ∑ y, L0 y * (l k * m k * (cnt P path y C k : ℝ)) := by
          refine sum_congr rfl fun y _ => ?_
          ring
  have hsplit : ∑ u, ∑ y, L1 u y * (if path u (K - 1) ∈ probed P y C then (1 : ℝ) else 0)
      ≤ ∑ k ∈ range K, ∑ u, ∑ y, L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
        + ∑ u, ∑ y, L1 u y * (if ∀ k < K, l k < Λ k u y then 1 else 0) := by
    calc ∑ u, ∑ y, L1 u y * (if path u (K - 1) ∈ probed P y C then (1 : ℝ) else 0)
        ≤ ∑ u, ∑ y, L1 u y * (∑ k ∈ range K, (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
            + (if ∀ k < K, l k < Λ k u y then 1 else 0)) :=
          sum_le_sum fun u _ => sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (indicator_split P path K hK hD Λ l C u y) (hL1 u y)
      _ = _ := by
          have hex : ∀ F : Lf → (V → Y) → ℕ → ℝ,
              ∑ u, ∑ y, ∑ k ∈ range K, F u y k = ∑ k ∈ range K, ∑ u, ∑ y, F u y k := by
            intro F
            calc ∑ u, ∑ y, ∑ k ∈ range K, F u y k = ∑ u, ∑ k ∈ range K, ∑ y, F u y k :=
                  sum_congr rfl fun u _ => sum_comm
              _ = ∑ k ∈ range K, ∑ u, ∑ y, F u y k := sum_comm
          simp only [mul_add, sum_add_distrib, mul_sum]
          congr 1
          exact hex (fun u y k => L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0))
  have hN : 0 ≤ (Fintype.card Lf : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hE : ∑ k ∈ range K, ∑ y, L0 y * (l k * m k * (cnt P path y C k : ℝ))
      = ∑ y, L0 y * ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
  unfold hitP barrierP
  calc (Fintype.card Lf : ℝ)⁻¹ * ∑ u, ∑ y, L1 u y * (if path u (K - 1) ∈ probed P y C then (1 : ℝ) else 0)
      ≤ (Fintype.card Lf : ℝ)⁻¹ * (∑ k ∈ range K, ∑ u, ∑ y,
            L1 u y * (if path u k ∈ probed P y C ∧ Λ k u y ≤ l k then (1 : ℝ) else 0)
          + ∑ u, ∑ y, L1 u y * (if ∀ k < K, l k < Λ k u y then 1 else 0)) :=
        mul_le_mul_of_nonneg_left hsplit hN
    _ ≤ (Fintype.card Lf : ℝ)⁻¹ * (∑ y, L0 y * ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ)
          + ∑ u, ∑ y, L1 u y * (if ∀ k < K, l k < Λ k u y then 1 else 0)) := by
        refine mul_le_mul_of_nonneg_left ?_ hN
        rw [← hE]
        linarith [sum_le_sum hstep]
    _ = _ := by ring

/-- **Path-wise hitting lemma, `x` form** (the form used numerically). If the levels are disjoint and
`l_k m_k ≤ x |Lf| / C` for every level (for a regular tree, `m_k = |Lf| / N_k`, i.e. `l_k = x N_k / C`), then
`P1(hit level K-1) ≤ x + P1(l_k < Λ_k(U) for all k < K)`. -/
theorem pathwise_hit_x (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hK : 0 < K)
    (hD : Descends P path K) (hdisj : ∀ k j u u', k ≠ j → path u k ≠ path u' j)
    (L1 : Lf → (V → Y) → ℝ) (L0 : (V → Y) → ℝ) (Λ : ℕ → Lf → (V → Y) → ℝ)
    (hL1 : ∀ u y, 0 ≤ L1 u y) (hL0 : ∀ y, 0 ≤ L0 y) (hL0sum : ∑ y, L0 y = 1)
    (hci : HCIPath L1 L0 Λ path K) (hblind : LamBlind Λ path K)
    (l m : ℕ → ℝ) (hl : ∀ k, 0 ≤ l k)
    (hm : ∀ k v, ((univ.filter (fun u => path u k = v)).card : ℝ) ≤ m k)
    (C : ℕ) (hC : 0 < C) (hLf : 0 < Fintype.card Lf) (x : ℝ) (hx : 0 ≤ x)
    (hlx : ∀ k < K, l k * m k ≤ x * Fintype.card Lf / C) :
    hitP P path L1 C (K - 1) ≤ x + barrierP L1 Λ l K := by
  have h := pathwise_hit_levels P path K hK hD L1 L0 Λ hL1 hL0 hci hblind l m hl hm C
  have hNpos : (0 : ℝ) < Fintype.card Lf := by exact_mod_cast hLf
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hinner : ∀ y, ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ)
      ≤ x * Fintype.card Lf / C * C := by
    intro y
    calc ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ)
        ≤ ∑ k ∈ range K, x * Fintype.card Lf / C * (cnt P path y C k : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (hlx k (mem_range.mp hk)) (Nat.cast_nonneg _)
      _ = x * Fintype.card Lf / C * ∑ k ∈ range K, (cnt P path y C k : ℝ) := by rw [mul_sum]
      _ ≤ x * Fintype.card Lf / C * C := by
          refine mul_le_mul_of_nonneg_left (sum_cnt_le P path K hdisj y C) ?_
          positivity
  have hE : ∑ y, L0 y * ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ) ≤ x * Fintype.card Lf := by
    calc ∑ y, L0 y * ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ)
        ≤ ∑ y, L0 y * (x * Fintype.card Lf / C * C) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hinner y) (hL0 y)
      _ = x * Fintype.card Lf := by
          rw [← sum_mul, hL0sum, one_mul]
          field_simp
  have : (Fintype.card Lf : ℝ)⁻¹ * ∑ y, L0 y * ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ) ≤ x := by
    calc (Fintype.card Lf : ℝ)⁻¹ * ∑ y, L0 y * ∑ k ∈ range K, l k * m k * (cnt P path y C k : ℝ)
        ≤ (Fintype.card Lf : ℝ)⁻¹ * (x * Fintype.card Lf) :=
          mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hNpos.le)
      _ = x := by field_simp
  linarith

/-! ## The independent-label (product) model satisfies path-wise H-CI -/

section Product

variable [DecidableEq Y]

/-- Path nodes of leaf `u` (levels `< K`). -/
def pathSet (path : Lf → ℕ → V) (K : ℕ) (u : Lf) : Finset V := (range K).image (path u)

/-- Path nodes of leaf `u` at levels `< k`. -/
def low (path : Lf → ℕ → V) (K : ℕ) (u : Lf) (k : ℕ) : Finset V :=
  ((range K).filter (fun j => j < k)).image (path u)

/-- H1 law given `U = u`: independent labels, `Q1 v` on the path nodes of `u`, `Q0 v` elsewhere. -/
noncomputable def L1prod (Q0 Q1 : V → Y → ℝ) (path : Lf → ℕ → V) (K : ℕ) (u : Lf) (y : V → Y) : ℝ :=
  (∏ v ∈ pathSet path K u, Q1 v (y v)) * ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y v)

/-- H0 law: independent labels `Q0 v`. -/
noncomputable def L0prod (Q0 : V → Y → ℝ) (y : V → Y) : ℝ := ∏ v, Q0 v (y v)

/-- Likelihood ratio of the path labels at levels `< k`. -/
noncomputable def Λprod (Q0 Q1 : V → Y → ℝ) (path : Lf → ℕ → V) (K : ℕ) (k : ℕ) (u : Lf) (y : V → Y) : ℝ :=
  ∏ v ∈ low path K u k, Q1 v (y v) / Q0 v (y v)

lemma swap1 (w : V) (p q : Y → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (T : (V → Y) → ℝ) (hT : ∀ y z, T (Function.update y w z) = T y) :
    ∑ y, p (y w) * T y = ∑ y, q (y w) * T y := by
  let e : (V → Y) × Y → (V → Y) × Y := fun x => (Function.update x.1 w x.2, x.1 w)
  have he : Function.Involutive e := by
    intro x
    simp [e, Function.update_idem, Function.update_eq_self]
  let F : (V → Y) × Y → ℝ := fun x => q (x.1 w) * p x.2 * T x.1
  have hsum := Equiv.sum_comp (Function.Involutive.toPerm e he) F
  have lhs : ∑ x, F (e x) = ∑ y, p (y w) * T y := by
    rw [Fintype.sum_prod_type]
    simp only [F, e, Function.Involutive.coe_toPerm, Function.update_self, hT]
    calc ∑ y, ∑ z, q z * p (y w) * T y = ∑ y, (∑ z, q z) * (p (y w) * T y) := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]; refine sum_congr rfl fun z _ => ?_; ring
      _ = _ := by simp [hq]
  have rhs : ∑ x, F x = ∑ y, q (y w) * T y := by
    rw [Fintype.sum_prod_type]
    simp only [F]
    calc ∑ y, ∑ z, q (y w) * p z * T y = ∑ y, (∑ z, p z) * (q (y w) * T y) := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]; refine sum_congr rfl fun z _ => ?_; ring
      _ = _ := by simp [hp]
  simp only [Function.Involutive.coe_toPerm] at hsum
  rw [← lhs, ← rhs, hsum]

/-- Change of measure on a set of coordinates: for `G` blind to the coordinates in `D`, the labels in `D` may be
redrawn from `Q0` instead of `Q1`. -/
lemma swap_set (Q0 Q1 : V → Y → ℝ) (hQ0 : ∀ v, ∑ a, Q0 v a = 1) (hQ1 : ∀ v, ∑ a, Q1 v a = 1) :
    ∀ (D : Finset V) (G : (V → Y) → ℝ), (∀ y y', (∀ v ∉ D, y' v = y v) → G y' = G y) →
      ∑ y, (∏ v ∈ D, Q1 v (y v)) * G y = ∑ y, (∏ v ∈ D, Q0 v (y v)) * G y := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro G _; simp
  | insert w D hw ih =>
    intro G hG
    have hG' : ∀ y y', (∀ v ∉ D, y' v = y v) → G y' = G y :=
      fun y y' h => hG y y' (fun v hv => h v (fun hvD => hv (mem_insert_of_mem hvD)))
    simp only [prod_insert hw]
    calc ∑ y, Q1 w (y w) * (∏ v ∈ D, Q1 v (y v)) * G y
        = ∑ y, (∏ v ∈ D, Q1 v (y v)) * (Q1 w (y w) * G y) := sum_congr rfl fun y _ => by ring
      _ = ∑ y, (∏ v ∈ D, Q0 v (y v)) * (Q1 w (y w) * G y) :=
          ih (fun y => Q1 w (y w) * G y) (fun y y' h => by simp only [h w hw, hG' y y' h])
      _ = ∑ y, Q1 w (y w) * ((∏ v ∈ D, Q0 v (y v)) * G y) := sum_congr rfl fun y _ => by ring
      _ = ∑ y, Q0 w (y w) * ((∏ v ∈ D, Q0 v (y v)) * G y) := by
          refine swap1 w (Q1 w) (Q0 w) (hQ1 w) (hQ0 w) _ (fun y z => ?_)
          have hp : ∏ v ∈ D, Q0 v (Function.update y w z v) = ∏ v ∈ D, Q0 v (y v) :=
            prod_congr rfl fun v hv => by
              rw [Function.update_of_ne (by rintro rfl; exact hw hv)]
          have hg : G (Function.update y w z) = G y := hG y _ (fun v hv => by
            rw [Function.update_of_ne (by rintro rfl; exact hv (mem_insert_self _ _))])
          rw [hp, hg]
      _ = _ := sum_congr rfl fun y _ => by ring

lemma pathSet_eq (path : Lf → ℕ → V) (K : ℕ) (u : Lf) (k : ℕ) :
    pathSet path K u = low path K u k ∪ deep path K u k := by
  ext v
  simp only [pathSet, low, deep, mem_union, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hjk : j < k
    · exact Or.inl ⟨j, ⟨hj, hjk⟩, rfl⟩
    · exact Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩
  · rintro (⟨j, ⟨hj, _⟩, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩) <;> exact ⟨j, hj, rfl⟩

lemma disjoint_low_deep (path : Lf → ℕ → V) (K : ℕ) (hdisj : ∀ k j u u', k ≠ j → path u k ≠ path u' j)
    (u : Lf) (k : ℕ) : Disjoint (low path K u k) (deep path K u k) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [low, deep, mem_image, mem_filter, mem_range] at hv hv'
  obtain ⟨j, ⟨_, hjk⟩, hj⟩ := hv
  obtain ⟨j', ⟨_, hkj'⟩, hj'⟩ := hv'
  exact hdisj j j' u u (by omega) (hj.trans hj'.symm)

/-- The product model satisfies the path-wise H-CI hypothesis. -/
theorem hciPath_prod (Q0 Q1 : V → Y → ℝ) (path : Lf → ℕ → V) (K : ℕ)
    (hdisj : ∀ k j u u', k ≠ j → path u k ≠ path u' j)
    (hQ0pos : ∀ v a, 0 < Q0 v a) (hQ0 : ∀ v, ∑ a, Q0 v a = 1) (hQ1 : ∀ v, ∑ a, Q1 v a = 1) :
    HCIPath (L1prod Q0 Q1 path K) (L0prod Q0) (Λprod Q0 Q1 path K) path K := by
  intro u k _ H hH
  have hdj := disjoint_low_deep path K hdisj u k
  have hps := pathSet_eq path K u k
  have h1 : ∀ y, L1prod Q0 Q1 path K u y = (∏ v ∈ deep path K u k, Q1 v (y v)) *
      ((∏ v ∈ low path K u k, Q1 v (y v)) * ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y v)) := by
    intro y
    unfold L1prod
    rw [hps, prod_union hdj]
    ring
  have h0 : ∀ y, L0prod Q0 y * Λprod Q0 Q1 path K k u y = (∏ v ∈ deep path K u k, Q0 v (y v)) *
      ((∏ v ∈ low path K u k, Q1 v (y v)) * ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y v)) := by
    intro y
    unfold L0prod Λprod
    have hc : (∏ v ∈ low path K u k, Q0 v (y v)) * ∏ v ∈ low path K u k, Q1 v (y v) / Q0 v (y v)
        = ∏ v ∈ low path K u k, Q1 v (y v) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun v _ => ?_
      field_simp [(hQ0pos v (y v)).ne']
    rw [← prod_mul_prod_compl (pathSet path K u), hps, prod_union hdj, ← hc]
    ring
  have hblindR : ∀ y y' : V → Y, (∀ v ∉ deep path K u k, y' v = y v) →
      ((∏ v ∈ low path K u k, Q1 v (y' v)) * ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y' v)) * H y'
        = ((∏ v ∈ low path K u k, Q1 v (y v)) * ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y v)) * H y := by
    intro y y' h
    have e1 : ∏ v ∈ low path K u k, Q1 v (y' v) = ∏ v ∈ low path K u k, Q1 v (y v) :=
      prod_congr rfl fun v hv => by rw [h v (Finset.disjoint_left.mp hdj hv)]
    have e2 : ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y' v) = ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y v) :=
      prod_congr rfl fun v hv => by
        refine congrArg _ (h v ?_)
        intro hvd
        rw [mem_compl, hps] at hv
        exact hv (mem_union_right _ hvd)
    rw [e1, e2, hH y y' h]
  calc ∑ y, L1prod Q0 Q1 path K u y * H y
      = ∑ y, (∏ v ∈ deep path K u k, Q1 v (y v)) *
          (((∏ v ∈ low path K u k, Q1 v (y v)) * ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y v)) * H y) :=
        sum_congr rfl fun y _ => by rw [h1]; ring
    _ = ∑ y, (∏ v ∈ deep path K u k, Q0 v (y v)) *
          (((∏ v ∈ low path K u k, Q1 v (y v)) * ∏ v ∈ (pathSet path K u)ᶜ, Q0 v (y v)) * H y) :=
        swap_set Q0 Q1 hQ0 hQ1 (deep path K u k) _ hblindR
    _ = ∑ y, L0prod Q0 y * Λprod Q0 Q1 path K k u y * H y :=
        sum_congr rfl fun y _ => by rw [h0]; ring

theorem lamBlind_prod (Q0 Q1 : V → Y → ℝ) (path : Lf → ℕ → V) (K : ℕ)
    (hdisj : ∀ k j u u', k ≠ j → path u k ≠ path u' j) :
    LamBlind (Λprod Q0 Q1 path K) path K := by
  intro u k y y' _ h
  unfold Λprod
  refine prod_congr rfl fun v hv => ?_
  rw [h v (Finset.disjoint_left.mp (disjoint_low_deep path K hdisj u k) hv)]

/-- **Path-wise hitting lemma for the product model** (no H-CI hypothesis left): independent labels, `Q1 v` on the
planted path, `Q0 v` elsewhere, a tree-constrained prober with budget `C`, thresholds `l_k` with
`l_k m_k ≤ x |Lf| / C`. Then `P1(hit level K-1) ≤ x + P1(l_k < Λ_k(U) for all k < K)`. -/
theorem pathwise_hit_prod (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hK : 0 < K)
    (hD : Descends P path K) (hdisj : ∀ k j u u', k ≠ j → path u k ≠ path u' j)
    (Q0 Q1 : V → Y → ℝ) (hQ0pos : ∀ v a, 0 < Q0 v a) (hQ0 : ∀ v, ∑ a, Q0 v a = 1)
    (hQ1nn : ∀ v a, 0 ≤ Q1 v a) (hQ1 : ∀ v, ∑ a, Q1 v a = 1)
    (l m : ℕ → ℝ) (hl : ∀ k, 0 ≤ l k)
    (hm : ∀ k v, ((univ.filter (fun u => path u k = v)).card : ℝ) ≤ m k)
    (C : ℕ) (hC : 0 < C) (hLf : 0 < Fintype.card Lf) (x : ℝ) (hx : 0 ≤ x)
    (hlx : ∀ k < K, l k * m k ≤ x * Fintype.card Lf / C) :
    hitP P path (L1prod Q0 Q1 path K) C (K - 1) ≤ x + barrierP (L1prod Q0 Q1 path K) (Λprod Q0 Q1 path K) l K := by
  have hL0sum : ∑ y, L0prod Q0 y = 1 := by
    unfold L0prod
    rw [← Fintype.prod_sum (fun v a => Q0 v a)]
    simp [hQ0]
  refine pathwise_hit_x P path K hK hD hdisj _ (L0prod Q0) _ (fun u y => ?_) (fun y => ?_) hL0sum
    (hciPath_prod Q0 Q1 path K hdisj hQ0pos hQ0 hQ1) (lamBlind_prod Q0 Q1 path K hdisj) l m hl hm C hC hLf x hx hlx
  · unfold L1prod
    exact mul_nonneg (prod_nonneg fun v _ => hQ1nn v _) (prod_nonneg fun v _ => (hQ0pos v _).le)
  · exact prod_nonneg fun v _ => (hQ0pos v _).le

end Product

/-! ## End condition: a test on the transcript gains at most TV(levels < k) + P1(hit level k) -/

section Test

/-- E1[ψ(transcript after C probes)]. -/
noncomputable def E1psi (P : Prober V Y) (L1 : Lf → (V → Y) → ℝ) (C : ℕ) (ψ : List (V × Y) → ℝ) : ℝ :=
  (Fintype.card Lf : ℝ)⁻¹ * ∑ u, ∑ y, L1 u y * ψ (history P y C)

/-- E0[ψ(transcript after C probes)]. -/
noncomputable def E0psi (P : Prober V Y) (L0 : (V → Y) → ℝ) (C : ℕ) (ψ : List (V × Y) → ℝ) : ℝ :=
  ∑ y, L0 y * ψ (history P y C)

/-- `E0[(M_k - 1)^+]`, `M_k = (1/|Lf|) Σ_u Λ_k(u)`: the total variation between H0 and H1 for the information of
all nodes on all paths at levels `< k` (free information in the sense of Lemma H). -/
noncomputable def tvLow (L0 : (V → Y) → ℝ) (Λ : ℕ → Lf → (V → Y) → ℝ) (k : ℕ) : ℝ :=
  ∑ y, L0 y * max ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y - 1) 0

lemma history_blind (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hD : Descends P path K)
    (y y' : V → Y) (u : Lf) (C k : ℕ) (hag : ∀ v ∉ deep path K u k, y' v = y v)
    (hnot : path u k ∉ probed P y C) : history P y' C = history P y C := by
  refine history_congr P y y' C (fun s hs => hag _ (fun hmem => hnot ?_)) C le_rfl
  obtain ⟨j, ⟨hjK, hkj⟩, hj⟩ := mem_deep.mp hmem
  obtain ⟨s', hs', hs'k⟩ := hD y u k j hkj hjK s hj.symm
  exact mem_probed.mpr ⟨s', by omega, hs'k⟩

/-- **Test bound.** For a tree-constrained prober and any test `ψ` with values in `[0,1]` of the transcript,
`E1 ψ − E0 ψ ≤ tvLow k + P1(the level-k path node of U is probed)`, for every level `k < K`. -/
theorem test_advantage_path (P : Prober V Y) (path : Lf → ℕ → V) (K : ℕ) (hD : Descends P path K)
    (L1 : Lf → (V → Y) → ℝ) (L0 : (V → Y) → ℝ) (Λ : ℕ → Lf → (V → Y) → ℝ)
    (hL1 : ∀ u y, 0 ≤ L1 u y) (hL0 : ∀ y, 0 ≤ L0 y) (hΛ : ∀ k u y, 0 ≤ Λ k u y)
    (hci : HCIPath L1 L0 Λ path K) (C k : ℕ) (hk : k < K)
    (ψ : List (V × Y) → ℝ) (hψ0 : ∀ h, 0 ≤ ψ h) (hψ1 : ∀ h, ψ h ≤ 1) :
    E1psi P L1 C ψ - E0psi P L0 C ψ ≤ tvLow L0 Λ k + hitP P path L1 C k := by
  have hN : 0 ≤ (Fintype.card Lf : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  -- split ψ by the hit event, change measure on the no-hit part
  have hu : ∀ u, ∑ y, L1 u y * ψ (history P y C)
      ≤ ∑ y, L1 u y * (if path u k ∈ probed P y C then (1 : ℝ) else 0)
        + ∑ y, L0 y * Λ k u y * ψ (history P y C) := by
    intro u
    have hcm : ∑ y, L1 u y * (ψ (history P y C) * (if path u k ∈ probed P y C then (0 : ℝ) else 1))
        = ∑ y, L0 y * Λ k u y * (ψ (history P y C) * (if path u k ∈ probed P y C then (0 : ℝ) else 1)) :=
      hci u k hk (fun y => ψ (history P y C) * (if path u k ∈ probed P y C then (0 : ℝ) else 1))
        (fun y y' hag => by
          by_cases hp : path u k ∈ probed P y C
          · have hp' : path u k ∈ probed P y' C := (hit_blind P path K hD y y' u C k hk hag).mpr hp
            simp only [if_pos hp, if_pos hp', mul_zero]
          · have hp' : path u k ∉ probed P y' C := fun h => hp ((hit_blind P path K hD y y' u C k hk hag).mp h)
            simp only [if_neg hp, if_neg hp', history_blind P path K hD y y' u C k hag hp])
    calc ∑ y, L1 u y * ψ (history P y C)
        = ∑ y, L1 u y * (ψ (history P y C) * (if path u k ∈ probed P y C then (1 : ℝ) else 0))
          + ∑ y, L1 u y * (ψ (history P y C) * (if path u k ∈ probed P y C then (0 : ℝ) else 1)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ y, L1 u y * (if path u k ∈ probed P y C then (1 : ℝ) else 0)
          + ∑ y, L0 y * Λ k u y * ψ (history P y C) := by
          rw [hcm]
          gcongr with y _ y _
          · exact hL1 u y
          · split_ifs
            · linarith [hψ1 (history P y C)]
            · norm_num
          · exact mul_nonneg (hL0 y) (hΛ k u y)
          · split_ifs
            · linarith [hψ0 (history P y C)]
            · linarith
  have hsum := sum_le_sum fun u (_ : u ∈ (univ : Finset Lf)) => hu u
  rw [sum_add_distrib] at hsum
  unfold E1psi E0psi tvLow hitP
  have hM : (Fintype.card Lf : ℝ)⁻¹ * ∑ u, ∑ y, L0 y * Λ k u y * ψ (history P y C)
      = ∑ y, L0 y * ψ (history P y C) * ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    ring
  have hTV : ∑ y, L0 y * ψ (history P y C) * ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y)
      - ∑ y, L0 y * ψ (history P y C)
      ≤ ∑ y, L0 y * max ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y - 1) 0 := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun y _ => ?_
    have h1 := hψ0 (history P y C)
    have h2 := hψ1 (history P y C)
    have h3 := hL0 y
    have hmx := le_max_left ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y - 1) 0
    have hmx0 := le_max_right ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y - 1) 0
    have e : L0 y * ψ (history P y C) * ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y) - L0 y * ψ (history P y C)
        = L0 y * (ψ (history P y C) * ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y - 1)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ h3
    calc ψ (history P y C) * ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y - 1)
        ≤ ψ (history P y C) * max ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y - 1) 0 :=
          mul_le_mul_of_nonneg_left hmx h1
      _ ≤ 1 * max ((Fintype.card Lf : ℝ)⁻¹ * ∑ u, Λ k u y - 1) 0 :=
          mul_le_mul_of_nonneg_right h2 (le_trans (le_refl _) hmx0)
      _ = _ := one_mul _
  have hscaled := mul_le_mul_of_nonneg_left hsum hN
  rw [mul_add] at hscaled
  linarith [hM, hTV, hscaled]

end Test

end Pathwise
