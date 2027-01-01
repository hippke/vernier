-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxRecursion — Eq. (maxplus) computes the maximum over all δ-tracks (target 1)

**Statement.** For statistics `X g j` (segment `g`, cell `j`), the max-plus recursion
`V_0(j) = X_0(j)`, `V_g(j) = X_g(j) + max_{|i-j| ≤ δ} V_{g-1}(i)` satisfies, for every `N` and cell `j`,
`V_N(j) = max { Σ_{g ≤ N} X_g(t_g) : t a track with |t_{g+1} - t_g| ≤ δ, t_N = j }`
(stated as: every track ending at `j` sums to at most `V_N(j)`, and one attains it). Consequently
`max_j V_N(j) ≥ τ` iff some admissible track has `Σ ≥ τ`.

Source: paper Sect. 3.1 and Sect. 5.3 Eq. (maxplus); the max-plus ladder notes, §7.1.

**Proof plan.**
* `mx_trackSum_le_maxplusV`: induction on `N`.
  - `N = 0`: `trackSum X t = X 0 (t 0)` (`Fin.sum_univ_one`), and `Fin.last 0 = 0`; `maxplusV X δ 0 j = X 0 j` by `rfl`.
  - `N + 1`: let `t' : Fin (N+1) → Fin n := fun g => t g.castSucc`. `IsTrack δ N t'` from `ht g.castSucc`
    (use `Fin.succ_castSucc` / `Fin.castSucc_fin_succ`, i.e. `(g.castSucc).succ = g.succ.castSucc`).
    `trackSum X t = trackSum X t' + X (N+1) (t (Fin.last (N+1)))` by `Fin.sum_univ_castSucc`
    (coercions: `Fin.coe_castSucc`, `Fin.val_last`). The cell `t' (Fin.last N) = t (Fin.last N).castSucc`
    lies in `window δ (t (Fin.last (N+1)))` by `ht (Fin.last N)` (`Fin.succ_last`) and
    `Int.natAbs_sub_comm`/`Int.natAbs_neg`. Conclude with the IH and `Finset.le_sup'`; unfold `maxplusV`
    with `simp only [maxplusV]` or `show`.
* `mx_exists_track_eq_maxplusV`: induction on `N`. Step: `Finset.exists_mem_eq_sup'` gives
  `i ∈ window δ j` with `sup' = V_N(i)`; IH gives a track `t'` ending at `i`; take
  `t := Fin.snoc (α := fun _ => Fin n) t' j` (or `Fin.lastCases j t'`); `Fin.snoc_castSucc`, `Fin.snoc_last`;
  admissibility at the last boundary from `i ∈ window δ j` (`Finset.mem_filter`), at the others from `t'`.
* `mx_exists_ge_iff`: both directions from the two lemmas (`tracks` is `univ.filter`; `Finset.mem_filter`).


-/

noncomputable section

namespace GwPaper.Mx

open Finset

private lemma mxrec_mem_window {δ n : ℕ} (i j : Fin n) (h : Int.natAbs ((j : ℤ) - (i : ℤ)) ≤ δ) :
    i ∈ window δ j := by
  simp only [window, Finset.mem_filter, Finset.mem_univ, true_and]
  rwa [← Int.natAbs_neg, neg_sub]

private lemma mxrec_trackSum_succ {n N : ℕ} (X : ℕ → Fin n → ℝ) (t : Fin (N + 2) → Fin n) :
    trackSum X t = trackSum X (fun g : Fin (N + 1) => t g.castSucc)
      + X (N + 1) (t (Fin.last (N + 1))) := by
  unfold trackSum
  rw [Fin.sum_univ_castSucc]
  simp

private lemma mxrec_isTrack_init {δ N n : ℕ} (t : Fin (N + 2) → Fin n) (ht : IsTrack δ (N + 1) t) :
    IsTrack δ N (fun g : Fin (N + 1) => t g.castSucc) := by
  intro g
  have := ht g.castSucc
  rw [Fin.succ_castSucc] at this
  exact this

/-- Every admissible track ending at `t_N` sums to at most `V_N(t_N)`. -/
theorem mx_trackSum_le_maxplusV {n : ℕ} (X : ℕ → Fin n → ℝ) (δ N : ℕ) (t : Fin (N + 1) → Fin n)
    (ht : IsTrack δ N t) : trackSum X t ≤ maxplusV X δ N (t (Fin.last N)) := by
  induction N with
  | zero =>
    simp [trackSum, maxplusV]
  | succ N ih =>
    rw [mxrec_trackSum_succ]
    have h1 := ih _ (mxrec_isTrack_init t ht)
    have hw : t (Fin.last N).castSucc ∈ window δ (t (Fin.last (N + 1))) := by
      apply mxrec_mem_window
      have := ht (Fin.last N)
      simpa [Fin.succ_last] using this
    have h2 := Finset.le_sup' (maxplusV X δ N) hw
    show _ ≤ X (N + 1) _ + _
    have h3 : trackSum X (fun g : Fin (N + 1) => t g.castSucc) ≤ _ := h1
    linarith

/-- Some admissible track ending at `j` attains `V_N(j)`. -/
theorem mx_exists_track_eq_maxplusV {n : ℕ} (X : ℕ → Fin n → ℝ) (δ N : ℕ) (j : Fin n) :
    ∃ t : Fin (N + 1) → Fin n, IsTrack δ N t ∧ t (Fin.last N) = j ∧
      trackSum X t = maxplusV X δ N j := by
  induction N generalizing j with
  | zero =>
    refine ⟨fun _ => j, fun g => g.elim0, rfl, ?_⟩
    simp [trackSum, maxplusV]
  | succ N ih =>
    obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_sup' (window_nonempty δ j) (maxplusV X δ N)
    obtain ⟨t', ht', hlast, hsum⟩ := ih i
    refine ⟨Fin.snoc (α := fun _ => Fin n) t' j, ?_, by simp, ?_⟩
    · intro g
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        have hmem := hi
        simp only [window, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [hlast, ← Int.natAbs_neg, neg_sub]
        exact hmem
      · have := ht' g'
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact this
    · rw [mxrec_trackSum_succ]
      have e1 : (fun g : Fin (N + 1) => (Fin.snoc (α := fun _ => Fin n) t' j : Fin (N + 2) → Fin n)
          g.castSucc) = t' := by
        funext g; simp
      rw [e1, hsum]
      simp only [Fin.snoc_last, maxplusV]
      rw [hieq]
      ring

/-- `max_j V_N(j) ≥ τ` iff some admissible track sums to at least `τ`. -/
theorem mx_exists_ge_iff {n : ℕ} (X : ℕ → Fin n → ℝ) (δ N : ℕ) (τ : ℝ) :
    (∃ j, τ ≤ maxplusV X δ N j) ↔ ∃ t ∈ tracks δ N n, τ ≤ trackSum X t := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨t, ht, -, hs⟩ := mx_exists_track_eq_maxplusV X δ N j
    exact ⟨t, by simp [tracks, ht], by rw [hs]; exact hj⟩
  · rintro ⟨t, ht, hτ⟩
    have ht' : IsTrack δ N t := by simpa [tracks] using ht
    exact ⟨t (Fin.last N), hτ.trans (mx_trackSum_le_maxplusV X δ N t ht')⟩

end GwPaper.Mx
