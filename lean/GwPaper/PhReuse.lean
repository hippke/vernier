-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhSpacing
import GwPaper.PhCone

/-!
# Ph: with processor reuse, `W` operations need `W ≤ (4cT/a + 3)³ (T/τ + 1)`, i.e. time `≳ W^{1/4}`

Statements:
* `reuse_floor`: in the model `ReuseRun` (bounded-size processors at separated sites, at most one operation per `τ` on
  each processor, every operation inside the past light cone of the result), `W ≤ (4 c T / a + 3)^3 (T/τ + 1)`.
  For large `W` this forces `T ≳ (W τ a³ / (64 c³))^{1/4}`.
* `reuse_run_exists`: the model is satisfiable (one processor, one operation at time 0, `T = 0`).

Meaning for the paper: the third-power law `T ∝ W^{1/3}` of `dag_lower` needs one site per node. If processors are
reused, the light-cone bound alone only gives `T ∝ W^{1/4}` (work `D^{10.6}` -> `D^{2.65}`). So "unbounded spatial
parallelism would relax the exponent toward D^3.5" is the one-site-per-node figure; it is not a lower bound for
machines that reuse processors.

Source: new (not in the physical-limits notes; it corrects sect. 2.4 Note 3, which assumes one atom per template).

Proof plan (~150 lines):
* `U := Finset.univ.image R.pr` (used processors). For `p ∈ U`: `dist3 (R.proc p) R.out ≤ c (T - tm k) ≤ c T`
  (`R.cone`, `(R.htm k).1`). `card_le_of_within_finset P R.proc R.sep U R.out (c T)` gives
  `(U.card : ℝ) ≤ (4 c T / a + 3)^3` (`r = c T ≥ 0` from `R.hT`; note `4 * (c * T) / a = 4 * c * T / a` by `ring`).
* For each `p`: `F p := univ.filter (fun k => R.pr k = p)`; `R.tm` is injective on `F p` (two different `k, l` with the
  same processor have `|tm k - tm l| ≥ τ > 0`); `card_le_of_gaps ((F p).image R.tm) R.τ R.T` gives
  `(F p).card ≤ T/τ + 1` (`Finset.card_image_of_injOn`).
* `W = ∑_{p ∈ U} (F p).card` (`Finset.card_eq_sum_card_image`), so `W ≤ U.card (T/τ + 1)` (`Finset.sum_le_card_nsmul`),
  and `T/τ + 1 > 0`; `mul_le_mul_of_nonneg_right`.
* `reuse_run_exists`: `proc := fun _ => origin3`, `pr := id`, `tm := 0`, `τ := 1`, `out := origin3`, `T := 0`;
  separation is vacuous on `Fin 1` (`Subsingleton.elim`), `cone`: `dist3_self`-type `simp [dist3]`.
-/

noncomputable section

namespace GwPaper.Ph

theorem reuse_floor (P : Phys) {W N : ℕ} (R : ReuseRun P W N) :
    (W : ℝ) ≤ (4 * P.c * R.T / P.a + 3) ^ 3 * (R.T / R.τ + 1) := by
  classical
  have hc := P.hc
  have hτ := R.hτ
  have hr : 0 ≤ P.c * R.T := mul_nonneg hc.le R.hT
  set U : Finset (Fin N) := Finset.univ.image R.pr with hU
  have hUcard : (U.card : ℝ) ≤ (4 * P.c * R.T / P.a + 3) ^ 3 := by
    have h := card_le_of_within_finset P R.proc R.sep U R.out (P.c * R.T) hr (by
      intro p hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      have h1 := R.cone k
      have h2 := (R.htm k).1
      nlinarith)
    have e : 4 * (P.c * R.T) / P.a = 4 * P.c * R.T / P.a := by ring
    rw [e] at h
    exact h
  have hF : ∀ p : Fin N,
      (((Finset.univ : Finset (Fin W)).filter (fun k => R.pr k = p)).card : ℝ) ≤ R.T / R.τ + 1 := by
    intro p
    set F := (Finset.univ : Finset (Fin W)).filter (fun k => R.pr k = p) with hFdef
    have hinj : Set.InjOn R.tm (F : Set (Fin W)) := by
      intro k hk l hl hkl
      by_contra hne
      have hk' : R.pr k = p := (Finset.mem_filter.mp hk).2
      have hl' : R.pr l = p := (Finset.mem_filter.mp hl).2
      have := R.gap k l hne (hk'.trans hl'.symm)
      rw [hkl, sub_self, abs_zero] at this
      linarith
    have h := card_le_of_gaps (F.image R.tm) R.τ R.T hτ R.hT (by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact R.htm k) (by
      intro x hx y hy hxy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
      have hk' : R.pr k = p := (Finset.mem_filter.mp hk).2
      have hl' : R.pr l = p := (Finset.mem_filter.mp hl).2
      have hkl : k ≠ l := fun h => hxy (by rw [h])
      exact R.gap k l hkl (hk'.trans hl'.symm))
    rw [Finset.card_image_of_injOn hinj] at h
    exact h
  have hsum : (W : ℝ) = ∑ p ∈ U, (((Finset.univ : Finset (Fin W)).filter (fun k => R.pr k = p)).card : ℝ) := by
    have h := Finset.card_eq_sum_card_image R.pr (Finset.univ : Finset (Fin W))
    have h' : ((Finset.univ : Finset (Fin W)).card : ℝ) = _ := congrArg (fun n : ℕ => (n : ℝ)) h
    rw [Nat.cast_sum] at h'
    simpa using h'
  have hle : (W : ℝ) ≤ (U.card : ℝ) * (R.T / R.τ + 1) := by
    rw [hsum]
    calc _ ≤ ∑ p ∈ U, (R.T / R.τ + 1) := Finset.sum_le_sum (fun p _ => hF p)
      _ = _ := by simp; ring
  have hpos : 0 ≤ R.T / R.τ + 1 := by have := div_nonneg R.hT hτ.le; linarith
  calc (W : ℝ) ≤ (U.card : ℝ) * (R.T / R.τ + 1) := hle
    _ ≤ _ := mul_le_mul_of_nonneg_right hUcard hpos

theorem reuse_run_exists (P : Phys) : Nonempty (ReuseRun P 1 1) := by
  refine ⟨{ proc := fun _ => origin3
            sep := ?_
            pr := id
            tm := fun _ => 0
            τ := 1
            hτ := one_pos
            out := origin3
            T := 0
            hT := le_rfl
            htm := ?_
            gap := ?_
            cone := ?_ }⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro k; simp
  · intro k l hkl
    exact absurd (Subsingleton.elim k l) hkl
  · intro k
    simp [dist3, origin3]

end GwPaper.Ph
