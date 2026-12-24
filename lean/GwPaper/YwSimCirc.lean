-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwSimSample

/-!
# Yw: the simulation circuit for all `2n` samples (package)

`simCirc m b B t r tau` (data = `2n` signs, `n = m³`; random block of sample `e` at `2n + e (B + r)`):
size `≤ 2n · simCost t r`, well formed on `2n + 2n (B + r)` inputs, `(b + 1) 2n` outputs; output `dIdx b e 0`
is the simulated sign of sample `e`, output `dIdx b e p` (`1 ≤ p ≤ b`) is the `p`-th leading magnitude bit,
i.e. the random input `2n + e (B + r) + (p - 1)` (no gate). Checked by `#eval` (`m = 1`).

Proof plan. Induction on `e` in `simAll`: `(simAll .. (e+1)).1 = (simAll .. e).1 ++ (simSample ..).1` with the
sample circuit built at `k = (simAll .. e).1.length` (definition), so `yw_simSample_correct` applies with
`pre = (simAll .. e).1`, and later samples do not change earlier values (`yw_wval_append`). Outputs:
`(simAll .. e).2.length = e (b + 1)` (`List.length_append`, `List.length_map`, `List.length_range`), and the
output at position `(b+1) e + p` is the `p`-th element of the block of sample `e`
(`List.getElem?_append_right`). Size: sum of `yw_simSample_size`. WF: `yw_simSample_wf` with `k` shifted,
outputs refer to the sign gates of earlier blocks or to inputs `< 2n + 2n (B + r)` (`p - 1 < b ≤ B`, `e < 2n`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private theorem ywsc_succ (b B t r : ℕ) (tau : ℕ → ℕ) (n2 e : ℕ) :
    simAll b B t r tau n2 (e + 1) =
      ((simAll b B t r tau n2 e).1 ++
          (simSample B t r tau e (n2 + e * (B + r)) (simAll b B t r tau n2 e).1.length).1,
        (simAll b B t r tau n2 e).2 ++
          ((simSample B t r tau e (n2 + e * (B + r)) (simAll b B t r tau n2 e).1.length).2 ::
            (List.range b).map (fun p => Wire.inp (n2 + e * (B + r) + p)))) := rfl

private theorem ywsc_prefix (b B t r : ℕ) (tau : ℕ → ℕ) (n2 E : ℕ) :
    ∀ e, e ≤ E → ∃ g w, (simAll b B t r tau n2 E).1 = (simAll b B t r tau n2 e).1 ++ g ∧
      (simAll b B t r tau n2 E).2 = (simAll b B t r tau n2 e).2 ++ w := by
  induction E with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    exact ⟨[], [], by simp, by simp⟩
  | succ E ih =>
    intro e he
    rcases Nat.lt_or_ge e (E + 1) with h | h
    · obtain ⟨g, w, h1, h2⟩ := ih e (by omega)
      have hs := ywsc_succ b B t r tau n2 E
      refine ⟨g ++ (simSample B t r tau E (n2 + E * (B + r)) (simAll b B t r tau n2 E).1.length).1,
        w ++ ((simSample B t r tau E (n2 + E * (B + r)) (simAll b B t r tau n2 E).1.length).2 ::
            (List.range b).map (fun p => Wire.inp (n2 + E * (B + r) + p))), ?_, ?_⟩
      · rw [hs]
        simp only []
        rw [h1]
        simp [List.append_assoc]
      · rw [hs]
        simp only []
        rw [h2]
        simp [List.append_assoc]
    · have : e = E + 1 := by omega
      subst this
      exact ⟨[], [], by simp, by simp⟩

private theorem ywsc_size (b B t r : ℕ) (tau : ℕ → ℕ) (n2 E : ℕ) :
    (simAll b B t r tau n2 E).1.length ≤ E * simCost t r := by
  induction E with
  | zero => simp [simAll]
  | succ E ih =>
    rw [ywsc_succ]
    simp only [List.length_append]
    have := yw_simSample_size B t r tau E (n2 + E * (B + r)) (simAll b B t r tau n2 E).1.length
    rw [Nat.succ_mul]
    omega

private theorem ywsc_outs_len (b B t r : ℕ) (tau : ℕ → ℕ) (n2 E : ℕ) :
    (simAll b B t r tau n2 E).2.length = (b + 1) * E := by
  induction E with
  | zero => simp [simAll]
  | succ E ih =>
    rw [ywsc_succ]
    simp only [List.length_append, List.length_cons, List.length_map, List.length_range, ih]
    ring

private theorem ywsc_below_mono (N k k' : ℕ) (hk : k ≤ k') (w : Wire) (h : w.Below N k) : w.Below N k' := by
  cases w with
  | inp i => exact h
  | gt g => simp only [Wire.Below] at h ⊢; omega

private theorem ywsc_wf (b B t r : ℕ) (tau : ℕ → ℕ) (hb : b ≤ B) (ht : t ≤ B) (n2 N : ℕ) (hN : 0 < N)
    (hn : n2 + n2 * (B + r) ≤ N) (E : ℕ) (hE : E ≤ n2) :
    (∀ p (hp : p < (simAll b B t r tau n2 E).1.length),
        ((simAll b B t r tau n2 E).1[p]'hp).a.Below N p ∧ ((simAll b B t r tau n2 E).1[p]'hp).b.Below N p) ∧
      ∀ w ∈ (simAll b B t r tau n2 E).2, w.Below N (simAll b B t r tau n2 E).1.length := by
  induction E with
  | zero => simp [simAll]
  | succ E ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hEn : E < n2 := by omega
    have hr : n2 + E * (B + r) + B + r ≤ N := by
      have : (E + 1) * (B + r) ≤ n2 * (B + r) := Nat.mul_le_mul_right _ hE
      nlinarith
    have hlen := (yw_simSample_out_gate B t r tau E (n2 + E * (B + r)) (simAll b B t r tau n2 E).1.length)
    rw [ywsc_succ]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.length_append] at hp
      by_cases hp' : p < (simAll b B t r tau n2 E).1.length
      · simp only [List.getElem_append_left hp']
        exact ih1 p hp'
      · have h2 : p - (simAll b B t r tau n2 E).1.length <
            (simSample B t r tau E (n2 + E * (B + r)) (simAll b B t r tau n2 E).1.length).1.length := by omega
        have := yw_simSample_wf B t r tau ht E (n2 + E * (B + r)) (simAll b B t r tau n2 E).1.length N
          (by omega) (by omega) hN _ h2
        have e1 : (simAll b B t r tau n2 E).1.length + (p - (simAll b B t r tau n2 E).1.length) = p := by omega
        rw [e1] at this
        simp only [List.getElem_append_right (by omega : (simAll b B t r tau n2 E).1.length ≤ p)]
        exact this
    · intro w hw
      simp only [List.length_append, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hw ⊢
      rcases hw with hw | hw | ⟨p, hp, rfl⟩
      · exact ywsc_below_mono _ _ _ (by omega) _ (ih2 w hw)
      · rw [hw, (yw_simSample_out_gate B t r tau E (n2 + E * (B + r)) (simAll b B t r tau n2 E).1.length).1]
        simp only [Wire.Below]
        omega
      · simp only [Wire.Below]
        have : E * (B + r) + (B + r) ≤ n2 * (B + r) := by nlinarith
        omega

theorem yw_simCirc_size (m b B t r : ℕ) (tau : ℕ → ℕ) :
    (simCirc m b B t r tau).size ≤ 2 * m ^ 3 * simCost t r := by
  exact ywsc_size b B t r tau (2 * m ^ 3) (2 * m ^ 3)

theorem yw_simCirc_outs_length (m b B t r : ℕ) (tau : ℕ → ℕ) :
    (simCirc m b B t r tau).outs.length = (b + 1) * (2 * m ^ 3) := by
  exact ywsc_outs_len b B t r tau (2 * m ^ 3) (2 * m ^ 3)

theorem yw_simCirc_wf (m b B t r : ℕ) (tau : ℕ → ℕ) (hb : b ≤ B) (ht : t ≤ B) (hm : 1 ≤ m) :
    (simCirc m b B t r tau).WF (2 * m ^ 3 + 2 * m ^ 3 * (B + r)) := by
  have hpos : 0 < m ^ 3 := pow_pos hm 3
  exact ywsc_wf b B t r tau hb ht (2 * m ^ 3) _ (by omega) le_rfl (2 * m ^ 3) le_rfl

theorem yw_simCirc_out (m b B t r : ℕ) (tau : ℕ → ℕ) (ht : t ≤ B) (hb : b ≤ B) (x : ℕ → Bool) (e p : ℕ)
    (he : e < 2 * m ^ 3) (hp : p ≤ b) :
    (simCirc m b B t r tau).out x (dIdx b e p) =
      if p = 0 then
        (if bitsVal x (2 * m ^ 3 + e * (B + r) + B) r <
            tau (topBits B t (bitsVal x (2 * m ^ 3 + e * (B + r)) B)) then x e else !x e)
      else x (2 * m ^ 3 + e * (B + r) + (p - 1)) := by
  set n2 := 2 * m ^ 3 with hn2
  obtain ⟨g, w, hg, hw⟩ := ywsc_prefix b B t r tau n2 n2 (e + 1) he
  have hlen : (simAll b B t r tau n2 e).2.length = (b + 1) * e := ywsc_outs_len b B t r tau n2 e
  have hgate := yw_simSample_out_gate B t r tau e (n2 + e * (B + r)) (simAll b B t r tau n2 e).1.length
  have hcorr := yw_simSample_correct B t r tau ht e (n2 + e * (B + r)) (simAll b B t r tau n2 e).1 x
  unfold Circ.out dIdx
  show (match (simAll b B t r tau n2 n2).2[(b + 1) * e + p]? with
    | some w' => wval x (gvals x (simAll b B t r tau n2 n2).1) w'
    | none => false) = _
  rw [hw]
  rw [List.getElem?_append_left (by rw [ywsc_succ]; simp only [List.length_append, List.length_cons,
    List.length_map, List.length_range]; omega)]
  rw [ywsc_succ]
  simp only []
  rw [List.getElem?_append_right (by omega)]
  have e1 : (b + 1) * e + p - (simAll b B t r tau n2 e).2.length = p := by omega
  rw [e1]
  rw [hg, ywsc_succ]
  simp only [List.append_assoc]
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    simp only [List.getElem?_cons_zero, ite_true]
    rw [← List.append_assoc, yw_wval_append]
    · exact hcorr
    · intro g' hg'
      rw [hgate.1] at hg'
      simp only [Wire.gt.injEq] at hg'
      subst hg'
      simp only [List.length_append]
      omega
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : q < b)]
    simp [wval]

end GwPaper.Yw
