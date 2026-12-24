-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: circuit substitution, pre-composition of tests with randomized maps (package)

Statements: gate values do not change when gates are appended (`yw_gvals_length`, `yw_gvals_append_getD`,
`yw_wval_append`); `Circ.subst` has size `M.size + A.size` and computes `A` on the wires `σ i` of `M`
(`yw_subst_out`, needs: `σ` refers only to gates of `M`); acceptance of `A.pre M N' R'` is the average over the
`R'` random bits of `M` of the acceptance of `A` on the outputs of `M` (`yw_pre_acc`); rewiring the data inputs
costs no gate (`yw_rewire_acc`); acceptance probabilities lie in `[0, 1]` (`yw_accR_mem`).

Proof plan.
* `yw_gvals_length`: induction on `gs` with the `foldl` generalised over the accumulator
  (`List.foldl_append`, `List.length_append`); state an auxiliary lemma for `foldl` from any start list `vs`:
  `(gs.foldl step vs).length = vs.length + gs.length` and `(gs.foldl step vs).take vs.length = vs`.
* `yw_gvals_append_getD`: `gvals x (gs ++ hs) = hs.foldl step (gvals x gs)` (`List.foldl_append`); the fold
  only appends, so `take gs.length` is unchanged; `List.getD_eq_getElem?_getD`, `List.getElem?_take`.
* `yw_wval_append`: cases on `w`; `.inp` is `rfl`, `.gt g` is `yw_gvals_append_getD`.
* `yw_subst_size`: `List.length_append`, `List.length_map`.
* `yw_subst_out`: prove by induction on the gate list of `A` (generalising over the value list) that the values
  of the remapped gates are the values of `A`'s gates on the input `x' i = wval x (gvals x M.gates) (σ i)`:
  invariant `gvals x (M.gates ++ (A.gates.take p).map remap) = gvals x M.gates ++ gvals x' (A.gates.take p)`.
  Key step: `wval x (Vm ++ Va) (w.remap σ M.size) = wval x' Va w` where `Vm = gvals x M.gates`
  (`.inp i`: `σ i` refers to a gate `< M.size` or an input: `yw_wval_append`-type lookup in `Vm ++ Va`;
  `.gt g`: `(Vm ++ Va).getD (M.size + g) = Va.getD g`, `List.getD_append_right`, `yw_gvals_length`).
  Then unfold `Circ.out`, `List.getElem?_map`.
* `yw_pre_size`: `yw_subst_size`, `rfl`.
* `yw_pre_acc`: unfold `accR`, `RCirc.pre`. Split `ω : Fin (R' + A.R) → Bool` as `Fin.append ω₁ ω₂`
  (`Fin.appendEquiv` or `finSumFinEquiv` with `Equiv.sumArrowEquivProdArrow`), `Fintype.sum_prod_type`,
  `pow_add`, `Finset.sum_div`. By `yw_subst_out` (`hM.2`: outputs of `M` refer to gates `< M.size`), the
  composite output is `A.out` on `x' i = if i < A.N then wval .. (M.outs.getD i _) else ω₂ (i - A.N)`; for
  `i < A.N`, `M.outs.getD i _ = M.outs[i]` (`hN`) so `x' i = M.out (joinIn N' z (finSeq ω₁)) i` once the inputs
  of `M` agree: `M` reads only inputs `< N' + R'` (`hM`; induction on gates with `yw_wval_append`), where
  `joinIn N' z (finSeq (Fin.append ω₁ ω₂))` and `joinIn N' z (finSeq ω₁)` agree. For `i ≥ A.N` the random
  bit `finSeq (Fin.append ω₁ ω₂) (R' + (i - A.N)) = finSeq ω₂ (i - A.N)`. Conclude with `joinIn` congruence.
* `yw_rewire_acc`: `yw_subst_out` with `M = ⟨[], []⟩` (`gvals x [] = []`), `funext` over the inputs.
* `yw_accR_mem`: each summand in `{0,1}`, `Finset.sum_le_card_nsmul`, `Fintype.card_fun`, `Fintype.card_bool`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private theorem yw_foldl_step (x : ℕ → Bool) (gs : List Gate) (vs : List Bool) :
    ∃ ws : List Bool,
      gs.foldl (fun vs G => vs ++ [G.f (wval x vs G.a) (wval x vs G.b)]) vs = vs ++ ws ∧
        ws.length = gs.length := by
  induction gs generalizing vs with
  | nil => exact ⟨[], by simp⟩
  | cons G gs ih =>
    obtain ⟨ws, h1, h2⟩ := ih (vs ++ [G.f (wval x vs G.a) (wval x vs G.b)])
    refine ⟨G.f (wval x vs G.a) (wval x vs G.b) :: ws, ?_, by simp [h2]⟩
    simp only [List.foldl_cons]
    rw [h1]
    simp

theorem yw_gvals_length (x : ℕ → Bool) (gs : List Gate) : (gvals x gs).length = gs.length := by
  obtain ⟨ws, h1, h2⟩ := yw_foldl_step x gs []
  unfold gvals
  rw [h1]
  simp [h2]

theorem yw_gvals_append_getD (x : ℕ → Bool) (gs hs : List Gate) (g : ℕ) (hg : g < gs.length) :
    (gvals x (gs ++ hs)).getD g false = (gvals x gs).getD g false := by
  have e : gvals x (gs ++ hs) =
      hs.foldl (fun vs G => vs ++ [G.f (wval x vs G.a) (wval x vs G.b)]) (gvals x gs) := by
    unfold gvals
    rw [List.foldl_append]
  obtain ⟨ws, h1, _⟩ := yw_foldl_step x hs (gvals x gs)
  rw [e, h1]
  exact List.getD_append _ _ _ _ (by rwa [yw_gvals_length])

theorem yw_wval_append (x : ℕ → Bool) (gs hs : List Gate) (w : Wire)
    (hw : ∀ g, w = .gt g → g < gs.length) :
    wval x (gvals x (gs ++ hs)) w = wval x (gvals x gs) w := by
  cases w with
  | inp i => rfl
  | gt g => exact yw_gvals_append_getD x gs hs g (hw g rfl)

theorem yw_subst_size (A M : Circ) (σ : ℕ → Wire) : (A.subst M σ).size = M.size + A.size := by
  simp [Circ.subst, Circ.size]

theorem yw_pre_size (A : RCirc) (M : Circ) (N' R' : ℕ) :
    (A.pre M N' R').C.size = M.size + A.C.size ∧ (A.pre M N' R').N = N' ∧
      (A.pre M N' R').R = R' + A.R := by
  exact ⟨yw_subst_size _ _ _, rfl, rfl⟩

private theorem yw_wval_remap (σ : ℕ → Wire) (x : ℕ → Bool) (Vm Va : List Bool) (k : ℕ)
    (hk : Vm.length = k) (hσ : ∀ i g, σ i = .gt g → g < k) (w : Wire) :
    wval x (Vm ++ Va) (w.remap σ k) = wval (fun i => wval x Vm (σ i)) Va w := by
  subst hk
  cases w with
  | inp i =>
    simp only [Wire.remap, wval]
    cases h : σ i with
    | inp j => simp [wval]
    | gt g => simp only [wval]; exact List.getD_append _ _ _ _ (hσ i g h)
  | gt g =>
    simp only [Wire.remap, wval]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp

private theorem yw_foldl_map (σ : ℕ → Wire) (x : ℕ → Bool) (Vm : List Bool) (k : ℕ)
    (hk : Vm.length = k) (hσ : ∀ i g, σ i = .gt g → g < k) (As : List Gate) (Va : List Bool) :
    (As.map (Gate.remap σ k)).foldl
        (fun vs G => vs ++ [G.f (wval x vs G.a) (wval x vs G.b)]) (Vm ++ Va) =
      Vm ++ As.foldl (fun vs G => vs ++ [G.f (wval (fun i => wval x Vm (σ i)) vs G.a)
        (wval (fun i => wval x Vm (σ i)) vs G.b)]) Va := by
  induction As generalizing Va with
  | nil => simp
  | cons G As ih =>
    simp only [List.map_cons, List.foldl_cons, Gate.remap]
    rw [yw_wval_remap σ x Vm Va k hk hσ G.a, yw_wval_remap σ x Vm Va k hk hσ G.b,
      List.append_assoc, ih]

theorem yw_subst_out (A M : Circ) (σ : ℕ → Wire) (hσ : ∀ i g, σ i = .gt g → g < M.size)
    (x : ℕ → Bool) (o : ℕ) :
    (A.subst M σ).out x o = A.out (fun i => wval x (gvals x M.gates) (σ i)) o := by
  have hk : (gvals x M.gates).length = M.size := yw_gvals_length x M.gates
  have hV : gvals x (A.subst M σ).gates =
      gvals x M.gates ++ gvals (fun i => wval x (gvals x M.gates) (σ i)) A.gates := by
    have e := yw_foldl_map σ x (gvals x M.gates) M.size hk hσ A.gates []
    simp only [List.append_nil] at e
    show List.foldl _ [] (M.gates ++ A.gates.map (Gate.remap σ M.size)) = _
    rw [List.foldl_append]
    exact e
  unfold Circ.out
  simp only [Circ.subst, List.getElem?_map]
  cases h : A.outs[o]? with
  | none => simp
  | some w =>
    simp only [Option.map_some]
    have hV' : gvals x (M.gates ++ A.gates.map (Gate.remap σ M.size)) =
        gvals x M.gates ++ gvals (fun i => wval x (gvals x M.gates) (σ i)) A.gates := hV
    rw [hV', yw_wval_remap σ x _ _ M.size hk hσ w]

private theorem yw_wval_congr (N : ℕ) (x y : ℕ → Bool) (hxy : ∀ i < N, x i = y i)
    (vs : List Bool) (w : Wire) (hw : ∀ i, w = .inp i → i < N) : wval x vs w = wval y vs w := by
  cases w with
  | inp i => exact hxy i (hw i rfl)
  | gt g => rfl

private theorem yw_foldl_congr (N : ℕ) (x y : ℕ → Bool) (hxy : ∀ i < N, x i = y i)
    (gs : List Gate) (h : ∀ G ∈ gs, (∀ i, G.a = .inp i → i < N) ∧ (∀ i, G.b = .inp i → i < N))
    (vs : List Bool) :
    gs.foldl (fun vs G => vs ++ [G.f (wval x vs G.a) (wval x vs G.b)]) vs =
      gs.foldl (fun vs G => vs ++ [G.f (wval y vs G.a) (wval y vs G.b)]) vs := by
  induction gs generalizing vs with
  | nil => rfl
  | cons G gs ih =>
    simp only [List.foldl_cons]
    rw [yw_wval_congr N x y hxy vs G.a (h G (by simp)).1, yw_wval_congr N x y hxy vs G.b (h G (by simp)).2]
    exact ih (fun G' hG' => h G' (by simp [hG'])) _

private theorem yw_out_congr (C : Circ) (N : ℕ) (hC : C.WF N) (x y : ℕ → Bool)
    (hxy : ∀ i < N, x i = y i) (o : ℕ) : C.out x o = C.out y o := by
  have hg : gvals x C.gates = gvals y C.gates := by
    unfold gvals
    apply yw_foldl_congr N x y hxy
    intro G hG
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hG
    have := hC.1 p hp
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h := this.1
      rw [hi] at h
      exact h
    · have h := this.2
      rw [hi] at h
      exact h
  unfold Circ.out
  cases h : C.outs[o]? with
  | none => rfl
  | some w =>
    show wval x (gvals x C.gates) w = wval y (gvals y C.gates) w
    rw [hg]
    apply yw_wval_congr N x y hxy
    intro i hi
    have := hC.2 w (List.mem_of_getElem? h)
    rw [hi] at this
    exact this

private theorem yw_finSeq_castAdd (R' R : ℕ) (ω : Fin (R' + R) → Bool) (i : ℕ) (hi : i < R') :
    finSeq ω i = finSeq (fun j : Fin R' => ω (Fin.castAdd R j)) i := by
  have h2 : i < R' + R := by omega
  simp [finSeq, hi, h2]

private theorem yw_finSeq_natAdd (R' R : ℕ) (ω : Fin (R' + R) → Bool) (j : ℕ) :
    finSeq ω (R' + j) = finSeq (fun j : Fin R => ω (Fin.natAdd R' j)) j := by
  by_cases h : j < R
  · have h2 : R' + j < R' + R := by omega
    simp [finSeq, h, h2]
  · have h2 : ¬ R' + j < R' + R := by omega
    simp [finSeq, h, h2]

theorem yw_pre_acc (A : RCirc) (M : Circ) (N' R' : ℕ) (hM : M.WF (N' + R')) (hN : A.N ≤ M.outs.length)
    (z : ℕ → Bool) :
    accR (A.pre M N' R') z =
      (∑ ω : Fin R' → Bool, accR A (fun i => M.out (joinIn N' z (finSeq ω)) i)) / 2 ^ R' := by
  have hσ : ∀ i g, (fun i => if i < A.N then M.outs.getD i (.inp 0)
      else Wire.inp (N' + R' + (i - A.N))) i = .gt g → g < M.size := by
    intro i g h
    simp only [] at h
    split_ifs at h with hi
    · have hlt : i < M.outs.length := lt_of_lt_of_le hi hN
      rw [List.getD_eq_getElem _ _ hlt] at h
      have := hM.2 _ (List.getElem_mem hlt)
      rw [h] at this
      exact this
  have key : ∀ ω : Fin (R' + A.R) → Bool,
      (A.pre M N' R').C.out (joinIn N' z (finSeq ω)) 0 =
        A.C.out (joinIn A.N (fun i => M.out (joinIn N' z (finSeq (fun j : Fin R' => ω (Fin.castAdd A.R j)))) i)
          (finSeq (fun j : Fin A.R => ω (Fin.natAdd R' j)))) 0 := by
    intro ω
    show (A.C.subst M _).out _ 0 = _
    rw [yw_subst_out A.C M _ hσ]
    congr 1
    funext i
    by_cases hi : i < A.N
    · have hlt : i < M.outs.length := lt_of_lt_of_le hi hN
      have e1 : (if i < A.N then M.outs.getD i (.inp 0) else Wire.inp (N' + R' + (i - A.N))) =
          M.outs[i] := by
        rw [if_pos hi, List.getD_eq_getElem _ _ hlt]
      have e2 : M.out (joinIn N' z (finSeq ω)) i =
          wval (joinIn N' z (finSeq ω)) (gvals (joinIn N' z (finSeq ω)) M.gates) M.outs[i] := by
        unfold Circ.out
        rw [List.getElem?_eq_getElem hlt]
      rw [e1, ← e2]
      simp only [joinIn, hi, if_true]
      apply yw_out_congr M (N' + R') hM
      intro j hj
      simp only [joinIn]
      by_cases hj' : j < N'
      · simp [hj']
      · simp only [hj', if_false]
        exact yw_finSeq_castAdd R' A.R ω (j - N') (by omega)
    · simp only [joinIn, hi, if_false]
      have e1 : N' + R' + (i - A.N) - N' = R' + (i - A.N) := by omega
      have e2 : ¬ (N' + R' + (i - A.N) < N') := by omega
      simp only [wval]
      simp only [joinIn, e2, ite_false]
      rw [e1]
      exact yw_finSeq_natAdd R' A.R ω (i - A.N)
  unfold accR
  have hs : ∀ ω : Fin (R' + A.R) → Bool,
      (if (A.pre M N' R').C.out (joinIn N' z (finSeq ω)) 0 then (1 : ℝ) else 0) =
      (if A.C.out (joinIn A.N (fun i => M.out (joinIn N' z (finSeq (fun j : Fin R' => ω (Fin.castAdd A.R j)))) i)
          (finSeq (fun j : Fin A.R => ω (Fin.natAdd R' j)))) 0 then (1 : ℝ) else 0) := by
    intro ω
    rw [key ω]
  show (∑ ω : Fin (R' + A.R) → Bool,
    if (A.pre M N' R').C.out (joinIn N' z (finSeq ω)) 0 then (1 : ℝ) else 0) / 2 ^ (R' + A.R) = _
  simp only [hs]
  have hre : ∀ F : (Fin (R' + A.R) → Bool) → ℝ,
      ∑ ω, F ω = ∑ a : Fin R' → Bool, ∑ b : Fin A.R → Bool, F (Fin.append a b) := by
    intro F
    rw [← (Fin.appendEquiv R' A.R).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hre]
  simp only [Fin.append_left, Fin.append_right]
  rw [pow_add, ← div_div, ← Finset.sum_div]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [div_right_comm]

theorem yw_rewire_acc (A : RCirc) (π : ℕ → ℕ) (N' : ℕ) (hπ : ∀ i < A.N, π i < N') (z : ℕ → Bool) :
    accR (A.rewire π N') z = accR A (fun i => z (π i)) ∧ (A.rewire π N').C.size = A.C.size ∧
      (A.rewire π N').N = N' ∧ (A.rewire π N').R = A.R := by
  have hσ : ∀ i g, (fun i => if i < A.N then Wire.inp (π i) else Wire.inp (N' + (i - A.N))) i =
      Wire.gt g → g < (⟨[], []⟩ : Circ).size := by
    intro i g h
    simp only [] at h
    split_ifs at h <;> cases h
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold accR
    show (∑ ω : Fin A.R → Bool, if (A.C.subst ⟨[], []⟩ _).out (joinIn N' z (finSeq ω)) 0 then (1 : ℝ) else 0)
      / 2 ^ A.R = _
    congr 1
    apply Finset.sum_congr rfl
    intro ω _
    rw [yw_subst_out A.C _ _ hσ]
    have : ∀ i, wval (joinIn N' z (finSeq ω)) (gvals (joinIn N' z (finSeq ω)) ([] : List Gate))
        (if i < A.N then Wire.inp (π i) else Wire.inp (N' + (i - A.N))) =
        joinIn A.N (fun i => z (π i)) (finSeq ω) i := by
      intro i
      by_cases hi : i < A.N
      · have := hπ i hi
        simp [joinIn, hi, wval, this]
      · have : ¬ N' + (i - A.N) < N' := by omega
        simp [joinIn, hi, wval, this]
    simp only [this]
  · show (A.C.subst ⟨[], []⟩ (fun i => if i < A.N then Wire.inp (π i) else
      Wire.inp (N' + (i - A.N)))).size = A.C.size
    rw [yw_subst_size]
    simp [Circ.size]

theorem yw_accR_mem (A : RCirc) (z : ℕ → Bool) : 0 ≤ accR A z ∧ accR A z ≤ 1 := by
  unfold accR
  have hp : (0 : ℝ) < 2 ^ A.R := by positivity
  constructor
  · apply div_nonneg _ hp.le
    apply Finset.sum_nonneg
    intro ω _
    split_ifs <;> norm_num
  · rw [div_le_one hp]
    calc (∑ ω : Fin A.R → Bool, if A.C.out (joinIn A.N z (finSeq ω)) 0 then (1 : ℝ) else 0)
        ≤ ∑ ω : Fin A.R → Bool, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro ω _
          split_ifs <;> norm_num
      _ = 2 ^ A.R := by simp

end GwPaper.Yw
