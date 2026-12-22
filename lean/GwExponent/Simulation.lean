-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.JetLine
import GwExponent.JetDefect

/-!
# The fifth-order jet simulation (deterministic core)

Fix a noise input `x` whose fault-free run halts with decision
`false` within `M` steps along a `Regular` trace, and a signal `s` whose summed twelfth-power jet
size is at most `θ`. Then a faulty run on `x + s` with allowed faults follows the noise trace exactly
and halts with `false`, so `x + s` is not a robust alarm.

Construction (induction on steps `k < M`): give wire `w` the jet value
`ŷ_w = ∑_{l ≤ 5} jetCoeff P x M w l s` (raw inputs: `x n + s n`, exactly). Let
`z_k = max_{w ∈ args k, 1 ≤ l ≤ 5} |a_{w,l}|^{1/l}`; then `z_k¹² ≤ jetSum ≤ θ`, hence `z_k ≤ 1` and
`5 z_k ≤ τ`, `5 z_k K < 1`.
* At a test: argument errors `eT = f_w(x) - ŷ_w`, `|eT| ≤ ∑ₗ z_kˡ ≤ 5 z_k ≤ τ`; the outcome equals
  the noise outcome, so the history is unchanged.
* At `lin`: exact (fault `0`), since jets of linear maps are linear.
* At `op G`: fault `e_k = ŷ_out - G(ŷ_in)`, `|e_k| ≤ jetC K z_k⁶` by `jet_defect` applied to
  `φ(ε) = (f_w(x + ε s))_{w ∈ args}` (`iteratedDeriv_line`, `iteratedDeriv_pi`; the frozen wire
  functions are `C⁵` near `x` by induction since every `G` is `C⁶` near its noise arguments);
  `∑ e_k² ≤ jetC² K² ∑ z_k¹² ≤ jetC² K² θ ≤ τ²`.
Wire bookkeeping: the faulty state's `wires` list equals the list of jet values of the frozen trace.
-/

namespace GwExponent

namespace SimJ4

variable {d m : ℕ}

/-! ### Definitions -/

/-- Value of wire `w` after `k` steps of the frozen trace of `x`, evaluated at the input `y`. -/
noncomputable def psi (P : Prog m) (x : Sp d) (k w : ℕ) (y : Sp d) : ℝ :=
  wireVal y (frozen P x y k) w

/-- Degree-5 Taylor sum at `ε = 0` of `ε ↦ f (x + ε • s)`, with weights `1 / l!`. -/
noncomputable def tay (x s : Sp d) (f : Sp d → ℝ) : ℝ :=
  ∑ l ∈ Finset.range 6, iteratedDeriv l (fun ε : ℝ => f (x + ε • s)) 0 / (Nat.factorial l : ℝ)

/-- Number of wires of the fault-free run on `x` after `k` steps. -/
noncomputable def wl (P : Prog m) (x : Sp d) (k : ℕ) : ℕ := (frozen P x x k).length

/-- The summand of `jetSum` belonging to step `k`. -/
noncomputable def stepJ (P : Prog m) (x s : Sp d) (M k : ℕ) : ℝ :=
  ∑ w ∈ stepArgs P x k, ∑ l ∈ Finset.Icc 1 5, |jetCoeff P x M w l s| ^ ((12 : ℝ) / l)

/-- Test-argument faults: the faulty test arguments are moved onto the noise arguments. -/
noncomputable def testErr (P : Prog m) (x s : Sp d) (M k : ℕ) (j : Fin m) : ℝ :=
  if k < M then
    match (run0 P x k).out, P.instr (run0 P x k).hist with
    | none, .test _ args => wireVal x (run0 P x k).wires (args j) - tay x s (psi P x k (args j))
    | _, _ => 0
  else 0

/-- Arithmetic faults: the faulty output of an `op` step is moved onto its jet value. -/
noncomputable def opErr (P : Prog m) (x s : Sp d) (M k : ℕ) : ℝ :=
  if k < M then
    match (run0 P x k).out, P.instr (run0 P x k).hist with
    | none, .op G args =>
        tay x s (psi P x (k + 1) (d + wl P x k)) - G (fun j => tay x s (psi P x k (args j)))
    | _, _ => 0
  else 0

/-! ### The fault-free trace: frozen lists -/

/-- One step of the noise run, unfolded. -/
theorem run0_succ (P : Prog m) (x : Sp d) (k : ℕ) :
    run0 P x (k + 1) = pstep P x (fun _ _ => 0) (fun _ => 0) k (run0 P x k) := rfl

/-- The frozen list after one more step. -/
theorem frozen_succ (P : Prog m) (x y : Sp d) (k : ℕ) :
    frozen P x y (k + 1) = frozenStep P x y k (frozen P x y k) := rfl

theorem frozen_succ_some (P : Prog m) (x y : Sp d) (k : ℕ) {b : Bool}
    (hk : (run0 P x k).out = some b) : frozen P x y (k + 1) = frozen P x y k := by
  simp only [frozen_succ, frozenStep, hk]

theorem frozen_succ_lin (P : Prog m) (x y : Sp d) (k : ℕ) {c : Fin m → ℝ} {c0 : ℝ}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .lin c c0 args) :
    frozen P x y (k + 1) =
      frozen P x y k ++ [c0 + ∑ j, c j * wireVal y (frozen P x y k) (args j)] := by
  simp only [frozen_succ, frozenStep, hk, hi]

theorem frozen_succ_op (P : Prog m) (x y : Sp d) (k : ℕ) {G : (Fin m → ℝ) → ℝ}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .op G args) :
    frozen P x y (k + 1) = frozen P x y k ++ [G (fun j => wireVal y (frozen P x y k) (args j))] := by
  simp only [frozen_succ, frozenStep, hk, hi]

theorem frozen_succ_test (P : Prog m) (x y : Sp d) (k : ℕ) {Pr : (Fin m → ℝ) → Bool}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .test Pr args) :
    frozen P x y (k + 1) = frozen P x y k := by
  simp only [frozen_succ, frozenStep, hk, hi]

theorem frozen_succ_halt (P : Prog m) (x y : Sp d) (k : ℕ) {b : Bool}
    (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .halt b) :
    frozen P x y (k + 1) = frozen P x y k := by
  simp only [frozen_succ, frozenStep, hk, hi]

/-- The noise run after one more step, when it has already halted. -/
theorem run0_succ_some (P : Prog m) (x : Sp d) (k : ℕ) {b : Bool}
    (hk : (run0 P x k).out = some b) : run0 P x (k + 1) = run0 P x k := by
  simp only [run0_succ, pstep, hk]

theorem run0_succ_lin (P : Prog m) (x : Sp d) (k : ℕ) {c : Fin m → ℝ} {c0 : ℝ}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .lin c c0 args) :
    (run0 P x (k + 1)).wires =
      (run0 P x k).wires ++ [c0 + ∑ j, c j * wireVal x (run0 P x k).wires (args j)] := by
  simp [run0_succ, pstep, hk, hi]

theorem run0_succ_op (P : Prog m) (x : Sp d) (k : ℕ) {G : (Fin m → ℝ) → ℝ}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .op G args) :
    (run0 P x (k + 1)).wires =
      (run0 P x k).wires ++ [G (fun j => wireVal x (run0 P x k).wires (args j))] := by
  simp [run0_succ, pstep, hk, hi]

theorem run0_succ_test (P : Prog m) (x : Sp d) (k : ℕ) {Pr : (Fin m → ℝ) → Bool}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .test Pr args) :
    (run0 P x (k + 1)).wires = (run0 P x k).wires := by
  simp [run0_succ, pstep, hk, hi]

theorem run0_succ_halt (P : Prog m) (x : Sp d) (k : ℕ) {b : Bool}
    (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .halt b) :
    (run0 P x (k + 1)).wires = (run0 P x k).wires := by
  simp [run0_succ, pstep, hk, hi]

/-- The noise run carries the frozen trace of `x` on its wire list. -/
theorem run0_wires_eq_frozen (P : Prog m) (x : Sp d) (k : ℕ) :
    (run0 P x k).wires = frozen P x x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases hk : (run0 P x k).out with _ | b
    · cases hi : P.instr (run0 P x k).hist with
      | lin c c0 args =>
        rw [run0_succ_lin P x k hk hi, frozen_succ_lin P x x k hk hi, ih]
      | op G args =>
        rw [run0_succ_op P x k hk hi, frozen_succ_op P x x k hk hi, ih]
      | test Pr args =>
        rw [run0_succ_test P x k hk hi, frozen_succ_test P x x k hk hi, ih]
      | halt b =>
        rw [run0_succ_halt P x k hk hi, frozen_succ_halt P x x k hk hi, ih]
    · rw [run0_succ_some P x k hk, frozen_succ_some P x x k hk, ih]

theorem wl_eq_run0 (P : Prog m) (x : Sp d) (k : ℕ) : wl P x k = (run0 P x k).wires.length := by
  unfold wl; rw [run0_wires_eq_frozen]

/-- The length of the frozen list does not depend on the input. -/
theorem frozen_length_eq (P : Prog m) (x y : Sp d) (k : ℕ) :
    (frozen P x y k).length = wl P x k := by
  unfold wl
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases hk : (run0 P x k).out with _ | b
    · cases hi : P.instr (run0 P x k).hist with
      | lin c c0 args =>
        rw [frozen_succ_lin P x y k hk hi, frozen_succ_lin P x x k hk hi]
        simp [ih]
      | op G args =>
        rw [frozen_succ_op P x y k hk hi, frozen_succ_op P x x k hk hi]
        simp [ih]
      | test Pr args =>
        rw [frozen_succ_test P x y k hk hi, frozen_succ_test P x x k hk hi, ih]
      | halt b =>
        rw [frozen_succ_halt P x y k hk hi, frozen_succ_halt P x x k hk hi, ih]
    · rw [frozen_succ_some P x y k hk, frozen_succ_some P x x k hk, ih]

/-- A prefix of the frozen list after one step. -/
theorem frozenStep_prefix (P : Prog m) (x y : Sp d) (k : ℕ) (ws : List ℝ) :
    ws <+: frozenStep P x y k ws := by
  rcases hk : (run0 P x k).out with _ | b
  · cases hi : P.instr (run0 P x k).hist with
    | lin c c0 args =>
      simp only [frozenStep, hk, hi]; exact List.prefix_append _ _
    | op G args =>
      simp only [frozenStep, hk, hi]; exact List.prefix_append _ _
    | test Pr args =>
      simp only [frozenStep, hk, hi]; exact List.prefix_refl _
    | halt b =>
      simp only [frozenStep, hk, hi]; exact List.prefix_refl _
  · simp only [frozenStep, hk]; exact List.prefix_refl _

theorem frozen_prefix (P : Prog m) (x y : Sp d) {k M : ℕ} (h : k ≤ M) :
    frozen P x y k <+: frozen P x y M := by
  induction M, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ M _ ih => rw [frozen_succ]; exact ih.trans (frozenStep_prefix P x y M _)

/-! ### Wire values -/

/-- Appending a wire: the new index is `d + length`. -/
theorem wireVal_append (y : Sp d) (ws : List ℝ) (v : ℝ) (w : ℕ) :
    wireVal y (ws ++ [v]) w = if w = d + ws.length then v else wireVal y ws w := by
  unfold wireVal
  by_cases hw : w < d
  · simp only [dif_pos hw]
    rw [if_neg (by omega)]
  · simp only [dif_neg hw]
    by_cases h1 : w - d < ws.length
    · rw [List.getD_append _ _ _ _ h1, if_neg (by omega)]
    · by_cases h2 : w - d = ws.length
      · rw [if_pos (by omega)]
        have h3 : (ws ++ [v]).getD (w - d) 0 = v := by
          rw [h2]; simp
        exact h3
      · rw [if_neg (by omega), List.getD_eq_default _ _ (by simp; omega),
          List.getD_eq_default _ _ (by omega)]

/-- Prefixes do not change the value of a wire that already exists. -/
theorem wireVal_prefix (y : Sp d) {L L' : List ℝ} {w : ℕ} (hp : L <+: L')
    (hw : w < d ∨ w - d < L.length) : wireVal y L' w = wireVal y L w := by
  unfold wireVal
  by_cases h : w < d
  · simp only [dif_pos h]
  · simp only [dif_neg h]
    obtain ⟨t, rfl⟩ := hp
    have h' : w - d < L.length := hw.resolve_left h
    rw [List.getD_append _ _ _ _ h']

theorem psi_raw (P : Prog m) (x : Sp d) (k : ℕ) {w : ℕ} (hw : w < d) (y : Sp d) :
    psi P x k w y = y ⟨w, hw⟩ := by
  unfold psi wireVal
  simp only [dif_pos hw]

theorem psi_zero (P : Prog m) (x : Sp d) (k : ℕ) {w : ℕ}
    (hw : ¬ (w < d ∨ w - d < wl P x k)) (y : Sp d) : psi P x k w y = 0 := by
  unfold psi wireVal
  have h1 : ¬ w < d := fun h => hw (Or.inl h)
  simp only [dif_neg h1]
  apply List.getD_eq_default
  rw [frozen_length_eq]
  exact le_of_not_gt fun h => hw (Or.inr h)

theorem psi_at_x (P : Prog m) (x : Sp d) (k w : ℕ) :
    psi P x k w x = wireVal x (run0 P x k).wires w := by
  unfold psi
  rw [run0_wires_eq_frozen]

theorem psi_eq_of_le (P : Prog m) (x : Sp d) {k M : ℕ} (h : k ≤ M) (w : ℕ)
    (hw : w < d ∨ w - d < wl P x k) : psi P x k w = psi P x M w := by
  funext y
  unfold psi
  have hl : (frozen P x y k).length = wl P x k := frozen_length_eq P x y k
  exact (wireVal_prefix y (frozen_prefix P x y h) (by rw [hl]; exact hw)).symm

theorem psi_succ_lin (P : Prog m) (x : Sp d) (k : ℕ) {c : Fin m → ℝ} {c0 : ℝ}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .lin c c0 args)
    (w : ℕ) (y : Sp d) :
    psi P x (k + 1) w y =
      if w = d + wl P x k then c0 + ∑ j, c j * psi P x k (args j) y else psi P x k w y := by
  unfold psi
  have hl : (frozen P x y k).length = wl P x k := frozen_length_eq P x y k
  rw [frozen_succ_lin P x y k hk hi, wireVal_append, hl]

theorem psi_succ_op (P : Prog m) (x : Sp d) (k : ℕ) {G : (Fin m → ℝ) → ℝ}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .op G args)
    (w : ℕ) (y : Sp d) :
    psi P x (k + 1) w y =
      if w = d + wl P x k then G (fun j => psi P x k (args j) y) else psi P x k w y := by
  unfold psi
  have hl : (frozen P x y k).length = wl P x k := frozen_length_eq P x y k
  rw [frozen_succ_op P x y k hk hi, wireVal_append, hl]

theorem psi_succ_some (P : Prog m) (x : Sp d) (k : ℕ) {b : Bool}
    (hk : (run0 P x k).out = some b) (w : ℕ) : psi P x (k + 1) w = psi P x k w := by
  funext y
  unfold psi
  rw [frozen_succ_some P x y k hk]

theorem psi_succ_test (P : Prog m) (x : Sp d) (k : ℕ) {Pr : (Fin m → ℝ) → Bool}
    {args : Fin m → ℕ} (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .test Pr args)
    (w : ℕ) : psi P x (k + 1) w = psi P x k w := by
  funext y
  unfold psi
  rw [frozen_succ_test P x y k hk hi]

theorem psi_succ_halt (P : Prog m) (x : Sp d) (k : ℕ) {b : Bool}
    (hk : (run0 P x k).out = none) (hi : P.instr (run0 P x k).hist = .halt b) (w : ℕ) :
    psi P x (k + 1) w = psi P x k w := by
  funext y
  unfold psi
  rw [frozen_succ_halt P x y k hk hi]

/-! ### Smoothness of the wire functions along the noise trace -/

/-- Every wire function of the first `k ≤ M` steps is `C⁵` at `x`. -/
theorem psi_contDiff (P : Prog m) (x : Sp d) (M : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hreg : Regular P x M K) : ∀ k ≤ M, ∀ w, ContDiffAt ℝ 5 (psi P x k w) x := by
  intro k
  induction k with
  | zero =>
    intro _ w
    by_cases hw : w < d
    · have hfun : psi P x 0 w = fun y : Sp d => y ⟨w, hw⟩ := funext fun y => psi_raw P x 0 hw y
      rw [hfun]
      fun_prop
    · have hfun : psi P x 0 w = fun _ : Sp d => 0 := by
        funext y
        have h0 : wl P x 0 = 0 := rfl
        exact psi_zero P x 0 (fun h => h.elim hw (fun h' => by omega)) y
      rw [hfun]
      exact contDiffAt_const
  | succ k ih =>
    intro hkM w
    have ihk : ∀ w, ContDiffAt ℝ 5 (psi P x k w) x := fun w => ih (by omega) w
    rcases hk : (run0 P x k).out with _ | b
    · cases hi : P.instr (run0 P x k).hist with
      | lin c c0 args =>
        by_cases hw : w = d + wl P x k
        · have hfun : psi P x (k + 1) w = fun y : Sp d => c0 + ∑ j, c j * psi P x k (args j) y := by
            funext y
            rw [psi_succ_lin P x k hk hi, if_pos hw]
          rw [hfun]
          exact contDiffAt_const.add (ContDiffAt.sum fun j _ => contDiffAt_const.mul (ihk _))
        · have hfun : psi P x (k + 1) w = psi P x k w :=
            funext fun y => by rw [psi_succ_lin P x k hk hi, if_neg hw]
          rw [hfun]
          exact ihk w
      | op G args =>
        by_cases hw : w = d + wl P x k
        · have hR := hreg.1 k (by omega) hk G args hi
          obtain ⟨hG6, -⟩ := hR
          have hK0 : 0 < K⁻¹ := inv_pos.2 (by linarith)
          have hGc : ContDiffAt ℝ 6 G (fun j => wireVal x (run0 P x k).wires (args j)) :=
            hG6.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hK0))
          have hv : (fun j => psi P x k (args j) x) = fun j => wireVal x (run0 P x k).wires (args j) :=
            funext fun j => psi_at_x P x k (args j)
          have hGc' : ContDiffAt ℝ 5 G (fun j => psi P x k (args j) x) := by
            rw [hv]; exact hGc.of_le (by norm_num)
          have hpi : ContDiffAt ℝ 5 (fun (y : Sp d) (j : Fin m) => psi P x k (args j) y) x :=
            contDiffAt_pi.2 fun j => ihk (args j)
          have hfun : psi P x (k + 1) w = fun y : Sp d => G (fun j => psi P x k (args j) y) := by
            funext y
            rw [psi_succ_op P x k hk hi, if_pos hw]
          rw [hfun]
          exact ContDiffAt.comp x hGc' hpi
        · have hfun : psi P x (k + 1) w = psi P x k w :=
            funext fun y => by rw [psi_succ_op P x k hk hi, if_neg hw]
          rw [hfun]
          exact ihk w
      | test Pr args =>
        rw [psi_succ_test P x k hk hi w]
        exact ihk w
      | halt b =>
        rw [psi_succ_halt P x k hk hi w]
        exact ihk w
    · rw [psi_succ_some P x k hk w]
      exact ihk w

/-! ### Taylor sums along the line -/

/-- The wire values of the arguments `args` of a step, along the line `ε ↦ x + ε • s`. -/
noncomputable def lineJ (P : Prog m) (x s : Sp d) (k : ℕ) (args : Fin m → ℕ) (ε : ℝ) :
    Fin m → ℝ :=
  fun j => psi P x k (args j) (x + ε • s)

theorem lineJ_zero (P : Prog m) (x s : Sp d) (k : ℕ) (args : Fin m → ℕ) :
    lineJ P x s k args 0 = fun j => psi P x k (args j) x := by
  funext j
  simp [lineJ]

/-- A `C⁵` function of the point, restricted to a line through `x`, is `C⁵` at `0`. -/
theorem line_contDiffAt {g : Sp d → ℝ} (x s : Sp d) (hg : ContDiffAt ℝ 5 g x) :
    ContDiffAt ℝ 5 (fun ε : ℝ => g (x + ε • s)) 0 := by
  have hf : ContDiffAt ℝ 5 (fun ε : ℝ => x + ε • s) 0 := by fun_prop
  have hg' : ContDiffAt ℝ 5 g ((fun ε : ℝ => x + ε • s) 0) := by simpa using hg
  exact hg'.comp 0 hf

theorem iteratedDeriv_affine_one (a b : ℝ) :
    iteratedDeriv 1 (fun ε : ℝ => a + ε * b) 0 = b := by
  rw [iteratedDeriv_one]
  have h : deriv (fun ε : ℝ => a + ε * b) = fun _ => b := by
    funext ε
    simp
  rw [h]

theorem iteratedDeriv_affine_two (a b : ℝ) {l : ℕ} (hl : 2 ≤ l) :
    iteratedDeriv l (fun ε : ℝ => a + ε * b) 0 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 + 1 := ⟨l - 2, by omega⟩
  have h1 : deriv (fun ε : ℝ => a + ε * b) = fun _ => b := by
    funext ε
    simp
  have h2 : deriv (fun _ : ℝ => b) = fun _ => 0 := by
    funext ε
    simp
  rw [iteratedDeriv_succ', iteratedDeriv_succ', h1, h2, iteratedDeriv_const]
  simp

/-- The degree-5 Taylor sum of a raw coordinate is its value plus its slope. -/
theorem tay_raw_fun (x s : Sp d) {w : ℕ} (hw : w < d) :
    tay x s (fun y : Sp d => y ⟨w, hw⟩) = x ⟨w, hw⟩ + s ⟨w, hw⟩ := by
  have hf : (fun ε : ℝ => (fun y : Sp d => y ⟨w, hw⟩) (x + ε • s)) =
      fun ε : ℝ => x ⟨w, hw⟩ + ε * s ⟨w, hw⟩ := by
    funext ε
    simp
  unfold tay
  rw [hf]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_affine_one, iteratedDeriv_affine_two _ _ (by norm_num : 2 ≤ 2),
    iteratedDeriv_affine_two _ _ (by norm_num : 2 ≤ 3),
    iteratedDeriv_affine_two _ _ (by norm_num : 2 ≤ 4),
    iteratedDeriv_affine_two _ _ (by norm_num : 2 ≤ 5)]
  simp

/-- The Taylor sum of a linear combination of `C⁵` functions. -/
theorem iteratedDeriv_fun_sum_smul {ι : Type*} [DecidableEq ι] (u : Finset ι) (c : ι → ℝ)
    (h : ι → ℝ → ℝ) {n : ℕ} (hu : ∀ j ∈ u, ContDiffAt ℝ n (h j) 0) :
    iteratedDeriv n (fun ε => ∑ j ∈ u, c j • h j ε) 0 = ∑ j ∈ u, c j • iteratedDeriv n (h j) 0 := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    rw [iteratedDeriv_fun_add ((hu a (Finset.mem_insert_self _ _)).const_smul (c a))
      (ContDiffAt.sum fun j hj => ((hu j (Finset.mem_insert_of_mem hj)).const_smul (c j)))]
    rw [iteratedDeriv_fun_const_smul (hu a (Finset.mem_insert_self _ _)),
      ih fun j hj => hu j (Finset.mem_insert_of_mem hj)]

/-- Taylor sums are affine in the function: `c₀ + ∑ c_j f_j`. -/
theorem tay_lin (x s : Sp d) {r : ℕ} (c0 : ℝ) (c : Fin r → ℝ) (f : Fin r → Sp d → ℝ)
    (hf : ∀ j, ContDiffAt ℝ 5 (f j) x) :
    tay x s (fun y => c0 + ∑ j, c j * f j y) = c0 + ∑ j, c j * tay x s (f j) := by
  unfold tay
  beta_reduce
  have hl : ∀ l ∈ Finset.range 6,
      iteratedDeriv l (fun ε : ℝ => c0 + ∑ j, c j * f j (x + ε • s)) 0 / (Nat.factorial l : ℝ) =
        (if l = 0 then c0 else 0) / (Nat.factorial l : ℝ) +
          ∑ j, c j * (iteratedDeriv l (fun ε : ℝ => f j (x + ε • s)) 0 / (Nat.factorial l : ℝ)) := by
    intro l hl
    have hl5 : l ≤ 5 := by have := Finset.mem_range.1 hl; omega
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simp
    · rw [if_neg (by omega), zero_div, zero_add, iteratedDeriv_const_add hpos]
      have hs := iteratedDeriv_fun_sum_smul Finset.univ c (fun j ε => f j (x + ε • s)) (n := l)
        (fun j _ => (line_contDiffAt x s (hf j)).of_le (by exact_mod_cast hl5))
      simp only [smul_eq_mul] at hs
      rw [hs, Finset.sum_div]
      simp only [mul_div_assoc]
  rw [Finset.sum_congr rfl hl, Finset.sum_add_distrib]
  congr 1
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_comm]
    simp only [Finset.mul_sum]


/-- The `l`-th derivative along the line is `l!` times the jet coefficient. -/
theorem deriv_eq_jet (P : Prog m) (x s : Sp d) {M k w : ℕ} (hkM : k ≤ M)
    (hEx : w < d ∨ w - d < wl P x k) (hsm : ContDiffAt ℝ 5 (psi P x k w) x) {l : ℕ} (hl : l ≤ 5) :
    iteratedDeriv l (fun ε : ℝ => psi P x k w (x + ε • s)) 0 =
      (Nat.factorial l : ℝ) * jetCoeff P x M w l s := by
  have hline := iteratedDeriv_line hsm (s := s) (l := l) (by exact_mod_cast hl)
  rw [hline, psi_eq_of_le P x hkM w hEx]
  have hl0 : (Nat.factorial l : ℝ) ≠ 0 := by positivity
  unfold jetCoeff
  field_simp
  rfl

/-- A power bound: `a^(12/l) ≤ J` gives `a ≤ (J^(1/12))^l`. -/
theorem abs_le_pow_of_rpow_le (a J : ℝ) {l : ℕ} (hl : 1 ≤ l) (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (h : a ^ ((12 : ℝ) / l) ≤ J) : a ≤ (J ^ ((1 : ℝ) / 12)) ^ l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  calc a = (a ^ ((12 : ℝ) / l)) ^ ((l : ℝ) / 12) := by
        rw [← Real.rpow_mul ha, show (12 : ℝ) / l * ((l : ℝ) / 12) = 1 by field_simp, Real.rpow_one]
    _ ≤ J ^ ((l : ℝ) / 12) := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h (by positivity)
    _ = (J ^ ((1 : ℝ) / 12)) ^ l := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hJ]
        congr 1
        ring

theorem z_pow_sq (J : ℝ) (hJ : 0 ≤ J) : ((J ^ ((1 : ℝ) / 12)) ^ 6) ^ 2 = J := by
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hJ]
  norm_num

theorem stepJ_nonneg (P : Prog m) (x s : Sp d) (M k : ℕ) : 0 ≤ stepJ P x s M k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

/-- Coefficient bound of a step: the `l`-th normalised derivative of an argument wire of step `k`
is at most `z_k ^ l`, where `z_k = stepJ_k ^ (1/12)`. -/
theorem coef_bound (P : Prog m) (x s : Sp d) {M k : ℕ} (hkM : k ≤ M)
    (hsm : ∀ w, ContDiffAt ℝ 5 (psi P x k w) x) {w : ℕ} (hw : w ∈ stepArgs P x k) {l : ℕ}
    (hl1 : 1 ≤ l) (hl5 : l ≤ 5) :
    |iteratedDeriv l (fun ε : ℝ => psi P x k w (x + ε • s)) 0 / (Nat.factorial l : ℝ)| ≤
      ((stepJ P x s M k) ^ ((1 : ℝ) / 12)) ^ l := by
  by_cases hEx : w < d ∨ w - d < wl P x k
  · rw [deriv_eq_jet P x s hkM hEx (hsm w) hl5]
    have hl0 : (Nat.factorial l : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hl0]
    have hterm : |jetCoeff P x M w l s| ^ ((12 : ℝ) / l) ≤ stepJ P x s M k := by
      unfold stepJ
      refine le_trans ?_ (Finset.single_le_sum (f := fun w' => ∑ l' ∈ Finset.Icc 1 5,
        |jetCoeff P x M w' l' s| ^ ((12 : ℝ) / l')) (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (abs_nonneg _) _) hw)
      exact Finset.single_le_sum (f := fun l' => |jetCoeff P x M w l' s| ^ ((12 : ℝ) / l'))
        (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_Icc.2 ⟨hl1, hl5⟩)
    exact abs_le_pow_of_rpow_le _ _ hl1 (abs_nonneg _) (stepJ_nonneg P x s M k) hterm
  · have hz : (fun ε : ℝ => psi P x k w (x + ε • s)) = fun _ => 0 :=
      funext fun ε => psi_zero P x k hEx _
    rw [hz, iteratedDeriv_const, if_neg (by omega : l ≠ 0), zero_div, abs_zero]
    exact pow_nonneg (Real.rpow_nonneg (stepJ_nonneg P x s M k) _) _

/-- Taylor sums: the value at `ε = 0` plus a correction bounded by `5 z` in the coefficients. -/
theorem tay_sub_bound (x s : Sp d) (f : Sp d → ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : ∀ l, 1 ≤ l → l ≤ 5 →
      |iteratedDeriv l (fun ε : ℝ => f (x + ε • s)) 0 / (Nat.factorial l : ℝ)| ≤ z ^ l) :
    |tay x s f - f x| ≤ 5 * z := by
  unfold tay
  rw [show (6 : ℕ) = 5 + 1 from rfl, Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (fun ε : ℝ => f (x + ε • s)) 0 / (Nat.factorial 0 : ℝ) = f x := by
    simp
  rw [h0, add_sub_cancel_right]
  calc |∑ i ∈ Finset.range 5, iteratedDeriv (i + 1) (fun ε : ℝ => f (x + ε • s)) 0 /
        (Nat.factorial (i + 1) : ℝ)|
      ≤ ∑ i ∈ Finset.range 5, |iteratedDeriv (i + 1) (fun ε : ℝ => f (x + ε • s)) 0 /
        (Nat.factorial (i + 1) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range 5, z := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi5 : i < 5 := Finset.mem_range.1 hi
        exact (hc (i + 1) (by omega) (by omega)).trans (pow_le_of_le_one hz0 hz1 (by omega))
    _ = 5 * z := by simp

/-- The operator fault of an `op` step is bounded by the local jet defect. -/
theorem opErr_abs_le (P : Prog m) (x s : Sp d) (M : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hreg : Regular P x M K) (hsm : ∀ k ≤ M, ∀ w, ContDiffAt ℝ 5 (psi P x k w) x)
    {k : ℕ} (hkM : k < M) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h5 : 5 * z * K < 1)
    (hc : ∀ w ∈ stepArgs P x k, ∀ l, 1 ≤ l → l ≤ 5 →
      |iteratedDeriv l (fun ε : ℝ => psi P x k w (x + ε • s)) 0 / (Nat.factorial l : ℝ)| ≤ z ^ l) :
    |opErr P x s M k| ≤ jetC * K * z ^ 6 := by
  have hJ0 : 0 ≤ jetC * K * z ^ 6 :=
    mul_nonneg (mul_nonneg (by unfold jetC; norm_num) (by linarith)) (pow_nonneg hz0 _)
  unfold opErr
  rw [if_pos hkM]
  rcases hk : (run0 P x k).out with _ | b
  · cases hi : P.instr (run0 P x k).hist with
    | op G args =>
      simp only
      obtain ⟨hG6, hGb⟩ := hreg.1 k hkM hk G args hi
      have hv : (fun j => psi P x k (args j) x) = fun j => wireVal x (run0 P x k).wires (args j) :=
        funext fun j => psi_at_x P x k (args j)
      have hφc : ContDiffAt ℝ 5 (lineJ P x s k args) 0 :=
        contDiffAt_pi.2 fun j => line_contDiffAt x s (hsm k hkM.le (args j))
      have hG' : ContDiffOn ℝ 6 G (Metric.ball (lineJ P x s k args 0) K⁻¹) := by
        rw [lineJ_zero, hv]; exact hG6
      have hGb' : ∀ y ∈ Metric.ball (lineJ P x s k args 0) K⁻¹, ∀ l, 1 ≤ l → l ≤ 6 →
          ‖iteratedFDeriv ℝ l G y‖ ≤ K := by
        rw [lineJ_zero, hv]; exact hGb
      have hcoef : ∀ l, 1 ≤ l → l ≤ 5 → ∀ j,
          |iteratedDeriv l (lineJ P x s k args) 0 j / (Nat.factorial l : ℝ)| ≤ z ^ l := by
        intro l hl1 hl5 j
        rw [iteratedDeriv_pi hφc (by exact_mod_cast hl5) j]
        exact hc (args j) (by simp only [stepArgs, hk, hi]; exact Finset.mem_image_of_mem args (Finset.mem_univ j)) l hl1 hl5
      have hvec : (∑ l ∈ Finset.range 6, ((Nat.factorial l : ℝ))⁻¹ •
          iteratedDeriv l (lineJ P x s k args) 0) = fun j => tay x s (psi P x k (args j)) := by
        funext j
        rw [Finset.sum_apply]
        unfold tay
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl5 : l ≤ 5 := by
          have := Finset.mem_range.1 hl; omega
        rw [Pi.smul_apply, smul_eq_mul, iteratedDeriv_pi hφc (by exact_mod_cast hl5) j,
          div_eq_inv_mul]
        rfl
      have hout : (∑ l ∈ Finset.range 6, iteratedDeriv l (G ∘ lineJ P x s k args) 0 /
          (Nat.factorial l : ℝ)) = tay x s (psi P x (k + 1) (d + wl P x k)) := by
        have hfun : G ∘ lineJ P x s k args = fun ε : ℝ => psi P x (k + 1) (d + wl P x k) (x + ε • s) := by
          funext ε
          show G (fun j => psi P x k (args j) (x + ε • s)) = psi P x (k + 1) (d + wl P x k) (x + ε • s)
          rw [psi_succ_op P x k hk hi, if_pos rfl]
        unfold tay
        rw [hfun]
      have key := jet_defect G (lineJ P x s k args) (by linarith) hz0 hz1 h5 hφc hG' hGb' hcoef
      rw [hvec, hout] at key
      rw [abs_sub_comm]
      exact key
    | lin c c0 args => simp [hJ0]
    | test Pr args => simp [hJ0]
    | halt b => simp [hJ0]
  · simp [hJ0]

/-- Partial sums of a nonnegative sequence vanishing after `M` are bounded by the sum up to `M`. -/
theorem sum_range_le_of_zero (f : ℕ → ℝ) (M : ℕ) (hf0 : ∀ k, 0 ≤ f k)
    (hzero : ∀ k, M ≤ k → f k = 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range M, f k := by
  rcases le_total n M with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _ => hf0 k)
  · rw [← Finset.sum_range_add_sum_Ico f h, Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_Ico.1 hk).1,
      add_zero]

/-! ### The faulty run follows the noise trace -/

theorem exec_succ' (P : Prog m) (x : Sp d) (eT : ℕ → Fin m → ℝ) (eA : ℕ → ℝ) (k : ℕ) :
    exec P x eT eA (k + 1) = pstep P x eT eA k (exec P x eT eA k) := rfl

theorem exec_succ_some' {P : Prog m} {x : Sp d} {eT : ℕ → Fin m → ℝ} {eA : ℕ → ℝ} {k : ℕ} {b : Bool}
    (h : (exec P x eT eA k).out = some b) : exec P x eT eA (k + 1) = exec P x eT eA k := by
  rw [exec_succ']
  simp only [pstep, h]

/-- The faulty run on `x + s` reproduces the noise run exactly on its history and outcome, and its
wire list carries the jet values `tay x s (psi k w)` of the noise wires. -/
theorem faulty_invariant (P : Prog m) (x s : Sp d) (M : ℕ)
    (hsm : ∀ k ≤ M, ∀ w, ContDiffAt ℝ 5 (psi P x k w) x) :
    ∀ k ≤ M, (exec P (x + s) (testErr P x s M) (opErr P x s M) k).hist = (run0 P x k).hist ∧
      (exec P (x + s) (testErr P x s M) (opErr P x s M) k).out = (run0 P x k).out ∧
      (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires.length = wl P x k ∧
      ∀ w, wireVal (x + s) (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires w =
        tay x s (psi P x k w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, rfl, rfl, fun w => ?_⟩
    by_cases hw : w < d
    · have hfun : psi P x 0 w = fun y : Sp d => y ⟨w, hw⟩ := funext fun y => psi_raw P x 0 hw y
      rw [hfun, tay_raw_fun]
      show wireVal (x + s) [] w = _
      unfold wireVal
      simp [hw]
    · have hfun : psi P x 0 w = fun _ : Sp d => (0 : ℝ) :=
        funext fun y => psi_zero P x 0 (fun h => h.elim hw (fun h' => by
          have h0 : wl P x 0 = 0 := rfl
          omega)) y
      rw [hfun]
      have h0 : tay x s (fun _ : Sp d => (0 : ℝ)) = 0 := by simp [tay]
      rw [h0]
      show wireVal (x + s) [] w = _
      unfold wireVal
      simp [hw]
  | succ k ih =>
    intro hkM
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    rcases hk : (run0 P x k).out with _ | b
    · have hk' : (exec P (x + s) (testErr P x s M) (opErr P x s M) k).out = none := h2.trans hk
      cases hi : P.instr (run0 P x k).hist with
      | lin c c0 args =>
        have hi' : P.instr (exec P (x + s) (testErr P x s M) (opErr P x s M) k).hist =
            .lin c c0 args := by rw [h1, hi]
        have hO : opErr P x s M k = 0 := by
          unfold opErr
          rw [if_pos (by omega)]
          simp [hk, hi]
        have hH : (run0 P x (k + 1)).hist = (run0 P x k).hist ++ [none] := by
          rw [run0_succ]
          simp [pstep, hk, hi]
        have hW : (exec P (x + s) (testErr P x s M) (opErr P x s M) (k + 1)).wires =
            (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires ++
              [c0 + ∑ j, c j * wireVal (x + s) (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires (args j)] := by
          rw [exec_succ']
          simp [pstep, hk', hi', hO]
        have hL : (run0 P x (k + 1)).wires = (run0 P x k).wires ++
            [c0 + ∑ j, c j * wireVal x (run0 P x k).wires (args j)] := run0_succ_lin P x k hk hi
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [exec_succ', hH]
          simp [pstep, hk', hk, hi', hi, h1]
        · rw [exec_succ', run0_succ]
          simp [pstep, hk', hk, hi', hi]
        · rw [hW, wl_eq_run0 P x (k + 1), hL]
          simp [List.length_append, h3.trans (wl_eq_run0 P x k)]
        · intro w
          rw [hW, wireVal_append, h3]
          by_cases hw : w = d + wl P x k
          · rw [if_pos hw]
            have hfun : psi P x (k + 1) w = fun y : Sp d => c0 + ∑ j, c j * psi P x k (args j) y :=
              funext fun y => by rw [psi_succ_lin P x k hk hi, if_pos hw]
            have hT := tay_lin x s c0 c (fun j => psi P x k (args j))
              (fun j => hsm k (by omega) (args j))
            beta_reduce at hT
            rw [hfun, hT]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            rw [h4 (args j)]
          · rw [if_neg hw, h4 w]
            have hfun : psi P x (k + 1) w = psi P x k w :=
              funext fun y => by rw [psi_succ_lin P x k hk hi, if_neg hw]
            rw [hfun]
      | op G args =>
        have hi' : P.instr (exec P (x + s) (testErr P x s M) (opErr P x s M) k).hist =
            .op G args := by rw [h1, hi]
        have hO : opErr P x s M k = tay x s (psi P x (k + 1) (d + wl P x k)) -
            G (fun j => tay x s (psi P x k (args j))) := by
          unfold opErr
          rw [if_pos (by omega)]
          simp [hk, hi]
        have hH : (run0 P x (k + 1)).hist = (run0 P x k).hist ++ [none] := by
          rw [run0_succ]
          simp [pstep, hk, hi]
        have hW : (exec P (x + s) (testErr P x s M) (opErr P x s M) (k + 1)).wires =
            (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires ++
              [G (fun j => wireVal (x + s) (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires (args j)) +
                opErr P x s M k] := by
          rw [exec_succ']
          simp [pstep, hk', hi']
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [exec_succ', hH]
          simp [pstep, hk', hk, hi', hi, h1]
        · rw [exec_succ', run0_succ]
          simp [pstep, hk', hk, hi', hi]
        · have hL : (run0 P x (k + 1)).wires = (run0 P x k).wires ++
              [G (fun j => wireVal x (run0 P x k).wires (args j))] := run0_succ_op P x k hk hi
          rw [hW, wl_eq_run0 P x (k + 1), hL]
          simp [List.length_append, h3.trans (wl_eq_run0 P x k)]
        · intro w
          rw [hW, wireVal_append, h3]
          by_cases hw : w = d + wl P x k
          · rw [if_pos hw, hO]
            simp only [h4]
            rw [hw]
            ring
          · rw [if_neg hw, h4 w]
            have hfun : psi P x (k + 1) w = psi P x k w :=
              funext fun y => by rw [psi_succ_op P x k hk hi, if_neg hw]
            rw [hfun]
      | test Pr args =>
        have hTe : ∀ j, testErr P x s M k j = wireVal x (run0 P x k).wires (args j) -
            tay x s (psi P x k (args j)) := by
          intro j
          unfold testErr
          rw [if_pos (by omega)]
          simp [hk, hi]
        have hT' : ∀ j, wireVal (x + s) (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires (args j) +
            testErr P x s M k j = wireVal x (run0 P x k).wires (args j) := by
          intro j
          rw [h4 (args j), hTe j]
          ring
        have hi' : P.instr (exec P (x + s) (testErr P x s M) (opErr P x s M) k).hist =
            .test Pr args := by rw [h1, hi]
        have hWe : (exec P (x + s) (testErr P x s M) (opErr P x s M) (k + 1)).wires =
            (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires := by
          rw [exec_succ']
          simp [pstep, hk', hi']
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [exec_succ', run0_succ]
          simp [pstep, hk', hk, hi', hi, h1, hT']
        · rw [exec_succ', run0_succ]
          simp [pstep, hk', hk, hi', hi]
        · rw [hWe, h3, wl_eq_run0 P x (k + 1), run0_succ_test P x k hk hi, wl_eq_run0 P x k]
        · intro w
          rw [hWe, psi_succ_test P x k hk hi w]
          exact h4 w
      | halt b =>
        have hi' : P.instr (exec P (x + s) (testErr P x s M) (opErr P x s M) k).hist =
            .halt b := by rw [h1, hi]
        have hWe : (exec P (x + s) (testErr P x s M) (opErr P x s M) (k + 1)).wires =
            (exec P (x + s) (testErr P x s M) (opErr P x s M) k).wires := by
          rw [exec_succ']
          simp [pstep, hk', hi']
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [exec_succ', run0_succ]
          simp [pstep, hk', hk, hi', hi, h1]
        · rw [exec_succ', run0_succ]
          simp [pstep, hk', hk, hi', hi]
        · rw [hWe, h3, wl_eq_run0 P x (k + 1), run0_succ_halt P x k hk hi, wl_eq_run0 P x k]
        · intro w
          rw [hWe, psi_succ_halt P x k hk hi w]
          exact h4 w
    · have hE := exec_succ_some' (eT := testErr P x s M) (eA := opErr P x s M) (h2.trans hk)
      have hR := run0_succ_some P x k hk
      have hwl : wl P x (k + 1) = wl P x k := by
        rw [wl_eq_run0, wl_eq_run0, hR]
      refine ⟨?_, ?_, ?_, fun w => ?_⟩
      · rw [hE, hR, h1]
      · rw [hE, hR, h2]
      · rw [hE, hwl, h3]
      · rw [hE, psi_succ_some P x k hk w]
        exact h4 w

end SimJ4

variable {d m : ℕ}

open SimJ4 in
theorem simulate (P : Prog m) (x s : Sp d) (M : ℕ) {K τ θ : ℝ} (hK : 1 ≤ K)
    (hreg : Regular P x M K) (hhalt : (run0 P x M).out = some false)
    (hθ : jetSum P x s M ≤ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : 5 * θ ^ ((1 : ℝ) / 12) ≤ τ) (h2 : 5 * θ ^ ((1 : ℝ) / 12) * K < 1)
    (h3 : jetC * K * Real.sqrt θ ≤ τ) :
    ¬ RobustAlarm P (x + s) τ := by
  intro hR
  have hsm : ∀ k ≤ M, ∀ w, ContDiffAt ℝ 5 (psi P x k w) x := psi_contDiff P x M hK hreg
  have hτ0 : 0 ≤ τ := le_trans (by positivity) h1
  have hJle : ∀ k < M, stepJ P x s M k ≤ θ := fun k hk =>
    le_trans (Finset.single_le_sum (f := fun k' => stepJ P x s M k') (fun k' _ => stepJ_nonneg P x s M k')
      (Finset.mem_range.2 hk)) hθ
  have hzle : ∀ k < M, (stepJ P x s M k) ^ ((1 : ℝ) / 12) ≤ θ ^ ((1 : ℝ) / 12) := fun k hk =>
    Real.rpow_le_rpow (stepJ_nonneg P x s M k) (hJle k hk) (by norm_num)
  have hz1 : ∀ k < M, (stepJ P x s M k) ^ ((1 : ℝ) / 12) ≤ 1 := fun k hk =>
    (hzle k hk).trans (Real.rpow_le_one hθ0 hθ1 (by norm_num))
  have hz0 : ∀ k, 0 ≤ (stepJ P x s M k) ^ ((1 : ℝ) / 12) := fun k =>
    Real.rpow_nonneg (stepJ_nonneg P x s M k) _
  have h5' : ∀ k < M, 5 * ((stepJ P x s M k) ^ ((1 : ℝ) / 12)) * K < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hzle k hk) (by norm_num))
      (by linarith)) h2
  have hT : ∀ k j, |testErr P x s M k j| ≤ τ := by
    intro k j
    unfold testErr
    by_cases hkM : k < M
    · rw [if_pos hkM]
      rcases hk : (run0 P x k).out with _ | b
      · cases hi : P.instr (run0 P x k).hist with
        | test Pr args =>
          have hmem : args j ∈ stepArgs P x k := by
            simp only [stepArgs, hk, hi]
            exact Finset.mem_image_of_mem args (Finset.mem_univ j)
          have hb := tay_sub_bound x s (psi P x k (args j)) (hz0 k) (hz1 k hkM)
            (fun l hl1 hl5 => coef_bound P x s hkM.le (fun w => hsm k hkM.le w) hmem hl1 hl5)
          dsimp only
          rw [← psi_at_x P x k (args j), abs_sub_comm]
          have hz := hzle k hkM
          exact le_trans hb (by linarith)
        | lin c c0 args => simp [hτ0]
        | op G args => simp [hτ0]
        | halt b => simp [hτ0]
      · simp [hτ0]
    · simp [hkM, hτ0]
  have hA : ∀ n, ∑ k ∈ Finset.range n, opErr P x s M k ^ 2 ≤ τ ^ 2 := by
    intro n
    have hsq : ∀ k ∈ Finset.range M, opErr P x s M k ^ 2 ≤ (jetC * K) ^ 2 * stepJ P x s M k := by
      intro k hk
      have hk' : k < M := Finset.mem_range.1 hk
      have hab := opErr_abs_le P x s M hK hreg hsm hk' (hz0 k) (hz1 k hk') (h5' k hk')
        (fun w hw l hl1 hl5 => coef_bound P x s hk'.le (fun w' => hsm k hk'.le w') hw hl1 hl5)
      rw [← sq_abs]
      calc |opErr P x s M k| ^ 2 ≤ (jetC * K * ((stepJ P x s M k) ^ ((1 : ℝ) / 12)) ^ 6) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ = (jetC * K) ^ 2 * stepJ P x s M k := by
            rw [mul_pow (jetC * K), z_pow_sq _ (stepJ_nonneg P x s M k)]
    calc ∑ k ∈ Finset.range n, opErr P x s M k ^ 2
        ≤ ∑ k ∈ Finset.range M, opErr P x s M k ^ 2 :=
          sum_range_le_of_zero (fun k => opErr P x s M k ^ 2) M (fun k => sq_nonneg _)
            (fun k hk => by
              unfold opErr
              rw [if_neg (by omega)]
              simp) n
      _ ≤ ∑ k ∈ Finset.range M, (jetC * K) ^ 2 * stepJ P x s M k := Finset.sum_le_sum hsq
      _ = (jetC * K) ^ 2 * jetSum P x s M := by rw [← Finset.mul_sum]; rfl
      _ ≤ (jetC * K) ^ 2 * θ := mul_le_mul_of_nonneg_left hθ (sq_nonneg _)
      _ = (jetC * K * Real.sqrt θ) ^ 2 := by rw [mul_pow (jetC * K), Real.sq_sqrt hθ0]
      _ ≤ τ ^ 2 := pow_le_pow_left₀
          (mul_nonneg (mul_nonneg (by unfold jetC; norm_num) (by linarith)) (Real.sqrt_nonneg _)) h3 2
  have hinv := faulty_invariant P x s M hsm M le_rfl
  have hout : (exec P (x + s) (testErr P x s M) (opErr P x s M) M).out = some false := by
    rw [hinv.2.1, hhalt]
  exact hR (testErr P x s M) (opErr P x s M) ⟨hT, fun n => hA n⟩ M hout

end GwExponent
