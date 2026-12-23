-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusIdx

/-!
# Values inside one block of the torus-graded circuit (package `TorusBlock`)

Source: DEBORDER.md Construction 2.2: `(α a + β b)^{(q)} = α a^{(q)} + β b^{(q)}`,
`(a × b)^{(q)} = ∑_{q'=0}^{q} a^{(q')} × b^{(q-q')}` ("sums by chains of + gates"). In the `Circ` model `add` has no
coefficients. Layout in `TorusDefs`.

Statements (any interpretation whose `add` is the `+` of an additive commutative monoid, e.g. `polyI`, `polI j`,
`realI y`; `pre := I.pre (grGates C1 ω Q) (grB Q · t)` = the values before block `t`):
* `torus_block_mul`: if gate `t` of `C1` is `mul a b` and `q ≤ Q`, gate `grRes Q t q` has value
  `∑_{l ≤ q} I.mul (opd pre a^(l)) (opd pre b^(q-l))`.
* `torus_block_add`: if gate `t` of `C1` is `add a b`, it has value `opd pre a^(q) + opd pre b^(q)`.

Proof plan. Write `B = grB Q`, `base = B t + q q`, `gs = grGates C1 ω Q`.
1. Gate at `base + r` (`r ≤ 2q`): `torus_getElem_grGates` (`q q + r < B` from `q ≤ Q`) and `grGate` with
   `Nat.sqrt (q q + r) = q` (`torus_sqrt_block`), `q q + r - q q = r` (`Nat.add_sub_cancel_left`).
2. Products (`l ≤ q`): `Interp.val_eq_step` (`List.getElem_of_getElem?` from 1, index `< gs.length` by
   `torus_length_grGates`), `Interp.step`; operands are read at `I.pre gs (base + l)`, which by
   `torus_grOpd_stable` (`B t ≤ base + l`) equals the reading at `I.pre gs (B t)`.
3. Partial sums: claim `I.val gs (base + q + l) = ∑_{l' ≤ l} m_{l'}` for `1 ≤ l ≤ q`, induction on `l`
   (`Nat.le_induction`); the operands are `gate (base)` (`l = 1`) or `gate (base + q + l - 1)` and `gate (base + l)`,
   read by `Interp.opd_pre_gate` (indices `<` the current one), `hadd`, `Finset.sum_range_succ`.
   `q = 0`: the result position `base + 0` is the product `m_0` (`Finset.sum_range_one`).
   `q ≥ 1`: `grRes Q t q = base + q + q` and the claim at `l = q`.
4. `add` case: position `base + 2q`, `grGate`'s `add` branch (`r = 2q`), `Interp.step`, `torus_grOpd_stable`, `hadd`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*}

/-- A position `q * q + r` with `r ≤ 2q` and `q ≤ Q` lies inside a block of `grB Q` gates. -/
private theorem pos_lt_grB {Q q r : ℕ} (hq : q ≤ Q) (hr : r ≤ 2 * q) : q * q + r < grB Q := by
  unfold grB
  nlinarith [Nat.mul_le_mul hq hq]

/-- The value of gate `k` is computed from its entry `g` in the gate list (`Interp.val_eq_step`). -/
private theorem val_of_getElem? {V : Type*} (I : Interp ι V) (gs : List (Gate ι)) {k : ℕ} {g : Gate ι}
    (h : gs[k]? = some g) : I.val gs k = I.step (I.pre gs k) g := by
  have hk : k < gs.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  rw [Interp.val_eq_step I gs hk]
  rw [List.getElem?_eq_getElem hk] at h
  rw [Option.some.inj h]

/-- Gate at position `q * q + l` (`l ≤ q`) of the block of a `mul` gate: the product `a^(l) × b^(q-l)`. -/
private theorem grGate_mul_head (C1 : Circuit ι) (ω : ι → ℕ) (Q t : ℕ) {a b : Opd ι}
    (hg : C1.gates[t]? = some (.mul a b)) {q l : ℕ} (hl : l ≤ q) :
    grGate C1 ω Q t (q * q + l) = .mul (grOpd ω Q t a l) (grOpd ω Q t b (q - l)) := by
  have hsq : Nat.sqrt (q * q + l) = q := torus_sqrt_block (by omega)
  simp [grGate, hg, hsq, hl]

/-- Gate at position `q * q + r` (`q < r ≤ 2q`) of the block of a `mul` gate: a partial-sum step `+`. -/
private theorem grGate_mul_sum (C1 : Circuit ι) (ω : ι → ℕ) (Q t : ℕ) {a b : Opd ι}
    (hg : C1.gates[t]? = some (.mul a b)) {q r : ℕ} (hqr : q < r) (hr : r ≤ 2 * q) :
    grGate C1 ω Q t (q * q + r) =
      .add (.gate (if r = q + 1 then grB Q * t + q * q else grB Q * t + (q * q + r) - 1))
        (.gate (grB Q * t + q * q + (r - q))) := by
  have hsq : Nat.sqrt (q * q + r) = q := torus_sqrt_block hr
  have hnot : ¬ r ≤ q := by omega
  simp [grGate, hg, hsq, hnot]

/-- Gate at position `q * q + 2q` of the block of an `add` gate: `a^(q) + b^(q)`. -/
private theorem grGate_add_head (C1 : Circuit ι) (ω : ι → ℕ) (Q t : ℕ) {a b : Opd ι}
    (hg : C1.gates[t]? = some (.add a b)) (q : ℕ) :
    grGate C1 ω Q t (q * q + 2 * q) = .add (grOpd ω Q t a q) (grOpd ω Q t b q) := by
  have hsq : Nat.sqrt (q * q + 2 * q) = q := torus_sqrt_block le_rfl
  simp [grGate, hg, hsq]

/-- Products of the block of a `mul` gate: position `q * q + l` (`l ≤ q`) holds `a^(l) × b^(q-l)`. -/
private theorem block_mul_prod {V : Type*} (I : Interp ι V) (C1 : Circuit ι) (ω : ι → ℕ) {Q t q l : ℕ}
    (hq : q ≤ Q)
    (ht : t < C1.size) {a b : Opd ι} (hg : C1.gates[t]? = some (.mul a b)) (hl : l ≤ q) :
    I.val (grGates C1 ω Q) (grB Q * t + (q * q + l)) =
      I.mul (I.opd (I.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t a l))
        (I.opd (I.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t b (q - l))) := by
  have hget := torus_getElem_grGates C1 ω Q ht (pos_lt_grB (r := l) hq (by omega))
  rw [val_of_getElem? I _ hget, grGate_mul_head C1 ω Q t hg hl]
  simp only [Interp.step]
  have hN : grB Q * t ≤ grB Q * t + (q * q + l) := Nat.le_add_right _ _
  rw [torus_grOpd_stable I (grGates C1 ω Q) ω (le_trans hl hq) hN a,
    torus_grOpd_stable I (grGates C1 ω Q) ω (le_trans (Nat.sub_le q l) hq) hN b]

/-- Partial sums of the block of a `mul` gate: if the products `m l` sit at `q * q + l`, the partial sum
`s_{n+1}` sits at `q * q + (q + (n + 1))` for `n + 1 ≤ q`. -/
private theorem block_mul_partial {V : Type*} [AddCommMonoid V] (I : Interp ι V)
    (hadd : ∀ x y, I.add x y = x + y) (C1 : Circuit ι) (ω : ι → ℕ) {Q t q : ℕ} (hq : q ≤ Q)
    (ht : t < C1.size) {a b : Opd ι} (hg : C1.gates[t]? = some (.mul a b)) (m : ℕ → V)
    (hm : ∀ l, l ≤ q → I.val (grGates C1 ω Q) (grB Q * t + (q * q + l)) = m l) :
    ∀ n, n + 1 ≤ q →
      I.val (grGates C1 ω Q) (grB Q * t + (q * q + (q + (n + 1)))) = ∑ l ∈ range (n + 2), m l := by
  intro n
  induction n with
  | zero =>
    intro h1
    have hget := torus_getElem_grGates C1 ω Q ht (pos_lt_grB (r := q + (0 + 1)) hq (by omega))
    have hr1 : q + (0 + 1) = q + 1 := by omega
    rw [val_of_getElem? I _ hget, grGate_mul_sum C1 ω Q t hg (q := q) (r := q + (0 + 1)) (by omega) (by omega)]
    simp only [hr1, ↓reduceIte]
    simp only [Interp.step]
    have hk1 : grB Q * t + q * q < grB Q * t + (q * q + (q + (0 + 1))) := by omega
    have hk2 : grB Q * t + q * q + (q + (0 + 1) - q) < grB Q * t + (q * q + (q + (0 + 1))) := by omega
    simp only [Interp.opd_pre_gate, hk1, hk2, ↓reduceIte]
    have h0 := hm 0 (Nat.zero_le _)
    rw [Nat.add_zero] at h0
    have e2 : grB Q * t + q * q + (q + (0 + 1) - q) = grB Q * t + (q * q + 1) := by omega
    rw [h0, e2, hadd, hm 1 h1]
    simp [Finset.sum_range_succ]
  | succ n ih =>
    intro h
    have hget := torus_getElem_grGates C1 ω Q ht (pos_lt_grB (r := q + (n + 1 + 1)) hq (by omega))
    have hr1 : ¬ (q + (n + 1 + 1) = q + 1) := by omega
    rw [val_of_getElem? I _ hget,
      grGate_mul_sum C1 ω Q t hg (q := q) (r := q + (n + 1 + 1)) (by omega) (by omega)]
    simp only [hr1, ↓reduceIte]
    simp only [Interp.step]
    have hk1 : grB Q * t + (q * q + (q + (n + 1 + 1))) - 1 < grB Q * t + (q * q + (q + (n + 1 + 1))) := by
      omega
    have hk2 : grB Q * t + q * q + (q + (n + 1 + 1) - q) < grB Q * t + (q * q + (q + (n + 1 + 1))) := by
      omega
    simp only [Interp.opd_pre_gate, hk1, hk2, ↓reduceIte]
    have e1 : grB Q * t + (q * q + (q + (n + 1 + 1))) - 1 = grB Q * t + (q * q + (q + (n + 1))) := by omega
    have e2 : grB Q * t + q * q + (q + (n + 1 + 1) - q) = grB Q * t + (q * q + (n + 1 + 1)) := by omega
    rw [e1, e2, hadd, ih (by omega), hm (n + 1 + 1) (by omega)]
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Finset.sum_range_succ _ (n + 2)]

theorem torus_block_mul {V : Type*} [AddCommMonoid V] (I : Interp ι V) (hadd : ∀ x y, I.add x y = x + y)
    (C1 : Circuit ι) (ω : ι → ℕ) {Q t q : ℕ} (hq : q ≤ Q) (ht : t < C1.size) {a b : Opd ι}
    (hg : C1.gates[t]? = some (.mul a b)) :
    I.val (grGates C1 ω Q) (grRes Q t q) =
      ∑ l ∈ range (q + 1), I.mul (I.opd (I.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t a l))
        (I.opd (I.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t b (q - l))) := by
  have hm : ∀ l, l ≤ q → I.val (grGates C1 ω Q) (grB Q * t + (q * q + l)) =
      I.mul (I.opd (I.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t a l))
        (I.opd (I.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t b (q - l))) :=
    fun l hl => block_mul_prod I C1 ω hq ht hg hl
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · have e : grRes Q t 0 = grB Q * t + (0 * 0 + 0) := by simp [grRes]
    rw [e, hm 0 le_rfl]
    simp
  · obtain ⟨n, hn⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    have key := block_mul_partial I hadd C1 ω hq ht hg _ hm n (by omega)
    have e : grRes Q t q = grB Q * t + (q * q + (q + (n + 1))) := by
      rw [grRes, show q + (n + 1) = 2 * q by omega]
    rw [e, key, show n + 2 = q + 1 by omega]

theorem torus_block_add {V : Type*} [AddCommMonoid V] (I : Interp ι V) (hadd : ∀ x y, I.add x y = x + y)
    (C1 : Circuit ι) (ω : ι → ℕ) {Q t q : ℕ} (hq : q ≤ Q) (ht : t < C1.size) {a b : Opd ι}
    (hg : C1.gates[t]? = some (.add a b)) :
    I.val (grGates C1 ω Q) (grRes Q t q) =
      I.opd (I.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t a q) +
        I.opd (I.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t b q) := by
  have hget := torus_getElem_grGates C1 ω Q ht (pos_lt_grB (r := 2 * q) hq le_rfl)
  have hN : grB Q * t ≤ grB Q * t + (q * q + 2 * q) := Nat.le_add_right _ _
  rw [grRes, val_of_getElem? I _ hget, grGate_add_head C1 ω Q t hg q]
  simp only [Interp.step]
  rw [torus_grOpd_stable I (grGates C1 ω Q) ω hq hN a, torus_grOpd_stable I (grGates C1 ω Q) ω hq hN b, hadd]

end GwExponent.Algebra
