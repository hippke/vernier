-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q9: a kernel-evaluable checker for UPPER bounds of the population power and its soundness
(the mirror image of Q5's lower-bound checker).

All quantities are natural numbers read as fixed-point reals with rounding in the safe direction:
Poisson weights at scale `sX = 2^192` (rounded down), `τ^i/i!` and their partial sums at `sQ = 2^128`
(rounded up), `exp(-τ) ≤ Ehi/2^128`, the accumulated sum at `2^448` (rounded down).

`UBnd J t λ = 1 - Gsum (λ/2) (t/2) J`, `Gsum μ τ n = Σ_{i<n} p_i(μ) (1 - e^{-τ} Σ_{l<i+2} τ^l/l!)`;
a lower bound of `Gsum` is an upper bound of `UBnd`, hence of the noncentral tail.
-/
import GwQ9.UBnd

open Real Finset GwQ1

set_option exponentiation.threshold 2048

namespace GwQ9

/-! ## The computable checker -/

/-- Binary powering with rounding DOWN at scale `s` (fuel `n`); returns `0` if the fuel does not
suffice (sound, see `powDown_sound`). -/
def powDown (s n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ m acc => cond (Nat.beq m 0) acc 0)
    (fun _ ih b m acc => ih (Nat.div (Nat.mul b b) s) (Nat.div m 2)
      (cond (Nat.beq (Nat.mod m 2) 1) (Nat.div (Nat.mul acc b) s) acc)) n

/-- The Poisson loop of one node. State: index `j`, `x ≤ p_j(μ)·sX`, `u ≥ τ^{j+1}/(j+1)!·sQ`,
`P ≥ Σ_{l<j+2} τ^l/l!·sQ`, accumulated lower bound `acc` (scale `sX·h`, `h = sQ²`). -/
def loopU (h a B E tn td n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ acc => acc)
    (fun _ ih j x u P acc =>
      let u' := Nat.succ (Nat.div (Nat.mul u tn) (Nat.mul td (Nat.add j 2)))
      ih (Nat.succ j) (Nat.div (Nat.mul x a) (Nat.mul B (Nat.succ j))) u' (Nat.add P u')
        (Nat.add acc (Nat.mul x (Nat.sub h (Nat.mul E P))))) n

/-- `sumR f s n = f s + f (s+1) + … + f (s+n-1)`. -/
def sumR (f : ℕ → ℕ) (s n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih s => Nat.add (f s) (ih (Nat.succ s))) n s

@[irreducible] def sX : ℕ := Nat.pow 2 192
@[irreducible] def sQ : ℕ := Nat.pow 2 128
@[irreducible] def sH : ℕ := Nat.pow 2 256
/-- `El / 2^192 = 1 - 2^{-40} ≤ exp(-2^{-40})`. -/
def El : ℕ := 6277101735386680763835789423207666416102355444464034512896 - 5708990770823839524233143877797980545530986496
/-- Upper bound of `exp(-τ)·2^128`, `τ = 6.638352`. -/
def Ehi : ℕ := 445491890329777794580076461522016401
/-- `τ = tN/tD`. -/
def tN : ℕ := 6638352
def tD : ℕ := 1000000

/-- Value of node `k` of `M` for `μ_k = Kn (M⁴ + 6M²k² + k⁴)/(Kd M⁴)` and Poisson truncation `J`. -/
def nodeU (Kn Kd M J k : ℕ) : ℕ :=
  let a := Kn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4)
  let B := Kd * M ^ 4
  let u1 := sQ * tN / tD + 1
  loopU sH a B Ehi tN tD J 0 (powDown sX 50 El (a * 2 ^ 40 / B + 1) sX) u1 (sQ + u1) 0

/-! ## Elementary fixed-point facts -/

lemma le_div_succ (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
  have h : (n : ℝ) < d * ((n / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  exact h.le

lemma div_le_div' (n d : ℕ) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le

lemma powDown_zero (s b m acc : ℕ) : powDown s 0 b m acc = cond (Nat.beq m 0) acc 0 := rfl

lemma powDown_succ (s n b m acc : ℕ) : powDown s (n + 1) b m acc =
    powDown s n (b * b / s) (m / 2) (cond (Nat.beq (m % 2) 1) (acc * b / s) acc) := rfl

/-- **Soundness of `powDown`.** -/
theorem powDown_sound {s : ℕ} (hs : 0 < s) : ∀ (n b m acc : ℕ) {σ z : ℝ}, 0 ≤ σ → 0 ≤ z →
    (b : ℝ) / s ≤ exp (-σ) → (acc : ℝ) / s ≤ z →
    (powDown s n b m acc : ℝ) / s ≤ z * exp (-(σ * m)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  intro n
  induction n with
  | zero =>
    intro b m acc σ z _ hz _ hacc
    rw [powDown_zero]
    by_cases hm : m = 0
    · subst hm
      have : Nat.beq 0 0 = true := rfl
      rw [this, Bool.cond_true]
      simpa using hacc
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have : Nat.beq (m' + 1) 0 = false := rfl
      rw [this, Bool.cond_false]
      simp only [Nat.cast_zero, zero_div]
      exact mul_nonneg hz (Real.exp_pos _).le
  | succ n ih =>
    intro b m acc σ z hσ hz hb hacc
    rw [powDown_succ]
    have hm : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod m 2
      exact_mod_cast this.symm
    have hb0 : (0 : ℝ) ≤ (b : ℝ) / s := by positivity
    have hb' : ((b * b / s : ℕ) : ℝ) / s ≤ exp (-(2 * σ)) := by
      have he : exp (-(2 * σ)) = exp (-σ) * exp (-σ) := by rw [← Real.exp_add]; ring_nf
      have h2 : (b : ℝ) / s * ((b : ℝ) / s) = ((b * b : ℕ) : ℝ) / s / s := by
        push_cast; field_simp
      rw [he]
      calc ((b * b / s : ℕ) : ℝ) / s ≤ ((b * b : ℕ) : ℝ) / s / s :=
            div_le_div_of_nonneg_right (div_le_div' _ _) hs'.le
        _ = (b : ℝ) / s * ((b : ℝ) / s) := h2.symm
        _ ≤ exp (-σ) * exp (-σ) := mul_le_mul hb hb hb0 (Real.exp_pos _).le
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have hc : Nat.beq (m % 2) 1 = false := by rw [h0]; rfl
      rw [hc, Bool.cond_false]
      have key := ih (b * b / s) (m / 2) acc (σ := 2 * σ) (z := z) (by linarith) hz hb' hacc
      have heq : exp (-(σ * m)) = exp (-(2 * σ * ((m / 2 : ℕ) : ℝ))) := by
        congr 1; rw [hm, h0]; push_cast; ring
      rw [heq]; exact key
    · have hc : Nat.beq (m % 2) 1 = true := by rw [h1]; rfl
      rw [hc, Bool.cond_true]
      have hacc0 : (0 : ℝ) ≤ (acc : ℝ) / s := by positivity
      have hz' : ((acc * b / s : ℕ) : ℝ) / s ≤ z * exp (-σ) := by
        have h2 : (acc : ℝ) / s * ((b : ℝ) / s) = ((acc * b : ℕ) : ℝ) / s / s := by
          push_cast; field_simp
        calc ((acc * b / s : ℕ) : ℝ) / s ≤ ((acc * b : ℕ) : ℝ) / s / s :=
              div_le_div_of_nonneg_right (div_le_div' _ _) hs'.le
          _ = (acc : ℝ) / s * ((b : ℝ) / s) := h2.symm
          _ ≤ z * exp (-σ) := mul_le_mul hacc hb hb0 hz
      have key := ih (b * b / s) (m / 2) (acc * b / s) (σ := 2 * σ) (z := z * exp (-σ))
        (by linarith) (mul_nonneg hz (Real.exp_pos _).le) hb' hz'
      have heq : exp (-(σ * m)) = exp (-σ) * exp (-(2 * σ * ((m / 2 : ℕ) : ℝ))) := by
        rw [← Real.exp_add]; congr 1; rw [hm, h1]; push_cast; ring
      rw [heq, ← mul_assoc]; exact key

/-! ## The Poisson loop -/

/-- `Gsum μ τ n = Σ_{i<n} p_i(μ) (1 - e^{-τ} Σ_{l<i+2} τ^l/l!)`. -/
noncomputable def Gsum (μ τ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, poisW μ i * (1 - exp (-τ) * ∑ l ∈ range (i + 2), τ ^ l / (l.factorial : ℝ))

lemma poisW_succ (μ : ℝ) (j : ℕ) : poisW μ (j + 1) = poisW μ j * μ / ((j + 1 : ℕ) : ℝ) := by
  unfold poisW
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

lemma tau_succ' (τ : ℝ) (j : ℕ) :
    τ ^ (j + 2) / ((j + 2).factorial : ℝ) = τ ^ (j + 1) / ((j + 1).factorial : ℝ) * τ / ((j + 2 : ℕ) : ℝ) := by
  rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

lemma loopU_zero (h a B E tn td j x u P acc : ℕ) : loopU h a B E tn td 0 j x u P acc = acc := rfl

lemma loopU_succ (h a B E tn td n j x u P acc : ℕ) : loopU h a B E tn td (n + 1) j x u P acc =
    loopU h a B E tn td n (j + 1) (x * a / (B * (j + 1))) (u * tn / (td * (j + 2)) + 1)
      (P + (u * tn / (td * (j + 2)) + 1)) (acc + x * (h - E * P)) := rfl

/-- **Soundness of the Poisson loop.** -/
theorem loopU_sound {sx q a B E tn td : ℕ} (hsx : 0 < sx) (hq : 0 < q) (hB : 0 < B) (htd : 0 < td)
    {μ τ : ℝ} (hμ : μ = (a : ℝ) / B) (hτ : τ = (tn : ℝ) / td) (hE : exp (-τ) ≤ (E : ℝ) / q)
    (hS1 : ∀ i : ℕ, exp (-τ) * ∑ l ∈ range (i + 2), τ ^ l / (l.factorial : ℝ) ≤ 1) :
    ∀ n j x u P acc : ℕ, (x : ℝ) / sx ≤ poisW μ j →
      τ ^ (j + 1) / ((j + 1).factorial : ℝ) ≤ (u : ℝ) / q →
      ∑ l ∈ range (j + 2), τ ^ l / (l.factorial : ℝ) ≤ (P : ℝ) / q →
      (acc : ℝ) / (sx * (q * q)) ≤ Gsum μ τ j →
      (loopU (q * q) a B E tn td n j x u P acc : ℝ) / (sx * (q * q)) ≤ Gsum μ τ (j + n) := by
  have hsx' : (0 : ℝ) < sx := by exact_mod_cast hsx
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have htd' : (0 : ℝ) < td := by exact_mod_cast htd
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  intro n
  induction n with
  | zero =>
    intro j x u P acc _ _ _ hacc
    rw [loopU_zero]; simpa using hacc
  | succ n ih =>
    intro j x u P acc hx hu hP hacc
    rw [loopU_succ, show j + (n + 1) = (j + 1) + n by ring]
    have hu' : τ ^ (j + 2) / ((j + 2).factorial : ℝ) ≤
        ((u * tn / (td * (j + 2)) + 1 : ℕ) : ℝ) / q := by
      have hj : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
      have htdj : 0 < td * (j + 2) := Nat.mul_pos htd (by omega)
      rw [tau_succ']
      calc τ ^ (j + 1) / ((j + 1).factorial : ℝ) * τ / ((j + 2 : ℕ) : ℝ)
          ≤ (u : ℝ) / q * τ / ((j + 2 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hu hτ0
        _ = ((u * tn : ℕ) : ℝ) / ((td * (j + 2) : ℕ) : ℝ) / q := by
            rw [hτ]; push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (le_div_succ _ _ htdj) hq'.le
    refine ih (j + 1) _ _ _ _ ?_ ?_ ?_ ?_
    · -- next Poisson weight (rounded down)
      have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [poisW_succ]
      calc (((x * a / (B * (j + 1))) : ℕ) : ℝ) / sx
          ≤ ((x * a : ℕ) : ℝ) / ((B * (j + 1) : ℕ) : ℝ) / sx :=
            div_le_div_of_nonneg_right (div_le_div' _ _) hsx'.le
        _ = (x : ℝ) / sx * μ / ((j + 1 : ℕ) : ℝ) := by
            rw [hμ]; push_cast; field_simp
        _ ≤ poisW μ j * μ / ((j + 1 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hx hμ0
    · rw [show j + 1 + 1 = j + 2 by ring]; exact hu'
    · rw [show j + 1 + 2 = (j + 2) + 1 by ring, sum_range_succ, Nat.cast_add, add_div]
      linarith
    · -- accumulated sum
      have hterm : ((x * (q * q - E * P) : ℕ) : ℝ) / (sx * (q * q)) ≤
          poisW μ j * (1 - exp (-τ) * ∑ l ∈ range (j + 2), τ ^ l / (l.factorial : ℝ)) := by
        have hS : exp (-τ) * ∑ l ∈ range (j + 2), τ ^ l / (l.factorial : ℝ) ≤
            ((E * P : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by
          have hsum0 : 0 ≤ ∑ l ∈ range (j + 2), τ ^ l / (l.factorial : ℝ) :=
            sum_nonneg fun l _ => by positivity
          calc exp (-τ) * ∑ l ∈ range (j + 2), τ ^ l / (l.factorial : ℝ)
              ≤ (E : ℝ) / q * ((P : ℝ) / q) := mul_le_mul hE hP hsum0 (by positivity)
            _ = ((E * P : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by push_cast; ring
        have hsub : ((q * q - E * P : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) ≤
            1 - exp (-τ) * ∑ l ∈ range (j + 2), τ ^ l / (l.factorial : ℝ) := by
          have hqq : (0 : ℝ) < ((q * q : ℕ) : ℝ) := by positivity
          rcases le_or_gt (E * P) (q * q) with hle | hlt
          · rw [Nat.cast_sub hle, sub_div, div_self hqq.ne']
            linarith
          · rw [Nat.sub_eq_zero_of_le hlt.le]
            simp only [Nat.cast_zero, zero_div, sub_nonneg]
            exact hS1 j
        have e : ((x * (q * q - E * P) : ℕ) : ℝ) / (sx * (q * q)) =
            (x : ℝ) / sx * (((q * q - E * P : ℕ) : ℝ) / ((q * q : ℕ) : ℝ)) := by
          push_cast; ring
        rw [e]
        exact mul_le_mul hx hsub (by positivity) (poisW_nonneg hμ0 j)
      unfold Gsum at hacc ⊢
      rw [sum_range_succ]
      push_cast
      rw [add_div]
      have := add_le_add hacc hterm
      push_cast at this
      linarith

/-! ## Sums -/

lemma sumR_succ (f : ℕ → ℕ) (s n : ℕ) : sumR f s (n + 1) = f s + sumR f (s + 1) n := rfl

lemma sumR_eq (f : ℕ → ℕ) : ∀ n s, sumR f s n = ∑ i ∈ range n, f (s + i) := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [sumR_succ, ih, sum_range_succ']
    simp only [add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1; ring

lemma sum_blocks (f : ℕ → ℝ) (Bk : ℕ) : ∀ n,
    ∑ k ∈ range (Bk * n), f k = ∑ i ∈ range n, ∑ k ∈ range Bk, f (Bk * i + k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

end GwQ9
