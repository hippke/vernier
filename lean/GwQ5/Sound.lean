-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.Certificate

/-!
# Q5: a kernel-evaluable checker for the Q1 power inequality and its soundness

All quantities are natural numbers read as fixed-point reals (scale `sP = 2^512` for Poisson
probabilities, `2^64` for the terms `τ^i/i!`, `2^128` for `exp(-τ)`), every rounding is in the safe
direction. The checker is evaluated by the Lean kernel (`decide +kernel`, file `Parts.lean`); this file
proves that a successful run implies the real inequality.

Structure of the bound (`t = tThr`, `τ = t/2 = 607963/10000`, `μ = λ/2`):
`Bnd J t λ = e^{-τ} ((1 + τ) + Σ_{j<J} τ^{j+2}/(j+2)! · (1 - P(Poisson(μ) ≤ j)))`.
-/

open Real Finset GwQ1

namespace GwQ5

/-! ## The computable checker -/

/-- Binary powering with rounding up at scale `s` (fuel `n`): from `exp(-σ) ≤ b/s` it produces an upper
bound of `exp(-σ m)` (see `powUp_sound`). Written with `Nat.rec` and explicit `Nat` operations so that the
kernel evaluates it with its GMP-accelerated `Nat` primitives. -/
def powUp (s n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih b m acc => ih (Nat.succ (Nat.div (Nat.mul b b) s)) (Nat.div m 2)
      (cond (Nat.beq (Nat.mod m 2) 1) (Nat.succ (Nat.div (Nat.mul acc b) s)) acc)) n

/-- The Poisson loop of one orientation node. State: index `j`, `x ≥ p_j(μ)·s`, `F ≥ (p_0+…+p_{j-1})·s`,
`u ≤ τ^{j+2}/(j+2)!·2^64`, accumulated lower bound `acc`. -/
def loop (s a B tn td n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ acc => acc)
    (fun _ ih j x F u acc =>
      let F' := Nat.add F x
      ih (Nat.succ j) (Nat.succ (Nat.div (Nat.mul x a) (Nat.mul B (Nat.succ j)))) F'
        (Nat.div (Nat.mul u tn) (Nat.mul td (Nat.add j 3))) (Nat.add acc (Nat.mul u (Nat.sub s F')))) n

/-- `sumR f s n = f s + f (s+1) + … + f (s+n-1)`. -/
def sumR (f : ℕ → ℕ) (s n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih s => Nat.add (f s) (ih (Nat.succ s))) n s

/-- Scale of the Poisson probabilities (irreducible for the elaborator; the kernel unfolds it). -/
@[irreducible] def sP : ℕ := Nat.pow 2 512
/-- Upper bound of `exp(-2^{-28}) · 2^512`. -/
def Ed : ℕ := 13407807879994620387553506159975177670036311203746858166965878499976246357421487715834096622235901509183593868767347439363271687497472565759337416400014905
/-- Lower bound of `exp(-τ) · 2^128`. -/
def Lfix : ℕ := 1343822268468
/-- Lower bound of `τ²/2 · 2^64`. -/
def u2 : ℕ := 34091336353039979926670

/-- Value of one node `k` (of `M`), with Poisson truncation `J`, for a depth `D` with
`Rdepth D · 5/32 = Cn/Cd`; then `μ_k = λ(D, k/M)/2 = a/B` exactly. -/
def nodeValG (Cn Cd M J k : ℕ) : ℕ :=
  let a := Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4)
  let B := Cd * M ^ 4
  loop sP a B 607963 10000 J 0 (powUp sP 40 Ed (a * 2 ^ 28 / B) sP) 0 u2 0

/-- The node value at `D = 145.26` (`Rdepth D · 5/32 = 36500000/651249`). -/
def nodeVal (M J k : ℕ) : ℕ := nodeValG 36500000 651249 M J k

/-! ## Elementary fixed-point facts -/

lemma le_div_succ (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
  have h : (n : ℝ) < d * ((n / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  exact h.le

lemma div_le_div' (n d : ℕ) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le

lemma powUp_zero (s b m acc : ℕ) : powUp s 0 b m acc = acc := rfl

lemma powUp_succ (s n b m acc : ℕ) : powUp s (n + 1) b m acc =
    powUp s n (b * b / s + 1) (m / 2) (cond (Nat.beq (m % 2) 1) (acc * b / s + 1) acc) := rfl

/-- **Soundness of `powUp`.** -/
theorem powUp_sound {s : ℕ} (hs : 0 < s) : ∀ (n b m acc : ℕ) {σ z : ℝ}, 0 ≤ σ → 0 ≤ z →
    exp (-σ) ≤ (b : ℝ) / s → z ≤ (acc : ℝ) / s → z * exp (-(σ * m)) ≤ (powUp s n b m acc : ℝ) / s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  intro n
  induction n with
  | zero =>
    intro b m acc σ z hσ hz _ hacc
    rw [powUp_zero]
    have h1 : exp (-(σ * m)) ≤ 1 := by
      have := Real.exp_le_exp.2 (show -(σ * m) ≤ 0 by
        have : 0 ≤ σ * m := mul_nonneg hσ (Nat.cast_nonneg m)
        linarith)
      rwa [Real.exp_zero] at this
    calc z * exp (-(σ * m)) ≤ z * 1 := mul_le_mul_of_nonneg_left h1 hz
      _ = z := mul_one z
      _ ≤ _ := hacc
  | succ n ih =>
    intro b m acc σ z hσ hz hb hacc
    rw [powUp_succ]
    have hm : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod m 2
      exact_mod_cast this.symm
    have hb0 : (0 : ℝ) ≤ (b : ℝ) / s := by positivity
    have hb' : exp (-(2 * σ)) ≤ ((b * b / s + 1 : ℕ) : ℝ) / s := by
      have he : exp (-(2 * σ)) = exp (-σ) * exp (-σ) := by rw [← Real.exp_add]; ring_nf
      have h2 : (b : ℝ) / s * ((b : ℝ) / s) = ((b * b : ℕ) : ℝ) / s / s := by
        push_cast; field_simp
      rw [he]
      calc exp (-σ) * exp (-σ) ≤ (b : ℝ) / s * ((b : ℝ) / s) :=
            mul_le_mul hb hb (Real.exp_pos _).le hb0
        _ = ((b * b : ℕ) : ℝ) / s / s := h2
        _ ≤ _ := div_le_div_of_nonneg_right (le_div_succ _ _ hs) hs'.le
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have hc : Nat.beq (m % 2) 1 = false := by rw [h0]; rfl
      rw [hc, Bool.cond_false]
      have key := ih (b * b / s + 1) (m / 2) acc (σ := 2 * σ) (z := z) (by linarith) hz hb' hacc
      have heq : exp (-(σ * m)) = exp (-(2 * σ * ((m / 2 : ℕ) : ℝ))) := by
        congr 1; rw [hm, h0]; push_cast; ring
      rw [heq]; exact key
    · have hc : Nat.beq (m % 2) 1 = true := by rw [h1]; rfl
      rw [hc, Bool.cond_true]
      have hz' : z * exp (-σ) ≤ ((acc * b / s + 1 : ℕ) : ℝ) / s := by
        have h2 : (acc : ℝ) / s * ((b : ℝ) / s) = ((acc * b : ℕ) : ℝ) / s / s := by
          push_cast; field_simp
        calc z * exp (-σ) ≤ (acc : ℝ) / s * ((b : ℝ) / s) :=
              mul_le_mul hacc hb (Real.exp_pos _).le (le_trans hz hacc)
          _ = ((acc * b : ℕ) : ℝ) / s / s := h2
          _ ≤ _ := div_le_div_of_nonneg_right (le_div_succ _ _ hs) hs'.le
      have key := ih (b * b / s + 1) (m / 2) (acc * b / s + 1) (σ := 2 * σ) (z := z * exp (-σ))
        (by linarith) (by positivity) hb' hz'
      have heq : exp (-(σ * m)) = exp (-σ) * exp (-(2 * σ * ((m / 2 : ℕ) : ℝ))) := by
        rw [← Real.exp_add]; congr 1; rw [hm, h1]; push_cast; ring
      rw [heq, ← mul_assoc]; exact key

/-! ## The Poisson loop -/

/-- `wsum μ τ n = Σ_{i<n} τ^{i+2}/(i+2)! · (1 - Σ_{l≤i} p_l(μ))`. -/
noncomputable def wsum (μ τ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, τ ^ (i + 2) / ((i + 2).factorial : ℝ) * (1 - ∑ l ∈ range (i + 1), poisW μ l)

lemma poisW_succ (μ : ℝ) (j : ℕ) : poisW μ (j + 1) = poisW μ j * μ / ((j + 1 : ℕ) : ℝ) := by
  unfold poisW
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

lemma tau_succ (τ : ℝ) (j : ℕ) :
    τ ^ (j + 3) / ((j + 3).factorial : ℝ) = τ ^ (j + 2) / ((j + 2).factorial : ℝ) * τ / ((j + 3 : ℕ) : ℝ) := by
  rw [show j + 3 = (j + 2) + 1 from rfl, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

lemma loop_zero (s a B tn td j x F u acc : ℕ) : loop s a B tn td 0 j x F u acc = acc := rfl

lemma loop_succ (s a B tn td n j x F u acc : ℕ) : loop s a B tn td (n + 1) j x F u acc =
    loop s a B tn td n (j + 1) (x * a / (B * (j + 1)) + 1) (F + x) (u * tn / (td * (j + 3)))
      (acc + u * (s - (F + x))) := rfl

/-- **Soundness of the Poisson loop.** -/
theorem loop_sound {s a B tn td q : ℕ} (hs : 0 < s) (hB : 0 < B) (htd : 0 < td) (hq : 0 < q)
    {μ τ : ℝ} (hμ : μ = (a : ℝ) / B) (hτ : τ = (tn : ℝ) / td)
    (hF1 : ∀ i : ℕ, ∑ l ∈ range (i + 1), poisW μ l ≤ 1) :
    ∀ n j x F u acc : ℕ, poisW μ j ≤ (x : ℝ) / s → ∑ l ∈ range j, poisW μ l ≤ (F : ℝ) / s →
      (u : ℝ) / q ≤ τ ^ (j + 2) / ((j + 2).factorial : ℝ) → (acc : ℝ) / (s * q) ≤ wsum μ τ j →
      (loop s a B tn td n j x F u acc : ℝ) / (s * q) ≤ wsum μ τ (j + n) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have htd' : (0 : ℝ) < td := by exact_mod_cast htd
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  intro n
  induction n with
  | zero =>
    intro j x F u acc _ _ _ hacc
    rw [loop_zero]; simpa using hacc
  | succ n ih =>
    intro j x F u acc hx hF hu hacc
    rw [loop_succ, show j + (n + 1) = (j + 1) + n by ring]
    have hF' : ∑ l ∈ range (j + 1), poisW μ l ≤ ((F + x : ℕ) : ℝ) / s := by
      rw [sum_range_succ]; push_cast; rw [add_div]; linarith
    refine ih (j + 1) _ (F + x) _ _ ?_ hF' ?_ ?_
    · -- next Poisson weight
      have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [poisW_succ]
      have hBj : 0 < B * (j + 1) := Nat.mul_pos hB (Nat.succ_pos j)
      calc poisW μ j * μ / ((j + 1 : ℕ) : ℝ) ≤ (x : ℝ) / s * μ / ((j + 1 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hx hμ0
        _ = ((x * a : ℕ) : ℝ) / ((B * (j + 1) : ℕ) : ℝ) / s := by
            rw [hμ]; push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (le_div_succ _ _ hBj) hs'.le
    · -- next τ term
      have hj : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
      rw [show j + 1 + 2 = j + 3 by ring, tau_succ]
      calc (((u * tn / (td * (j + 3))) : ℕ) : ℝ) / q
          ≤ ((u * tn : ℕ) : ℝ) / ((td * (j + 3) : ℕ) : ℝ) / q :=
            div_le_div_of_nonneg_right (div_le_div' _ _) hq'.le
        _ = (u : ℝ) / q * τ / ((j + 3 : ℕ) : ℝ) := by
            rw [hτ]; push_cast; field_simp
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hu hτ0
    · -- accumulated sum
      have hterm : ((u * (s - (F + x)) : ℕ) : ℝ) / (s * q) ≤
          τ ^ (j + 2) / ((j + 2).factorial : ℝ) * (1 - ∑ l ∈ range (j + 1), poisW μ l) := by
        have hsub : ((s - (F + x) : ℕ) : ℝ) / s ≤ 1 - ∑ l ∈ range (j + 1), poisW μ l := by
          rcases le_or_gt (F + x) s with hle | hlt
          · rw [Nat.cast_sub hle, sub_div, div_self hs'.ne']
            linarith
          · rw [Nat.sub_eq_zero_of_le hlt.le]
            simp only [Nat.cast_zero, zero_div, sub_nonneg]
            exact hF1 j
        have e : ((u * (s - (F + x)) : ℕ) : ℝ) / (s * q) =
            (u : ℝ) / q * (((s - (F + x) : ℕ) : ℝ) / s) := by
          rw [Nat.cast_mul]; field_simp
        rw [e]
        exact mul_le_mul hu hsub (by positivity) (by positivity)
      unfold wsum at hacc ⊢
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

end GwQ5
