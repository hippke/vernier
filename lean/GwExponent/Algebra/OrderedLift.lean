-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh
import GwExponent.Algebra.SymWords
import GwExponent.Algebra.ResidualRep
import GwExponent.Algebra.MatrixFrame
import GwExponent.Algebra.GoodTail

/-!
# Thm 2.1 (ordered lift, spread version), generic finite form (package `OrderedLift`)

Let `g` be an ordered lift of `F - F(0)` supported on words of length `≤ D`, `k₀ > 0`,
`G ≥ ‖g'‖` (`g' = scaleLen k₀ g`), `‖μ_θ‖² ≤ H`, a frame bound `K₈ ≥ 0` at word length 8, `0 < η ≤ 1/2`,
`Λ = max 1 (k₀ √H)`, `r = hankelRank g`. Then for every `s`:

**Master inequality.**
  `Δ ≤ ∑_{1≤j<s} E_θ|F_j(μ_θ)| + 16 Λ⁷ η^{⌊s/8⌋} G + √(k₀¹⁶ K₈ r / η²) · √(E_θ ΔF²)`.

**Spread version.** If moreover `f` is `(c, K)`-spread with `c > 0`, `σ > 0`, `G ≤ G₁ σ`, frame constants
`K_j` for `1 ≤ j < s`, and `∑_{1≤j<s} √(K_j/j!) + 16 Λ⁷ η^{⌊s/8⌋} G₁ ≤ c/2`, then
  `η² ≤ 4 K k₀¹⁶ K₈ r`.
For the chirp (`K₈ = 729 C h¹⁶/n²`, `η = L^{-b}`, `k₀ ≤ n^κ`) this is LOWER.md's
`r ≥ n^{2-16κ} / (C' K L^{2b+16a})`.

Extra hypothesis versus LOWER.md: `σ > 0`. Without it the theorem is false: a constant `f` is `(c,K)`-spread for
all `c, K` (`Δ = σ = 0`), its lift `g = 0` has `r = 0`.

Source: LOWER.md sect. 2, Thm 2.1 and proof; ORDERED.md sect. 2.

Proof plan (master).
1. `residual_rep` applied to `scaleLen k₀ g` (support by `supportedLen_scaleLen`), dimension
   `hankelRank (scaleLen k₀ g) = r` (`hankelRank_scaleLen`; transport the `LinRep` along this equality with
   `subst`/`▸`). Put `M_θ = k₀ • R.op (μ θ)`; `nsq γ ≤ G²`.
2. `shift = ∑_{1≤j≤|ι|} F_j(μ_θ)` (`shift_eq_sum_degPart`), `F_j = wordPart g j = ω ⬝ M_θ^j γ`
   (`IsLift`, `wordPart_eq_rep`, `smul_pow`).
3. Good labels (`frob (M_θ⁸) ≤ η²`): `nsq_mulVec_le_frob`, `op_mulVec_nsq_le` with `Λ² ≥ k₀² H`;
   `good_tail` with `s' = max s 1`, `J = |ι| + 1` (`η^{⌊s'/8⌋} ≤ η^{⌊s/8⌋}`, `pow_le_pow_of_le_one`).
4. `Δ = E[1_good ΔF] + E[1_bad ΔF]`; good part `≤ ∑_{j<s} E|F_j| + tail`; bad part by Cauchy-Schwarz
   `E[1_bad |ΔF|] ≤ √(E 1_bad) √(E ΔF²)` and `bad_mass_le`.
Proof plan (spread). `Δ ≥ cσ > 0`; `E|F_j| ≤ √(K_j/j!) σ` (`degPart_frame`, `degNormSq_le_nullVar`);
`√(E ΔF²) ≤ √K Δ` (spread; `K ≥ 0` follows from it since `Δ > 0`); so `Δ ≤ Δ/2 + √(K P) Δ`, `P K ≥ 1/4`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]


/-! ### Helper lemmas (private) -/

/-- Squared norm is nonnegative. -/
private lemma ol_nsq_nonneg {r : ℕ} (x : Fin r → ℝ) : 0 ≤ nsq x :=
  Finset.sum_nonneg fun a _ => sq_nonneg _

/-- Monotonicity of the uniform expectation. -/
private lemma ol_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- The uniform expectation is nonnegative for nonnegative integrands. -/
private lemma ol_eθ_nonneg {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ :=
  div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

/-- Additivity of the uniform expectation. -/
private lemma ol_eθ_add (φ ψ : Θ → ℝ) : eθ (fun θ => φ θ + ψ θ) = eθ φ + eθ ψ := by
  unfold eθ
  rw [Finset.sum_add_distrib, add_div]

/-- A constant has uniform expectation at most the constant. -/
private lemma ol_eθ_const_le {c : ℝ} (hc : 0 ≤ c) : eθ (fun _ : Θ => c) ≤ c := by
  unfold eθ
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h | h
  · simp [h, hc]
  · rw [mul_div_cancel_left₀ c h]

/-- Expectation of a finite sum. -/
private lemma ol_eθ_sum {κ : Type*} (s : Finset κ) (φ : κ → Θ → ℝ) :
    eθ (fun θ => ∑ j ∈ s, φ j θ) = ∑ j ∈ s, eθ (φ j) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy-Schwarz for the uniform expectation. -/
private lemma ol_eθ_cs (f g : Θ → ℝ) :
    eθ (fun θ => f θ * g θ) ≤ Real.sqrt (eθ (fun θ => f θ ^ 2)) * Real.sqrt (eθ (fun θ => g θ ^ 2)) := by
  have hA : 0 ≤ eθ (fun θ => f θ ^ 2) := ol_eθ_nonneg fun θ => sq_nonneg _
  rw [← Real.sqrt_mul hA]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Θ) f g
  unfold eθ
  calc ((∑ θ, f θ * g θ) / (Fintype.card Θ : ℝ)) ^ 2
      ≤ ((∑ θ, f θ ^ 2) * ∑ θ, g θ ^ 2) / (Fintype.card Θ : ℝ) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right key (sq_nonneg _)
    _ = ((∑ θ, f θ ^ 2) / (Fintype.card Θ : ℝ)) * ((∑ θ, g θ ^ 2) / (Fintype.card Θ : ℝ)) := by
        rw [div_mul_div_comm, sq]

/-- Shift as a sum over degrees `1 ≤ j < J` for any `J > |ι|` (higher degrees vanish). -/
private lemma ol_shift_eq_Ico (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {J : ℕ}
    (hJ : Fintype.card ι + 1 ≤ J) (θ : Θ) :
    shift μ f θ = ∑ j ∈ Ico 1 J, degPart f j (μ θ) := by
  rw [shift_eq_sum_degPart]
  apply Finset.sum_subset
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    omega
  · intro j hj hnot
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc] at hnot
    apply degPart_eq_zero_of_gt
    omega

/-- Degree-`j` part through a linear representation of the scaled series (`j ≥ 1`). -/
private lemma ol_degPart_rep {r : ℕ} (R : LinRep ι r) (g : List ι → ℝ) (f : (ι → Bool) → ℝ)
    (hlift : IsLift f g) {k0 : ℝ} (hk0 : k0 ≠ 0) (hval : ∀ I, R.val I = scaleLen k0 g I)
    (y : ι → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    degPart f j y = R.ω ⬝ᵥ ((k0 • R.op y) ^ j).mulVec R.γ := by
  rw [← hlift j hj y, wordPart_eq_rep R g hk0 hval j y, smul_pow, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Core of the master inequality for any contractive representation of the scaled series. -/
private theorem ol_master_core {r : ℕ} (R : LinRep ι r) (g : List ι → ℝ) (D : ℕ)
    (f : (ι → Bool) → ℝ) (μ : Θ → ι → ℝ) (hlift : IsLift f g) {k0 H K8 G η : ℝ} (hk0 : 0 < k0)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hG0 : 0 ≤ G) (hγ : Real.sqrt (nsq R.γ) ≤ G) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hR : R.Contractive) (hval : ∀ I, R.val I = scaleLen k0 g I) (s : ℕ) :
    gap μ f ≤
      ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) +
        16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G +
          Real.sqrt (k0 ^ 16 * K8 * r / η ^ 2) *
            Real.sqrt (eθ (fun θ => shift μ f θ ^ 2)) := by
  unfold gap
  set Λ := max 1 (k0 * Real.sqrt H) with hΛdef
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛH : k0 ^ 2 * H ≤ Λ ^ 2 := by
    have h0 : 0 ≤ k0 * Real.sqrt H := mul_nonneg hk0.le (Real.sqrt_nonneg _)
    have h1 : k0 * Real.sqrt H ≤ Λ := le_max_right _ _
    have h2 : (k0 * Real.sqrt H) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : (k0 * Real.sqrt H) ^ 2 = k0 ^ 2 * H := by rw [mul_pow, Real.sq_sqrt hH0]
    linarith
  have hP0 : 0 ≤ 16 * Λ ^ 7 * η ^ (s / 8) * G :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΛ0 7)) (pow_nonneg hη0.le _)) hG0
  -- Lipschitz bound of the matrices `M_θ = k0 • R.op (μ θ)`
  have hMlip : ∀ θ, ∀ x : Fin r → ℝ, nsq ((k0 • R.op (μ θ)).mulVec x) ≤ Λ ^ 2 * nsq x := by
    intro θ x
    have h1 : nsq ((k0 • R.op (μ θ)).mulVec x) = k0 ^ 2 * nsq ((R.op (μ θ)).mulVec x) := by
      rw [Matrix.smul_mulVec]
      simp [nsq, mul_pow, Finset.mul_sum]
    have h2 := op_mulVec_nsq_le R hR (μ θ) x
    calc nsq ((k0 • R.op (μ θ)).mulVec x) = k0 ^ 2 * nsq ((R.op (μ θ)).mulVec x) := h1
      _ ≤ k0 ^ 2 * ((∑ i, μ θ i ^ 2) * nsq x) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ k0 ^ 2 * (H * nsq x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hH θ) (ol_nsq_nonneg x)) (sq_nonneg _)
      _ = (k0 ^ 2 * H) * nsq x := by ring
      _ ≤ Λ ^ 2 * nsq x := mul_le_mul_of_nonneg_right hΛH (ol_nsq_nonneg x)
  have hω : nsq R.ω ≤ 1 := hR.2
  -- split of the degrees: low part `[1, s')` and tail `[s', J)`, with `s' = max s 1`
  set s' := max s 1 with hs'
  have hs'1 : 1 ≤ s' := le_max_right _ _
  set J := s' + Fintype.card ι + 1 with hJ
  have hsJ : s' ≤ J := by omega
  have hNJ : Fintype.card ι + 1 ≤ J := by omega
  have hshift : ∀ θ, shift μ f θ =
      (∑ j ∈ Ico 1 s', degPart f j (μ θ)) + ∑ j ∈ Ico s' J, degPart f j (μ θ) := by
    intro θ
    rw [Finset.sum_Ico_consecutive _ hs'1 hsJ, ol_shift_eq_Ico μ f hNJ θ]
  -- on good labels the tail is at most `16 Λ⁷ η^{⌊s/8⌋} G`
  have hgood : ∀ θ, frob ((k0 • R.op (μ θ)) ^ 8) ≤ η ^ 2 →
      |∑ j ∈ Ico s' J, degPart f j (μ θ)| ≤ 16 * Λ ^ 7 * η ^ (s / 8) * G := by
    intro θ hθ
    have hrep : ∑ j ∈ Ico s' J, degPart f j (μ θ)
        = ∑ j ∈ Ico s' J, R.ω ⬝ᵥ ((k0 • R.op (μ θ)) ^ j).mulVec R.γ :=
      Finset.sum_congr rfl fun j hj =>
        ol_degPart_rep R g f hlift hk0.ne' hval (μ θ) (by have := (Finset.mem_Ico.1 hj).1; omega)
    rw [hrep]
    have hM8 : ∀ x, nsq (((k0 • R.op (μ θ)) ^ 8).mulVec x) ≤ η ^ 2 * nsq x := fun x =>
      (nsq_mulVec_le_frob _ x).trans (mul_le_mul_of_nonneg_right hθ (ol_nsq_nonneg x))
    have ht := good_tail (k0 • R.op (μ θ)) R.ω R.γ hΛ1 hη0.le hη (hMlip θ) hM8 hω s' J
    refine (Finset.abs_sum_le_sum_abs _ _).trans (ht.trans ?_)
    have hpow : η ^ (s' / 8) ≤ η ^ (s / 8) :=
      pow_le_pow_of_le_one hη0.le (by linarith) (Nat.div_le_div_right (le_max_left s 1))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (pow_nonneg hΛ0 7)))
      hγ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΛ0 7)) (pow_nonneg hη0.le _))
  -- pointwise bound: `shift ≤ |low| + P + 1_bad · shift`
  have hpoint : ∀ θ, shift μ f θ ≤
      |∑ j ∈ Ico 1 s', degPart f j (μ θ)| + 16 * Λ ^ 7 * η ^ (s / 8) * G +
        (if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) * shift μ f θ := by
    intro θ
    have hs := hshift θ
    have hA := le_abs_self (∑ j ∈ Ico 1 s', degPart f j (μ θ))
    have hB := le_abs_self (∑ j ∈ Ico s' J, degPart f j (μ θ))
    have hAn := abs_nonneg (∑ j ∈ Ico 1 s', degPart f j (μ θ))
    by_cases hθ : η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8)
    · rw [if_pos hθ, one_mul]
      linarith
    · rw [if_neg hθ, zero_mul, add_zero]
      have hb := hgood θ (not_lt.1 hθ)
      linarith
  -- expectations
  have hint : eθ (shift μ f) ≤ eθ (fun θ =>
      |∑ j ∈ Ico 1 s', degPart f j (μ θ)| + 16 * Λ ^ 7 * η ^ (s / 8) * G +
        (if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) * shift μ f θ) :=
    ol_eθ_mono hpoint
  have hsplit : eθ (fun θ =>
      |∑ j ∈ Ico 1 s', degPart f j (μ θ)| + 16 * Λ ^ 7 * η ^ (s / 8) * G +
        (if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) * shift μ f θ)
      ≤ eθ (fun θ => |∑ j ∈ Ico 1 s', degPart f j (μ θ)|) + 16 * Λ ^ 7 * η ^ (s / 8) * G +
        eθ (fun θ => (if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) * shift μ f θ) := by
    rw [ol_eθ_add, ol_eθ_add]
    have := ol_eθ_const_le (Θ := Θ) hP0
    linarith
  have hA : eθ (fun θ => |∑ j ∈ Ico 1 s', degPart f j (μ θ)|)
      ≤ ∑ j ∈ Ico 1 s', eθ (fun θ => |degPart f j (μ θ)|) := by
    have h := ol_eθ_mono (φ := fun θ => |∑ j ∈ Ico 1 s', degPart f j (μ θ)|)
      (ψ := fun θ => ∑ j ∈ Ico 1 s', |degPart f j (μ θ)|)
      (fun θ => Finset.abs_sum_le_sum_abs _ _)
    rw [ol_eθ_sum] at h
    exact h
  have hIco : Ico 1 s' = Ico 1 s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp [hs']
    · have : s' = s := by
        rw [hs']
        exact max_eq_left (by omega)
      rw [this]
  have hA' : eθ (fun θ => |∑ j ∈ Ico 1 s', degPart f j (μ θ)|)
      ≤ ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) := hA.trans (by rw [hIco])
  -- Cauchy-Schwarz on the bad labels
  have hbsq : ∀ θ, (if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) ^ 2
      = (if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) := fun θ => by
    split_ifs <;> norm_num
  have hcs := ol_eθ_cs (fun θ => if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0)
    (fun θ => shift μ f θ)
  simp only [hbsq] at hcs
  have hbad := bad_mass_le μ hK8 hF8 R hR k0 hη0
  have hfinal : eθ (fun θ => (if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) * shift μ f θ)
      ≤ Real.sqrt (k0 ^ 16 * K8 * r / η ^ 2) * Real.sqrt (eθ (fun θ => shift μ f θ ^ 2)) :=
    hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbad) (Real.sqrt_nonneg _))
  exact hint.trans (hsplit.trans (add_le_add (add_le_add hA' le_rfl) hfinal))

/-- The Hankel rank of the scaled series equals that of `g`. -/
private lemma ol_rank_eq (g : List ι → ℝ) (D : ℕ) (hsupp : SupportedLen g D) {k0 : ℝ} (hk0 : 0 < k0) :
    hankelRank (scaleLen k0 g) = hankelRank g :=
  hankelRank_scaleLen g D hsupp hk0.ne'

theorem ordered_lift_master (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (g : List ι → ℝ) (D : ℕ)
    (hsupp : SupportedLen g D) (hlift : IsLift f g) {k0 H K8 G η : ℝ} (hk0 : 0 < k0)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hG : Real.sqrt (normSqUpTo (scaleLen k0 g) D) ≤ G) (hη0 : 0 < η) (hη : η ≤ 1 / 2) (s : ℕ) :
    gap μ f ≤
      ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) +
        16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G +
          Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) *
            Real.sqrt (eθ (fun θ => shift μ f θ ^ 2)) := by
  obtain ⟨R, hR, hγ, hval⟩ := residual_rep (scaleLen k0 g) D (supportedLen_scaleLen g D k0 hsupp)
  have hγG : Real.sqrt (nsq R.γ) ≤ G := by
    rw [hγ]
    exact hG
  have hG0 : 0 ≤ G := (Real.sqrt_nonneg _).trans hG
  have h := ol_master_core R g D f μ hlift hk0 hH hH0 hK8 hF8 hG0 hγG hη0 hη hR hval s
  rw [ol_rank_eq g D hsupp hk0] at h
  exact h

theorem ordered_lift_spread (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (g : List ι → ℝ) (D : ℕ)
    (hsupp : SupportedLen g D) (hlift : IsLift f g) {k0 H K8 G1 η c K : ℝ} (hk0 : 0 < k0)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hσ : 0 < nullVar f) (hc : 0 < c) (hspread : IsSpread μ f c K)
    (hG : Real.sqrt (normSqUpTo (scaleLen k0 g) D) ≤ G1 * Real.sqrt (nullVar f))
    (s : ℕ) (Klow : ℕ → ℝ) (hlow : ∀ j, 1 ≤ j → j < s → FrameBound μ j (Klow j))
    (herr : ∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) +
        16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G1 ≤ c / 2) :
    η ^ 2 ≤ 4 * K * k0 ^ 16 * K8 * hankelRank g := by
  have hmaster := ordered_lift_master μ f g D hsupp hlift hk0 hH hH0 hK8 hF8 hG hη0 hη s
  have hσpos : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.2 hσ
  have hσ0 : 0 ≤ Real.sqrt (nullVar f) := hσpos.le
  obtain ⟨hgap, hsq⟩ := hspread
  have hΔ : 0 < gap μ f := lt_of_lt_of_le (mul_pos hc hσpos) hgap
  -- `K ≥ 0` (the spread bound forces it, since `gap > 0`)
  have hK : 0 ≤ K := by
    by_contra hneg
    rw [not_le] at hneg
    have h0 : 0 ≤ eθ (fun θ => shift μ f θ ^ 2) := ol_eθ_nonneg fun θ => sq_nonneg _
    have : K * gap μ f ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (pow_pos hΔ 2)
    linarith
  -- low-degree terms: `E|F_j| ≤ √(K_j/j!) σ`
  have hsumF : ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|)
      ≤ Real.sqrt (nullVar f) * ∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj1 : 1 ≤ j := hj.1
    have h1 := degPart_frame μ f (hlow j hj1 hj.2)
    have h2 : Real.sqrt (degNormSq f j) ≤ Real.sqrt (nullVar f) :=
      Real.sqrt_le_sqrt (degNormSq_le_nullVar f hj1)
    calc eθ (fun θ => |degPart f j (μ θ)|)
        ≤ Real.sqrt (Klow j / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j) := h1
      _ ≤ Real.sqrt (Klow j / (j.factorial : ℝ)) * Real.sqrt (nullVar f) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (nullVar f) * Real.sqrt (Klow j / (j.factorial : ℝ)) := by ring
  have hP : 16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * (G1 * Real.sqrt (nullVar f))
      = Real.sqrt (nullVar f) * (16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G1) := by ring
  have hfin1 : Real.sqrt (nullVar f) * (∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)))
      + Real.sqrt (nullVar f) * (16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G1)
      ≤ Real.sqrt (nullVar f) * (c / 2) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left herr hσ0
  have hX0 : 0 ≤ k0 ^ 16 * K8 * (hankelRank g : ℝ) / η ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hK8) (Nat.cast_nonneg _)) (sq_nonneg _)
  -- master inequality, with the spread bounds inserted
  have hmain : gap μ f ≤ Real.sqrt (nullVar f) * (∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)))
      + Real.sqrt (nullVar f) * (16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G1)
      + Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) *
          Real.sqrt (eθ (fun θ => shift μ f θ ^ 2)) := by
    linarith
  -- `√(E ΔF²) ≤ √K · Δ`
  have hY : Real.sqrt (eθ (fun θ => shift μ f θ ^ 2)) ≤ Real.sqrt K * gap μ f := by
    calc Real.sqrt (eθ (fun θ => shift μ f θ ^ 2)) ≤ Real.sqrt (K * gap μ f ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt K * gap μ f := by rw [Real.sqrt_mul hK, Real.sqrt_sq hΔ.le]
  have hQ : 1 / 2 ≤ Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * Real.sqrt K := by
    have h3 : Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * Real.sqrt (eθ (fun θ => shift μ f θ ^ 2))
        ≤ Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * (Real.sqrt K * gap μ f) :=
      mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _)
    have h4 : 1 / 2 * gap μ f ≤ (Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * Real.sqrt K) * gap μ f := by
      nlinarith
    exact le_of_mul_le_mul_right h4 hΔ
  have hQ2 : 1 / 4 ≤ (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * K := by
    have hsq2 : (Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * Real.sqrt K) ^ 2
        = (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * K := by
      rw [mul_pow, Real.sq_sqrt hX0, Real.sq_sqrt hK]
    have h5 : (1 / 2 : ℝ) * (1 / 2) ≤ (Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * Real.sqrt K)
        * (Real.sqrt (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * Real.sqrt K) :=
      mul_le_mul hQ hQ (by norm_num) (by linarith)
    nlinarith [hsq2, h5]
  have hT : (k0 ^ 16 * K8 * hankelRank g / η ^ 2) * K = (k0 ^ 16 * K8 * hankelRank g * K) / η ^ 2 := by
    rw [div_mul_eq_mul_div]
  rw [hT, le_div_iff₀ (pow_pos hη0 2)] at hQ2
  linarith

end GwExponent.Algebra
