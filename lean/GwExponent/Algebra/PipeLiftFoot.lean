-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.OrderedLift

/-!
# Ordered-lift tests have a footprint: exceptional set plus good-label bound (package `PipeLiftFoot`)

Source: COMPOSE.md Prop. 2.8 (a) / `ROUTING.md` "Individual test estimate", in the form that the proved
ordered-lift machinery (`OrderedLift.lean`, LOWER.md Thm 2.1) supports.

Statement `lift_footprint_core`. Hypotheses as in `ordered_lift_master`. There is a label set `E` with
`|E|/|Θ| ≤ k₀¹⁶ K₈ r / η²` (`r = hankelRank g`) such that
  `(1/|Θ|) ∑_{θ ∉ E} ΔF(θ) ≤ ∑_{1≤j<s} E_θ|F_j(μ_θ)| + 16 Λ⁷ η^{⌊s/8⌋} G`,  `Λ = max 1 (k₀ √H)`.
This is the good-label half of the master inequality, with the bad labels **excluded** instead of bounded by
Cauchy-Schwarz (the footprint currency of COMPOSE Def. 1.3).

Proof plan. Copy the first half of the private `ol_master_core` (`OrderedLift.lean` lines 124-205, with the private
helpers `ol_nsq_nonneg`, `ol_eθ_*`, `ol_shift_eq_Ico`, `ol_degPart_rep` it uses, lines 46-122):
1. `obtain ⟨R, hR, hγ, hval⟩ := residual_rep (scaleLen k0 g) D (supportedLen_scaleLen g D k0 hsupp)`;
   `hankelRank (scaleLen k0 g) = hankelRank g` (`hankelRank_scaleLen`, `hk0.ne'`); `√(nsq R.γ) ≤ G` from `hγ`, `hG`.
2. `E := univ.filter (fun θ => η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8))`. Mass: `bad_mass_le μ hK8 hF8 R hR k0 hη0`
   (its left side is `|E|/|Θ|` after `Finset.sum_boole`/`Finset.card_filter`; rewrite the rank as in step 1).
3. For `θ ∉ E` (i.e. `frob ≤ η²`), `hgood` and `hshift` of `ol_master_core` give
   `ΔF(θ) ≤ |∑_{j<s'} F_j(μ_θ)| + 16 Λ⁷ η^{⌊s/8⌋} G`.
4. Sum over `θ ∉ E`, bound `∑_{θ ∉ E} |low| ≤ ∑_θ |low|` (nonneg terms, `Finset.sum_le_sum_of_subset_of_nonneg`),
   `#(θ ∉ E) · tail ≤ |Θ| · tail`, divide by `|Θ|` (case `|Θ| = 0` trivial: both sides of the claim are `≥ 0`),
   and `∑_θ |∑_j F_j| ≤ ∑_j ∑_θ |F_j|` (`hA`, `hIco` of `ol_master_core`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-! ### Helper lemmas (private; copies of the private helpers of `OrderedLift.lean`) -/

/-- Squared norm is nonnegative. -/
private lemma pf_nsq_nonneg {r : ℕ} (x : Fin r → ℝ) : 0 ≤ nsq x :=
  Finset.sum_nonneg fun a _ => sq_nonneg _

/-- Monotonicity of the uniform expectation. -/
private lemma pf_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- The uniform expectation is nonnegative for nonnegative integrands. -/
private lemma pf_eθ_nonneg {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ :=
  div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

/-- Expectation of a finite sum. -/
private lemma pf_eθ_sum {κ : Type*} (s : Finset κ) (φ : κ → Θ → ℝ) :
    eθ (fun θ => ∑ j ∈ s, φ j θ) = ∑ j ∈ s, eθ (φ j) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- Shift as a sum over degrees `1 ≤ j < J` for any `J > |ι|` (higher degrees vanish). -/
private lemma pf_shift_eq_Ico (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {J : ℕ}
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
private lemma pf_degPart_rep {r : ℕ} (R : LinRep ι r) (g : List ι → ℝ) (f : (ι → Bool) → ℝ)
    (hlift : IsLift f g) {k0 : ℝ} (hk0 : k0 ≠ 0) (hval : ∀ I, R.val I = scaleLen k0 g I)
    (y : ι → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    degPart f j y = R.ω ⬝ᵥ ((k0 • R.op y) ^ j).mulVec R.γ := by
  rw [← hlift j hj y, wordPart_eq_rep R g hk0 hval j y, smul_pow, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-! ### Good-label core (generic rank) -/

/-- Good-label half of the footprint bound for an arbitrary contractive representation `R`. The exceptional
set is `{θ | η² < frob (M_θ⁸)}`; the statement is written with that filter explicitly. -/
private theorem pf_core {r : ℕ} (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (g : List ι → ℝ)
    (hlift : IsLift f g) {k0 H G η : ℝ} (hk0 : 0 < k0)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hG0 : 0 ≤ G)
    (R : LinRep ι r) (hR : R.Contractive) (hval : ∀ I, R.val I = scaleLen k0 g I)
    (hγ : Real.sqrt (nsq R.γ) ≤ G) (hη0 : 0 < η) (hη : η ≤ 1 / 2) (s : ℕ) :
    (∑ θ ∈ univ.filter (fun θ => θ ∉ univ.filter (fun θ => η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8))),
        shift μ f θ) / Fintype.card Θ ≤
      ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) +
        16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G := by
  -- Lipschitz constant of the scaled operators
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
  have hMlip : ∀ θ, ∀ x : Fin r → ℝ, nsq ((k0 • R.op (μ θ)).mulVec x) ≤ Λ ^ 2 * nsq x := by
    intro θ x
    have h1 : nsq ((k0 • R.op (μ θ)).mulVec x) = k0 ^ 2 * nsq ((R.op (μ θ)).mulVec x) := by
      rw [Matrix.smul_mulVec]
      simp [nsq, mul_pow, Finset.mul_sum]
    have h2 := op_mulVec_nsq_le R hR (μ θ) x
    calc nsq ((k0 • R.op (μ θ)).mulVec x) = k0 ^ 2 * nsq ((R.op (μ θ)).mulVec x) := h1
      _ ≤ k0 ^ 2 * ((∑ i, μ θ i ^ 2) * nsq x) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ k0 ^ 2 * (H * nsq x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hH θ) (pf_nsq_nonneg x)) (sq_nonneg _)
      _ = (k0 ^ 2 * H) * nsq x := by ring
      _ ≤ Λ ^ 2 * nsq x := mul_le_mul_of_nonneg_right hΛH (pf_nsq_nonneg x)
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
    rw [Finset.sum_Ico_consecutive _ hs'1 hsJ, pf_shift_eq_Ico μ f hNJ θ]
  -- on good labels the tail is at most `16 Λ⁷ η^{⌊s/8⌋} G`
  have hgood : ∀ θ, frob ((k0 • R.op (μ θ)) ^ 8) ≤ η ^ 2 →
      |∑ j ∈ Ico s' J, degPart f j (μ θ)| ≤ 16 * Λ ^ 7 * η ^ (s / 8) * G := by
    intro θ hθ
    have hrep : ∑ j ∈ Ico s' J, degPart f j (μ θ)
        = ∑ j ∈ Ico s' J, R.ω ⬝ᵥ ((k0 • R.op (μ θ)) ^ j).mulVec R.γ :=
      Finset.sum_congr rfl fun j hj =>
        pf_degPart_rep R g f hlift hk0.ne' hval (μ θ) (by have := (Finset.mem_Ico.1 hj).1; omega)
    rw [hrep]
    have hM8 : ∀ x, nsq (((k0 • R.op (μ θ)) ^ 8).mulVec x) ≤ η ^ 2 * nsq x := fun x =>
      (nsq_mulVec_le_frob _ x).trans (mul_le_mul_of_nonneg_right hθ (pf_nsq_nonneg x))
    have ht := good_tail (k0 • R.op (μ θ)) R.ω R.γ hΛ1 hη0.le hη (hMlip θ) hM8 hω s' J
    refine (Finset.abs_sum_le_sum_abs _ _).trans (ht.trans ?_)
    have hpow : η ^ (s' / 8) ≤ η ^ (s / 8) :=
      pow_le_pow_of_le_one hη0.le (by linarith) (Nat.div_le_div_right (le_max_left s 1))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (pow_nonneg hΛ0 7)))
      hγ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΛ0 7)) (pow_nonneg hη0.le _))
  have hIco : Ico 1 s' = Ico 1 s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp [hs']
    · have : s' = s := by
        rw [hs']
        exact max_eq_left (by omega)
      rw [this]
  -- the exceptional labels: `η² < frob (M_θ⁸)`
  set E : Finset Θ := univ.filter (fun θ => η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8)) with hEdef
  -- good labels: pointwise bound `ΔF(θ) ≤ |low(θ)| + P`
  have hpt : ∀ θ ∈ univ.filter (fun θ => θ ∉ E),
      shift μ f θ ≤ |∑ j ∈ Ico 1 s', degPart f j (μ θ)| + 16 * Λ ^ 7 * η ^ (s / 8) * G := by
    intro θ hθ
    have hθE : θ ∉ E := (Finset.mem_filter.1 hθ).2
    have hnot : ¬ η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) := fun h =>
      hθE (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hb := hgood θ (not_lt.1 hnot)
    have hs := hshift θ
    have hA := le_abs_self (∑ j ∈ Ico 1 s', degPart f j (μ θ))
    have hB := le_abs_self (∑ j ∈ Ico s' J, degPart f j (μ θ))
    linarith
  -- sum over good labels, then bound the sum of `|low|` by the full sum
  have hsum : ∑ θ ∈ univ.filter (fun θ => θ ∉ E), shift μ f θ ≤
      ∑ θ, |∑ j ∈ Ico 1 s', degPart f j (μ θ)| +
        (Fintype.card Θ : ℝ) * (16 * Λ ^ 7 * η ^ (s / 8) * G) := by
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ θ ∈ univ.filter (fun θ => θ ∉ E), |∑ j ∈ Ico 1 s', degPart f j (μ θ)|
        ≤ ∑ θ, |∑ j ∈ Ico 1 s', degPart f j (μ θ)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun θ _ _ => abs_nonneg _
    have h3 : ((univ.filter (fun θ => θ ∉ E)).card : ℝ) * (16 * Λ ^ 7 * η ^ (s / 8) * G)
        ≤ (Fintype.card Θ : ℝ) * (16 * Λ ^ 7 * η ^ (s / 8) * G) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hP0
    linarith
  -- the low part, in the expectation form of the statement
  have hA : eθ (fun θ => |∑ j ∈ Ico 1 s', degPart f j (μ θ)|)
      ≤ ∑ j ∈ Ico 1 s', eθ (fun θ => |degPart f j (μ θ)|) := by
    have h := pf_eθ_mono (φ := fun θ => |∑ j ∈ Ico 1 s', degPart f j (μ θ)|)
      (ψ := fun θ => ∑ j ∈ Ico 1 s', |degPart f j (μ θ)|)
      (fun θ => Finset.abs_sum_le_sum_abs _ _)
    rw [pf_eθ_sum] at h
    exact h
  have hA' : eθ (fun θ => |∑ j ∈ Ico 1 s', degPart f j (μ θ)|)
      ≤ ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) := hA.trans (by rw [hIco])
  have hT0 : 0 ≤ ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) :=
    Finset.sum_nonneg fun j _ => pf_eθ_nonneg fun θ => abs_nonneg _
  rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with hN | hN
  · rw [hN, div_zero]
    linarith
  · have hNpos : 0 < (Fintype.card Θ : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)
    rw [div_le_iff₀ hNpos]
    have hAN : ∑ θ, |∑ j ∈ Ico 1 s', degPart f j (μ θ)|
        ≤ (∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|)) * (Fintype.card Θ : ℝ) :=
      (div_le_iff₀ hNpos).1 (show (∑ θ, |∑ j ∈ Ico 1 s', degPart f j (μ θ)|) / (Fintype.card Θ : ℝ)
        ≤ ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) from hA')
    calc ∑ θ ∈ univ.filter (fun θ => θ ∉ E), shift μ f θ
        ≤ ∑ θ, |∑ j ∈ Ico 1 s', degPart f j (μ θ)| +
            (Fintype.card Θ : ℝ) * (16 * Λ ^ 7 * η ^ (s / 8) * G) := hsum
      _ ≤ (∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|)) * (Fintype.card Θ : ℝ) +
            (Fintype.card Θ : ℝ) * (16 * Λ ^ 7 * η ^ (s / 8) * G) := add_le_add hAN le_rfl
      _ = ((∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|)) + 16 * Λ ^ 7 * η ^ (s / 8) * G) *
            (Fintype.card Θ : ℝ) := by ring

/-! ### The footprint bound -/

theorem lift_footprint_core (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (g : List ι → ℝ) (D : ℕ)
    (hsupp : SupportedLen g D) (hlift : IsLift f g) {k0 H K8 G η : ℝ} (hk0 : 0 < k0)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hG : Real.sqrt (normSqUpTo (scaleLen k0 g) D) ≤ G) (hη0 : 0 < η) (hη : η ≤ 1 / 2) (s : ℕ) :
    ∃ E : Finset Θ, (E.card : ℝ) / Fintype.card Θ ≤ k0 ^ 16 * K8 * hankelRank g / η ^ 2 ∧
      (∑ θ ∈ univ.filter (fun θ => θ ∉ E), shift μ f θ) / Fintype.card Θ ≤
        ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) +
          16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G := by
  obtain ⟨R, hR, hγ, hval⟩ := residual_rep (scaleLen k0 g) D (supportedLen_scaleLen g D k0 hsupp)
  have hrank : hankelRank (scaleLen k0 g) = hankelRank g := hankelRank_scaleLen g D hsupp hk0.ne'
  have hγG : Real.sqrt (nsq R.γ) ≤ G := by rw [hγ]; exact hG
  have hG0 : 0 ≤ G := (Real.sqrt_nonneg _).trans hG
  refine ⟨univ.filter (fun θ => η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8)), ?_,
    pf_core μ f g hlift hk0 hH hH0 hG0 R hR hval hγG hη0 hη s⟩
  -- mass of the exceptional labels, from the frame bound
  have hmass : ((univ.filter (fun θ => η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8))).card : ℝ)
      / Fintype.card Θ =
      eθ (fun θ => if η ^ 2 < frob ((k0 • R.op (μ θ)) ^ 8) then (1 : ℝ) else 0) := by
    unfold eθ
    rw [Finset.sum_boole]
  have hbad := bad_mass_le μ hK8 hF8 R hR k0 hη0
  rw [hmass]
  exact hbad.trans (le_of_eq (by rw [hrank]))

end GwExponent.Algebra
