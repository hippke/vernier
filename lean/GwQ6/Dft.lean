-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwQ2.Alias

/-!
# Q6 (b): the exponentially tilted DFT of the Q2 certificate

`scripts/cert_main.py` (`compound_cum`) computes the law of the sum `T = ∑_{j ∈ S} K(Y_j)` of
iid integer cells (`K ∈ {0,…,C}`, pmf `p`) as follows, with DFT length `n`, tilt `θ`
(`θ^n = 2^-60`) and `ζ = e^{-2πi/n}`:
1. `x_c = p_c θ^c` (`1 ≤ c ≤ C < n`), `F_m = ∑_c x_c ζ^{mc}` (forward DFT), `s = ∑_{c ≥ 1} p_c`;
2. `G_m = exp(|S| · log1p(F_m - s)) = (1 + F_m - s)^{|S|} = φ(θ ζ^m)^{|S|}`, where
 `φ(z) = ∑_{c ≤ C} p_c z^c` is the generating function of one cell (`p_0 = 1 - s`);
3. `V_k = n⁻¹ ∑_m G_m ζ^{-mk}` (inverse DFT) and `Pt_k = Re(V_k) θ^{-k}`.

This file proves (`dft_compound`) that `V_k = θ^k (q_k + ∑_{r<R} q_{k+(r+1)n} θ^{(r+1)n})` exactly,
where `q_s = P(T = s)` is the exact law of the sum in the product model and `R` is any number
with `|S| C < (R+1) n`; hence `Pt_k` is the wrapped tilted pmf of `alias_tail_bracket`
(Q2, `Alias.lean`), and (`compound_tail_bracket`)
`1 - ∑_{k<j} Pt_k ≤ P(T ≥ j) ≤ 1 - ∑_{k<j} Pt_k + θ^n` for `j ≤ n`.
`cert_identity` records step 2 (`exp(N log(1 + F - s)) = φ^N` when `1 + F - s ≠ 0`).
The statements hold for every primitive `n`-th root of unity `ζ`, so they do not depend on the
sign convention of the DFT routine (forward with `ζ`, inverse with `ζ⁻¹`).
-/

open Finset Complex MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace GwQ6

/-! ## Orthogonality of roots of unity -/

lemma pow_mod_root {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (s : ℕ) : ζ ^ s = ζ ^ (s % n) := by
  conv_lhs => rw [← Nat.mod_add_div s n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

/-- `∑_{m<n} (ζ^s ζ^{-k})^m = n` if `s ≡ k (mod n)` and `0` otherwise (`k < n`). -/
lemma sum_root_orth {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (s : ℕ) {k : ℕ}
    (hk : k < n) :
    ∑ m ∈ range n, (ζ ^ s * (ζ ^ k)⁻¹) ^ m = if s % n = k then (n : ℂ) else 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hzk : ζ ^ k ≠ 0 := pow_ne_zero _ hz
  split_ifs with h
  · have : ζ ^ s * (ζ ^ k)⁻¹ = 1 := by
      rw [pow_mod_root hζ s, h, mul_inv_cancel₀ hzk]
    simp [this]
  · have h1 : ζ ^ s * (ζ ^ k)⁻¹ ≠ 1 := by
      intro h'
      have h'' : ζ ^ s = ζ ^ k := by
        have := congrArg (· * ζ ^ k) h'
        simpa [mul_assoc, inv_mul_cancel₀ hzk] using this
      rw [pow_mod_root hζ s] at h''
      exact h (hζ.pow_inj (Nat.mod_lt s hn) hk h'')
    have h2 : (ζ ^ s * (ζ ^ k)⁻¹) ^ n = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm s n, mul_comm k n, pow_mul, pow_mul,
        hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    have := geom_sum_mul (ζ ^ s * (ζ ^ k)⁻¹) n
    rw [h2, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)

/-! ## The DFT identity -/

/-- **Inverse DFT of a sampled generating function.** For `q` supported in `[0, M)`:
`n⁻¹ ∑_{m<n} (∑_{s<M} q_s (θ ζ^m)^s) (ζ^m)^{-k} = ∑_{s<M, s ≡ k (mod n)} q_s θ^s`. -/
theorem idft_gf {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (M : ℕ) (q : ℕ → ℂ)
    (θ : ℂ) {k : ℕ} (hk : k < n) :
    (n : ℂ)⁻¹ * ∑ m ∈ range n, (∑ s ∈ range M, q s * (θ * ζ ^ m) ^ s) * ((ζ ^ m)⁻¹) ^ k =
      ∑ s ∈ range M, if s % n = k then q s * θ ^ s else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hterm : ∀ m s : ℕ, q s * (θ * ζ ^ m) ^ s * ((ζ ^ m)⁻¹) ^ k =
      q s * θ ^ s * (ζ ^ s * (ζ ^ k)⁻¹) ^ m := by
    intro m s
    simp only [mul_pow, inv_pow, ← pow_mul]
    rw [mul_comm m s, mul_comm m k]
    ring
  simp_rw [Finset.sum_mul, hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_root_orth hn hζ _ hk]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · field_simp
  · simp

/-- Summing over one residue class of `[0, R n)`. -/
lemma sum_mod_eq (n : ℕ) (f : ℕ → ℂ) {k : ℕ} (hk : k < n) (R : ℕ) :
    ∑ s ∈ range (R * n), (if s % n = k then f s else 0) = ∑ r ∈ range R, f (k + r * n) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [show (R + 1) * n = R * n + n by ring, sum_range_add, ih, sum_range_succ]
    congr 1
    have : ∀ j ∈ range n, (if (R * n + j) % n = k then f (R * n + j) else 0) =
        if j = k then f (k + R * n) else 0 := by
      intro j hj
      rw [add_comm (R * n) j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hj)]
      by_cases h : j = k
      · simp only [h, ite_true]
      · simp only [h, ite_false]
    rw [sum_congr rfl this]
    simp [hk]

/-- **The DFT identity of the certificate.** For `q` supported in `[0, (R+1) n)` and `k < n`:
`n⁻¹ ∑_{m<n} (∑_s q_s (θ ζ^m)^s) (ζ^m)^{-k} = θ^k (q_k + ∑_{r<R} q_{k+(r+1)n} θ^{(r+1)n})`. -/
theorem idft_wrapped {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (R : ℕ) (q : ℕ → ℂ)
    (θ : ℂ) {k : ℕ} (hk : k < n) :
    (n : ℂ)⁻¹ * ∑ m ∈ range n, (∑ s ∈ range ((R + 1) * n), q s * (θ * ζ ^ m) ^ s) *
        ((ζ ^ m)⁻¹) ^ k =
      θ ^ k * (q k + ∑ r ∈ range R, q (k + (r + 1) * n) * θ ^ ((r + 1) * n)) := by
  rw [idft_gf hn hζ _ q θ hk, sum_mod_eq n (fun s => q s * θ ^ s) hk (R + 1), sum_range_succ',
    mul_add (θ ^ k), Finset.mul_sum, add_comm (θ ^ k * q k)]
  simp only [zero_mul, add_zero]
  congr 1
  · exact sum_congr rfl fun r _ => by rw [pow_add]; ring
  · ring

/-! ## Laws of integer-valued variables -/

/-- For `T : Ω → ℕ` with `T < M`: `E g(T) = ∑_{s<M} P(T = s) g(s)`. -/
lemma integral_comp_nat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : Ω → ℕ} (hT : Measurable T) {M : ℕ} (hM : ∀ ω, T ω < M) (g : ℕ → E) :
    ∫ ω, g (T ω) ∂P = ∑ s ∈ range M, P.real {ω | T ω = s} • g s := by
  have hpt : ∀ ω, g (T ω) = ∑ s ∈ range M, ({ω | T ω = s} : Set Ω).indicator (fun _ => g s) ω := by
    intro ω
    rw [Finset.sum_eq_single (T ω)]
    · simp [Set.indicator]
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · intro h; exact absurd (mem_range.2 (hM ω)) h
  simp_rw [hpt]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun s _ => integral_indicator_const _ (hT (measurableSet_singleton s))
  · intro s _
    exact (integrable_const _).indicator (hT (measurableSet_singleton s))

/-- Tail of an integer variable from its point masses: `P(T ≥ j) = 1 - ∑_{s<j} P(T = s)`. -/
lemma tail_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Ω → ℕ} (hT : Measurable T) {M : ℕ} (hM : ∀ ω, T ω < M) {j : ℕ} (hj : j ≤ M) :
    P.real {ω | j ≤ T ω} = 1 - ∑ s ∈ range j, P.real {ω | T ω = s} := by
  have h1 := integral_comp_nat P hT hM (fun s => if j ≤ s then (1 : ℝ) else 0)
  have h2 := integral_comp_nat P hT hM (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h2
  have hind : (fun ω => if j ≤ T ω then (1 : ℝ) else 0) = ({ω | j ≤ T ω} : Set Ω).indicator 1 := by
    funext ω; simp [Set.indicator]
  have hs : MeasurableSet {ω | j ≤ T ω} := hT measurableSet_Ici
  rw [hind, integral_indicator_one hs] at h1
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
  rw [h1]
  have hsplit : ∑ s ∈ range M, P.real {ω | T ω = s} =
      ∑ s ∈ range M, (if j ≤ s then P.real {ω | T ω = s} else 0) +
        ∑ s ∈ range M, (if j ≤ s then 0 else P.real {ω | T ω = s}) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
  have hlow : ∑ s ∈ range M, (if j ≤ s then 0 else P.real {ω | T ω = s}) =
      ∑ s ∈ range j, P.real {ω | T ω = s} := by
    rw [show M = j + (M - j) by omega, sum_range_add]
    have ha : ∑ s ∈ range j, (if j ≤ s then 0 else P.real {ω | T ω = s}) =
        ∑ s ∈ range j, P.real {ω | T ω = s} :=
      sum_congr rfl fun s hs => if_neg (by have := mem_range.1 hs; omega)
    have hb : ∑ x ∈ range (M - j), (if j ≤ j + x then 0 else P.real {ω | T ω = j + x}) = 0 :=
      sum_eq_zero fun x _ => if_pos (by omega)
    rw [ha, hb, add_zero]
  linarith

/-! ## Generating functions in the product model -/

/-- One-cell generating function `φ(z) = ∑_{c ≤ C} p_c z^c`, `p_c = ν(K = c)`. -/
def cellGF (ν : Measure ℝ) (K : ℝ → ℕ) (C : ℕ) (z : ℂ) : ℂ :=
  ∑ c ∈ range (C + 1), ((ν.real {y | K y = c} : ℝ) : ℂ) * z ^ c

lemma integral_pow_cell (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ} (hK : Measurable K)
    {C : ℕ} (hC : ∀ y, K y ≤ C) (z : ℂ) : ∫ y, z ^ K y ∂ν = cellGF ν K C z := by
  rw [integral_comp_nat ν hK (fun y => Nat.lt_succ_of_le (hC y)) (fun s => z ^ s), cellGF]
  exact sum_congr rfl fun c _ => Complex.real_smul

/-- `E z^{∑_{j∈S} K(Y_j)} = φ(z)^{|S|}` for iid cells `Y_j ~ ν`. -/
lemma integral_pow_sum_pi {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ}
    (hK : Measurable K) {C : ℕ} (hC : ∀ y, K y ≤ C) (S : Finset (Fin N)) (z : ℂ) :
    ∫ ω, z ^ (∑ j ∈ S, K (ω j)) ∂(Measure.pi fun _ : Fin N => ν) = cellGF ν K C z ^ S.card := by
  classical
  have hpt : ∀ ω : Fin N → ℝ,
      z ^ (∑ j ∈ S, K (ω j)) = ∏ j, (if j ∈ S then z ^ K (ω j) else 1) := by
    intro ω
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hpt]
  rw [integral_fintype_prod_eq_prod (fun j (y : ℝ) => if j ∈ S then z ^ K y else 1)]
  have hj : ∀ j : Fin N, ∫ y, (if j ∈ S then z ^ K y else 1) ∂ν =
      if j ∈ S then cellGF ν K C z else 1 := by
    intro j
    by_cases h : j ∈ S
    · simp only [h, ite_true]; exact integral_pow_cell ν hK hC z
    · simp [h]
  simp_rw [hj]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma measurable_sum_nat {N : ℕ} {K : ℝ → ℕ} (hK : Measurable K) (S : Finset (Fin N)) :
    Measurable fun ω : Fin N → ℝ => ∑ j ∈ S, K (ω j) :=
  Finset.measurable_sum S fun j _ => hK.comp (measurable_pi_apply j)

/-- Point masses of the compound law: `q_s = P(∑_{j ∈ S} K(Y_j) = s)`. -/
def compoundPmf {N : ℕ} (ν : Measure ℝ) (K : ℝ → ℕ) (S : Finset (Fin N)) (s : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin N => ν).real {ω | ∑ j ∈ S, K (ω j) = s}

/-- The inverse-DFT value of the certificate: `V_k = n⁻¹ ∑_{m<n} φ(θ ζ^m)^{|S|} (ζ^m)^{-k}`. -/
def idftValue (n : ℕ) (ζ θ : ℂ) (φ : ℂ → ℂ) (Ncells k : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ m ∈ range n, φ (θ * ζ ^ m) ^ Ncells * ((ζ ^ m)⁻¹) ^ k

/-- **The DFT identity, probabilistic form.** For iid integer cells `K(Y_j) ∈ {0,…,C}` and
`|S| C < (R+1) n`: `V_k = θ^k (q_k + ∑_{r<R} q_{k+(r+1)n} θ^{(r+1)n})` with `q` the exact law of
`∑_{j ∈ S} K(Y_j)`. -/
theorem dft_compound {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ}
    (hK : Measurable K) {C : ℕ} (hC : ∀ y, K y ≤ C) (S : Finset (Fin N)) {n : ℕ} (hn : 0 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (R : ℕ) (hR : S.card * C < (R + 1) * n) (θ : ℂ)
    {k : ℕ} (hk : k < n) :
    idftValue n ζ θ (cellGF ν K C) S.card k =
      θ ^ k * ((compoundPmf ν K S k : ℝ) + ∑ r ∈ range R,
        ((compoundPmf ν K S (k + (r + 1) * n) : ℝ) : ℂ) * θ ^ ((r + 1) * n)) := by
  have hT := measurable_sum_nat (N := N) hK S
  have hTM : ∀ ω : Fin N → ℝ, ∑ j ∈ S, K (ω j) < (R + 1) * n := by
    intro ω
    have : ∑ j ∈ S, K (ω j) ≤ S.card * C := by
      calc ∑ j ∈ S, K (ω j) ≤ ∑ _j ∈ S, C := sum_le_sum fun j _ => hC _
        _ = S.card * C := by rw [sum_const, smul_eq_mul]
    omega
  have hgf : ∀ z : ℂ, cellGF ν K C z ^ S.card =
      ∑ s ∈ range ((R + 1) * n), ((compoundPmf ν K S s : ℝ) : ℂ) * z ^ s := by
    intro z
    rw [← integral_pow_sum_pi ν hK hC S z,
      integral_comp_nat _ hT hTM (fun s => z ^ s)]
    exact sum_congr rfl fun s _ => Complex.real_smul
  unfold idftValue
  simp_rw [hgf]
  exact idft_wrapped hn hζ R (fun s => ((compoundPmf ν K S s : ℝ) : ℂ)) θ hk

/-- **Tail bracket of the compound law from the certificate's DFT values** (the rule
`sf_lo`/`sf_up` of `cert_main.py`). With `0 < θ ≤ 1`, `|S| C < (R+1) n`,
`Pt_k = Re(V_k) θ^{-k}` and `j ≤ n`:
`1 - ∑_{k<j} Pt_k ≤ P(∑_{i∈S} K(Y_i) ≥ j) ≤ 1 - ∑_{k<j} Pt_k + θ^n`. -/
theorem compound_tail_bracket {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ}
    (hK : Measurable K) {C : ℕ} (hC : ∀ y, K y ≤ C) (S : Finset (Fin N)) {n : ℕ} (hn : 0 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (R : ℕ) (hR : S.card * C < (R + 1) * n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {j : ℕ} (hj : j ≤ n) :
    1 - ∑ k ∈ range j, (idftValue n ζ θ (cellGF ν K C) S.card k).re / θ ^ k ≤
        (Measure.pi fun _ : Fin N => ν).real {ω | j ≤ ∑ i ∈ S, K (ω i)} ∧
      (Measure.pi fun _ : Fin N => ν).real {ω | j ≤ ∑ i ∈ S, K (ω i)} ≤
        1 - ∑ k ∈ range j, (idftValue n ζ θ (cellGF ν K C) S.card k).re / θ ^ k + θ ^ n := by
  set P := Measure.pi fun _ : Fin N => ν
  have hT := measurable_sum_nat (N := N) hK S
  have hTM : ∀ ω : Fin N → ℝ, ∑ j ∈ S, K (ω j) < (R + 1) * n := by
    intro ω
    have : ∑ j ∈ S, K (ω j) ≤ S.card * C := by
      calc ∑ j ∈ S, K (ω j) ≤ ∑ _j ∈ S, C := sum_le_sum fun j _ => hC _
        _ = S.card * C := by rw [sum_const, smul_eq_mul]
    omega
  set q : ℕ → ℝ := compoundPmf ν K S with hq
  have hq0 : ∀ s, 0 ≤ q s := fun s => measureReal_nonneg
  -- the untilted DFT values are the wrapped tilted pmf
  have hPt : ∀ k < n, (idftValue n ζ θ (cellGF ν K C) S.card k).re / θ ^ k =
      q k + ∑ r ∈ range R, q (k + (r + 1) * n) * θ ^ ((r + 1) * n) := by
    intro k hk
    rw [dft_compound ν hK hC S hn hζ R hR (θ : ℂ) hk]
    have : ((θ : ℂ) ^ k * (((q k : ℝ) : ℂ) + ∑ r ∈ range R,
        ((q (k + (r + 1) * n) : ℝ) : ℂ) * (θ : ℂ) ^ ((r + 1) * n))) =
        ((θ ^ k * (q k + ∑ r ∈ range R, q (k + (r + 1) * n) * θ ^ ((r + 1) * n)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
    field_simp
  -- total mass
  have htot : ∑ s ∈ range ((R + 1) * n), q s = 1 := by
    have h2 := integral_comp_nat P hT hTM (fun _ => (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h2
    exact h2.symm
  have hbr := GwQ2.alias_tail_bracket q hq0 n R hθ0.le hθ1 htot.le
    (fun k => (idftValue n ζ θ (cellGF ν K C) S.card k).re / θ ^ k) hPt hj
  have htail := tail_eq_one_sub P hT hTM (le_trans hj (Nat.le_mul_of_pos_left n (Nat.succ_pos R)))
  rw [htail]
  exact hbr

/-! ## The certificate's form of the generating function -/

/-- `exp(N log(1 + u)) = (1 + u)^N` when `1 + u ≠ 0` (the step `G = exp(N log1p(F - s))`). -/
lemma exp_nat_mul_log_one_add (N : ℕ) {u : ℂ} (hu : 1 + u ≠ 0) :
    cexp (N * Complex.log (1 + u)) = (1 + u) ^ N := by
  rw [Complex.exp_natCast_mul, Complex.exp_log hu]

/-- With `p_0 = 1 - ∑_{c=1}^C p_c` (total mass one), `φ(z) = 1 + (F(z) - s)`,
`F(z) = ∑_{c=1}^C p_c z^c`, `s = ∑_{c=1}^C p_c`: the certificate's `1 + (F_m - s)`. -/
lemma cellGF_eq_one_add (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ} (hK : Measurable K)
    {C : ℕ} (hC : ∀ y, K y ≤ C) (z : ℂ) :
    cellGF ν K C z = 1 + (∑ c ∈ Ico 1 (C + 1), ((ν.real {y | K y = c} : ℝ) : ℂ) * z ^ c -
      ∑ c ∈ Ico 1 (C + 1), ((ν.real {y | K y = c} : ℝ) : ℂ)) := by
  have htot : ∑ c ∈ range (C + 1), ν.real {y | K y = c} = 1 := by
    have h2 := integral_comp_nat ν hK (fun y => Nat.lt_succ_of_le (hC y)) (fun _ => (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h2
    exact h2.symm
  have htotC : ∑ c ∈ range (C + 1), ((ν.real {y | K y = c} : ℝ) : ℂ) = 1 := by
    exact_mod_cast htot
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos C)] at htotC
  rw [cellGF, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos C)]
  simp only [pow_zero, mul_one, zero_add] at htotC ⊢
  linear_combination htotC

/-- **The certificate's `G_m`.** `exp(|S| log(1 + (F_m - s))) = φ(θ ζ^m)^{|S|}` where
`F_m = ∑_{c=1}^C p_c θ^c ζ^{mc}` is the forward DFT of `x_c = p_c θ^c` and `s = ∑_{c=1}^C p_c`. -/
theorem cert_identity (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ} (hK : Measurable K)
    {C : ℕ} (hC : ∀ y, K y ≤ C) (Ncells : ℕ) (θ ζ : ℂ) (m : ℕ)
    (hne : 1 + (∑ c ∈ Ico 1 (C + 1), ((ν.real {y | K y = c} : ℝ) : ℂ) * θ ^ c * (ζ ^ m) ^ c -
      ∑ c ∈ Ico 1 (C + 1), ((ν.real {y | K y = c} : ℝ) : ℂ)) ≠ 0) :
    cexp (Ncells * Complex.log (1 + (∑ c ∈ Ico 1 (C + 1),
        ((ν.real {y | K y = c} : ℝ) : ℂ) * θ ^ c * (ζ ^ m) ^ c -
      ∑ c ∈ Ico 1 (C + 1), ((ν.real {y | K y = c} : ℝ) : ℂ)))) =
      cellGF ν K C (θ * ζ ^ m) ^ Ncells := by
  rw [exp_nat_mul_log_one_add Ncells hne, cellGF_eq_one_add ν hK hC]
  simp only [mul_pow, mul_assoc]

/-! ## Events of the Q2 certificate -/

/-- Upper bound of a threshold event of the rounded sum: if `(J - 1) h < τ`, `h > 0`, then
`{τ ≤ ∑ h K} ⊆ {J ≤ ∑ K}`, so `P(τ ≤ ∑_{i∈S} h K(Y_i)) ≤ 1 - ∑_{k<J} Pt_k + θ^n` (`J ≤ n`). -/
theorem tail_le_of_dft {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ}
    (hK : Measurable K) {C : ℕ} (hC : ∀ y, K y ≤ C) (S : Finset (Fin N)) {n : ℕ} (hn : 0 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (R : ℕ) (hR : S.card * C < (R + 1) * n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {h τ : ℝ} (hh : 0 < h) {J : ℕ} (hJn : J ≤ n)
    (hJ : ((J : ℝ) - 1) * h < τ) :
    (Measure.pi fun _ : Fin N => ν).real {ω | τ ≤ ∑ i ∈ S, h * (K (ω i) : ℝ)} ≤
      1 - ∑ k ∈ range J, (idftValue n ζ θ (cellGF ν K C) S.card k).re / θ ^ k + θ ^ n := by
  refine le_trans (measureReal_mono fun ω hω => ?_) (compound_tail_bracket ν hK hC S hn hζ R hR
    hθ0 hθ1 hJn).2
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [← Finset.mul_sum] at hω
  have h1 : ((J : ℝ) - 1) * h < (∑ i ∈ S, (K (ω i) : ℝ)) * h := by linarith
  have h2 : (J : ℝ) - 1 < ∑ i ∈ S, (K (ω i) : ℝ) := lt_of_mul_lt_mul_right h1 hh.le
  have h3 : (J : ℝ) < ((∑ i ∈ S, K (ω i) : ℕ) : ℝ) + 1 := by push_cast; linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h3)

/-- Lower bound of a threshold event: if `τ ≤ J h`, `h ≥ 0`, then `{J ≤ ∑ K} ⊆ {τ ≤ ∑ h K}`, so
`1 - ∑_{k<J} Pt_k ≤ P(τ ≤ ∑_{i∈S} h K(Y_i))` (`J ≤ n`). -/
theorem le_tail_of_dft {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ}
    (hK : Measurable K) {C : ℕ} (hC : ∀ y, K y ≤ C) (S : Finset (Fin N)) {n : ℕ} (hn : 0 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (R : ℕ) (hR : S.card * C < (R + 1) * n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {h τ : ℝ} (hh : 0 ≤ h) {J : ℕ} (hJn : J ≤ n)
    (hJ : τ ≤ (J : ℝ) * h) :
    1 - ∑ k ∈ range J, (idftValue n ζ θ (cellGF ν K C) S.card k).re / θ ^ k ≤
      (Measure.pi fun _ : Fin N => ν).real {ω | τ ≤ ∑ i ∈ S, h * (K (ω i) : ℝ)} := by
  refine le_trans (compound_tail_bracket ν hK hC S hn hζ R hR hθ0 hθ1 hJn).1
    (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [← Finset.mul_sum]
  have h1 : (J : ℝ) ≤ ∑ i ∈ S, (K (ω i) : ℝ) := by exact_mod_cast hω
  nlinarith

end GwQ6
