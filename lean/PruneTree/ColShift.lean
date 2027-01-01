-- SPDX-License-Identifier: GPL-3.0-or-later
import PruneTree.SubbinCross

/-!
# Column-averaged law for per-segment random fd-column offsets (`col_shift: per_segment`)

Extends `PruneTree.SubbinCross` to providers carrying BOTH a per-segment random sub-bin frequency shift `u_s ~ U[0, 1)`
and an independent per-segment random fd-column offset `v_s ~ U[0, 1)` (drawn from `VN_RNG_COLUMN_SHIFT`).

On segment `g`, the centred phase error decomposes as
`X = A + a ε_g l + d η_g q + R_cub`, where `l` (odd linear, `Σ w l² = 1`) and `q` (even quadratic, `Σ w q² = 1`)
are orthonormal (`Σ w l q = 0`), `a = 2π / (P √12)`, `d = 2c = π y / √180`, and `‖R_cub‖ ≤ b = π z / (6 √448)`.

* `no_clamping_grid`: with `n ≥ 2` columns at spacing `W / (n - 1)` and per-segment offset `v_s - 1/2`, every
  `x ∈ [0, n - 1]` and `v ∈ (0, 1)` lands in `0 ≤ ⌊x + 1 - v⌋ ≤ n - 1` (zero boundary clamping), and the nearest-column
  residual equals `cellRep_{[-1/2, 1/2)}(x + 1/2 - v)`.
* `cross_expand_two`, `bessel_two`: orthogonal expansion and Bessel's inequality `α² + β² ≤ Σ w A²`.
* `mismatch_cross_two`: `m ≤ (√(m₁ + Y) + b)²`, `Y = Σ v_g [(a²ε² + 2aαε) + (d²η² + 2dβη)]`.
* `mgf_cross_two_le`: `E exp(θ[(a²ε² + 2aαε) + (d²η² + 2dβη)]) ≤ M_ε(θa²) M_ε(θd²) exp(θ²(a²α² + d²β²)/2)`.
* `chernoff_cross_two_uniform`: `P(Y ≥ y) ≤ exp(M [log M̄_a + log M̄_d - θ y + θ² max(a², d²) μt / 2])` via Bessel.
* `col_shift_v1_mgf_factor`: factorisation of the `col_avg/1` MGF on `residLaw.prod residLaw`.
* `col_shift_averaged_miss_cross_top`: certificate statement composing the product shift law, Chernoff, and layer cake.
-/

open Real Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PruneTree

/-! ## 1. No-clamping shifted fd-column grid -/

/-- With `n ≥ 2` columns at spacing `W / (n - 1)` and shift `v ∈ (0, 1)`, the nearest-column index
`⌊x + 1 - v⌋` for any `x ∈ [0, n - 1]` satisfies `0 ≤ ⌊x + 1 - v⌋ ≤ n - 1` (never clamped). -/
theorem no_clamping_grid (n : ℕ) (x v : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ (n : ℝ) - 1)
    (hv0 : 0 < v) (hv1 : v < 1) :
    0 ≤ ⌊x + 1 - v⌋ ∧ ⌊x + 1 - v⌋ ≤ (n : ℤ) - 1 := by
  have hlo : (0 : ℝ) ≤ x + 1 - v := by linarith
  have hhi : x + 1 - v < (n : ℝ) := by linarith
  constructor
  · exact Int.floor_nonneg.2 hlo
  · have hlt : ⌊x + 1 - v⌋ < (n : ℤ) := Int.floor_lt.2 (by exact_mod_cast hhi)
    omega

/-- The nearest-column residual `x - (⌊x + 1 - v⌋ + v - 1/2)` lies in `[-1/2, 1/2)`. -/
theorem no_clamping_residual_mem (x v : ℝ) :
    x - ((⌊x + 1 - v⌋ : ℝ) + v - 1 / 2) ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  have h1 := Int.floor_le (x + 1 - v)
  have h2 := Int.lt_floor_add_one (x + 1 - v)
  constructor <;> linarith

/-- The nearest-column residual equals `cellRep` on `[-1/2, 1/2)` at `(x + 1/2) - v`. -/
theorem no_clamping_residual_eq_cellRep (x v : ℝ) :
    x - ((⌊x + 1 - v⌋ : ℝ) + v - 1 / 2)
      = GwReach.cellRep (GwReach.isFundCell_Ico one_pos (-(1 / 2 : ℝ))) ((x + 1 / 2) - v) := by
  set F := GwReach.isFundCell_Ico one_pos (-(1 / 2 : ℝ))
  have hm := no_clamping_residual_mem x v
  have hmem : x - ((⌊x + 1 - v⌋ : ℝ) + v - 1 / 2) ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1) :=
    ⟨hm.1, by linarith [hm.2]⟩
  have hshift : (x + 1 / 2) - v - GwReach.grid 1 ⌊x + 1 - v⌋ = x - ((⌊x + 1 - v⌋ : ℝ) + v - 1 / 2) := by
    simp [GwReach.grid_apply]; ring
  have h1 : (x + 1 / 2) - v - GwReach.grid 1 ⌊x + 1 - v⌋ ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := by
    rw [hshift]; exact hmem
  rw [GwReach.cellRep_eq F h1, hshift]

/-! ## 2. Orthogonal per-segment algebra and Bessel's inequality -/

/-- Orthogonal expansion of `A + a ε l + d η q` when `l, q` are orthonormal (`Σ w l² = 1`, `Σ w q² = 1`, `Σ w l q = 0`). -/
theorem cross_expand_two {ι : Type*} (s : Finset ι) (w A l q : ι → ℝ) (a d e η : ℝ)
    (hl2 : ∑ i ∈ s, w i * l i ^ 2 = 1) (hq2 : ∑ i ∈ s, w i * q i ^ 2 = 1)
    (hlq : ∑ i ∈ s, w i * l i * q i = 0) :
    ∑ i ∈ s, w i * (A i + a * e * l i + d * η * q i) ^ 2
      = ∑ i ∈ s, w i * A i ^ 2
        + (a ^ 2 * e ^ 2 + 2 * a * e * (∑ i ∈ s, w i * A i * l i))
        + (d ^ 2 * η ^ 2 + 2 * d * η * (∑ i ∈ s, w i * A i * q i)) := by
  have h : ∀ i ∈ s, w i * (A i + a * e * l i + d * η * q i) ^ 2
      = w i * A i ^ 2
        + a ^ 2 * e ^ 2 * (w i * l i ^ 2) + 2 * a * e * (w i * A i * l i)
        + d ^ 2 * η ^ 2 * (w i * q i ^ 2) + 2 * d * η * (w i * A i * q i)
        + 2 * a * d * e * η * (w i * l i * q i) := fun i _ => by ring
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hl2, hq2, hlq, mul_one, mul_zero, add_zero]
  ring

/-- **Bessel's inequality** for two orthonormal modes `l, q`: `α² + β² ≤ Σ w A²`. -/
theorem bessel_two {ι : Type*} (s : Finset ι) (w A l q : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hl2 : ∑ i ∈ s, w i * l i ^ 2 = 1) (hq2 : ∑ i ∈ s, w i * q i ^ 2 = 1)
    (hlq : ∑ i ∈ s, w i * l i * q i = 0) :
    (∑ i ∈ s, w i * A i * l i) ^ 2 + (∑ i ∈ s, w i * A i * q i) ^ 2 ≤ ∑ i ∈ s, w i * A i ^ 2 := by
  set α := ∑ i ∈ s, w i * A i * l i
  set β := ∑ i ∈ s, w i * A i * q i
  have hnn : 0 ≤ ∑ i ∈ s, w i * (A i - α * l i - β * q i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hexp : ∑ i ∈ s, w i * (A i - α * l i - β * q i) ^ 2
      = ∑ i ∈ s, w i * A i ^ 2 - α ^ 2 - β ^ 2 := by
    have h := cross_expand_two s w A l q (-α) (-β) 1 1 hl2 hq2 hlq
    have h1 : ∀ i ∈ s, w i * (A i - α * l i - β * q i) ^ 2
        = w i * (A i + (-α) * 1 * l i + (-β) * 1 * q i) ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, h]
    ring
  linarith

/-- **Mismatch with both linear (bin) and quadratic (column) cross terms.** `X = A + a ε l + d η q + R` about
`c = cA + cR`, leaving only the cubic residual `‖R - cR‖ ≤ b` outside the square root. -/
theorem mismatch_cross_two {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (hv : ∀ g ∈ G, 0 ≤ v g) (hv1 : ∑ g ∈ G, v g = 1) (hw : ∀ g ∈ G, ∀ i ∈ s g, 0 ≤ w g i)
    (l q : γ → ι → ℝ) (hl2 : ∀ g ∈ G, ∑ i ∈ s g, w g i * l g i ^ 2 = 1)
    (hq2 : ∀ g ∈ G, ∑ i ∈ s g, w g i * q g i ^ 2 = 1)
    (hlq : ∀ g ∈ G, ∑ i ∈ s g, w g i * l g i * q g i = 0)
    (A R : γ → ι → ℝ) (cA cR : γ → ℝ) (eps eta : γ → ℝ) (a d m₁ b : ℝ) (hb : 0 ≤ b)
    (hA : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i - cA g) ^ 2 ≤ m₁)
    (hR : ∀ g ∈ G, ∑ i ∈ s g, w g i * (R g i - cR g) ^ 2 ≤ b ^ 2) :
    ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + a * eps g * l g i + d * eta g * q g i + R g i - (cA g + cR g)) ^ 2
      ≤ (√(m₁ + ∑ g ∈ G, v g * ((a ^ 2 * eps g ^ 2 + 2 * a * eps g * (∑ i ∈ s g, w g i * (A g i - cA g) * l g i))
            + (d ^ 2 * eta g ^ 2 + 2 * d * eta g * (∑ i ∈ s g, w g i * (A g i - cA g) * q g i)))) + b) ^ 2 := by
  set Y := ∑ g ∈ G, v g * ((a ^ 2 * eps g ^ 2 + 2 * a * eps g * (∑ i ∈ s g, w g i * (A g i - cA g) * l g i))
        + (d ^ 2 * eta g ^ 2 + 2 * d * eta g * (∑ i ∈ s g, w g i * (A g i - cA g) * q g i)))
  have hA' : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + a * eps g * l g i + d * eta g * q g i - cA g) ^ 2
      ≤ m₁ + Y := by
    have e : ∀ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + a * eps g * l g i + d * eta g * q g i - cA g) ^ 2
        = v g * ∑ i ∈ s g, w g i * (A g i - cA g) ^ 2
          + v g * ((a ^ 2 * eps g ^ 2 + 2 * a * eps g * (∑ i ∈ s g, w g i * (A g i - cA g) * l g i))
            + (d ^ 2 * eta g ^ 2 + 2 * d * eta g * (∑ i ∈ s g, w g i * (A g i - cA g) * q g i))) := by
      intro g hg
      have h1 : ∀ i, A g i + a * eps g * l g i + d * eta g * q g i - cA g
          = (A g i - cA g) + a * eps g * l g i + d * eta g * q g i := fun i => by ring
      simp only [h1]
      rw [cross_expand_two (s g) (w g) (fun i => A g i - cA g) (l g) (q g) a d (eps g) (eta g)
        (hl2 g hg) (hq2 g hg) (hlq g hg)]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    linarith
  have h := mismatch_split G s v w hv hw (fun g i => A g i + a * eps g * l g i + d * eta g * q g i) R cA cR
    (m₁ + Y) (fun _ => b ^ 2) hA' hR
  have hb2 : ∑ g ∈ G, v g * b ^ 2 = b ^ 2 := by rw [← Finset.sum_mul, hv1, one_mul]
  rw [hb2, Real.sqrt_sq hb] at h
  exact h

/-! ## 3. Product-law MGF bounds (`col_avg/1` and `col_avg/2`) -/

/-- Joint residual law `(ε, η) ~ U[-1/2, 1/2) ⊗ U[-1/2, 1/2)`. -/
noncomputable abbrev residLaw2 : Measure (ℝ × ℝ) := residLaw.prod residLaw

lemma residLaw2_isProb : IsProbabilityMeasure residLaw2 := by
  have := residLaw_isProb
  unfold residLaw2
  infer_instance

/-- **`col_avg/1` MGF factorisation**: for independent `(ε, η)`, the separable quadratic+linear MGF factors exactly. -/
theorem col_shift_v1_mgf_factor (θ a b d : ℝ) :
    ∫ p, Real.exp (θ * ((a * |p.1| + b) ^ 2 + (d * p.2) ^ 2)) ∂residLaw2
      = (∫ e, Real.exp (θ * (a * |e| + b) ^ 2) ∂residLaw)
        * (∫ η, Real.exp (θ * d ^ 2 * η ^ 2) ∂residLaw) := by
  have := residLaw_isProb
  have e : (fun p : ℝ × ℝ => Real.exp (θ * ((a * |p.1| + b) ^ 2 + (d * p.2) ^ 2)))
      = fun p => Real.exp (θ * (a * |p.1| + b) ^ 2) * Real.exp (θ * d ^ 2 * p.2 ^ 2) := by
    funext p; rw [← Real.exp_add]; congr 1; ring
  unfold residLaw2
  rw [e, integral_prod_mul (f := fun e => Real.exp (θ * (a * |e| + b) ^ 2))
    (g := fun η => Real.exp (θ * d ^ 2 * η ^ 2))]

/-- **`col_avg/2` joint MGF bound**: applying `mgf_cross_le` to both independent coordinates. -/
theorem mgf_cross_two_le (θ a d α β : ℝ) :
    ∫ p, Real.exp (θ * ((a ^ 2 * p.1 ^ 2 + 2 * a * α * p.1) + (d ^ 2 * p.2 ^ 2 + 2 * d * β * p.2))) ∂residLaw2
      ≤ (∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw)
        * (∫ η, Real.exp (θ * d ^ 2 * η ^ 2) ∂residLaw)
        * Real.exp (θ ^ 2 * (a ^ 2 * α ^ 2 + d ^ 2 * β ^ 2) / 2) := by
  have := residLaw_isProb
  have e : (fun p : ℝ × ℝ => Real.exp (θ * ((a ^ 2 * p.1 ^ 2 + 2 * a * α * p.1) + (d ^ 2 * p.2 ^ 2 + 2 * d * β * p.2))))
      = fun p => Real.exp (θ * (a ^ 2 * p.1 ^ 2 + 2 * a * α * p.1))
          * Real.exp (θ * (d ^ 2 * p.2 ^ 2 + 2 * d * β * p.2)) := by
    funext p; rw [← Real.exp_add]; congr 1; ring
  unfold residLaw2
  rw [e, integral_prod_mul (f := fun e => Real.exp (θ * (a ^ 2 * e ^ 2 + 2 * a * α * e)))
    (g := fun η => Real.exp (θ * (d ^ 2 * η ^ 2 + 2 * d * β * η)))]
  have h1 := mgf_cross_le θ a α
  have h2 := mgf_cross_le θ d β
  have hn1 : 0 ≤ ∫ e, Real.exp (θ * (a ^ 2 * e ^ 2 + 2 * a * α * e)) ∂residLaw :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have hn2 : 0 ≤ (∫ e, Real.exp (θ * d ^ 2 * e ^ 2) ∂residLaw) * Real.exp (θ ^ 2 * d ^ 2 * β ^ 2 / 2) :=
    mul_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
  calc (∫ e, Real.exp (θ * (a ^ 2 * e ^ 2 + 2 * a * α * e)) ∂residLaw)
          * (∫ η, Real.exp (θ * (d ^ 2 * η ^ 2 + 2 * d * β * η)) ∂residLaw)
      ≤ ((∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw) * Real.exp (θ ^ 2 * a ^ 2 * α ^ 2 / 2))
          * ((∫ η, Real.exp (θ * d ^ 2 * η ^ 2) ∂residLaw) * Real.exp (θ ^ 2 * d ^ 2 * β ^ 2 / 2)) :=
        mul_le_mul h1 h2 (integral_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
    _ = (∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw) * (∫ η, Real.exp (θ * d ^ 2 * η ^ 2) ∂residLaw)
          * Real.exp (θ ^ 2 * (a ^ 2 * α ^ 2 + d ^ 2 * β ^ 2) / 2) := by
        rw [show Real.exp (θ ^ 2 * (a ^ 2 * α ^ 2 + d ^ 2 * β ^ 2) / 2)
            = Real.exp (θ ^ 2 * a ^ 2 * α ^ 2 / 2) * Real.exp (θ ^ 2 * d ^ 2 * β ^ 2 / 2) by
              rw [← Real.exp_add]; congr 1; ring]
        ring

/-! ## 4. Chernoff bound for the joint cross term (`col_avg/2`) -/

/-- General Chernoff bound for a sum of coordinate-dependent functions on `Measure.pi` over any measurable space. -/
theorem chernoff_pi_dep_gen {α : Type*} [MeasurableSpace α] (M : ℕ) (ν : Measure α) [IsProbabilityMeasure ν]
    (h : Fin M → α → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hint : ∀ s, Integrable (fun x => Real.exp (θ * h s x)) ν) (q : ℝ) :
    ((Measure.pi fun _ : Fin M => ν) {r | q ≤ ∑ s, h s (r s)}).toReal
      ≤ Real.exp (-θ * q) * ∏ s, ∫ x, Real.exp (θ * h s x) ∂ν := by
  set P := Measure.pi fun _ : Fin M => ν
  have e : (fun r : Fin M → α => Real.exp (θ * ∑ s, h s (r s)))
      = fun r => ∏ s, Real.exp (θ * h s (r s)) := by
    funext r; rw [← Real.exp_sum, Finset.mul_sum]
  have hint' : Integrable (fun r : Fin M → α => Real.exp (θ * ∑ s, h s (r s))) P := by
    rw [e]; exact Integrable.fintype_prod (f := fun s x => Real.exp (θ * h s x)) hint
  have hch : P.real {r | q ≤ ∑ s, h s (r s)}
      ≤ Real.exp (-θ * q) * mgf (fun r => ∑ s, h s (r s)) P θ :=
    measure_ge_le_exp_mul_mgf q hθ hint'
  have hm : mgf (fun r => ∑ s, h s (r s)) P θ = ∏ s, ∫ x, Real.exp (θ * h s x) ∂ν := by
    unfold mgf; rw [e]
    exact integral_fintype_prod_eq_prod (fun s x => Real.exp (θ * h s x))
  rw [hm, measureReal_def] at hch
  exact hch

lemma integrable_residLaw2_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) residLaw2 := by
  have := residLaw_isProb
  exact (integrable_residLaw hf).mul_prod (integrable_residLaw hg)

/-- Single-segment joint cross term. -/
def crossSeg2 (a d α β : ℝ) (p : ℝ × ℝ) : ℝ :=
  (a ^ 2 * p.1 ^ 2 + 2 * a * α * p.1) + (d ^ 2 * p.2 ^ 2 + 2 * d * β * p.2)

/-- **Uniform-weight `col_avg/2` Chernoff bound (the exact Python exponent).**
With `Y = (1/M) Σ_s ((a²ε_s² + 2aα_sε_s) + (d²η_s² + 2dβ_sη_s))` and Bessel bound `Σ_s (α_s² + β_s²) ≤ M μt`:
`P(Y ≥ y) ≤ exp(M (log M̄_a + log M̄_d - θ y + θ² max(a², d²) μt / 2))`. -/
theorem chernoff_cross_two_uniform (M : ℕ) (hM : 0 < M) (α β : Fin M → ℝ) (a d θ : ℝ) (hθ : 0 ≤ θ)
    (Mbar_a Mbar_d μt y : ℝ)
    (hMa : ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw ≤ Mbar_a)
    (hMd : ∫ η, Real.exp (θ * d ^ 2 * η ^ 2) ∂residLaw ≤ Mbar_d)
    (hαβ : ∑ s, (α s ^ 2 + β s ^ 2) ≤ M * μt) :
    ((Measure.pi fun _ : Fin M => residLaw2)
        {r | y ≤ (1 / M) * ∑ s, ((a ^ 2 * (r s).1 ^ 2 + 2 * a * α s * (r s).1)
              + (d ^ 2 * (r s).2 ^ 2 + 2 * d * β s * (r s).2))}).toReal
      ≤ Real.exp (M * (Real.log Mbar_a + Real.log Mbar_d - θ * y + θ ^ 2 * max (a ^ 2) (d ^ 2) * μt / 2)) := by
  have i1 := residLaw_isProb
  have i2 := residLaw2_isProb
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hv : (M : ℝ) * θ * (1 / (M : ℝ)) = θ := by field_simp
  have hset : {r : Fin M → ℝ × ℝ | y ≤ (1 / M) * ∑ s, ((a ^ 2 * (r s).1 ^ 2 + 2 * a * α s * (r s).1)
        + (d ^ 2 * (r s).2 ^ 2 + 2 * d * β s * (r s).2))}
      = {r | y ≤ ∑ s, (1 / (M : ℝ)) * crossSeg2 a d (α s) (β s) (r s)} := by
    ext r; simp only [Set.mem_ofPred_eq, Finset.mul_sum, crossSeg2]
  rw [hset]
  have heq_seg : ∀ s : Fin M, (fun p : ℝ × ℝ => Real.exp ((M * θ) * ((1 / (M : ℝ)) * crossSeg2 a d (α s) (β s) p)))
      = fun p => Real.exp (θ * (a ^ 2 * p.1 ^ 2 + 2 * a * α s * p.1))
          * Real.exp (θ * (d ^ 2 * p.2 ^ 2 + 2 * d * β s * p.2)) := by
    intro s; funext p; rw [← mul_assoc, hv, crossSeg2, mul_add, Real.exp_add]
  have hint : ∀ s : Fin M, Integrable (fun p : ℝ × ℝ =>
      Real.exp ((M * θ) * ((1 / (M : ℝ)) * crossSeg2 a d (α s) (β s) p))) residLaw2 := by
    intro s
    rw [heq_seg s]
    exact integrable_residLaw2_mul
      (f := fun e => Real.exp (θ * (a ^ 2 * e ^ 2 + 2 * a * α s * e)))
      (g := fun η => Real.exp (θ * (d ^ 2 * η ^ 2 + 2 * d * β s * η)))
      (by fun_prop) (by fun_prop)
  have hch := @chernoff_pi_dep_gen (ℝ × ℝ) _ M residLaw2 residLaw2_isProb
    (fun s p => (1 / (M : ℝ)) * crossSeg2 a d (α s) (β s) p)
    (M * θ) (mul_nonneg hMr.le hθ) hint y
  have hIa : 1 ≤ ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw :=
    one_le_mgf_sq (θ * a ^ 2) (mul_nonneg hθ (sq_nonneg a))
  have hId : 1 ≤ ∫ η, Real.exp (θ * d ^ 2 * η ^ 2) ∂residLaw :=
    one_le_mgf_sq (θ * d ^ 2) (mul_nonneg hθ (sq_nonneg d))
  have hMa0 : 0 < Mbar_a := by linarith
  have hMd0 : 0 < Mbar_d := by linarith
  have hprod : ∏ s : Fin M, ∫ p, Real.exp ((M * θ) * ((1 / (M : ℝ)) * crossSeg2 a d (α s) (β s) p)) ∂residLaw2
      ≤ ∏ s : Fin M, (Mbar_a * Mbar_d * Real.exp (θ ^ 2 * (a ^ 2 * α s ^ 2 + d ^ 2 * β s ^ 2) / 2)) := by
    refine Finset.prod_le_prod₀ (fun s _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun s _ => ?_
    have e2 : (fun p : ℝ × ℝ => Real.exp ((M * θ) * ((1 / (M : ℝ)) * crossSeg2 a d (α s) (β s) p)))
        = fun p => Real.exp (θ * ((a ^ 2 * p.1 ^ 2 + 2 * a * α s * p.1)
          + (d ^ 2 * p.2 ^ 2 + 2 * d * β s * p.2))) := by
      funext p; rw [← mul_assoc, hv, crossSeg2]
    rw [e2]
    refine le_trans (mgf_cross_two_le θ a d (α s) (β s)) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul hMa hMd (by linarith) hMa0.le
  have hprod2 : ∏ s : Fin M, (Mbar_a * Mbar_d * Real.exp (θ ^ 2 * (a ^ 2 * α s ^ 2 + d ^ 2 * β s ^ 2) / 2))
      = Real.exp (M * (Real.log Mbar_a + Real.log Mbar_d))
        * Real.exp (θ ^ 2 * (∑ s, (a ^ 2 * α s ^ 2 + d ^ 2 * β s ^ 2)) / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
      Real.exp_natCast_mul, Real.exp_add, Real.exp_log hMa0, Real.exp_log hMd0, Finset.mul_sum, Finset.sum_div]
  have hsum_le : ∑ s : Fin M, (a ^ 2 * α s ^ 2 + d ^ 2 * β s ^ 2)
      ≤ max (a ^ 2) (d ^ 2) * (M * μt) := by
    have hpt : ∀ s : Fin M, a ^ 2 * α s ^ 2 + d ^ 2 * β s ^ 2
        ≤ max (a ^ 2) (d ^ 2) * (α s ^ 2 + β s ^ 2) := fun s => by
      have h1 : a ^ 2 * α s ^ 2 ≤ max (a ^ 2) (d ^ 2) * α s ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      have h2 : d ^ 2 * β s ^ 2 ≤ max (a ^ 2) (d ^ 2) * β s ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      linarith
    calc ∑ s, (a ^ 2 * α s ^ 2 + d ^ 2 * β s ^ 2)
        ≤ ∑ s, max (a ^ 2) (d ^ 2) * (α s ^ 2 + β s ^ 2) := Finset.sum_le_sum fun s _ => hpt s
      _ = max (a ^ 2) (d ^ 2) * ∑ s, (α s ^ 2 + β s ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ max (a ^ 2) (d ^ 2) * (M * μt) :=
          mul_le_mul_of_nonneg_left hαβ (le_trans (sq_nonneg a) (le_max_left _ _))
  have hexp : Real.exp (θ ^ 2 * (∑ s, (a ^ 2 * α s ^ 2 + d ^ 2 * β s ^ 2)) / 2)
      ≤ Real.exp (θ ^ 2 * (max (a ^ 2) (d ^ 2) * (M * μt)) / 2) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ θ ^ 2 := sq_nonneg θ
    nlinarith
  calc ((Measure.pi fun _ : Fin M => residLaw2)
          {r | y ≤ ∑ s, (1 / (M : ℝ)) * crossSeg2 a d (α s) (β s) (r s)}).toReal
      ≤ Real.exp (-(M * θ) * y) * (Real.exp (M * (Real.log Mbar_a + Real.log Mbar_d))
          * Real.exp (θ ^ 2 * (max (a ^ 2) (d ^ 2) * (M * μt)) / 2)) :=
        hch.trans (mul_le_mul_of_nonneg_left
          (hprod.trans (hprod2.le.trans (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le)))
          (Real.exp_pos _).le)
    _ = Real.exp (M * (Real.log Mbar_a + Real.log Mbar_d - θ * y + θ ^ 2 * max (a ^ 2) (d ^ 2) * μt / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## 5. Certificate statement (`col_avg/2` layer cake) -/

/-- Joint cross-term variable `Y` on `(Fin M → ℝ × ℝ)`. -/
noncomputable def crossY2 (M : ℕ) (a d : ℝ) (α β : Fin M → ℝ) (r : Fin M → ℝ × ℝ) : ℝ :=
  (1 / M) * ∑ s, ((a ^ 2 * (r s).1 ^ 2 + 2 * a * α s * (r s).1)
    + (d ^ 2 * (r s).2 ^ 2 + 2 * d * β s * (r s).2))

lemma measurable_crossY2 (M : ℕ) (a d : ℝ) (α β : Fin M → ℝ) : Measurable (crossY2 M a d α β) := by
  unfold crossY2
  fun_prop

/-- **Shift-averaged miss with both sub-bin and fd-column cross terms (Python mixture form).**
On the product residual law `Measure.pi (fun _ : Fin M => residLaw2)` (pushed forward from the independent uniform
per-segment shifts `(u_s, v_s) ~ U[0, 1)²` by `GwReach.law_subbin` and `no_clamping_residual_eq_cellRep`):
for any integrable stage miss `miss r ≤ g (crossY2 M a d α β r)` with `g` monotone, worst-case cap `miss r ≤ b J`,
nondecreasing level values `g (q j) ≤ b j ≤ b (j + 1)`, and rigorous Chernoff tails `τ j`,
`E miss ≤ b 0 + Σ_{j<J} (b (j+1) - b j) τ j`. -/
theorem col_shift_averaged_miss_cross_top (M : ℕ) (hM : 0 < M) (α β : Fin M → ℝ) (a d μt : ℝ)
    (hαβ : ∑ s, (α s ^ 2 + β s ^ 2) ≤ M * μt) (miss : (Fin M → ℝ × ℝ) → ℝ)
    (hmi : Integrable miss (Measure.pi fun _ : Fin M => residLaw2))
    (g : ℝ → ℝ) (hg : Monotone g) (hmiss : ∀ r, miss r ≤ g (crossY2 M a d α β r))
    (q b : ℕ → ℝ) (hq : Monotone q) (J : ℕ) (hbq : ∀ j < J, g (q j) ≤ b j) (hb : ∀ j < J, b j ≤ b (j + 1))
    (htop : ∀ r, miss r ≤ b J) (θ Mbar_a Mbar_d yev τ : ℕ → ℝ) (hθ : ∀ j, 0 ≤ θ j)
    (hMa : ∀ j < J, ∫ e, Real.exp (θ j * a ^ 2 * e ^ 2) ∂residLaw ≤ Mbar_a j)
    (hMd : ∀ j < J, ∫ η, Real.exp (θ j * d ^ 2 * η ^ 2) ∂residLaw ≤ Mbar_d j)
    (hyev : ∀ j < J, yev j ≤ q j)
    (hτ : ∀ j < J, min 1 (Real.exp (M * (Real.log (Mbar_a j) + Real.log (Mbar_d j)
        - θ j * yev j + θ j ^ 2 * max (a ^ 2) (d ^ 2) * μt / 2))) ≤ τ j) :
    ∫ r, miss r ∂(Measure.pi fun _ : Fin M => residLaw2)
      ≤ b 0 + ∑ j ∈ Finset.range J, (b (j + 1) - b j) * τ j := by
  have i2 := residLaw2_isProb
  refine layer_cake_values _ _ (measurable_crossY2 M a d α β) miss hmi q b hq J
    hb (fun r j hj hQ => le_trans (hmiss r) (le_trans (hg hQ) (hbq j hj))) htop τ ?_
  intro j hj
  refine le_trans ?_ (hτ j hj)
  refine le_min ?_ ?_
  · rw [← measureReal_def]; exact measureReal_le_one
  · have hsub : {r : Fin M → ℝ × ℝ | q j < crossY2 M a d α β r}
        ⊆ {r | yev j ≤ (1 / M) * ∑ s, ((a ^ 2 * (r s).1 ^ 2 + 2 * a * α s * (r s).1)
              + (d ^ 2 * (r s).2 ^ 2 + 2 * d * β s * (r s).2))} :=
      fun r hr => le_trans (hyev j hj) (le_of_lt hr)
    exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
      (chernoff_cross_two_uniform M hM α β a d (θ j) (hθ j) (Mbar_a j) (Mbar_d j) μt (yev j)
        (hMa j hj) (hMd j hj) hαβ)

end PruneTree
