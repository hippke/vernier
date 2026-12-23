-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeLiftFoot
import GwExponent.Algebra.PipeDefs
import GwExponent.Algebra.Unconditional

/-!
# Instances of the footprint currency: ordered-lift tests and read-once branching programs (package `PipeFootInst`)

Source: COMPOSE.md Prop. 2.8 (a) and `ROUTING.md` (individual test estimate).

Model: `Ω = ι → Bool`, uniform prior, `P θ = prodLaw (μ θ)`, null `nullLaw`, Boolean test `T`, `f = 1[T]`,
`p = evProb nullLaw T`.

**What the proved Lean results give (deviation from the notes).** The notes' footprint has a *relative* error
`(1 + n^{-1/12}) p + n^{-K}`. Its low-degree step uses Bonami-Beckner hypercontractivity
(`‖f_j‖ ≤ L^{j/2} ‖f‖_{1+1/L} ≤ e^K L^{j/2}(p + n^{-K})`), which is not in Lean. Without it, the low-degree part is
bounded by `‖f_j‖ ≤ σ ≤ √p` (`degNormSq_le_nullVar`), an **additive** error `c_low √p`. So we prove:
* `lift_isFootprint` (unconditional): footprint `(E, ε = 0, ξ = (∑_{j<s} √(K_j/j!)) √p + 16 Λ⁷ η^{⌊s/8⌋} G)` at rate `p`.
* `lift_isFootprint_rel` (named hypothesis `LevelBound`, the hypercontractive level inequality): relative footprint
  `(E, ε = ∑_{j<s} √(K_j/j!) A_j, ξ = ε τ + tail)`.
* `roabp_isFootprint`: a read-once oblivious branching program (`ROABP`, well formed) computing `1[T]`, with
  `k₀ = 1`, `G = √p`, `r ≤ #V + 1`.
* `chirp_roabp_isFootprint`: the chirp instance with no hypothesis on the chirp (`chirp_frame_uncond`,
  `chirp_oneSlot`, `frame_of_oneSlot`, `chirp_normSq`): `δ = 729·Cbox8·h¹⁶ (#V+1) / (m⁶ η²)`, and
  `ξ = (∑_{1≤j<s} √(260 h² (h²)^{j-1} / (m · j!)) + 16 (max 1 h)⁷ η^{⌊s/8⌋}) √p`.

Proof plan.
* Common step: `evProb (prodLaw y) T = mlExt f y` (unfold, `expect`, `if_pos`/`ite_mul`), so
  `evProb (prodLaw (μ θ)) T = p + shift μ f θ` (`nullLaw` is `prodLaw 0` by definition).
  `∑_{θ ∉ E} (1/N)(p + shift θ) = (#(θ ∉ E)/N) p + (1/N) ∑_{θ ∉ E} shift θ ≤ p + …` (`p ≥ 0`, `#(θ∉E) ≤ N`).
* `lift_isFootprint`: `lift_footprint_core`, then `degPart_frame` with `hlow` for each `j < s`, and
  `√(degNormSq f j) ≤ √(nullVar f) ≤ √p` (`degNormSq_le_nullVar`; `nullVar f ≤ E₀ f² = E₀ f = p` since `f² = f`).
  Mass: `mass (uniformPrior Θ) E = |E|/|Θ|` (`Finset.sum_const`, `nsmul_eq_mul`).
* `lift_isFootprint_rel`: the same with `LevelBound` instead of `√p`.
* `roabp_isFootprint`: `lift_isFootprint` with `g = sortedLift P.pos P.cubeFun`, `D = card ι`, `k₀ = 1`
  (`ROABP.pos_injective`, `sortedLift_supported`, `sortedLift_isLift`; `scaleLen 1 g = g` by `funext`/`one_pow`/`div_one`;
  `normSqUpTo = nullVar ≤ p` by `sortedLift_normSq`; `hT` rewrites `cubeFun` as `1[T]`), `ROABP.hankelRank_le`,
  and `k0 ^ 16 = 1`, `max 1 (1 * √H)`.
* `chirp_roabp_isFootprint`: `roabp_isFootprint` with `K₈ = 729 Cbox8 h¹⁶/m⁶` (`chirp_frame_uncond m hm h 8`),
  `Klow j = 260 h²/m · (h²)^{j-1}` (`frame_of_oneSlot (chirp_oneSlot m hm h) (fun θ => (chirp_normSq m hm h θ).le)`),
  `H = h²`, `√(h²) = h` (`Real.sqrt_sq`, `0 ≤ h`); `|chirpMean| ≤ 1` is not needed (only expectations of `f`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Hypercontractive level inequality (ROUTING.md, Bonami-Beckner step): `‖f_j‖ ≤ A_j (E₀ f + τ)` for `1 ≤ j < s`.
Named hypothesis: not proved in Lean. -/
def LevelBound {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (s : ℕ) (A : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j < s → Real.sqrt (degNormSq f j) ≤ A j * (expect nullLaw f + τ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- An event's probability is the expectation of its indicator. -/
private lemma pfi_evProb_eq_expect (P : (ι → Bool) → ℝ) (T : (ι → Bool) → Bool) :
    evProb P T = GwExponent.Streaming.expect P (fun x => if T x then (1 : ℝ) else 0) := by
  unfold evProb GwExponent.Streaming.expect
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : T x = true <;> simp [hx]

/-- The fair product law is nonnegative. -/
private lemma pfi_nullLaw_nonneg (x : ι → Bool) : 0 ≤ nullLaw x := by
  unfold nullLaw prodLaw
  refine Finset.prod_nonneg fun j _ => ?_
  simp

/-- The null pass probability of a Boolean event is nonnegative. -/
private lemma pfi_evProb_null_nonneg (T : (ι → Bool) → Bool) : 0 ≤ evProb nullLaw T :=
  Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact pfi_nullLaw_nonneg x
    · exact le_rfl

/-- Planted pass probability = mean shift of the indicator + null pass probability. -/
private lemma pfi_evProb_prodLaw (μ : Θ → ι → ℝ) (T : (ι → Bool) → Bool) (θ : Θ) :
    evProb (prodLaw (μ θ)) T =
      shift μ (fun x => if T x then (1 : ℝ) else 0) θ + evProb nullLaw T := by
  have h0 : mlExt (fun x => if T x then (1 : ℝ) else 0) 0 = evProb nullLaw T := by
    rw [pfi_evProb_eq_expect]
    rfl
  rw [shift, h0, pfi_evProb_eq_expect (prodLaw (μ θ)) T]
  unfold mlExt
  ring

/-- Prior mass of a label set under the uniform prior is `|E| / |Θ|`. -/
private lemma pfi_mass_uniform (E : Finset Θ) :
    mass (uniformPrior Θ) E = (E.card : ℝ) / (Fintype.card Θ : ℝ) := by
  simp only [mass, uniformPrior, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Off the exceptional set, the planted pass probabilities add up to at most the null rate plus the
mean shift of the indicator (the common step of all four footprints). -/
private lemma pfi_footprint_sum (μ : Θ → ι → ℝ) (T : (ι → Bool) → Bool) (E : Finset Θ) :
    ∑ θ ∈ univ.filter (fun θ => θ ∉ E), uniformPrior Θ θ * evProb (prodLaw (μ θ)) T ≤
      evProb nullLaw T +
        (∑ θ ∈ univ.filter (fun θ => θ ∉ E), shift μ (fun x => if T x then (1 : ℝ) else 0) θ) /
          (Fintype.card Θ : ℝ) := by
  have hp : 0 ≤ evProb nullLaw T := pfi_evProb_null_nonneg T
  have hpt : ∀ θ, uniformPrior Θ θ * evProb (prodLaw (μ θ)) T =
      (1 / (Fintype.card Θ : ℝ)) * shift μ (fun x => if T x then (1 : ℝ) else 0) θ +
        (1 / (Fintype.card Θ : ℝ)) * evProb nullLaw T := by
    intro θ
    rw [pfi_evProb_prodLaw μ T θ]
    unfold uniformPrior
    ring
  have hcard : ((univ.filter (fun θ => θ ∉ E)).card : ℝ) ≤ (Fintype.card Θ : ℝ) := by
    exact_mod_cast ((Finset.card_filter_le (Finset.univ : Finset Θ) _).trans Finset.card_univ.le)
  have hkey : ((univ.filter (fun θ => θ ∉ E)).card : ℝ) *
      ((1 / (Fintype.card Θ : ℝ)) * evProb nullLaw T) ≤ evProb nullLaw T := by
    by_cases hN : (Fintype.card Θ : ℝ) = 0
    · simp [hN, hp]
    · have hpos : 0 < (Fintype.card Θ : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)
      have h1 : ((univ.filter (fun θ => θ ∉ E)).card : ℝ) * (1 / (Fintype.card Θ : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hpos]
        exact hcard
      calc ((univ.filter (fun θ => θ ∉ E)).card : ℝ) *
            ((1 / (Fintype.card Θ : ℝ)) * evProb nullLaw T)
          = (((univ.filter (fun θ => θ ∉ E)).card : ℝ) * (1 / (Fintype.card Θ : ℝ))) *
              evProb nullLaw T := by ring
        _ ≤ 1 * evProb nullLaw T := mul_le_mul_of_nonneg_right h1 hp
        _ = evProb nullLaw T := one_mul _
  have hs1 : ∑ θ ∈ univ.filter (fun θ => θ ∉ E),
        (1 / (Fintype.card Θ : ℝ)) * shift μ (fun x => if T x then (1 : ℝ) else 0) θ =
      (1 / (Fintype.card Θ : ℝ)) *
        ∑ θ ∈ univ.filter (fun θ => θ ∉ E), shift μ (fun x => if T x then (1 : ℝ) else 0) θ := by
    rw [Finset.mul_sum]
  have hs2 : ∑ θ ∈ univ.filter (fun θ => θ ∉ E),
        (1 / (Fintype.card Θ : ℝ)) * evProb nullLaw T =
      ((univ.filter (fun θ => θ ∉ E)).card : ℝ) * ((1 / (Fintype.card Θ : ℝ)) * evProb nullLaw T) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have e : (1 / (Fintype.card Θ : ℝ)) *
        ∑ θ ∈ univ.filter (fun θ => θ ∉ E), shift μ (fun x => if T x then (1 : ℝ) else 0) θ =
      (∑ θ ∈ univ.filter (fun θ => θ ∉ E), shift μ (fun x => if T x then (1 : ℝ) else 0) θ) /
        (Fintype.card Θ : ℝ) := by
    ring
  simp only [hpt]
  rw [Finset.sum_add_distrib, hs1, hs2]
  linarith [hkey, e]

/-- Low-degree part: each degree `j` of the chirp-type frame contributes `√(K_j/j!)` times the bound on
`‖f_j‖` (`degPart_frame`). -/
private lemma pfi_low_degree (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (K : ℕ → ℝ) (s : ℕ)
    (hlow : ∀ j, 1 ≤ j → j < s → FrameBound μ j (K j)) (B : ℕ → ℝ)
    (hB : ∀ j, 1 ≤ j → j < s → Real.sqrt (degNormSq f j) ≤ B j) :
    ∑ j ∈ Ico 1 s, eθ (fun θ => |degPart f j (μ θ)|) ≤
      ∑ j ∈ Ico 1 s, Real.sqrt (K j / (j.factorial : ℝ)) * B j := by
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  exact (degPart_frame μ f (hlow j hj.1 hj.2)).trans
    (mul_le_mul_of_nonneg_left (hB j hj.1 hj.2) (Real.sqrt_nonneg _))

/-- The null variance of a Boolean indicator is at most its null pass probability. -/
private lemma pfi_nullVar_le (T : (ι → Bool) → Bool) :
    nullVar (fun x => if T x then (1 : ℝ) else 0) ≤ evProb nullLaw T := by
  have hE : GwExponent.Streaming.expect nullLaw (fun x => if T x then (1 : ℝ) else 0) = evProb nullLaw T :=
    (pfi_evProb_eq_expect nullLaw T).symm
  have h2 : GwExponent.Streaming.expect nullLaw (fun x => (if T x then (1 : ℝ) else 0) ^ 2) = evProb nullLaw T := by
    rw [← hE]
    unfold GwExponent.Streaming.expect
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : T x = true <;> simp [hx]
  simp only [nullVar]
  rw [h2, hE]
  linarith [sq_nonneg (evProb nullLaw T)]

/-- `√‖f_j‖ ≤ √p` for the indicator `f` of `T`, `j ≥ 1`. -/
private lemma pfi_sqrt_degNormSq_le (T : (ι → Bool) → Bool) {j : ℕ} (hj : 1 ≤ j) :
    Real.sqrt (degNormSq (fun x => if T x then (1 : ℝ) else 0) j) ≤ Real.sqrt (evProb nullLaw T) :=
  Real.sqrt_le_sqrt ((degNormSq_le_nullVar (fun x => if T x then (1 : ℝ) else 0) hj).trans
    (pfi_nullVar_le T))

theorem lift_isFootprint (μ : Θ → ι → ℝ) (T : (ι → Bool) → Bool) (g : List ι → ℝ) (D : ℕ)
    (hsupp : SupportedLen g D) (hlift : IsLift (fun x => if T x then (1 : ℝ) else 0) g)
    {k0 H K8 G η : ℝ} (hk0 : 0 < k0)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hG : Real.sqrt (normSqUpTo (scaleLen k0 g) D) ≤ G) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (s : ℕ) (Klow : ℕ → ℝ) (hlow : ∀ j, 1 ≤ j → j < s → FrameBound μ j (Klow j)) :
    ∃ E : Finset Θ, mass (uniformPrior Θ) E ≤ k0 ^ 16 * K8 * hankelRank g / η ^ 2 ∧
      IsFootprint (uniformPrior Θ) (fun θ => prodLaw (μ θ)) T E (evProb nullLaw T) 0
        ((∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ))) * Real.sqrt (evProb nullLaw T) +
          16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G) := by
  obtain ⟨E, hmass, hcore⟩ := lift_footprint_core μ (fun x => if T x then (1 : ℝ) else 0) g D hsupp
    hlift hk0 hH hH0 hK8 hF8 hG hη0 hη s
  refine ⟨E, by rw [pfi_mass_uniform]; exact hmass, ?_⟩
  have hlowb : ∑ j ∈ Ico 1 s,
        eθ (fun θ => |degPart (fun x => if T x then (1 : ℝ) else 0) j (μ θ)|) ≤
      (∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ))) * Real.sqrt (evProb nullLaw T) := by
    rw [Finset.sum_mul]
    exact pfi_low_degree μ _ Klow s hlow (fun _ => Real.sqrt (evProb nullLaw T))
      (fun j hj1 _ => pfi_sqrt_degNormSq_le T hj1)
  have hsum := pfi_footprint_sum μ T E
  unfold IsFootprint
  beta_reduce
  simp only [add_zero, one_mul]
  linarith [hsum, hcore, hlowb]

theorem lift_isFootprint_rel (μ : Θ → ι → ℝ) (T : (ι → Bool) → Bool) (g : List ι → ℝ) (D : ℕ)
    (hsupp : SupportedLen g D) (hlift : IsLift (fun x => if T x then (1 : ℝ) else 0) g)
    {k0 H K8 G η : ℝ} (hk0 : 0 < k0)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hG : Real.sqrt (normSqUpTo (scaleLen k0 g) D) ≤ G) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (s : ℕ) (Klow : ℕ → ℝ) (hlow : ∀ j, 1 ≤ j → j < s → FrameBound μ j (Klow j))
    (A : ℕ → ℝ) (τ : ℝ) (hlev : LevelBound (fun x => if T x then (1 : ℝ) else 0) s A τ) :
    ∃ E : Finset Θ, mass (uniformPrior Θ) E ≤ k0 ^ 16 * K8 * hankelRank g / η ^ 2 ∧
      IsFootprint (uniformPrior Θ) (fun θ => prodLaw (μ θ)) T E (evProb nullLaw T)
        (∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * A j)
        ((∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * A j) * τ +
          16 * (max 1 (k0 * Real.sqrt H)) ^ 7 * η ^ (s / 8) * G) := by
  obtain ⟨E, hmass, hcore⟩ := lift_footprint_core μ (fun x => if T x then (1 : ℝ) else 0) g D hsupp
    hlift hk0 hH hH0 hK8 hF8 hG hη0 hη s
  refine ⟨E, by rw [pfi_mass_uniform]; exact hmass, ?_⟩
  have hE : GwExponent.Streaming.expect nullLaw (fun x => if T x then (1 : ℝ) else 0) = evProb nullLaw T :=
    (pfi_evProb_eq_expect nullLaw T).symm
  have hlowb : ∑ j ∈ Ico 1 s,
        eθ (fun θ => |degPart (fun x => if T x then (1 : ℝ) else 0) j (μ θ)|) ≤
      ∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * (A j * (evProb nullLaw T + τ)) :=
    pfi_low_degree μ _ Klow s hlow (fun j => A j * (evProb nullLaw T + τ))
      (fun j hj1 hj2 => by
        have h := hlev j hj1 hj2
        rwa [hE] at h)
  have hrew : ∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * (A j * (evProb nullLaw T + τ)) =
      (∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * A j) * evProb nullLaw T +
        (∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * A j) * τ := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum := pfi_footprint_sum μ T E
  have e2 : (1 + ∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * A j) * evProb nullLaw T =
      evProb nullLaw T +
        (∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * A j) * evProb nullLaw T := by
    ring
  unfold IsFootprint
  beta_reduce
  linarith [hsum, hcore, hlowb, hrew, e2]

theorem roabp_isFootprint {V : Type*} [Fintype V] [DecidableEq V] (μ : Θ → ι → ℝ)
    (T : (ι → Bool) → Bool) (P : ROABP ι V) (hP : P.WF)
    (hT : ∀ x, P.cubeFun x = if T x then (1 : ℝ) else 0) {H K8 η : ℝ}
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (hK8 : 0 ≤ K8) (hF8 : FrameBound μ 8 K8)
    (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (s : ℕ) (Klow : ℕ → ℝ) (hlow : ∀ j, 1 ≤ j → j < s → FrameBound μ j (Klow j)) :
    ∃ E : Finset Θ, mass (uniformPrior Θ) E ≤ K8 * ((Fintype.card V : ℝ) + 1) / η ^ 2 ∧
      IsFootprint (uniformPrior Θ) (fun θ => prodLaw (μ θ)) T E (evProb nullLaw T) 0
        ((∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) +
            16 * (max 1 (Real.sqrt H)) ^ 7 * η ^ (s / 8)) * Real.sqrt (evProb nullLaw T)) := by
  have hpos := ROABP.pos_injective P hP
  have hc : P.cubeFun = fun x => if T x then (1 : ℝ) else 0 := funext hT
  have hlift : IsLift (fun x => if T x then (1 : ℝ) else 0) (sortedLift P.pos P.cubeFun) :=
    Eq.mp (congrArg (fun F => IsLift F (sortedLift P.pos P.cubeFun)) hc)
      (sortedLift_isLift P.pos hpos P.cubeFun)
  have hscale : scaleLen 1 (sortedLift P.pos P.cubeFun) = sortedLift P.pos P.cubeFun := by
    funext I
    simp [scaleLen]
  have hG : Real.sqrt (normSqUpTo (scaleLen 1 (sortedLift P.pos P.cubeFun)) (Fintype.card ι)) ≤
      Real.sqrt (evProb nullLaw T) := by
    rw [hscale, sortedLift_normSq P.pos hpos, hc]
    exact Real.sqrt_le_sqrt (pfi_nullVar_le T)
  obtain ⟨E, hmass, hfoot⟩ := lift_isFootprint μ T
    (sortedLift P.pos P.cubeFun) (Fintype.card ι) (sortedLift_supported P.pos P.cubeFun) hlift
    (k0 := 1) zero_lt_one hH hH0 hK8 hF8 hG hη0 hη s Klow hlow
  refine ⟨E, ?_, ?_⟩
  · have hr : (hankelRank (sortedLift P.pos P.cubeFun) : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
      exact_mod_cast ROABP.hankelRank_le P hP
    refine hmass.trans ?_
    rw [one_pow, one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hK8) (sq_nonneg η)
  · simp only [one_mul] at hfoot
    unfold IsFootprint at hfoot ⊢
    refine le_trans hfoot (le_of_eq ?_)
    ring

theorem chirp_roabp_isFootprint (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h)
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : (CIdx m → Bool) → Bool) (P : ROABP (CIdx m) V) (hP : P.WF)
    (hT : ∀ x, P.cubeFun x = if T x then (1 : ℝ) else 0) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (s : ℕ) :
    ∃ E : Finset (Label m),
      mass (uniformPrior (Label m)) E ≤
        729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 * ((Fintype.card V : ℝ) + 1) / η ^ 2 ∧
      IsFootprint (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) T E
        (evProb nullLaw T) 0
        ((∑ j ∈ Ico 1 s, Real.sqrt (260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1) / (j.factorial : ℝ)) +
            16 * (max 1 h) ^ 7 * η ^ (s / 8)) * Real.sqrt (evProb nullLaw T)) := by
  have hK8 : 0 ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by positivity
  have hF8 : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) := by
    have h8 := chirp_frame_uncond m hm h 8 le_rfl
    rw [show 2 * 8 = 16 from rfl] at h8
    exact h8
  have hlow : ∀ j, 1 ≤ j → j < s →
      FrameBound (chirpMean m h) j (260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1)) :=
    fun j hj _ => frame_of_oneSlot (chirpMean m h) (chirp_oneSlot m hm h)
      (fun θ => (chirp_normSq m hm h θ).le) (sq_nonneg h) j hj
  have hH : ∀ θ, ∑ i, chirpMean m h θ i ^ 2 ≤ h ^ 2 := fun θ => (chirp_normSq m hm h θ).le
  obtain ⟨E, hmass, hfoot⟩ := roabp_isFootprint (chirpMean m h) T P hP hT hH (sq_nonneg h) hK8 hF8
    hη0 hη s (fun j : ℕ => 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1)) hlow
  refine ⟨E, hmass, ?_⟩
  have hsq : Real.sqrt (h ^ 2) = h := Real.sqrt_sq hh
  rw [hsq] at hfoot
  unfold IsFootprint at hfoot ⊢
  beta_reduce at hfoot
  refine le_trans hfoot (le_of_eq ?_)
  ring

end GwExponent.Algebra
