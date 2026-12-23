-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeCompose
import GwExponent.Algebra.PipeBinKL
import GwExponent.Algebra.PipeKLData

/-!
# Cor. 2.2 (b): KL form of Theorem 2.1 (package `PipeKLForm`)

Source: COMPOSE.md Cor. 2.2 (b): with `π' = π - (1 + ε) ∑ q - ∑ ξ`, if `Γ₀ ≤ π'/20` then `κ ≥ 0.8 π'`.
"Either the front end carries Ω(π') nats, or the back end's footprint mass is Ω(π')."

Extra hypothesis versus the notes: absolute continuity `jointPlanted = 0 → jointNull = 0` (needed for the
finite KL to be the true divergence; it holds for product laws with `|μ| < 1`). The forward version
`KL(Law₁ ‖ ρ × Law₀) ≥ kl(π' ‖ Γ₀)` is not formalised (it needs monotonicity of `klBin` in both arguments; not used
downstream).

Statements.
* `hit_set_planted_ge`: `π' ≤ ∑_{a ∈ Hs} jointPlanted a` and `∑_{a ∈ Hs} jointNull a ≤ Γ₀` for the finite set
  `Hs = {(θ, o) | θ ∈ hitSet R E o N}` of `Θ × O`.
* `compose_kl`: `Γ₀ ≤ π'/20 → 0.8 π' ≤ κ(F)`.

Proof plan.
* `hit_set_planted_ge`: `∑_{a ∈ Hs} jointPlanted a = hitProb ρ P F R E N` (`Finset.sum_filter`,
  `Fintype.sum_prod_type`, `Finset.sum_fiberwise` for `pushLaw`); then `alarm_le_hit`. The null side is
  `hitProb ρ (fun _ => P0) …` and `hit_null_le_gamma0`.
* `compose_kl`: put `b = ∑_{Hs} jointPlanted`, `a = ∑_{Hs} jointNull`. `klFin_ge_klBin` gives `klBin a b ≤ κ`.
  If `π' ≤ 0`: `κ ≥ 0` (`klFin_ge_klBin` with `S = ∅`, `klBin 0 0 = 0`) and `0.8 π' ≤ 0`. If `π' > 0`:
  `0 ≤ a ≤ Γ₀ ≤ π'/20 ≤ b/20`. If `b = 1` then the complement has planted mass 0, so null mass 0
  (`habs`), so `a = 1`, contradicting `a ≤ b/20`. So `b < 1` and `klBin_ge_lin` gives `0.8 b ≤ klBin a b`;
  `π' ≤ b`.
  The joint laws are probability vectors: `∑ jointPlanted = ∑_θ ρ_θ ∑_o pushLaw = 1` (`Finset.sum_fiberwise`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {Θ Ω O J : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ω] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]

omit [DecidableEq Θ] in
/-- The joint law `(θ, F)` of a family of product-type laws `Q θ` is a probability vector when the prior
and every `Q θ` are probability vectors. -/
private lemma isProb_jointPlanted (ρ : Θ → ℝ) (hρ : IsProb ρ) (Q : Θ → Ω → ℝ) (hQ : ∀ θ, IsProb (Q θ))
    (F : Ω → O) : IsProb (jointPlanted ρ Q F) := by
  refine ⟨fun a => ?_, ?_⟩
  · simp only [jointPlanted, pushLaw]
    exact mul_nonneg (hρ.1 _) (Finset.sum_nonneg fun ω _ => (hQ a.1).1 ω)
  · rw [Fintype.sum_prod_type]
    have hrow : ∀ θ, ∑ o, jointPlanted ρ Q F (θ, o) = ρ θ := by
      intro θ
      simp only [jointPlanted]
      rw [← Finset.mul_sum]
      unfold pushLaw
      rw [Finset.sum_fiberwise univ (fun ω => F ω) (Q θ), (hQ θ).2, mul_one]
    simp only [hrow]
    exact hρ.2

omit [Fintype J] in
/-- The hit-set sum of a joint law is the hit probability of the corresponding sample law. -/
private lemma sum_hitSet_jointPlanted (ρ : Θ → ℝ) (Q : Θ → Ω → ℝ) (F : Ω → O)
    (R : O → List Bool → Option J) (E : J → Finset Θ) (N : ℕ) :
    ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointPlanted ρ Q F a =
      hitProb ρ Q F R E N := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  unfold hitProb evProb
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [jointPlanted, pushLaw, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
  have step1 : ∀ x, (if θ ∈ hitSet R E x N then ∑ x_1, (if F x_1 = x then ρ θ * Q θ x_1 else 0) else 0) =
      ∑ x_1, (if F x_1 = x then (if θ ∈ hitSet R E x N then ρ θ * Q θ x_1 else 0) else 0) := by
    intro x
    by_cases h : θ ∈ hitSet R E x N <;> simp [h]
  simp only [step1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [Finset.sum_ite_eq]

theorem hit_set_planted_ge (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hρ : IsProb ρ)
    (hP : ∀ θ, IsProb (P θ)) (hP0 : IsProb P0)
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (E : J → Finset Θ) (q ξ δ : J → ℝ) (ε : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j)) (hδ : ∀ j, mass ρ (E j) ≤ δ j)
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true) :
    plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j ≤
        ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointPlanted ρ P F a ∧
      ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointNull ρ P0 F a ≤
        gamma0 P0 F R δ N := by
  have hA := alarm_le_hit ρ P hρ hP F T R N E q ξ ε hfoot alarm hpos
  have hN := hit_null_le_gamma0 ρ hρ P0 hP0 F R N E δ hδ
  have hPl : ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointPlanted ρ P F a =
      hitProb ρ P F R E N := sum_hitSet_jointPlanted ρ P F R E N
  have hNl : ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointNull ρ P0 F a =
      hitProb ρ (fun _ => P0) F R E N := sum_hitSet_jointPlanted ρ (fun _ => P0) F R E N
  exact ⟨by linarith, by linarith⟩

/-- **COMPOSE Cor. 2.2 (b)**, KL form. -/
theorem compose_kl (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hρ : IsProb ρ)
    (hP : ∀ θ, IsProb (P θ)) (hP0 : IsProb P0)
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (E : J → Finset Θ) (q ξ δ : J → ℝ) (ε : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j)) (hδ : ∀ j, mass ρ (E j) ≤ δ j)
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true)
    (habs : ∀ a, jointPlanted ρ P F a = 0 → jointNull ρ P0 F a = 0)
    (hsmall : gamma0 P0 F R δ N ≤ (plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j) / 20) :
    4 / 5 * (plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j) ≤ decoupKL ρ P P0 F := by
  have hPJ : IsProb (jointPlanted ρ P F) := isProb_jointPlanted ρ hρ P hP F
  have hNJ : IsProb (jointNull ρ P0 F) :=
    isProb_jointPlanted ρ hρ (fun _ => P0) (fun _ => hP0) F
  obtain ⟨hb, ha⟩ := hit_set_planted_ge ρ P P0 hρ hP hP0 F T R N E q ξ δ ε hfoot hδ alarm hpos
  have hkl : klBin (∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointNull ρ P0 F a)
      (∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointPlanted ρ P F a) ≤
      decoupKL ρ P P0 F :=
    klFin_ge_klBin _ _ hNJ hPJ habs _
  have ha0 : 0 ≤ ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointNull ρ P0 F a :=
    Finset.sum_nonneg fun a _ => hNJ.1 a
  rcases le_or_gt (plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j) 0 with hp0 | hp0
  · -- the empty set gives `0 ≤ κ`
    have hK : klBin (∑ a ∈ (∅ : Finset (Θ × O)), jointNull ρ P0 F a)
        (∑ a ∈ (∅ : Finset (Θ × O)), jointPlanted ρ P F a) ≤ decoupKL ρ P P0 F :=
      klFin_ge_klBin _ _ hNJ hPJ habs _
    rw [Finset.sum_empty, Finset.sum_empty] at hK
    have h00 : klBin 0 0 = 0 := by simp [klBin]
    rw [h00] at hK
    linarith
  · have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
      (univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N))) (fun a _ _ => hPJ.1 a)
    rw [hPJ.2] at hsub
    have hb1 : ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointPlanted ρ P F a < 1 := by
      rcases hsub.eq_or_lt with heq | hlt
      · exfalso
        -- the complement has planted mass 0, hence null mass 0, so the null mass of the hit set is 1
        have hs := Finset.sum_add_sum_compl (univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N))
          (jointPlanted ρ P F)
        have hcomp : ∑ a ∈ (univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N))ᶜ,
            jointPlanted ρ P F a = 0 := by
          linarith [hPJ.2]
        have hcz : ∀ a ∈ (univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N))ᶜ,
            jointPlanted ρ P F a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hPJ.1 a).1 hcomp
        have hcomp' : ∑ a ∈ (univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N))ᶜ,
            jointNull ρ P0 F a = 0 :=
          Finset.sum_eq_zero fun a ha' => habs a (hcz a ha')
        have hs' := Finset.sum_add_sum_compl (univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N))
          (jointNull ρ P0 F)
        have hA1 : ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointNull ρ P0 F a = 1 := by
          linarith [hNJ.2]
        linarith
      · exact hlt
    have hab : ∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointNull ρ P0 F a ≤
        (∑ a ∈ univ.filter (fun a : Θ × O => a.1 ∈ hitSet R E a.2 N), jointPlanted ρ P F a) / 20 := by
      linarith
    have hlin := klBin_ge_lin ha0 hab hb1
    linarith

end GwExponent.Algebra
