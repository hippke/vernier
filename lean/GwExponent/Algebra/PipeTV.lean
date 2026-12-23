-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeDefs

/-!
# Total variation and the decoupling distance: basic facts (package `PipeTV`)

Source: COMPOSE.md Def. 1.1 ("both are non-increasing under any map that does not read Y", "for a decision
event A that is a function of (U, M): Δ ≤ η").

Statements.
* `tvFin_symm`, `tvFin_nonneg`.
* `sum_sub_le_tvFin`: if `∑ p = ∑ q` then `∑_{a ∈ S} (p a - q a) ≤ tvFin p q` for every `S`.
* `tvFin_le_of_forall`: conversely, if `∑ p = ∑ q` and every `∑_S (p - q) ≤ c`, then `tvFin p q ≤ c`.
* `decoupDist_eq_avg`: `η(F) = ∑_θ ρ_θ TV(P_θ^F, P₀^F)` for `ρ ≥ 0`.
* `decoupDist_comp`: `η(G ∘ F) ≤ η(F)` (data processing, `ρ ≥ 0`).
* `decoupDist_triangle`: `η_P(F) ≤ ∑_θ ρ_θ TV(P_θ^F, P'_θ^F) + η_{P'}(F)` (`ρ ≥ 0`).
* `event_le_decoup`: for an event `A θ o` of the label and the output,
  `∑_θ ρ_θ P_θ(A θ (F ·)) ≤ η(F) + ∑_θ ρ_θ P₀(A θ (F ·))` (probability laws).
* `decoupDist_const`: a constant front end has `η = 0`.
* `uniformPrior_isProb`, `prodLaw_isProb` (`|μ| ≤ 1`), `nullLaw_isProb`: the model laws are probability vectors.

Proof plan.
* `sum_sub_le_tvFin`: `∑_S (p - q) ≤ ∑_{S} |p - q|`, and `∑_S (p-q) = -∑_{Sᶜ} (p - q) ≤ ∑_{Sᶜ} |p-q|`
  (`Finset.sum_add_sum_compl`); add and halve.
* `tvFin_le_of_forall`: take `S = univ.filter (fun a => q a ≤ p a)`; then `∑_S (p - q) = ∑_S |p - q|` and
  `∑_{Sᶜ} |p - q| = ∑_{Sᶜ} (q - p) = ∑_S (p - q)` (equal totals), so `tvFin = ∑_S (p - q)`.
* `decoupDist_eq_avg`: `Fintype.sum_prod_type`, `|ρ a - ρ b| = ρ |a - b|` (`abs_mul`, `abs_of_nonneg`),
  `Finset.mul_sum`, `Finset.sum_div`.
* `decoupDist_comp`: by `decoupDist_eq_avg` reduce to one label; `pushLaw P (G ∘ F) o' = ∑_{o : G o = o'} pushLaw P F o`
  (`Finset.sum_fiberwise`), triangle inequality `Finset.abs_sum_le_sum_abs`, regroup (`Finset.sum_fiberwise` again).
* `decoupDist_triangle`: `decoupDist_eq_avg` twice and `|a - c| ≤ |a - b| + |b - c|` termwise.
* `event_le_decoup`: let `S = {(θ, o) | A θ o}`; `∑_θ ρ_θ P_θ(A θ ∘ F) = ∑_{a ∈ S} jointPlanted a`
  (`Finset.sum_fiberwise` over `F`, `Fintype.sum_prod_type`), same for the null; totals are both `∑ ρ`
  (`∑_o pushLaw P o = ∑ P = 1`); apply `sum_sub_le_tvFin`.
* `prodLaw_isProb`: copy `prodLaw_nonneg'`/`prodLaw_sum'` (private, `Streaming/Truncate.lean` lines 37-49);
  `nullLaw_isProb` is the case `μ = 0`; `uniformPrior_isProb`: `Finset.sum_const`, `Fintype.card_pos`.
* `decoupDist_const`: `pushLaw P (fun _ => o₀) o = if o = o₀ then 1 else 0` for a probability law, so the two
  joint laws coincide.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section TV

variable {α : Type*} [Fintype α]

theorem tvFin_symm (p q : α → ℝ) : tvFin p q = tvFin q p := by
  unfold tvFin
  congr 1
  exact Finset.sum_congr rfl fun a _ => abs_sub_comm (p a) (q a)

theorem tvFin_nonneg (p q : α → ℝ) : 0 ≤ tvFin p q := by
  unfold tvFin
  exact div_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) (by norm_num)

/-- Triangle inequality for the total variation distance. -/
private lemma tvFin_triangle (a b c : α → ℝ) : tvFin a c ≤ tvFin a b + tvFin b c := by
  have h : ∑ x, |a x - c x| ≤ ∑ x, (|a x - b x| + |b x - c x|) :=
    Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
  rw [Finset.sum_add_distrib] at h
  unfold tvFin
  linarith

theorem sum_sub_le_tvFin (p q : α → ℝ) (hpq : ∑ a, p a = ∑ a, q a) (S : Finset α) :
    ∑ a ∈ S, (p a - q a) ≤ tvFin p q := by
  classical
  have hsum : ∑ a, (p a - q a) = 0 := by rw [Finset.sum_sub_distrib, hpq, sub_self]
  have h1 : ∑ a ∈ S, (p a - q a) + ∑ a ∈ Sᶜ, (p a - q a) = 0 := by
    rw [Finset.sum_add_sum_compl]; exact hsum
  have h2 : ∑ a ∈ S, (p a - q a) ≤ ∑ a ∈ S, |p a - q a| :=
    Finset.sum_le_sum fun a _ => le_abs_self _
  have h3 : ∑ a ∈ Sᶜ, -(p a - q a) ≤ ∑ a ∈ Sᶜ, |p a - q a| :=
    Finset.sum_le_sum fun a _ => neg_le_abs _
  rw [Finset.sum_neg_distrib] at h3
  have h4 : ∑ a, |p a - q a| = ∑ a ∈ S, |p a - q a| + ∑ a ∈ Sᶜ, |p a - q a| :=
    (Finset.sum_add_sum_compl S _).symm
  unfold tvFin
  linarith

theorem tvFin_le_of_forall (p q : α → ℝ) (hpq : ∑ a, p a = ∑ a, q a) {c : ℝ}
    (hc : ∀ S : Finset α, ∑ a ∈ S, (p a - q a) ≤ c) : tvFin p q ≤ c := by
  classical
  have hsum : ∑ a, (p a - q a) = 0 := by rw [Finset.sum_sub_distrib, hpq, sub_self]
  have h1 : ∑ a ∈ univ.filter (fun a => q a ≤ p a), (p a - q a)
      + ∑ a ∈ (univ.filter (fun a => q a ≤ p a))ᶜ, (p a - q a) = 0 := by
    rw [Finset.sum_add_sum_compl]; exact hsum
  have hA : ∑ a ∈ univ.filter (fun a => q a ≤ p a), |p a - q a|
      = ∑ a ∈ univ.filter (fun a => q a ≤ p a), (p a - q a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2)
  have hB : ∑ a ∈ (univ.filter (fun a => q a ≤ p a))ᶜ, |p a - q a|
      = ∑ a ∈ (univ.filter (fun a => q a ≤ p a))ᶜ, -(p a - q a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have h : p a < q a := by
      by_contra hlt
      exact (Finset.mem_compl.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hlt⟩)
    exact abs_of_neg (sub_neg.mpr h)
  have hB' : ∑ a ∈ (univ.filter (fun a => q a ≤ p a))ᶜ, |p a - q a|
      = -∑ a ∈ (univ.filter (fun a => q a ≤ p a))ᶜ, (p a - q a) := by
    rw [hB, Finset.sum_neg_distrib]
  have h4 : ∑ a, |p a - q a| = ∑ a ∈ univ.filter (fun a => q a ≤ p a), |p a - q a|
      + ∑ a ∈ (univ.filter (fun a => q a ≤ p a))ᶜ, |p a - q a| :=
    (Finset.sum_add_sum_compl _ _).symm
  have hc' := hc (univ.filter (fun a => q a ≤ p a))
  unfold tvFin
  linarith

end TV

section Decoup

variable {Θ Ω O : Type*} [Fintype Θ] [Fintype Ω] [Fintype O] [DecidableEq O]

omit [DecidableEq O] in
/-- Total variation is invariant under the output map: pushing both laws through `G` cannot increase it. -/
private lemma tvFin_map_le {O' : Type*} [Fintype O'] [DecidableEq O'] (G : O → O') (a b : O → ℝ) :
    tvFin (fun o' => ∑ o ∈ univ.filter (fun o => G o = o'), a o)
      (fun o' => ∑ o ∈ univ.filter (fun o => G o = o'), b o) ≤ tvFin a b := by
  have h : ∑ o', |∑ o ∈ univ.filter (fun o => G o = o'), a o - ∑ o ∈ univ.filter (fun o => G o = o'), b o|
      ≤ ∑ o', ∑ o ∈ univ.filter (fun o => G o = o'), |a o - b o| := by
    refine Finset.sum_le_sum fun o' _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_fiberwise univ G (fun o => |a o - b o|)] at h
  simp only [tvFin]
  linarith

/-- Pushing a law through `G ∘ F` is the pushforward through `F` followed by the fibres of `G`. -/
private lemma pushLaw_comp {O' : Type*} [Fintype O'] [DecidableEq O'] (P : Ω → ℝ) (F : Ω → O) (G : O → O') :
    pushLaw P (fun ω => G (F ω)) = fun o' => ∑ o ∈ univ.filter (fun o => G o = o'), pushLaw P F o := by
  funext o'
  simp only [pushLaw, Finset.sum_filter]
  have hswap : ∀ o, (if G o = o' then ∑ ω, (if F ω = o then P ω else 0) else 0)
      = ∑ ω, (if G o = o' then (if F ω = o then P ω else 0) else 0) := by
    intro o
    split_ifs <;> simp
  simp only [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (F ω)]
  · simp
  · intro o _ ho
    simp [Ne.symm ho]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Law of the output `F` as a sum of the sample weights: `∑_o P(F = o) = ∑_ω P ω`. -/
private lemma pushLaw_sum (P : Ω → ℝ) (F : Ω → O) : ∑ o, pushLaw P F o = ∑ ω, P ω := by
  unfold pushLaw
  exact Finset.sum_fiberwise univ F P

/-- Weighted sums of a function of the output: `∑_ω w (F ω) P ω = ∑_o w o P(F = o)`. -/
private lemma sum_comp_mul (P : Ω → ℝ) (F : Ω → O) (w : O → ℝ) :
    ∑ ω, w (F ω) * P ω = ∑ o, w o * pushLaw P F o := by
  unfold pushLaw
  calc ∑ ω, w (F ω) * P ω = ∑ o, ∑ ω ∈ univ.filter (fun ω => F ω = o), w (F ω) * P ω :=
        (Finset.sum_fiberwise univ F (fun ω => w (F ω) * P ω)).symm
    _ = ∑ o, ∑ ω ∈ univ.filter (fun ω => F ω = o), w o * P ω := by
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ = ∑ o, w o * ∑ ω ∈ univ.filter (fun ω => F ω = o), P ω := by
        simp only [Finset.mul_sum]

/-- Event probability of a function of the output, weighted by a scalar. -/
private lemma mul_evProb_comp (r : ℝ) (p : Ω → ℝ) (F : Ω → O) (A : O → Bool) :
    r * evProb p (fun ω => A (F ω)) = ∑ o, if A o then r * pushLaw p F o else 0 := by
  have h : evProb p (fun ω => A (F ω)) = ∑ o, (if A o then (1 : ℝ) else 0) * pushLaw p F o := by
    rw [← sum_comp_mul p F (fun o => if A o then (1 : ℝ) else 0)]
    unfold evProb
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  split_ifs <;> ring

/-- Total mass of the planted joint law: `∑_{θ,o} ρ_θ P_θ(F = o) = ∑_θ ρ_θ ∑_ω P_θ ω`. -/
private lemma sum_jointPlanted (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (F : Ω → O) :
    ∑ a : Θ × O, jointPlanted ρ P F a = ∑ θ, ρ θ * ∑ ω, P θ ω := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [jointPlanted]
  rw [← Finset.mul_sum, pushLaw_sum]

/-- Total mass of the null joint law. -/
private lemma sum_jointNull (ρ : Θ → ℝ) (P0 : Ω → ℝ) (F : Ω → O) :
    ∑ a : Θ × O, jointNull ρ P0 F a = ∑ θ, ρ θ * ∑ ω, P0 ω := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [jointNull]
  rw [← Finset.mul_sum, pushLaw_sum]

omit [Fintype O] in
/-- Law of a constant output: all mass sits on the single value `o₀`. -/
private lemma pushLaw_const (P : Ω → ℝ) (o₀ o : O) :
    pushLaw P (fun _ => o₀) o = if o = o₀ then ∑ ω, P ω else 0 := by
  unfold pushLaw
  by_cases h : o = o₀
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem decoupDist_eq_avg (ρ : Θ → ℝ) (hρ : ∀ θ, 0 ≤ ρ θ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (F : Ω → O) :
    decoupDist ρ P P0 F = ∑ θ, ρ θ * tvFin (pushLaw (P θ) F) (pushLaw P0 F) := by
  simp only [decoupDist, tvFin, jointPlanted, jointNull]
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hρ θ)]

theorem decoupDist_comp {O' : Type*} [Fintype O'] [DecidableEq O'] (ρ : Θ → ℝ) (hρ : ∀ θ, 0 ≤ ρ θ)
    (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (F : Ω → O) (G : O → O') :
    decoupDist ρ P P0 (fun ω => G (F ω)) ≤ decoupDist ρ P P0 F := by
  rw [decoupDist_eq_avg ρ hρ P P0 (fun ω => G (F ω)), decoupDist_eq_avg ρ hρ P P0 F]
  refine Finset.sum_le_sum fun θ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hρ θ)
  rw [pushLaw_comp (P θ) F G, pushLaw_comp P0 F G]
  exact tvFin_map_le G _ _

theorem decoupDist_triangle (ρ : Θ → ℝ) (hρ : ∀ θ, 0 ≤ ρ θ) (P P' : Θ → Ω → ℝ) (P0 : Ω → ℝ)
    (F : Ω → O) :
    decoupDist ρ P P0 F ≤
      ∑ θ, ρ θ * tvFin (pushLaw (P θ) F) (pushLaw (P' θ) F) + decoupDist ρ P' P0 F := by
  rw [decoupDist_eq_avg ρ hρ P P0 F, decoupDist_eq_avg ρ hρ P' P0 F, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (tvFin_triangle _ _ _) (hρ θ)

theorem event_le_decoup (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hP : ∀ θ, ∑ ω, P θ ω = 1)
    (hP0 : ∑ ω, P0 ω = 1) (F : Ω → O) (A : Θ → O → Bool) :
    ∑ θ, ρ θ * evProb (P θ) (fun ω => A θ (F ω)) ≤
      decoupDist ρ P P0 F + ∑ θ, ρ θ * evProb P0 (fun ω => A θ (F ω)) := by
  have hsum : ∑ a : Θ × O, jointPlanted ρ P F a = ∑ a : Θ × O, jointNull ρ P0 F a := by
    rw [sum_jointPlanted, sum_jointNull]
    simp only [hP, hP0, mul_one]
  have eP : ∑ θ, ρ θ * evProb (P θ) (fun ω => A θ (F ω))
      = ∑ a ∈ univ.filter (fun a : Θ × O => A a.1 a.2), jointPlanted ρ P F a := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [mul_evProb_comp (ρ θ) (P θ) F (A θ)]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp [jointPlanted]
  have eN : ∑ θ, ρ θ * evProb P0 (fun ω => A θ (F ω))
      = ∑ a ∈ univ.filter (fun a : Θ × O => A a.1 a.2), jointNull ρ P0 F a := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [mul_evProb_comp (ρ θ) P0 F (A θ)]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp [jointNull]
  have h1 := sum_sub_le_tvFin (jointPlanted ρ P F) (jointNull ρ P0 F) hsum
    (univ.filter (fun a : Θ × O => A a.1 a.2))
  rw [Finset.sum_sub_distrib] at h1
  unfold decoupDist
  rw [eP, eN]
  linarith

theorem decoupDist_const (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hP : ∀ θ, ∑ ω, P θ ω = 1)
    (hP0 : ∑ ω, P0 ω = 1) (o₀ : O) :
    decoupDist ρ P P0 (fun _ => o₀) = 0 := by
  have hfun : jointPlanted ρ P (fun _ => o₀) = jointNull ρ P0 (fun _ => o₀) := by
    funext a
    simp only [jointPlanted, jointNull]
    rw [pushLaw_const, pushLaw_const, hP a.1, hP0]
  unfold decoupDist
  rw [hfun]
  simp only [tvFin]
  simp

end Decoup

theorem uniformPrior_isProb (Θ : Type*) [Fintype Θ] [Nonempty Θ] : IsProb (uniformPrior Θ) := by
  have hpos : 0 < Fintype.card Θ := Fintype.card_pos
  have hc : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold IsProb
  refine ⟨fun a => ?_, ?_⟩
  · simp only [uniformPrior]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · simp only [uniformPrior]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- Sign weights of a coordinate are nonnegative when the mean is at most `1` in absolute value. -/
private lemma pipeTV_signWeight_nonneg {a : ℝ} (ha : |a| ≤ 1) (s : Bool) : 0 ≤ (1 + a * sgn s) / 2 := by
  have h := abs_le.mp ha
  cases s <;> simp [sgn] <;> linarith [h.1, h.2]

/-- The two sign weights of a coordinate sum to one. -/
private lemma pipeTV_sum_signWeight (a : ℝ) : ∑ s : Bool, (1 + a * sgn s) / 2 = 1 := by
  simp [sgn]
  ring

/-- Product sign laws are nonnegative. -/
private lemma pipeTV_prodLaw_nonneg {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, |μ i| ≤ 1)
    (x : ι → Bool) : 0 ≤ prodLaw μ x :=
  Finset.prod_nonneg (fun j _ => pipeTV_signWeight_nonneg (hμ j) (x j))

/-- Product sign laws are normalised. -/
private lemma pipeTV_prodLaw_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) :
    ∑ x, prodLaw μ x = 1 := by
  have h : ∑ x, prodLaw μ x = ∏ j, ∑ s : Bool, (1 + μ j * sgn s) / 2 :=
    (Fintype.prod_sum (fun j (s : Bool) => (1 + μ j * sgn s) / 2)).symm
  rw [h]
  exact Finset.prod_eq_one (fun j _ => pipeTV_sum_signWeight (μ j))

theorem prodLaw_isProb {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (hμ : ∀ i, |μ i| ≤ 1) :
    IsProb (prodLaw μ) := by
  unfold IsProb
  exact ⟨pipeTV_prodLaw_nonneg hμ, pipeTV_prodLaw_sum μ⟩

theorem nullLaw_isProb {ι : Type*} [Fintype ι] [DecidableEq ι] : IsProb (nullLaw (ι := ι)) := by
  exact prodLaw_isProb (fun _ : ι => (0 : ℝ)) (fun _ => by norm_num)

end GwExponent.Algebra
