-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineWords

/-!
# Nested generators give nested ONZ bases (package `SpineTrainRep`)

The circuit provides generators with arbitrary (uncontrolled) relative pieces: `G'_g(u ++ v) = ∑_{g'} G_{g'}(u) R_{g g'}(v)`.
If `ψ` spans the same space as `G` (every `G g` a combination of the `ψ k`) and every `ψ'_{k'}` is a combination of the
`G'_g`, then `ψ'_{k'}(u ++ v) = ∑_k ψ_k(u) R'_{k k'}(v)`. This is MLS Lemma 4.1's "the phi exist by the nesting";
only the representation is transported, its norms are controlled later by `SpineCore` (the isometric core), not by
the relative pieces (whose span can be `s²`, MLS sect. 5.1).

Proof plan. `rep_of_gen`: substitute `G g' u = ∑_k A g' k ψ k u`, exchange sums (`Finset.sum_comm`,
`Finset.mul_sum`, `Finset.sum_mul`); `R' k v := ∑_{g'} A g' k * Q g' v`. `rep_of_nest`: `ψ' k' = ∑_g B k' g G' g`,
apply `rep_of_gen` termwise (or directly: `R'_k := ∑_g B k' g ∑_{g'} A g' k R_{g g'}`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rep_of_gen {a b s : ℕ} {G ψ : Fin s → (Fin a → ι) → ℝ}
    (hGψ : ∃ A : Fin s → Fin s → ℝ, ∀ g u, G g u = ∑ k, A g k * ψ k u)
    (F : (Fin (a + b) → ι) → ℝ)
    (hF : ∃ Q : Fin s → (Fin b → ι) → ℝ, ∀ u v, F (Fin.append u v) = ∑ g, G g u * Q g v) :
    ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, F (Fin.append u v) = ∑ k, ψ k u * R k v := by
  obtain ⟨A, hA⟩ := hGψ
  obtain ⟨Q, hQ⟩ := hF
  refine ⟨fun k v => ∑ g, A g k * Q g v, fun u v => ?_⟩
  rw [hQ u v]
  simp only [hA, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => by ring

theorem rep_of_nest {a b s : ℕ} {G ψ : Fin s → (Fin a → ι) → ℝ} {G' ψ' : Fin s → (Fin (a + b) → ι) → ℝ}
    (hGψ : ∃ A : Fin s → Fin s → ℝ, ∀ g u, G g u = ∑ k, A g k * ψ k u)
    (hψ'G' : ∃ B : Fin s → Fin s → ℝ, ∀ k w, ψ' k w = ∑ g, B k g * G' g w)
    (hnest : ∀ g, ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, G' g (Fin.append u v) = ∑ g', G g' u * R g' v) :
    ∀ k', ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, ψ' k' (Fin.append u v) = ∑ k, ψ k u * R k v := by
  intro k'
  obtain ⟨B, hB⟩ := hψ'G'
  choose R hR using hnest
  have key : ∀ u v, ψ' k' (Fin.append u v) = ∑ g', G g' u * ∑ g, B k' g * R g g' v := by
    intro u v
    rw [hB k' (Fin.append u v)]
    simp only [hR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun g _ => by ring
  exact rep_of_gen hGψ (ψ' k') ⟨fun g' v => ∑ g, B k' g * R g g' v, fun u v => key u v⟩

end GwExponent.Algebra
