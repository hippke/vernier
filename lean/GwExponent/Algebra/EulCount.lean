-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulDefs

/-!
# Permutations versus `k`-subsets (package `EulCount`)

Source: CONJS.md Thm 1' (ii) (the product rule of polarisation in symmetrised form; the counting step).
Notation: for `π ∈ S_j` and `hkl : k + l = j`, `hdSet hkl π = π([0,k))` and `tlSet hkl π = π([k,j))`.

Statements.
* `eul_tl_compl`: `π([k,j)) = π([0,k))ᶜ`.
* `eul_hd_card`: `|π([0,k))| = k`.
* `eul_sum_perm_image`: `∑_π F(π([0,k))) = k! l! ∑_{|I| = k} F I` for every `F : Finset (Fin j) → ℝ`.

Proof plan.
* `eul_tl_compl`: `Finset.ext`; a row `c = π r`; `r` has value `< k` or `≥ k` (`Fin.cast`, `Fin.castAdd`, `Fin.natAdd`,
  `Fin.addCases` / `omega` on values); `π` injective.
* `eul_hd_card`: `Finset.card_image_of_injective` (composition of injective maps), `card_fin`.
* `eul_sum_perm_image`: `Finset.sum_fiberwise_of_maps_to` with the map `π ↦ π([0,k))` into `univ.powersetCard k`
  (`mem_powersetCard`, `eul_hd_card`); each fibre over `I` has `k! l!` elements: it is in bijection with
  `Perm (Fin k) × Perm (Fin l)` (fix one `π₀` in the fibre — exists by `Finset.exists_subset_card_eq`/an order
  enumeration `I.orderEmbOfFin` and `Iᶜ.orderEmbOfFin`, glued with `Fin.append` and `Equiv.ofBijective` — and send
  `π ↦ π₀⁻¹ π`, which preserves `[0,k)`; `Equiv.Perm.subtypePerm`/`Equiv.Perm.sumCongr` through `finSumFinEquiv` and `Fin.cast`).
  Alternative: `card` of the fibre via `MulAction`/stabiliser (`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`)
  for the action of `S_j` on `k`-subsets: the orbit is all `k`-subsets (`Nat.choose` many, `Finset.card_powersetCard`)
  and `j! / binom(j,k) = k! l!` (`Nat.choose_mul_factorial_mul_factorial`). Then `Finset.sum_const`, `nsmul_eq_mul`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `π([0,k))` for `hkl : k + l = j`. -/
def hdSet {j k l : ℕ} (hkl : k + l = j) (π : Equiv.Perm (Fin j)) : Finset (Fin j) :=
  univ.image (fun i : Fin k => π (Fin.cast hkl (Fin.castAdd l i)))

/-- `π([k,j))` for `hkl : k + l = j`. -/
def tlSet {j k l : ℕ} (hkl : k + l = j) (π : Equiv.Perm (Fin j)) : Finset (Fin j) :=
  univ.image (fun i : Fin l => π (Fin.cast hkl (Fin.natAdd k i)))

/-- `π([0,k))` and `π([k,j))` split the rows: the tail is the complement of the head. -/
private lemma eul_tl_compl_aux {j k l : ℕ} (hkl : k + l = j) (π : Equiv.Perm (Fin j)) :
    tlSet hkl π = (hdSet hkl π)ᶜ := by
  ext c
  simp only [tlSet, hdSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl]
  constructor
  · rintro ⟨i, rfl⟩ ⟨i', hi'⟩
    have h1 := congrArg Fin.val (π.injective hi')
    have h2 := i'.isLt
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  · intro h
    by_cases hlt : (π.symm c).val < k
    · exfalso
      apply h
      refine ⟨⟨(π.symm c).val, hlt⟩, ?_⟩
      have e : Fin.cast hkl (Fin.castAdd l ⟨(π.symm c).val, hlt⟩) = π.symm c :=
        Fin.ext (by simp)
      rw [e, Equiv.apply_symm_apply]
    · have hr := (π.symm c).isLt
      refine ⟨⟨(π.symm c).val - k, by omega⟩, ?_⟩
      have e : Fin.cast hkl (Fin.natAdd k ⟨(π.symm c).val - k, by omega⟩) = π.symm c :=
        Fin.ext (by simp; omega)
      rw [e, Equiv.apply_symm_apply]

/-- Injectivity of the head map `i ↦ π (Fin.cast hkl (Fin.castAdd l i))`. -/
private lemma hdSet_inj {j k l : ℕ} (hkl : k + l = j) (π : Equiv.Perm (Fin j)) :
    Function.Injective (fun i : Fin k => π (Fin.cast hkl (Fin.castAdd l i))) := by
  intro a b h
  have h1 := congrArg Fin.val (π.injective h)
  apply Fin.ext
  simpa using h1

/-- The head set has `k` elements. -/
private lemma hdSet_card_aux {j k l : ℕ} (hkl : k + l = j) (π : Equiv.Perm (Fin j)) :
    (hdSet hkl π).card = k := by
  rw [hdSet, Finset.card_image_of_injective _ (hdSet_inj hkl π)]
  simp

/-- Composing with a permutation on the left moves the head set by its image. -/
private lemma hdSet_mul {j k l : ℕ} (hkl : k + l = j) (σ π : Equiv.Perm (Fin j)) :
    hdSet hkl (σ * π) = (hdSet hkl π).image σ := by
  unfold hdSet
  rw [Finset.image_image]
  rfl

/-- Any two finsets of equal cardinality are carried onto each other by a permutation. -/
private lemma exists_perm_image_eq {j : ℕ} (I J : Finset (Fin j)) (hIJ : I.card = J.card) :
    ∃ σ : Equiv.Perm (Fin j), I.image σ = J := by
  have hc : Fintype.card {x // x ∈ I} = Fintype.card {x // x ∈ J} := by
    simp [hIJ]
  have hc' : Fintype.card {x // x ∉ I} = Fintype.card {x // x ∉ J} := by
    simp [Fintype.card_subtype_compl, hIJ]
  let e := Fintype.equivOfCardEq hc
  let f := Fintype.equivOfCardEq hc'
  let σ : Equiv.Perm (Fin j) := Equiv.subtypeCongr e f
  have hin : ∀ x, x ∈ I → σ x ∈ J := by
    intro x hx
    have : σ x = (e ⟨x, hx⟩).1 := by
      simp [σ, Equiv.subtypeCongr, Equiv.sumCompl, hx]
    rw [this]
    exact (e ⟨x, hx⟩).2
  have hout : ∀ x, x ∉ I → σ x ∉ J := by
    intro x hx
    have : σ x = (f ⟨x, hx⟩).1 := by
      simp [σ, Equiv.subtypeCongr, Equiv.sumCompl, hx]
    rw [this]
    exact (f ⟨x, hx⟩).2
  refine ⟨σ, ?_⟩
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hin x hx
  · intro y hy
    rw [Finset.mem_image]
    refine ⟨σ⁻¹ y, ?_, by simp⟩
    by_contra hnot
    exact hout (σ⁻¹ y) hnot (by simpa using hy)

/-- Permutations whose head set is `I` and `J` (of equal size) are equinumerous: left
multiplication by a permutation carrying `I` onto `J` is a bijection between the two fibres. -/
private lemma hdFibre_card_eq {j k l : ℕ} (hkl : k + l = j) (I J : Finset (Fin j)) (hIJ : I.card = J.card) :
    (univ.filter fun π : Equiv.Perm (Fin j) => hdSet hkl π = I).card =
      (univ.filter fun π : Equiv.Perm (Fin j) => hdSet hkl π = J).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq I J hIJ
  apply Finset.card_nbij' (fun π => σ * π) (fun π => σ⁻¹ * π)
  · intro π hπ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [hdSet_mul, hπ, hσ]
  · intro π hπ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [hdSet_mul, hπ, ← hσ, Finset.image_image]
    have hid : (⇑σ⁻¹ ∘ ⇑σ) = id := funext fun x => by simp
    rw [hid, Finset.image_id]
  · intro π _
    simp
  · intro π _
    simp

/-- Every head fibre `{π : π([0,k)) = I}` has `k! l!` elements (counting the `j!` permutations
over the `binom(j,k)` possible head sets). -/
private lemma hdFibre_card {j k l : ℕ} (hkl : k + l = j) (I : Finset (Fin j)) (hI : I.card = k) :
    (univ.filter fun π : Equiv.Perm (Fin j) => hdSet hkl π = I).card = k.factorial * l.factorial := by
  have hmaps : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin j))),
      hdSet hkl π ∈ (univ : Finset (Fin j)).powersetCard k := fun π _ =>
    Finset.mem_powersetCard.2 ⟨subset_univ _, hdSet_card_aux hkl π⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := hdSet hkl) (s := univ)
    (t := (univ : Finset (Fin j)).powersetCard k) (fun π hπ => Finset.mem_coe.2 (hmaps π hπ))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [Finset.sum_congr rfl (fun J hJ => hdFibre_card_eq hkl J I
    ((Finset.mem_powersetCard.1 hJ).2.trans hI.symm)), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hk : k ≤ j := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial hk
  have hjk : j - k = l := by omega
  rw [hjk] at hch
  have hpos : 0 < j.choose k := Nat.choose_pos hk
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [← hsum, ← hch]
  ring

theorem eul_tl_compl {j k l : ℕ} (hkl : k + l = j) (π : Equiv.Perm (Fin j)) :
    tlSet hkl π = (hdSet hkl π)ᶜ := by
  exact eul_tl_compl_aux hkl π

theorem eul_hd_card {j k l : ℕ} (hkl : k + l = j) (π : Equiv.Perm (Fin j)) : (hdSet hkl π).card = k := by
  exact hdSet_card_aux hkl π

theorem eul_sum_perm_image {j k l : ℕ} (hkl : k + l = j) (F : Finset (Fin j) → ℝ) :
    ∑ π : Equiv.Perm (Fin j), F (hdSet hkl π) =
      (k.factorial : ℝ) * (l.factorial : ℝ) * ∑ I ∈ (univ : Finset (Fin j)).powersetCard k, F I := by
  have hmaps : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin j))),
      hdSet hkl π ∈ (univ : Finset (Fin j)).powersetCard k := fun π _ =>
    Finset.mem_powersetCard.2 ⟨subset_univ _, hdSet_card_aux hkl π⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIk : I.card = k := (Finset.mem_powersetCard.1 hI).2
  have hinner : ∑ π ∈ (univ : Finset (Equiv.Perm (Fin j))).filter (fun π => hdSet hkl π = I),
      F (hdSet hkl π) = ∑ π ∈ (univ : Finset (Equiv.Perm (Fin j))).filter (fun π => hdSet hkl π = I), F I :=
    Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.1 hπ).2]
  rw [hinner, Finset.sum_const, hdFibre_card hkl I hIk, nsmul_eq_mul]
  push_cast
  ring

end GwExponent.Algebra
