-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# A direction that raises every near gate

Deterministic convex geometry. Near gates (`|Fᵢ - bᵢ| ≤ h`) of the clause have
`Fᵢ ≥ bᵢ - h ≥ -h`. Project their gradients onto `V` (`dim ≤ r - 1`); each moves by `≤ η`. By
Carathéodory (`Convex.caratheodory`/`convexHull_eq_union`) every point of the convex hull of the
projections is a convex combination of `≤ r` of them, so by `hsep` its norm is `≥ L⁻² - η > 0`.
The hull is compact; let `p` be its closest point to `0` and `w = p/‖p‖ ∈ V`; the obtuse-angle
criterion gives `⟪w, q⟫ ≥ ‖p‖` for all hull points `q`, and `⟪w, gᵢ⟫ = ⟪w, P_V gᵢ⟫` since `w ∈ V`.
The near set is nonempty because of `hfail` and `hpass`.
-/

namespace GwExponent

/-- A vector whose distance to a subspace is at most `η` is moved by at most `η` by the
orthogonal projection onto that subspace. -/
private lemma norm_sub_starProjection_le {d : ℕ} (V : Submodule ℝ (Sp d)) (g : Sp d) {η : ℝ}
    (hg : Metric.infDist g (V : Set (Sp d)) ≤ η) : ‖g - V.starProjection g‖ ≤ η := by
  rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  exact hg

/-- Closest-point criterion: if `p` is a nearest point of a convex set `K` to `0`, then
`‖p‖² ≤ ⟪p, q⟫` for every `q ∈ K`. -/
private lemma sq_norm_le_inner_of_closest {d : ℕ} {K : Set (Sp d)} (hK : Convex ℝ K) {p : Sp d}
    (hp : p ∈ K) (hmin : ‖(0 : Sp d) - p‖ = ⨅ w : K, ‖(0 : Sp d) - w‖) {q : Sp d} (hq : q ∈ K) :
    ‖p‖ ^ 2 ≤ inner ℝ p q := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hp).1 hmin q hq
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- A finite affinely independent family of points of a subspace `V` has at most
`finrank V + 1` members. -/
private lemma card_le_of_affineIndependent {d r : ℕ} (V : Submodule ℝ (Sp d))
    (hV : Module.finrank ℝ V ≤ r - 1) (hr : 1 ≤ r) (t : Finset (Sp d))
    (ht : (t : Set (Sp d)) ⊆ (V : Set (Sp d)))
    (hai : AffineIndependent ℝ ((↑) : t → Sp d)) : t.card ≤ r := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  have hpos := hne.card_pos
  have hcard : Fintype.card t = (t.card - 1) + 1 := by
    rw [Fintype.card_coe]; omega
  have h1 := (affineIndependent_iff_le_finrank_vectorSpan ℝ ((↑) : t → Sp d) hcard).1 hai
  have h2 : vectorSpan ℝ (Set.range ((↑) : t → Sp d)) ≤ V := by
    rw [vectorSpan_def, Submodule.span_le]
    intro z hz
    obtain ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩ := Set.mem_vsub.1 hz
    rw [vsub_eq_sub]
    exact V.sub_mem (ht a.2) (ht b.2)
  have h3 := Submodule.finrank_mono h2
  omega

/-- Every point of the convex hull of the projected gradients of a finite family `g`, indexed by
`N`, has norm at least `M - η`, provided every `N`-subfamily of at most `r` members with convex
weights has gradient combination of norm at least `M`, and every member moves by at most `η`
under the projection onto `V`. -/
private lemma hull_norm_ge {d : ℕ} {ι : Type*} [DecidableEq ι] [Nonempty ι] {r : ℕ} {η M : ℝ}
    (V : Submodule ℝ (Sp d)) (hV : Module.finrank ℝ V ≤ r - 1) (hr : 1 ≤ r)
    (N : Finset ι) (g : ι → Sp d)
    (hgN : ∀ i ∈ N, ‖g i - V.starProjection (g i)‖ ≤ η)
    (hsepN : ∀ S : Finset ι, S ⊆ N → S.Nonempty → S.card ≤ r → ∀ α : ι → ℝ,
      (∀ i, 0 ≤ α i) → ∑ i ∈ S, α i = 1 → M ≤ ‖∑ i ∈ S, α i • g i‖)
    {q : Sp d} (hq : q ∈ convexHull ℝ ((fun i => V.starProjection (g i)) '' (N : Set ι))) :
    M - η ≤ ‖q‖ := by
  rw [convexHull_eq_union] at hq
  simp only [Set.mem_iUnion] at hq
  obtain ⟨t, hts, hai, hqt⟩ := hq
  obtain ⟨w, hw0, hw1, hwq⟩ := Finset.mem_convexHull'.1 hqt
  have htV : (t : Set (Sp d)) ⊆ (V : Set (Sp d)) := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := hts hy
    exact V.starProjection_apply_mem _
  have hcardt : t.card ≤ r := card_le_of_affineIndependent V hV hr t htV hai
  -- a section of the projection over the points of `t`
  obtain ⟨σ, hσ⟩ : ∃ σ : Sp d → ι, ∀ y ∈ t, σ y ∈ N ∧ V.starProjection (g (σ y)) = y := by
    refine ⟨Function.invFunOn (fun i => V.starProjection (g i)) (N : Set ι), fun y hy => ?_⟩
    obtain ⟨a, ha, hay⟩ := hts hy
    have h := Function.invFunOn_pos (f := fun i => V.starProjection (g i)) (s := (N : Set ι))
      ⟨a, ha, hay⟩
    exact ⟨Finset.mem_coe.1 h.1, h.2⟩
  have hinj : ∀ y ∈ t, ∀ y' ∈ t, σ y = σ y' → y = y' := by
    intro y hy y' hy' e
    have e1 := (hσ y hy).2
    have e2 := (hσ y' hy').2
    rw [e] at e1
    exact e1.symm.trans e2
  have htne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with h | h
    · rw [h] at hw1
      simp at hw1
    · exact h
  set S : Finset ι := t.image σ with hSdef
  have hS_sub : S ⊆ N := Finset.image_subset_iff.2 (fun y hy => (hσ y hy).1)
  have hS_ne : S.Nonempty := htne.image σ
  have hS_card : S.card ≤ r := by
    rw [hSdef, Finset.card_image_of_injOn (fun y hy y' hy' e => hinj y hy y' hy' e)]
    exact hcardt
  have hsum_α : ∑ i ∈ S, max 0 (w (V.starProjection (g i))) = 1 := by
    rw [hSdef, Finset.sum_image (fun y hy y' hy' e => hinj y hy y' hy' e)]
    rw [← hw1]
    apply Finset.sum_congr rfl
    intro y hy
    rw [(hσ y hy).2, max_eq_right (hw0 y hy)]
  have hA := hsepN S hS_sub hS_ne hS_card (fun i => max 0 (w (V.starProjection (g i))))
    (fun i => le_max_left _ _) hsum_α
  have hG : ∑ i ∈ S, max 0 (w (V.starProjection (g i))) • g i
      = ∑ y ∈ t, w y • g (σ y) := by
    rw [hSdef, Finset.sum_image (fun y hy y' hy' e => hinj y hy y' hy' e)]
    apply Finset.sum_congr rfl
    intro y hy
    rw [(hσ y hy).2, max_eq_right (hw0 y hy)]
  rw [hG] at hA
  -- the projection error, summed with the weights
  have hE : ‖∑ y ∈ t, w y • (g (σ y) - V.starProjection (g (σ y)))‖ ≤ η := by
    calc ‖∑ y ∈ t, w y • (g (σ y) - V.starProjection (g (σ y)))‖
        ≤ ∑ y ∈ t, ‖w y • (g (σ y) - V.starProjection (g (σ y)))‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ t, w y * η := by
          apply Finset.sum_le_sum
          intro y hy
          rw [norm_smul, Real.norm_of_nonneg (hw0 y hy)]
          exact mul_le_mul_of_nonneg_left (hgN (σ y) (hσ y hy).1) (hw0 y hy)
      _ = η := by rw [← Finset.sum_mul, hw1, one_mul]
  have hsplit : ∑ y ∈ t, w y • g (σ y) - ∑ y ∈ t, w y • (g (σ y) - V.starProjection (g (σ y)))
      = q := by
    have hsum_y : ∑ y ∈ t, w y • y = ∑ y ∈ t, w y • V.starProjection (g (σ y)) :=
      Finset.sum_congr rfl (fun y hy => by rw [(hσ y hy).2])
    rw [← hwq, hsum_y, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [smul_sub]
    abel
  have htri := norm_sub_norm_le (∑ y ∈ t, w y • g (σ y))
    (∑ y ∈ t, w y • (g (σ y) - V.starProjection (g (σ y))))
  rw [hsplit] at htri
  linarith

theorem positive_direction {d : ℕ} {ι : Type*} (bank : ι → Gate d) (c : Finset ι) (x : Sp d)
    {δ h L η : ℝ} {r : ℕ} (hr : 1 ≤ r) (hη : 0 ≤ η) (hηL : η < L⁻¹ ^ 2) (hδh : δ ≤ h)
    (hpass : ∀ i ∈ c, (bank i).Pass δ x) (hfail : ∃ i ∈ c, ¬ (bank i).Pass 0 x)
    (V : Submodule ℝ (Sp d)) (hV : Module.finrank ℝ V ≤ r - 1)
    (hVnear : ∀ i ∈ c, |(bank i).score x - (bank i).b| ≤ h →
      Metric.infDist ((bank i).grad x) (V : Set (Sp d)) ≤ η)
    (hsep : ∀ S : Finset ι, S ⊆ c → S.Nonempty → S.card ≤ r → ∀ α : ι → ℝ, (∀ i, 0 ≤ α i) →
      ∑ i ∈ S, α i = 1 → (∀ i ∈ S, -h ≤ (bank i).score x) →
        L⁻¹ ^ 2 ≤ ‖∑ i ∈ S, α i • (bank i).grad x‖) :
    ∃ w ∈ V, ‖w‖ = 1 ∧ ∀ i ∈ c, |(bank i).score x - (bank i).b| ≤ h →
      L⁻¹ ^ 2 - η ≤ inner ℝ w ((bank i).grad x) := by
  classical
  -- the near set, which contains a failing gate
  obtain ⟨i0, hi0c, hi0⟩ := hfail
  have : Nonempty ι := ⟨i0⟩
  have hscore_lt : (bank i0).score x < (bank i0).b := by
    have := not_le.1 hi0
    simpa [Gate.Pass] using this
  have hpass0 := hpass i0 hi0c
  have hδpos : 0 < δ := by
    unfold Gate.Pass at hpass0
    linarith
  have hh : 0 ≤ h := by linarith
  set N : Finset ι := c.filter (fun i => |(bank i).score x - (bank i).b| ≤ h) with hNdef
  have hmemN : ∀ i, i ∈ N ↔ i ∈ c ∧ |(bank i).score x - (bank i).b| ≤ h := fun i => by
    rw [hNdef, Finset.mem_filter]
  have hi0N : i0 ∈ N := by
    rw [hmemN]
    refine ⟨hi0c, abs_le.2 ⟨?_, ?_⟩⟩
    · unfold Gate.Pass at hpass0
      linarith
    · linarith
  -- every near gate has score at least `-h`
  have hscoreN : ∀ i ∈ N, -h ≤ (bank i).score x := by
    intro i hi
    have := (abs_le.1 ((hmemN i).1 hi).2).1
    linarith [(bank i).b_nonneg]
  -- the projected hull
  set K : Set (Sp d) :=
    convexHull ℝ ((fun i => V.starProjection ((bank i).grad x)) '' (N : Set ι)) with hKdef
  have hfinN : ((fun i => V.starProjection ((bank i).grad x)) '' (N : Set ι)).Finite :=
    (N.finite_toSet).image _
  have hKc : IsCompact K := hfinN.isCompact_convexHull ℝ
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hKne : K.Nonempty :=
    ⟨_, subset_convexHull ℝ _ ⟨i0, Finset.mem_coe.2 hi0N, rfl⟩⟩
  obtain ⟨p, hpK, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hKconv 0
  have hgN : ∀ i ∈ N, ‖(bank i).grad x - V.starProjection ((bank i).grad x)‖ ≤ η :=
    fun i hi => norm_sub_starProjection_le V _ (hVnear i ((hmemN i).1 hi).1 ((hmemN i).1 hi).2)
  have hsepN : ∀ S : Finset ι, S ⊆ N → S.Nonempty → S.card ≤ r → ∀ α : ι → ℝ,
      (∀ i, 0 ≤ α i) → ∑ i ∈ S, α i = 1 →
        L⁻¹ ^ 2 ≤ ‖∑ i ∈ S, α i • (bank i).grad x‖ := by
    intro S hS hSne hScard α hα hsum
    refine hsep S (fun i hi => ((hmemN i).1 (hS hi)).1) hSne hScard α hα hsum ?_
    intro i hi
    exact hscoreN i (hS hi)
  have hnormK : ∀ q ∈ K, L⁻¹ ^ 2 - η ≤ ‖q‖ := fun q hq =>
    hull_norm_ge V hV hr N (fun i => (bank i).grad x) hgN hsepN hq
  have hpnorm : L⁻¹ ^ 2 - η ≤ ‖p‖ := by
    have := hnormK p hpK
    simpa [zero_sub, norm_neg] using this
  have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (by linarith) hpnorm
  -- the hull lies in the subspace
  have hKV : K ⊆ (V : Set (Sp d)) := by
    apply convexHull_min _ V.convex
    rintro _ ⟨i, _, rfl⟩
    exact V.starProjection_apply_mem _
  have hvar : ∀ q ∈ K, ‖p‖ ^ 2 ≤ inner ℝ p q := fun q hq =>
    sq_norm_le_inner_of_closest hKconv hpK hpmin hq
  refine ⟨‖p‖⁻¹ • p, V.smul_mem _ (hKV hpK), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp_pos.ne']
  intro i hic hnear
  have hiN : i ∈ N := (hmemN i).2 ⟨hic, hnear⟩
  set w : Sp d := ‖p‖⁻¹ • p with hwdef
  have hq_mem : V.starProjection ((bank i).grad x) ∈ K :=
    subset_convexHull ℝ _ ⟨i, Finset.mem_coe.2 hiN, rfl⟩
  have hwq : ‖p‖ ≤ inner ℝ w (V.starProjection ((bank i).grad x)) := by
    rw [hwdef, real_inner_smul_left]
    have h2 := hvar _ hq_mem
    have h3 : ‖p‖⁻¹ * ‖p‖ ^ 2 = ‖p‖ := by
      field_simp
    calc ‖p‖ = ‖p‖⁻¹ * ‖p‖ ^ 2 := h3.symm
      _ ≤ ‖p‖⁻¹ * inner ℝ p (V.starProjection ((bank i).grad x)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hp_pos.le)
  have hwV : w ∈ V := V.smul_mem _ (hKV hpK)
  have hproj : inner ℝ w ((bank i).grad x)
      = inner ℝ w (V.starProjection ((bank i).grad x)) := by
    have h := V.starProjection_inner_eq_zero ((bank i).grad x) w hwV
    rw [inner_sub_left, sub_eq_zero] at h
    rw [real_inner_comm, h, real_inner_comm]
  linarith [hpnorm, hwq, hproj]

end GwExponent
