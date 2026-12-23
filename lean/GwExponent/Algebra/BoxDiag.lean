-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Three-dimensional Fejér majorisation of a label average (package `BoxDiag`)

For points `y : S → ℝ³`, coefficients `c : S → ℂ` and sides `M`:
  `(∏_d M_d) ∑_{θ ∈ ∏[0,M_d)} |∑_s c_s e(θ·y_s)|² ≤ ∑_{s,s'} |c_s||c_{s'}| ∏_d fejer(M_d, y_{s,d} - y_{s',d})`.

Source: ORDERED.md sect. 1 ("Majorize the average of the squared exponential sum over θ by the product of
triangular averages"); this is the 3-D version of `diag_le` + `pair_sum_complex` + `pair_real_bound` in
`Streaming/LargeSieve.lean`.

Proof plan.
1. Diagonal trick per coordinate: every `k ∈ [0, M)` is `p - q` for the `M` pairs `q ∈ [0,M)`, `p = k + q < 2M`;
   so `(∏ M_d) ∑_θ |S(θ)|² ≤ ∑_{p,q ∈ ∏[0,2M_d)} |S(p - q)|²` where `S(k) = ∑_s c_s e(k·y_s)` for integer
   vectors `k` (copy `diag_le`, product over `Fin 3` with `Fintype.piFinset`, `Finset.prod_univ_sum`).
2. Expand `|S(p-q)|² = ∑_{s,s'} c_s conj(c_{s'}) e((p - q)·(y_s - y_{s'}))` and sum over `p, q`:
   `∑_{p,q} e(p·u) e(-q·u) = ∏_d |∑_{p_d<2M_d} e(p_d u_d)|² = ∏_d fejer (M_d) (u_d)` (`Finset.prod_univ_sum`,
   `Complex.mul_conj`). Copy `pair_sum_complex`.
3. Real part `≤` norm (`Complex.re_le_norm`), `‖c conj c'‖ = |c||c'|`, kernel `≥ 0` (`fejer_nonneg`-type,
   here `sq_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

private lemma cexp_add (x y : ℝ) : cexp (x + y) = cexp x * cexp y := by
  unfold cexp; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma cexp_neg (x : ℝ) : cexp (-x) = starRingEnd ℂ (cexp x) := by
  unfold cexp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private lemma cexp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    cexp (∑ i ∈ s, f i) = ∏ i ∈ s, cexp (f i) := by
  unfold cexp
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]

private lemma fejer_eq_mul_conj (M : ℕ) (u : ℝ) :
    (fejer M u : ℂ) = (∑ p ∈ range (2 * M), cexp ((p : ℝ) * u)) *
      starRingEnd ℂ (∑ p ∈ range (2 * M), cexp ((p : ℝ) * u)) := by
  unfold fejer
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Complex form of the 3-D pair sum: the double sum over the `2M`-box of `e((p - q)·u)` is the product of the
one-dimensional Fejér kernels. -/
private lemma pair3_sum (M : Fin 3 → ℕ) (u : Fin 3 → ℝ) :
    ∑ p ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
      ∑ q ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
        cexp (∑ d, ((p d : ℝ) - q d) * u d) = ∏ d, (fejer (M d) (u d) : ℂ) := by
  have hterm : ∀ p q : Fin 3 → ℕ, cexp (∑ d, ((p d : ℝ) - q d) * u d) =
      (∏ d, cexp ((p d : ℝ) * u d)) * ∏ d, cexp (-((q d : ℝ) * u d)) := by
    intro p q
    rw [← prod_mul_distrib, cexp_sum]
    refine prod_congr rfl (fun d _ => ?_)
    rw [← cexp_add]
    congr 1
    ring
  rw [sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => hterm p q))]
  simp only [← sum_mul_sum]
  rw [← prod_univ_sum (fun d : Fin 3 => range (2 * M d)) (fun d j => cexp ((j : ℝ) * u d)),
    ← prod_univ_sum (fun d : Fin 3 => range (2 * M d)) (fun d j => cexp (-((j : ℝ) * u d))),
    ← prod_mul_distrib]
  refine prod_congr rfl (fun d _ => ?_)
  rw [fejer_eq_mul_conj, map_sum]
  congr 1
  refine sum_congr rfl (fun j _ => ?_)
  rw [cexp_neg]

/-- Pointwise expansion: `|∑_s c_s e(x·y_s)|²` as a double sum over pairs of labels, in `ℂ`. -/
private lemma norm_sq_expand3 {S : Type*} [Fintype S] (y : S → Fin 3 → ℝ) (c : S → ℂ) (x : Fin 3 → ℝ) :
    ((‖∑ s, c s * cexp (∑ d, x d * y s d)‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ∑ s', c s * starRingEnd ℂ (c s') * cexp (∑ d, x d * (y s d - y s' d)) := by
  have hsum : ∀ s s' : S, ∑ d, x d * (y s d - y s' d) =
      (∑ d, x d * y s d) + -(∑ d, x d * y s' d) := by
    intro s s'
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  have hz : ((‖∑ s, c s * cexp (∑ d, x d * y s d)‖ ^ 2 : ℝ) : ℂ) =
      (∑ s, c s * cexp (∑ d, x d * y s d)) *
        starRingEnd ℂ (∑ s, c s * cexp (∑ d, x d * y s d)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hz, map_sum, sum_mul_sum]
  refine sum_congr rfl (fun s _ => sum_congr rfl (fun s' _ => ?_))
  rw [map_mul, ← cexp_neg, hsum, cexp_add]
  ring

/-- Diagonal extraction in three dimensions: `(∏ M_d) ∑_{k<M} F(k) ≤ ∑_{p,q<2M} F(p - q)` for `F ≥ 0`. -/
private lemma diag3 (M : Fin 3 → ℕ) (F : (Fin 3 → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∏ d, (M d : ℝ)) * ∑ k ∈ Fintype.piFinset (fun d : Fin 3 => range (M d)), F (fun d => (k d : ℝ)) ≤
      ∑ p ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
        ∑ q ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)), F (fun d => (p d : ℝ) - q d) := by
  set I := Fintype.piFinset (fun d : Fin 3 => range (M d)) with hI
  set J := Fintype.piFinset (fun d : Fin 3 => range (2 * M d)) with hJ
  have hcard : (I.card : ℝ) = ∏ d, (M d : ℝ) := by
    rw [hI, Fintype.card_piFinset]
    simp
  have hmem : ∀ z ∈ I ×ˢ I, (z.1 + z.2, z.2) ∈ J ×ˢ J := by
    intro z hz
    rw [mem_product] at hz ⊢
    obtain ⟨h1, h2⟩ := hz
    rw [hI] at h1 h2
    rw [hJ]
    simp only [Fintype.mem_piFinset, mem_range] at h1 h2 ⊢
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have := h1 d
      have := h2 d
      simp only [Pi.add_apply]
      omega
    · have := h2 d
      omega
  have hinj : ∀ z ∈ I ×ˢ I, ∀ z' ∈ I ×ˢ I,
      (fun w : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (w.1 + w.2, w.2)) z =
        (fun w : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (w.1 + w.2, w.2)) z' → z = z' := by
    intro z _ z' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : z.1 + z.2 = z'.1 + z.2 := by rw [h1, h2]
    exact Prod.ext (add_right_cancel h3) h2
  have hval : ∀ z ∈ I ×ˢ I, F (fun d => ((z.1 d : ℕ) : ℝ)) =
      F (fun d => (((z.1 + z.2, z.2) : (Fin 3 → ℕ) × (Fin 3 → ℕ)).1 d : ℝ) -
        (((z.1 + z.2, z.2) : (Fin 3 → ℕ) × (Fin 3 → ℕ)).2 d : ℝ)) := by
    intro z _
    congr 1
    funext d
    simp only [Pi.add_apply]
    push_cast
    ring
  calc (∏ d, (M d : ℝ)) * ∑ k ∈ I, F (fun d => (k d : ℝ))
      = ∑ k ∈ I, ∑ q ∈ I, F (fun d => (k d : ℝ)) := by
        rw [← hcard, mul_sum]
        refine sum_congr rfl (fun k _ => ?_)
        rw [sum_const, nsmul_eq_mul]
    _ = ∑ z ∈ I ×ˢ I, F (fun d => ((z.1 d : ℕ) : ℝ)) := by
        rw [sum_product]
    _ = ∑ z ∈ I ×ˢ I, F (fun d => (((z.1 + z.2, z.2) : (Fin 3 → ℕ) × (Fin 3 → ℕ)).1 d : ℝ) -
          (((z.1 + z.2, z.2) : (Fin 3 → ℕ) × (Fin 3 → ℕ)).2 d : ℝ)) :=
        sum_congr rfl hval
    _ = ∑ w ∈ (I ×ˢ I).image (fun w : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (w.1 + w.2, w.2)),
          F (fun d => (w.1 d : ℝ) - (w.2 d : ℝ)) := by
        rw [sum_image (fun z hz z' hz' h => hinj z hz z' hz' h)]
    _ ≤ ∑ w ∈ J ×ˢ J, F (fun d => (w.1 d : ℝ) - (w.2 d : ℝ)) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => hF _)
        intro w hw
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
        exact hmem z hz
    _ = ∑ p ∈ J, ∑ q ∈ J, F (fun d => (p d : ℝ) - (q d : ℝ)) := by
        rw [sum_product]

/-- Squared Fejér kernels are nonnegative. -/
private lemma fejer_nonneg_aux (M : ℕ) (u : ℝ) : 0 ≤ fejer M u := by
  unfold fejer
  positivity

/-- The pair sum of `|∑_s c_s e((p - q)·y_s)|²` over the `2M`-box is at most the kernel majorant. -/
private lemma pair_sum3_le {S : Type*} [Fintype S] (M : Fin 3 → ℕ) (y : S → Fin 3 → ℝ) (c : S → ℂ) :
    ∑ p ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
      ∑ q ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
        ‖∑ s, c s * cexp (∑ d, ((p d : ℝ) - q d) * y s d)‖ ^ 2 ≤
      ∑ s, ∑ s', ‖c s‖ * ‖c s'‖ * ∏ d, fejer (M d) (y s d - y s' d) := by
  have hC : ((∑ p ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
      ∑ q ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
        ‖∑ s, c s * cexp (∑ d, ((p d : ℝ) - q d) * y s d)‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ∑ s', c s * starRingEnd ℂ (c s') * ((∏ d, fejer (M d) (y s d - y s' d) : ℝ) : ℂ) := by
    have step1 : ((∑ p ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
        ∑ q ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
          ‖∑ s, c s * cexp (∑ d, ((p d : ℝ) - q d) * y s d)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
          ∑ q ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
            ∑ s, ∑ s', c s * starRingEnd ℂ (c s') *
              cexp (∑ d, ((p d : ℝ) - q d) * (y s d - y s' d)) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl (fun p _ => ?_)
      rw [Complex.ofReal_sum]
      refine sum_congr rfl (fun q _ => ?_)
      exact norm_sq_expand3 y c _
    rw [step1]
    have step2 : ∀ p ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
        ∑ q ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
          ∑ s, ∑ s', c s * starRingEnd ℂ (c s') *
            cexp (∑ d, ((p d : ℝ) - q d) * (y s d - y s' d)) =
        ∑ s, ∑ s', c s * starRingEnd ℂ (c s') *
          ∑ q ∈ Fintype.piFinset (fun d : Fin 3 => range (2 * M d)),
            cexp (∑ d, ((p d : ℝ) - q d) * (y s d - y s' d)) := by
      intro p _
      rw [sum_comm]
      refine sum_congr rfl (fun s _ => ?_)
      rw [sum_comm]
      refine sum_congr rfl (fun s' _ => ?_)
      rw [mul_sum]
    rw [sum_congr rfl step2, sum_comm]
    refine sum_congr rfl (fun s _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun s' _ => ?_)
    rw [← mul_sum, Complex.ofReal_prod]
    congr 1
    exact pair3_sum M (fun d => y s d - y s' d)
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine sum_le_sum (fun s _ => sum_le_sum (fun s' _ => ?_))
  have hK : 0 ≤ ∏ d, fejer (M d) (y s d - y s' d) := prod_nonneg (fun d _ => fejer_nonneg_aux _ _)
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hK]

theorem box_diag_expand {S : Type*} [Fintype S] (M : Fin 3 → ℕ) (y : S → Fin 3 → ℝ) (c : S → ℂ) :
    (∏ d, (M d : ℝ)) * ∑ θ : PLabel M, ‖∑ s, c s * cexp (pdot θ (y s))‖ ^ 2 ≤
      ∑ s, ∑ s', ‖c s‖ * ‖c s'‖ * ∏ d, fejer (M d) (y s d - y s' d) := by
  have hθ : ∑ θ : PLabel M, ‖∑ s, c s * cexp (pdot θ (y s))‖ ^ 2 =
      ∑ k ∈ Fintype.piFinset (fun d : Fin 3 => range (M d)),
        ‖∑ s, c s * cexp (∑ d, (k d : ℝ) * y s d)‖ ^ 2 := by
    refine Finset.sum_bij (fun θ _ => fun d => (θ d : ℕ)) ?_ ?_ ?_ ?_
    · intro θ _
      exact Fintype.mem_piFinset.2 (fun d => mem_range.2 (θ d).isLt)
    · intro a _ b _ hab
      funext d
      exact Fin.ext (congrFun hab d)
    · intro k hk
      refine ⟨fun d => ⟨k d, mem_range.1 (Fintype.mem_piFinset.1 hk d)⟩, mem_univ _, ?_⟩
      funext d
      rfl
    · intro θ _
      rfl
  rw [hθ]
  refine le_trans (diag3 M (fun x => ‖∑ s, c s * cexp (∑ d, x d * y s d)‖ ^ 2)
    (fun x => sq_nonneg _)) ?_
  exact pair_sum3_le M y c

end GwExponent.Algebra
