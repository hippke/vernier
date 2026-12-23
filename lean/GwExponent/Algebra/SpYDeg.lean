-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYBridge
import GwExponent.Algebra.SpYCanon
import GwExponent.Algebra.SpYCodes
import GwExponent.Algebra.SpYCount
import GwExponent.Algebra.SpYWtStd
import GwExponent.Algebra.SpXMain
import GwExponent.Algebra.SpineTau

/-!
# One degree of the window without multilinearity (package `SpYDeg`, SPINE2 Thm 2.5 proof, inner part)

Source: SPINE2.md Thm 2.5 proof ("Fix j. For every active pattern term, Lemma 2.3 applies ... Let E be the union, over
all S_D-orbits of the data of Lemma 2.6 ..., of the sets of Lemma 2.4 ... Off E, Lemma 2.2 and Lemma 2.4 give
|f_j(μ)| ≤ … ≤ N'' σ h^j τ_j^{d_j/2}/√(j!) ≤ cσ/(8 Wn)"). Any circuit of formal degree `≤ Dmax` (no H1), `j ≥ 24`,
(N_X) at `j` with constant `N`: one exceptional set of mass `≤ |Θ| · tyB Dmax d_j S · d_j s C0 / τ_j`, off which
`|f_j(μ_θ)| ≤ cσ/(8W)`. `τ_j = tauJ c W N h j d_j` (part Spine).

Proof plan.
1. `d := dSp j`; `dSp_spec`: `1 ≤ d`, `8·3^d ≤ j`. `τ := tauJ c W N h j d > 0` (`tauJ_pos`).
2. Configurations: `x = ⟨D, P, c⟩` with `D ≤ Dmax`, `P ∈ patsFrom univ`, `patDeg P = j`, `c ∈ chainsW (wtStd P) d`;
   weight `wtStd P` (`patWF_wtStd`, `wsum_univ_of_patWF`: `wsum = j ≥ 8·3^d`). For every `D ∈ range (Dmax+1)` and every
   code `κ ∈ codeSet Dmax d` put `E D κ := ` the set of `chain_bridge` (SpYBridge) at a configuration on `Fin D` with
   `locType = κ` (chosen with `Classical.choice` if one exists; `∅` otherwise), with `τ`, and `E := ⋃_{D, κ} E D κ`
   (`Finset.biUnion` over `range (Dmax+1) ×ˢ codeSet Dmax d`). Mass: `card_biUnion_le_real` (SpineMarkov),
   `card_codeSet` with `hS`, `card_range`: total `≤ |Θ| (Dmax+1) #codeSet · d s C0/τ ≤ |Θ| tyB · d s C0/τ`.
3. Off `E`, at a configuration `y = ⟨D, P, c⟩`: `κ := locType P (wtStd P) c ∈ codeSet Dmax d` (`locType_mem_codeSet`),
   the representative `x = ⟨D, P0, c0⟩` with weight `w0` has the same `locType`; `locType_conj` gives `σ` with
   `wtStd P = w0 ∘ σ.symm`, `c = permChain σ c0`, `SameLocal (permPat σ P0) P c`. Put `P'' = permPat σ.symm P`:
   `PatWF P'' w0` (`patWF_permPat`), `SameLocal P'' P0 c0` (`sameLocal_permPat`). The bound of `chain_bridge` at `x`
   for `P''`, transported back by `patLam_permPat`, `contrPC_permPat`, `chainTermW_perm` (SpXWSym), `tNorm_comp_perm`:
   `|Λ_P(T^{wtStd P}_c)(μ_θ)| ≤ ‖C_{P,c} T^{wtStd P}_c‖ h^j √τ^d`.
4. Sum: `spx_degPart_bound` (SpXMain) with `Dtop = Dmax`; inactive patterns have `patLam … = 0` (`IsActive`), for
   active ones `polTensor C D = ∑_{c ∈ chainsW (wtStd P) d} T^{wtStd P}_c` (`chain_sumW`, `2·3^d ≤ j`, `wtStd_le_one`),
   linearity of `patLam` in `T` (`Finset.sum_mul`, `Finset.sum_comm`), triangle inequality, step 3: `|f_j| ≤
   nXSum i0 C Dmax j · h^j √τ^d ≤ N σ h^j √τ^d/√(j!) ≤ cσ/(8W)` (`tauJ_bound`, divide by `√(j!) > 0`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Linearity of `patLam` in the test function over a finite family of chains. -/
private theorem patLam_sum_chains {D : ℕ} (P : List (Finset (Fin D) × ℕ)) {β : Type*} (s : Finset β)
    (T : β → (Fin D → ι) → ℝ) (μ : ι → ℝ) :
    patLam P (fun w => ∑ c ∈ s, T c w) μ = ∑ c ∈ s, patLam P (T c) μ := by
  unfold patLam
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- One index `(D, κ)` of the exceptional sets: the bridge at one representative configuration of local type
`κ` (`chain_bridge`), transported to every configuration of local type `κ` by `locType_conj` and the
permutation lemmas. -/
private theorem exc_index (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ k, 8 ≤ k → FrameBound μ k (C0 * h ^ (2 * k))) (hτ : 0 < τ) (i0 : ι)
    (C : Circuit ι) {d j : ℕ} (hd : 1 ≤ d) (hj : 8 * 3 ^ d ≤ j) (D : ℕ)
    (κ : List (ℕ × ℕ × Multiset (Bool × ℕ × ℕ))) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * (d * C.size * C0 / τ) ∧
      ∀ θ ∉ E, ∀ P : List (Finset (Fin D) × ℕ), P ∈ patsFrom (univ : Finset (Fin D)) → patDeg P = j →
        ∀ c ∈ chainsW (wtStd P) d, locType P (wtStd P) c = κ →
          |patLam P (chainTermW (wtStd P) C c) (μ θ)| ≤
            tNorm (contrPC i0 P c (chainTermW (wtStd P) C c)) * h ^ j * Real.sqrt τ ^ d := by
  classical
  by_cases hex : ∃ P : List (Finset (Fin D) × ℕ), P ∈ patsFrom (univ : Finset (Fin D)) ∧ patDeg P = j ∧
      ∃ c ∈ chainsW (wtStd P) d, locType P (wtStd P) c = κ
  · obtain ⟨P0, hP0m, hP0j, c0, hc0, hκ0⟩ := hex
    have hPW0 : PatWF P0 (wtStd P0) := patWF_wtStd hP0m
    have hws0 : wsum (wtStd P0) univ = j := (wsum_univ_of_patWF hPW0).trans hP0j
    obtain ⟨E, hE, hgood⟩ :=
      chain_bridge μ hh hμ hC0 hF hτ i0 C hd (wtStd P0) (by rw [hws0]; exact hj) hc0 P0 hPW0
    refine ⟨E, hE, fun θ hθ P hP hPj c hc hκ => ?_⟩
    have hPW : PatWF P (wtStd P) := patWF_wtStd hP
    obtain ⟨σ, hσw, hσc, hσP⟩ := locType_conj hPW hPW0 hc hc0 (hκ.trans hκ0.symm)
    have key := hgood θ hθ (permPat σ P) (by rw [hσw]; exact patWF_permPat σ hPW) hσP
    rw [hws0, hσw, hσc] at key
    have hT : chainTermW (wtStd P ∘ σ.symm) C (permChain σ c) =
        fun w => chainTermW (wtStd P) C c (w ∘ σ) :=
      funext (chainTermW_perm (wtStd P) C σ c)
    rw [hT] at key
    have hL : patLam P (chainTermW (wtStd P) C c) (μ θ) =
        patLam (permPat σ P) (fun w => chainTermW (wtStd P) C c (w ∘ σ)) (μ θ) := by
      rw [patLam_permPat]
      congr 1
      funext u
      simp [Function.comp_assoc]
    have hN : tNorm (contrPC i0 (permPat σ P) (permChain σ c) (fun w => chainTermW (wtStd P) C c (w ∘ σ))) =
        tNorm (contrPC i0 P c (chainTermW (wtStd P) C c)) := by
      have hfun : contrPC i0 (permPat σ P) (permChain σ c) (fun w => chainTermW (wtStd P) C c (w ∘ σ)) =
          fun v => contrPC i0 P c (chainTermW (wtStd P) C c) (v ∘ σ) := by
        funext v
        rw [contrPC_permPat]
        congr 1
        funext u
        simp [Function.comp_assoc]
      rw [hfun, tNorm_comp_perm]
    rw [hL, ← hN]
    exact key
  · refine ⟨∅, ?_, fun θ _ P hP hPj c hc hκ => (hex ⟨P, hP, hPj, c, hc, hκ⟩).elim⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hC0) hτ.le)

theorem spy_degree (μ : Θ → ι → ℝ) {h C0 c W N : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ k, 8 ≤ k → FrameBound μ k (C0 * h ^ (2 * k))) (hc : 0 < c) (hW : 0 < W)
    (hN : 0 < N) (i0 : ι) (C : Circuit ι) {Dmax : ℕ} (hdeg : (toPoly C).totalDegree ≤ Dmax)
    (S : ℕ) (hS : 1 ≤ S) {j : ℕ} (hj : 24 ≤ j)
    (hNX : nXSum i0 C Dmax j ≤ N * Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ)) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ *
        ((tyB Dmax (dSp j) S : ℝ) * (dSp j * C.size * C0 / tauJ c W N h j (dSp j))) ∧
      ∀ θ ∉ E, |degPart (cubeFn C) j (μ θ)| ≤ c * Real.sqrt (nullVar (cubeFn C)) / (8 * W) := by
  classical
  obtain ⟨hd1, hd8⟩ := dSp_spec hj
  have hτ : 0 < tauJ c W N h j (dSp j) := tauJ_pos hc hW hN hh j (dSp j)
  -- exceptional set of each index (D, κ), chosen once and for all
  choose Eφ hEφ using fun (D : ℕ) (κ : List (ℕ × ℕ × Multiset (Bool × ℕ × ℕ))) =>
    exc_index μ hh hμ hC0 hF hτ i0 C hd1 hd8 D κ
  refine ⟨(range (Dmax + 1) ×ˢ codeSet Dmax (dSp j)).biUnion (fun p => Eφ p.1 p.2), ?_, ?_⟩
  · -- mass: at most (Dmax+1) · #codeSet indices, each of mass |Θ| · d s C0 / τ
    have hXnn : 0 ≤ (dSp j : ℝ) * C.size * C0 / tauJ c W N h j (dSp j) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC0) hτ.le
    have hcard := card_biUnion_le_real (range (Dmax + 1) ×ˢ codeSet Dmax (dSp j))
      (fun p => Eφ p.1 p.2)
      (fun _ => (Fintype.card Θ : ℝ) * ((dSp j : ℝ) * C.size * C0 / tauJ c W N h j (dSp j)))
      (fun p _ => (hEφ p.1 p.2).1)
    have hsN : (range (Dmax + 1) ×ˢ codeSet Dmax (dSp j)).card ≤ tyB Dmax (dSp j) S := by
      rw [card_product, card_range]
      unfold tyB
      exact Nat.mul_le_mul_left _ (card_codeSet Dmax (dSp j) S hS)
    have hsR : ((range (Dmax + 1) ×ˢ codeSet Dmax (dSp j)).card : ℝ) ≤ (tyB Dmax (dSp j) S : ℝ) := by
      exact_mod_cast hsN
    rw [Finset.sum_const, nsmul_eq_mul] at hcard
    refine le_trans hcard ?_
    calc ((range (Dmax + 1) ×ˢ codeSet Dmax (dSp j)).card : ℝ) *
          ((Fintype.card Θ : ℝ) * ((dSp j : ℝ) * C.size * C0 / tauJ c W N h j (dSp j)))
        ≤ (tyB Dmax (dSp j) S : ℝ) *
          ((Fintype.card Θ : ℝ) * ((dSp j : ℝ) * C.size * C0 / tauJ c W N h j (dSp j))) :=
          mul_le_mul_of_nonneg_right hsR (mul_nonneg (Nat.cast_nonneg _) hXnn)
      _ = (Fintype.card Θ : ℝ) * ((tyB Dmax (dSp j) S : ℝ) *
          ((dSp j : ℝ) * C.size * C0 / tauJ c W N h j (dSp j))) := by ring
  · -- bound off the union
    intro θ hθ
    have hθs : ∀ D ∈ range (Dmax + 1), ∀ κ ∈ codeSet Dmax (dSp j), θ ∉ Eφ D κ := fun D hD κ hκ h' =>
      hθ (Finset.mem_biUnion.2 ⟨(D, κ), Finset.mem_product.2 ⟨hD, hκ⟩, h'⟩)
    -- one degree D: pattern sum bounded by the active pattern sum of nXSum times h^j sqrt(τ)^d
    have hterm : ∀ D ∈ range (Dmax + 1),
        ∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j), |patKap P| *
            |patLam P (polTensor C D) (μ θ)| ≤
          (∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j ∧ IsActive C P),
            |patKap P| * ∑ c ∈ chainsW (wtStd P) (dSp j),
              tNorm (contrPC i0 P c (chainTermW (wtStd P) C c))) *
          (h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j) := by
      intro D hD
      have hDm : D ≤ Dmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hD)
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun P hPm => ?_
      by_cases hPj : patDeg P = j
      · by_cases hA : IsActive C P
        · have hPW := patWF_wtStd hPm
          have hwj : wsum (wtStd P) univ = j := (wsum_univ_of_patWF hPW).trans hPj
          have hpol : polTensor C D = fun w => ∑ c ∈ chainsW (wtStd P) (dSp j), chainTermW (wtStd P) C c w :=
            funext fun w => (chain_sumW (wtStd P) (wtStd_le_one P) C (by rw [hwj]; omega) w).symm
          have hlam : patLam P (polTensor C D) (μ θ) =
              ∑ c ∈ chainsW (wtStd P) (dSp j), patLam P (chainTermW (wtStd P) C c) (μ θ) := by
            rw [hpol]
            exact patLam_sum_chains P _ (fun c => chainTermW (wtStd P) C c) (μ θ)
          have hbd : |patLam P (polTensor C D) (μ θ)| ≤
              (∑ c ∈ chainsW (wtStd P) (dSp j), tNorm (contrPC i0 P c (chainTermW (wtStd P) C c))) *
                (h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j) := by
            rw [hlam, Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
            have hnot := hθs D hD (locType P (wtStd P) c) (locType_mem_codeSet hDm hPW hc)
            exact ((hEφ D _).2 θ hnot P hPm hPj c hc rfl).trans (le_of_eq (mul_assoc _ _ _))
          rw [if_pos hPj, if_pos ⟨hPj, hA⟩, mul_assoc]
          exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        · have h0 : patLam P (polTensor C D) (μ θ) = 0 := by
            by_contra hne
            exact hA ⟨μ θ, hne⟩
          rw [h0, if_pos hPj, if_neg (fun h' => hA h'.2)]
          simp
      · rw [if_neg hPj, if_neg (fun h' => hPj h'.1)]
        simp
    -- combine the degree-wise bounds with (N_X) and tauJ_bound
    have h1 := spx_degPart_bound C hdeg j (μ θ)
    have hX'nn : 0 ≤ h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j :=
      mul_nonneg (pow_nonneg hh.le _) (pow_nonneg (Real.sqrt_nonneg _) _)
    have hmain : |degPart (cubeFn C) j (μ θ)| ≤
        nXSum i0 C Dmax j * (h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j) := by
      have hX' : nXSum i0 C Dmax j * (h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j) =
          ∑ D ∈ range (Dmax + 1), (1 / (D.factorial : ℝ)) *
            ((∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j ∧ IsActive C P),
              |patKap P| * ∑ c ∈ chainsW (wtStd P) (dSp j),
                tNorm (contrPC i0 P c (chainTermW (wtStd P) C c))) *
            (h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j)) := by
        unfold nXSum
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun D _ => by ring
      rw [hX']
      refine le_trans h1 (Finset.sum_le_sum fun D hD => ?_)
      exact mul_le_mul_of_nonneg_left (hterm D hD) (by positivity)
    have hsq : Real.sqrt (j.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos j)).ne'
    have h8W : (8 * W) ≠ 0 := (mul_pos (by norm_num) hW).ne'
    calc |degPart (cubeFn C) j (μ θ)|
        ≤ nXSum i0 C Dmax j * (h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j) := hmain
      _ ≤ N * Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ) *
            (h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j) :=
          mul_le_mul_of_nonneg_right hNX hX'nn
      _ = (Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ)) *
            (N * h ^ j * Real.sqrt (tauJ c W N h j (dSp j)) ^ dSp j) := by ring
      _ ≤ (Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ)) *
            (c * Real.sqrt (j.factorial : ℝ) / (8 * W)) :=
          mul_le_mul_of_nonneg_left (tauJ_bound hc hW hN hh hd1)
            (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = c * Real.sqrt (nullVar (cubeFn C)) / (8 * W) := by
          field_simp

end GwExponent.Algebra
