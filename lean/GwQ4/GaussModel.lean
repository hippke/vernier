-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ4.Gauss
import GwQ1.Certificate

/-!
# Q1 with the Gaussian data model

Cells `Fin N`. Each cell `i` carries an independent standard Gaussian vector `Z_i` in `ℝ⁴`
(`stdGaussian (EuclideanSpace ℝ (Fin 4))`) plus a deterministic signal vector `s_i`, and the
statistic of the cell is `Y_i = ‖Z_i + s_i‖²`. The law of the data `(Y_i)_i` is
`gaussCells N s = (⊗_i stdGaussian).map (z ↦ (‖z_i + s_i‖²)_i)`.

* null: `s = 0`;
* alternative: one planted cell `u` with signal `m` (`plant N u m`), all other cells pure noise;
* population: `u` uniform, orientation `c ~ U(0,1)`, signal vector `sig c` of squared norm
 `λ(D, c)` (any direction; e.g. `sigStd D c = √λ(D,c) e₁`).

`gaussCells_eq_pi` (from `law_norm_sq_add_eq_ncx2`) identifies these laws with the product laws of
`GwQ1/MaxTest.lean`; the certified Q1 statements then transfer verbatim.
-/

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwQ1

/-- The space of one cell's raw data, `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Law of the cell statistics `Y_i = ‖Z_i + s_i‖²`, `Z_i` iid standard Gaussian in `ℝ⁴`. -/
def gaussCells (N : ℕ) (s : Fin N → E4) : Measure (Fin N → ℝ) :=
  (Measure.pi fun _ : Fin N => stdGaussian E4).map (fun z i => ‖z i + s i‖ ^ 2)

/-- Signal `m` in cell `u`, no signal elsewhere. -/
def plant (N : ℕ) (u : Fin N) (m : E4) : Fin N → E4 := fun i => if i = u then m else 0

/-- **Independent Gaussian cells have the product law of noncentral chi-square(4) cells.** -/
theorem gaussCells_eq_pi (N : ℕ) (s : Fin N → E4) :
    gaussCells N s = Measure.pi (fun i => ncx2 (‖s i‖₊ ^ 2)) := by
  unfold gaussCells
  rw [Measure.pi_map_pi (f := fun i (z : E4) => ‖z + s i‖ ^ 2) (fun i => by fun_prop)]
  congr 1
  funext i
  exact law_norm_sq_add_eq_ncx2 (s i) _ (by push_cast; rfl)

/-- Null hypothesis: the Gaussian model without signal is `nullLaw N`. -/
theorem gaussCells_null (N : ℕ) : gaussCells N 0 = nullLaw N := by
  rw [gaussCells_eq_pi, nullLaw]
  congr 1
  funext i
  simp [ncx2_zero]

/-- Planted alternative: the Gaussian model with signal `m` in cell `u` is `altLaw N u ‖m‖²`. -/
theorem gaussCells_plant (N : ℕ) (u : Fin N) (m : E4) :
    gaussCells N (plant N u m) = altLaw N u (‖m‖₊ ^ 2) := by
  rw [gaussCells_eq_pi, altLaw]
  congr 1
  funext i
  by_cases h : i = u
  · simp [plant, altFam, h]
  · simp [plant, altFam, h, ncx2_zero]

/-- Population-averaged probability of a region `A` in the Gaussian model: planted cell `u` uniform,
orientation `c ~ U(0,1)`, signal vector `sig c`. -/
def popPowerG (N : ℕ) (sig : ℝ → E4) (A : Set (Fin N → ℝ)) : ℝ≥0∞ :=
  ∑ u : Fin N, (N : ℝ≥0∞)⁻¹ * ∫⁻ c in Icc (0 : ℝ) 1, gaussCells N (plant N u (sig c)) A

/-- If the signal has squared norm `λ(D, c)`, the Gaussian population power is `popPower N D`. -/
theorem popPowerG_eq (N : ℕ) (D : ℝ) (sig : ℝ → E4)
    (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf D c) (A : Set (Fin N → ℝ)) :
    popPowerG N sig A = popPower N D A := by
  unfold popPowerG popPower
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Icc (fun c hc => ?_)
  rw [gaussCells_plant]
  congr 2
  ext
  push_cast
  rw [hsig c hc, Real.coe_toNNReal _ (lamOf_nonneg D c)]

/-- The standard signal direction: `sigStd D c = √λ(D,c) · e₁`. -/
def sigStd (D c : ℝ) : E4 := EuclideanSpace.single 0 (√(lamOf D c))

lemma norm_sigStd_sq (D c : ℝ) : ‖sigStd D c‖ ^ 2 = lamOf D c := by
  rw [sigStd, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (lamOf_nonneg D c)]

/-- **Q1 reduction, Gaussian data model (exact max law).** -/
theorem maxTest_achieves_exact_gauss (N : ℕ) [NeZero N] (J M : ℕ) (hM : 0 < M) (D t α p : ℝ)
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hsize : 1 - α ≤ (1 - chiSf 1 t) ^ N)
    (hpow : p ≤ (∑ k ∈ Finset.range M, Bnd J t (lamOf D (k / M))) / M)
    (sig : ℝ → E4) (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf D c) :
    gaussCells N 0 (maxTest N t) ≤ ENNReal.ofReal α ∧
      ENNReal.ofReal p ≤ popPowerG N sig (maxTest N t) := by
  rw [gaussCells_null, popPowerG_eq N D sig hsig]
  exact maxTest_achieves_exact N J M hM D t α p ht hα hsize hpow

/-- **Q1 reduction, Gaussian data model (union bound).** -/
theorem maxTest_achieves_gauss (N : ℕ) [NeZero N] (J M : ℕ) (hM : 0 < M) (D t α p : ℝ)
    (ht : 0 ≤ t) (hsize : (N : ℝ) * chiSf 1 t ≤ α)
    (hpow : p ≤ (∑ k ∈ Finset.range M, Bnd J t (lamOf D (k / M))) / M)
    (sig : ℝ → E4) (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf D c) :
    gaussCells N 0 (maxTest N t) ≤ ENNReal.ofReal α ∧
      ENNReal.ofReal p ≤ popPowerG N sig (maxTest N t) := by
  rw [gaussCells_null, popPowerG_eq N D sig hsig]
  exact maxTest_achieves N J M hM D t α p ht hsize hpow

/-- **Q1 (certified instance), Gaussian data model**: `N = 4.1177e22` cells, each the squared norm of
an independent standard Gaussian vector in `ℝ⁴` plus signal; at depth `D = 145.263` the max test
with threshold `121.5926` has size `≤ 0.01` and population power `≥ 0.9`, for every signal family
with `‖sig c‖² = λ(D, c)`, given the arb-certified numerical inequality `hcert`. -/
theorem q1_certified_gauss
    (hcert : (9 / 10 : ℝ) ≤
      (∑ k ∈ Finset.range 200000, Bnd 150 tThr (lamOf Dcert (k / (200000 : ℕ)))) / (200000 : ℕ))
    (sig : ℝ → E4) (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf Dcert c) :
    gaussCells Ncells 0 (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPowerG Ncells sig (maxTest Ncells tThr) := by
  rw [gaussCells_null, popPowerG_eq Ncells Dcert sig hsig]
  exact q1_certified hcert

/-- `q1_certified_gauss` with the standard signal direction `√λ e₁` (no hypothesis on `sig`). -/
theorem q1_certified_gauss_std
    (hcert : (9 / 10 : ℝ) ≤
      (∑ k ∈ Finset.range 200000, Bnd 150 tThr (lamOf Dcert (k / (200000 : ℕ)))) / (200000 : ℕ)) :
    gaussCells Ncells 0 (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPowerG Ncells (sigStd Dcert) (maxTest Ncells tThr) :=
  q1_certified_gauss hcert (sigStd Dcert) (fun c _ => norm_sigStd_sq Dcert c)

/-- **Union-bound instance (D = 145.257), Gaussian data model.** -/
theorem q1_certified_union_gauss
    (hcert : (9 / 10 : ℝ) ≤
      (∑ k ∈ Finset.range 200000, Bnd 150 tThrU (lamOf DcertU (k / (200000 : ℕ)))) / (200000 : ℕ))
    (sig : ℝ → E4) (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf DcertU c) :
    gaussCells Ncells 0 (maxTest Ncells tThrU) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPowerG Ncells sig (maxTest Ncells tThrU) := by
  rw [gaussCells_null, popPowerG_eq Ncells DcertU sig hsig]
  exact q1_certified_union hcert

end GwQ1
