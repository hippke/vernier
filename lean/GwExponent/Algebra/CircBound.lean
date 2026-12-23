-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircDecomp
import GwExponent.Algebra.CircColour
import GwExponent.Algebra.CutMain

/-!
# The circuit bound at every degree (package `CircBound`, DEGREE Thm 3.3 / Cor 3.4 (a), Thm 5.1)

For a circuit `C` with `s` gates on the chirp variables whose output is multilinear (H1), and whose canonical
terms (hamilton Lemma 3.3, `canonTerm`) satisfy the norm condition (H2_j)
`∑_{A balanced} ‖T_A^χ‖ ≤ N σ` for every colouring `χ : CIdx m → Fin j`, at any degree `j ≥ 24`:

  `E_θ |F_j(μ_θ)| ≤ e^j · 729 Cbox8 · √(2^j) · √(s λ_j) / m³ · N σ`,
  `(E|F_j| / σ)² m⁶ ≤ (e^j · 729 Cbox8)² 2^j λ_j N² s`        (DEGREE Thm 3.3 with `c_H = 0`, `C_0 = 729 Cbox8`),
  `(E|F_j| / σ)² m¹² j! ≤ (729 Cbox8)² (2e²)^j h^{2j} N² s`     (the same with `λ_j` written out),
  `e² m⁶ ≤ (729 Cbox8)² (2e²)^j N² s` if `E|F_j| ≥ e √λ_j σ`   (efficiency form, Cor 3.4 (a) / Thm 5.1 (i)).

The `ν` form (CANCEL Thm 1.2 gauge) replaces H2 by `ν_{s+1}(colTensor f χ) ≤ N σ`; under H1 the canonical
terms bound `ν_s` (`nuR_le_canon`), so the `ν` hypothesis is weaker than H2.

Proof plan.
1. `colTensor_decomp`: `colCoef_eq_colTensor` (CircColour) rewrites `canon_decomp` (CircDecomp);
   `cutRankLE_mono` (CircSpan) raises the rank bound from `s` to `R ≥ s`.
2. `nuR_le_canon`: `nuR_le_sum` (CutNu) with step 1 and `sum_canonTs` (CircDecomp, `F = tNorm`).
3. `circ_degree_bound`: `degree_bound_chirp` (CutMain) with `R = C.size`; for each `χ` the decomposition
   `⟨nBal j, canonTs C χ, balAt j, step 1, (sum_canonTs ▸ hH2 χ)⟩`.
4. `circ_size_bound`: `size_bound_chirp` (CutMain) with the same decomposition.
5. `circ_degree_bound_nu`: `degree_bound_nu_chirp` (CutMain) with `R = C.size + 1`.
6. `circ_size_bound_explicit`: step 4, unfold `lamJ`, multiply by `j! m⁶ > 0` (`Nat.factorial_pos`),
   `(Real.exp j)^2 * 2^j = (2 * Real.exp 2)^j` (`Real.exp_natCast_mul`-style rewriting: `Real.exp j ^ 2 = Real.exp 2 ^ j`
   via `← Real.exp_natCast_mul`, `mul_pow`); `field_simp`; `nlinarith`/`linarith` after rewriting.
7. `circ_efficiency`: step 4; `(E/σ)² ≥ e² λ_j` (square the hypothesis divided by `√σ > 0`, both sides `≥ 0`),
   `λ_j > 0` (`h ≠ 0`, `m ≥ 1`), cancel `λ_j` (`le_of_mul_le_mul_right`), and the exponential identity of step 6.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- The identity `(2 e²)^j = e^{2j} 2^j` used to pass between the `e^j` and `(2e²)^j` forms of the bounds. -/
private lemma exp_pow_two_eq (j : ℕ) : (2 * Real.exp 2) ^ j = Real.exp j ^ 2 * 2 ^ j := by
  have h1 : Real.exp 2 ^ j = Real.exp j ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, h1]
  ring

theorem colTensor_decomp {C : Circuit ι} (hC : IsML (toPoly C)) (χ : ι → Fin j) (hj : 3 ≤ j) {R : ℕ}
    (hR : C.size ≤ R) : IsCutDecomp R (colTensor (cubeFn C) χ) (canonTs C χ) (balAt j) := by
  have hd := canon_decomp C χ hj
  unfold IsCutDecomp at hd ⊢
  obtain ⟨hsum, hbal⟩ := hd
  refine ⟨?_, fun k => ⟨(hbal k).1, cutRankLE_mono hR (hbal k).2⟩⟩
  rw [← colCoef_eq_colTensor hC χ]
  exact hsum

/-- The atomic cut norm of the colour-coded tensor is at most the sum of the canonical term norms
(hamilton Lemma 3.3 with `ν`, under H1). -/
theorem nuR_le_canon {C : Circuit ι} (hC : IsML (toPoly C)) (χ : ι → Fin j) (hj : 3 ≤ j) {R : ℕ}
    (hR : C.size ≤ R) : nuR R (colTensor (cubeFn C) χ) ≤ ∑ A ∈ balList j, tNorm (canonTerm C χ A) := by
  have e : ∑ k, tNorm (canonTs C χ k) = ∑ A ∈ balList j, tNorm (canonTerm C χ A) :=
    sum_canonTs C χ tNorm
  exact (nuR_le_sum (canonTs C χ) (balAt j) (colTensor_decomp hC χ hj hR)).trans_eq e

/-- The H2 hypothesis gives the cut decomposition of every colour-coded tensor of a circuit with `s` gates,
with the norm sum of the canonical terms (the input of `degree_bound_chirp` and `size_bound_chirp`). -/
private lemma circ_hdec {m : ℕ} {j : ℕ} (C : Circuit (CIdx m)) (hC : IsML (toPoly C)) (hj : 24 ≤ j) {N : ℝ}
    (hH2 : ∀ χ : CIdx m → Fin j,
      ∑ A ∈ balList j, tNorm (canonTerm C χ A) ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ) (A : Fin K → Finset (Fin j)),
      IsCutDecomp C.size (colTensor (cubeFn C) χ) Ts A ∧
        ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar (cubeFn C)) := by
  intro χ
  refine ⟨nBal j, canonTs C χ, balAt j, colTensor_decomp hC χ (by omega) le_rfl, ?_⟩
  exact ((sum_canonTs C χ tNorm).trans_le (hH2 χ))

/-- **DEGREE Thm 3.3** (circuits with reuse, H1 and H2 at degree `j`, any `j ≥ 24`). -/
theorem circ_degree_bound (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) (hC : IsML (toPoly C))
    (hj : 24 ≤ j) {N : ℝ}
    (hH2 : ∀ χ : CIdx m → Fin j,
      ∑ A ∈ balList j, tNorm (canonTerm C χ A) ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (C.size * lamJ m h j) / (m : ℝ) ^ 3) *
        (N * Real.sqrt (nullVar (cubeFn C))) := by
  exact degree_bound_chirp m hm h (cubeFn C) hj (circ_hdec C hC hj hH2)

/-- **DEGREE Thm 3.3, size form**: `s ≥ m⁶ (E|F_j|/σ)² / ((e^j 729 Cbox8)² 2^j λ_j N²)`. -/
theorem circ_size_bound (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hj : 24 ≤ j) {N : ℝ}
    (hH2 : ∀ χ : CIdx m → Fin j,
      ∑ A ∈ balList j, tNorm (canonTerm C χ A) ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    (eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) / Real.sqrt (nullVar (cubeFn C))) ^ 2 *
        (m : ℝ) ^ 6 ≤
      (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j * lamJ m h j * N ^ 2 * C.size := by
  exact size_bound_chirp m hm h (cubeFn C) hj hσ (circ_hdec C hC hj hH2)

/-- The `ν` form: H2 replaced by the atomic cut norm at rank `s + 1` (no use of H1 or of the circuit). -/
theorem circ_degree_bound_nu (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) (hj : 24 ≤ j) {N : ℝ}
    (hν : ∀ χ : CIdx m → Fin j,
      nuR (C.size + 1) (colTensor (cubeFn C) χ) ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      Real.exp j * (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) *
        Real.sqrt ((C.size + 1 : ℕ) * lamJ m h j) / (m : ℝ) ^ 3) * (N * Real.sqrt (nullVar (cubeFn C))) := by
  exact degree_bound_nu_chirp m hm h (cubeFn C) hj (by omega : 1 ≤ C.size + 1) hν

/-- Size form with `λ_j` written out: `(E|F_j|/σ)² m¹² j! ≤ (729 Cbox8)² (2e²)^j h^{2j} N² s`. -/
theorem circ_size_bound_explicit (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m))
    (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C)) (hj : 24 ≤ j) {N : ℝ}
    (hH2 : ∀ χ : CIdx m → Fin j,
      ∑ A ∈ balList j, tNorm (canonTerm C χ A) ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    (eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) / Real.sqrt (nullVar (cubeFn C))) ^ 2 *
        (m : ℝ) ^ 12 * (j.factorial : ℝ) ≤
      (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j * h ^ (2 * j) * N ^ 2 * C.size := by
  have hS := circ_size_bound m hm h C hC hσ hj hH2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpos : (0 : ℝ) < (j.factorial : ℝ) * (m : ℝ) ^ 6 :=
    mul_pos (by exact_mod_cast Nat.factorial_pos j) (pow_pos hm0 6)
  have hlam : lamJ m h j * ((j.factorial : ℝ) * (m : ℝ) ^ 6) = h ^ (2 * j) := by
    unfold lamJ
    field_simp
  have hS' := mul_le_mul_of_nonneg_right hS hpos.le
  have hexp := exp_pow_two_eq j
  calc (eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) / Real.sqrt (nullVar (cubeFn C))) ^ 2 *
        (m : ℝ) ^ 12 * (j.factorial : ℝ)
      = (eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) / Real.sqrt (nullVar (cubeFn C))) ^ 2 *
          (m : ℝ) ^ 6 * ((j.factorial : ℝ) * (m : ℝ) ^ 6) := by ring
    _ ≤ (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j * lamJ m h j * N ^ 2 * C.size *
          ((j.factorial : ℝ) * (m : ℝ) ^ 6) := hS'
    _ = (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j * (lamJ m h j * ((j.factorial : ℝ) * (m : ℝ) ^ 6)) *
          N ^ 2 * C.size := by rw [hexp]; ring
    _ = (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j * h ^ (2 * j) * N ^ 2 * C.size := by rw [hlam]

/-- **Efficiency form** (DEGREE Cor 3.4 (a), Thm 5.1 (i)): if `E|F_j| ≥ e √λ_j σ` then
`e² m⁶ ≤ (729 Cbox8)² (2e²)^j N² s`, at every degree `j ≥ 24`. -/
theorem circ_efficiency (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) (C : Circuit (CIdx m))
    (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C)) (hj : 24 ≤ j) {N e : ℝ} (he : 0 ≤ e)
    (heff : e * Real.sqrt (lamJ m h j) * Real.sqrt (nullVar (cubeFn C)) ≤
      eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|))
    (hH2 : ∀ χ : CIdx m → Fin j,
      ∑ A ∈ balList j, tNorm (canonTerm C χ A) ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    e ^ 2 * (m : ℝ) ^ 6 ≤ (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j * N ^ 2 * C.size := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hv : 0 < nullVar (cubeFn C) := hσ
  have hlpos : 0 < lamJ m h j := by
    unfold lamJ
    apply div_pos
    · exact Even.pow_pos ⟨j, by ring⟩ hh
    · exact mul_pos (by exact_mod_cast Nat.factorial_pos j) (pow_pos hm0 6)
  have hS := circ_size_bound m hm h C hC hσ hj hH2
  have hE0 : 0 ≤ eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
    unfold eθ
    exact div_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _) (Nat.cast_nonneg _)
  set E := eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) with hE
  have hsl : Real.sqrt (lamJ m h j) * Real.sqrt (lamJ m h j) = lamJ m h j :=
    Real.mul_self_sqrt hlpos.le
  have hsv : Real.sqrt (nullVar (cubeFn C)) * Real.sqrt (nullVar (cubeFn C)) = nullVar (cubeFn C) :=
    Real.mul_self_sqrt hv.le
  have hnn : 0 ≤ e * Real.sqrt (lamJ m h j) * Real.sqrt (nullVar (cubeFn C)) :=
    mul_nonneg (mul_nonneg he (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hsq := mul_le_mul heff heff hnn hE0
  -- `e² λ_j σ ≤ E²` from the squared efficiency hypothesis
  have hsq2 : e ^ 2 * lamJ m h j * nullVar (cubeFn C) ≤ E * E := by
    have e1 : (e * Real.sqrt (lamJ m h j) * Real.sqrt (nullVar (cubeFn C))) *
        (e * Real.sqrt (lamJ m h j) * Real.sqrt (nullVar (cubeFn C))) =
          e ^ 2 * lamJ m h j * nullVar (cubeFn C) := by
      linear_combination (e ^ 2 * (Real.sqrt (nullVar (cubeFn C)) * Real.sqrt (nullVar (cubeFn C)))) * hsl +
        (e ^ 2 * lamJ m h j) * hsv
    rw [← e1]
    exact hsq
  -- hence `e² λ_j ≤ (E/√σ)²`
  have hX : e ^ 2 * lamJ m h j ≤ (E / Real.sqrt (nullVar (cubeFn C))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hv.le, le_div_iff₀ hv, sq E]
    exact hsq2
  have h2 := mul_le_mul_of_nonneg_right hX (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)
  have h3 := h2.trans hS
  have hfin : lamJ m h j * (e ^ 2 * (m : ℝ) ^ 6) ≤
      lamJ m h j * ((729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j * N ^ 2 * C.size) := by
    calc lamJ m h j * (e ^ 2 * (m : ℝ) ^ 6) = e ^ 2 * lamJ m h j * (m : ℝ) ^ 6 := by ring
      _ ≤ (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j * lamJ m h j * N ^ 2 * C.size := h3
      _ = lamJ m h j * ((729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j * N ^ 2 * C.size) := by
        rw [exp_pow_two_eq]
        ring
  exact le_of_mul_le_mul_left hfin hlpos

end GwExponent.Algebra
