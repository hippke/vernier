-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXFinner
import GwExponent.Algebra.SpXFixTrain
import GwExponent.Algebra.SpineONZ
import GwExponent.Algebra.SpineTrainRep
import GwExponent.Algebra.SpineMarkov

/-!
# The letter-bond train lemma, abstract form (SPINE2 Lemma 2.4) (package `SpXLetterTrain`)

Setting: train blocks `t = 0, …, D` (lengths `ℓ t`, prefix words), final block of length `b`, generators
`G t : Fin s → (words of length pl ℓ t) → ℝ` nested as in Spine's `train_level` (so every bond space has dimension
`≤ s`). Bonds `Fin nb`; block `t` has label-dependent test functions `g θ t λ`, depending on the letters of the bonds
`M t` only; the final block `gF θ λ` depends on `MF`. Every bond meets at least two blocks (`hcov`: a block that
meets only one train block is not a bond; SPINE2 treats it inside that block). Hypotheses:
- letter frame (`hLF`): `E_θ ∑_{λ on M t} ⟨φ, g θ t λ⟩² ≤ K t ‖φ‖²` for every `φ` (from the frame bound (F) by the
  diagonal-restriction argument of SPINE2; the bridge from patterns is the next design round);
- final block (`hHF`): `∑_{λ on MF} ⟨z, gF θ λ⟩² ≤ HF ‖z‖²` pointwise.
Conclusion: one exceptional set `E`, `|E| ≤ |Θ| ∑_{t ≤ D} s K_t / τ_t`, chosen before `T`, such that off `E`
for every `T ∈ span(G D) ⊗ (words of length b)`:
`|∑_λ lamG … λ T| ≤ ‖T‖ √HF ∏_{t ≤ D} √τ_t`.
Bonds are free `l²` indices: the mass is charged by the bond dimension `s` only, never by `|ι|^{#bonds}`.
Numerical test of the concrete instance (patterns, contraction, open bonds, passing bonds, frame):
`spx_numerics/test_train_bonds.py`, 700 random trains, all checks pass.

Proof plan.
1. `ψ t := Classical.choose (onz_exists (G t))` (SpineONZ); nesting `rep_of_nest`, and `rep_of_gen` for `T`
   (SpineTrainRep), as in `train_level`.
2. Level functions: `F 0 θ = sumOn i0 (M 0) (λ ↦ nsq (k ↦ wInner (ψ 0 k) (g θ 0 λ)))`,
   `F (t+1) θ = sumOn i0 (M (t+1)) (λ ↦ frob (coreG (ψ t) (ψ (t+1)) (g θ (t+1) λ)))`.
   `E := ⋃_{t ≤ D} {θ : τ t < F t θ}` (`Finset.biUnion` over `range (D+1)`).
3. Mass: `eθ (F t) ≤ K t * s`: expand `frob`, exchange `sumOn` with the sums over `k, k'`, apply `hLF` to each core
   `φ = coreT (ψ t) (ψ (t+1)) k k'`, then `core_budget` (SpineCore: `∑_{k k'} ‖φ_{k k'}‖² ≤ s`); for `t = 0`
   `tNormSq_le_one_of_onz`. Then `markov_card` and `card_biUnion_le_real` (SpineMarkov).
4. Off `E`: `|lamTot| ≤ ∑_λ |lamG λ|` (`Finset.abs_sum_le_sum_abs`), `fix_train` for each `λ`, then `finner_two` with
   factors indexed by `range (D + 2)` (`t ≤ D`: the square roots of the per-`λ` level quantities; `t = D + 1`: the
   final factor `√(∑_k ⟨z_k, gF θ λ⟩²)` with `M (D+1) := MF`). Dependence: `BondDep` of `g`/`gF` transfers to the
   factors. `‖factor t‖₂ = √(F t θ) ≤ √(τ t)`; final `‖·‖₂² ≤ HF ∑_k ‖z_k‖² ≤ HF ‖T‖²` (`hHF`, `onz_bessel_append`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- The expectation over `Θ` is additive over finite sums. -/
private lemma eθ_sum_apply {β : Type*} (J : Finset β) (f : β → Θ → ℝ) :
    eθ (fun θ => ∑ j ∈ J, f j θ) = ∑ j ∈ J, eθ (f j) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- `sumOn` is additive over finite sums of functions. -/
private lemma sumOn_sum_apply {nb : ℕ} {β : Type*} (i0 : ι) (M : Finset (Fin nb)) (J : Finset β)
    (f : β → (Fin nb → ι) → ℝ) :
    sumOn i0 M (fun x => ∑ j ∈ J, f j x) = ∑ j ∈ J, sumOn i0 M (f j) := by
  unfold sumOn
  exact Finset.sum_comm

/-- `sumOn` of a nonnegative function is nonnegative. -/
private lemma sumOn_nonneg' {nb : ℕ} (i0 : ι) (M : Finset (Fin nb)) (F : (Fin nb → ι) → ℝ)
    (hF : ∀ x, 0 ≤ F x) : 0 ≤ sumOn i0 M F := by
  unfold sumOn
  exact Finset.sum_nonneg fun x _ => hF x

/-- Squares of square roots of nonnegative functions. -/
private lemma sumOn_sqrt_sq {nb : ℕ} (i0 : ι) (M : Finset (Fin nb)) (F : (Fin nb → ι) → ℝ)
    (hF : ∀ x, 0 ≤ F x) : sumOn i0 M (fun x => Real.sqrt (F x) ^ 2) = sumOn i0 M F := by
  unfold sumOn
  exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hF x)

/-- Bonds of level `t`: `M t` for `t ≤ D`, the final bonds `MF` for `t > D`. -/
private def bondSet {nb : ℕ} (D : ℕ) (M : ℕ → Finset (Fin nb)) (MF : Finset (Fin nb)) (t : ℕ) :
    Finset (Fin nb) :=
  if t ≤ D then M t else MF

/-- Level quantities of the train bound at one `θ`: `nsq` of the first block (index `0`), the squared core
Frobenius norms of the blocks `1 ≤ t ≤ D` (index `t`), and the final level `Lf` (index `D + 1`). -/
private noncomputable def lvlL {nb s : ℕ} (ℓ : ℕ → ℕ) (D : ℕ) (ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ)
    (gθ : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ) (Lf : (Fin nb → ι) → ℝ) :
    ℕ → (Fin nb → ι) → ℝ
  | 0 => fun x => nsq (fun k => wInner (ψ 0 k) (gθ 0 x))
  | t + 1 => fun x =>
      if t < D then frob (coreG (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) (gθ (t + 1) x))
      else Lf x

/-- The level quantities are nonnegative when the final level is. -/
private lemma lvlL_nonneg {nb s : ℕ} {ℓ : ℕ → ℕ} {D : ℕ} {ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ}
    {gθ : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ} {Lf : (Fin nb → ι) → ℝ} (hLf : ∀ x, 0 ≤ Lf x)
    (t : ℕ) (x : Fin nb → ι) : 0 ≤ lvlL ℓ D ψ gθ Lf t x := by
  cases t with
  | zero =>
    simp only [lvlL, nsq]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  | succ t =>
    simp only [lvlL]
    split_ifs
    · simp only [frob]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    · exact hLf x

/-- The level quantities depend only on the letters of the bonds `bondSet`. -/
private lemma lvlL_bond {nb s : ℕ} {ℓ : ℕ → ℕ} {D : ℕ} {ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ}
    {gθ : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ} {Lf : (Fin nb → ι) → ℝ}
    {M : ℕ → Finset (Fin nb)} {MF : Finset (Fin nb)}
    (hdep : ∀ t ≤ D, BondDep (M t) (gθ t)) (hLfdep : BondDep MF Lf) (t : ℕ) :
    BondDep (bondSet D M MF t) (lvlL ℓ D ψ gθ Lf t) := by
  intro a a' h
  cases t with
  | zero =>
    have hM : bondSet D M MF 0 = M 0 := by unfold bondSet; exact if_pos (Nat.zero_le D)
    rw [hM] at h
    simp only [lvlL]
    rw [hdep 0 (Nat.zero_le D) a a' h]
  | succ t =>
    by_cases htD : t < D
    · have hM : bondSet D M MF (t + 1) = M (t + 1) := by unfold bondSet; exact if_pos (by omega)
      rw [hM] at h
      simp only [lvlL, if_pos htD]
      rw [hdep (t + 1) (by omega) a a' h]
    · have hM : bondSet D M MF (t + 1) = MF := by unfold bondSet; exact if_neg (by omega)
      rw [hM] at h
      simp only [lvlL, if_neg htD]
      exact hLfdep a a' h

/-- The level `D + 1` is the final level. -/
private lemma lvlL_final {nb s : ℕ} {ℓ : ℕ → ℕ} {D : ℕ} {ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ}
    {gθ : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ} {Lf : (Fin nb → ι) → ℝ} :
    lvlL ℓ D ψ gθ Lf (D + 1) = Lf := by
  funext x
  simp [lvlL]

/-- Below level `D` the final level does not matter. -/
private lemma lvlL_congr_of_le {nb s : ℕ} {ℓ : ℕ → ℕ} {D : ℕ} {ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ}
    {gθ : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ} {Lf Lf' : (Fin nb → ι) → ℝ} (t : ℕ) (ht : t ≤ D) :
    lvlL ℓ D ψ gθ Lf t = lvlL ℓ D ψ gθ Lf' t := by
  cases t with
  | zero => rfl
  | succ t =>
    funext x
    simp only [lvlL, if_pos (show t < D by omega)]

/-- Mass of the level `0`: the expectation of the first-block level is at most `s K_0`. -/
private lemma lvlL_mass_zero {nb s : ℕ} {ℓ : ℕ → ℕ} {D : ℕ} (i0 : ι)
    {ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ}
    {g : Θ → (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ} {M : ℕ → Finset (Fin nb)} {K : ℕ → ℝ}
    (hK0 : ∀ t ≤ D, 0 ≤ K t) (hON : ∀ t, IsONZ (ψ t))
    (hLF : ∀ t ≤ D, ∀ φ : (Fin (ℓ t) → ι) → ℝ,
      eθ (fun θ => sumOn i0 (M t) (fun asg => wInner φ (g θ t asg) ^ 2)) ≤ K t * tNormSq φ)
    (Lf : (Fin nb → ι) → ℝ) :
    eθ (fun θ => sumOn i0 (M 0) (lvlL ℓ D ψ (fun t => g θ t) Lf 0)) ≤ s * K 0 := by
  have hk : ∀ k : Fin s, eθ (fun θ => sumOn i0 (M 0) (fun asg => wInner (ψ 0 k) (g θ 0 asg) ^ 2)) ≤ K 0 :=
    fun k => (hLF 0 (Nat.zero_le _) (ψ 0 k)).trans
      (mul_le_of_le_one_right (hK0 0 (Nat.zero_le _)) (tNormSq_le_one_of_onz (hON 0) k))
  have hsum : (fun θ => sumOn i0 (M 0) (lvlL ℓ D ψ (fun t => g θ t) Lf 0)) =
      fun θ => ∑ k : Fin s, sumOn i0 (M 0) (fun asg => wInner (ψ 0 k) (g θ 0 asg) ^ 2) := by
    funext θ
    exact sumOn_sum_apply i0 (M 0) univ (fun k asg => wInner (ψ 0 k) (g θ 0 asg) ^ 2)
  calc eθ (fun θ => sumOn i0 (M 0) (lvlL ℓ D ψ (fun t => g θ t) Lf 0))
      = eθ (fun θ => ∑ k : Fin s, sumOn i0 (M 0) (fun asg => wInner (ψ 0 k) (g θ 0 asg) ^ 2)) := by
        rw [hsum]
    _ = ∑ k : Fin s, eθ (fun θ => sumOn i0 (M 0) (fun asg => wInner (ψ 0 k) (g θ 0 asg) ^ 2)) :=
        eθ_sum_apply univ (fun k θ => sumOn i0 (M 0) (fun asg => wInner (ψ 0 k) (g θ 0 asg) ^ 2))
    _ ≤ ∑ _k : Fin s, K 0 := Finset.sum_le_sum fun k _ => hk k
    _ = s * K 0 := by simp

/-- Mass of the level `t + 1` (for `t + 1 ≤ D`): the expectation is at most `s K_{t+1}`. -/
private lemma lvlL_mass_succ {nb s : ℕ} {ℓ : ℕ → ℕ} {D : ℕ} (i0 : ι)
    {ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ}
    {g : Θ → (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ} {M : ℕ → Finset (Fin nb)} {K : ℕ → ℝ}
    (hK0 : ∀ t ≤ D, 0 ≤ K t) (hON : ∀ t, IsONZ (ψ t))
    (hLF : ∀ t ≤ D, ∀ φ : (Fin (ℓ t) → ι) → ℝ,
      eθ (fun θ => sumOn i0 (M t) (fun asg => wInner φ (g θ t asg) ^ 2)) ≤ K t * tNormSq φ)
    (Lf : (Fin nb → ι) → ℝ) (t : ℕ) (ht : t + 1 ≤ D) :
    eθ (fun θ => sumOn i0 (M (t + 1)) (lvlL ℓ D ψ (fun t => g θ t) Lf (t + 1))) ≤ s * K (t + 1) := by
  have hfun : ∀ θ, lvlL ℓ D ψ (fun t => g θ t) Lf (t + 1) = fun x => ∑ k : Fin s, ∑ k' : Fin s,
      wInner (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k') (g θ (t + 1) x) ^ 2 := by
    intro θ
    funext x
    simp only [lvlL, if_pos (show t < D by omega)]
    rfl
  have hsum : (fun θ => sumOn i0 (M (t + 1)) (lvlL ℓ D ψ (fun t => g θ t) Lf (t + 1))) =
      fun θ => ∑ k : Fin s, ∑ k' : Fin s,
        sumOn i0 (M (t + 1)) (fun x => wInner (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k')
          (g θ (t + 1) x) ^ 2) := by
    funext θ
    rw [hfun θ, sumOn_sum_apply]
    exact Finset.sum_congr rfl fun k _ =>
      sumOn_sum_apply i0 (M (t + 1)) univ (fun k' x => wInner (coreT (a := pl ℓ t) (b := ℓ (t + 1))
        (ψ t) (ψ (t + 1)) k k') (g θ (t + 1) x) ^ 2)
  rw [hsum]
  calc eθ (fun θ => ∑ k : Fin s, ∑ k' : Fin s,
        sumOn i0 (M (t + 1)) (fun x => wInner (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k')
          (g θ (t + 1) x) ^ 2))
      = ∑ k : Fin s, eθ (fun θ => ∑ k' : Fin s,
          sumOn i0 (M (t + 1)) (fun x => wInner (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k')
            (g θ (t + 1) x) ^ 2)) :=
        eθ_sum_apply univ (fun k θ => ∑ k' : Fin s,
          sumOn i0 (M (t + 1)) (fun x => wInner (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k')
            (g θ (t + 1) x) ^ 2))
    _ = ∑ k : Fin s, ∑ k' : Fin s, eθ (fun θ =>
          sumOn i0 (M (t + 1)) (fun x => wInner (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k')
            (g θ (t + 1) x) ^ 2)) :=
        Finset.sum_congr rfl fun k _ => eθ_sum_apply univ (fun k' θ =>
          sumOn i0 (M (t + 1)) (fun x => wInner (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k')
            (g θ (t + 1) x) ^ 2))
    _ ≤ ∑ k : Fin s, ∑ k' : Fin s,
          K (t + 1) * tNormSq (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k') :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => hLF (t + 1) ht _
    _ = K (t + 1) * ∑ k : Fin s, ∑ k' : Fin s,
          tNormSq (coreT (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1)) k k') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ ≤ K (t + 1) * s :=
        mul_le_mul_of_nonneg_left (core_budget (a := pl ℓ t) (b := ℓ (t + 1)) (hON t) (hON (t + 1)))
          (hK0 (t + 1) ht)
    _ = s * K (t + 1) := mul_comm _ _

/-- Mass of every level `t ≤ D`. -/
private lemma lvlL_mass {nb s : ℕ} {ℓ : ℕ → ℕ} {D : ℕ} (i0 : ι)
    {ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ}
    {g : Θ → (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ} {M : ℕ → Finset (Fin nb)} {K : ℕ → ℝ}
    (hK0 : ∀ t ≤ D, 0 ≤ K t) (hON : ∀ t, IsONZ (ψ t))
    (hLF : ∀ t ≤ D, ∀ φ : (Fin (ℓ t) → ι) → ℝ,
      eθ (fun θ => sumOn i0 (M t) (fun asg => wInner φ (g θ t asg) ^ 2)) ≤ K t * tNormSq φ)
    (Lf : (Fin nb → ι) → ℝ) (t : ℕ) (ht : t ≤ D) :
    eθ (fun θ => sumOn i0 (M t) (lvlL ℓ D ψ (fun t => g θ t) Lf t)) ≤ s * K t := by
  cases t with
  | zero => exact lvlL_mass_zero i0 hK0 hON hLF Lf
  | succ t => exact lvlL_mass_succ i0 hK0 hON hLF Lf t ht

theorem letter_train {nb s D b : ℕ} (i0 : ι) (ℓ : ℕ → ℕ)
    (g : Θ → (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ) (gF : Θ → (Fin nb → ι) → (Fin b → ι) → ℝ)
    (M : ℕ → Finset (Fin nb)) (MF : Finset (Fin nb))
    (hdep : ∀ θ, ∀ t ≤ D, BondDep (M t) (g θ t)) (hdepF : ∀ θ, BondDep MF (gF θ))
    (hcov : ∀ bd : Fin nb,
      2 ≤ ((range (D + 1)).filter (fun t => bd ∈ M t)).card + (if bd ∈ MF then 1 else 0))
    (K τ : ℕ → ℝ) (hK0 : ∀ t ≤ D, 0 ≤ K t) (hτ : ∀ t ≤ D, 0 < τ t)
    (hLF : ∀ t ≤ D, ∀ φ : (Fin (ℓ t) → ι) → ℝ,
      eθ (fun θ => sumOn i0 (M t) (fun asg => wInner φ (g θ t asg) ^ 2)) ≤ K t * tNormSq φ)
    {HF : ℝ} (hHF0 : 0 ≤ HF)
    (hHF : ∀ θ, ∀ z : (Fin b → ι) → ℝ, sumOn i0 MF (fun asg => wInner z (gF θ asg) ^ 2) ≤ HF * tNormSq z)
    (G : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ)
    (hG : ∀ t < D, ∀ g', ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, G (t + 1) g' (Fin.append u v) = ∑ g'', G t g'' u * R g'' v) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * ∑ t ∈ range (D + 1), s * K t / τ t ∧
      ∀ θ ∉ E, ∀ T : (Fin (pl ℓ D + b) → ι) → ℝ,
        (∃ Q : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ g', G D g' u * Q g' v) →
        |lamTot ℓ D b (g θ) (gF θ) T| ≤
          Real.sqrt (tNormSq T) * Real.sqrt HF * ∏ t ∈ range (D + 1), Real.sqrt (τ t) := by
  choose ψ hON hA hB using fun t => onz_exists (G t)
  have hrepN : ∀ t < D, ∀ k' : Fin s, ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, ψ (t + 1) k' (Fin.append u v) = ∑ k, ψ t k u * R k v :=
    fun t ht => rep_of_nest (a := pl ℓ t) (b := ℓ (t + 1)) (hA t) (hB (t + 1)) (hG t ht)
  -- the exceptional set: the final level is irrelevant below level `D + 1`, so it uses the zero final level
  refine ⟨(range (D + 1)).biUnion fun t =>
      univ.filter (fun θ => τ t < sumOn i0 (M t) (lvlL ℓ D ψ (fun t => g θ t) (fun _ => 0) t)), ?_, ?_⟩
  · calc (((range (D + 1)).biUnion fun t =>
          univ.filter (fun θ => τ t < sumOn i0 (M t) (lvlL ℓ D ψ (fun t => g θ t) (fun _ => 0) t))).card : ℝ)
        ≤ ∑ t ∈ range (D + 1), (Fintype.card Θ : ℝ) *
            eθ (fun θ => sumOn i0 (M t) (lvlL ℓ D ψ (fun t => g θ t) (fun _ => 0) t)) / τ t := by
          apply card_biUnion_le_real
          intro t ht
          have ht' : t ≤ D := by have := Finset.mem_range.mp ht; omega
          exact markov_card _ (fun θ => sumOn_nonneg' i0 (M t) _
            (fun x => lvlL_nonneg (fun _ => le_refl (0 : ℝ)) t x)) (hτ t ht')
      _ ≤ ∑ t ∈ range (D + 1), (Fintype.card Θ : ℝ) * (s * K t) / τ t := by
          apply Finset.sum_le_sum
          intro t ht
          have ht' : t ≤ D := by have := Finset.mem_range.mp ht; omega
          have hm := lvlL_mass i0 hK0 hON hLF (fun _ => 0) t ht'
          have hτt := hτ t ht'
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) hτt.le
      _ = Fintype.card Θ * ∑ t ∈ range (D + 1), s * K t / τ t := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => mul_div_assoc _ _ _
  · intro θ hθ T hT
    -- levels of the fixed θ with the true final level, obtained as an opaque function with its equation
    obtain ⟨LfT, hLfT⟩ : ∃ L : (Fin nb → ι) → ℝ, ∀ x, L x =
        nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v)) (gF θ x)) :=
      ⟨_, fun x => rfl⟩
    have hLfT0 : ∀ x, 0 ≤ LfT x := fun x => by
      rw [hLfT]
      simp only [nsq]
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    have hLfTdep : BondDep MF LfT := fun a a' h => by
      rw [hLfT, hLfT, hdepF θ a a' h]
    have hle : ∀ t ≤ D, sumOn i0 (M t) (lvlL ℓ D ψ (fun t => g θ t) (fun _ => 0) t) ≤ τ t := by
      intro t ht
      by_contra hc
      apply hθ
      rw [Finset.mem_biUnion]
      exact ⟨t, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hc⟩⟩
    have hleT : ∀ t ≤ D, sumOn i0 (M t) (lvlL ℓ D ψ (fun t => g θ t) LfT t) ≤ τ t := by
      intro t ht
      rw [lvlL_congr_of_le (Lf' := fun _ => 0) t ht]
      exact hle t ht
    have hTψ : ∃ Q : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ k, ψ D k u * Q k v :=
      rep_of_gen (hA D) T hT
    have hprod : ∀ asg, ∏ t ∈ range (D + 1 + 1), Real.sqrt (lvlL ℓ D ψ (fun t => g θ t) LfT t asg) =
        Real.sqrt (nsq (fun k => wInner (ψ 0 k) (g θ 0 asg))) *
          (∏ t ∈ range D, Real.sqrt (frob (coreG (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1))
            (g θ (t + 1) asg)))) * Real.sqrt (LfT asg) := by
      intro asg
      rw [Finset.prod_range_succ, Finset.prod_range_succ']
      have hD : ∏ t ∈ range D, Real.sqrt (lvlL ℓ D ψ (fun t => g θ t) LfT (t + 1) asg) =
          ∏ t ∈ range D, Real.sqrt (frob (coreG (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1))
            (g θ (t + 1) asg))) :=
        Finset.prod_congr rfl fun t ht => by
          simp only [lvlL, if_pos (Finset.mem_range.mp ht)]
      rw [hD]
      simp only [lvlL, lt_self_iff_false, if_false]
      ring
    have hfix : ∀ asg, |lamG ℓ D b (fun t => g θ t) (gF θ) asg T| ≤
        ∏ t ∈ range (D + 1 + 1), Real.sqrt (lvlL ℓ D ψ (fun t => g θ t) LfT t asg) := by
      intro asg
      rw [hprod asg, hLfT asg]
      exact fix_train ℓ ψ (fun t _ => hON t) hrepN (fun t => g θ t) (gF θ) asg T hTψ
    have hbond : ∀ t, BondDep (bondSet D M MF t) (lvlL ℓ D ψ (fun t => g θ t) LfT t) :=
      fun t => lvlL_bond (fun t ht => hdep θ t ht) hLfTdep t
    have hcov' : ∀ bd : Fin nb, 2 ≤ ((range (D + 1 + 1)).filter (fun t => bd ∈ bondSet D M MF t)).card := by
      intro bd
      have hc : ((range (D + 1 + 1)).filter (fun t => bd ∈ bondSet D M MF t)).card =
          ((range (D + 1)).filter (fun t => bd ∈ M t)).card + (if bd ∈ MF then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter,
          Finset.sum_range_succ (fun t => if bd ∈ bondSet D M MF t then 1 else 0) (D + 1)]
        have hs : ∑ t ∈ range (D + 1), (if bd ∈ bondSet D M MF t then 1 else 0) =
            ∑ t ∈ range (D + 1), (if bd ∈ M t then 1 else 0) :=
          Finset.sum_congr rfl fun t ht => by
            have ht' : t ≤ D := by have := Finset.mem_range.mp ht; omega
            unfold bondSet
            rw [if_pos ht']
        have hl : (if bd ∈ bondSet D M MF (D + 1) then 1 else 0) = (if bd ∈ MF then 1 else 0) := by
          unfold bondSet
          rw [if_neg (show ¬ (D + 1 ≤ D) by omega)]
        rw [hs, hl]
      rw [hc]
      exact hcov bd
    have hL0 : ∀ t x, 0 ≤ lvlL ℓ D ψ (fun t => g θ t) LfT t x := fun t x => lvlL_nonneg hLfT0 t x
    have hstep2 : ∑ asg, ∏ t ∈ range (D + 1 + 1), Real.sqrt (lvlL ℓ D ψ (fun t => g θ t) LfT t asg) ≤
        ∏ t ∈ range (D + 1 + 1), Real.sqrt (sumOn i0 (bondSet D M MF t) (lvlL ℓ D ψ (fun t => g θ t) LfT t)) := by
      have hf := finner_two i0 (range (D + 1 + 1)) (bondSet D M MF)
        (fun t x => Real.sqrt (lvlL ℓ D ψ (fun t => g θ t) LfT t x))
        (fun t _ x => Real.sqrt_nonneg _)
        (fun t ht => fun a a' h => congrArg Real.sqrt (hbond t a a' h))
        hcov'
      have hconv : ∀ t ∈ range (D + 1 + 1),
          Real.sqrt (sumOn i0 (bondSet D M MF t) (fun x => Real.sqrt (lvlL ℓ D ψ (fun t => g θ t) LfT t x) ^ 2)) =
            Real.sqrt (sumOn i0 (bondSet D M MF t) (lvlL ℓ D ψ (fun t => g θ t) LfT t)) :=
        fun t _ => by rw [sumOn_sqrt_sq i0 _ _ (hL0 t)]
      exact hf.trans_eq (Finset.prod_congr rfl hconv)
    have hA1 : ∏ t ∈ range (D + 1), Real.sqrt (sumOn i0 (bondSet D M MF t) (lvlL ℓ D ψ (fun t => g θ t) LfT t)) ≤
        ∏ t ∈ range (D + 1), Real.sqrt (τ t) :=
      Finset.prod_le_prod₀ (fun t _ => Real.sqrt_nonneg _) fun t ht => by
        have ht' : t ≤ D := by have := Finset.mem_range.mp ht; omega
        have hbs : bondSet D M MF t = M t := by unfold bondSet; exact if_pos ht'
        rw [hbs]
        exact Real.sqrt_le_sqrt (hleT t ht')
    have hbsF : bondSet D M MF (D + 1) = MF := by
      unfold bondSet
      exact if_neg (show ¬ (D + 1 ≤ D) by omega)
    have hfinal : sumOn i0 MF (lvlL ℓ D ψ (fun t => g θ t) LfT (D + 1)) ≤ HF * tNormSq T := by
      rw [lvlL_final]
      have hfun : LfT = fun x => ∑ k : Fin s, wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v)) (gF θ x) ^ 2 := by
        funext x
        rw [hLfT]
        rfl
      calc sumOn i0 MF LfT
          = ∑ k : Fin s, sumOn i0 MF (fun x => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v)) (gF θ x) ^ 2) := by
            rw [hfun]
            exact sumOn_sum_apply i0 MF univ (fun k x => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v))
              (gF θ x) ^ 2)
        _ ≤ ∑ k : Fin s, HF * tNormSq (fun v => ∑ u, ψ D k u * T (Fin.append u v)) :=
            Finset.sum_le_sum fun k _ => hHF θ _
        _ = HF * ∑ k : Fin s, tNormSq (fun v => ∑ u, ψ D k u * T (Fin.append u v)) := by
            rw [Finset.mul_sum]
        _ ≤ HF * tNormSq T := mul_le_mul_of_nonneg_left (onz_bessel_append (hON D) T) hHF0
    have hfinal' : Real.sqrt (sumOn i0 (bondSet D M MF (D + 1)) (lvlL ℓ D ψ (fun t => g θ t) LfT (D + 1))) ≤
        Real.sqrt HF * Real.sqrt (tNormSq T) := by
      rw [hbsF, ← Real.sqrt_mul hHF0]
      exact Real.sqrt_le_sqrt hfinal
    have hprodF : ∏ t ∈ range (D + 1 + 1), Real.sqrt (sumOn i0 (bondSet D M MF t) (lvlL ℓ D ψ (fun t => g θ t) LfT t)) ≤
        (∏ t ∈ range (D + 1), Real.sqrt (τ t)) * (Real.sqrt HF * Real.sqrt (tNormSq T)) := by
      rw [Finset.prod_range_succ (fun t => Real.sqrt (sumOn i0 (bondSet D M MF t)
        (lvlL ℓ D ψ (fun t => g θ t) LfT t))) (D + 1)]
      exact mul_le_mul hA1 hfinal' (Real.sqrt_nonneg _) (Finset.prod_nonneg fun t _ => Real.sqrt_nonneg _)
    calc |lamTot ℓ D b (fun t => g θ t) (gF θ) T|
        ≤ ∑ asg, |lamG ℓ D b (fun t => g θ t) (gF θ) asg T| := by
          unfold lamTot
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ asg, ∏ t ∈ range (D + 1 + 1), Real.sqrt (lvlL ℓ D ψ (fun t => g θ t) LfT t asg) :=
          Finset.sum_le_sum fun asg _ => hfix asg
      _ ≤ ∏ t ∈ range (D + 1 + 1), Real.sqrt (sumOn i0 (bondSet D M MF t) (lvlL ℓ D ψ (fun t => g θ t) LfT t)) :=
          hstep2
      _ ≤ (∏ t ∈ range (D + 1), Real.sqrt (τ t)) * (Real.sqrt HF * Real.sqrt (tNormSq T)) := hprodF
      _ = Real.sqrt (tNormSq T) * Real.sqrt HF * ∏ t ∈ range (D + 1), Real.sqrt (τ t) := by ring

end GwExponent.Algebra
