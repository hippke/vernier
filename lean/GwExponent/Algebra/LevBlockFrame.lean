-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevLinear
import GwExponent.Algebra.ProdBlockCor
import GwExponent.Algebra.ProdCentredProd

/-!
# Frame constant of a block of samples with small energy (unequal energies)

Source: LEVELSET.md Lemma 1.2 (b) and sect. 6: `Γ(W) ≤ e^{h_B²} - 1` for every `W ⊆ L²₀(B)`,
`h_B² = h² |S_B| / n` (ATTACK2 Prop 1.1 with one block; part Prod, `chirp_block_bound`).

Statements (`m ≥ 1`, `B` a set of letters whose samples lie in `S`):
* `lev_centredIn_of_inL20`: `f ∈ L²₀(B)` ⇒ `CentredIn B f`.
* `lev_shift_sq_chirp_block`: `DepOn B q` ⇒ `E_θ u_q² ≤ (e^{h²|S|/m³} - 1) σ_q²` (any `q`, not centred).
* `lev_subFrame_chirp_block`: every submodule `W ⊆ L²₀(B)` has `SubFrame (chirpMean m h) W (e^{h²|S|/m³} - 1)`.

Plan. `CentredIn`: `f (patch B y x) = f y` (`DepOn B`, `patch` agrees with `y` on `B`), so the inner
null mean is `mlExt f 0 = 0`. Bound: `chirp_block_bound` with `κ = Unit`, `s = {()}` (`Finset.singleton_nonempty`),
`B' = fun _ => B`, `S' = fun _ => S`, `Z = centre q` (`depOn_centre`; `CentredIn` by the first lemma since
`mlExt (centre q) 0 = 0`, `mlExt_centre`); `shift (centre q) = shift q` (`mlExt_centre`), `nullVar (centre q) = nullVar q`
(`mlExt_centre_sq` or direct). Square the pointwise bound (`sq_abs`, `mul_pow`, `Real.sq_sqrt`, `exp ≥ 1`),
average (`eθ` of a pointwise inequality). For `W`: `nullVar f = E₀ f²` (`lev_nullVar_of_centred`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f ∈ L²₀(B)` is centred in `B`: patching the `B`-bits of `y` into `x` gives `f (patch B y x) = f y`
(`DepOn B`), whose null mean is `mlExt f 0 = 0`. -/
theorem lev_centredIn_of_inL20 {B : Finset ι} {f : (ι → Bool) → ℝ} (hf : InL20 B f) : CentredIn B f := by
  intro x
  have hpatch : (fun y => f (patch B y x)) = f := by
    funext y
    exact hf.1 _ _ (fun i hi => by simp [patch, hi])
  show mlExt (fun y => f (patch B y x)) 0 = 0
  rw [hpatch]
  exact hf.2

/-- Centring a function that depends only on `B` gives a function centred in `B`. -/
private lemma centre_centredIn_aux {B : Finset ι} {q : (ι → Bool) → ℝ} (hq : DepOn B q) :
    CentredIn B (centre q) :=
  lev_centredIn_of_inL20 ⟨depOn_centre hq, by rw [mlExt_centre, sub_self]⟩

/-- Pointwise on labels: the response of `centre q` is the response of `q`. -/
private lemma shift_centre_aux {m : ℕ} (μ : Label m → ι → ℝ) (q : (ι → Bool) → ℝ) (θ : Label m) :
    shift μ (centre q) θ = shift μ q θ := by
  simp only [shift, mlExt_centre]
  ring

/-- Uniform average of a constant over a nonempty finite label type. -/
private lemma eθ_const_aux {Θ : Type*} [Fintype Θ] [Nonempty Θ] (c : ℝ) :
    eθ (fun _ : Θ => c) = c := by
  have hN : (Fintype.card Θ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold eθ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Monotonicity of the uniform average over labels. -/
private lemma eθ_mono_aux {Θ : Type*} [Fintype Θ] {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) :
    eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

theorem lev_shift_sq_chirp_block (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (B : Finset (CIdx m))
    (S : Finset (Fin (m ^ 3))) (hBS : ∀ i ∈ B, i.1 ∈ S) {q : (CIdx m → Bool) → ℝ} (hq : DepOn B q) :
    eθ (fun θ => shift (chirpMean m h) q θ ^ 2) ≤
      (Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1) * nullVar q := by
  have hm0 : 0 < m := by omega
  have : Nonempty (Label m) := ⟨(⟨0, hm0⟩, ⟨0, pow_pos hm0 2⟩, ⟨0, pow_pos hm0 3⟩)⟩
  -- the one-block bound for `Z = centre q` (`κ = Unit`, `s = {()}`)
  have hU : (({()} : Finset Unit).biUnion fun _ => B) = B := by simp
  have hk : 0 ≤ Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1 := by
    have : 0 ≤ h ^ 2 * S.card / (m : ℝ) ^ 3 := by positivity
    linarith [Real.add_one_le_exp (h ^ 2 * S.card / (m : ℝ) ^ 3)]
  have hnv : nullVar (centre q) = nullVar q := by
    rw [lev_nullVar_of_centred (f := centre q) (by rw [mlExt_centre, sub_self]), mlExt_centre_sq]
  have hpt : ∀ θ : Label m, shift (chirpMean m h) q θ ^ 2
      ≤ (Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1) * nullVar q := by
    intro θ
    have hb := chirp_block_bound m hm h ({()} : Finset Unit) (Finset.singleton_nonempty ())
      (fun _ => B) (fun a _ b _ hab => absurd (Subsingleton.elim a b) hab) (fun _ => S)
      (fun _ _ i hi => hBS i hi) (centre q) (by rw [hU]; exact depOn_centre hq)
      (fun _ _ => centre_centredIn_aux hq) θ
    simp only [Finset.prod_singleton] at hb
    rw [shift_centre_aux, hnv] at hb
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (nullVar_nonneg q), Real.sq_sqrt hk] at hsq
    exact hsq.trans_eq (mul_comm _ _)
  calc eθ (fun θ => shift (chirpMean m h) q θ ^ 2)
      ≤ eθ (fun _ : Label m => (Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1) * nullVar q) :=
        eθ_mono_aux hpt
    _ = (Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1) * nullVar q := eθ_const_aux _

theorem lev_subFrame_chirp_block (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (B : Finset (CIdx m))
    (S : Finset (Fin (m ^ 3))) (hBS : ∀ i ∈ B, i.1 ∈ S) (W : Submodule ℝ ((CIdx m → Bool) → ℝ))
    (hW : ∀ w ∈ W, InL20 B w) :
    SubFrame (chirpMean m h) W (Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) - 1) := by
  intro f hf
  obtain ⟨hdep, hmean⟩ := hW f hf
  -- `f` is centred, so its null variance is its null second moment
  have hnv : nullVar f = mlExt (fun y => f y ^ 2) 0 := lev_nullVar_of_centred hmean
  rw [← hnv]
  exact lev_shift_sq_chirp_block m hm h B S hBS hdep

end GwExponent.Algebra
