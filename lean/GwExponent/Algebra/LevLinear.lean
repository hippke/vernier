-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs

/-!
# Linearity of the null expectation and of responses; spans of centred functions

Source: LEVELSET.md Def 1.1 (`v ↦ u_v(θ)` is linear), Thm A proof (expansion in a basis).

Statements:
* `lev_mlExt_lin`: `mlExt (∑_r c_r f_r) y = ∑_r c_r mlExt f_r y`.
* `lev_shift_lin`: `u_{∑ c_r f_r}(θ) = ∑_r c_r u_{f_r}(θ)`; `lev_shift_zero`: `u_0 = 0`.
* `lev_mem_span_iff`: `f ∈ span (range v) ↔ ∃ c, f = ∑_r c_r v_r` (pointwise form).
* `lev_inL20_lin`, `lev_inL20_of_mem_span`: `L²₀(A)` is closed under linear combinations.
* `lev_normSq_lin`: for a null-orthonormal `v`, `E₀ (∑_r c_r v_r)² = ∑_r c_r²`.
* `lev_nullVar_of_centred`: `mlExt f 0 = 0 → nullVar f = E₀ f²`.

Plan. `mlExt f y = ∑ₓ prodLaw y x * f x` (`mlExt`, `expect`): `Finset.mul_sum`, `Finset.sum_comm`, `mul_left_comm`.
`shift` = difference of two `mlExt`: `lev_mlExt_lin` twice, `Finset.sum_sub_distrib`, `mul_sub`.
`lev_mem_span_iff`: `Submodule.mem_span_range_iff_exists_fun` and `funext` with `Finset.sum_apply`, `smul_eq_mul`.
`lev_inL20_lin`: `DepOn` termwise (`Finset.sum_congr`), mean by `lev_mlExt_lin`.
`lev_normSq_lin`: expand the square `(∑ c_r v_r)² = ∑_{r,s} c_r c_s v_r v_s` (`sq`, `Finset.sum_mul_sum`),
`lev_mlExt_lin` on the double sum (or `mlExt` of a sum via `Finset.sum_comm`), `NullOrthonormal` and
`Finset.sum_ite_eq`. `lev_nullVar_of_centred`: unfold `nullVar`, `mlExt`, `nullLaw` (`prodLaw (fun _ => 0)`
is `prodLaw 0` by `rfl`), `sub_zero` after `zero_pow`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The null expectation of a finite linear combination is the linear combination of the expectations:
`mlExt (∑_r c_r f_r) y = ∑_r c_r mlExt f_r y`. Expand both sides as sums over the cube and swap sums. -/
theorem lev_mlExt_lin {R : ℕ} (c : Fin R → ℝ) (f : Fin R → (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => ∑ r, c r * f r x) y = ∑ r, c r * mlExt (f r) y := by
  unfold mlExt Streaming.expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring

/-- Responses are linear: `u_{∑ c_r f_r}(θ) = ∑_r c_r u_{f_r}(θ)`. A difference of two `mlExt`, so this
is `lev_mlExt_lin` at `μ θ` and at `0`. -/
theorem lev_shift_lin (μ : Θ → ι → ℝ) {R : ℕ} (c : Fin R → ℝ) (f : Fin R → (ι → Bool) → ℝ) (θ : Θ) :
    shift μ (fun x => ∑ r, c r * f r x) θ = ∑ r, c r * shift μ (f r) θ := by
  unfold shift
  rw [lev_mlExt_lin, lev_mlExt_lin, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The response of the zero function vanishes. -/
theorem lev_shift_zero (μ : Θ → ι → ℝ) (θ : Θ) : shift μ (fun _ : ι → Bool => (0 : ℝ)) θ = 0 := by
  simp [shift, mlExt, Streaming.expect]

/-- Pointwise form of the span: `f` lies in the span of the family `v` iff it is a finite
linear combination `∑_r c_r v_r` of its members, evaluated pointwise. -/
theorem lev_mem_span_iff {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) (f : (ι → Bool) → ℝ) :
    f ∈ Submodule.span ℝ (Set.range v) ↔ ∃ c : Fin R → ℝ, f = fun x => ∑ r, c r * v r x := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    exact ⟨c, funext fun x => by rw [← hc]; simp [Finset.sum_apply, smul_eq_mul]⟩
  · rintro ⟨c, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, ?_⟩
    funext x
    simp [Finset.sum_apply, smul_eq_mul]

/-- `L²₀(A)` is closed under finite linear combinations: dependence on `A` is termwise, and the
null mean is linear (`lev_mlExt_lin`) with each mean zero. -/
theorem lev_inL20_lin {A : Finset ι} {R : ℕ} (c : Fin R → ℝ) {f : Fin R → (ι → Bool) → ℝ}
    (hf : ∀ r, InL20 A (f r)) : InL20 A (fun x => ∑ r, c r * f r x) := by
  unfold InL20 at *
  refine ⟨fun x x' hx => ?_, ?_⟩
  · exact Finset.sum_congr rfl fun r _ => by rw [(hf r).1 x x' hx]
  · rw [lev_mlExt_lin]
    exact Finset.sum_eq_zero fun r _ => by rw [(hf r).2, mul_zero]

/-- The span of a family of `L²₀(A)` functions stays in `L²₀(A)`. -/
theorem lev_inL20_of_mem_span {A : Finset ι} {R : ℕ} {v : Fin R → (ι → Bool) → ℝ}
    (hv : ∀ r, InL20 A (v r)) {f : (ι → Bool) → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range v)) :
    InL20 A f := by
  obtain ⟨c, rfl⟩ := (lev_mem_span_iff v f).1 hf
  exact lev_inL20_lin c hv

/-- For a null-orthonormal family, `E₀[v_r · h] = c_r` where `h = ∑_s c_s v_s`. The inner product
`E₀[v_r h]` is linear in `h` (`lev_mlExt_lin`) and `E₀[v_r v_s] = δ_{rs}`. -/
private lemma lev_mlExt_mul_comb {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v)
    (c : Fin R → ℝ) (r : Fin R) :
    mlExt (fun x => v r x * ∑ s, c s * v s x) 0 = c r := by
  have h : (fun x => v r x * ∑ s, c s * v s x) = fun x => ∑ s, c s * (v r x * v s x) := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∀ s, mlExt (fun x => v r x * v s x) 0 = if r = s then 1 else 0 := fun s => hv r s
  rw [h, lev_mlExt_lin]
  simp [h2, mul_ite]

/-- Null norm of a comb in an orthonormal family: `E₀ (∑_r c_r v_r)² = ∑_r c_r²`.
Write the square as `∑_r c_r (v_r · h)` with `h = ∑_s c_s v_s`; then apply `lev_mlExt_lin`
and `lev_mlExt_mul_comb`. -/
theorem lev_normSq_lin {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v) (c : Fin R → ℝ) :
    mlExt (fun x => (∑ r, c r * v r x) ^ 2) 0 = ∑ r, c r ^ 2 := by
  have hfun : (fun x => (∑ r, c r * v r x) ^ 2)
      = fun x => ∑ r, c r * (v r x * ∑ s, c s * v s x) := by
    funext x
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hfun, lev_mlExt_lin]
  exact Finset.sum_congr rfl fun r _ => by rw [lev_mlExt_mul_comb hv c r, sq]

/-- For a centred function (`E₀ f = 0`), the null variance is the null second moment:
`nullVar f = E₀ f²`. The null law is `prodLaw 0`, so `E₀ f = mlExt f 0` and `(E₀ f)² = 0`. -/
theorem lev_nullVar_of_centred {f : (ι → Bool) → ℝ} (hf : mlExt f 0 = 0) :
    nullVar f = mlExt (fun x => f x ^ 2) 0 := by
  have h0 : Streaming.expect nullLaw f = mlExt f 0 := rfl
  have h1 : Streaming.expect nullLaw (fun x => f x ^ 2) = mlExt (fun x => f x ^ 2) 0 := rfl
  unfold nullVar
  rw [h1, h0, hf]
  ring

end GwExponent.Algebra
