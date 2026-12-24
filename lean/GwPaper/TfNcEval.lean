-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfNcTrunc
import GwPaper.NvMain

/-!
# Tf package `TfNcEval` (soundness of the kernel evaluator `tfNcLo` and of the table check `tfTabOk`)

Statements: `tfNcLo` returns a lower bound of `ncPart` (scale `2^p`); a chunk accepted by `tfTabOk` satisfies
`ncCdf d (Ln/2^20) x ≤ Tn/2^64` for each entry.

Proof plan (~250 lines). (1) Enclosures: from `tfNcLo = some acc` read off `Nv.ivExp p (Nv.ivRat p (-μn) μd) = some
(pl, _)` with `pl ≥ 0`, so `pl/2^p ≤ e^{-μ}` (`GwPaper.Nv.mem_ivExp (GwPaper.Nv.mem_ivRat ..)`, `.1`), likewise
`el/2^p ≤ e^{-x/2}`. (2) Inner loop invariant (induction on `n`, generalizing `i c t`): if `t/2^p ≤ τ_i :=
e^{-x/2} (x/2)^i / i!` and `c/2^p ≤ Σ_{i'<i} τ_{i'}` then `(tfChiLoop xn xd n i c t).1 / 2^p ≤ Σ_{i'<i+n} τ_{i'}` and
`.2 / 2^p ≤ τ_{i+n}`: floor division `Nat.div_mul_le_self`-type (`(a*b/c : ℕ) ≤ a*b/c` in ℝ: `Nat.cast_div_le`),
`τ_{i+1} = τ_i (x/2)/(i+1)`. At `i = 0, n = d`: `c_0 ≤ chiSf (d-1) x` (`GwQ1.chiSf`, `GwQ1.tailPoly`, range `d`).
(3) Outer loop invariant (induction on `n` generalizing `j p c t acc`): `p/2^p ≤ poisW μ j`, `c/2^p ≤ chiSf (d-1+j) x`,
`t/2^p ≤ τ_{d+j}`, `acc/2^p ≤ Σ_{j'<j} poisW μ j' chiSf (d-1+j') x`; steps: `poisW μ (j+1) = poisW μ j · μ/(j+1)`,
`chiSf (d+j) x = chiSf (d-1+j) x + τ_{d+j}` (`tailPoly_succ` of GwQ1.Erlang), `⌊p c / S⌋/2^p ≤ (p/2^p)(c/2^p)`.
(4) `tf_tabOk_sound`: `List.all_eq_true`, unfold `tfEntryOk`; `μ = Ln/2^21 = (Ln/2^20)/2`; `tf_ncCdf_le_trunc` and (1)-(3):
`ncCdf ≤ 1 - acc/2^p ≤ Tn/2^64` from the two `decide`d inequalities (cast to ℝ, `Nat.cast_sub`).
-/

namespace GwPaper.Ct

open Real Finset

/-- The Erlang terms `τ_i = e^{-x/2} (x/2)^i / i!`. -/
private noncomputable def tfnevTau (x : ℝ) (i : ℕ) : ℝ := Real.exp (-(x / 2)) * (x / 2) ^ i / (i.factorial : ℝ)

private lemma tfnev_tau_succ (x : ℝ) (i : ℕ) :
    tfnevTau x (i + 1) = tfnevTau x i * (x / 2) / ((i : ℝ) + 1) := by
  unfold tfnevTau
  rw [Nat.factorial_succ]
  push_cast
  have h1 : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have h2 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  field_simp
  ring

private lemma tfnev_chiSf_eq (n : ℕ) (x : ℝ) :
    GwQ1.chiSf n x = ∑ i ∈ range (n + 1), tfnevTau x i := by
  unfold GwQ1.chiSf GwQ1.tailPoly tfnevTau
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

private lemma tfnev_poisW_succ (μ : ℝ) (j : ℕ) :
    GwQ1.poisW μ (j + 1) = GwQ1.poisW μ j * μ / ((j : ℝ) + 1) := by
  unfold GwQ1.poisW
  rw [Nat.factorial_succ]
  push_cast
  have h1 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  field_simp
  ring

/-- One floor-division step: `⌊t a / (b (i+1))⌋ / S ≤ (t/S) (a/b) / (i+1)`. -/
private lemma tfnev_step (t a b i : ℕ) (S : ℝ) (hS : 0 < S) (hb : 0 < b) :
    ((t * a / (b * (i + 1)) : ℕ) : ℝ) / S ≤ ((t : ℝ) / S) * ((a : ℝ) / b) / ((i : ℝ) + 1) := by
  have h := Nat.cast_div_le (α := ℝ) (m := t * a) (n := b * (i + 1))
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  calc ((t * a / (b * (i + 1)) : ℕ) : ℝ) / S ≤ (((t * a : ℕ) : ℝ) / ((b * (i + 1) : ℕ) : ℝ)) / S :=
        div_le_div_of_nonneg_right h hS.le
    _ = ((t : ℝ) / S) * ((a : ℝ) / b) / ((i : ℝ) + 1) := by
        push_cast
        field_simp

private lemma tfnev_chiLoop (xn xd : ℕ) (hxd : 0 < xd) (S : ℝ) (hS : 0 < S) :
    ∀ n i c t : ℕ, (t : ℝ) / S ≤ tfnevTau ((xn : ℝ) / xd) i →
      (c : ℝ) / S ≤ ∑ k ∈ range i, tfnevTau ((xn : ℝ) / xd) k →
      ((tfChiLoop xn xd n i c t).1 : ℝ) / S ≤ ∑ k ∈ range (i + n), tfnevTau ((xn : ℝ) / xd) k ∧
      ((tfChiLoop xn xd n i c t).2 : ℝ) / S ≤ tfnevTau ((xn : ℝ) / xd) (i + n) := by
  intro n
  induction n with
  | zero => intro i c t ht hc; exact ⟨by simpa [tfChiLoop] using hc, by simpa [tfChiLoop] using ht⟩
  | succ n ih =>
    intro i c t ht hc
    have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
    have hx : 0 ≤ (xn : ℝ) / xd := by positivity
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h2xd : 0 < 2 * xd := by omega
    have ht' : ((t * xn / (2 * xd * (i + 1)) : ℕ) : ℝ) / S ≤ tfnevTau ((xn : ℝ) / xd) (i + 1) := by
      refine (tfnev_step t xn (2 * xd) i S hS h2xd).trans ?_
      rw [tfnev_tau_succ]
      have e : ((xn : ℝ) / ((2 * xd : ℕ) : ℝ)) = (xn : ℝ) / xd / 2 := by push_cast; field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ hi.le
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    have hc' : ((c + t : ℕ) : ℝ) / S ≤ ∑ k ∈ range (i + 1), tfnevTau ((xn : ℝ) / xd) k := by
      rw [Finset.sum_range_succ]
      push_cast
      rw [add_div]
      exact add_le_add hc ht
    have := ih (i + 1) (c + t) (t * xn / (2 * xd * (i + 1))) ht' hc'
    rw [show i + (n + 1) = i + 1 + n by omega]
    simpa only [tfChiLoop] using this

private lemma tfnev_ncLoop (p d μn μd xn xd : ℕ) (hd : 1 ≤ d) (hμd : 0 < μd) (hxd : 0 < xd) :
    ∀ n j q c t acc : ℕ,
      (q : ℝ) / 2 ^ p ≤ GwQ1.poisW ((μn : ℝ) / μd) j →
      (c : ℝ) / 2 ^ p ≤ ∑ k ∈ range (d + j), tfnevTau ((xn : ℝ) / xd) k →
      (t : ℝ) / 2 ^ p ≤ tfnevTau ((xn : ℝ) / xd) (d + j) →
      (acc : ℝ) / 2 ^ p ≤ ∑ k ∈ range j, GwQ1.poisW ((μn : ℝ) / μd) k * GwQ1.chiSf (d - 1 + k) ((xn : ℝ) / xd) →
      ((tfNcLoop (2 ^ p) d μn μd xn xd n j q c t acc : ℕ) : ℝ) / 2 ^ p ≤
        ∑ k ∈ range (j + n), GwQ1.poisW ((μn : ℝ) / μd) k * GwQ1.chiSf (d - 1 + k) ((xn : ℝ) / xd) := by
  intro n
  induction n with
  | zero => intro j q c t acc _ _ _ hacc; simpa [tfNcLoop] using hacc
  | succ n ih =>
    intro j q c t acc hq hc ht hacc
    have hS : (0 : ℝ) < 2 ^ p := by positivity
    have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
    have hμd' : (0 : ℝ) < μd := by exact_mod_cast hμd
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2xd : 0 < 2 * xd := by omega
    -- new q
    have hq' : ((q * μn / (μd * (j + 1)) : ℕ) : ℝ) / 2 ^ p ≤ GwQ1.poisW ((μn : ℝ) / μd) (j + 1) := by
      refine (tfnev_step q μn μd j _ hS hμd).trans ?_
      rw [tfnev_poisW_succ]
      apply div_le_div_of_nonneg_right _ hj.le
      exact mul_le_mul_of_nonneg_right hq (by positivity)
    -- new c
    have hc' : ((c + t : ℕ) : ℝ) / 2 ^ p ≤ ∑ k ∈ range (d + (j + 1)), tfnevTau ((xn : ℝ) / xd) k := by
      rw [show d + (j + 1) = d + j + 1 by omega, Finset.sum_range_succ]
      push_cast
      rw [add_div]
      exact add_le_add hc ht
    -- new t
    have ht' : ((t * xn / (2 * xd * (d + j + 1)) : ℕ) : ℝ) / 2 ^ p ≤
        tfnevTau ((xn : ℝ) / xd) (d + (j + 1)) := by
      refine (tfnev_step t xn (2 * xd) (d + j) _ hS h2xd).trans ?_
      rw [show d + (j + 1) = d + j + 1 by omega, tfnev_tau_succ]
      have e : ((xn : ℝ) / ((2 * xd : ℕ) : ℝ)) = (xn : ℝ) / xd / 2 := by push_cast; field_simp
      rw [e]
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    -- new acc
    have hacc' : ((acc + q * c / 2 ^ p : ℕ) : ℝ) / 2 ^ p ≤
        ∑ k ∈ range (j + 1), GwQ1.poisW ((μn : ℝ) / μd) k * GwQ1.chiSf (d - 1 + k) ((xn : ℝ) / xd) := by
      rw [Finset.sum_range_succ]
      have hfl := Nat.cast_div_le (α := ℝ) (m := q * c) (n := 2 ^ p)
      have hchi : GwQ1.chiSf (d - 1 + j) ((xn : ℝ) / xd) = ∑ k ∈ range (d + j), tfnevTau ((xn : ℝ) / xd) k := by
        rw [tfnev_chiSf_eq, show d - 1 + j + 1 = d + j by omega]
      rw [hchi]
      have hprod : ((q * c / 2 ^ p : ℕ) : ℝ) / 2 ^ p ≤ ((q : ℝ) / 2 ^ p) * ((c : ℝ) / 2 ^ p) := by
        calc ((q * c / 2 ^ p : ℕ) : ℝ) / 2 ^ p ≤ (((q * c : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ)) / 2 ^ p :=
              div_le_div_of_nonneg_right hfl hS.le
          _ = ((q : ℝ) / 2 ^ p) * ((c : ℝ) / 2 ^ p) := by push_cast; field_simp
      have hm : ((q : ℝ) / 2 ^ p) * ((c : ℝ) / 2 ^ p) ≤
          GwQ1.poisW ((μn : ℝ) / μd) j * ∑ k ∈ range (d + j), tfnevTau ((xn : ℝ) / xd) k :=
        mul_le_mul hq hc (by positivity) ((by positivity : (0 : ℝ) ≤ (q : ℝ) / 2 ^ p).trans hq)
      push_cast
      rw [add_div]
      have := hprod.trans hm
      linarith
    have := ih (j + 1) _ _ _ _ hq' hc' ht' hacc'
    rw [show j + (n + 1) = j + 1 + n by omega]
    simpa only [tfNcLoop] using this

/-! ### Opening the definitions without kernel blow-up

The bodies of `tfNcLo` and `tfEntryOk` are matcher applications (reducibility hint `abbrev`) on discriminants
`Nv.ivExp p ..` resp. `tfNcLo ..` with symbolic arguments. The kernel unfolds abbreviations first, so any proof
that relates the applied constant to its body (e.g. the equation lemma used by `unfold`) makes the kernel whnf
the symbolic discriminant, which blows up. We therefore unfold the *unapplied* constant (`f = fun .. => body` is
checked by unfolding `f` against a lambda) and beta-reduce afterwards. -/

attribute [local irreducible] Nv.ivExp Nv.ivRat in
private lemma tfnev_lo_some (p d J μn μd xn xd acc : ℕ) (h : tfNcLo p d J μn μd xn xd = some acc) :
    ∃ pl pu el eu, Nv.ivExp p (Nv.ivRat p (-(μn : ℤ)) μd) = some (pl, pu) ∧
      Nv.ivExp p (Nv.ivRat p (-(xn : ℤ)) (2 * xd)) = some (el, eu) ∧ 0 ≤ pl ∧ 0 ≤ el ∧
      acc = tfNcLoop (2 ^ p) d μn μd xn xd J 0 pl.toNat (tfChiLoop xn xd d 0 0 el.toNat).1
        (tfChiLoop xn xd d 0 0 el.toNat).2 0 := by
  have e : tfNcLo = tfNcLo := rfl
  conv at e => rhs; delta tfNcLo
  rw [e] at h
  beta_reduce at h
  rcases hA : Nv.ivExp p (Nv.ivRat p (-(μn : ℤ)) μd) with _ | ⟨pl, pu⟩ <;>
    rcases hB : Nv.ivExp p (Nv.ivRat p (-(xn : ℤ)) (2 * xd)) with _ | ⟨el, eu⟩ <;>
    rw [hA, hB] at h
  · cases h
  · cases h
  · cases h
  dsimp only at h
  split_ifs at h with hneg
  push Not at hneg
  exact ⟨pl, pu, el, eu, rfl, rfl, hneg.1, hneg.2, (Option.some.inj h).symm⟩

attribute [local irreducible] tfNcLo in
private lemma tfnev_entry (p d J xn xd : ℕ) (e : ℕ × ℕ) (h : tfEntryOk p d J xn xd e = true) :
    ∃ acc, tfNcLo p d J e.1 (2 ^ 21) xn xd = some acc ∧ acc ≤ 2 ^ p ∧
      (2 ^ p - acc) * 2 ^ 64 ≤ e.2 * 2 ^ p := by
  have E : tfEntryOk = tfEntryOk := rfl
  conv at E => rhs; delta tfEntryOk
  rw [E] at h
  beta_reduce at h
  rcases h1 : tfNcLo p d J e.1 (2 ^ 21) xn xd with _ | acc <;> rw [h1] at h
  · dsimp only at h
    cases h
  · dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨acc, rfl, h⟩

theorem tf_ncLo_sound (p d J μn μd xn xd acc : ℕ) (hd : 1 ≤ d) (hμd : 0 < μd) (hxd : 0 < xd)
    (h : tfNcLo p d J μn μd xn xd = some acc) :
    (acc : ℝ) / 2 ^ p ≤ ncPart d J ((μn : ℝ) / μd) ((xn : ℝ) / xd) := by
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  obtain ⟨pl, pu, el, eu, h1, h2, hpl, hel, rfl⟩ := tfnev_lo_some p d J μn μd xn xd acc h
  have m1 := (Nv.mem_ivExp (Nv.mem_ivRat p (-(μn : ℤ)) hμd) h1).1
  have m2 := (Nv.mem_ivExp (Nv.mem_ivRat p (-(xn : ℤ)) (by omega : 0 < 2 * xd)) h2).1
  simp only at m1 m2
  have hpl' : ((pl.toNat : ℕ) : ℝ) = (pl : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpl
  have hel' : ((el.toNat : ℕ) : ℝ) = (el : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hel
  have hq0 : ((pl.toNat : ℕ) : ℝ) / 2 ^ p ≤ GwQ1.poisW ((μn : ℝ) / μd) 0 := by
    rw [hpl']
    unfold GwQ1.poisW
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    convert m1 using 2
    push_cast
    ring
  have ht0 : ((el.toNat : ℕ) : ℝ) / 2 ^ p ≤ tfnevTau ((xn : ℝ) / xd) 0 := by
    rw [hel']
    unfold tfnevTau
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    convert m2 using 2
    push_cast
    field_simp
  obtain ⟨hc1, ht1⟩ := tfnev_chiLoop xn xd hxd (2 ^ p) hS d 0 0 el.toNat ht0 (by simp)
  simp only [zero_add] at hc1 ht1
  have := tfnev_ncLoop p d μn μd xn xd hd hμd hxd J 0 pl.toNat _ _ 0 hq0
    (by simpa using hc1) (by simpa using ht1) (by simp)
  simpa [ncPart] using this

theorem tf_tabOk_sound (p d J xn xd : ℕ) (hd : 1 ≤ d) (hxd : 0 < xd) (l : List (ℕ × ℕ))
    (h : tfTabOk p d J xn xd l = true) :
    ∀ e ∈ l, ncCdf d ((e.1 : ℝ) / 2 ^ 20) ((xn : ℝ) / xd) ≤ (e.2 : ℝ) / 2 ^ 64 := by
  intro e he
  have he' : tfEntryOk p d J xn xd e = true := List.all_eq_true.1 h e he
  obtain ⟨acc, h1, hle, hineq⟩ := tfnev_entry p d J xn xd e he'
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  have hsound := tf_ncLo_sound p d J e.1 (2 ^ 21) xn xd acc hd (by positivity) hxd h1
  have htr := tf_ncCdf_le_trunc d hd ((e.1 : ℝ) / 2 ^ 20) ((xn : ℝ) / xd) (by positivity) (by positivity) J
  have hμ : ((e.1 : ℝ) / 2 ^ 20) / 2 = (e.1 : ℝ) / ((2 ^ 21 : ℕ) : ℝ) := by push_cast; ring
  rw [hμ] at htr
  have hreal : ((2 : ℝ) ^ p - acc) * 2 ^ 64 ≤ (e.2 : ℝ) * 2 ^ p := by
    have := (Nat.cast_le (α := ℝ)).2 hineq
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow] at this
    simp only [Nat.cast_ofNat] at this
    exact this
  have hfin : 1 - (acc : ℝ) / 2 ^ p ≤ (e.2 : ℝ) / 2 ^ 64 := by
    rw [one_sub_div hS.ne', div_le_div_iff₀ hS (by positivity)]
    linarith
  linarith

end GwPaper.Ct
