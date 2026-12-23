-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeBasic

/-!
# Fresh semantics = input semantics for trees that never re-read (package `FreshBridge`)

Source: FRESH.md, proof: "Every future adaptive probe, apart from internal repeats, sees a fresh independent
sign of the correct bias given its index, even conditional on the whole past: no earlier read used that index.
... This assertion uses the no-reread hypothesis and full support of both input laws." Here it is a lemma
(no full-support assumption is needed for the identity itself).

Statements (all for arbitrary real means `μ`, no bound needed: the identities are polynomial).
* `sum_prodLaw_ind_split`: for `G` not depending on bit `i`,
  `∑ₓ prodLaw μ x · [x i = b] · G x = (1 + μ i sgn b)/2 · ∑ₓ prodLaw μ x · G x`.
* `freshE_eq_expect` (the bridge): if `∀ x, (T.reads x).Nodup` then
  `expect (prodLaw μ) (fun x => Φ (T.path x) (T.eval x)) = T.freshE μ Φ`.
* `freshE_change` (change of measure in the fresh semantics):
  `T.freshE μ Φ = T.freshE 0 (fun p a => pathLR μ p * Φ p a)`.
* `law_eq_tLaw`: `T.law μ a = tLaw (prodLaw μ) T.eval a`.
* `expect_eval_eq_sum_law`: `expect (prodLaw μ) (g ∘ T.eval) = ∑ a, T.law μ a * g a`.
* `tLaw_eq_sum_pathLR`: `tLaw (prodLaw μ) T.eval a = ∑_{x : T.eval x = a} nullLaw x · pathLR μ (T.path x)`:
  the likelihood ratio of the output is the null conditional expectation of the *adaptive* likelihood ratio
  of the bits actually read (unread bits contribute mean 1).

Proof plan.
* `sum_prodLaw_ind_split`: write `prodLaw μ x = (1 + μ i sgn (x i))/2 * R x` with
  `R x = ∏_{j ≠ i} (1 + μ j sgn (x j))/2` (`Finset.mul_prod_erase`), `R (update x i c) = R x`. The map
  `x ↦ update x i (!x i)` is an involution (`Function.Involutive`, `Equiv.sum_comp` or `Finset.sum_involution`)
  exchanging `{x i = b}` and `{x i = !b}` and preserving `R · G`; hence `∑ₓ R G [x i = b] = ∑ₓ R G [x i = !b] =: Σ`
  and `∑ₓ prodLaw μ x G x = ((1+μ i sgn b)/2 + (1+μ i sgn !b)/2) Σ = Σ` (`sgn_not`), while the left side is
  `(1 + μ i sgn b)/2 · Σ`. Alternatively use `Equiv.piSplitAt` / `Fintype.sum_prod_type`.
* `freshE_eq_expect`: induction on `T` generalising `Φ`. Leaf: `∑ₓ prodLaw μ x = 1` (product of the
  one-coordinate sums `∑_b (1 + μ j sgn b)/2 = 1`, `Finset.prod_univ_sum` / `Fintype.prod_sum`; copy the private
  `pipeTV_prodLaw_sum` of `PipeTV.lean`). Node `i t₀ t₁`: split `1 = [x i = false] + [x i = true]`; on
  `{x i = b}` the integrand is `Φ ((i,b) :: t_b.path x) (t_b.eval x)`, which does not depend on `x i` because
  `i ∉ t_b.reads x` for all `x` (`nodup_children`, `path_update_of_not_mem`, `eval_update_of_not_mem`); apply
  `sum_prodLaw_ind_split`, then the IH for `t_b` (nodup by `nodup_children`) with `Φ' p a = Φ ((i,b) :: p) a`.
* `freshE_change`: induction on `T` generalising `Φ`; at a node `(1 + μ i sgn b)/2 = (1 + 0 * sgn b)/2 *
  (1 + μ i sgn b)` and `pathLR μ ((i,b) :: p) = (1 + μ i sgn b) * pathLR μ p` (`List.map_cons`, `List.prod_cons`);
  `congr 1` + `funext` + `ring`.
* `law_eq_tLaw`: `freshE_eq_expect` with `Φ _ b = if b = a then 1 else 0`; `tLaw` is the filtered sum
  (`Finset.sum_filter`, `mul_ite`, `mul_one`, `mul_zero`).
* `expect_eval_eq_sum_law`: `freshE_eq_expect` with `Φ _ b = g b` and the decomposition
  `g b = ∑ a, (if b = a then 1 else 0) * g a`; linearity of `freshE` in `Φ` (prove `freshE_sum`-type linearity
  inline by induction, or decompose `expect` by fibres: `Finset.sum_fiberwise` + `law_eq_tLaw`).
* `tLaw_eq_sum_pathLR`: `law_eq_tLaw`, `freshE_change`, then `freshE_eq_expect` with `μ = 0`
  (`nullLaw = prodLaw 0` by `rfl`) and `Φ p b = pathLR μ p * (if b = a then 1 else 0)`; `Finset.sum_filter`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- Null-free part of the flip symmetry: a function `H` invariant under flipping bit `i` has equal
mass on `{x i = true}` and `{x i = false}`. Proof: the involution `x ↦ update x i (!x i)` swaps the two
sets and preserves `H`. -/
private lemma sum_bit_true_eq_false (i : ι) (H : (ι → Bool) → ℝ)
    (hH : ∀ x c, H (Function.update x i c) = H x) :
    ∑ x, (if x i = true then H x else 0) = ∑ x, (if x i = false then H x else 0) := by
  have hinv : Function.Involutive (fun x : ι → Bool => Function.update x i (!x i)) := by
    intro x
    simp [Function.update_idem]
  let σ : Equiv.Perm (ι → Bool) := Function.Involutive.toPerm _ hinv
  calc ∑ x, (if x i = true then H x else 0)
      = ∑ x, (if (σ x) i = true then H (σ x) else 0) :=
        (Equiv.sum_comp σ (fun x => if x i = true then H x else 0)).symm
    _ = ∑ x, (if x i = false then H x else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp [σ, hH]

/-- Conditioning on bit `i` with the other coordinates fixed: the law of the bit `i` only enters through
its own factor `(1 + μ i sgn b)/2`, because the integrand is invariant under flipping bit `i`. -/
theorem sum_prodLaw_ind_split (μ : ι → ℝ) (i : ι) (b : Bool) (G : (ι → Bool) → ℝ)
    (hG : ∀ x c, G (Function.update x i c) = G x) :
    ∑ x, prodLaw μ x * ((if x i = b then 1 else 0) * G x) =
      (1 + μ i * sgn b) / 2 * ∑ x, prodLaw μ x * G x := by
  -- product over the coordinates other than `i`
  obtain ⟨H, hHdef⟩ : ∃ H : (ι → Bool) → ℝ,
      ∀ x, H x = (∏ j ∈ univ.erase i, (1 + μ j * sgn (x j)) / 2) * G x :=
    ⟨fun x => (∏ j ∈ univ.erase i, (1 + μ j * sgn (x j)) / 2) * G x, fun x => rfl⟩
  have hP : ∀ x, prodLaw μ x = (1 + μ i * sgn (x i)) / 2 *
      ∏ j ∈ univ.erase i, (1 + μ j * sgn (x j)) / 2 := by
    intro x
    have h := Finset.mul_prod_erase (univ : Finset ι) (fun j => (1 + μ j * sgn (x j)) / 2)
      (mem_univ i)
    unfold prodLaw
    exact h.symm
  have hRinv : ∀ x c, (∏ j ∈ univ.erase i, (1 + μ j * sgn (Function.update x i c j)) / 2) =
      ∏ j ∈ univ.erase i, (1 + μ j * sgn (x j)) / 2 := by
    intro x c
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hHinv : ∀ x c, H (Function.update x i c) = H x := by
    intro x c
    rw [hHdef, hHdef, hRinv, hG]
  -- both sides in terms of `H`
  have hL : ∑ x, prodLaw μ x * ((if x i = b then 1 else 0) * G x) =
      ∑ x, (1 + μ i * sgn b) / 2 * (if x i = b then H x else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hP x, hHdef]
    by_cases h : x i = b
    · simp only [h, ↓reduceIte, one_mul]
      ring
    · simp [h]
  have hR2 : ∑ x, prodLaw μ x * G x = ∑ x, (1 + μ i * sgn (x i)) / 2 * H x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hP x, hHdef]
    ring
  -- the pointwise split of the factor `(1 + μ i sgn (x i))/2`
  have hpt : ∀ x, (1 + μ i * sgn (x i)) / 2 * H x =
      (1 + μ i) / 2 * (if x i = true then H x else 0) +
        (1 - μ i) / 2 * (if x i = false then H x else 0) := by
    intro x
    cases x i <;> simp only [sgn, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hA : ∑ x, (1 + μ i * sgn (x i)) / 2 * H x =
      ∑ x, (if x i = true then H x else 0) := by
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← sum_bit_true_eq_false i H hHinv]
    ring
  have hb : ∑ x, (if x i = b then H x else 0) = ∑ x, (if x i = true then H x else 0) := by
    cases b
    · exact (sum_bit_true_eq_false i H hHinv).symm
    · rfl
  rw [hL, hR2, hA, ← Finset.mul_sum, hb]

/-- The product law has total mass one (copy of the private lemma of `PipeTV`). -/
private lemma prodLaw_sum_one (μ : ι → ℝ) : ∑ x, prodLaw μ x = 1 := by
  have hs : ∀ a : ℝ, ∑ s : Bool, (1 + a * sgn s) / 2 = 1 := by
    intro a
    simp [sgn]
    ring
  have h : ∑ x, prodLaw μ x = ∏ j, ∑ s : Bool, (1 + μ j * sgn s) / 2 :=
    (Fintype.prod_sum (fun j (s : Bool) => (1 + μ j * sgn s) / 2)).symm
  rw [h]
  exact Finset.prod_eq_one (fun j _ => hs (μ j))

/-- The bridge: when no index is read twice, the input-semantics expectation of a path functional is
the fresh-semantics value. Induction on the tree; at a node the two branches are separated by
`sum_prodLaw_ind_split`, since the continuation of a branch does not depend on the queried bit. -/
theorem freshE_eq_expect (μ : ι → ℝ) (T : QTree ι α) (hT : ∀ x, (T.reads x).Nodup)
    (Φ : List (ι × Bool) → α → ℝ) :
    expect (prodLaw μ) (fun x => Φ (T.path x) (T.eval x)) = T.freshE μ Φ := by
  induction T generalizing Φ with
  | leaf a =>
    simp only [QTree.path, QTree.eval, QTree.freshE, GwExponent.Streaming.expect]
    rw [← Finset.sum_mul, prodLaw_sum_one, one_mul]
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨h₀, h₁, hi₀, hi₁⟩ := nodup_children hT
    -- split the sum according to the queried bit
    have hL : ∑ x, prodLaw μ x * Φ ((QTree.node i t₀ t₁).path x) ((QTree.node i t₀ t₁).eval x) =
        ∑ x, prodLaw μ x * ((if x i = false then 1 else 0) *
            (fun x => Φ ((i, false) :: t₀.path x) (t₀.eval x)) x) +
          ∑ x, prodLaw μ x * ((if x i = true then 1 else 0) *
            (fun x => Φ ((i, true) :: t₁.path x) (t₁.eval x)) x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      cases hx : x i <;> simp [QTree.path, QTree.eval, hx]
    have hG₀ : ∀ x c, (fun x => Φ ((i, false) :: t₀.path x) (t₀.eval x)) (Function.update x i c) =
        (fun x => Φ ((i, false) :: t₀.path x) (t₀.eval x)) x := by
      intro x c
      dsimp only
      rw [path_update_of_not_mem t₀ x i c (hi₀ x), eval_update_of_not_mem t₀ x i c (hi₀ x)]
    have hG₁ : ∀ x c, (fun x => Φ ((i, true) :: t₁.path x) (t₁.eval x)) (Function.update x i c) =
        (fun x => Φ ((i, true) :: t₁.path x) (t₁.eval x)) x := by
      intro x c
      dsimp only
      rw [path_update_of_not_mem t₁ x i c (hi₁ x), eval_update_of_not_mem t₁ x i c (hi₁ x)]
    have e₀ := sum_prodLaw_ind_split μ i false (fun x => Φ ((i, false) :: t₀.path x) (t₀.eval x)) hG₀
    have e₁ := sum_prodLaw_ind_split μ i true (fun x => Φ ((i, true) :: t₁.path x) (t₁.eval x)) hG₁
    have ih₀' := ih₀ (Φ := fun p a => Φ ((i, false) :: p) a) h₀
    have ih₁' := ih₁ (Φ := fun p a => Φ ((i, true) :: p) a) h₁
    unfold GwExponent.Streaming.expect at ih₀' ih₁'
    unfold GwExponent.Streaming.expect
    rw [hL, e₀, e₁]
    simp only [QTree.freshE] at ih₀' ih₁' ⊢
    rw [ih₀', ih₁']

omit [Fintype ι] [DecidableEq ι] in
/-- Scalar linearity of the fresh semantics in the path functional. -/
private lemma freshE_smul (μ : ι → ℝ) (c : ℝ) (T : QTree ι α) (Φ : List (ι × Bool) → α → ℝ) :
    T.freshE μ (fun p a => c * Φ p a) = c * T.freshE μ Φ := by
  induction T generalizing Φ with
  | leaf a => simp [QTree.freshE]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [QTree.freshE, ih₀, ih₁]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- Likelihood ratio of a path is multiplicative along the path. -/
private lemma pathLR_cons (μ : ι → ℝ) (i : ι) (b : Bool) (p : List (ι × Bool)) :
    pathLR μ ((i, b) :: p) = (1 + μ i * sgn b) * pathLR μ p := by
  simp [pathLR]

omit [Fintype ι] [DecidableEq ι] in
/-- Reading bit `(i,b)` multiplies the fresh integrand by its likelihood-ratio factor. -/
private lemma freshE_pathLR_cons (μ : ι → ℝ) (i : ι) (b : Bool) (T : QTree ι α)
    (Φ : List (ι × Bool) → α → ℝ) :
    T.freshE (fun _ => 0) (fun p a => pathLR μ ((i, b) :: p) * Φ ((i, b) :: p) a) =
      (1 + μ i * sgn b) * T.freshE (fun _ => 0) (fun p a => pathLR μ p * Φ ((i, b) :: p) a) := by
  rw [← freshE_smul]
  congr 1
  funext p a
  rw [pathLR_cons]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem freshE_change (μ : ι → ℝ) (T : QTree ι α) (Φ : List (ι × Bool) → α → ℝ) :
    T.freshE μ Φ = T.freshE (fun _ => 0) (fun p a => pathLR μ p * Φ p a) := by
  induction T generalizing Φ with
  | leaf a => simp [QTree.freshE, pathLR]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [QTree.freshE, ih₀, ih₁]
    rw [freshE_pathLR_cons μ i false, freshE_pathLR_cons μ i true]
    simp only [zero_mul, add_zero]
    ring

theorem law_eq_tLaw [DecidableEq α] (μ : ι → ℝ) (T : QTree ι α) (hT : ∀ x, (T.reads x).Nodup)
    (a : α) : T.law μ a = tLaw (prodLaw μ) T.eval a := by
  unfold QTree.law tLaw
  rw [← freshE_eq_expect μ T hT]
  unfold GwExponent.Streaming.expect
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : T.eval x = a <;> simp [h]

theorem expect_eval_eq_sum_law [Fintype α] [DecidableEq α] (μ : ι → ℝ) (T : QTree ι α)
    (hT : ∀ x, (T.reads x).Nodup) (g : α → ℝ) :
    expect (prodLaw μ) (fun x => g (T.eval x)) = ∑ a, T.law μ a * g a := by
  simp only [law_eq_tLaw μ T hT]
  unfold GwExponent.Streaming.expect tLaw
  simp only [Finset.sum_mul]
  symm
  calc ∑ a, ∑ x ∈ univ.filter (fun x => T.eval x = a), prodLaw μ x * g a
      = ∑ a, ∑ x ∈ univ.filter (fun x => T.eval x = a), prodLaw μ x * g (T.eval x) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x hx => by
          rw [(Finset.mem_filter.mp hx).2]))
    _ = ∑ x, prodLaw μ x * g (T.eval x) :=
        Finset.sum_fiberwise univ T.eval (fun x => prodLaw μ x * g (T.eval x))

theorem tLaw_eq_sum_pathLR [DecidableEq α] (μ : ι → ℝ) (T : QTree ι α)
    (hT : ∀ x, (T.reads x).Nodup) (a : α) :
    tLaw (prodLaw μ) T.eval a =
      ∑ x ∈ univ.filter (fun x => T.eval x = a), nullLaw x * pathLR μ (T.path x) := by
  calc tLaw (prodLaw μ) T.eval a = T.law μ a := (law_eq_tLaw μ T hT a).symm
    _ = T.freshE μ (fun _ b => if b = a then 1 else 0) := rfl
    _ = T.freshE (fun _ => 0) (fun p b => pathLR μ p * (if b = a then 1 else 0)) :=
        freshE_change μ T _
    _ = GwExponent.Streaming.expect (prodLaw (fun _ => 0)) (fun x => pathLR μ (T.path x) *
          (if T.eval x = a then 1 else 0)) :=
        (freshE_eq_expect (fun _ => 0) T hT _).symm
    _ = ∑ x ∈ univ.filter (fun x => T.eval x = a), nullLaw x * pathLR μ (T.path x) := by
        unfold GwExponent.Streaming.expect
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : T.eval x = a <;> simp [h, nullLaw]

end QTree

end GwExponent.Algebra
