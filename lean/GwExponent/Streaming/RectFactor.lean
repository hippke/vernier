-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs

/-!
# Rectangle transcripts factorise the likelihood ratio

If every fibre of `H` is a product over the blocks of `blk` (`RectTranscript`), then under the null
the blocks are independent given `H = t`, and
`P_μ(H = t) = P₀(H = t) · ∏_b E₀[L_b | H = t]`, `L_b = ∏_{blk j = b}(1 + μⱼ sgn xⱼ)`.

Proof. `prodLaw μ x = nullLaw x · ∏_b L_b(x)`. The swap-closure property makes the fibre
`{H = t}` equal to the product of its block projections `A_{t,b}` (induction over the blocks,
swapping one block at a time). The null law is a product over blocks, so
`E₀[∏_b L_b ; x ∈ ∏ A_{t,b}] = ∏_b E₀[L_b ; x_b ∈ A_{t,b}]`, and `E₀[L_b | H = t] =
E₀[L_b ; x_b ∈ A_{t,b}] / P₀(x_b ∈ A_{t,b})`. Empty fibres give `0 = 0`.
-/

open Finset

namespace GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Blocks

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The coordinates of block `b`. -/
private abbrev BlkCoord (blk : ι → κ) (b : κ) := {j : ι // blk j = b}

/-- A bit vector is the family of its block restrictions; this re-indexing is a bijection. -/
private def blockEquiv (blk : ι → κ) : (∀ b : κ, BlkCoord blk b → Bool) ≃ (ι → Bool) where
  toFun y j := y (blk j) ⟨j, rfl⟩
  invFun x b j := x j.1
  left_inv y := by
    funext b j
    obtain ⟨j, hj⟩ := j
    subst hj
    rfl
  right_inv x := by
    funext j
    rfl

/-- Evaluation of `blockEquiv` at a coordinate of block `b`. -/
private lemma blockEquiv_apply (blk : ι → κ) (y : ∀ b : κ, BlkCoord blk b → Bool) {j : ι} {b : κ}
    (hj : blk j = b) : blockEquiv blk y j = y b ⟨j, hj⟩ := by
  subst hj
  rfl

/-- A product over the coordinates splits along the blocks. -/
private lemma prod_blocks {M : Type*} [CommMonoid M] (blk : ι → κ) (f : ι → M) :
    ∏ j, f j = ∏ b, ∏ j : BlkCoord blk b, f j.1 := by
  rw [← Equiv.prod_comp (Equiv.sigmaFiberEquiv blk) f, Fintype.prod_sigma]
  rfl

/-- The block masses of the fair law sum to one. -/
private lemma sum_blockMass (blk : ι → κ) (b : κ) :
    ∑ z : BlkCoord blk b → Bool, ∏ _j : BlkCoord blk b, (1 / 2 : ℝ) = 1 := by
  calc ∑ z : BlkCoord blk b → Bool, ∏ _j : BlkCoord blk b, (1 / 2 : ℝ)
      = ∏ _j : BlkCoord blk b, ∑ _c : Bool, (1 / 2 : ℝ) :=
        (Fintype.prod_sum (fun (_ : BlkCoord blk b) (_ : Bool) => (1 / 2 : ℝ))).symm
    _ = 1 := by norm_num [Fintype.sum_bool]

/-- The block coefficient `T_b(g)`: the fair mass of block `b` weighted by `g_b`, the other
blocks being set to a fixed base point. -/
private noncomputable def blockCoef (blk : ι → κ) (g : κ → (ι → Bool) → ℝ) (b : κ) : ℝ :=
  ∑ z : BlkCoord blk b → Bool, (∏ _j : BlkCoord blk b, (1 / 2 : ℝ)) *
    g b (blockEquiv blk (Function.update (fun (b' : κ) (_ : BlkCoord blk b') => false) b z))

/-- Expectation under the fair law of a product of block-local factors factorises over blocks.
A factor `g b` is block-local when it only depends on the coordinates of block `b`. -/
private lemma sum_null_prod (blk : ι → κ) (g : κ → (ι → Bool) → ℝ)
    (hg : ∀ (b : κ) (x y : ι → Bool), (∀ j, blk j = b → x j = y j) → g b x = g b y) :
    ∑ x, nullLaw x * ∏ b, g b x = ∏ b, blockCoef blk g b := by
  have hnull : ∀ y : ∀ b : κ, BlkCoord blk b → Bool,
      nullLaw (blockEquiv blk y) = ∏ b, ∏ _j : BlkCoord blk b, (1 / 2 : ℝ) := by
    intro y
    simp only [nullLaw, prodLaw, zero_mul, add_zero]
    exact prod_blocks blk (fun _ : ι => (1 / 2 : ℝ))
  have hagree : ∀ (b : κ) (y : ∀ b' : κ, BlkCoord blk b' → Bool),
      g b (blockEquiv blk y) = g b (blockEquiv blk
        (Function.update (fun (b' : κ) (_ : BlkCoord blk b') => false) b (y b))) := by
    intro b y
    refine hg b _ _ fun j hj => ?_
    rw [blockEquiv_apply blk y hj, blockEquiv_apply blk _ hj, Function.update_self]
  calc ∑ x, nullLaw x * ∏ b, g b x
      = ∑ y : (∀ b : κ, BlkCoord blk b → Bool), nullLaw (blockEquiv blk y) * ∏ b, g b (blockEquiv blk y) :=
        (Equiv.sum_comp (blockEquiv blk) (fun x => nullLaw x * ∏ b, g b x)).symm
    _ = ∑ y : (∀ b : κ, BlkCoord blk b → Bool), ∏ b, ((∏ _j : BlkCoord blk b, (1 / 2 : ℝ)) *
          g b (blockEquiv blk
            (Function.update (fun (b' : κ) (_ : BlkCoord blk b') => false) b (y b)))) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hnull y, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun b _ => by rw [hagree b y]
    _ = ∏ b, blockCoef blk g b :=
        (Fintype.prod_sum (fun b z => (∏ _j : BlkCoord blk b, (1 / 2 : ℝ)) *
          g b (blockEquiv blk
            (Function.update (fun (b' : κ) (_ : BlkCoord blk b') => false) b z)))).symm

/-- Single-block version: `E₀[g_b] = T_b(g)` for a block-local `g_b`. -/
private lemma sum_null_mul_block (blk : ι → κ) (g : κ → (ι → Bool) → ℝ)
    (hg : ∀ (b : κ) (x y : ι → Bool), (∀ j, blk j = b → x j = y j) → g b x = g b y) (b : κ) :
    ∑ x, nullLaw x * g b x = blockCoef blk g b := by
  have hg' : ∀ (b' : κ) (x y : ι → Bool), (∀ j, blk j = b' → x j = y j) →
      (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) b' x =
        (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) b' y := by
    intro b' x y hxy
    dsimp only
    split_ifs with h
    · subst h
      exact hg _ x y hxy
    · rfl
  have key : ∑ x, nullLaw x * ∏ b', (if b' = b then g b x else 1) =
      ∏ b', blockCoef blk (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) b' :=
    sum_null_prod blk (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) hg'
  have hL : ∀ x, ∏ b', (if b' = b then g b x else 1) = g b x := fun x => by simp
  have hR : ∏ b', blockCoef blk (fun (b'' : κ) (x : ι → Bool) => if b'' = b then g b x else 1) b'
      = blockCoef blk g b := by
    rw [Finset.prod_eq_single b]
    · simp [blockCoef]
    · intro b' _ hb'
      unfold blockCoef
      simp only [if_neg hb', mul_one]
      exact sum_blockMass blk b'
    · intro h
      exact absurd (Finset.mem_univ b) h
  simp only [hL] at key
  rw [hR] at key
  exact key

/-- Product form of the fair-law expectation: the blocks are independent. -/
private lemma sum_null_prod_eq (blk : ι → κ) (g : κ → (ι → Bool) → ℝ)
    (hg : ∀ (b : κ) (x y : ι → Bool), (∀ j, blk j = b → x j = y j) → g b x = g b y) :
    ∑ x, nullLaw x * ∏ b, g b x = ∏ b, ∑ x, nullLaw x * g b x := by
  rw [sum_null_prod blk g hg]
  exact Finset.prod_congr rfl fun b _ => (sum_null_mul_block blk g hg b).symm

/-- Splitting a product whose factors agree off one index. -/
private lemma prod_split_erase (f g : κ → ℝ) (b : κ) (h : ∀ k, k ≠ b → f k = g k) :
    (∏ k, f k) * g b = f b * ∏ k, g k := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ b),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ b),
    Finset.prod_congr rfl fun k hk => h k (Finset.ne_of_mem_erase hk)]
  ring

end Blocks

/-- Swap closure: if `x0` lies in the fibre and every block of `x` is attained by a fibre point,
then `x` lies in the fibre. -/
private lemma fibre_of_blocks {κ T : Type*} [Fintype κ] [DecidableEq κ] (blk : ι → κ)
    (H : (ι → Bool) → T) (hH : RectTranscript blk H) (t : T) (x0 x : ι → Bool) (hx0 : H x0 = t)
    (hb : ∀ b : κ, ∃ y, H y = t ∧ ∀ j, blk j = b → y j = x j) : H x = t := by
  have key : ∀ S : Finset κ, ∃ z, H z = t ∧ ∀ j, blk j ∈ S → z j = x j := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨x0, hx0, fun j hj => by simp at hj⟩
    | @insert b S hbS ih =>
      obtain ⟨z, hz, hzx⟩ := ih
      obtain ⟨y, hy, hyx⟩ := hb b
      refine ⟨fun j => if blk j = b then y j else z j, ?_, ?_⟩
      · rw [hH z y b (hz.trans hy.symm)]
        exact hz
      · intro j hj
        by_cases hjb : blk j = b
        · simp [hjb, hyx j hjb]
        · show (if blk j = b then y j else z j) = x j
          rw [if_neg hjb]
          refine hzx j ?_
          rcases Finset.mem_insert.1 hj with h | h
          · exact absurd h hjb
          · exact h
  obtain ⟨z, hz, hzx⟩ := key Finset.univ
  have hzx' : z = x := funext fun j => hzx j (Finset.mem_univ _)
  rw [← hzx']
  exact hz

open Classical in
/-- Indicator that the block-`b` part of `x` extends to a point of the fibre `{H = t}`. -/
private noncomputable def blkInd {κ T : Type*} (blk : ι → κ) (H : (ι → Bool) → T) (t : T) (b : κ)
    (x : ι → Bool) : ℝ :=
  if ∃ y, H y = t ∧ ∀ j, blk j = b → y j = x j then 1 else 0

private lemma blkInd_congr {κ T : Type*} (blk : ι → κ) (H : (ι → Bool) → T) (t : T) (b : κ)
    (x y : ι → Bool) (hxy : ∀ j, blk j = b → x j = y j) : blkInd blk H t b x = blkInd blk H t b y := by
  have hiff : (∃ z, H z = t ∧ ∀ j, blk j = b → z j = x j) ↔
      (∃ z, H z = t ∧ ∀ j, blk j = b → z j = y j) :=
    exists_congr fun z => and_congr_right fun _ => forall_congr' fun j =>
      imp_congr_right fun hj => by rw [hxy j hj]
  unfold blkInd
  by_cases h : ∃ z, H z = t ∧ ∀ j, blk j = b → z j = x j
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

private lemma tLaw_eq_sum {T : Type*} [DecidableEq T] (P : (ι → Bool) → ℝ) (H : (ι → Bool) → T)
    (t : T) : tLaw P H t = ∑ x, P x * (if H x = t then 1 else 0) := by
  unfold tLaw
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

private lemma numer_sum {T : Type*} [DecidableEq T] (P f : (ι → Bool) → ℝ) (H : (ι → Bool) → T)
    (t : T) : ∑ x ∈ univ.filter (fun x => H x = t), P x * f x =
      ∑ x, P x * ((if H x = t then 1 else 0) * f x) := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

private lemma nullLaw_pos (x : ι → Bool) : 0 < nullLaw x := by
  unfold nullLaw prodLaw
  exact Finset.prod_pos fun j _ => by norm_num

/-- Algebra of the final step: the ratio of products. -/
private lemma assembly {K : Type*} [Fintype K] (Zb Mb Nb : K → ℝ) (Z L : ℝ)
    (hZ : Z = ∏ b, Zb b) (hL : L = ∏ b, Mb b) (hN : ∀ b, Nb b * Zb b = Mb b * Z)
    (hZne : Z ≠ 0) : L = Z * ∏ b, (Nb b / Z) := by
  have hZb : ∀ b, Zb b ≠ 0 := fun b h =>
    hZne (by rw [hZ]; exact Finset.prod_eq_zero (Finset.mem_univ b) h)
  have h1 : ∀ b, Nb b / Z = Mb b / Zb b := fun b => by
    rw [div_eq_div_iff hZne (hZb b)]
    exact hN b
  rw [Finset.prod_congr rfl fun b _ => h1 b, Finset.prod_div_distrib, ← hZ, ← hL]
  field_simp

/-- The rectangle factorisation when the fibre `{H = t}` is non-empty. -/
private lemma rect_factor_of_witness {κ T : Type*} [Fintype κ] [DecidableEq κ] [Fintype T]
    [DecidableEq T] (blk : ι → κ) (H : (ι → Bool) → T) (hH : RectTranscript blk H) (μ : ι → ℝ)
    (t : T) (x0 : ι → Bool) (hx0 : H x0 = t) :
    tLaw (prodLaw μ) H t =
      tLaw nullLaw H t * ∏ b, condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t := by
  -- the fibre indicator is the product of the block indicators
  have hind : ∀ x : ι → Bool, (if H x = t then (1 : ℝ) else 0) = ∏ b, blkInd blk H t b x := by
    intro x
    by_cases hx : H x = t
    · rw [if_pos hx]
      refine (Finset.prod_eq_one fun b _ => ?_).symm
      have hex : ∃ y, H y = t ∧ ∀ j, blk j = b → y j = x j := ⟨x, hx, fun _ _ => rfl⟩
      unfold blkInd
      rw [if_pos hex]
    · rw [if_neg hx]
      have hb : ∃ b, ¬ ∃ y, H y = t ∧ ∀ j, blk j = b → y j = x j := by
        by_contra hcon
        push_neg at hcon
        exact hx (fibre_of_blocks blk H hH t x0 x hx0 hcon)
      obtain ⟨b, hb⟩ := hb
      refine (Finset.prod_eq_zero (Finset.mem_univ b) ?_).symm
      unfold blkInd
      rw [if_neg hb]
  -- likelihood factors are block-local
  have hLloc : ∀ (b : κ) (x y : ι → Bool), (∀ j, blk j = b → x j = y j) →
      blockLR μ (univ.filter (fun j => blk j = b)) x =
        blockLR μ (univ.filter (fun j => blk j = b)) y := by
    intro b x y hxy
    unfold blockLR
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjb : blk j = b := by simpa using hj
    rw [hxy j hjb]
  -- the null-tilted density factorises over blocks
  have hprod : ∀ x : ι → Bool, prodLaw μ x =
      nullLaw x * ∏ b, blockLR μ (univ.filter (fun j => blk j = b)) x := by
    intro x
    have h1 : ∏ b, blockLR μ (univ.filter (fun j => blk j = b)) x =
        ∏ j, (1 + μ j * sgn (x j)) := by
      rw [prod_blocks blk (fun j => 1 + μ j * sgn (x j))]
      refine Finset.prod_congr rfl fun b _ => ?_
      unfold blockLR
      exact Finset.prod_subtype _ (fun j => by simp) _
    have h2 : nullLaw x = ∏ _j : ι, (1 / 2 : ℝ) := by
      simp [nullLaw, prodLaw]
    rw [h1, h2, prodLaw, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  have hZ : ∑ x, nullLaw x * (if H x = t then (1 : ℝ) else 0) =
      ∏ b, ∑ x, nullLaw x * blkInd blk H t b x := by
    simp_rw [hind]
    exact sum_null_prod_eq blk (fun b x => blkInd blk H t b x)
      (fun b x y hxy => blkInd_congr blk H t b x y hxy)
  have hL : ∑ x, prodLaw μ x * (if H x = t then (1 : ℝ) else 0) =
      ∏ b, ∑ x, nullLaw x * (blkInd blk H t b x *
        blockLR μ (univ.filter (fun j => blk j = b)) x) := by
    have hpt : ∀ x, prodLaw μ x * (if H x = t then (1 : ℝ) else 0) =
        nullLaw x * ∏ b, (blkInd blk H t b x * blockLR μ (univ.filter (fun j => blk j = b)) x) := by
      intro x
      rw [hind x, hprod x, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl fun x _ => hpt x]
    exact sum_null_prod_eq blk
      (fun b x => blkInd blk H t b x * blockLR μ (univ.filter (fun j => blk j = b)) x)
      (fun b x y hxy => by
        rw [blkInd_congr blk H t b x y hxy, hLloc b x y hxy])
  have hN : ∀ b : κ,
      (∑ x, nullLaw x * ((if H x = t then (1 : ℝ) else 0) *
        blockLR μ (univ.filter (fun j => blk j = b)) x)) *
        (∑ x, nullLaw x * blkInd blk H t b x) =
      (∑ x, nullLaw x * (blkInd blk H t b x *
        blockLR μ (univ.filter (fun j => blk j = b)) x)) *
        (∑ x, nullLaw x * (if H x = t then (1 : ℝ) else 0)) := by
    intro b
    let g : κ → (ι → Bool) → ℝ := fun b' x =>
      (if b' = b then blockLR μ (univ.filter (fun j => blk j = b)) x else 1) * blkInd blk H t b' x
    have hg : ∀ (b' : κ) (x y : ι → Bool), (∀ j, blk j = b' → x j = y j) → g b' x = g b' y := by
      intro b' x y hxy
      have hA := blkInd_congr blk H t b' x y hxy
      simp only [g]
      split_ifs with h
      · have hB := hLloc b x y (fun j hj => hxy j (hj.trans h.symm))
        rw [hA, hB]
      · rw [hA]
    have hpt2 : ∀ x, ∏ b', g b' x = (if H x = t then (1 : ℝ) else 0) *
        blockLR μ (univ.filter (fun j => blk j = b)) x := by
      intro x
      rw [hind x]
      simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hN1 : ∑ x, nullLaw x * ((if H x = t then (1 : ℝ) else 0) *
        blockLR μ (univ.filter (fun j => blk j = b)) x) = ∏ b', ∑ x, nullLaw x * g b' x := by
      rw [← sum_null_prod_eq blk g hg]
      exact Finset.sum_congr rfl fun x _ => by rw [hpt2 x]
    have hcb : ∑ x, nullLaw x * g b x = ∑ x, nullLaw x * (blkInd blk H t b x *
        blockLR μ (univ.filter (fun j => blk j = b)) x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [g, ite_true]
      ring
    have hcb' : ∀ b' : κ, b' ≠ b → ∑ x, nullLaw x * g b' x =
        ∑ x, nullLaw x * blkInd blk H t b' x := by
      intro b' hb'
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [g, if_neg hb', one_mul]
    have hsplit := prod_split_erase (fun b' => ∑ x, nullLaw x * g b' x)
      (fun b' => ∑ x, nullLaw x * blkInd blk H t b' x) b (fun k hk => hcb' k hk)
    rw [hcb] at hsplit
    rw [hN1, hZ]
    exact hsplit
  -- non-emptiness of the fibre makes the null mass positive
  have hZeq : tLaw nullLaw H t = ∑ x, nullLaw x * (if H x = t then (1 : ℝ) else 0) :=
    tLaw_eq_sum nullLaw H t
  have hLeq : tLaw (prodLaw μ) H t = ∑ x, prodLaw μ x * (if H x = t then (1 : ℝ) else 0) :=
    tLaw_eq_sum _ H t
  have hZne : ∑ x, nullLaw x * (if H x = t then (1 : ℝ) else 0) ≠ 0 := by
    have hle : nullLaw x0 ≤ ∑ x, nullLaw x * (if H x = t then (1 : ℝ) else 0) := by
      have := Finset.single_le_sum
        (f := fun x => nullLaw x * (if H x = t then (1 : ℝ) else 0))
        (fun x _ => mul_nonneg (nullLaw_pos x).le (by split_ifs <;> norm_num))
        (Finset.mem_univ x0)
      simpa [hx0] using this
    exact (lt_of_lt_of_le (nullLaw_pos x0) hle).ne'
  have hcond : ∀ b : κ, condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t =
      (∑ x, nullLaw x * ((if H x = t then (1 : ℝ) else 0) *
        blockLR μ (univ.filter (fun j => blk j = b)) x)) /
        (∑ x, nullLaw x * (if H x = t then (1 : ℝ) else 0)) := by
    intro b
    unfold condE0
    rw [numer_sum nullLaw (blockLR μ (univ.filter (fun j => blk j = b))) H t, hZeq]
  rw [hZeq, hLeq, Finset.prod_congr rfl fun b _ => hcond b]
  exact assembly _ _ _ _ _ hZ hL hN hZne

theorem rect_factor {κ T : Type*} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (blk : ι → κ) (H : (ι → Bool) → T) (hH : RectTranscript blk H) (μ : ι → ℝ) (t : T) :
    tLaw (prodLaw μ) H t =
      tLaw nullLaw H t * ∏ b, condE0 H (blockLR μ (univ.filter (fun j => blk j = b))) t := by
  by_cases hne : ∃ x0, H x0 = t
  · obtain ⟨x0, hx0⟩ := hne
    exact rect_factor_of_witness blk H hH μ t x0 hx0
  · push_neg at hne
    have hF : univ.filter (fun x => H x = t) = ∅ := by
      ext x
      simp [hne x]
    simp [tLaw, condE0, hF]

end GwExponent.Streaming
