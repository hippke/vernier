-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXLetterTrain

/-!
# Letter-bond train lemma, uniform over the gluing of the bonds (package `SpXGlue`)

Source: SPINE2.md Lemma 2.4, last sentence: "E_t does not depend on T, on the coefficients, or on how the bonds connect
different train blocks". Block `t` has its own local bond slots `Fin (mb t)` and a local test function
`g θ t : (Fin (mb t) → ι) → (Fin (ℓ t) → ι) → ℝ`; a gluing is a family of injective maps `β t : Fin (mb t) → Fin nb`
(slot ↦ global bond) such that every global bond is used by at least two blocks. One exceptional set `E` serves all
gluings and all `T`. This is what lets SPINE2 Lemma 2.6 count only local types (no global bond pattern).

Proof plan. Re-run the proof of `letter_train` (SpXLetterTrain) with level functions defined from the local data
only: `F (t+1) θ = ∑_{a : Fin (mb (t+1)) → ι} frob (coreG (ψ t) (ψ (t+1)) (g θ (t+1) a))` (and `F 0` likewise);
`E := ⋃_t {τ t < F t θ}` (independent of the gluing). For a gluing `β`: the global test functions
`g' t asg = g θ t (asg ∘ β t)` depend on `M t = image (β t)`, and `sumOn i0 (M t) (asg ↦ X (asg ∘ β t)) =
∑_a X a` (bijection `asg|_{M t} ↔ a` through the injective `β t`: `Fintype.sum_equiv` with `Equiv.ofInjective`).
Then `fix_train` and `finner_two` exactly as in `letter_train`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- `eθ` is additive over finite sums of functions of `θ`. -/
private theorem lg_eθ_sum {β : Type*} (s : Finset β) (f : β → Θ → ℝ) :
    eθ (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, eθ (f i) := by
  unfold eθ
  rw [← Finset.sum_div]
  congr 1
  exact Finset.sum_comm

/-- Local level functions of the glued train: `nsq` of the block-`0` coefficients, and `frob` of the block-`(t+1)`
cores, both as functions of the local letters `a : Fin (mb t) → ι` of the block. -/
private noncomputable def lgLoc {s : ℕ} (ℓ mb : ℕ → ℕ) (ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ)
    (g : Θ → (t : ℕ) → (Fin (mb t) → ι) → (Fin (ℓ t) → ι) → ℝ) (θ : Θ) :
    (j : ℕ) → (Fin (mb j) → ι) → ℝ
  | 0 => fun a => nsq (fun k => wInner (ψ 0 k) (g θ 0 a))
  | t + 1 => fun a => frob (coreG (ψ t) (ψ (t + 1)) (g θ (t + 1) a))

/-- The local level functions are nonnegative. -/
private theorem lgLoc_nonneg {s : ℕ} (ℓ mb : ℕ → ℕ) (ψ : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ)
    (g : Θ → (t : ℕ) → (Fin (mb t) → ι) → (Fin (ℓ t) → ι) → ℝ) (θ : Θ) (j : ℕ) (a : Fin (mb j) → ι) :
    0 ≤ lgLoc ℓ mb ψ g θ j a := by
  cases j with
  | zero =>
    show 0 ≤ nsq _
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  | succ t =>
    show 0 ≤ frob _
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Summing over the letters of the bonds `γ` (the other bonds carrying the dummy letter `i0`) is the sum over the
local letters: the restriction `x ↦ x ∘ γ` is a bijection, with inverse the extension by `i0`. -/
private theorem lg_sumOn_comp {m nb : ℕ} (i0 : ι) (γ : Fin m → Fin nb) (hγ : Function.Injective γ)
    (W : (Fin m → ι) → ℝ) :
    sumOn i0 (univ.image γ) (fun x => W (fun a => x (γ a))) = ∑ a, W a := by
  unfold sumOn
  refine Finset.sum_nbij' (fun x => fun a => x (γ a)) (fun a => Function.extend γ a (fun _ => i0))
    ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_univ _
  · intro a _
    rw [Fintype.mem_piFinset]
    intro b
    by_cases hb : b ∈ univ.image γ
    · rw [if_pos hb]
      exact Finset.mem_univ _
    · rw [if_neg hb, Finset.mem_singleton,
        Function.extend_apply' _ _ _ (fun ⟨a', ha'⟩ => hb (Finset.mem_image.2 ⟨a', Finset.mem_univ _, ha'⟩))]
  · intro x hx
    funext b
    by_cases hb : b ∈ univ.image γ
    · obtain ⟨a', _, rfl⟩ := Finset.mem_image.1 hb
      exact hγ.extend_apply _ _ a'
    · rw [Function.extend_apply' _ _ _ (fun ⟨a', ha'⟩ => hb (Finset.mem_image.2 ⟨a', Finset.mem_univ _, ha'⟩))]
      have hxb := (Fintype.mem_piFinset.1 hx) b
      rw [if_neg hb, Finset.mem_singleton] at hxb
      exact hxb.symm
  · intro a _
    funext a'
    exact hγ.extend_apply _ _ a'
  · intro x _
    rfl

/-- A function of the bonds `γ` only is `BondDep` on the image of `γ`. -/
private theorem lg_bondDep_comp {m nb : ℕ} (γ : Fin m → Fin nb) (W : (Fin m → ι) → ℝ) :
    BondDep (univ.image γ) (fun x => W (fun a => x (γ a))) := by
  intro x x' h
  show W _ = W _
  congr 1
  funext a
  exact h (γ a) (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)

/-- On a type of cardinality `0` a sum is evaluation at any point. -/
private theorem lg_sum_of_card_zero {m : ℕ} (hm : m = 0) (X : (Fin m → ι) → ℝ) (a : Fin m → ι) :
    ∑ x, X x = X a := by
  subst hm
  haveI : IsEmpty (Fin 0) := inferInstance
  haveI : Unique (Fin 0 → ι) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 => ι)
  rw [Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

/-- Product of the factors `j = 0, …, D+1` as the block-`0` factor, the cores and the final factor. -/
private theorem lg_prod_split (f : ℕ → ℝ) (D : ℕ) :
    ∏ j ∈ range (D + 2), f j = f (D + 1) * f 0 * ∏ t ∈ range D, f (t + 1) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ']
  ring

/-- The glued Finner step: the bonds of factor `j` are the bonds of block `j` (the final factor `D+1` carries
the bonds of the final block). -/
theorem lg_key {nb D mF : ℕ} (mb : ℕ → ℕ) (β : (t : ℕ) → Fin (mb t) → Fin nb)
    (hβ : ∀ t ≤ D, Function.Injective (β t))
    (βF : Fin mF → Fin nb) (hβF : Function.Injective βF)
    (Yl : (j : ℕ) → (Fin (mb j) → ι) → ℝ) (hYl : ∀ j a, 0 ≤ Yl j a)
    (Yf : (Fin mF → ι) → ℝ) (hYf : ∀ a, 0 ≤ Yf a)
    (hcov : ∀ bd : Fin nb, 2 ≤ ((range (D + 1)).filter (fun t => bd ∈ Set.range (β t))).card +
            (if bd ∈ Set.range βF then 1 else 0)) :
    ∑ x : Fin nb → ι, ∏ j ∈ range (D + 2),
        (if j = D + 1 then Real.sqrt (Yf (fun a => x (βF a))) else Real.sqrt (Yl j (fun a => x (β j a))))
      ≤ ∏ j ∈ range (D + 2), Real.sqrt (if j = D + 1 then ∑ a, Yf a else ∑ a, Yl j a) := by
  rcases Nat.eq_zero_or_pos nb with hnb | hnb
  · -- no global bonds: every sum is a single term
    subst hnb
    refine le_of_eq ((lg_sum_of_card_zero rfl _ (fun i => i.elim0)).trans ?_)
    dsimp only
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j < D + 2 := Finset.mem_range.1 hj
    by_cases hjD : j = D + 1
    · subst hjD
      have hmF : mF = 0 := by
        have := Fintype.card_le_of_injective βF hβF
        simp only [Fintype.card_fin] at this
        omega
      rw [if_pos rfl, if_pos rfl, lg_sum_of_card_zero hmF Yf (fun a => (fun i : Fin 0 => i.elim0) (βF a))]
    · have hjD' : j ≤ D := by omega
      have hmb : mb j = 0 := by
        have := Fintype.card_le_of_injective (β j) (hβ j hjD')
        simp only [Fintype.card_fin] at this
        omega
      rw [if_neg hjD, if_neg hjD, lg_sum_of_card_zero hmb (Yl j) (fun a => (fun i : Fin 0 => i.elim0) (β j a))]
  · -- at least one global bond
    -- bonds of the factors
    have hcard : ∀ bd : Fin nb,
        ((range (D + 2)).filter (fun j => bd ∈ (if j = D + 1 then univ.image βF else univ.image (β j)))).card
          = ((range (D + 1)).filter (fun t => bd ∈ Set.range (β t))).card
            + (if bd ∈ Set.range βF then 1 else 0) := by
      intro bd
      have hr : range (D + 2) = insert (D + 1) (range (D + 1)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      have h1 : (range (D + 1)).filter (fun j => bd ∈ (if j = D + 1 then univ.image βF else univ.image (β j)))
          = (range (D + 1)).filter (fun t => bd ∈ Set.range (β t)) := by
        refine Finset.filter_congr fun j hj => ?_
        have hjD : j ≠ D + 1 := by
          have := Finset.mem_range.1 hj
          omega
        rw [if_neg hjD, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, Set.mem_range]
      have hmem : bd ∈ (if D + 1 = D + 1 then univ.image βF else univ.image (β (D + 1)))
          ↔ bd ∈ Set.range βF := by
        rw [if_pos rfl, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, Set.mem_range]
      rw [hr, Finset.filter_insert, h1]
      by_cases hb : bd ∈ Set.range βF
      · rw [if_pos (hmem.2 hb), if_pos hb, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg (fun h => hb (hmem.1 h)), if_neg hb]
        simp
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
    · -- no letters at all: the left-hand sum is empty
      haveI : IsEmpty (Fin nb → ι) := ⟨fun x => IsEmpty.false (x ⟨0, hnb⟩)⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.prod_nonneg fun j _ => by split_ifs <;> exact Real.sqrt_nonneg _
    · -- the Finner inequality with dummy letter `i0`
      have hF0 : ∀ j ∈ range (D + 2), ∀ x : Fin nb → ι,
          0 ≤ (if j = D + 1 then Real.sqrt (Yf (fun a => x (βF a))) else Real.sqrt (Yl j (fun a => x (β j a)))) := by
        intro j _ x
        split_ifs <;> exact Real.sqrt_nonneg _
      have hdep : ∀ j ∈ range (D + 2), BondDep (if j = D + 1 then univ.image βF else univ.image (β j))
          (fun x => if j = D + 1 then Real.sqrt (Yf (fun a => x (βF a))) else Real.sqrt (Yl j (fun a => x (β j a)))) := by
        intro j _
        by_cases hj : j = D + 1
        · simp only [if_pos hj]
          exact lg_bondDep_comp βF (fun a => Real.sqrt (Yf a))
        · simp only [if_neg hj]
          exact lg_bondDep_comp (β j) (fun a => Real.sqrt (Yl j a))
      have hS : ∀ j ∈ range (D + 2), sumOn i0 (if j = D + 1 then univ.image βF else univ.image (β j))
          (fun x => (if j = D + 1 then Real.sqrt (Yf (fun a => x (βF a))) else Real.sqrt (Yl j (fun a => x (β j a)))) ^ 2)
          = (if j = D + 1 then ∑ a, Yf a else ∑ a, Yl j a) := by
        intro j hj'
        have hjlt : j < D + 2 := Finset.mem_range.1 hj'
        by_cases hj : j = D + 1
        · simp only [if_pos hj]
          have hfun : (fun x : Fin nb → ι => Real.sqrt (Yf (fun a => x (βF a))) ^ 2)
              = fun x => Yf (fun a => x (βF a)) :=
            funext fun x => Real.sq_sqrt (hYf _)
          rw [hfun]
          exact lg_sumOn_comp i0 βF hβF Yf
        · simp only [if_neg hj]
          have hjD : j ≤ D := by omega
          have hfun : (fun x : Fin nb → ι => Real.sqrt (Yl j (fun a => x (β j a))) ^ 2)
              = fun x => Yl j (fun a => x (β j a)) :=
            funext fun x => Real.sq_sqrt (hYl _ _)
          rw [hfun]
          exact lg_sumOn_comp i0 (β j) (hβ j hjD) (Yl j)
      refine (finner_two i0 (range (D + 2)) (fun j => if j = D + 1 then univ.image βF else univ.image (β j))
        (fun j x => if j = D + 1 then Real.sqrt (Yf (fun a => x (βF a))) else Real.sqrt (Yl j (fun a => x (β j a))))
        hF0 hdep (fun bd => by rw [hcard bd]; exact hcov bd)).trans
        (le_of_eq (Finset.prod_congr rfl fun j hj => ?_))
      rw [hS j hj]

theorem letter_train_glue {s D b : ℕ} (ℓ : ℕ → ℕ) (mb : ℕ → ℕ) (mF : ℕ)
    (g : Θ → (t : ℕ) → (Fin (mb t) → ι) → (Fin (ℓ t) → ι) → ℝ) (gF : Θ → (Fin mF → ι) → (Fin b → ι) → ℝ)
    (K τ : ℕ → ℝ) (hK0 : ∀ t ≤ D, 0 ≤ K t) (hτ : ∀ t ≤ D, 0 < τ t)
    (hLF : ∀ t ≤ D, ∀ φ : (Fin (ℓ t) → ι) → ℝ,
      eθ (fun θ => ∑ a : Fin (mb t) → ι, wInner φ (g θ t a) ^ 2) ≤ K t * tNormSq φ)
    {HF : ℝ} (hHF0 : 0 ≤ HF)
    (hHF : ∀ θ, ∀ z : (Fin b → ι) → ℝ, ∑ a : Fin mF → ι, wInner z (gF θ a) ^ 2 ≤ HF * tNormSq z)
    (G : (t : ℕ) → Fin s → (Fin (pl ℓ t) → ι) → ℝ)
    (hG : ∀ t < D, ∀ g', ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, G (t + 1) g' (Fin.append u v) = ∑ g'', G t g'' u * R g'' v) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * ∑ t ∈ range (D + 1), s * K t / τ t ∧
      ∀ θ ∉ E, ∀ (nb : ℕ) (β : (t : ℕ) → Fin (mb t) → Fin nb) (βF : Fin mF → Fin nb),
        (∀ t ≤ D, Function.Injective (β t)) → Function.Injective βF →
        (∀ bd : Fin nb, 2 ≤ ((range (D + 1)).filter (fun t => bd ∈ Set.range (β t))).card +
            (if bd ∈ Set.range βF then 1 else 0)) →
        ∀ T : (Fin (pl ℓ D + b) → ι) → ℝ,
        (∃ Q : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ g', G D g' u * Q g' v) →
        |lamTot ℓ D b (fun t asg => g θ t (asg ∘ β t)) (fun asg => gF θ (asg ∘ βF)) T| ≤
          Real.sqrt (tNormSq T) * Real.sqrt HF * ∏ t ∈ range (D + 1), Real.sqrt (τ t) := by
  -- 1. ONZ bases `ψ t` spanning the same spaces as `G t`
  choose ψ hON hA hB using fun t => onz_exists (G t)
  -- 2. nesting: the level `t + 1` basis is represented over the level `t` basis
  have hrep : ∀ t < D, ∀ k' : Fin s, ∃ R : Fin s → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ (u : Fin (pl ℓ t) → ι) (v : Fin (ℓ (t + 1)) → ι),
        ψ (t + 1) k' (Fin.append u v) = ∑ k, ψ t k u * R k v :=
    fun t ht => rep_of_nest (a := pl ℓ t) (b := ℓ (t + 1)) (hA t) (hB (t + 1)) (hG t ht)
  -- 3. the exceptional set: Markov at every level `t ≤ D`, independent of the gluing
  refine ⟨(range (D + 1)).biUnion (fun t => univ.filter
      (fun θ => τ t < ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a)), ?_, ?_⟩
  · have hmass : ∀ t ∈ range (D + 1),
        eθ (fun θ => ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a) ≤ s * K t := by
      intro t ht
      have ht' : t ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      cases t with
      | zero =>
        have hfun : (fun θ => ∑ a : Fin (mb 0) → ι, lgLoc ℓ mb ψ g θ 0 a)
            = fun θ => ∑ k : Fin s, ∑ a : Fin (mb 0) → ι, wInner (ψ 0 k) (g θ 0 a) ^ 2 := by
          funext θ
          simp only [lgLoc, nsq]
          rw [Finset.sum_comm]
        rw [hfun, lg_eθ_sum]
        calc ∑ k : Fin s, eθ (fun θ => ∑ a : Fin (mb 0) → ι, wInner (ψ 0 k) (g θ 0 a) ^ 2)
            ≤ ∑ _k : Fin s, K 0 := Finset.sum_le_sum fun k _ =>
              (hLF 0 ht' (ψ 0 k)).trans
                (mul_le_of_le_one_right (hK0 0 ht') (tNormSq_le_one_of_onz (hON 0) k))
          _ = s * K 0 := by simp
      | succ t' =>
        have ht'' : t' + 1 ≤ D := ht'
        have hfun : (fun θ => ∑ a : Fin (mb (t' + 1)) → ι, lgLoc ℓ mb ψ g θ (t' + 1) a)
            = fun θ => ∑ k : Fin s, ∑ k' : Fin s, ∑ a : Fin (mb (t' + 1)) → ι,
                wInner (coreT (ψ t') (ψ (t' + 1)) k k') (g θ (t' + 1) a) ^ 2 := by
          funext θ
          simp only [lgLoc, frob, coreG]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
        have hE : eθ (fun θ => ∑ k : Fin s, ∑ k' : Fin s, ∑ a : Fin (mb (t' + 1)) → ι,
                wInner (coreT (ψ t') (ψ (t' + 1)) k k') (g θ (t' + 1) a) ^ 2)
            = ∑ k : Fin s, ∑ k' : Fin s, eθ (fun θ => ∑ a : Fin (mb (t' + 1)) → ι,
                wInner (coreT (ψ t') (ψ (t' + 1)) k k') (g θ (t' + 1) a) ^ 2) := by
          rw [lg_eθ_sum]
          exact Finset.sum_congr rfl fun k _ => lg_eθ_sum _ _
        rw [hfun, hE]
        calc ∑ k : Fin s, ∑ k' : Fin s, eθ (fun θ => ∑ a : Fin (mb (t' + 1)) → ι,
                wInner (coreT (ψ t') (ψ (t' + 1)) k k') (g θ (t' + 1) a) ^ 2)
            ≤ ∑ k : Fin s, ∑ k' : Fin s, K (t' + 1) * tNormSq (coreT (ψ t') (ψ (t' + 1)) k k') :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ =>
                hLF (t' + 1) ht'' _
          _ = K (t' + 1) * ∑ k : Fin s, ∑ k' : Fin s, tNormSq (coreT (ψ t') (ψ (t' + 1)) k k') := by
              simp only [Finset.mul_sum]
          _ ≤ K (t' + 1) * s :=
              mul_le_mul_of_nonneg_left (core_budget (hON t') (hON (t' + 1))) (hK0 (t' + 1) ht'')
          _ = s * K (t' + 1) := mul_comm _ _
    -- Markov and the union bound
    have hcardE : ∀ t ∈ range (D + 1),
        ((univ.filter (fun θ => τ t < ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a)).card : ℝ)
          ≤ Fintype.card Θ * (s * K t / τ t) := by
      intro t ht
      have ht' : t ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hX : ∀ θ, 0 ≤ ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a :=
        fun θ => Finset.sum_nonneg fun a _ => lgLoc_nonneg ℓ mb ψ g θ t a
      calc ((univ.filter (fun θ => τ t < ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a)).card : ℝ)
          ≤ (Fintype.card Θ : ℝ) * eθ (fun θ => ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a) / τ t :=
            markov_card (fun θ => ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a) hX (hτ t ht')
        _ ≤ (Fintype.card Θ : ℝ) * (s * K t) / τ t :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hmass t ht) (Nat.cast_nonneg _)) (hτ t ht').le
        _ = Fintype.card Θ * (s * K t / τ t) := mul_div_assoc _ _ _
    have hU := card_biUnion_le_real (range (D + 1))
      (fun t => univ.filter (fun θ => τ t < ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a))
      (fun t => (Fintype.card Θ : ℝ) * (s * K t / τ t)) hcardE
    rw [← Finset.mul_sum] at hU
    exact hU
  · intro θ hθ nb β βF hβ hβF hcov T hT
    -- off the exceptional set, every local level sum is at most `τ t`
    have hle : ∀ t ∈ range (D + 1), ∑ a : Fin (mb t) → ι, lgLoc ℓ mb ψ g θ t a ≤ τ t := by
      intro t ht
      by_contra hc
      exact hθ (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hc⟩⟩)
    -- representation of `T` over the top basis
    obtain ⟨R, hR⟩ := rep_of_gen (hA D) T hT
    -- the pointwise bound: Fix-train with the level factors
    have hasg : ∀ x : Fin nb → ι,
        |lamG ℓ D b (fun t asg => g θ t (asg ∘ β t)) (fun asg => gF θ (asg ∘ βF)) x T|
          ≤ ∏ j ∈ range (D + 2), (if j = D + 1
              then Real.sqrt (nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v))
                (gF θ (fun a => x (βF a)))))
              else Real.sqrt (lgLoc ℓ mb ψ g θ j (fun a => x (β j a)))) := by
      intro x
      have hfix := fix_train ℓ ψ (fun t _ => hON t) hrep (fun t asg => g θ t (asg ∘ β t))
        (fun asg => gF θ (asg ∘ βF)) x T ⟨R, hR⟩
      refine hfix.trans (le_of_eq ?_)
      have hmid : ∏ t ∈ range D, (if t + 1 = D + 1
              then Real.sqrt (nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v))
                (gF θ (fun a => x (βF a)))))
              else Real.sqrt (lgLoc ℓ mb ψ g θ (t + 1) (fun a => x (β (t + 1) a))))
            = ∏ t ∈ range D, Real.sqrt (frob (coreG (a := pl ℓ t) (b := ℓ (t + 1)) (ψ t) (ψ (t + 1))
                (g θ (t + 1) (fun a => x (β (t + 1) a))))) :=
        Finset.prod_congr rfl fun t ht => by
          rw [if_neg (by have := Finset.mem_range.1 ht; omega)]
          rfl
      have hL0 : lgLoc ℓ mb ψ g θ 0 (fun a => x (β 0 a))
          = nsq (fun k => wInner (ψ 0 k) (g θ 0 (fun a => x (β 0 a)))) := rfl
      rw [lg_prod_split _ D, if_pos rfl, if_neg (show (0 : ℕ) ≠ D + 1 by omega), hL0, hmid]
      simp only [Function.comp_def]
      ring
    have hsum : |lamTot ℓ D b (fun t asg => g θ t (asg ∘ β t)) (fun asg => gF θ (asg ∘ βF)) T|
        ≤ ∑ x : Fin nb → ι, ∏ j ∈ range (D + 2), (if j = D + 1
              then Real.sqrt (nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v))
                (gF θ (fun a => x (βF a)))))
              else Real.sqrt (lgLoc ℓ mb ψ g θ j (fun a => x (β j a)))) := by
      unfold lamTot
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hasg x)
    -- the Finner inequality over all bonds
    have hkey := lg_key mb β hβ βF hβF (lgLoc ℓ mb ψ g θ)
      (fun j a => lgLoc_nonneg ℓ mb ψ g θ j a)
      (fun a => nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v)) (gF θ a)))
      (fun a => by unfold nsq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hcov
    -- the final block: its local sum is bounded by `HF ‖T‖²` (Bessel over the top basis)
    have hfinal : ∑ a : Fin mF → ι, nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v)) (gF θ a))
        ≤ HF * tNormSq T := by
      have hbes : ∑ k : Fin s, tNormSq (fun v : Fin b → ι => ∑ u : Fin (pl ℓ D) → ι, ψ D k u * T (Fin.append u v))
          ≤ tNormSq T := onz_bessel_append (hON D) T
      calc ∑ a : Fin mF → ι, nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v)) (gF θ a))
          = ∑ k : Fin s, ∑ a : Fin mF → ι,
              wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v)) (gF θ a) ^ 2 := by
            unfold nsq
            exact Finset.sum_comm
        _ ≤ ∑ k : Fin s, HF * tNormSq (fun v : Fin b → ι => ∑ u : Fin (pl ℓ D) → ι, ψ D k u * T (Fin.append u v)) :=
            Finset.sum_le_sum fun k _ => hHF θ _
        _ = HF * ∑ k : Fin s, tNormSq (fun v : Fin b → ι => ∑ u : Fin (pl ℓ D) → ι, ψ D k u * T (Fin.append u v)) := by
            rw [Finset.mul_sum]
        _ ≤ HF * tNormSq T := mul_le_mul_of_nonneg_left hbes hHF0
    -- the product of the square roots
    have hprod : ∏ j ∈ range (D + 2), Real.sqrt (if j = D + 1
              then ∑ a : Fin mF → ι, nsq (fun k => wInner (fun v => ∑ u, ψ D k u * T (Fin.append u v))
                (gF θ a))
              else ∑ a : Fin (mb j) → ι, lgLoc ℓ mb ψ g θ j a)
        ≤ (∏ t ∈ range (D + 1), Real.sqrt (τ t)) * (Real.sqrt HF * Real.sqrt (tNormSq T)) := by
      rw [Finset.prod_range_succ]
      refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Finset.prod_nonneg fun t _ => Real.sqrt_nonneg _)
      · refine Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j hj => ?_)
        rw [if_neg (by have := Finset.mem_range.1 hj; omega)]
        exact Real.sqrt_le_sqrt (hle j hj)
      · rw [if_pos rfl, ← Real.sqrt_mul hHF0]
        exact Real.sqrt_le_sqrt (hfinal)
    calc |lamTot ℓ D b (fun t asg => g θ t (asg ∘ β t)) (fun asg => gF θ (asg ∘ βF)) T|
        ≤ _ := hsum
      _ ≤ _ := hkey
      _ ≤ _ := hprod
      _ = Real.sqrt (tNormSq T) * Real.sqrt HF * ∏ t ∈ range (D + 1), Real.sqrt (τ t) := by ring

end GwExponent.Algebra
