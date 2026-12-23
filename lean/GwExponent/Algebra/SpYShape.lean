-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYLocal
import GwExponent.Algebra.SpYGlue
import GwExponent.Algebra.SpYLocData
import GwExponent.Algebra.SpYFactor
import GwExponent.Algebra.SpYShGen

/-!
# The bridge for one local type on a prefix chain (package `SpYShape`)

Source: SPINE2.md Lemma 2.4 (statement and proof) for the weighted chain term `T = T^w_c` of a circuit on the
initial-segment chain `c = prefChain D ℓ D'` (train blocks `[pl ℓ t - ℓ t, pl ℓ t)`, `t ≤ D'`, each of weight `≥ 8`;
context `[pl ℓ D', D)`), and a reference configuration `P0`. One exceptional set `E`, mass `≤ |Θ| (D'+1) s C0 / τ`,
chosen before the pattern: off `E`, for EVERY well-formed `P` with the same local restrictions as `P0` (any gluing of
the bond pieces): `|Λ_P(T)(μ_θ)| ≤ ‖C_{P,c} T‖ h^{w(univ)} τ^{(D'+1)/2}`.
Labels generic: `∑ μ² ≤ h²`, frame `C0 h^{2k}` at every length `k ≥ 8` (for the chirp: `chirp_frame_uncond`).

Proof plan. `subst hD` (positions `Fin (pl ℓ D' + b)`; `extW i0` on `Fin (pl ℓ D' + b)` is the identity:
`tEval_extW`-type lemma, or directly `extW i0 a c = a c`). Fix `kd = kdN P0 wt c`, `rp = rpN P0 c`.
1. Generators: `G := shGen C wt ℓ i0 (traceSets P0 c)` (SpYDefs); nesting `shGen_nest` (SpYShGen; the sets
   `iseg (pl ℓ t)` have `≥ 8 ≥ 2` rows: block weights `≥ 8`, `wt ≤ 1`; trace sets are pairwise disjoint blocks of
   `P0`, each inside one train block by `IsTrace`).
2. `letter_train_pos` (SpYGlue) with `g θ t a := blockG (μ θ) i0 (pl ℓ t - ℓ t) kd rp (natF wt) a`, final
   `gF θ a := blockG (μ θ) i0 (pl ℓ D') kd rp (natF wt) a`, `U t`, `UF` = `usedSlots`, `K t = C0 h^{2 k_t}`,
   `τ t = τ h^{2 k_t}` with `k_t = ∑_p natF wt (pl ℓ t - ℓ t + p)`, `HF = h^{2 k_F}`: `hdep` = `blockG_bondDep`;
   `hLF` = `block_letter_frame` with `hF k_t` (`k_t = w(X_t) ≥ 8` by `blk_wsum`, `blk_mem_tail`, `hblk`) and
   `local_hin`; `hHF` = `block_final_bound` with `local_hinF`. Mass: `s K_t / τ_t = s C0 / τ`, `D' + 1` terms.
3. Off `E`, for `P` with `PatWF P wt`, `SameLocal P P0 c`: `patLam_factor` (SpYFactor) for `P`, then rewrite its local
   data by `sameLocal_data` (equal to `kd`, `rp`), `β := bondId P` (`bondId_injOn`, `bondId_injOn_fin`, `bond_cover`
   for `P`), `T' = contrPC i0 P c T = contrList i0 (traceSets P c) T` (`contrPC_eq`); the trace lists of `P` and `P0`
   are permutations of each other (same trace pieces by `SameLocal`; `List.perm_of_nodup_nodup_toFinset_eq`), so
   `contrList_perm` and `shGen_rep` give the representation of `T'` over `G D'`.
4. `√HF ∏_t √(τ h^{2 k_t}) = h^{k_F + ∑ k_t} √τ^{D'+1}` (as `shp_prod_sqrt` in SpineShape) and `wsum_blocks`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-! Local copy of the kind-range versions of the SpYLocal block bounds (identical proofs to
`SpYLocal.block_letter_frame_of_kd` / `SpYLocal.block_final_bound_of_kd`), kept here so that this file
does not depend on those helper lemmas being present in the built SpYLocal module. -/
namespace SpYShapeLoc

/-- The constraint part of `blockG`. -/
def Cnd (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp : ℕ → ℕ) (a : Fin nD → ι) (u : Fin ℓ → ι) : Prop :=
  (∀ p : Fin ℓ, kd (o + p) = 0 → u p = i0) ∧ (∀ p : Fin ℓ, kd (o + p) = 2 → u p = aN i0 a (rp (o + p))) ∧
      (∀ p q : Fin ℓ, kd (o + p) = 1 → rp (o + p) = rp (o + q) → u p = u q)

scoped instance (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp : ℕ → ℕ) (a : Fin nD → ι) (u : Fin ℓ → ι) :
    Decidable (Cnd i0 o kd rp a u) := by unfold Cnd; infer_instance

/-- `blockG` as constraint indicator times the weighted product. -/
lemma blockG_eq (μ : ι → ℝ) (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp wt : ℕ → ℕ) (a : Fin nD → ι)
    (u : Fin ℓ → ι) :
    blockG μ i0 o kd rp wt a u = if Cnd i0 o kd rp a u then ∏ p, μ (u p) ^ wt (o + p) else 0 := by
  by_cases h : Cnd i0 o kd rp a u
  · rw [if_pos h]; unfold blockG; exact if_pos h
  · rw [if_neg h]; unfold blockG; exact if_neg h

/-- Enumeration of the weighted positions of a block by `Fin k`, `k = ∑ wt`. -/
lemma exists_enum (o ℓ : ℕ) (wt : ℕ → ℕ) (hw : ∀ p : Fin ℓ, wt (o + p) ≤ 1) :
    ∃ e : Fin (∑ p : Fin ℓ, wt (o + p)) → Fin ℓ, (∀ p : Fin ℓ, wt (o + p) = 1 → ∃ t, e t = p) ∧
      ∀ g : Fin ℓ → ℝ, ∏ p, g p ^ wt (o + p) = ∏ t, g (e t) := by
  classical
  have hcard : Fintype.card {p : Fin ℓ // wt (o + p) = 1} = ∑ p : Fin ℓ, wt (o + p) := by
    rw [Fintype.card_subtype]
    have : ∀ p : Fin ℓ, wt (o + p) = if wt (o + p) = 1 then 1 else 0 := by
      intro p; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw p) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun p _ => this p), Finset.sum_boole]
    simp
  let σ := Fintype.equivFinOfCardEq hcard
  refine ⟨fun t => (σ.symm t).1, fun p hp => ⟨σ ⟨p, hp⟩, by simp⟩, fun g => ?_⟩
  have h1 : ∀ p : Fin ℓ, g p ^ wt (o + p) = if wt (o + p) = 1 then g p else 1 := by
    intro p; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw p) with h | h <;> simp [h]
  rw [Finset.prod_congr rfl (fun p _ => h1 p), Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_subtype (univ.filter fun p : Fin ℓ => wt (o + p) = 1)
      (p := fun p : Fin ℓ => wt (o + p) = 1) (by simp)]
  exact (Equiv.prod_comp σ.symm (fun w => g w.1)).symm


/-- Uniqueness of the block word: given the slot letters and the letters at the weighted positions,
at most one word satisfies the constraints. -/
lemma cnd_unique (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    {k : ℕ} (e : Fin k → Fin ℓ) (he : ∀ p : Fin ℓ, wt (o + p) = 1 → ∃ t, e t = p)
    {a : Fin nD → ι} {u u' : Fin ℓ → ι} (hu : Cnd i0 o kd rp a u) (hu' : Cnd i0 o kd rp a u')
    (hx : ∀ t, u (e t) = u' (e t)) : u = u' := by
  obtain ⟨h0, h2, h1⟩ := hu
  obtain ⟨h0', h2', h1'⟩ := hu'
  funext p
  rcases hkd p with hp | hp | hp
  · rw [h0 p hp, h0' p hp]
  · obtain ⟨q, hq1, hqr, hqw⟩ := hin p hp
    obtain ⟨t, rfl⟩ := he q hqw
    rw [h1 p (e t) hp hqr.symm, h1' p (e t) hp hqr.symm, hx t]
  · rw [h2 p hp, h2' p hp]

/-- Uniqueness of the slot assignment: an assignment fixed to `i0` off the used slots is determined by any
word satisfying its constraints. -/
lemma slot_unique (i0 : ι) (o ℓ nD : ℕ) (kd rp : ℕ → ℕ) {a a' : Fin nD → ι} {u : Fin ℓ → ι}
    (ha : a ∈ Fintype.piFinset (fun b : Fin nD => if b ∈ usedSlots nD o ℓ kd rp then (univ : Finset ι) else {i0}))
    (ha' : a' ∈ Fintype.piFinset
      (fun b : Fin nD => if b ∈ usedSlots nD o ℓ kd rp then (univ : Finset ι) else {i0}))
    (hu : Cnd i0 o kd rp a u) (hu' : Cnd i0 o kd rp a' u) : a = a' := by
  funext b
  by_cases hb : b ∈ usedSlots nD o ℓ kd rp
  · obtain ⟨p, hp, hpb⟩ := (mem_filter.mp hb).2
    have e1 := hu.2.1 p hp
    have e2 := hu'.2.1 p hp
    simp only [aN, hpb, b.isLt, dite_true] at e1 e2
    exact e1.symm.trans e2
  · have h1 := Fintype.mem_piFinset.mp ha b
    have h2 := Fintype.mem_piFinset.mp ha' b
    simp only [hb, if_false, mem_singleton] at h1 h2
    rw [h1, h2]

/-- A sum over a set with at most one element squares termwise. -/
lemma sq_sum_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℝ)
    (h : ∀ u v, P u → P v → u = v) :
    (∑ u, if P u then f u else 0) ^ 2 = ∑ u, if P u then f u ^ 2 else 0 := by
  by_cases hex : ∃ u0, P u0
  · obtain ⟨u0, hu0⟩ := hex
    have key : ∀ g : α → ℝ, (∑ u, if P u then g u else 0) = g u0 := by
      intro g
      rw [Finset.sum_eq_single u0 (fun v _ hv => if_neg fun hP => hv (h v u0 hP hu0))
        (fun h' => absurd (mem_univ u0) h'), if_pos hu0]
    rw [key f, key (fun u => f u ^ 2)]
  · simp only [not_exists] at hex
    simp [hex]

/-- Coefficients of `⟨φ, blockG · a⟩` as a polynomial in the letters at the weighted positions. -/
noncomputable def coef (i0 : ι) (o : ℕ) {ℓ nD k : ℕ} (kd rp : ℕ → ℕ) (e : Fin k → Fin ℓ)
    (φ : (Fin ℓ → ι) → ℝ) (a : Fin nD → ι) (x : Fin k → ι) : ℝ :=
  ∑ u, if Cnd i0 o kd rp a u ∧ (fun t => u (e t)) = x then φ u else 0

/-- Expansion of `⟨φ, blockG f a⟩` in the monomials `∏_t f (x t)`. -/
lemma wInner_expand (f : ι → ℝ) (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ) {k : ℕ} (e : Fin k → Fin ℓ)
    (hprod : ∀ g : Fin ℓ → ℝ, ∏ p, g p ^ wt (o + p) = ∏ t, g (e t))
    (φ : (Fin ℓ → ι) → ℝ) (a : Fin nD → ι) :
    wInner φ (blockG f i0 o kd rp wt a) = ∑ x, coef i0 o kd rp e φ a x * ∏ t, f (x t) := by
  unfold wInner coef
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [blockG_eq, hprod (fun p => f (u p))]
  by_cases hc : Cnd i0 o kd rp a u
  · simp [hc]
  · simp [hc]

/-- Step 2 of the plan: the coefficient energies over all slot assignments are bounded by `‖φ‖²`. -/
lemma coef_energy (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    {k : ℕ} (e : Fin k → Fin ℓ) (he : ∀ p : Fin ℓ, wt (o + p) = 1 → ∃ t, e t = p)
    (φ : (Fin ℓ → ι) → ℝ) :
    sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => ∑ x, coef i0 o kd rp e φ a x ^ 2) ≤ tNormSq φ := by
  unfold sumOn tNormSq coef
  -- square of each coefficient = sum of squares (one word per `(a, x)`)
  have hsq : ∀ (a : Fin nD → ι) (x : Fin k → ι),
      (∑ u, if Cnd i0 o kd rp a u ∧ (fun t => u (e t)) = x then φ u else 0) ^ 2 =
        ∑ u, if Cnd i0 o kd rp a u ∧ (fun t => u (e t)) = x then φ u ^ 2 else 0 := by
    intro a x
    refine sq_sum_ite _ _ fun u v hu hv => ?_
    refine cnd_unique i0 o ℓ nD kd rp wt hin hkd e he hu.1 hv.1 fun t => ?_
    exact (congrFun hu.2 t).trans (congrFun hv.2 t).symm
  simp_rw [hsq]
  -- summing over `x` removes the second constraint
  have hx : ∀ a : Fin nD → ι,
      (∑ x : Fin k → ι, ∑ u, if Cnd i0 o kd rp a u ∧ (fun t => u (e t)) = x then φ u ^ 2 else 0) =
        ∑ u, if Cnd i0 o kd rp a u then φ u ^ 2 else 0 := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hc : Cnd i0 o kd rp a u
    · simp [hc]
    · simp [hc]
  simp_rw [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_filter]
  -- at most one slot assignment fits the word `u`
  have hcard : ((Fintype.piFinset (fun b : Fin nD =>
      if b ∈ usedSlots nD o ℓ kd rp then (univ : Finset ι) else {i0})).filter
        (fun a => Cnd i0 o kd rp a u)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha a' ha' => ?_
    rw [mem_filter] at ha ha'
    exact slot_unique i0 o ℓ nD kd rp ha.1 ha'.1 ha.2 ha'.2
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (_ : ℝ) * φ u ^ 2 ≤ 1 * φ u ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = φ u ^ 2 := one_mul _


/-- `block_letter_frame` with the kind-range hypothesis `hkd` (the frozen statement lacks it and is false
without it: a position of kind `∉ {0,1,2}` with weight `0` is unconstrained and summed). -/
theorem block_letter_frame_of_kd (μ : Θ → ι → ℝ) (i0 : ι) (o ℓ nD : ℕ) (kd rp wt : ℕ → ℕ)
    (hw : ∀ p : Fin ℓ, wt (o + p) ≤ 1)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    {K : ℝ} (hF : FrameBound μ (∑ p : Fin ℓ, wt (o + p)) K) (φ : (Fin ℓ → ι) → ℝ) :
    eθ (fun θ => sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2)) ≤ K * tNormSq φ := by
  obtain ⟨e, he, hprod⟩ := exists_enum o ℓ wt hw
  -- the frame constant is nonnegative (test with a unit coefficient)
  have hK : 0 ≤ K := by
    have h := hF (fun w => if w = fun _ => i0 then 1 else 0)
    have hlhs : 0 ≤ eθ (fun θ => (∑ w : Fin (∑ p : Fin ℓ, wt (o + p)) → ι,
        (if w = fun _ => i0 then (1 : ℝ) else 0) * ∏ t, μ θ (w t)) ^ 2) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have hrhs : (∑ w : Fin (∑ p : Fin ℓ, wt (o + p)) → ι,
        (if w = fun _ => i0 then (1 : ℝ) else 0) ^ 2) = 1 := by
      simp
    rw [hrhs, mul_one] at h
    exact hlhs.trans h
  -- frame bound for each slot assignment
  have hstep : ∀ a : Fin nD → ι, eθ (fun θ => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2) ≤
      K * ∑ x, coef i0 o kd rp e φ a x ^ 2 := by
    intro a
    simp_rw [wInner_expand _ i0 o ℓ nD kd rp wt e hprod φ a]
    exact hF (coef i0 o kd rp e φ a)
  -- exchange `eθ` with the sum over slot assignments
  have hswap : eθ (fun θ => sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2)) =
      sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => eθ (fun θ => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2)) := by
    unfold eθ sumOn
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hswap]
  calc sumOn i0 (usedSlots nD o ℓ kd rp)
        (fun a => eθ (fun θ => wInner φ (blockG (μ θ) i0 o kd rp wt a) ^ 2))
      ≤ sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => K * ∑ x, coef i0 o kd rp e φ a x ^ 2) :=
        Finset.sum_le_sum fun a _ => hstep a
    _ = K * sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => ∑ x, coef i0 o kd rp e φ a x ^ 2) := by
        unfold sumOn; rw [Finset.mul_sum]
    _ ≤ K * tNormSq φ :=
        mul_le_mul_of_nonneg_left (coef_energy i0 o ℓ nD kd rp wt hin hkd e he φ) hK

/-- `block_final_bound` with the kind-range hypothesis `hkd`. -/
theorem block_final_bound_of_kd (y : ι → ℝ) {h : ℝ} (hy : ∑ i, y i ^ 2 ≤ h ^ 2) (i0 : ι) (o ℓ nD : ℕ)
    (kd rp wt : ℕ → ℕ) (hw : ∀ p : Fin ℓ, wt (o + p) ≤ 1)
    (hin : ∀ p : Fin ℓ, kd (o + p) = 1 →
      ∃ q : Fin ℓ, kd (o + q) = 1 ∧ rp (o + q) = rp (o + p) ∧ wt (o + q) = 1)
    (hkd : ∀ p : Fin ℓ, kd (o + p) = 0 ∨ kd (o + p) = 1 ∨ kd (o + p) = 2)
    (z : (Fin ℓ → ι) → ℝ) :
    sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => wInner z (blockG y i0 o kd rp wt a) ^ 2) ≤
      h ^ (2 * ∑ p : Fin ℓ, wt (o + p)) * tNormSq z := by
  obtain ⟨e, he, hprod⟩ := exists_enum o ℓ wt hw
  generalize hk : (∑ p : Fin ℓ, wt (o + p)) = k at e he hprod ⊢
  -- total mass of the monomials
  have hmono : (∑ x : Fin k → ι, (∏ t, y (x t)) ^ 2) ≤ h ^ (2 * k) := by
    have : (∑ x : Fin k → ι, (∏ t, y (x t)) ^ 2) = (∑ i, y i ^ 2) ^ k := by
      simp_rw [← Finset.prod_pow]
      rw [← Fintype.prod_sum (fun (_ : Fin k) i => y i ^ 2)]
      simp
    rw [this, pow_mul]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hy k
  have hH : 0 ≤ h ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg h) k
  -- Cauchy-Schwarz for each slot assignment
  have hstep : ∀ a : Fin nD → ι, wInner z (blockG y i0 o kd rp wt a) ^ 2 ≤
      h ^ (2 * k) * ∑ x, coef i0 o kd rp e z a x ^ 2 := by
    intro a
    rw [wInner_expand _ i0 o ℓ nD kd rp wt e hprod z a]
    calc _ ≤ (∑ x, coef i0 o kd rp e z a x ^ 2) * ∑ x : Fin k → ι, (∏ t, y (x t)) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ x, coef i0 o kd rp e z a x ^ 2) * h ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hmono (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := mul_comm _ _
  calc sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => wInner z (blockG y i0 o kd rp wt a) ^ 2)
      ≤ sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => h ^ (2 * k) * ∑ x, coef i0 o kd rp e z a x ^ 2) :=
        Finset.sum_le_sum fun a _ => hstep a
    _ = h ^ (2 * k) * sumOn i0 (usedSlots nD o ℓ kd rp) (fun a => ∑ x, coef i0 o kd rp e z a x ^ 2) := by
        unfold sumOn; rw [Finset.mul_sum]
    _ ≤ h ^ (2 * k) * tNormSq z :=
        mul_le_mul_of_nonneg_left (coef_energy i0 o ℓ nD kd rp wt hin hkd e he z) hH

end SpYShapeLoc

/-- `extW` on a word of full length is the identity. -/
private theorem spy_extW_self {ι : Type*} (i0 : ι) {n : ℕ} (a : Fin n → ι) : extW (j := n) i0 a = a := by
  funext c
  simp [extW, c.isLt]

/-- Kind data of a configuration is always one of `0, 1, 2` (kind `0` beyond the end). -/
private theorem spy_kind_cases {D : ℕ} (P : List (Finset (Fin D) × ℕ)) (wt : Fin D → ℕ)
    (c : List (Finset (Fin D))) (k : ℕ) :
    kdN P wt c k = 0 ∨ kdN P wt c k = 1 ∨ kdN P wt c k = 2 := by
  simp only [kdN, natF, kindP]
  split_ifs <;> simp

/-- The extended weight is at most `1`. -/
private theorem spy_natF_le_one {D : ℕ} (wt : Fin D → ℕ) (hwt : ∀ a, wt a ≤ 1) (k : ℕ) : natF wt k ≤ 1 := by
  unfold natF
  split_ifs
  · exact hwt _
  · exact zero_le_one

/-- A weight sum with `wt ≤ 1` is at most the cardinality. -/
private theorem spy_wsum_le_card {D : ℕ} {wt : Fin D → ℕ} (hwt : ∀ a, wt a ≤ 1) (S : Finset (Fin D)) :
    wsum wt S ≤ S.card := by
  unfold wsum
  calc ∑ a ∈ S, wt a ≤ ∑ _a ∈ S, 1 := Finset.sum_le_sum fun a _ => hwt a
    _ = S.card := by simp

/-- `√(h^(2k)) = h^k` for `h ≥ 0`. -/
private theorem spy_sqrt_pow {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : Real.sqrt (h ^ (2 * k)) = h ^ k := by
  rw [pow_mul', Real.sqrt_sq (pow_nonneg hh k)]

/-- The block sets of a well-formed pattern are pairwise disjoint and distinct (they are nonempty). -/
private theorem spy_nodup_blocks {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt) :
    (P.map Prod.fst).Nodup := by
  show List.Pairwise (fun a b => a ≠ b) _
  refine hP.2.1.imp_of_mem (fun {a b} ha _ hab hEq => ?_)
  subst hEq
  obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 ha
  exact (hP.1 Be hBe).ne_empty ((Finset.disjoint_self_iff_empty _).1 hab)

/-- The trace list of a pattern has no repetitions. -/
private theorem spy_traceSets_nodup {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    (c : List (Finset (Fin D))) : (traceSets P c).Nodup :=
  List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) (spy_nodup_blocks hP)

/-- The trace sets of a pattern are pairwise disjoint. -/
private theorem spy_traceSets_pairwise {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    (c : List (Finset (Fin D))) : (traceSets P c).Pairwise Disjoint :=
  List.Pairwise.sublist (List.Sublist.map Prod.fst List.filter_sublist) hP.2.1

/-- Membership in the trace list: a block of weight `0` inside one train block. -/
private theorem spy_mem_traceSets {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    (c : List (Finset (Fin D))) (x : Finset (Fin D)) :
    x ∈ traceSets P c ↔ x ∈ P.map Prod.fst ∧ wsum wt x = 0 ∧ ∃ X ∈ cblk univ c, x ⊆ X := by
  classical
  unfold traceSets
  constructor
  · intro hx
    obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_filter] at hBe
    obtain ⟨hBe, hT⟩ := hBe
    obtain ⟨h0, X, hX, hsub⟩ := of_decide_eq_true hT
    exact ⟨List.mem_map_of_mem hBe, (hP.2.2.2.2 Be hBe).trans h0, X, hX, hsub⟩
  · rintro ⟨hm, hw0, X, hX, hsub⟩
    obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hm
    exact List.mem_map.2 ⟨Be, List.mem_filter.2 ⟨hBe, decide_eq_true
      ⟨(hP.2.2.2.2 Be hBe).symm.trans hw0, X, hX, hsub⟩⟩, rfl⟩

/-- A block of `P` inside a train block `X` (with `P` and `P0` having the same local pieces on `X`) is a block of `P0`. -/
private theorem spy_block_of_sameLocal {D : ℕ} {P P0 : List (Finset (Fin D) × ℕ)} {c : List (Finset (Fin D))}
    (hne : ∀ Be ∈ P, Be.1.Nonempty) (hS : SameLocal P P0 c) {x : Finset (Fin D)}
    (hxP : x ∈ P.map Prod.fst) {X : Finset (Fin D)} (hX : X ∈ cblk univ c) (hxX : x ⊆ X) :
    x ∈ P0.map Prod.fst := by
  obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hxP
  have hne' : (Be.1 ∩ X).Nonempty := by
    rw [Finset.inter_eq_left.2 hxX]
    exact hne Be hBe
  have hmem : (Be.1 ∩ X, true) ∈ locPart P X := by
    unfold locPart
    refine Finset.mem_image.2 ⟨Be.1, ?_, ?_⟩
    · rw [List.mem_toFinset, List.mem_filter]
      exact ⟨List.mem_map.2 ⟨Be, hBe, rfl⟩, decide_eq_true hne'⟩
    · simp [decide_eq_true hxX]
  rw [hS X hX] at hmem
  unfold locPart at hmem
  obtain ⟨B0, hB0, hpair⟩ := Finset.mem_image.1 hmem
  rw [List.mem_toFinset, List.mem_filter] at hB0
  simp only [Prod.mk.injEq, decide_eq_true_eq] at hpair
  obtain ⟨hint, hsub⟩ := hpair
  have hB0eq : B0 = Be.1 := by
    rw [← Finset.inter_eq_left.2 hsub, hint, Finset.inter_eq_left.2 hxX]
  rw [← hB0eq]
  exact hB0.1

/-- The trace lists of two patterns with the same local restrictions are permutations of each other. -/
private theorem spy_traceSets_perm {D : ℕ} {P P0 : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ}
    (hP : PatWF P wt) (hP0 : PatWF P0 wt) {c : List (Finset (Fin D))} (hS : SameLocal P P0 c) :
    (traceSets P c).Perm (traceSets P0 c) := by
  rw [List.perm_ext_iff_of_nodup (spy_traceSets_nodup hP c) (spy_traceSets_nodup hP0 c)]
  intro x
  rw [spy_mem_traceSets hP, spy_mem_traceSets hP0]
  constructor
  · rintro ⟨hm, hw, X, hX, hsub⟩
    exact ⟨spy_block_of_sameLocal hP.1 hS hm hX hsub, hw, X, hX, hsub⟩
  · rintro ⟨hm, hw, X, hX, hsub⟩
    exact ⟨spy_block_of_sameLocal hP0.1 (fun X' hX' => (hS X' hX').symm) hm hX hsub, hw, X, hX, hsub⟩

theorem shape_bridge (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ k, 8 ≤ k → FrameBound μ k (C0 * h ^ (2 * k))) (hτ : 0 < τ) (i0 : ι)
    (C : Circuit ι) {D : ℕ} (wt : Fin D → ℕ) (ℓ : ℕ → ℕ) {D' b : ℕ} (hD : pl ℓ D' + b = D)
    (hblk : ∀ X ∈ (cblk univ (prefChain D ℓ D')).tail, 8 ≤ wsum wt X)
    (P0 : List (Finset (Fin D) × ℕ)) (hP0 : PatWF P0 wt) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * ((D' + 1) * C.size * C0 / τ) ∧
      ∀ θ ∉ E, ∀ P : List (Finset (Fin D) × ℕ), PatWF P wt → SameLocal P P0 (prefChain D ℓ D') →
        |patLam P (chainTermW wt C (prefChain D ℓ D')) (μ θ)| ≤
          tNorm (contrPC i0 P (prefChain D ℓ D') (chainTermW wt C (prefChain D ℓ D'))) *
            h ^ wsum wt univ * Real.sqrt τ ^ (D' + 1) := by
  subst hD
  have hwt : ∀ a, wt a ≤ 1 := hP0.2.2.2.1
  -- local data of the reference pattern
  set kd0 := kdN P0 wt (prefChain (pl ℓ D' + b) ℓ D') with hkd0
  set rp0 := rpN P0 (prefChain (pl ℓ D' + b) ℓ D') with hrp0
  -- block sizes
  set kt : ℕ → ℕ := fun t => ∑ p : Fin (ℓ t), natF wt (pl ℓ t - ℓ t + p) with hkt
  set kF : ℕ := ∑ p : Fin b, natF wt (pl ℓ D' + p) with hkF
  have hsub8 : ∀ t ≤ D', 8 ≤ kt t := fun t ht => by
    show 8 ≤ ∑ p : Fin (ℓ t), natF wt (pl ℓ t - ℓ t + p)
    rw [blk_wsum wt ht]
    exact hblk _ (blk_mem_tail ht)
  have hcardT : ∀ t ≤ D', 2 ≤ (iseg (pl ℓ D' + b) (pl ℓ t)).card := fun t ht => by
    have h8 := hblk _ (blk_mem_tail ht)
    have hle := spy_wsum_le_card hwt (iseg (pl ℓ D' + b) (pl ℓ t) \ iseg (pl ℓ D' + b) (pl ℓ t - ℓ t))
    have hc := Finset.card_le_card
      (Finset.sdiff_subset : iseg (pl ℓ D' + b) (pl ℓ t) \ iseg (pl ℓ D' + b) (pl ℓ t - ℓ t) ⊆ _)
    omega
  have hZd0 := spy_traceSets_pairwise hP0 (prefChain (pl ℓ D' + b) ℓ D')
  have hZ0 : ∀ Z ∈ traceSets P0 (prefChain (pl ℓ D' + b) ℓ D'), ∃ X ∈ cblk univ (prefChain (pl ℓ D' + b) ℓ D'), Z ⊆ X :=
    fun Z hZ => ((spy_mem_traceSets hP0 _ Z).1 hZ).2.2
  -- the chain of contracted generators
  have hG : ∀ t < D', ∀ g' : Fin C.size, ∃ R : Fin C.size → (Fin (ℓ (t + 1)) → ι) → ℝ,
      ∀ u v, shGen C wt ℓ i0 (traceSets P0 (prefChain (pl ℓ D' + b) ℓ D')) (t + 1) g' (Fin.append u v) =
        ∑ g'', shGen C wt ℓ i0 (traceSets P0 (prefChain (pl ℓ D' + b) ℓ D')) t g'' u * R g'' v :=
    shGen_nest C wt ℓ i0 (Nat.le_add_right _ _) hcardT _ hZd0 hZ0
  -- frame bounds at every level
  have hFk : ∀ t ≤ D', FrameBound μ (kt t) (C0 * h ^ (2 * kt t)) := fun t ht => hF _ (hsub8 t ht)
  have hLF : ∀ t ≤ D', ∀ φ : (Fin (ℓ t) → ι) → ℝ,
      eθ (fun θ => sumOn i0 (usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t) kd0 rp0)
        (fun a => wInner φ (blockG (μ θ) i0 (pl ℓ t - ℓ t) kd0 rp0 (natF wt) a) ^ 2)) ≤
        (C0 * h ^ (2 * kt t)) * tNormSq φ := fun t ht φ =>
    SpYShapeLoc.block_letter_frame_of_kd μ i0 (pl ℓ t - ℓ t) (ℓ t) (pl ℓ D' + b) kd0 rp0 (natF wt)
      (fun p => spy_natF_le_one wt hwt _)
      (fun p hp => local_hin hP0 ht p hp)
      (fun p => spy_kind_cases P0 wt _ _) (hFk t ht) φ
  have hHF : ∀ θ, ∀ z : (Fin b → ι) → ℝ,
      sumOn i0 (usedSlots (pl ℓ D' + b) (pl ℓ D') b kd0 rp0)
        (fun a => wInner z (blockG (μ θ) i0 (pl ℓ D') kd0 rp0 (natF wt) a) ^ 2) ≤
        h ^ (2 * kF) * tNormSq z := fun θ z =>
    SpYShapeLoc.block_final_bound_of_kd (μ θ) (hμ θ) i0 (pl ℓ D') b (pl ℓ D' + b) kd0 rp0 (natF wt)
      (fun p => spy_natF_le_one wt hwt _)
      (fun p hp => local_hinF hP0 p hp)
      (fun p => spy_kind_cases P0 wt _ _) z
  -- the exceptional set
  obtain ⟨E, hEcard, hE⟩ := letter_train_pos (D' := D') (b := b) (nD := pl ℓ D' + b) (s := C.size) i0 ℓ
    (fun θ t a u => blockG (μ θ) i0 (pl ℓ t - ℓ t) kd0 rp0 (natF wt) a u)
    (fun θ a v => blockG (μ θ) i0 (pl ℓ D') kd0 rp0 (natF wt) a v)
    (fun t => usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t) kd0 rp0)
    (usedSlots (pl ℓ D' + b) (pl ℓ D') b kd0 rp0)
    (fun θ t _ => blockG_bondDep (μ θ) i0 (pl ℓ t - ℓ t) (ℓ t) (pl ℓ D' + b) kd0 rp0 (natF wt))
    (fun θ => blockG_bondDep (μ θ) i0 (pl ℓ D') b (pl ℓ D' + b) kd0 rp0 (natF wt))
    (fun t => C0 * h ^ (2 * kt t)) (fun t => τ * h ^ (2 * kt t))
    (fun t _ => mul_nonneg hC0 (pow_nonneg hh.le _)) (fun t _ => mul_pos hτ (pow_pos hh _))
    hLF (HF := h ^ (2 * kF)) (pow_nonneg hh.le _) hHF
    (fun t => shGen C wt ℓ i0 (traceSets P0 (prefChain (pl ℓ D' + b) ℓ D')) t) hG
  -- the mass of the exceptional set
  have hx : ∀ t, h ^ (2 * kt t) ≠ 0 := fun t => pow_ne_zero _ hh.ne'
  have hterm : ∀ t, (C.size : ℝ) * (C0 * h ^ (2 * kt t)) / (τ * h ^ (2 * kt t)) = C.size * C0 / τ :=
    fun t => by rw [← mul_assoc, mul_div_mul_right _ _ (hx t)]
  have hEbound : (E.card : ℝ) ≤ Fintype.card Θ * ((D' + 1) * C.size * C0 / τ) := by
    refine hEcard.trans (le_of_eq ?_)
    congr 1
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hW : ∑ t ∈ range (D' + 1), kt t + kF = wsum wt univ := wsum_blocks wt
  refine ⟨E, hEbound, fun θ hθ P hP hS => ?_⟩
  -- the local data of `P` agree with those of `P0`
  have hkdP : kdN P wt (prefChain (pl ℓ D' + b) ℓ D') = kd0 := (sameLocal_data hP hP0 hS).1
  have hrpP : rpN P (prefChain (pl ℓ D' + b) ℓ D') = rp0 := (sameLocal_data hP hP0 hS).2
  have hcard2 : 2 ≤ (iseg (pl ℓ D' + b) (pl ℓ D')).card := hcardT D' le_rfl
  have hInjU : ∀ t ≤ D', Set.InjOn (bondId P)
      (usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t) kd0 rp0) := fun t ht => by
    have := bondId_injOn hP ht
    rw [hkdP, hrpP] at this
    exact this
  have hInjF : Set.InjOn (bondId P) (usedSlots (pl ℓ D' + b) (pl ℓ D') b kd0 rp0) := by
    have := bondId_injOn_fin hP
    rw [hkdP, hrpP] at this
    exact this
  have hcov := bond_cover hP
  rw [hkdP, hrpP] at hcov
  -- the representation of the contracted pattern term
  have hrep : ∃ Q : Fin C.size → (Fin b → ι) → ℝ, ∀ u v,
      contrPC i0 P (prefChain (pl ℓ D' + b) ℓ D') (chainTermW wt C (prefChain (pl ℓ D' + b) ℓ D')) (Fin.append u v) =
        ∑ g', shGen C wt ℓ i0 (traceSets P0 (prefChain (pl ℓ D' + b) ℓ D')) D' g' u * Q g' v := by
    obtain ⟨Q, hQ⟩ := shGen_rep C wt ℓ i0 (rfl : pl ℓ D' + b = pl ℓ D' + b) hcard2
      (traceSets P0 (prefChain (pl ℓ D' + b) ℓ D')) hZd0 hZ0
    refine ⟨Q, fun u v => ?_⟩
    rw [contrPC_eq, contrList_perm i0 (spy_traceSets_perm hP hP0 hS) (spy_traceSets_pairwise hP _)]
    have h' := hQ u v
    rw [spy_extW_self] at h'
    exact h'
  -- the factorisation of the pattern term and the letter-train bound
  rw [patLam_factor i0 P wt hP (chainTermW wt C (prefChain (pl ℓ D' + b) ℓ D')) (μ θ), hkdP, hrpP]
  refine (hE θ hθ (bondId P) hInjU hInjF hcov _ hrep).trans (le_of_eq ?_)
  -- the scalar bookkeeping: the levels give `h^{w(univ)} √τ^{D'+1}`
  simp only [tNorm]
  have hprod : ∏ t ∈ range (D' + 1), Real.sqrt (τ * h ^ (2 * kt t)) =
      Real.sqrt τ ^ (D' + 1) * h ^ (∑ t ∈ range (D' + 1), kt t) := by
    simp only [Real.sqrt_mul hτ.le, spy_sqrt_pow hh.le, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Finset.prod_pow_eq_pow_sum]
  rw [hprod, spy_sqrt_pow hh.le kF, ← hW, pow_add]
  ring

end GwExponent.Algebra
