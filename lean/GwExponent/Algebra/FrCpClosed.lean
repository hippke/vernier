-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrCpSlice
import GwExponent.Algebra.FrCpIvLen

/-!
# The candidate spaces of a colour-product sum are closed under the halving rule (package `FrCpClosed`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b) proof: "By induction U(k) ⊆ span{∏_{c ∈ T} l_(θ,c) placed on [k] : θ ≤ R,
T ∈ 𝒯_k}" — formalised as: the family `cpSpan col a m` is `SrClosed` for `cpRule col δ0`, so it contains the closure
(`srClosure_le`, used in FrCpRank).

Statement. `1 ≤ b` ⇒ `SrClosed (cpRule col δ0) b jhi (cpSpan col a m)` for every `m`, `jhi`, fallback `δ0`.

Proof plan. `intro k hk _ x hx`; `16 ≤ k` (`kLeaf b = 2b + 16`). For fixed class data the slice maps are linear in
`x` (`srD1 …`, `srD2 …` are linear maps; evaluation at a word is linear), so each of the three conditions is proved by
`Submodule.span_induction hx` with the predicate "the slice of `x` lies in the target `cpSpan`": `zero`
(`map_zero`, the slice is `0`, `zero_mem`), `add` (`map_add`, `Pi.add_apply`, `add_mem`), `smul` (`map_smul`,
`smul_mem`). Generator `t = ⟨(θ, p), ht⟩` with `p ∈ cpIvK m k` (`Finset.mem_product`, unfold `cpIvK`:
`∃ d, p ∈ cpIv m d` and `p.2 - p.1 = k`), `x = cpTen col (a θ) p.1 p.2 k`:
* case 1 (`f ∈ Icc b (b+6)`, so `1 ≤ f`): `cp_slice1_zero … (hk : k = p.2 - p.1)` makes the slice `0`.
* case 2, slice in `v1` at fixed `v2`: `cp_slice2_left` rewrites it as `s • cpTen col (a θ) p.1 mid k1` (`mid =
  p.1 + (k+1)/2`). If `f = 0 ∧ k1 = (k+1)/2`: `(p.1, mid) ∈ cpIv m (d+1)` (`cpIv_left`, after rewriting
  `p.2 - p.1 + 1 = k + 1`), so `(p.1, mid) ∈ cpIvK m k1` (`cpIv_mem_K`, `mid - p.1 = k1`), hence the generator
  `⟨(θ, (p.1, mid)), _⟩` lies in `cpSpan … k1` (`Submodule.subset_span`, `Set.mem_range_self`); `smul_mem`.
  Otherwise `s = 0` and `zero_smul`.
* case 2, slice in `v2` at fixed `v1`: `cp_slice2_right`, child `(mid, p.2)` via `cpIv_right`, length
  `p.2 - mid = k - (k+1)/2 = k - f - k1` (`omega` with `f = 0`, `k1 = (k+1)/2`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Membership of a generator index in `cpIvK m k`: some depth witnesses the interval, and its length is `k`. -/
private lemma mem_cpIvK_gen {m k : ℕ} {p : ℕ × ℕ} (hp : p ∈ cpIvK m k) :
    (∃ d, p ∈ cpIv m d) ∧ p.2 - p.1 = k := by
  unfold cpIvK at hp
  simp only [Finset.mem_filter] at hp
  exact hp.2

/-- A halving interval of depth `d` with length `len` lies in `cpIvK m len`. -/
private lemma mem_cpIvK_of_cpIv {m d lo hi len : ℕ} (hp : (lo, hi) ∈ cpIv m d) (hl : hi - lo = len) :
    (lo, hi) ∈ cpIvK m len := by
  subst hl
  exact cpIv_mem_K hp

omit [Fintype ι] in
/-- The placed product on a halving interval of length `k` is a generator of `cpSpan col a m k`. -/
private lemma cpTen_mem_cpSpan (col : ι → ℕ) (a : Θ → ι → ℝ) (m : ℕ) (θ : Θ) {lo hi k : ℕ}
    (hp : (lo, hi) ∈ cpIvK m k) : cpTen col (a θ) lo hi k ∈ cpSpan col a m k := by
  unfold cpSpan
  exact Submodule.subset_span ⟨⟨(θ, (lo, hi)), Finset.mem_product.2 ⟨Finset.mem_univ _, hp⟩⟩, rfl⟩

/-- A linear map sends a span into `T` as soon as it sends the generators into `T`. -/
private lemma lin_mem_of_span {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (L : M →ₗ[ℝ] N) (T : Submodule ℝ N) (S : Set M) (hS : ∀ g ∈ S, L g ∈ T) {x : M}
    (hx : x ∈ Submodule.span ℝ S) : L x ∈ T := by
  have h : Submodule.span ℝ S ≤ T.comap L := Submodule.span_le.2 fun g hg => hS g hg
  exact h hx

omit [Fintype ι] [DecidableEq ι] in
/-- The slice of a linear tensor map `D` along a word map `g` is linear in the tensor. -/
private lemma slice_linear {k k' : ℕ} (D : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))
    (g : (Fin k' → ι) → (Fin k → ι)) :
    ∃ L : ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k' → ι) → ℝ), ∀ x, L x = fun v => D x (g v) :=
  ⟨LinearMap.pi (fun v => (LinearMap.proj (g v)).comp D), fun _ => rfl⟩

theorem cpSpan_closed (col : ι → ℕ) (a : Θ → ι → ℝ) (m : ℕ) (δ0 : Finset ι → SrDatum ι) {b : ℕ} (hb : 1 ≤ b)
    (jhi : ℕ) : SrClosed (cpRule col δ0) b jhi (cpSpan col a m) := by
  intro k hk _ x hx
  have hk16 : 16 ≤ k := by
    unfold kLeaf at hk
    omega
  unfold cpSpan at hx
  constructor
  · -- case 1: the slice of every generator vanishes (`1 ≤ f`, no free letters on transversals)
    intro f hf h u
    have hf1 : 1 ≤ f := by
      rw [Finset.mem_Icc] at hf
      omega
    obtain ⟨L, hL⟩ := slice_linear (srD1 (cpRule col δ0) k f) (fun v => catW h u v)
    have key : L x ∈ cpSpan col a m (k - f) := by
      refine lin_mem_of_span L _ _ ?_ hx
      rintro _ ⟨⟨⟨θ, p⟩, hp⟩, rfl⟩
      have hpK : p ∈ cpIvK m k := (Finset.mem_product.1 hp).2
      have hlen : p.2 - p.1 = k := (mem_cpIvK_gen hpK).2
      have hz := cp_slice1_zero col δ0 (a θ) (lo := p.1) (hi := p.2) (k := k) (f := f)
        (by omega) hk16 hf1
      show L (cpTen col (a θ) p.1 p.2 k) ∈ _
      have hLg : L (cpTen col (a θ) p.1 p.2 k) = 0 := by
        rw [hL, hz]
        rfl
      rw [hLg]
      exact zero_mem _
    rw [hL] at key
    exact key
  · intro f _ k1 _ h u
    constructor
    · -- case 2, slice in `v1` at fixed `v2`: the left child `(p.1, mid)` when `f = 0`, `k1 = (k+1)/2`
      intro v2
      obtain ⟨L, hL⟩ := slice_linear (srD2 (cpRule col δ0) k f k1)
        (fun v1 : Fin k1 → ι => catW h u (Fin.append v1 v2))
      have key : L x ∈ cpSpan col a m k1 := by
        refine lin_mem_of_span L _ _ ?_ hx
        rintro _ ⟨⟨⟨θ, p⟩, hp⟩, rfl⟩
        have hpK : p ∈ cpIvK m k := (Finset.mem_product.1 hp).2
        obtain ⟨⟨d, hd⟩, hlen⟩ := mem_cpIvK_gen hpK
        have hrhs := cp_slice2_left col δ0 (a θ) (lo := p.1) (hi := p.2) (k := k) (f := f) (k1 := k1)
          (k2 := k - f - k1) (by omega) hk16 h u v2
        show L (cpTen col (a θ) p.1 p.2 k) ∈ _
        have hLg : L (cpTen col (a θ) p.1 p.2 k) =
            (if f = 0 ∧ k1 = (k + 1) / 2 then cpTen col (a θ) (p.1 + (k + 1) / 2) p.2 (k - f - k1) v2 else 0) •
              cpTen col (a θ) p.1 (p.1 + (k + 1) / 2) k1 := by
          rw [hL]
          exact hrhs
        rw [hLg]
        by_cases hc : f = 0 ∧ k1 = (k + 1) / 2
        · rw [if_pos hc]
          obtain ⟨hc0, hc1⟩ := hc
          apply Submodule.smul_mem
          have hp2 : (p.1, p.1 + (k + 1) / 2) ∈ cpIv m (d + 1) := by
            have e : (k + 1) / 2 = (p.2 - p.1 + 1) / 2 := by omega
            rw [e]
            exact cpIv_left hd
          exact cpTen_mem_cpSpan col a m θ (mem_cpIvK_of_cpIv hp2 (by omega))
        · rw [if_neg hc, zero_smul]
          exact zero_mem _
      rw [hL] at key
      exact key
    · -- case 2, slice in `v2` at fixed `v1`: the right child `(mid, p.2)` when `f = 0`, `k1 = (k+1)/2`
      intro v1
      obtain ⟨L, hL⟩ := slice_linear (srD2 (cpRule col δ0) k f k1)
        (fun v2 : Fin (k - f - k1) → ι => catW h u (Fin.append v1 v2))
      have key : L x ∈ cpSpan col a m (k - f - k1) := by
        refine lin_mem_of_span L _ _ ?_ hx
        rintro _ ⟨⟨⟨θ, p⟩, hp⟩, rfl⟩
        have hpK : p ∈ cpIvK m k := (Finset.mem_product.1 hp).2
        obtain ⟨⟨d, hd⟩, hlen⟩ := mem_cpIvK_gen hpK
        have hrhs := cp_slice2_right col δ0 (a θ) (lo := p.1) (hi := p.2) (k := k) (f := f) (k1 := k1)
          (k2 := k - f - k1) (by omega) hk16 h u v1
        show L (cpTen col (a θ) p.1 p.2 k) ∈ _
        have hLg : L (cpTen col (a θ) p.1 p.2 k) =
            (if f = 0 ∧ k1 = (k + 1) / 2 then cpTen col (a θ) p.1 (p.1 + (k + 1) / 2) k1 v1 else 0) •
              cpTen col (a θ) (p.1 + (k + 1) / 2) p.2 (k - f - k1) := by
          rw [hL]
          exact hrhs
        rw [hLg]
        by_cases hc : f = 0 ∧ k1 = (k + 1) / 2
        · rw [if_pos hc]
          obtain ⟨hc0, hc1⟩ := hc
          apply Submodule.smul_mem
          have hp2 : (p.1 + (k + 1) / 2, p.2) ∈ cpIv m (d + 1) := by
            have e : (k + 1) / 2 = (p.2 - p.1 + 1) / 2 := by omega
            rw [e]
            exact cpIv_right hd
          exact cpTen_mem_cpSpan col a m θ (mem_cpIvK_of_cpIv hp2 (by omega))
        · rw [if_neg hc, zero_smul]
          exact zero_mem _
      rw [hL] at key
      exact key

end GwExponent.Algebra
