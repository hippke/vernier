-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrSetSub
import GwExponent.Algebra.SrDecomp
import GwExponent.Algebra.SrMarg
import GwExponent.Algebra.SrSpan

/-!
# Thm 2: Schur closures are split systems with constant 1 (package `SrThm2`)

Source: BLOCKSYS.md sect. 2, Thm 2 (Schur closures are block split systems with `N_b = 1`), in the size form of
part `Tree` (`SplitSys`, the hypothesis (S) of TREE Thm B with one block per size).

Statement. Let `δ` be an admissible rule (`IsSrRule b jhi δ`), let the generators `Q j` (`8 ≤ j ≤ jhi`) be of set
form, and let `s` bound `dim srClosure δ b jhi Q k` for `8 ≤ k ≤ jhi`. Then there are families
`G k : Fin s → ((Fin k → ι) → ℝ)` spanning the closure spaces (`8 ≤ k ≤ jhi`) such that
`SplitSys G b jhi 1 (srD1 δ) (srD2 δ)`: the Schur maps satisfy (S) with `N_s = 1`.

Proof plan. For each `k` choose `G k` by `sr_exists_span (srClosure δ b jhi Q k)` if `k ∈ Icc 8 jhi`, and `G k := 0`
otherwise (`choose` on `∀ k, ∃ G, k ∈ Icc 8 jhi → …`). `hmem : ∀ k ∈ Icc 8 jhi, ∀ x, InSpanG (G k) x → x ∈ closure k`
(`Submodule.sum_mem`, `Submodule.smul_mem`, `funext` on the `InSpanG` expansion). Fix `k ∈ [kLeaf b, jhi]`
(`kLeaf b = 2b + 16 ≥ 8`) and `x ∈ span (G k)`, so `x ∈ closure k ⊆ setSub k` (`srClosure_le_setSub`, `hQ`).
* identity: `sr_decomp hδ hk hkj hxset y`.
* case 1, `f ∈ [b, b+6]`: `h : f + (k - f) = k` (`omega`); child size `k - f ∈ [8, jhi]` (`k - f ≥ b + 10`);
  each slice `v ↦ srD1 δ k f x (catW h u v)` is in `closure (k - f)` (`srClosure_closed`, first conjunct) hence in
  `span (G (k - f))`; `choose c hc` over `u` and take `Q g u := c u g` for `IsSplit1`. Norm: `sr_norm1` (`f ≤ k`),
  `one_pow`, `one_mul`.
* case 2, `f < b`, `k1 ∈ [8, k - f - 8]`: `h : f + (k1 + (k - f - k1)) = k`; `k1, k - f - k1 ∈ [8, jhi]`; for each `u`
  the matrix `Mx v1 v2 := srD2 δ k f k1 x (catW h u (Fin.append v1 v2))` has columns in `closure k1` and rows in
  `closure (k - f - k1)` (`srClosure_closed`, second conjunct), hence in the spans of `G`; `sr_inSpan2_of_slices`
  gives `c u`; `Q g1 g2 u := c u g1 g2` for `IsSplit2`. Norm: `sr_norm2`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sr_splitSys {δ : Finset ι → SrDatum ι} {b jhi : ℕ} (hδ : IsSrRule b jhi δ)
    (Q : (j : ℕ) → (Fin j → ι) → ℝ) (hQ : ∀ j ∈ Icc 8 jhi, Q j ∈ setSub j) {s : ℕ}
    (hs : ∀ k ∈ Icc 8 jhi, Module.finrank ℝ (srClosure δ b jhi Q k) ≤ s) :
    ∃ G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ,
      (∀ k ∈ Icc 8 jhi, ∀ x ∈ srClosure δ b jhi Q k, InSpanG (G k) x) ∧
        SplitSys G b jhi 1 (srD1 δ) (srD2 δ) := by
  -- a spanning family of the closure space of each size in `[8, jhi]` (zero family outside)
  have hex : ∀ k : ℕ, ∃ G : Fin s → (Fin k → ι) → ℝ, k ∈ Icc 8 jhi →
      (∀ g, G g ∈ srClosure δ b jhi Q k) ∧ ∀ x ∈ srClosure δ b jhi Q k, InSpanG G x := by
    intro k
    by_cases hk : k ∈ Icc 8 jhi
    · obtain ⟨G, h1, h2⟩ := sr_exists_span (srClosure δ b jhi Q k) (hs k hk)
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hk⟩
  choose G hG using hex
  -- the span of the family `G k` lies in the closure space
  have hmem : ∀ k ∈ Icc 8 jhi, ∀ x, InSpanG (G k) x → x ∈ srClosure δ b jhi Q k := by
    intro k hk x hx
    obtain ⟨c, hc⟩ := hx
    have hx' : x = ∑ g, c g • G k g := funext fun w => by simp [hc w, Finset.sum_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ ((hG k hk).1 g)
  refine ⟨G, fun k hk x hx => (hG k hk).2 x hx, ?_⟩
  intro k hk1 hk2 x hx
  have hk' : 2 * b + 16 ≤ k := hk1
  have hk8 : k ∈ Icc 8 jhi := Finset.mem_Icc.2 ⟨by omega, hk2⟩
  have hxc : x ∈ srClosure δ b jhi Q k := hmem k hk8 x hx
  have hxs : x ∈ setSub k := srClosure_le_setSub hQ k hxc
  refine ⟨fun y => sr_decomp hδ hk1 hk2 hxs y, ?_, ?_⟩
  · -- case 1: one big child of size `k - f`
    intro f hf
    obtain ⟨hf1, hf2⟩ := Finset.mem_Icc.1 hf
    have hfk : f ≤ k := by omega
    have h : f + (k - f) = k := by omega
    have hsl : ∀ u : Fin f → ι, ∃ c : Fin s → ℝ,
        ∀ v, srD1 δ k f x (catW h u v) = ∑ g, c g * G (k - f) g v := by
      intro u
      exact (hG (k - f) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).2 _
        ((srClosure_closed δ b jhi Q k hk1 hk2 x hxc).1 f hf h u)
    choose c hc using hsl
    refine ⟨?_, ?_⟩
    · exact ⟨h, fun g u => c u g, fun u v => hc u v⟩
    · rw [one_pow, one_mul]
      exact sr_norm1 δ hfk hxs
  · -- case 2: two big children of sizes `k1` and `k - f - k1`
    intro f hf k1 hk1m
    have hf' : f < b := Finset.mem_range.1 hf
    obtain ⟨hk1a, hk1b⟩ := Finset.mem_Icc.1 hk1m
    have h : f + (k1 + (k - f - k1)) = k := by omega
    have hA : k1 ∈ Icc 8 jhi := Finset.mem_Icc.2 ⟨hk1a, by omega⟩
    have hB : k - f - k1 ∈ Icc 8 jhi := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hcu : ∀ u : Fin f → ι, ∃ c : Fin s → Fin s → ℝ, ∀ v1 v2,
        srD2 δ k f k1 x (catW h u (Fin.append v1 v2))
          = ∑ g1, ∑ g2, c g1 g2 * G k1 g1 v1 * G (k - f - k1) g2 v2 := by
      intro u
      have hcl := (srClosure_closed δ b jhi Q k hk1 hk2 x hxc).2 f hf k1 hk1m h u
      have h1 : ∀ v2, InSpanG (G k1) (fun v1 => srD2 δ k f k1 x (catW h u (Fin.append v1 v2))) :=
        fun v2 => (hG k1 hA).2 _ (hcl.1 v2)
      have h2 : ∀ v1, InSpanG (G (k - f - k1))
          (fun v2 => srD2 δ k f k1 x (catW h u (Fin.append v1 v2))) :=
        fun v1 => (hG (k - f - k1) hB).2 _ (hcl.2 v1)
      exact sr_inSpan2_of_slices (G k1) (G (k - f - k1))
        (fun v1 v2 => srD2 δ k f k1 x (catW h u (Fin.append v1 v2))) h1 h2
    choose c hc using hcu
    refine ⟨?_, ?_⟩
    · exact ⟨h, fun g1 g2 u => c u g1 g2, fun u v1 v2 => hc u v1 v2⟩
    · rw [one_pow, one_mul]
      exact sr_norm2 δ (by omega) hxs

end GwExponent.Algebra
