-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ROABPStep

/-!
# Walsh coefficients of an ROABP factor through every layer (package `ROABPPrefix`)

For every layer `t ≤ N` there are prefix weights `κ_t(T, v)` (`T` a set of variables read before layer `t`,
`v` a vertex of layer `t`) such that for every set `S`
  `f̂(S) = ∑_{v ∈ layer t} κ_t(S_{<t}, v) · f̂_v(S_{≥t})`,
where `S_{<t} = {i ∈ S : pos i < t}`, `S_{≥t} = {i ∈ S : pos i ≥ t}`.

Source: LOWER.md Cor. 2.2, proof ("The residual of a prefix is a combination of the series Ser_v from the
vertices v reached").

Proof plan. Induction on `t`.
* `t = 0`: `κ_0(T, v) = [v = src]` (only `src` matters: `cubeFun = vfun src`, `S_{<0} = ∅`, `S_{≥0} = S`).
* `t → t + 1` (`t < N`), `i = var t`, `pos i = t` (`pos_var`): apply `walsh_vfun_step` to each `v` of layer `t`.
  If `i ∈ S`: `S_{≥t}.erase i = S_{≥t+1}`; else `S_{≥t} = S_{≥t+1}` (`pos_injective`, `Finset.ext`).
  Define `κ_{t+1}(T, w) = ∑_{v ∈ layer t} κ_t(T \ {i}, v) · (β_{vw} if i ∈ T else α_{vw})`; note
  `S_{<t+1} = S_{<t} ∪ (S ∩ {i})` so `κ_{t+1}` only looks at `S_{<t+1}`. `Finset.sum_comm`, `Finset.sum_filter`.
  (State the induction with `∃ κ`, as in the frozen statement; choose `κ` by `classical`.)
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

theorem ROABP.walsh_prefix (P : ROABP ι V) (hP : P.WF) (t : ℕ) (ht : t ≤ P.N) :
    ∃ κ : Finset ι → V → ℝ, ∀ S : Finset ι,
      walsh P.cubeFun S =
        ∑ v ∈ univ.filter (fun v => P.lay v = t),
          κ (S.filter (fun i => P.pos i < t)) v * walsh (P.vfun v) (S.filter (fun i => t ≤ P.pos i)) := by
  classical
  induction t with
  | zero =>
    -- layer 0 is `{src}` (up to the weight `κ_0(T, v) = [v = src]`)
    refine ⟨fun _ v => if v = P.src then 1 else 0, fun S => ?_⟩
    dsimp only
    have h1 : S.filter (fun i => 0 ≤ P.pos i) = S := by
      ext i
      simp
    rw [h1, Finset.sum_eq_single P.src]
    · simp [ROABP.cubeFun]
    · intro v _ hv
      simp [hv]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ P.src, hP.1⟩) h
  | succ t ih =>
    obtain ⟨κ, hκ⟩ := ih (by omega)
    have htN : t < P.N := by omega
    -- the variable read at layer `t` has position `t`
    have hpos : P.pos (P.var t) = t := ROABP.pos_var P hP t htN
    -- membership in the prefix and suffix filters
    have hT : ∀ S : Finset ι, P.var t ∈ S.filter (fun i => P.pos i < t + 1) ↔ P.var t ∈ S := by
      intro S
      simp [Finset.mem_filter, hpos]
    -- the prefix below `t + 1`, minus the variable `var t`, is the prefix below `t`
    have hR_mem : ∀ S : Finset ι, P.var t ∈ S.filter (fun i => t ≤ P.pos i) ↔ P.var t ∈ S := by
      intro S
      simp [Finset.mem_filter, hpos]
    have hE : ∀ S : Finset ι, (S.filter (fun i => P.pos i < t + 1)).erase (P.var t)
        = S.filter (fun i => P.pos i < t) := by
      intro S
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hj, hlt⟩
        refine ⟨hj, ?_⟩
        have hne' : P.pos j ≠ t := fun h => hne (ROABP.pos_injective P hP (h.trans hpos.symm))
        omega
      · rintro ⟨hj, hlt⟩
        refine ⟨fun h => ?_, hj, by omega⟩
        subst h
        rw [hpos] at hlt
        omega
    -- the suffix from `t`, minus `var t`, is the suffix from `t + 1` (if `var t ∈ S`)
    have hRe : ∀ S : Finset ι, P.var t ∈ S →
        (S.filter (fun i => t ≤ P.pos i)).erase (P.var t) = S.filter (fun i => t + 1 ≤ P.pos i) := by
      intro S hm
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hj, hle⟩
        refine ⟨hj, ?_⟩
        have hne' : P.pos j ≠ t := fun h => hne (ROABP.pos_injective P hP (h.trans hpos.symm))
        omega
      · rintro ⟨hj, hle⟩
        refine ⟨fun h => ?_, hj, by omega⟩
        subst h
        rw [hpos] at hle
        omega
    -- if `var t ∉ S`, the suffix from `t` equals the suffix from `t + 1`
    have hRn : ∀ S : Finset ι, P.var t ∉ S →
        S.filter (fun i => t ≤ P.pos i) = S.filter (fun i => t + 1 ≤ P.pos i) := by
      intro S hm
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hle⟩
        refine ⟨hj, ?_⟩
        have hne' : P.pos j ≠ t := by
          intro h
          have hj' : j = P.var t := ROABP.pos_injective P hP (h.trans hpos.symm)
          exact hm (by rw [← hj']; exact hj)
        omega
      · rintro ⟨hj, hle⟩
        exact ⟨hj, by omega⟩
    -- one-layer Walsh recursion at a vertex of layer `t`, expressed on the suffix from `t + 1`
    have hstep : ∀ S : Finset ι, ∀ v : V, P.lay v = t →
        walsh (P.vfun v) (S.filter (fun i => t ≤ P.pos i)) =
          ∑ w ∈ univ.filter (fun w => P.lay w = t + 1),
            (if P.var t ∈ S then ((P.lab v w).eval 1 - (P.lab v w).eval (-1)) / 2
              else ((P.lab v w).eval 1 + (P.lab v w).eval (-1)) / 2) *
              walsh (P.vfun w) (S.filter (fun i => t + 1 ≤ P.pos i)) := by
      intro S v hv
      have h := ROABP.walsh_vfun_step P hP v (by rw [hv]; exact htN) (S.filter (fun i => t ≤ P.pos i))
      rw [hv] at h
      rw [h]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hm : P.var t ∈ S
      · rw [if_pos ((hR_mem S).2 hm), if_pos hm, hRe S hm]
      · rw [if_neg (fun h' => hm ((hR_mem S).1 h')), if_neg hm, hRn S hm]
    refine ⟨fun T w => ∑ v ∈ univ.filter (fun v => P.lay v = t),
        κ (T.erase (P.var t)) v *
          (if P.var t ∈ T then ((P.lab v w).eval 1 - (P.lab v w).eval (-1)) / 2
            else ((P.lab v w).eval 1 + (P.lab v w).eval (-1)) / 2), fun S => ?_⟩
    dsimp only
    rw [hκ S]
    have hL : ∑ v ∈ univ.filter (fun v => P.lay v = t),
          κ (S.filter (fun i => P.pos i < t)) v * walsh (P.vfun v) (S.filter (fun i => t ≤ P.pos i))
        = ∑ v ∈ univ.filter (fun v => P.lay v = t), ∑ w ∈ univ.filter (fun w => P.lay w = t + 1),
            κ (S.filter (fun i => P.pos i < t)) v *
              ((if P.var t ∈ S then ((P.lab v w).eval 1 - (P.lab v w).eval (-1)) / 2
                else ((P.lab v w).eval 1 + (P.lab v w).eval (-1)) / 2) *
                walsh (P.vfun w) (S.filter (fun i => t + 1 ≤ P.pos i))) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hstep S v (Finset.mem_filter.1 hv).2, Finset.mul_sum]
    rw [hL, Finset.sum_comm]
    simp only [hE S, hT S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    ring

end GwExponent.Algebra
