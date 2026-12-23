-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrRespAsymp
import GwExponent.Algebra.FrStrRank
import GwExponent.Algebra.FrCpRank
import GwExponent.Algebra.SrMain

/-!
# Headline of part `Fr`: the frontier statements of the split-rank method (package `FrMain`)

Sources: BLOCKSYS.md sect. 3, Prop 3 (a) and sect. 2, Cor 2 ("Every circuit of size s whose output has
sr(p) ≤ s^(1+o(1)) therefore has s ≥ n^(2-o(1))/K"); MSR.md sect. 5, Thm R and sect. 7, item 1 (structured
circuits plus junk of small label response).

Statements (`n = m³`, chirp labels at `h = hPow a m = L^a`, `jhi = jHi h m`, `b = 8`; every `a, c, ε > 0`):
* `str_lower_asymp_of_sr`: Str's Cor 1 (`str_lower_asymp`) recovered from the intrinsic theorem: a structured
  circuit `C` whose cube function has `σ > 0` and is `(c, K)`-spread has `n^{2-ε} < K · C.size`
  (via `srRank ≤ C.size`, `srRank_le_size`; no `0 < K` hypothesis: it follows from spread).
* `fr_recovers_sr`: Sr's headline `srRank_lower_asymp` is the case `q = f`, `N0 = 1` of Thm R.
* `str_resp_lower_asymp` (**frontier statement**): if a detector `f` (any cube function, `σ_f > 0`,
  `(c, K)`-spread) agrees in window response up to `c σ_f / 16` with the cube function of a structured circuit `C`
  whose window degree norms are `≤ N0 σ_f` (`N0 ≥ 1`), then `n^{2-ε} < K · N0^{10} · C.size`. The circuit need not
  compute `f`: any junk of small window response in `f` (any size, rank or norm) is discarded.
* `cp_lower_asymp`: a colour-product sum `cpFun col D al` (`R = |Θ|` terms, `D` colours, no circuit) that is a
  `(c, K)`-spread detector with `σ > 0` has `n^{2-ε} < K · R · ⌊D/8⌋` (BLOCKSYS Prop 3 (b) + Cor 2: such
  detectors need `R ≥ n^{2-ε}/(K D/8)` terms, whatever circuit computes them).

Proof plan.
* `str_lower_asymp_of_sr`: `obtain ⟨N0, hN0⟩ := srRank_lower_asymp ha hc hε`; for `m ≥ N0`:
  `hN0 m hm (cubeFn C) K hσ hsp : n^{2-ε} < K · srRank`, `1 ≤ K` (`sr_spread_K_ge_one`), and
  `srRank_le_size hS (le_refl 8) _` cast to `ℝ` (`Nat.cast_le`), `mul_le_mul_of_nonneg_left`.
* `fr_recovers_sr`: `obtain ⟨N0', h⟩ := frRank_lower_asymp ha hc hε`; apply with `q := f`, `N0 := 1`:
  norm hypothesis `degNormSq f j ≤ 1 ^ 2 * nullVar f` from `degNormSq_le_nullVar f (by omega : 1 ≤ j)`
  (`one_pow`, `one_mul`); closeness: the summand is `0` (`sub_self`, `Finset.sum_const_zero`, `abs_zero`), `eθ` of
  the zero function is `0` (`unfold eθ; simp`) `≤ cσ/16` (`positivity`); finally `one_pow`, `mul_one`.
* `str_resp_lower_asymp`: `frRank_lower_asymp` with `q := cubeFn C` gives `n^{2-ε} < K N0^{10} srRank`;
  `srRank_le_size hS (le_refl 8)`; `0 ≤ K N0^{10}` (`1 ≤ K` from `sr_spread_K_ge_one`, `pow_nonneg`).
* `cp_lower_asymp`: `srRank_lower_asymp` and `srRank_cpFun_le col D al (by norm_num : 1 ≤ 8) _` cast to `ℝ`
  (`Nat.cast_le`, `Nat.cast_mul`), `1 ≤ K` (`sr_spread_K_ge_one`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem str_lower_asymp_of_sr {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (sp : Finset (CIdx m) → Finset (CIdx m)) (K : ℝ),
      Structured C sp → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  obtain ⟨N0, hN0⟩ := srRank_lower_asymp ha hc hε
  refine ⟨N0, fun m hm C sp K hS hσ hsp => ?_⟩
  have hK : 1 ≤ K := sr_spread_K_ge_one (chirpMean m (hPow a m)) (cubeFn C) hc hσ hsp
  have h1 := hN0 m hm (cubeFn C) K hσ hsp
  have h2 : (srRank 8 (jHi (hPow a m) m) (cubeFn C) : ℝ) ≤ (C.size : ℝ) :=
    Nat.cast_le.mpr (srRank_le_size hS (le_refl 8) _)
  exact h1.trans_le (mul_le_mul_of_nonneg_left h2 (by linarith))

theorem fr_recovers_sr {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (f : (CIdx m → Bool) → ℝ) (K : ℝ),
      0 < nullVar f → IsSpread (chirpMean m (hPow a m)) f c K →
        ((m : ℝ) ^ 3) ^ (2 - ε) < K * srRank 8 (jHi (hPow a m) m) f := by
  obtain ⟨N0', h⟩ := frRank_lower_asymp ha hc hε
  refine ⟨N0', fun m hm f K hσ hsp => ?_⟩
  have hnorm : ∀ j ∈ Icc 8 (jHi (hPow a m) m), degNormSq f j ≤ 1 ^ 2 * nullVar f := by
    intro j hj
    rw [one_pow, one_mul]
    exact degNormSq_le_nullVar f (by have := (Finset.mem_Icc.1 hj).1; omega)
  have hzero : eθ (fun _ : Label m => (0 : ℝ)) = 0 := by
    unfold eθ
    simp
  have hclose : eθ (fun θ => |∑ j ∈ Icc 8 (jHi (hPow a m) m),
      (degPart f j (chirpMean m (hPow a m) θ) - degPart f j (chirpMean m (hPow a m) θ))|) ≤
        c * Real.sqrt (nullVar f) / 16 := by
    simp only [sub_self, Finset.sum_const_zero, abs_zero]
    rw [hzero]
    positivity
  have h1 := h m hm f f K 1 hσ hsp le_rfl hnorm hclose
  rw [one_pow, mul_one] at h1
  exact h1

theorem str_resp_lower_asymp {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0' : ℕ, ∀ m : ℕ, N0' ≤ m → ∀ (f : (CIdx m → Bool) → ℝ) (K N0 : ℝ)
      (C : Circuit (CIdx m)) (sp : Finset (CIdx m) → Finset (CIdx m)),
      0 < nullVar f → IsSpread (chirpMean m (hPow a m)) f c K → 1 ≤ N0 → Structured C sp →
      (∀ j ∈ Icc 8 (jHi (hPow a m) m), degNormSq (cubeFn C) j ≤ N0 ^ 2 * nullVar f) →
      eθ (fun θ => |∑ j ∈ Icc 8 (jHi (hPow a m) m),
          (degPart f j (chirpMean m (hPow a m) θ) - degPart (cubeFn C) j (chirpMean m (hPow a m) θ))|) ≤
        c * Real.sqrt (nullVar f) / 16 →
        ((m : ℝ) ^ 3) ^ (2 - ε) < K * N0 ^ 10 * C.size := by
  obtain ⟨N0', h⟩ := frRank_lower_asymp ha hc hε
  refine ⟨N0', fun m hm f K N0 C sp hσ hsp hN0 hS hnorm hclose => ?_⟩
  have hK : 1 ≤ K := sr_spread_K_ge_one (chirpMean m (hPow a m)) f hc hσ hsp
  have h1 := h m hm f (cubeFn C) K N0 hσ hsp hN0 hnorm hclose
  have h2 : (srRank 8 (jHi (hPow a m) m) (cubeFn C) : ℝ) ≤ (C.size : ℝ) :=
    Nat.cast_le.mpr (srRank_le_size hS (le_refl 8) _)
  have hpos : 0 ≤ K * N0 ^ 10 := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  exact h1.trans_le (mul_le_mul_of_nonneg_left h2 hpos)

theorem cp_lower_asymp {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ {Θ : Type} [Fintype Θ] (col : CIdx m → ℕ) (D : ℕ) (al : Θ → CIdx m → ℝ)
      (K : ℝ), 0 < nullVar (cpFun col D al) → IsSpread (chirpMean m (hPow a m)) (cpFun col D al) c K →
        ((m : ℝ) ^ 3) ^ (2 - ε) < K * ((Fintype.card Θ * (D / 8) : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := srRank_lower_asymp ha hc hε
  refine ⟨N0, fun m hm => ?_⟩
  intro Θ _ col D al K hσ hsp
  have hK : 1 ≤ K := sr_spread_K_ge_one (chirpMean m (hPow a m)) (cpFun col D al) hc hσ hsp
  have h1 := hN0 m hm (cpFun col D al) K hσ hsp
  have h2 : srRank 8 (jHi (hPow a m) m) (cpFun col D al) ≤ Fintype.card Θ * (D / 8) :=
    srRank_cpFun_le col D al (by norm_num) _
  have h3 : (srRank 8 (jHi (hPow a m) m) (cpFun col D al) : ℝ) ≤
      ((Fintype.card Θ * (D / 8) : ℕ) : ℝ) := Nat.cast_le.mpr h2
  exact h1.trans_le (mul_le_mul_of_nonneg_left h3 (by linarith))

end GwExponent.Algebra
