-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuAsymp
import GwExponent.Algebra.NuDual
import GwExponent.Algebra.NuLaminar
import GwExponent.Algebra.NuSymProd
import GwExponent.Algebra.NuSketchMain

/-!
# Part `Nu`: headline theorems (NORMN.md; TL.md Thm 2.1, Cor 2.2, Cor 2.3)

Three headline theorems are restated and closed by `exact`; the others are frozen in their packages:
NORMN.md (existence form of MLS's norm hypothesis): `nu_size_bound` (Thm 3 + Thm 4 + Thm 7, finite, generic labels,
any frames, approximate), `nu_size_bound_chirp`, `nu_exist_asymp` (`n^{2-ε} < K r M`); `nu_circ_size_bound_all`,
`nu_circ_size_bound`, `nu_circ_size_bound_of_N` (Thm 1 with Prop 2 (a), the circuit's own spaces), `nu_circ_chirp_all`,
`nu_circ_chirp`, `nu_lower_asymp` (restated here as `nu_main_circ_asymp`: `n^{2-ε} < K s`); `nu_feas_own`
((N) ⟹ (N_opt)); `nu_weak_dual_own` (Prop 2 (b), weak direction); `nu_laminar` (Prop 7, restated as
`nu_main_laminar`); `nu_sym_prod` (Lemma 6, `m = 2`).
TL.md: `nus_col_local` (Thm 2.1), `nus_cell_local` (Cor 2.2), `nus_sketch_explicit` (Cor 2.3, chirp, explicit
constant; restated as `nus_main_sketch`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem nu_main_circ_asymp {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (K : ℝ) (jhi : ℕ),
      Jcrit m (hPow a m) - 1 ≤ jhi → (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) → 0 < K →
      IsML (toPoly C) → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      eθ (fun θ => ∑ j ∈ Ico 1 (Jcrit m (hPow a m) - 1),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, AllDecomp C j (dSp j) (polTensor C j)
        (((m : ℝ) ^ 3) ^ B * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))) →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size :=
  nu_lower_asymp ha hB hc hε

theorem nu_main_laminar {j k : ℕ} (hk1 : j < 3 * k) (hk2 : 3 * k ≤ 2 * j) (L : Finset (Finset (Fin j)))
    (hcard : ∀ S ∈ L, S.card = k) (hdist : ∀ S ∈ L, ∀ S' ∈ L, S ≠ S' → S' ≠ Sᶜ)
    (hnc : ∀ S ∈ L, ∀ S' ∈ L, S ≠ S' → NonCrossing S S') : L.card ≤ 3 :=
  nu_laminar hk1 hk2 L hcard hdist hnc

theorem nus_main_sketch {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hh4 : h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) (π : List (CIdx m)) (hnd : π.Nodup) (hall : ∀ j, j ∈ π)
    {St : Type} [Fintype St] [DecidableEq St] (Mm : MMachine (CIdx m) St)
    (hgap : Δ ≤ mGap (chirpMean m h) Mm π) :
    rereadC Δ * Δ ^ 2 / 9600 * (m : ℝ) ^ 3 / h ^ 10 ≤
      Mm.ucost (Nat.floor (Δ ^ 2 * (m : ℝ) ^ 3 / (1600 * h ^ 4))) :=
  nus_sketch_explicit hΔ hΔ1 m hm h hh hh4 π hnd hall Mm hgap

end GwExponent.Algebra
