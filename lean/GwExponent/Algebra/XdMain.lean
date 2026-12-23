-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdRank
import GwExponent.Algebra.XdCirc
import GwExponent.Algebra.SpXParams

/-!
# Part `Xd` headlines: rank cannot bound general circuits (package `XdMain`)

Paper sentence: "the determinant has exponential split rank and circuits of polynomial size".
Sources: MSR.md sect. 3 (Theorem D, Cor D.1), CONJD.md sect. 0 (window, tightness), Berkowitz (1984) replaced by a
proved Faddeev-LeVerrier circuit.

Headlines.
* `xd_sr_matchfull` (generic; MSR Theorem D in `srRank` form, no named hypothesis): for every `b ≥ 1`, every finite
  letter type `ι` with `e : DLet J ↪ ι`, every cube function `f` that is matching-full at degree `J`
  (`XdMatchFull e f`), every `jhi ≥ J` and every `κ` with `kLeaf b ≤ κ < J`:
  `J! ≤ srRank b jhi f · ∑_{k ∈ dbarWin 8 b κ} k! (J-k)!`, i.e. `sr(f) ≥ (∑_{k ∈ W_κ} 1/binom(J,k))^(-1)`.
* `xd_det_barrier` (both halves, the same function and the same parameters): for `48 ≤ J ≤ jhi`, `m = ⌊J/3⌋`,
  the sign-matrix determinant `xdDetFn e : (ι → Bool) → ℝ` satisfies
  (i) `27^m ≤ 27 (3m+1)(m+4) 4^m · srRank 8 jhi (xdDetFn e)` (`sr ≥ 2^((0.918 - o(1)) J)`), and
  (ii) some `C : Circuit ι` with `C.size ≤ 3 (J+1)^4` has `cubeFn C = xdDetFn e`.
* `xd_det_barrier_chirp`: the instance on the chirp letters `CIdx m` (`n = m³`) with the parameters of
  `srRank_lower_asymp` (SrMain): `b = 8`, `jhi = jHi (hPow a m) m`. If `48 ≤ J ≤ jHi (hPow a m) m` and
  `J² ≤ 2 m³`, an embedding `DLet J ↪ CIdx m` exists and for every such embedding (i) and (ii) hold.

Proof plan (about 40 lines).
* `xd_sr_matchfull`: `xd_srRank_ge hb e f hmf hJ hκ1 hκ2`.
* `xd_det_barrier`: `⟨xd_det_srRank e hJ48 hJ, by obtain ⟨C, h1, -, h3⟩ := xd_det_circuit e (by omega); exact ⟨C, h1, h3⟩⟩`.
* `xd_det_barrier_chirp`: embedding: `Function.Embedding.nonempty_of_card_le` with
  `Fintype.card (DLet J) = J * J` (`Fintype.card_prod`, `Fintype.card_fin`) `≤ m^3 * 2 = Fintype.card (CIdx m)`
  (`pow_two`, `hcard`, `mul_comm`); then `xd_det_barrier` with `ι = CIdx m`, `jhi = jHi (hPow a m) m`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {J : ℕ}

theorem xd_sr_matchfull {ι : Type*} [Fintype ι] [DecidableEq ι] {b jhi κ : ℕ} (hb : 1 ≤ b)
    (e : DLet J ↪ ι) (f : (ι → Bool) → ℝ) (hmf : XdMatchFull e f) (hJ : J ≤ jhi)
    (hκ1 : kLeaf b ≤ κ) (hκ2 : κ < J) :
    J.factorial ≤ srRank b jhi f * ∑ k ∈ dbarWin 8 b κ, k.factorial * (J - k).factorial := by
  exact xd_srRank_ge hb e f hmf hJ hκ1 hκ2

theorem xd_det_barrier {ι : Type*} [Fintype ι] [DecidableEq ι] (e : DLet J ↪ ι) {jhi : ℕ}
    (hJ48 : 48 ≤ J) (hJ : J ≤ jhi) :
    27 ^ (J / 3) ≤
        27 * (3 * (J / 3) + 1) * (J / 3 + 4) * 4 ^ (J / 3) * srRank 8 jhi (xdDetFn e) ∧
      ∃ C : Circuit ι, C.size ≤ 3 * (J + 1) ^ 4 ∧ cubeFn C = xdDetFn e := by
  refine ⟨xd_det_srRank e hJ48 hJ, ?_⟩
  obtain ⟨C, h1, -, h3⟩ := xd_det_circuit e (by omega)
  exact ⟨C, h1, h3⟩

theorem xd_det_barrier_chirp (a : ℝ) (m : ℕ) (hJ48 : 48 ≤ J) (hJ : J ≤ jHi (hPow a m) m)
    (hcard : J ^ 2 ≤ 2 * m ^ 3) :
    Nonempty (DLet J ↪ CIdx m) ∧
      ∀ e : DLet J ↪ CIdx m,
        27 ^ (J / 3) ≤ 27 * (3 * (J / 3) + 1) * (J / 3 + 4) * 4 ^ (J / 3) *
            srRank 8 (jHi (hPow a m) m) (xdDetFn e) ∧
          ∃ C : Circuit (CIdx m), C.size ≤ 3 * (J + 1) ^ 4 ∧ cubeFn C = xdDetFn e := by
  refine ⟨?_, fun e => xd_det_barrier e hJ48 hJ⟩
  have hc : Fintype.card (DLet J) ≤ Fintype.card (CIdx m) := by
    simp only [DLet, CIdx, Fintype.card_prod, Fintype.card_fin]
    calc J * J = J ^ 2 := by ring
      _ ≤ 2 * m ^ 3 := hcard
      _ = m ^ 3 * 2 := by ring
  exact Function.Embedding.nonempty_of_card_le hc

end GwExponent.Algebra
