-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeEps
import GwExponent.Algebra.ChirpAsymp
import GwExponent.Algebra.SpineDefs
import GwExponent.Algebra.Box8Defs

/-!
# Asymptotics of the Thm B constants (package `TreeParams`, TREE Cor B)

For `a > 0`, `A ≥ 0`, `c > 0`, `ε > 0` there is `N0` such that for `m ≥ N0` (`n = m³`, `L = log n`, `h = hPow a m = L^a`):
`m ≥ 1`, `h ≥ 1`, and for every `jhi` with `8 ≤ jhi ≤ L^A`:
`4 · 729 · 256 · Cbox8 · h^{124} · jhi² (7 jhi + 32) ≤ treeEps c jhi^{10} · n^ε`.
(With `H = h^{31}`, `H⁴ = h^{124}`: every factor is polylogarithmic in `n`.)

Proof plan. `treeEps c jhi ≥ min 1 (c / (8 L^A))` (antitone in `jhi`), so `1/ε^{10} ≤ max 1 ((8 L^A / c)^{10})`.
The left side over `ε^{10}` is `≤ C1 · L^{124 a + 3 A + 10 A}` for `L ≥ 1`, `C1 = 4·729·256·Cbox8·39·max 1 (8/c)^{10}`
(`jhi² (7 jhi + 32) ≤ 39 jhi³`). Then `L^p ≤ n^ε / C1` eventually: `L = 3 log m`, use
`Real.isLittleO_log_rpow_atTop` / `Real.tendsto_pow_log_div_mul_add_atTop` (as in SpineParams/CircParams),
`Filter.eventually_atTop`; `hPow a m ≥ 1` once `log (m³) ≥ 1` (`Real.one_le_rpow`).
-/

open Finset Filter Topology

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lower bound for `treeEps`: if `8 ≤ jhi ≤ T` and `T ≥ 1`, then `min 1 (c/8) / T ≤ treeEps c jhi`
(since `jhi - 7 ≤ T` and `min 1 (c/8) ≤ c/8`). -/
private lemma treeEps_ge_inv {c T : ℝ} {jhi : ℕ} (hc : 0 < c) (hT : 1 ≤ T) (hj : 8 ≤ jhi)
    (hjT : (jhi : ℝ) ≤ T) : min 1 (c / 8) / T ≤ treeEps c jhi := by
  have h8 : (8 : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hj
  have hpos : (0 : ℝ) < 8 * ((jhi : ℝ) - 7) := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  unfold treeEps
  apply le_min
  · exact (div_le_one hT0).2 (le_trans (min_le_left _ _) hT)
  · calc min 1 (c / 8) / T ≤ (c / 8) / T := div_le_div_of_nonneg_right (min_le_right _ _) hT0.le
      _ = c / (8 * T) := by rw [div_div]
      _ ≤ c / (8 * ((jhi : ℝ) - 7)) := div_le_div_of_nonneg_left hc.le hpos (by linarith)

/-- `J² (7 J + 32) ≤ 39 T³` for `8 ≤ J ≤ T`. -/
private lemma poly_jhi {J T : ℝ} (hJ : 8 ≤ J) (hJT : J ≤ T) : J ^ 2 * (7 * J + 32) ≤ 39 * T ^ 3 := by
  have h1 : J ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) hJT 3
  have h2 : J ^ 2 ≤ J ^ 3 := by nlinarith
  nlinarith

/-- Key algebraic bound for `tree_params`: with `T = L^A ≥ jhi` and the exponent identity
`39 K L^{124a + 13A} ≤ min(1,c/8)^10 exp(εL)`, the polynomial factor is below `treeEps^10 · exp(εL)`. -/
private lemma tree_key {c a A ε L K : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hK : 0 ≤ K) {jhi : ℕ} (hj : 8 ≤ jhi) (hjL : (jhi : ℝ) ≤ L ^ A)
    (hbd : 39 * K * L ^ (124 * a + 13 * A) ≤ min 1 (c / 8) ^ 10 * Real.exp (ε * L)) :
    K * (L ^ a) ^ 124 * (jhi : ℝ) ^ 2 * (7 * (jhi : ℝ) + 32) ≤
      treeEps c jhi ^ 10 * Real.exp (ε * L) := by
  have hL0 : 0 < L := by linarith
  have hT : 1 ≤ L ^ A := Real.one_le_rpow hL hA
  have hT0 : 0 < L ^ A := by linarith
  have hj8 : (8 : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hj
  have htree := treeEps_ge_inv hc hT hj hjL
  have htree10 : (min 1 (c / 8) / L ^ A) ^ 10 ≤ treeEps c jhi ^ 10 :=
    pow_le_pow_left₀ (by positivity) htree 10
  -- exponent bookkeeping: L^{124a + 13A} = (L^a)^124 (L^A)^13
  have e1 : (L ^ a) ^ (124 : ℕ) = L ^ (124 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    exact congrArg (fun y => L ^ y) (by push_cast; ring)
  have e2 : (L ^ A) ^ (13 : ℕ) = L ^ (13 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    exact congrArg (fun y => L ^ y) (by push_cast; ring)
  have e3 : L ^ (124 * a + 13 * A) = (L ^ a) ^ (124 : ℕ) * (L ^ A) ^ (13 : ℕ) := by
    rw [e1, e2, ← Real.rpow_add hL0]
  -- polynomial factor: jhi² (7 jhi + 32) ≤ 39 T³
  have hjpoly : (jhi : ℝ) ^ 2 * (7 * (jhi : ℝ) + 32) ≤ 39 * (L ^ A) ^ 3 :=
    poly_jhi hj8 hjL
  have hP0 : 0 ≤ K * (L ^ a) ^ 124 := mul_nonneg hK (pow_nonneg (Real.rpow_nonneg hL0.le _) _)
  have hX : K * (L ^ a) ^ 124 * (jhi : ℝ) ^ 2 * (7 * (jhi : ℝ) + 32) ≤
      K * (L ^ a) ^ 124 * (39 * (L ^ A) ^ 3) := by
    have h := mul_le_mul_of_nonneg_left hjpoly hP0
    linarith
  -- multiply by T^10 and compare
  have hT10 : 0 < (L ^ A) ^ 10 := pow_pos hT0 10
  have hmin : min 1 (c / 8) ^ 10 = (min 1 (c / 8) / L ^ A) ^ 10 * (L ^ A) ^ 10 := by
    rw [div_pow, div_mul_cancel₀ _ hT10.ne']
  have hexp : 0 ≤ Real.exp (ε * L) := (Real.exp_pos _).le
  have hfin : K * (L ^ a) ^ 124 * (jhi : ℝ) ^ 2 * (7 * (jhi : ℝ) + 32) * (L ^ A) ^ 10 ≤
      treeEps c jhi ^ 10 * Real.exp (ε * L) * (L ^ A) ^ 10 := by
    have hstep1 : K * (L ^ a) ^ 124 * (jhi : ℝ) ^ 2 * (7 * (jhi : ℝ) + 32) * (L ^ A) ^ 10 ≤
        K * (L ^ a) ^ 124 * (39 * (L ^ A) ^ 3) * (L ^ A) ^ 10 :=
      mul_le_mul_of_nonneg_right hX hT10.le
    have hstep2 : K * (L ^ a) ^ 124 * (39 * (L ^ A) ^ 3) * (L ^ A) ^ 10 =
        39 * K * L ^ (124 * a + 13 * A) := by
      rw [e3]
      ring
    have hstep3 : min 1 (c / 8) ^ 10 * Real.exp (ε * L) ≤
        treeEps c jhi ^ 10 * Real.exp (ε * L) * (L ^ A) ^ 10 := by
      rw [hmin]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htree10 hT10.le) hexp
      linarith
    linarith [hbd, hstep1, hstep2, hstep3]
  exact le_of_mul_le_mul_right hfin hT10

theorem tree_params {a A c ε : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → 1 ≤ m ∧ 1 ≤ hPow a m ∧
      ∀ jhi : ℕ, 8 ≤ jhi → (jhi : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ A →
        4 * 729 * 256 * (Cbox8 : ℝ) * hPow a m ^ 124 * (jhi : ℝ) ^ 2 * (7 * jhi + 32) ≤
          treeEps c jhi ^ 10 * ((m : ℝ) ^ 3) ^ ε := by
  have hγ0 : 0 < min 1 (c / 8) := lt_min one_pos (by positivity)
  -- asymptotics: L^p is eventually below any fixed multiple of exp(ε L)
  set p : ℝ := 124 * a + 13 * A with hpdef
  set D : ℝ := 39 * (4 * 729 * 256 * (Cbox8 : ℝ)) + 1 with hDdef
  have hD : 0 < D := by
    have : (0 : ℝ) ≤ 4 * 729 * 256 * (Cbox8 : ℝ) := by positivity
    linarith
  have hγD : 0 < min 1 (c / 8) ^ 10 / D := div_pos (pow_pos hγ0 10) hD
  have hasym := (isLittleO_rpow_exp_pos_mul_atTop p hε).bound hγD
  have hev : ∀ᶠ L in atTop, 1 ≤ L ∧ L ^ p ≤ min 1 (c / 8) ^ 10 / D * Real.exp (ε * L) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hasym] with L hL1 hL
    have hLp : 0 ≤ L ^ p := Real.rpow_nonneg (by linarith) p
    have hexp : 0 ≤ Real.exp (ε * L) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hLp, Real.norm_of_nonneg hexp] at hL
    exact ⟨hL1, hL⟩
  have hLt : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max N1 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ 1) hm
  have hmN1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  obtain ⟨hL1, hLbd⟩ := hN1 m hmN1
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hnε : ((m : ℝ) ^ 3) ^ ε = Real.exp (Real.log ((m : ℝ) ^ 3) * ε) :=
    Real.rpow_def_of_pos hm3 ε
  have hPeq : hPow a m = Real.log ((m : ℝ) ^ 3) ^ a := rfl
  refine ⟨hm1, ?_, ?_⟩
  · rw [hPeq]
    exact Real.one_le_rpow hL1 ha.le
  · intro jhi hj hjL
    rw [hnε, mul_comm (Real.log ((m : ℝ) ^ 3)) ε, hPeq]
    apply tree_key hc hA hL1 (by positivity) hj hjL
    -- 39 K L^p ≤ min^10 exp(εL)
    have hLp : 0 ≤ Real.log ((m : ℝ) ^ 3) ^ p := Real.rpow_nonneg (by linarith) p
    have hK : (0 : ℝ) ≤ 4 * 729 * 256 * (Cbox8 : ℝ) := by positivity
    calc 39 * (4 * 729 * 256 * (Cbox8 : ℝ)) * Real.log ((m : ℝ) ^ 3) ^ p
        ≤ D * Real.log ((m : ℝ) ^ 3) ^ p :=
          mul_le_mul_of_nonneg_right (by linarith) hLp
      _ ≤ D * (min 1 (c / 8) ^ 10 / D * Real.exp (ε * Real.log ((m : ℝ) ^ 3))) :=
          mul_le_mul_of_nonneg_left hLbd hD.le
      _ = min 1 (c / 8) ^ 10 * Real.exp (ε * Real.log ((m : ℝ) ^ 3)) := by
          field_simp

end GwExponent.Algebra
