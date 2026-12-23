-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuCircChirp
import GwExponent.Algebra.NuChirp
import GwExponent.Algebra.NuTauMono
import GwExponent.Algebra.SpineParams

/-!
# NORMN asymptotic forms (package `NuAsymp`)

Source: NORMN.md Thm 7 "Asymptotic form (as MLS Cor 4.4)": `a > 1/2`, chirp labels, window `[J_crit - 1, j_hi]`,
`N'' ≤ n^B`, `M_j ≤ M`: `r M ≥ n^{2-ε}/K` (the bond tolerance is nil: the bound is on `r · M`), and Thm 1 for
circuits: `s ≥ n^{2-ε}/K` whenever the circuit's own spaces admit a decomposition of norm `≤ n^B √(j!) σ`.
Window top `j_hi ≤ δ(ε) L` as in `spine_lower_asymp` (Spine deviation 6). `n = m³`, `L = log n`.

Statements.
* `nu_lower_asymp` (circuits, NORMN Thm 1 + Prop 2 (a)): as `spine_lower_asymp` with (N) replaced by the all-chain
  decomposition (`AllDecomp`, norm `n^B √(j!) σ`): `n^{2-ε} < K s`.
* `nu_exist_asymp` (NORMN Thm 3/4/7, existence version): any frames of depth `d_j`, bond `r`, at most `M` orbit
  representatives per degree, (N*) with norm `n^B √(j!) σ` and errors `ε_j` with the chirp error condition:
  `n^{2-ε} < K r M`.

Proof plan (both). `spine_params ha (B+1 ≥ 0) hc hε` gives `δ, N0`; use `max N0 2`. For `m ≥ max N0 2`: the facts
`1 ≤ m`, `h = hPow a m > 0`, `24 ≤ J_crit - 1`, and `4·729·Cbox8 ∑_j (j+1)^{d_j} d_j/τ_j(n^{B+1}) ≤ n^ε`.
Finite theorem (`nu_circ_chirp_all`, resp. `nu_size_bound_chirp` with `d = dSp`, `hd` from `dSp_spec`) with
`N = n^B`, `jlo = J_crit - 1`: `m⁶ < 4·729·Cbox8 K s ∑_j |shapes_j| d_j/τ_j(2 n^B)`.
Termwise: `|shapes_j| ≤ (j+1)^{d_j}` (`nu_card_shapes_le`; generic: `|Ω j| ≤ M ≤ M (j+1)^{d_j}`), and
`1/τ_j(2n^B) ≤ 1/τ_j(n^{B+1})` (`nu_tauJ_anti` with `nu_two_pow_le`, `n = m³ ≥ 8`; `one_div_le_one_div_of_le`,
`tauJ_pos`). Hence `m⁶ < K s n^ε` (resp. `K r M n^ε`); `m⁶ = n²` (`pow_mul`, `Real.rpow_natCast`), and
`n^{2-ε} = n²/n^ε` (`Real.rpow_sub`), `div_lt_iff₀`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Replacing the chain constant `2 n^B` by `n^(B+1)` only lowers `1/τ_j` (for `n ≥ 2`). -/
private lemma nuAsymp_inv_tau_le {n B c W h : ℝ} (hn : 2 ≤ n) (hB : 0 ≤ B) (hc : 0 < c) (hW : 0 < W)
    (hh : 0 < h) (j d : ℕ) :
    1 / tauJ c W (2 * n ^ B) h j d ≤ 1 / tauJ c W (n ^ (B + 1)) h j d := by
  have hn0 : 0 < n := by linarith
  have hNB : 0 < 2 * n ^ B := mul_pos two_pos (Real.rpow_pos_of_pos hn0 B)
  have hanti := nu_tauJ_anti hc hW hNB (nu_two_pow_le hn hB) hh j d
  exact one_div_le_one_div_of_le (tauJ_pos hc hW (Real.rpow_pos_of_pos hn0 _) hh j d) hanti

/-- One window term: a shape count `k ≤ P (j+1)^d` gives the bound with `P` pulled out of the sum. -/
private lemma nuAsymp_term_le {n B c W h P k : ℝ} (hn : 2 ≤ n) (hB : 0 ≤ B) (hc : 0 < c) (hW : 0 < W)
    (hh : 0 < h) (hP : 0 ≤ P) (j d : ℕ) (hk : k ≤ P * ((j : ℝ) + 1) ^ d) :
    k * (d : ℝ) / tauJ c W (2 * n ^ B) h j d
      ≤ P * (((j : ℝ) + 1) ^ d * (d : ℝ) / tauJ c W (n ^ (B + 1)) h j d) := by
  have hn0 : 0 < n := by linarith
  have hinv := nuAsymp_inv_tau_le hn hB hc hW hh j d
  have hτ2 : 0 ≤ 1 / tauJ c W (2 * n ^ B) h j d :=
    (one_div_pos.2 (tauJ_pos hc hW (mul_pos two_pos (Real.rpow_pos_of_pos hn0 B)) hh j d)).le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hb : 0 ≤ P * ((j : ℝ) + 1) ^ d * (d : ℝ) :=
    mul_nonneg (mul_nonneg hP (pow_nonneg (by positivity) _)) hd0
  calc k * (d : ℝ) / tauJ c W (2 * n ^ B) h j d
      = k * (d : ℝ) * (1 / tauJ c W (2 * n ^ B) h j d) := by ring
    _ ≤ P * ((j : ℝ) + 1) ^ d * (d : ℝ) * (1 / tauJ c W (n ^ (B + 1)) h j d) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk hd0) hinv hτ2 hb
    _ = P * (((j : ℝ) + 1) ^ d * (d : ℝ) / tauJ c W (n ^ (B + 1)) h j d) := by ring

/-- The window sum with chain constant `2 n^B` is at most `P` times the sum with `n^(B+1)`. -/
private lemma nuAsymp_sum_le {n B c W h P : ℝ} (hn : 2 ≤ n) (hB : 0 ≤ B) (hc : 0 < c) (hW : 0 < W)
    (hh : 0 < h) (hP : 0 ≤ P) (jlo jhi : ℕ) (d : ℕ → ℕ) (k : ℕ → ℝ)
    (hk : ∀ j ∈ Icc jlo jhi, k j ≤ P * ((j : ℝ) + 1) ^ d j) :
    ∑ j ∈ Icc jlo jhi, k j * (d j : ℝ) / tauJ c W (2 * n ^ B) h j (d j)
      ≤ P * ∑ j ∈ Icc jlo jhi, ((j : ℝ) + 1) ^ d j * (d j : ℝ) / tauJ c W (n ^ (B + 1)) h j (d j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => nuAsymp_term_le hn hB hc hW hh hP j (d j) (hk j hj)

/-- Final arithmetic: from `m⁶ < 4·729·Cbox8·K·R·S` and `4·729·Cbox8·S' ≤ n^ε` with `S ≤ P S'`,
`n = m³`, we get `n^(2-ε) < X` for `X = K R P`. -/
private lemma nuAsymp_assemble {m : ℕ} (hm : 1 ≤ m) {ε K R P Sc S' X : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hP : 0 ≤ P) (hXP : X = K * R * P)
    (hlt : (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * R * Sc)
    (hSc : Sc ≤ P * S') (hS : 4 * 729 * (Cbox8 : ℝ) * S' ≤ ((m : ℝ) ^ 3) ^ ε) :
    ((m : ℝ) ^ 3) ^ (2 - ε) < X := by
  subst hXP
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hX0 : 0 ≤ K * R * P := mul_nonneg (mul_nonneg hK hR) hP
  have hC0 : (0 : ℝ) ≤ 4 * 729 * (Cbox8 : ℝ) := by positivity
  have hmain : (m : ℝ) ^ 6 < K * R * P * ((m : ℝ) ^ 3) ^ ε := by
    calc (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * R * Sc := hlt
      _ ≤ 4 * 729 * (Cbox8 : ℝ) * K * R * (P * S') :=
          mul_le_mul_of_nonneg_left hSc (mul_nonneg (mul_nonneg hC0 hK) hR)
      _ = K * R * P * (4 * 729 * (Cbox8 : ℝ) * S') := by ring
      _ ≤ K * R * P * ((m : ℝ) ^ 3) ^ ε := mul_le_mul_of_nonneg_left hS hX0
  have hp : 0 < ((m : ℝ) ^ 3) ^ ε := Real.rpow_pos_of_pos hn0 ε
  rw [Real.rpow_sub hn0, Real.rpow_two, div_lt_iff₀ hp]
  calc ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    _ < K * R * P * ((m : ℝ) ^ 3) ^ ε := hmain

theorem nu_lower_asymp {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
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
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  obtain ⟨δ, hδ, N0, hN0⟩ := spine_params (B := B + 1) ha (by linarith) hc hε
  refine ⟨δ, hδ, max N0 2, fun m hm C K jhi hjc hjδ hK hC hσ hsp hL hU hAll => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨hm1, hh, hlo, hsum⟩ := hN0 m (le_trans (le_max_left _ _) hm) jhi hjc hjδ
  have hn : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ m)]
  have hN : 0 < ((m : ℝ) ^ 3) ^ B := Real.rpow_pos_of_pos (by linarith) B
  have hfin := nu_circ_chirp_all m hm1 hh hc hK hN C hC hσ hsp hlo hjc hL hU hAll
  have hW : (0 : ℝ) < (jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1 := by
    have : ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) ≤ jhi := by exact_mod_cast hjc
    linarith
  have hk : ∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi,
      ((shapes j (dSp j)).card : ℝ) ≤ 1 * ((j : ℝ) + 1) ^ dSp j := by
    intro j _
    rw [one_mul]
    exact_mod_cast nu_card_shapes_le j (dSp j)
  have hSum1 := nuAsymp_sum_le hn hB hc hW hh zero_le_one (Jcrit m (hPow a m) - 1) jhi dSp
    (fun j => ((shapes j (dSp j)).card : ℝ)) hk
  exact nuAsymp_assemble hm1 hK.le (Nat.cast_nonneg _) zero_le_one (by ring) hfin hSum1 hsum

theorem nu_exist_asymp {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (f : (CIdx m → Bool) → ℝ) (K : ℝ) (jhi : ℕ),
      Jcrit m (hPow a m) - 1 ≤ jhi → (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) → 0 < K →
      0 < nullVar f → IsSpread (chirpMean m (hPow a m)) f c K →
      eθ (fun θ => ∑ j ∈ Ico 1 (Jcrit m (hPow a m) - 1),
          |degPart f j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar f) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart f j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar f) / 8 →
      ∀ (r M : ℕ) (Ω : ℕ → Type) [∀ j, Fintype (Ω j)] (Fr : (j : ℕ) → Ω j → TFrame (CIdx m) j r)
        (ε' : ℕ → ℝ),
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, Fintype.card (Ω j) ≤ M) →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ∀ ρ, (Fr j ρ).Valid ∧ (Fr j ρ).D + 1 = dSp j) →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, NuDecomp (walshT f j) (Fr j)
        (((m : ℝ) ^ 3) ^ B * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f))
        (ε' j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f))) →
      ∑ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi,
          Real.sqrt (729 * (Cbox8 : ℝ) * hPow a m ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ))) * ε' j
        ≤ c / 16 →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * r * M := by
  obtain ⟨δ, hδ, N0, hN0⟩ := spine_params (B := B + 1) ha (by linarith) hc hε
  refine ⟨δ, hδ, max N0 2, ?_⟩
  intro m hm f K jhi hjc hjδ hK hσ hsp hL hU r M Ω _ Fr ε' hM hval hdec herr
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨hm1, hh, hlo, hsum⟩ := hN0 m (le_trans (le_max_left _ _) hm) jhi hjc hjδ
  have hn : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ m)]
  have hN : 0 < ((m : ℝ) ^ 3) ^ B := Real.rpow_pos_of_pos (by linarith) B
  have hd : ∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, 1 ≤ dSp j := by
    intro j hj
    rw [mem_Icc] at hj
    exact (dSp_spec (by omega)).1
  have hfin := nu_size_bound_chirp m hm1 hh hc hK hN f hσ hsp (by omega : 8 ≤ Jcrit m (hPow a m) - 1)
    hjc hL hU dSp hd Ω Fr hval ε' hdec herr
  have hW : (0 : ℝ) < (jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1 := by
    have : ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) ≤ jhi := by exact_mod_cast hjc
    linarith
  have hk : ∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi,
      (Fintype.card (Ω j) : ℝ) ≤ (M : ℝ) * ((j : ℝ) + 1) ^ dSp j := by
    intro j hj
    have h1 : (Fintype.card (Ω j) : ℝ) ≤ M := by exact_mod_cast hM j hj
    have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ dSp j :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    calc (Fintype.card (Ω j) : ℝ) ≤ M := h1
      _ = M * 1 := (mul_one _).symm
      _ ≤ M * ((j : ℝ) + 1) ^ dSp j := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)
  have hSum1 := nuAsymp_sum_le hn hB hc hW hh (Nat.cast_nonneg M) (Jcrit m (hPow a m) - 1) jhi dSp
    (fun j => (Fintype.card (Ω j) : ℝ)) hk
  exact nuAsymp_assemble hm1 hK.le (Nat.cast_nonneg r) (Nat.cast_nonneg M) rfl hfin hSum1 hsum

end GwExponent.Algebra
