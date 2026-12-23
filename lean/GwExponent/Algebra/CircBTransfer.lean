-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBPair
import GwExponent.Algebra.CircBOrth

/-!
# Cut transfer for the diagonal of a low-rank two-point form (package `CircBTransfer`)

Let `M S S' = ∑_{r < R} a_r(S) b_r(S')` (Walsh matrix of a two-point form `B`), `a_r` supported on `|S| ≤ d_A`,
`b_r` on `|S'| ≤ d_B`, and `g(x) = ∑_{S,S'} M S S' χ_S(x) χ_{S'}(x)` its diagonal (`= B(x, x)`). If
`d_A + 18 ≤ j`, `d_B + 18 ≤ j` and `(d_A + d_B)² ≤ m³`, then
`E_θ |g_j(μ_θ)| ≤ (1 + C_0) 12^{d_A+d_B} (√λ_j / m³) √((d_A+1)(d_B+1)) √R ‖M‖_F`.
This is the per-cut estimate in CANCEL Thm B's proof: SVD (here: orthonormalisation of one side),
`D! p_D = ∑ s_i φ_i ψ_i`, Lemma X per pair of homogeneous parts, `∑ s_i ≤ √R ‖B‖_HS`.
Source: CANCEL.md sect. 3, Thm B proof, lines 1-6.

Proof plan.
1. `orth_split` (CircBOrth) with `P S := S.card ≤ d_A`, `Q S := S.card ≤ d_B`: `e k`, `g k`.
2. `φ_k = ofCoef (e k)`, `ψ_k = ofCoef (g k)` (ValDefs). Pointwise `g x = ∑_k φ_k x ψ_k x` (expand `M`, unfold
   `ofCoef`, `Finset.sum_mul_sum`, `Finset.sum_comm`, `ring`). `degPart_sum`, `eθ_abs_sum_le` (CircBPair).
3. Per `k`: `pair_bound_chirp` with `degLE_ofCoef` (CircBDeg) for both factors.
   `wNormSq (ofCoef e) = ∑_S e S²` (`walsh_ofCoef`), so `√(wNormSq φ_k) ≤ 1` and
   `√(wNormSq ψ_k) = √(∑_{S'} g k S'²)`.
4. `∑_k √(∑ g_k²) ≤ √R √(∑_k ∑ g_k²) = √R ‖M‖_F` (`sum_sqrt_le`, CircBPair; `Finset.card_univ`, `Fintype.card_fin`;
   the Parseval identity of step 1). Multiply by the common nonnegative constant (`Finset.mul_sum`, `gcongr`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Pointwise factorisation of the diagonal: if `M S S' = ∑_k e_k(S) g_k(S')`, then the cube function
`x ↦ ∑_{S,S'} M S S' χ_S(x) χ_{S'}(x)` equals `∑_k φ_k(x) ψ_k(x)` with `φ_k = ofCoef (e k)`, `ψ_k = ofCoef (g k)`. -/
private theorem diag_factor {m R : ℕ} (M : Finset (CIdx m) → Finset (CIdx m) → ℝ)
    (e g : Fin R → Finset (CIdx m) → ℝ) (hM : ∀ S S', M S S' = ∑ k, e k S * g k S')
    (x : CIdx m → Bool) :
    ∑ S, ∑ S', M S S' * chi S x * chi S' x = ∑ k, ofCoef (e k) x * ofCoef (g k) x := by
  calc ∑ S, ∑ S', M S S' * chi S x * chi S' x
      = ∑ S, ∑ S', ∑ k, (e k S * chi S x) * (g k S' * chi S' x) :=
        Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => by
          simp only [hM S S', Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ S, ∑ k, ∑ S', (e k S * chi S x) * (g k S' * chi S' x) :=
        Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = ∑ k, ∑ S, ∑ S', (e k S * chi S x) * (g k S' * chi S' x) := Finset.sum_comm
    _ = ∑ k, ofCoef (e k) x * ofCoef (g k) x :=
        Finset.sum_congr rfl fun k _ => by
          rw [ofCoef, ofCoef, Finset.sum_mul_sum]

theorem diag_transfer_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (M : Finset (CIdx m) → Finset (CIdx m) → ℝ)
    {R dA dB j : ℕ} (a b : Fin R → Finset (CIdx m) → ℝ) (ha : ∀ r S, dA < S.card → a r S = 0)
    (hb : ∀ r S, dB < S.card → b r S = 0) (hM : ∀ S S', M S S' = ∑ r, a r S * b r S')
    (hjA : dA + 18 ≤ j) (hjB : dB + 18 ≤ j) (hn : ((dA + dB : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 3) :
    eθ (fun θ => |degPart (fun x => ∑ S, ∑ S', M S S' * chi S x * chi S' x) j (chirpMean m h θ)|) ≤
      (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (((dA : ℝ) + 1) * ((dB : ℝ) + 1)) * Real.sqrt (R : ℝ) *
          Real.sqrt (∑ S, ∑ S', M S S' ^ 2) := by
  classical
  -- orthonormal splitting of `M` with supports `{|S| ≤ dA}` and `{|S| ≤ dB}`
  obtain ⟨e, gg, he, hes, hgs, hrec, hpars⟩ :=
    orth_split (fun S : Finset (CIdx m) => S.card ≤ dA) (fun S : Finset (CIdx m) => S.card ≤ dB) M a b
      (fun r S hS => ha r S (not_le.mp hS)) (fun r S hS => hb r S (not_le.mp hS)) hM
  have hφ : ∀ k, DegLE (ofCoef (e k)) dA := fun k =>
    degLE_ofCoef fun S hS => hes k S (not_le.mpr hS)
  have hψ : ∀ k, DegLE (ofCoef (gg k)) dB := fun k =>
    degLE_ofCoef fun S hS => hgs k S (not_le.mpr hS)
  -- Walsh norms of the factors
  have hwφ : ∀ k, wNormSq (ofCoef (e k)) ≤ 1 := fun k => by
    unfold wNormSq
    simp only [walsh_ofCoef]
    exact he k
  have hwψ : ∀ k, wNormSq (ofCoef (gg k)) = ∑ S, gg k S ^ 2 := fun k => by
    unfold wNormSq
    simp only [walsh_ofCoef]
  -- the diagonal is `∑_k φ_k ψ_k`
  have key : ∀ θ, degPart (fun x => ∑ S, ∑ S', M S S' * chi S x * chi S' x) j (chirpMean m h θ)
      = ∑ k, degPart (fun x => ofCoef (e k) x * ofCoef (gg k) x) j (chirpMean m h θ) := by
    intro θ
    have hfun : (fun x => ∑ S, ∑ S', M S S' * chi S x * chi S' x)
        = fun x => ∑ k, ofCoef (e k) x * ofCoef (gg k) x := funext (diag_factor M e gg hrec)
    rw [hfun]
    exact degPart_sum Finset.univ (fun k x => ofCoef (e k) x * ofCoef (gg k) x) j (chirpMean m h θ)
  simp only [key]
  -- per pair bound, with the constant `K`
  have hK : (0 : ℝ) ≤ (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
      Real.sqrt (((dA : ℝ) + 1) * ((dB : ℝ) + 1)) := by
    positivity
  -- Cauchy-Schwarz over the rank index and Parseval
  have hsum : ∑ k, Real.sqrt (wNormSq (ofCoef (e k))) * Real.sqrt (wNormSq (ofCoef (gg k))) ≤
      Real.sqrt ((Finset.univ : Finset (Fin R)).card : ℝ) * Real.sqrt (∑ k, ∑ S, gg k S ^ 2) := by
    calc ∑ k, Real.sqrt (wNormSq (ofCoef (e k))) * Real.sqrt (wNormSq (ofCoef (gg k)))
        ≤ ∑ k, Real.sqrt (∑ S, gg k S ^ 2) := Finset.sum_le_sum fun k _ => by
          have h1 : Real.sqrt (wNormSq (ofCoef (e k))) ≤ 1 :=
            (Real.sqrt_le_sqrt (hwφ k)).trans (le_of_eq Real.sqrt_one)
          calc Real.sqrt (wNormSq (ofCoef (e k))) * Real.sqrt (wNormSq (ofCoef (gg k)))
              ≤ 1 * Real.sqrt (wNormSq (ofCoef (gg k))) :=
                mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
            _ = Real.sqrt (∑ S, gg k S ^ 2) := by rw [one_mul, hwψ k]
      _ ≤ Real.sqrt ((Finset.univ : Finset (Fin R)).card : ℝ) * Real.sqrt (∑ k, ∑ S, gg k S ^ 2) :=
          sum_sqrt_le Finset.univ (fun k => ∑ S, gg k S ^ 2)
            (fun k _ => Finset.sum_nonneg fun S _ => sq_nonneg _)
  calc eθ (fun θ => |∑ k, degPart (fun x => ofCoef (e k) x * ofCoef (gg k) x) j (chirpMean m h θ)|)
      ≤ ∑ k, eθ (fun θ => |degPart (fun x => ofCoef (e k) x * ofCoef (gg k) x) j (chirpMean m h θ)|) :=
        eθ_abs_sum_le Finset.univ
          (fun k θ => degPart (fun x => ofCoef (e k) x * ofCoef (gg k) x) j (chirpMean m h θ))
    _ ≤ ∑ k, (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          Real.sqrt (((dA : ℝ) + 1) * ((dB : ℝ) + 1)) * Real.sqrt (wNormSq (ofCoef (e k))) *
            Real.sqrt (wNormSq (ofCoef (gg k))) :=
        Finset.sum_le_sum fun k _ =>
          pair_bound_chirp m hm h (ofCoef (e k)) (ofCoef (gg k)) (hφ k) (hψ k) hjA hjB hn
    _ = (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          Real.sqrt (((dA : ℝ) + 1) * ((dB : ℝ) + 1)) *
            ∑ k, Real.sqrt (wNormSq (ofCoef (e k))) * Real.sqrt (wNormSq (ofCoef (gg k))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          Real.sqrt (((dA : ℝ) + 1) * ((dB : ℝ) + 1)) *
            (Real.sqrt ((Finset.univ : Finset (Fin R)).card : ℝ) * Real.sqrt (∑ k, ∑ S, gg k S ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          Real.sqrt (((dA : ℝ) + 1) * ((dB : ℝ) + 1)) * Real.sqrt (R : ℝ) *
            Real.sqrt (∑ S, ∑ S', M S S' ^ 2) := by
        rw [Finset.card_univ, Fintype.card_fin, hpars]
        ring

end GwExponent.Algebra
