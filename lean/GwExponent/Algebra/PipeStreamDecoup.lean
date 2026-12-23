-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeKLData
import GwExponent.Algebra.PipeStreamKL
import GwExponent.Algebra.PipeStreamState
import GwExponent.Algebra.PipeTruncTV
import GwExponent.Streaming.ChirpLambda
import GwExponent.Algebra.ChirpOneSlot

/-!
# Streaming front ends are decoupled (package `PipeStreamDecoup`)

Source: COMPOSE.md Prop. 2.3 (S), in the form supported by the proved streaming theorem
(`GwExponent/Streaming/Main.lean`: central exclusion `trunc_tv`, rectangle transcripts `stream_transcript`,
`chirp_lambda`, weak-block KL).

**What `GwExponent.Streaming.Main` states.** `streaming_bound`: if the *acceptance gap* (mixture minus null
acceptance of the final accept bit) is at least `Δ`, then `c n/h¹⁰ ≤ p log₂|St|`. That is a statement about one
label-independent bit, not joint decoupling of `(label, state)`. The joint statement needs two additional lemmas,
supplied here as packages (no named hypothesis remains): `PipeStreamKL.rect_avg_kl` (the averaged reverse KL bound,
already proved inside `weak_block` but not exported) and `PipeStreamState.stream_transcript_state` (the state, not only
the accept bit, is a function of the rectangle transcript).

Statements.
* `rect_decoupled`: any output `G ∘ H` of a rectangle transcript `H` has
  `η ≤ √(4 Λ log|T| + 58 ∑_b v_b²)` (uniform prior, product laws `|μ| ≤ 1/2`).
* `stream_chirp_decoupled`: explicit, non-asymptotic: the final state of any `p`-pass machine on the chirp problem
  has `η ≤ streamBound m h w blk order p |St|` for every `w ∈ (0, 1/2]` and every block map with `#b · h²/n ≤ 1`.

Deviation from Prop. 2.3: the notes' version reveals the central coordinates as free advice and bounds the KL
`κ ≤ 2wh² + C h² H/(n w²) + 2Cℓh⁴/n`; the formalised version *excludes* them (TV cost `√(#central · h²/n) ≈ h√(2w)`),
as in the proved streaming theorem. The KL-with-advice form (needed only for the small-α, linear-in-π variant)
needs a chain rule and a conditional weak-block lemma and is not formalised.

Proof plan.
* `rect_decoupled`: `decoupDist_comp` (drop `G`); `decoupDist_eq_avg`; per label `tvFin_symm` and
  `tvFin_le_sqrt_kl` with `q = tLaw nullLaw H`, `p = tLaw (prodLaw (μ θ)) H` (`pushLaw = tLaw` by `rfl`;
  probability vectors by `Finset.sum_fiberwise`; absolute continuity because `prodLaw μ > 0` for `|μ| ≤ 1/2`);
  Jensen for `√` on the average (`(∑ √x_θ / N)² ≤ ∑ x_θ / N`, `inner_mul_le_norm_mul_norm` or
  `Finset.sum_mul_sq_le_sq_mul_sq`, then `Real.le_sqrt`); `rect_avg_kl`; `Real.sqrt_le_sqrt`.
* `stream_chirp_decoupled`: let `Z = {j | |ctime j.1| < w}`; `truncMean m h w θ = fun j => if j ∈ Z then 0 else
  chirpMean m h θ j` (`funext`, `Finset.mem_filter`). `decoupDist_triangle` with `P' θ = prodLaw (truncMean …)`;
  first term: `trunc_push_tv` and `∑_{j∈Z} chirpMean² ≤ #Z · h²/m³` (`chirp_abs_le`, `sq_abs`, `div_pow`,
  `Real.sq_sqrt`), weights `1/N` summing to 1. Second term: `stream_transcript_state M order blk p` gives `H`, `g`
  with `M.run order p = g ∘ H` (`funext`); `rect_decoupled` with `μ = truncMean m h w`, `Λ = 300 (h²/m³)/w²`
  (`chirp_lambda`), `v b = #b · h²/m³` (`Finset.sum_le_card_nsmul`), `|truncMean| ≤ |h|/√(m³) ≤ 1/2` from
  `h² ≤ m³/4`; `log |Fin k → St| = k log|St|` (`Fintype.card_fun`, `Fintype.card_fin`, `Real.log_pow`, `Nat.cast_pow`).
  `Label m` is nonempty (`m ≥ 1`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Strict positivity of a product law whose means are at most `1/2` in absolute value. -/
private lemma decoup_prodLaw_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (hμ : ∀ j, |μ j| ≤ 1 / 2) (x : ι → Bool) : 0 < prodLaw μ x := by
  unfold prodLaw
  refine Finset.prod_pos fun j _ => ?_
  have hb := abs_le.1 (hμ j)
  cases x j <;> simp [sgn] <;> linarith

/-- The transcript law `t ↦ P(H = t)` of a probability vector is a probability vector. -/
private lemma decoup_tLaw_isProb {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]
    [DecidableEq T] (P : (ι → Bool) → ℝ) (hP : IsProb P) (H : (ι → Bool) → T) :
    IsProb (tLaw P H) := by
  refine ⟨fun t => Finset.sum_nonneg fun x _ => hP.1 x, ?_⟩
  unfold tLaw
  rw [Finset.sum_fiberwise]
  exact hP.2

/-- If the planted transcript law vanishes at `t` (all planted weights are strictly positive), the
fibre of `t` is empty, so the null transcript law vanishes there too. -/
private lemma decoup_tLaw_abs {ι T : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq T]
    (P : (ι → Bool) → ℝ) (hP : ∀ x, 0 < P x) (H : (ι → Bool) → T) (t : T)
    (h0 : tLaw P H t = 0) : tLaw nullLaw H t = 0 := by
  have hempty : univ.filter (fun x => H x = t) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hxu hx
    unfold tLaw at h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => (hP y).le).1 h0 x
      (Finset.mem_filter.2 ⟨hxu, hx⟩)
    linarith [hP x]
  unfold tLaw
  rw [hempty, Finset.sum_empty]

/-- Jensen for the square root against a probability vector `ρ`. -/
private lemma decoup_jensen_sqrt {Θ : Type*} [Fintype Θ] (ρ : Θ → ℝ) (hρ : ∀ θ, 0 ≤ ρ θ)
    (hsum : ∑ θ, ρ θ = 1) (x : Θ → ℝ) (hx : ∀ θ, 0 ≤ x θ) :
    ∑ θ, ρ θ * Real.sqrt (x θ) ≤ Real.sqrt (∑ θ, ρ θ * x θ) := by
  have hc := (Real.strictConcaveOn_sqrt.concaveOn).le_map_sum (t := univ) (w := ρ) (p := x)
    (fun θ _ => hρ θ) hsum (fun θ _ => Set.mem_Ici.2 (hx θ))
  simpa [smul_eq_mul] using hc

theorem rect_decoupled {ι κ Θ T O : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype Θ] [Nonempty Θ] [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O]
    (blk : ι → κ) (H : (ι → Bool) → T) (hH : RectTranscript blk H)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤ v b)
    (hv1 : ∀ b, v b ≤ 1) (G : T → O) :
    decoupDist (uniformPrior Θ) (fun θ => prodLaw (μ θ)) nullLaw (fun x => G (H x)) ≤
      Real.sqrt (4 * Λ * Real.log (Fintype.card T) + 58 * ∑ b, v b ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hρ : ∀ θ, 0 ≤ uniformPrior Θ θ := fun θ => by unfold uniformPrior; positivity
  have hsum1 : ∑ θ, uniformPrior Θ θ = 1 := by
    unfold uniformPrior
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  -- per-label bound: TV ≤ √(KL/2) with the null transcript law as the reference
  set K : Θ → ℝ := fun θ => klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) with hK
  have hpl : ∀ θ, IsProb (tLaw (prodLaw (μ θ)) H) := fun θ =>
    decoup_tLaw_isProb _ (prodLaw_isProb (μ θ) (fun j => le_trans (hμ θ j) (by norm_num))) H
  have hq : IsProb (tLaw nullLaw H) := decoup_tLaw_isProb _ nullLaw_isProb H
  have hper : ∀ θ, tvFin (pushLaw (prodLaw (μ θ)) H) (pushLaw nullLaw H) ≤
      Real.sqrt (K θ / 2) := by
    intro θ
    rw [tvFin_symm]
    exact tvFin_le_sqrt_kl (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) hq (hpl θ)
      (fun t ht => decoup_tLaw_abs _ (decoup_prodLaw_pos (μ θ) (hμ θ)) H t ht)
  have hKnn : ∀ θ, 0 ≤ K θ / 2 := by
    intro θ
    have h := klFin_ge_klBin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) hq (hpl θ)
      (fun t ht => decoup_tLaw_abs _ (decoup_prodLaw_pos (μ θ) (hμ θ)) H t ht) univ
    rw [hq.2, (hpl θ).2] at h
    have h11 : klBin 1 1 = 0 := by simp [klBin]
    have : 0 ≤ K θ := by
      show 0 ≤ klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H)
      linarith
    linarith
  -- comparison with the average KL from `rect_avg_kl`
  have havg : (∑ θ, K θ) / Fintype.card Θ ≤ 8 * Λ * Real.log (Fintype.card T) + 116 * ∑ b, v b ^ 2 :=
    rect_avg_kl blk H hH μ hμ hΛ0 hΛ v hv hv1
  have hw : ∑ θ, uniformPrior Θ θ * (K θ / 2) = (∑ θ, K θ) / Fintype.card Θ / 2 := by
    unfold uniformPrior
    calc ∑ θ, 1 / (Fintype.card Θ : ℝ) * (K θ / 2) = ∑ θ, K θ / (Fintype.card Θ : ℝ) / 2 :=
          Finset.sum_congr rfl fun θ _ => by ring
      _ = (∑ θ, K θ) / (Fintype.card Θ : ℝ) / 2 := by rw [← Finset.sum_div, ← Finset.sum_div]
  refine le_trans (decoupDist_comp (uniformPrior Θ) hρ (fun θ => prodLaw (μ θ)) nullLaw H G) ?_
  rw [decoupDist_eq_avg (uniformPrior Θ) hρ]
  show ∑ θ, uniformPrior Θ θ * tvFin (pushLaw (prodLaw (μ θ)) H) (pushLaw nullLaw H) ≤ _
  calc ∑ θ, uniformPrior Θ θ * tvFin (pushLaw (prodLaw (μ θ)) H) (pushLaw nullLaw H)
      ≤ ∑ θ, uniformPrior Θ θ * Real.sqrt (K θ / 2) :=
        Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hper θ) (hρ θ)
    _ ≤ Real.sqrt (∑ θ, uniformPrior Θ θ * (K θ / 2)) :=
        decoup_jensen_sqrt _ hρ hsum1 _ hKnn
    _ = Real.sqrt ((∑ θ, K θ) / Fintype.card Θ / 2) := by rw [hw]
    _ ≤ Real.sqrt (4 * Λ * Real.log (Fintype.card T) + 58 * ∑ b, v b ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)

theorem stream_chirp_decoupled (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ^ 2 ≤ (m : ℝ) ^ 3 / 4)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ)
    (hblk : ∀ b, ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1)
    {St : Type*} [Fintype St] [DecidableEq St] (M : Machine (CIdx m) St) (order : List (CIdx m))
    (p : ℕ) :
    decoupDist (uniformPrior (Label m)) (fun θ => prodLaw (chirpMean m h θ)) nullLaw
        (M.run order p) ≤
      streamBound m h w blk order p (Fintype.card St) := by
  have : Nonempty (Label m) :=
    ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) 2⟩, ⟨0, pow_pos (by omega) 3⟩)⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hm' 3
  have hs : (0 : ℝ) < Real.sqrt ((m : ℝ) ^ 3) := Real.sqrt_pos.2 hn
  have hsq : Real.sqrt ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 3 := Real.sq_sqrt hn.le
  -- sign means and truncated means are at most 1/2 in absolute value
  have hchirpAbs : ∀ θ j, |chirpMean m h θ j| ≤ 1 / 2 := by
    intro θ j
    refine (chirp_abs_le m hm h θ j).trans ?_
    rw [div_le_iff₀ hs]
    nlinarith [sq_abs h, abs_nonneg h]
  have htruncAbs : ∀ θ j, |truncMean m h w θ j| ≤ 1 / 2 := by
    intro θ j
    unfold truncMean
    split_ifs
    · norm_num
    · exact hchirpAbs θ j
  -- squared sizes: `μ_j² ≤ h²/n` with `n = m³`
  have hchirp2 : ∀ θ j, chirpMean m h θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
    intro θ j
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (chirp_abs_le m hm h θ j) 2
    rw [sq_abs, div_pow, sq_abs, hsq] at h2
    exact h2
  have htrunc2 : ∀ θ j, truncMean m h w θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
    intro θ j
    unfold truncMean
    split_ifs
    · rw [zero_pow two_ne_zero]
      positivity
    · exact hchirp2 θ j
  have hρ : ∀ θ, 0 ≤ uniformPrior (Label m) θ := fun θ => by unfold uniformPrior; positivity
  have hsum1 : ∑ θ, uniformPrior (Label m) θ = 1 := by
    unfold uniformPrior
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (0 : ℝ) < Fintype.card (Label m) := by exact_mod_cast Fintype.card_pos
    field_simp
  unfold streamBound
  set Z : Finset (CIdx m) := univ.filter (fun j : CIdx m => |ctime m j.1| < w) with hZ
  -- central coordinates: the truncation term
  have hZ1 : ∀ θ, ∑ j ∈ Z, chirpMean m h θ j ^ 2 ≤ (Z.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := by
    intro θ
    calc ∑ j ∈ Z, chirpMean m h θ j ^ 2 ≤ ∑ j ∈ Z, h ^ 2 / (m : ℝ) ^ 3 :=
          Finset.sum_le_sum fun j _ => hchirp2 θ j
      _ = (Z.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfirst : ∑ θ, uniformPrior (Label m) θ *
      tvFin (pushLaw (prodLaw (chirpMean m h θ)) (M.run order p))
        (pushLaw (prodLaw (truncMean m h w θ)) (M.run order p)) ≤
      Real.sqrt ((Z.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) := by
    have hper : ∀ θ, tvFin (pushLaw (prodLaw (chirpMean m h θ)) (M.run order p))
        (pushLaw (prodLaw (truncMean m h w θ)) (M.run order p)) ≤
        Real.sqrt ((Z.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) := by
      intro θ
      have htr : (fun j => if j ∈ Z then (0 : ℝ) else chirpMean m h θ j) = truncMean m h w θ := by
        funext j
        unfold truncMean
        simp [hZ]
      have key := trunc_push_tv (chirpMean m h θ) (hchirpAbs θ) Z (M.run order p)
      rw [htr] at key
      exact key.trans (Real.sqrt_le_sqrt (hZ1 θ))
    refine (Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hper θ) (hρ θ)).trans
      (le_of_eq ?_)
    rw [← Finset.sum_mul, hsum1, one_mul]
  -- the state after `p` passes is a function of a rectangle transcript
  obtain ⟨H, hH, g, hg⟩ := stream_transcript_state M order blk p
  have hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), truncMean m h w θ j ^ 2 ≤
      ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := by
    intro θ b
    calc ∑ j ∈ univ.filter (fun j => blk j = b), truncMean m h w θ j ^ 2 ≤
          ∑ j ∈ univ.filter (fun j => blk j = b), h ^ 2 / (m : ℝ) ^ 3 :=
          Finset.sum_le_sum fun j _ => htrunc2 θ j
      _ = ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsecond : decoupDist (uniformPrior (Label m)) (fun θ => prodLaw (truncMean m h w θ))
      nullLaw (M.run order p) ≤
      Real.sqrt (4 * (300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2) *
          (((p * (switches blk order + 1) : ℕ) : ℝ) * Real.log (Fintype.card St : ℝ)) +
        58 * ∑ b, (((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) ^ 2) := by
    have hFg : M.run order p = fun x => g (H x) := funext hg
    rw [hFg]
    have key := rect_decoupled blk H hH (truncMean m h w) htruncAbs (Λ := 300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2)
      (by positivity) (chirp_lambda m hm h hw hw1)
      (fun b => ((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) hv hblk g
    have hcard : Real.log ((Fintype.card (Fin (p * (switches blk order + 1)) → St) : ℕ) : ℝ) =
        ((p * (switches blk order + 1) : ℕ) : ℝ) * Real.log (Fintype.card St : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    rw [hcard] at key
    exact key
  -- triangle inequality through the truncated means
  have htri := decoupDist_triangle (uniformPrior (Label m)) hρ
    (fun θ => prodLaw (chirpMean m h θ)) (fun θ => prodLaw (truncMean m h w θ)) nullLaw
    (M.run order p)
  exact le_trans htri (add_le_add hfirst hsecond)

end GwExponent.Algebra
