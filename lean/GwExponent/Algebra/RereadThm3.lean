-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadSimStop
import GwExponent.Algebra.RereadSimFresh
import GwExponent.Algebra.FreshChirpEpoch

/-!
# REREAD Thm 3: adaptive machines with bounded re-read gap, with the time term (package `RereadThm3`)

Source: REREAD.md sect. 4, Thm 3: adaptive machine, `2^S` states, consecutive reads of the same address at most `w`
steps apart on every input: `S + w(⌈log₂ 2n⌉ + 1) + ⌈log₂(w+1)⌉ + ⌈log₂(q+1)⌉ + 1 ≥ c' n/h¹⁰`.

Correction (found by the `Fresh` designer, confirmed here): `M`'s transitions are time-indexed (`a_t(v)`, `δ_t`), and the
simulating machine probes only on cache misses, so its epoch boundaries (after every `q` probes) fall at data-dependent
times; the boundary state must contain the time. The proof gives the bound with `log₂(T + 1)`:

  `freshC Δ² n/(5 h¹⁰) ≤ log₂ |St| + w log₂(4n + 1) + log₂(T + 1)`     (`n = m³`, horizon `T`).

(The FIFO costs `w log₂(4n+1)` bits: `w` slots, each empty or an (address, value) pair among `2 · 2n`. No probe
counter is needed: the epoch number is public and the probe count inside an epoch is the depth in the epoch tree.)

Proof plan. `c = freshC Δ`, `N = |CIdx m| = 2n`, `q = ⌊c n/h⁴⌋₊` (`1 ≤ q`, `q h⁴ ≤ c n`, `q ≥ c n/(2h⁴)`, as in
`FreshReadOnce`), `p = N/q + 1` (so `N < p q`: `Nat.lt_div_mul_add`), `E = M.cacheEpoch T w q`.
1. `E.EpochDepth q`: `simTree_depth`.
2. `E.Fresh p`: `(E.tree p).reads x` is a prefix of the reads of `(E.tree p).bind cont₀ = simTree T T (p q) 0 M.init empty`
   (`cacheEpoch_tree_bind` with `B = 0`, `QTree.reads_bind`), which are `Nodup` (`simTree_reads_nodup`;
   `List.Nodup.sublist`, `List.prefix_append`).
3. `E.acc p = M.acc T`: let `σ = E.run p x`; `epochs_finished` (`N < p q`, step 2) gives `cont_T(σ).eval x = σ`;
   `cacheEpoch_tree_bind` with `B = T` and `QTree.eval_bind`: `(simTree T T (p q + T) 0 M.init empty).eval x = σ`;
   `simTree_eval_full` (empty cache: no entries; `T ≤ p q + T`) gives `σ.2.1 = M.state T x`; unfold `acc`.
4. `chirp_epoch_bound` (FreshChirpEpoch) for `E`: `c n/h⁶ ≤ p log₂ |St'|`, `St' = Fin (T+1) × St × Cache (CIdx m) w`,
   `|St'| = (T+1) |St| (4n+1)^w` (`Fintype.card_prod`, `Fintype.card_fin`, `Fintype.card_fun`, `Fintype.card_option`,
   `Fintype.card_bool`); `Real.logb_mul`, `Real.logb_pow` (all factors `≥ 1`).
5. `p ≤ N/q + 1 ≤ 4 h⁴/c + 1 ≤ 5 h⁴/c` (`c ≤ 1/4`, `h ≥ 1`); conclude as in `FreshReadOnce`
   (`div_le_iff₀`, `nlinarith`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The `freshC` constant is positive for `Δ > 0`. -/
private lemma freshC_pos_rt {Δ : ℝ} (hΔ : 0 < Δ) : 0 < freshC Δ := by
  unfold freshC
  have hc : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

/-- The cache simulation of `p` epochs is fresh: its reads are a prefix of the reads of the whole
simulation with budget `p q`, which are duplicate-free (`simTree_reads_nodup`). -/
private lemma rt3_cacheEpoch_fresh {ι St : Type*} [DecidableEq ι] (M : AMachine ι St) {T w : ℕ}
    (hG : M.GapBounded T w) (q p : ℕ) : (M.cacheEpoch T w q).Fresh p := by
  intro x
  have hb := M.cacheEpoch_tree_bind T w q p 0
  have hnd := M.simTree_reads_nodup hG (p * q + 0) x
  rw [← hb, QTree.reads_bind] at hnd
  exact List.Nodup.sublist (List.sublist_append_left _ _) hnd

/-- The `p` epochs of the cache simulation end in the state that the simulation of all `T` steps
reaches on `x`, once the simulation has run to completion (`epochs_finished`). -/
private lemma rt3_full_eval {ι St : Type*} [Fintype ι] [DecidableEq ι] (M : AMachine ι St) (T w q p : ℕ)
    (hp : Fintype.card ι < p * q) (hF : (M.cacheEpoch T w q).Fresh p) (x : ι → Bool) :
    QTree.eval x (M.simTree T T (p * q + T) 0 M.init (Cache.empty : Cache ι w)) =
      (M.cacheEpoch T w q).run p x := by
  have hb := M.cacheEpoch_tree_bind T w q p T
  rw [← hb, QTree.eval_bind]
  exact M.epochs_finished T w q p hp hF x T

/-- The cache simulation has the acceptance probability of the machine after `T` steps. -/
private lemma rt3_cacheEpoch_acc {ι St : Type*} [Fintype ι] [DecidableEq ι] (M : AMachine ι St)
    {T w : ℕ} (hG : M.GapBounded T w) (q p : ℕ) (hp : Fintype.card ι < p * q) :
    (M.cacheEpoch T w q).acc p = M.acc T := by
  have hF := rt3_cacheEpoch_fresh M hG q p
  funext x
  have hc : ∀ (i : Fin w) (j : ι) (v : Bool), (Cache.empty : Cache ι w) i = some (j, v) → v = x j := by
    intro i j v h
    simp [Cache.empty] at h
  have hfull := M.simTree_eval_full T x T (p * q + T) 0 M.init (Cache.empty : Cache ι w) hc
    (by omega)
  rw [rt3_full_eval M T w q p hp hF x] at hfull
  have key : M.accept ((M.cacheEpoch T w q).run p x).2.1 = M.accept (M.state T x) := by
    rw [show ((M.cacheEpoch T w q).run p x).2.1 = M.state T x from hfull]
  show (if M.accept ((M.cacheEpoch T w q).run p x).2.1 then (1 : ℝ) else 0) =
    if M.accept (M.state T x) then 1 else 0
  rw [key]

/-- Cardinality of the boundary states `Fin (T + 1) × St × Cache (CIdx m) w`. -/
private lemma rt3_card (m T w : ℕ) (St : Type*) [Fintype St] :
    Fintype.card (Fin (T + 1) × St × Cache (CIdx m) w) =
      (T + 1) * Fintype.card St * (4 * m ^ 3 + 1) ^ w := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  simp only [Fintype.card_fin]
  ring

theorem reread_gap_bound {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) (h : ℝ) (hh : 1 ≤ h)
    (hn : h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (M : AMachine (CIdx m) St) (T w : ℕ) (hG : M.GapBounded T w)
    (hgap : Δ ≤ mixExpect (chirpMean m h) (M.acc T) - expect nullLaw (M.acc T)) :
    freshC Δ ^ 2 / 5 * (m : ℝ) ^ 3 / h ^ 10 ≤
      Real.logb 2 (Fintype.card St) + w * Real.logb 2 (4 * (m : ℝ) ^ 3 + 1) + Real.logb 2 ((T : ℝ) + 1) := by
  classical
  -- basic facts about the constants
  have hc0 : 0 < freshC Δ := freshC_pos_rt hΔ
  have hc4 : freshC Δ ≤ 1 / 4 := min_le_left _ _
  have hh0 : 0 < h := by linarith
  have hhne : h ≠ 0 := ne_of_gt hh0
  have h4pos : 0 < h ^ 4 := by positivity
  have h4one : 1 ≤ h ^ 4 := one_le_pow₀ hh
  -- the epoch length `q = ⌊c n / h⁴⌋₊`
  have hX1 : 1 ≤ freshC Δ * (m : ℝ) ^ 3 / h ^ 4 := (one_le_div h4pos).mpr hn
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = ⌊freshC Δ * (m : ℝ) ^ 3 / h ^ 4⌋₊ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq_def]; exact (Nat.one_le_floor_iff _).mpr hX1
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqle : (q : ℝ) ≤ freshC Δ * (m : ℝ) ^ 3 / h ^ 4 := by
    rw [hq_def]; exact Nat.floor_le (by positivity)
  have hqlt : freshC Δ * (m : ℝ) ^ 3 / h ^ 4 < (q : ℝ) + 1 := by
    rw [hq_def]; exact Nat.lt_floor_add_one _
  have hq_mul : (q : ℝ) * h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hqle h4pos.le
    rwa [div_mul_cancel₀ _ h4pos.ne'] at this
  have hX_lt : freshC Δ * (m : ℝ) ^ 3 < 2 * (q : ℝ) * h ^ 4 := by
    have h1 : freshC Δ * (m : ℝ) ^ 3 / h ^ 4 < 2 * (q : ℝ) := by linarith
    rwa [div_lt_iff₀ h4pos] at h1
  -- the number of epochs `p = N / q + 1`, where `N = |CIdx m| = 2 m³`
  have hN : Fintype.card (CIdx m) = m ^ 3 * 2 := by simp [CIdx, Fintype.card_prod]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = Fintype.card (CIdx m) / q + 1 := ⟨_, rfl⟩
  have hpq_eq : p * q = Fintype.card (CIdx m) / q * q + q := by
    rw [hp, Nat.add_mul, one_mul]
  have hpq_lt : Fintype.card (CIdx m) < p * q := by
    rw [hpq_eq]; exact Nat.lt_div_mul_add (by omega)
  have hpq_le : p * q ≤ Fintype.card (CIdx m) + q := by
    rw [hpq_eq]; have := Nat.div_mul_le_self (Fintype.card (CIdx m)) q; omega
  have hpR : (p : ℝ) * q ≤ 2 * (m : ℝ) ^ 3 + q := by
    have h1 : ((p * q : ℕ) : ℝ) ≤ ((Fintype.card (CIdx m) + q : ℕ) : ℝ) := by exact_mod_cast hpq_le
    rw [hN] at h1
    push_cast at h1
    linarith
  have hpc : (p : ℝ) * freshC Δ ≤ 5 * h ^ 4 := by
    have hq0 : (0 : ℝ) < q := by linarith
    have e1 : (p : ℝ) * q * freshC Δ ≤ (2 * (m : ℝ) ^ 3 + q) * freshC Δ :=
      mul_le_mul_of_nonneg_right hpR hc0.le
    have e2 : freshC Δ ≤ h ^ 4 := by linarith
    have e3 : (q : ℝ) * freshC Δ ≤ q * h ^ 4 := mul_le_mul_of_nonneg_left e2 hq0.le
    have e4 : (p : ℝ) * freshC Δ * q ≤ 5 * h ^ 4 * q := by nlinarith
    exact le_of_mul_le_mul_right e4 hq0
  -- the cache simulation as an epoch machine
  have hF : (M.cacheEpoch T w q).Fresh p := rt3_cacheEpoch_fresh M hG q p
  have hD : (M.cacheEpoch T w q).EpochDepth q :=
    fun e s => M.simTree_depth T (T - (s.1 : ℕ)) q (s.1 : ℕ) s.2.1 s.2.2
  have hacc : (M.cacheEpoch T w q).acc p = M.acc T := rt3_cacheEpoch_acc M hG q p hpq_lt
  have hgap' : Δ ≤ mixExpect (chirpMean m h) ((M.cacheEpoch T w q).acc p)
      - expect nullLaw ((M.cacheEpoch T w q).acc p) := by
    rw [hacc]; exact hgap
  have hE := chirp_epoch_bound hΔ m h hh hn (M.cacheEpoch T w q) p q hq1 hq_mul hF hD hgap'
  -- logarithm of the number of boundary states: `(T + 1) · |St| · (4n + 1)^w`
  have : Nonempty St := ⟨M.init⟩
  have hS1 : (1 : ℝ) ≤ Fintype.card St := by exact_mod_cast Fintype.card_pos
  have hSpos : (Fintype.card St : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith
  have hT0 : (T : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have hW1 : (1 : ℝ) ≤ 4 * (m : ℝ) ^ 3 + 1 := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    linarith
  have hW0 : 4 * (m : ℝ) ^ 3 + 1 ≠ 0 := ne_of_gt (by linarith)
  have hcardR : ((Fintype.card (Fin (T + 1) × St × Cache (CIdx m) w) : ℕ) : ℝ) =
      ((T : ℝ) + 1) * (Fintype.card St : ℝ) * (4 * (m : ℝ) ^ 3 + 1) ^ w := by
    rw [rt3_card]; push_cast; ring
  have hLog : Real.logb 2 ((Fintype.card (Fin (T + 1) × St × Cache (CIdx m) w) : ℕ) : ℝ) =
      Real.logb 2 (Fintype.card St) + w * Real.logb 2 (4 * (m : ℝ) ^ 3 + 1) +
        Real.logb 2 ((T : ℝ) + 1) := by
    rw [hcardR, Real.logb_mul (mul_ne_zero hT0 hSpos) (pow_ne_zero _ hW0),
      Real.logb_mul hT0 hSpos, Real.logb_pow]
    ring
  rw [hLog] at hE
  have hLnn : 0 ≤ Real.logb 2 (Fintype.card St) + w * Real.logb 2 (4 * (m : ℝ) ^ 3 + 1) +
      Real.logb 2 ((T : ℝ) + 1) := by
    have h1 := Real.logb_nonneg (b := 2) one_lt_two hS1
    have h2 := Real.logb_nonneg (b := 2) one_lt_two hT1
    have h3 := Real.logb_nonneg (b := 2) one_lt_two hW1
    have h4 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have h5 : (0 : ℝ) ≤ (w : ℝ) * Real.logb 2 (4 * (m : ℝ) ^ 3 + 1) := mul_nonneg h4 h3
    linarith
  -- combine: `c n / h⁶ ≤ p L` and `p c ≤ 5 h⁴`, so `c² n / (5 h¹⁰) ≤ L`
  have key : freshC Δ * (freshC Δ * (m : ℝ) ^ 3 / h ^ 6) ≤
      5 * h ^ 4 * (Real.logb 2 (Fintype.card St) + w * Real.logb 2 (4 * (m : ℝ) ^ 3 + 1) +
        Real.logb 2 ((T : ℝ) + 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hE hc0.le
    have e2 := mul_le_mul_of_nonneg_right hpc hLnn
    nlinarith [e1, e2]
  have hrw : freshC Δ ^ 2 / 5 * (m : ℝ) ^ 3 / h ^ 10
      = (freshC Δ * (freshC Δ * (m : ℝ) ^ 3 / h ^ 6)) / (5 * h ^ 4) := by
    field_simp
  rw [hrw, div_le_iff₀ (by positivity)]
  linarith [key]

end GwExponent.Algebra
