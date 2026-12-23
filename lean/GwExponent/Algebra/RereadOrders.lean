-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadSwitchCount
import GwExponent.Algebra.RereadOBasic

/-!
# Switch numbers and block sizes of structured scan orders (package `RereadOrders`)

Source: PIPE2.md Cor. 2.2 (row-major versus column-major: blocks are squares of the `q × q` grid, `c_i ≤ k q`),
TWOPASS.md Prop. A4 (a) (decimation by `d`: `K` time intervals, `c_1 = K`, `c_2 ≤ d K`) and (b) (rows-then-columns,
grid `q₁ × q₂`: `c_1 ≤ k q₁`, `c_2 ≤ k q₂`, blocks of `2n/k²` bits).

Statements (`n = m³ = q₁ q₂`, `1 ≤ m`, `1 ≤ k`, `1 ≤ K`, `1 ≤ d`).
* `gridBlk_card`: every grid block has at most `2 (q₁/k + 1)(q₂/k + 1)` coordinates (natural division).
* `timeOrder_grid_switches`: `switches (gridBlk m q₁ q₂ k) (timeOrder m) + 1 ≤ k q₁`.
* `colOrder_grid_switches`: `switches (gridBlk m q₁ q₂ k) (colOrder m q₁ q₂) + 1 ≤ k q₂`.
* `intBlk_card`: every interval block has at most `2 (n/K + 1)` coordinates.
* `timeOrder_int_switches`: `switches (intBlk m K) (timeOrder m) + 1 ≤ K`.
* `decOrder_int_switches`: `switches (intBlk m K) (decOrder m d) + 1 ≤ d K`.
Checked by `#eval` for `m = 2, 4` (e.g. `q₁ = 4, q₂ = 16, k = 4`: switches `15` and `63`; `K = 4, d = 5`: `3` and `19`).

Proof plan.
* Clamps: for `l < q₁ q₂`, `l / q₂ < q₁` (`Nat.div_lt_iff_lt_mul`), so `(l/q₂) k / q₁ < k` (`Nat.div_lt_iff_lt_mul`)
  and the `min` in `gridBlk` is inactive; similarly `l % q₂ < q₂` and `l K / n < K` for `intBlk`.
* `gridBlk_card`: the block `(A, B)` is contained in `{(l, i) : (l/q₂) k/q₁ = A ∧ (l%q₂) k/q₂ = B}`; map `l ↦ (l/q₂, l%q₂)`
  injectively (`Nat.div_add_mod`) into `S_A × T_B` with `S_A = {a < q₁ : a k/q₁ = A}`; `|S_A| ≤ q₁/k + 1` because its
  elements lie in an interval of length `< q₁/k + 1` (if `a k/q₁ = A` then `A q₁ ≤ a k < (A+1) q₁`, so two elements
  differ by `< q₁/k + 1`: `Nat.lt_div_iff_mul_lt`, or count via `Finset.card_le_card` into `Finset.Ico`).
  Times two for the quadrature bit (`Fintype.card_fin 2`).
* `timeOrder_grid_switches`: `switches_flatMap_bothBits` (`gridBlk` ignores `j.2`) reduces to `List.finRange n` with label
  `g l = gridBlk (l, 0)`. Split `List.finRange (q₁ q₂)` into `q₁` rows of `q₂` consecutive times
  (`List.finRange` = `(List.range q₁).flatMap (row a)` after casting; or induct on the number of rows with
  `switches_append_le` of RereadOBasic). In a row the label is `(A fixed, B(b))` with `B` non-decreasing in `b` and `< k`:
  `switches_le_of_fiber` with `f l = ((l % q₂) k / q₂)` + `switches_mono_le` gives `≤ k - 1`; with one switch per row
  boundary: `q₁ (k - 1) + (q₁ - 1) + 1 ≤ k q₁`.
* `colOrder_grid_switches`: same with columns: in column `b` the label is `(A(a), B fixed)`, `A` non-decreasing in `a`.
* `intBlk_card`: `{l : l K / n = B}` lies in an interval of length `≤ n/K + 1`; times 2.
* `timeOrder_int_switches`: `switches_flatMap_bothBits`, then `switches_mono_le` with `f l = l K / n` (monotone in `l`:
  `Nat.div_le_div_right`, `Nat.mul_le_mul_right`; `List.pairwise_lt_finRange` or `List.Pairwise` of `finRange` by
  `List.pairwise_iff_get`), values `< K`.
* `decOrder_int_switches`: `switches_flatten_le` (RereadOBasic) over the `d` residue sweeps (`List.flatMap` =
  `flatten ∘ map`), each sweep `switches + 1 ≤ K` by the previous argument applied to the filtered list (`List.Pairwise`
  is preserved by `List.filter`: `List.Pairwise.filter`); empty sweeps contribute `1 ≤ K` too. Sum `≤ d K`
  (`List.sum_le_length_nsmul`, `List.length_map`, `List.length_range`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Arithmetic helpers -/

/-- If `A < k`, then `(A + c k) / k = c` and `(A + c k) % k = A`. -/
private theorem key_split (A c k : ℕ) (hk : 0 < k) (hA : A < k) :
    (A + c * k) / k = c ∧ (A + c * k) % k = A := by
  constructor
  · rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hA, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hA]

/-- Two keys `A + c k`, `A' + c' k` with `A, A' < k` are equal only if `A = A'` and `c = c'`. -/
private theorem key_split_eq (A c A' c' k : ℕ) (hk : 0 < k) (hA : A < k) (hA' : A' < k)
    (h : A + c * k = A' + c' * k) : A = A' ∧ c = c' := by
  have h1 := congrArg (fun x => x / k) h
  have h2 := congrArg (fun x => x % k) h
  rw [(key_split A c k hk hA).1, (key_split A' c' k hk hA').1] at h1
  rw [(key_split A c k hk hA).2, (key_split A' c' k hk hA').2] at h2
  exact ⟨h2, h1⟩

/-- Splitting a time `a q + b` with `b < q`. -/
private theorem add_mul_div_mod (a b q : ℕ) (hq : 0 < q) (hb : b < q) :
    (a * q + b) / q = a ∧ (a * q + b) % q = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Counting: the naturals `l < n` with `l K / n = B` are at most `n / K + 1` many. -/
private theorem fiber_card_le (n K B : ℕ) (hK : 0 < K) :
    ((range n).filter (fun l => l * K / n = B)).card ≤ n / K + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = (B * n + K - 1) / K := ⟨_, rfl⟩
  -- `lo` is the least `l` with `B n ≤ l K`
  have hlo1 : B * n ≤ K * lo := by
    have h1 := Nat.div_add_mod (B * n + K - 1) K
    have h2 := Nat.mod_lt (B * n + K - 1) hK
    rw [← hlo] at h1
    generalize K * lo = P at *
    generalize (B * n + K - 1) % K = r at *
    generalize B * n = Q at *
    omega
  have hlo2 : B * n ≤ lo * K := by rw [mul_comm lo K]; exact hlo1
  have hsub : ((range n).filter (fun l => l * K / n = B)) ⊆ Finset.Icc lo (lo + n / K) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    obtain ⟨hln, hB⟩ := hl
    have hge : B * n ≤ l * K := (Nat.le_div_iff_mul_le hn).1 (le_of_eq hB.symm)
    have hlt : l * K < (B + 1) * n := (Nat.div_lt_iff_lt_mul hn).1 (by omega)
    rw [Finset.mem_Icc]
    constructor
    · -- `lo ≤ l`
      have hx : B * n + K - 1 < (l + 1) * K := by
        have e : (l + 1) * K = l * K + K := by ring
        rw [e]
        generalize l * K = P at *
        generalize B * n = Q at *
        omega
      have : lo < l + 1 := by
        rw [hlo]
        exact (Nat.div_lt_iff_lt_mul hK).2 hx
      omega
    · -- `l ≤ lo + n / K`
      have hlo_le : lo ≤ l := by
        have hx : B * n + K - 1 < (l + 1) * K := by
          have e : (l + 1) * K = l * K + K := by ring
          rw [e]
          generalize l * K = P at *
          generalize B * n = Q at *
          omega
        have : lo < l + 1 := by
          rw [hlo]
          exact (Nat.div_lt_iff_lt_mul hK).2 hx
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo_le
      have hd : d * K ≤ n := by
        have e1 : (lo + d) * K = lo * K + d * K := by ring
        have e2 : (B + 1) * n = B * n + n := by ring
        rw [e1, e2] at hlt
        omega
      have : d ≤ n / K := (Nat.le_div_iff_mul_le hK).2 hd
      omega
  calc ((range n).filter (fun l => l * K / n = B)).card
      ≤ (Finset.Icc lo (lo + n / K)).card := Finset.card_le_card hsub
    _ = n / K + 1 := by
      rw [Nat.card_Icc, show lo + n / K + 1 = lo + (n / K + 1) by ring, Nat.add_sub_cancel_left]

/-- The row class `⌊(l / q₂) k / q₁⌋` of a time `l < q₁ q₂` is below `k`. -/
private theorem row_class_lt (q₁ q₂ k l : ℕ) (hk : 0 < k) (hl : l < q₁ * q₂) :
    (l / q₂) * k / q₁ < k := by
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hl)
  have hq₁ : 0 < q₁ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hl)
  have ha : l / q₂ < q₁ := (Nat.div_lt_iff_lt_mul hq₂).2 hl
  rw [Nat.div_lt_iff_lt_mul hq₁]
  nlinarith

/-- The column class `⌊(l % q₂) k / q₂⌋` is below `k`. -/
private theorem grid_B_lt (q₂ k l : ℕ) (hk : 0 < k) (hq₂ : 0 < q₂) :
    (l % q₂) * k / q₂ < k := by
  rw [Nat.div_lt_iff_lt_mul hq₂]
  have := Nat.mod_lt l hq₂
  nlinarith

/-- Identity `l k / q₂ = (l % q₂) k / q₂ + (l / q₂) k`. -/
private theorem grid_split (q₂ k l : ℕ) (hq₂ : 0 < q₂) :
    l * k / q₂ = (l % q₂) * k / q₂ + (l / q₂) * k := by
  have h : l * k = (l % q₂) * k + q₂ * ((l / q₂) * k) := by
    conv_lhs => rw [← Nat.div_add_mod l q₂]
    ring
  rw [h, Nat.add_mul_div_left _ _ hq₂]

/-- Grid blocks depend only on the row class and the column class. -/
private theorem gridBlk_eq_of (m q₁ q₂ k : ℕ) (x y : CIdx m)
    (hA : ((x.1 : ℕ) / q₂) * k / q₁ = ((y.1 : ℕ) / q₂) * k / q₁)
    (hB : ((x.1 : ℕ) % q₂) * k / q₂ = ((y.1 : ℕ) % q₂) * k / q₂) :
    gridBlk m q₁ q₂ k x = gridBlk m q₁ q₂ k y := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show min (((x.1 : ℕ) / q₂) * k / q₁) k = min (((y.1 : ℕ) / q₂) * k / q₁) k
    rw [hA]
  · show min (((x.1 : ℕ) % q₂) * k / q₂) k = min (((y.1 : ℕ) % q₂) * k / q₂) k
    rw [hB]

/-- Grid block of a time `l`, in terms of `l k / q₂` (which determines the row and column class). -/
private theorem grid_fiber (q₂ k l l' : ℕ) (hq₂ : 0 < q₂) (hk : 0 < k)
    (hF : l * k / q₂ = l' * k / q₂) :
    l / q₂ = l' / q₂ ∧ (l % q₂) * k / q₂ = (l' % q₂) * k / q₂ := by
  rw [grid_split q₂ k l hq₂, grid_split q₂ k l' hq₂] at hF
  obtain ⟨h1, h2⟩ := key_split_eq _ _ _ _ k hk (grid_B_lt q₂ k l hk hq₂) (grid_B_lt q₂ k l' hk hq₂) hF
  exact ⟨h2, h1⟩

/-- Column-major key `A + c k`: `A = ⌊(l / q₂) k / q₁⌋` (row class), `c = l % q₂` (column). -/
private def colKey (q₁ q₂ k : ℕ) {m : ℕ} (j : CIdx m) : ℕ :=
  ((j.1 : ℕ) / q₂) * k / q₁ + ((j.1 : ℕ) % q₂) * k

/-- Membership of a time in one column block of `colOrder` gives its position. -/
private theorem colInner_val {m q₂ a b : ℕ} {x : CIdx m}
    (hx : x ∈ (if h : a * q₂ + b < m ^ 3 then bothBits (⟨a * q₂ + b, h⟩ : Fin (m ^ 3)) else [])) :
    (x.1 : ℕ) = a * q₂ + b := by
  split_ifs at hx with h
  · simp only [bothBits, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  · simp at hx

/-- Column-major order: the key `colKey` is monotone along the list and takes values `< k q₂`. -/
private theorem colOrder_colKey_pairwise (m q₁ q₂ k : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hk : 0 < k) :
    (colOrder m q₁ q₂).Pairwise (fun x y : CIdx m => colKey q₁ q₂ k x ≤ colKey q₁ q₂ k y) := by
  unfold colOrder
  rw [List.pairwise_flatMap]
  refine ⟨fun b hb => ?_, List.Pairwise.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ hlt x hx y hy => ?_)
    List.pairwise_lt_range⟩
  · have hb' : b < q₂ := List.mem_range.1 hb
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, List.Pairwise.imp (fun {a₁ a₂} hlt x hx y hy => ?_) List.pairwise_lt_range⟩
    · split_ifs <;> simp [bothBits, colKey]
    · have hx' := colInner_val hx
      have hy' := colInner_val hy
      unfold colKey
      rw [hx', hy', (add_mul_div_mod a₁ b q₂ hq₂ hb').1, (add_mul_div_mod a₁ b q₂ hq₂ hb').2,
        (add_mul_div_mod a₂ b q₂ hq₂ hb').1, (add_mul_div_mod a₂ b q₂ hq₂ hb').2]
      exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right k hlt.le)) _
  · rw [List.mem_flatMap] at hx hy
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨a', _, hya⟩ := hy
    have hb₁' : b₁ < q₂ := List.mem_range.1 hb₁
    have hb₂' : b₂ < q₂ := List.mem_range.1 hb₂
    have hx' := colInner_val hxa
    have hy' := colInner_val hya
    have hA : a * k / q₁ < k := (Nat.div_lt_iff_lt_mul hq₁).2 (by
      have := List.mem_range.1 ha
      nlinarith)
    have hk' : b₁ * k + k ≤ b₂ * k := by
      rw [← add_one_mul]
      exact Nat.mul_le_mul_right k hlt
    have h0 := Nat.zero_le (a' * k / q₁)
    unfold colKey
    rw [hx', hy', (add_mul_div_mod a b₁ q₂ hq₂ hb₁').1, (add_mul_div_mod a b₁ q₂ hq₂ hb₁').2,
      (add_mul_div_mod a' b₂ q₂ hq₂ hb₂').1, (add_mul_div_mod a' b₂ q₂ hq₂ hb₂').2]
    linarith


/-- Along a list, a key `f` that is monotone along the list, takes values `< K` and determines the blocks
gives `switches blk L + 1 ≤ K`. -/
private theorem switches_of_key {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (f : ι → ℕ) (K : ℕ)
    (L : List ι) (hK : 1 ≤ K) (hfib : ∀ a ∈ L, ∀ b ∈ L, f a = f b → blk a = blk b)
    (hmono : L.Pairwise (fun a b => f a ≤ f b)) (hlt : ∀ a ∈ L, f a < K) :
    switches blk L + 1 ≤ K := by
  by_cases hne : L = []
  · simp only [hne, switches_nil]
    omega
  · have h1 := switches_le_of_fiber blk f L hfib
    have h2 := switches_mono_le f L K hne hmono hlt
    omega

/-- Sorted times with the interval block `⌊l K / n⌋`: at most `K` blocks, so `switches + 1 ≤ K`. -/
private theorem int_sorted (m K : ℕ) (hK : 0 < K) (L : List (Fin (m ^ 3))) (hL : L.Pairwise (· < ·)) :
    switches (fun l => intBlk m K (l, 0)) L + 1 ≤ K := by
  refine switches_of_key (fun l : Fin (m ^ 3) => intBlk m K (l, 0))
    (fun l : Fin (m ^ 3) => (l : ℕ) * K / m ^ 3) K L hK ?_ ?_ ?_
  · intro a _ b _ hab
    have hab' : (a : ℕ) * K / m ^ 3 = (b : ℕ) * K / m ^ 3 := hab
    apply Fin.ext
    show min ((a : ℕ) * K / m ^ 3) K = min ((b : ℕ) * K / m ^ 3) K
    rw [hab']
  · exact hL.imp (fun h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h.le))
  · intro a _
    have hpos : 0 < m ^ 3 := lt_of_le_of_lt (Nat.zero_le _) a.isLt
    show (a : ℕ) * K / m ^ 3 < K
    rw [Nat.div_lt_iff_lt_mul hpos]
    nlinarith [a.isLt]

theorem gridBlk_card (m q₁ q₂ k : ℕ) (hq : q₁ * q₂ = m ^ 3) (hk : 1 ≤ k) (b : Fin (k + 1) × Fin (k + 1)) :
    (univ.filter (fun j : CIdx m => gridBlk m q₁ q₂ k j = b)).card ≤ 2 * (q₁ / k + 1) * (q₂ / k + 1) := by
  classical
  have hk0 : 0 < k := hk
  have hS := fiber_card_le q₁ k b.1.val hk0
  have hT := fiber_card_le q₂ k b.2.val hk0
  have hsub : (univ.filter (fun j : CIdx m => gridBlk m q₁ q₂ k j = b)).card ≤
      ((((range q₁).filter (fun a => a * k / q₁ = b.1.val)) ×ˢ
        ((range q₂).filter (fun c => c * k / q₂ = b.2.val))) ×ˢ (univ : Finset (Fin 2))).card := by
    apply Finset.card_le_card_of_injOn (fun j : CIdx m => (((j.1 : ℕ) / q₂, (j.1 : ℕ) % q₂), j.2))
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hlt : (j.1 : ℕ) < q₁ * q₂ := (by rw [hq]; exact j.1.isLt)
      have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hlt)
      have hA : ((j.1 : ℕ) / q₂) * k / q₁ < k := row_class_lt q₁ q₂ k _ hk0 hlt
      have hB : ((j.1 : ℕ) % q₂) * k / q₂ < k := grid_B_lt q₂ k _ hk0 hq₂
      have h1 : min (((j.1 : ℕ) / q₂) * k / q₁) k = b.1.val :=
        congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.1.val) hj
      have h2 : min (((j.1 : ℕ) % q₂) * k / q₂) k = b.2.val :=
        congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.2.val) hj
      rw [min_eq_left hA.le] at h1
      rw [min_eq_left hB.le] at h2
      have ha : (j.1 : ℕ) / q₂ < q₁ := (Nat.div_lt_iff_lt_mul hq₂).2 hlt
      have hc : (j.1 : ℕ) % q₂ < q₂ := Nat.mod_lt _ hq₂
      simp [Finset.mem_product, ha, hc, h1, h2]
    · intro j _ j' _ hjj
      simp only [Prod.mk.injEq] at hjj
      obtain ⟨⟨ha, hc⟩, hbit⟩ := hjj
      refine Prod.ext (Fin.ext ?_) hbit
      calc (j.1 : ℕ) = q₂ * ((j.1 : ℕ) / q₂) + (j.1 : ℕ) % q₂ := (Nat.div_add_mod _ _).symm
        _ = q₂ * ((j'.1 : ℕ) / q₂) + (j'.1 : ℕ) % q₂ := by rw [ha, hc]
        _ = (j'.1 : ℕ) := Nat.div_add_mod _ _
  refine le_trans hsub ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ (q₁ / k + 1) * (q₂ / k + 1) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hT)
    _ = 2 * (q₁ / k + 1) * (q₂ / k + 1) := by ring

theorem timeOrder_grid_switches (m q₁ q₂ k : ℕ) (hm : 1 ≤ m) (hq : q₁ * q₂ = m ^ 3) (hk : 1 ≤ k) :
    switches (gridBlk m q₁ q₂ k) (timeOrder m) + 1 ≤ k * q₁ := by
  have hk0 : 0 < k := hk
  have hpos : 0 < q₁ * q₂ := by rw [hq]; exact pow_pos (by omega) 3
  have hq₁ : 0 < q₁ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hpos)
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hpos)
  unfold timeOrder
  rw [switches_flatMap_bothBits (gridBlk m q₁ q₂ k) (fun _ => rfl)]
  refine switches_of_key (fun l : Fin (m ^ 3) => gridBlk m q₁ q₂ k (l, 0))
    (fun l : Fin (m ^ 3) => (l : ℕ) * k / q₂) (k * q₁) (List.finRange (m ^ 3))
    (by have := Nat.mul_pos hk0 hq₁; omega) ?_ ?_ ?_
  · intro a _ b _ hab
    have hab' : (a : ℕ) * k / q₂ = (b : ℕ) * k / q₂ := hab
    obtain ⟨h1, h2⟩ := grid_fiber q₂ k a b hq₂ hk0 hab'
    exact gridBlk_eq_of m q₁ q₂ k (a, 0) (b, 0) (by dsimp only; rw [h1]) h2
  · exact (List.pairwise_lt_finRange _).imp (fun h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h.le))
  · intro a _
    show (a : ℕ) * k / q₂ < k * q₁
    have hlt : (a : ℕ) < q₁ * q₂ := (by rw [hq]; exact a.isLt)
    rw [Nat.div_lt_iff_lt_mul hq₂]
    nlinarith

theorem colOrder_grid_switches (m q₁ q₂ k : ℕ) (hm : 1 ≤ m) (hq : q₁ * q₂ = m ^ 3) (hk : 1 ≤ k) :
    switches (gridBlk m q₁ q₂ k) (colOrder m q₁ q₂) + 1 ≤ k * q₂ := by
  have hk0 : 0 < k := hk
  have hpos : 0 < q₁ * q₂ := by rw [hq]; exact pow_pos (by omega) 3
  have hq₁ : 0 < q₁ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hpos)
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hpos)
  refine switches_of_key (gridBlk m q₁ q₂ k) (colKey q₁ q₂ k) (k * q₂) (colOrder m q₁ q₂)
    (by have := Nat.mul_pos hk0 hq₂; omega) ?_ (colOrder_colKey_pairwise m q₁ q₂ k hq₁ hq₂ hk0) ?_
  · intro a _ b _ hab
    have hal : (a.1 : ℕ) < q₁ * q₂ := (by rw [hq]; exact a.1.isLt)
    have hbl : (b.1 : ℕ) < q₁ * q₂ := (by rw [hq]; exact b.1.isLt)
    have hA := row_class_lt q₁ q₂ k _ hk0 hal
    have hB := row_class_lt q₁ q₂ k _ hk0 hbl
    have hab' : colKey q₁ q₂ k a = colKey q₁ q₂ k b := hab
    unfold colKey at hab'
    obtain ⟨h1, h2⟩ := key_split_eq _ _ _ _ k hk0 hA hB hab'
    exact gridBlk_eq_of m q₁ q₂ k a b h1 (by rw [h2])
  · intro a _
    have hal : (a.1 : ℕ) < q₁ * q₂ := (by rw [hq]; exact a.1.isLt)
    have hA := row_class_lt q₁ q₂ k _ hk0 hal
    have hc : (a.1 : ℕ) % q₂ + 1 ≤ q₂ := Nat.mod_lt _ hq₂
    show colKey q₁ q₂ k a < k * q₂
    unfold colKey
    nlinarith [Nat.mul_le_mul_right k hc]

theorem intBlk_card (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) (b : Fin (K + 1)) :
    (univ.filter (fun j : CIdx m => intBlk m K j = b)).card ≤ 2 * (m ^ 3 / K + 1) := by
  classical
  have hK0 : 0 < K := hK
  have hS := fiber_card_le (m ^ 3) K b.val hK0
  have hsub : (univ.filter (fun j : CIdx m => intBlk m K j = b)).card ≤
      (((range (m ^ 3)).filter (fun l => l * K / m ^ 3 = b.val)) ×ˢ (univ : Finset (Fin 2))).card := by
    apply Finset.card_le_card_of_injOn (fun j : CIdx m => ((j.1 : ℕ), j.2))
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have h1 : min ((j.1 : ℕ) * K / m ^ 3) K = b.val := congrArg Fin.val hj
      have hpos : 0 < m ^ 3 := lt_of_le_of_lt (Nat.zero_le _) j.1.isLt
      have hlt : (j.1 : ℕ) * K / m ^ 3 < K := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        nlinarith [j.1.isLt]
      rw [min_eq_left hlt.le] at h1
      simp [Finset.mem_product, h1, j.1.isLt]
    · intro j _ j' _ hjj
      simp only [Prod.mk.injEq] at hjj
      exact Prod.ext (Fin.ext hjj.1) hjj.2
  refine le_trans hsub ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ (m ^ 3 / K + 1) * 2 := Nat.mul_le_mul_right _ hS
    _ = 2 * (m ^ 3 / K + 1) := by ring

theorem timeOrder_int_switches (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    switches (intBlk m K) (timeOrder m) + 1 ≤ K := by
  unfold timeOrder
  rw [switches_flatMap_bothBits (intBlk m K) (fun _ => rfl)]
  exact int_sorted m K (by omega) _ (List.pairwise_lt_finRange _)

/-- The residue sweep `r` of the decimation order: the times `≡ r (mod d)` in increasing order. -/
private def decBlock (m d r : ℕ) : List (CIdx m) :=
  ((List.finRange (m ^ 3)).filter (fun l : Fin (m ^ 3) => (l : ℕ) % d = r)).flatMap bothBits

theorem decOrder_int_switches (m K d : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) (hd : 1 ≤ d) :
    switches (intBlk m K) (decOrder m d) + 1 ≤ d * K := by
  have hdec : decOrder m d = ((List.range d).map (decBlock m d)).flatten := by
    unfold decOrder decBlock
    rfl
  have hne : (List.range d).map (decBlock m d) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  rw [hdec]
  refine le_trans (switches_flatten_le (intBlk m K) _ hne) ?_
  have hbound : ∀ L ∈ (List.range d).map (decBlock m d), switches (intBlk m K) L + 1 ≤ K := by
    intro L hL
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hL
    unfold decBlock
    rw [switches_flatMap_bothBits (intBlk m K) (fun _ => rfl)]
    exact int_sorted m K (by omega) _ (List.Pairwise.filter _ (List.pairwise_lt_finRange _))
  have hs := List.sum_le_length_nsmul (((List.range d).map (decBlock m d)).map
    (fun L => switches (intBlk m K) L + 1)) K (by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
      exact hbound L hL)
  simp only [List.length_map, List.length_range, smul_eq_mul] at hs
  exact hs

end GwExponent.Algebra
