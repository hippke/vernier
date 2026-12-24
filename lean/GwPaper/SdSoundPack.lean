-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdSoundBins
import GwPaper.SdSumLemmas

/-!
# Sd: interval packing from the shell-start test (package)

`sdCheckPackBin wCap bin` checks the load only at the shell starts `v = r.a`, `r ∈ bin`. For an arbitrary
cut `v`, let `a* = max {r.a : r ∈ bin, r.a ≤ v ≤ r.b}` (attained by some edge `r*`). Every edge covering `v`
also covers `a*` (`r.a ≤ a* ≤ v ≤ r.b`), and weights are nonnegative, so `load v ≤ load a* ≤ wCap`.
If no edge covers `v` the load is `0 ≤ wCap`.

Proof plans:
* `sd_pack_bin`: if `bin.filter (covers v)` is empty, the sum is `0` (`List.sum_eq_zero`/`simp`). Otherwise
  pick `r*` maximising `r.a` in that filtered list (`List.argmax`/`List.exists_max_image`, or
  `Finset.exists_max_image` on `bin.toFinset`); from `sdCheckPackBin` (`List.all_eq_true`, `Nat.ble_eq`,
  `sdSumN_eq`) the load at `r*.a` is `≤ wCap`; compare the two sums termwise:
  `List.sum_le_sum`-type monotonicity of `(bin.map g₁).sum ≤ (bin.map g₂).sum` from `g₁ ≤ g₂` pointwise
  (`List.sum_le_sum` with `List.Forall₂` or `List.sum_map_le_sum_map`), with
  `g₁ r = if covers v r then wN else 0`, `g₂ r = if covers r*.a r then wN else 0`.
  Casting to `ℝ`: `sdSumN_cast`.
* `sd_pack_flat`: `sdCheckBins_bin` gives the bin of index `i`; the filter by `r.i = i ∧ covers v` of the
  concatenation is the filter by `covers v` of that bin (`List.filter_filter`, `Bool.and_comm`); apply
  `sd_pack_bin`.
-/

namespace GwPaper.Sg

private theorem sdpack_filter_sum (l : List SdEdge) (p : SdEdge → Bool) :
    ((l.filter p).map (fun r => (r.wN : ℝ))).sum = (l.map (fun r => if p r then (r.wN : ℝ) else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp [hx, ih]
    · simp [hx, ih]

theorem sd_pack_bin {wCap : ℕ} {bin : List SdEdge} (h : sdCheckPackBin wCap bin = true) (v : ℕ) :
    ((bin.filter (fun r => Nat.ble r.a v && Nat.ble v r.b)).map (fun r => (r.wN : ℝ))).sum ≤ wCap := by
  set L := bin.filter (fun r => Nat.ble r.a v && Nat.ble v r.b) with hL
  by_cases hne : L = []
  · rw [hne]; simp
  · classical
    have hne' : L.toFinset.Nonempty := by
      rcases L with _ | ⟨x, xs⟩
      · exact absurd rfl hne
      · exact ⟨x, by simp⟩
    obtain ⟨rs, hrsL', hmax'⟩ := Finset.exists_max_image L.toFinset (fun r : SdEdge => r.a) hne'
    have hrsL : rs ∈ L := List.mem_toFinset.1 hrsL'
    have hmax : ∀ b ∈ L, b.a ≤ rs.a := fun b hb => hmax' b (List.mem_toFinset.2 hb)
    have hrsbin : rs ∈ bin := (List.mem_filter.1 hrsL).1
    have hrscov : Nat.ble rs.a v && Nat.ble v rs.b = true := (List.mem_filter.1 hrsL).2
    simp only [Bool.and_eq_true, Nat.ble_eq] at hrscov
    have hpack : Nat.ble (sdSumN (fun r' : SdEdge => if Nat.ble r'.a rs.a && Nat.ble rs.a r'.b then r'.wN else 0) bin) wCap = true := by
      simp only [sdCheckPackBin, List.all_eq_true] at h
      exact h rs hrsbin
    rw [Nat.ble_eq] at hpack
    have hcast : ((sdSumN (fun r' : SdEdge => if Nat.ble r'.a rs.a && Nat.ble rs.a r'.b then r'.wN else 0) bin : ℕ) : ℝ) ≤ wCap := by
      exact_mod_cast hpack
    rw [sdSumN_cast] at hcast
    refine le_trans ?_ hcast
    rw [hL, sdpack_filter_sum]
    apply List.sum_le_sum
    intro r hr
    by_cases hc : (Nat.ble r.a v && Nat.ble v r.b) = true
    · have hrL : r ∈ L := List.mem_filter.2 ⟨hr, hc⟩
      have hle := hmax r hrL
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      have h2 : (Nat.ble r.a rs.a && Nat.ble rs.a r.b) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq]
        omega
      simp [hc.1, hc.2, h2]
    · have : (if (Nat.ble r.a v && Nat.ble v r.b) = true then (r.wN : ℝ) else 0) = 0 := by simp [hc]
      simp only [this]
      split_ifs <;> simp

theorem sd_pack_flat {c : SdCert} {i₀ : ℕ} {bins : List (List SdEdge)}
    (h : sdCheckBins c i₀ bins = true) (i v : ℕ) :
    ((bins.flatten.filter (fun r => Nat.beq r.i i && (Nat.ble r.a v && Nat.ble v r.b))).map
      (fun r => (r.wN : ℝ))).sum ≤ c.wCap := by
  obtain ⟨bin, hp, _, hf⟩ := sdCheckBins_bin h i
  have : bins.flatten.filter (fun r => Nat.beq r.i i && (Nat.ble r.a v && Nat.ble v r.b))
      = bin.filter (fun r => Nat.ble r.a v && Nat.ble v r.b) := by
    rw [← hf, List.filter_filter]
    apply List.filter_congr
    intro r _
    simp only [Bool.and_comm]
  rw [this]
  exact sd_pack_bin hp v

end GwPaper.Sg
