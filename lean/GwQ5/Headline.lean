-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ5.HParts0
import GwQ5.HParts1
import GwQ5.HParts2
import GwQ5.HParts3
import GwQ5.HParts4
import GwQ5.HParts5
import GwQ5.HParts6
import GwQ5.HParts7
import GwQ5.HParts8
import GwQ5.HParts9

/-!
# Q5 headline: Q1's `q1_certified` (D = 145.263, M = 200000, J = 150) without its hypothesis

`hcert_kernel` is exactly the hypothesis `hcert` of `GwQ1.q1_certified`; it is proved from the 200
kernel-checked blocks `hp0 … hp199` and the soundness theorems (`Bnd_lowerG`, `sum_blocks`, `sumR_eq`).
-/

open Real Finset GwQ1 MeasureTheory
open scoped ENNReal

set_option exponentiation.threshold 2048

namespace GwQ5

theorem hparts_ok : ∀ i < 200, Nat.ble (LpH i) (sumR (nodeValG 131400000000 2344593241 200000 150) (1000 * i) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact hp0
  | 1, _ => exact hp1
  | 2, _ => exact hp2
  | 3, _ => exact hp3
  | 4, _ => exact hp4
  | 5, _ => exact hp5
  | 6, _ => exact hp6
  | 7, _ => exact hp7
  | 8, _ => exact hp8
  | 9, _ => exact hp9
  | 10, _ => exact hp10
  | 11, _ => exact hp11
  | 12, _ => exact hp12
  | 13, _ => exact hp13
  | 14, _ => exact hp14
  | 15, _ => exact hp15
  | 16, _ => exact hp16
  | 17, _ => exact hp17
  | 18, _ => exact hp18
  | 19, _ => exact hp19
  | 20, _ => exact hp20
  | 21, _ => exact hp21
  | 22, _ => exact hp22
  | 23, _ => exact hp23
  | 24, _ => exact hp24
  | 25, _ => exact hp25
  | 26, _ => exact hp26
  | 27, _ => exact hp27
  | 28, _ => exact hp28
  | 29, _ => exact hp29
  | 30, _ => exact hp30
  | 31, _ => exact hp31
  | 32, _ => exact hp32
  | 33, _ => exact hp33
  | 34, _ => exact hp34
  | 35, _ => exact hp35
  | 36, _ => exact hp36
  | 37, _ => exact hp37
  | 38, _ => exact hp38
  | 39, _ => exact hp39
  | 40, _ => exact hp40
  | 41, _ => exact hp41
  | 42, _ => exact hp42
  | 43, _ => exact hp43
  | 44, _ => exact hp44
  | 45, _ => exact hp45
  | 46, _ => exact hp46
  | 47, _ => exact hp47
  | 48, _ => exact hp48
  | 49, _ => exact hp49
  | 50, _ => exact hp50
  | 51, _ => exact hp51
  | 52, _ => exact hp52
  | 53, _ => exact hp53
  | 54, _ => exact hp54
  | 55, _ => exact hp55
  | 56, _ => exact hp56
  | 57, _ => exact hp57
  | 58, _ => exact hp58
  | 59, _ => exact hp59
  | 60, _ => exact hp60
  | 61, _ => exact hp61
  | 62, _ => exact hp62
  | 63, _ => exact hp63
  | 64, _ => exact hp64
  | 65, _ => exact hp65
  | 66, _ => exact hp66
  | 67, _ => exact hp67
  | 68, _ => exact hp68
  | 69, _ => exact hp69
  | 70, _ => exact hp70
  | 71, _ => exact hp71
  | 72, _ => exact hp72
  | 73, _ => exact hp73
  | 74, _ => exact hp74
  | 75, _ => exact hp75
  | 76, _ => exact hp76
  | 77, _ => exact hp77
  | 78, _ => exact hp78
  | 79, _ => exact hp79
  | 80, _ => exact hp80
  | 81, _ => exact hp81
  | 82, _ => exact hp82
  | 83, _ => exact hp83
  | 84, _ => exact hp84
  | 85, _ => exact hp85
  | 86, _ => exact hp86
  | 87, _ => exact hp87
  | 88, _ => exact hp88
  | 89, _ => exact hp89
  | 90, _ => exact hp90
  | 91, _ => exact hp91
  | 92, _ => exact hp92
  | 93, _ => exact hp93
  | 94, _ => exact hp94
  | 95, _ => exact hp95
  | 96, _ => exact hp96
  | 97, _ => exact hp97
  | 98, _ => exact hp98
  | 99, _ => exact hp99
  | 100, _ => exact hp100
  | 101, _ => exact hp101
  | 102, _ => exact hp102
  | 103, _ => exact hp103
  | 104, _ => exact hp104
  | 105, _ => exact hp105
  | 106, _ => exact hp106
  | 107, _ => exact hp107
  | 108, _ => exact hp108
  | 109, _ => exact hp109
  | 110, _ => exact hp110
  | 111, _ => exact hp111
  | 112, _ => exact hp112
  | 113, _ => exact hp113
  | 114, _ => exact hp114
  | 115, _ => exact hp115
  | 116, _ => exact hp116
  | 117, _ => exact hp117
  | 118, _ => exact hp118
  | 119, _ => exact hp119
  | 120, _ => exact hp120
  | 121, _ => exact hp121
  | 122, _ => exact hp122
  | 123, _ => exact hp123
  | 124, _ => exact hp124
  | 125, _ => exact hp125
  | 126, _ => exact hp126
  | 127, _ => exact hp127
  | 128, _ => exact hp128
  | 129, _ => exact hp129
  | 130, _ => exact hp130
  | 131, _ => exact hp131
  | 132, _ => exact hp132
  | 133, _ => exact hp133
  | 134, _ => exact hp134
  | 135, _ => exact hp135
  | 136, _ => exact hp136
  | 137, _ => exact hp137
  | 138, _ => exact hp138
  | 139, _ => exact hp139
  | 140, _ => exact hp140
  | 141, _ => exact hp141
  | 142, _ => exact hp142
  | 143, _ => exact hp143
  | 144, _ => exact hp144
  | 145, _ => exact hp145
  | 146, _ => exact hp146
  | 147, _ => exact hp147
  | 148, _ => exact hp148
  | 149, _ => exact hp149
  | 150, _ => exact hp150
  | 151, _ => exact hp151
  | 152, _ => exact hp152
  | 153, _ => exact hp153
  | 154, _ => exact hp154
  | 155, _ => exact hp155
  | 156, _ => exact hp156
  | 157, _ => exact hp157
  | 158, _ => exact hp158
  | 159, _ => exact hp159
  | 160, _ => exact hp160
  | 161, _ => exact hp161
  | 162, _ => exact hp162
  | 163, _ => exact hp163
  | 164, _ => exact hp164
  | 165, _ => exact hp165
  | 166, _ => exact hp166
  | 167, _ => exact hp167
  | 168, _ => exact hp168
  | 169, _ => exact hp169
  | 170, _ => exact hp170
  | 171, _ => exact hp171
  | 172, _ => exact hp172
  | 173, _ => exact hp173
  | 174, _ => exact hp174
  | 175, _ => exact hp175
  | 176, _ => exact hp176
  | 177, _ => exact hp177
  | 178, _ => exact hp178
  | 179, _ => exact hp179
  | 180, _ => exact hp180
  | 181, _ => exact hp181
  | 182, _ => exact hp182
  | 183, _ => exact hp183
  | 184, _ => exact hp184
  | 185, _ => exact hp185
  | 186, _ => exact hp186
  | 187, _ => exact hp187
  | 188, _ => exact hp188
  | 189, _ => exact hp189
  | 190, _ => exact hp190
  | 191, _ => exact hp191
  | 192, _ => exact hp192
  | 193, _ => exact hp193
  | 194, _ => exact hp194
  | 195, _ => exact hp195
  | 196, _ => exact hp196
  | 197, _ => exact hp197
  | 198, _ => exact hp198
  | 199, _ => exact hp199
  | n + 200, h => exact absurd h (by omega)

lemma Rdepth_Dcert : Rdepth Dcert * 5 / 32 = ((131400000000 : ℕ) : ℝ) / ((2344593241 : ℕ) : ℝ) := by
  unfold Rdepth Dcert; norm_num

theorem nodes_geH : (LtotH : ℝ) ≤ ∑ k ∈ range 200000, ((nodeValG 131400000000 2344593241 200000 150 k : ℕ) : ℝ) := by
  have hb := sum_blocks (fun k => ((nodeValG 131400000000 2344593241 200000 150 k : ℕ) : ℝ)) 1000 200
  rw [show 1000 * 200 = 200000 from rfl] at hb
  have ht : (LtotH : ℝ) = ∑ i ∈ range 200, (LpH i : ℝ) := by
    rw [← LtotH_eq, sumR_eq]; push_cast; simp
  rw [ht, hb]
  refine sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (hparts_ok i (mem_range.1 hi))
  rw [sumR_eq] at h
  exact_mod_cast h

/-- **The hypothesis `hcert` of `GwQ1.q1_certified`, proved** (kernel evaluation + soundness). -/
theorem hcert_kernel : (9 / 10 : ℝ) ≤
    (∑ k ∈ Finset.range 200000, Bnd 150 tThr (lamOf Dcert (k / (200000 : ℕ)))) / (200000 : ℕ) := by
  set S : ℝ := (sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ) with hSdef
  set l : ℝ := (Lfix : ℝ) / 2 ^ 128 with hl
  have hB : ∀ k ∈ range 200000, l * (617963 / 10000 + ((nodeValG 131400000000 2344593241 200000 150 k : ℕ) : ℝ) / S) ≤
      Bnd 150 tThr (lamOf Dcert ((k : ℝ) / ((200000 : ℕ) : ℝ))) :=
    fun k _ => Bnd_lowerG Dcert 131400000000 2344593241 200000 150 k (by norm_num) (by norm_num) Rdepth_Dcert
  have hsum := sum_le_sum hB
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, ← sum_div, nsmul_eq_mul] at hsum
  have hS : (0 : ℝ) < S := by
    have := sP_pos
    rw [hSdef]; positivity
  have hl0 : (0 : ℝ) ≤ l := by rw [hl]; positivity
  have hnum : (9 / 10 : ℝ) * ((200000 : ℕ) : ℝ) ≤
      l * (((200000 : ℕ) : ℝ) * (617963 / 10000) + (LtotH : ℝ) / S) := by
    rw [hl, hSdef, sP_eq]; unfold Lfix LtotH; norm_num
  have h3 : l * (((200000 : ℕ) : ℝ) * (617963 / 10000) + (LtotH : ℝ) / S) ≤
      l * (((200000 : ℕ) : ℝ) * (617963 / 10000) +
        (∑ k ∈ range 200000, ((nodeValG 131400000000 2344593241 200000 150 k : ℕ) : ℝ)) / S) :=
    mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right nodes_geH hS.le]) hl0
  rw [le_div_iff₀ (by norm_num)]
  exact hnum.trans (h3.trans hsum)

/-- **Q1's headline instance, hypothesis-free**: `GwQ1.q1_certified` (D = 145.263, exact max law,
`N = 4.1177e22`, `α = 0.01`, power `≥ 0.9`) with its numerical hypothesis discharged. -/
theorem q1_certified_headline_kernel :
    nullLaw Ncells (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPower Ncells (145263 / 1000) (maxTest Ncells tThr) :=
  q1_certified hcert_kernel

end GwQ5
