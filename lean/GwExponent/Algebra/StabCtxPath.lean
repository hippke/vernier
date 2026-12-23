-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabWalk
import GwExponent.Algebra.StabInterp

/-!
# Contexts along a unique path (package `StabCtxPath`, STABLE Thm 3.1 (iv): "Q_v = coef(γ_v) Π_t b_t is a single product")

Under `TFC`, for a full down-path whose visited gates all have formal degree `> k0`, the context of its end gate is the product of the
siblings along the path (the `+` coefficients are 1 in the `Circ` model).

Proof plan. Reverse induction on the path (`List.reverseRecOn` or induction on `ρ` generalised to start at any gate with an outer factor):
for `ρ = []` the end gate is the output gate `v`; `fanout C v ≤ 1` and the output use give no gate use, so all `loc C t v = 0` for `t > v`
(`isRef v = 0` in every later gate: a nonzero term would add `1` to `fanout`), and `stab_ctx_eq` gives `ctx C v = 1 = sibProd`.
Step: the last step goes from `t` to `v` through slot `s`; `fanout C v ≤ 1` makes this the only use, so `ctx C v = loc C t v · ctx C t`
with `loc C t v = 1` (`add`) or the sibling (`mul`); the prefix ends at `t` (`walk` of `dropLast`), and `sibProd` of `ρ` is
`sibProd` of the prefix times the last sibling (`sibProd` unfolds from the root; prove the snoc formula by induction).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Use count of gate `g` by the gate at position `s` (0 if `s` is not a later gate). -/
abbrev spUse (C : Circuit ι) (g s : ℕ) : ℕ :=
  if g < s then (match C.gates[s]? with | some G => gateRefs g G | none => 0) else 0

/-- Fan-out unfolded: uses by later gates plus the output use. -/
theorem sp_fanout_eq (C : Circuit ι) (g : ℕ) : fanout C g =
    (∑ s ∈ range C.size, spUse C g s) + (if g < C.size then isRef g C.out else 0) := rfl

/-- A gate with no use of `g` has zero local derivative with respect to `g`. -/
theorem sp_loc_zero (C : Circuit ι) (t g : ℕ) (h : ∀ G, C.gates[t]? = some G → gateRefs g G = 0) :
    loc C t g = 0 := by
  unfold loc
  rcases hG : C.gates[t]? with _ | G
  · simp
  · have := h G hG
    cases G with
    | add a b =>
      simp only [gateRefs] at this
      have ha : isRef g a = 0 := by omega
      have hb : isRef g b = 0 := by omega
      simp [ha, hb]
    | mul a b =>
      simp only [gateRefs] at this
      have ha : isRef g a = 0 := by omega
      have hb : isRef g b = 0 := by omega
      simp [ha, hb]

/-- A later gate `t` with no use of `g` (`spUse` zero) gives `loc t g = 0`. -/
theorem sp_loc_zero_of_use (C : Circuit ι) (g t : ℕ) (hgt : g < t) (h : spUse C g t = 0) :
    loc C t g = 0 := by
  apply sp_loc_zero
  intro G hG
  unfold spUse at h
  rw [if_pos hgt, hG] at h
  exact h

/-- If gate `k` is the only use of gate `g` (fan-out at most one), then `Q_g = loc_{k,g} Q_k`. -/
theorem sp_ctx_one_use (C : Circuit ι) {g k : ℕ} (hgk : g < k) (hk : k < C.size)
    (hf : fanout C g ≤ 1) (G : Gate ι) (hG : C.gates[k]? = some G) (hu : 1 ≤ gateRefs g G) :
    ctx C g = loc C k g * ctx C k := by
  have hkmem : k ∈ range C.size := Finset.mem_range.2 hk
  have hfe := sp_fanout_eq C g
  have hsplit := Finset.add_sum_erase (range C.size) (fun s => spUse C g s) hkmem
  have hkterm : spUse C g k = gateRefs g G := by
    unfold spUse; rw [if_pos hgk, hG]
  have hout : (if g < C.size then isRef g C.out else 0) = 0 := by omega
  have hs : (∑ s ∈ (range C.size).erase k, spUse C g s) = 0 := by
    omega
  have hout' : (if g < C.size then ((isRef g C.out : ℕ) : MvPolynomial ι ℝ) else 0) = 0 := by
    split_ifs at hout ⊢ with h
    · simp [hout]
    · rfl
  rw [stab_ctx_eq, hout', zero_add, Finset.sum_eq_single k]
  · intro t ht hne
    have htI := Finset.mem_Ioo.1 ht
    have hmem : t ∈ range C.size := Finset.mem_range.2 htI.2
    have h1 : spUse C g t ≤ ∑ s ∈ (range C.size).erase k, spUse C g s :=
      Finset.single_le_sum (f := fun s => spUse C g s) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hne, hmem⟩)
    have hz : loc C t g = 0 := sp_loc_zero_of_use C g t htI.1 (by omega)
    rw [hz, zero_mul]
  · intro h; exact absurd (Finset.mem_Ioo.2 ⟨hgk, hk⟩) h

/-- The context of the output gate is `1` when it is the only use (fan-out at most one). -/
theorem sp_ctx_out (C : Circuit ι) {k : ℕ} (hout : C.out = .gate k) (hk : k < C.size)
    (hf : fanout C k ≤ 1) : ctx C k = 1 := by
  have hfe := sp_fanout_eq C k
  have hisr : isRef k C.out = 1 := by rw [hout]; simp [isRef]
  rw [if_pos hk, hisr] at hfe
  have hs : (∑ s ∈ range C.size, spUse C k s) = 0 := by
    omega
  have h0 : ∑ t ∈ Ioo k C.size, loc C t k * ctx C t = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have htI := Finset.mem_Ioo.1 ht
    have h1 : spUse C k t ≤ ∑ s ∈ range C.size, spUse C k s :=
      Finset.single_le_sum (f := fun s => spUse C k s) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 htI.2)
    rw [sp_loc_zero_of_use C k t htI.1 (by omega), zero_mul]
  rw [stab_ctx_eq, if_pos hk, hisr, h0, add_zero, Nat.cast_one]

/-- Unfolding of the down-path walk at an addition gate. -/
theorem sp_walk_add (C : Circuit ι) (s : Bool) (ρ : List Bool) (pos k : ℕ) (a b : Opd ι)
    (h : C.gates[k]? = some (.add a b)) (hkp : k < pos) :
    walk C (s :: ρ) pos (.gate k) = k :: walk C ρ k (if s then b else a) := by
  simp [walk, hkp, h]

/-- Unfolding of the down-path walk at a product gate. -/
theorem sp_walk_mul (C : Circuit ι) (s : Bool) (ρ : List Bool) (pos k : ℕ) (a b : Opd ι)
    (h : C.gates[k]? = some (.mul a b)) (hkp : k < pos) :
    walk C (s :: ρ) pos (.gate k) = k :: walk C ρ k (if s then b else a) := by
  simp [walk, hkp, h]

/-- Unfolding of the sibling product at an addition gate (no sibling factor). -/
theorem sp_sib_add (C : Circuit ι) (s : Bool) (ρ : List Bool) (pos k : ℕ) (a b : Opd ι)
    (h : C.gates[k]? = some (.add a b)) (hkp : k < pos) :
    sibProd C (s :: ρ) pos (.gate k) = sibProd C ρ k (if s then b else a) := by
  simp [sibProd, hkp, h]

/-- Unfolding of the sibling product at a product gate (the other operand is the sibling). -/
theorem sp_sib_mul (C : Circuit ι) (s : Bool) (ρ : List Bool) (pos k : ℕ) (a b : Opd ι)
    (h : C.gates[k]? = some (.mul a b)) (hkp : k < pos) :
    sibProd C (s :: ρ) pos (.gate k) = (if s then opdP C k a else opdP C k b) * sibProd C ρ k (if s then b else a) := by
  simp [sibProd, hkp, h]

/-- A variable operand has an empty walk. -/
theorem sp_walk_var (C : Circuit ι) (ρ : List Bool) (pos : ℕ) (i : ι) : walk C ρ pos (.var i) = [] := by
  cases ρ <;> simp [walk]

/-- A constant operand has an empty walk. -/
theorem sp_walk_const (C : Circuit ι) (ρ : List Bool) (pos : ℕ) (x : ℝ) : walk C ρ pos (.const x) = [] := by
  cases ρ <;> simp [walk]

/-- A reference to a gate not before the read position has an empty walk. -/
theorem sp_walk_not_lt (C : Circuit ι) (ρ : List Bool) (pos g : ℕ) (h : ¬ g < pos) :
    walk C ρ pos (.gate g) = [] := by
  cases ρ <;> simp [walk, h]

/-- Local derivative at an addition gate with a single use is `1`. -/
theorem sp_loc_add (C : Circuit ι) (k g : ℕ) (a b : Opd ι) (h : C.gates[k]? = some (.add a b))
    (hsum : isRef g a + isRef g b = 1) : loc C k g = 1 := by
  unfold loc
  rw [h]
  simp only
  rw [← Nat.cast_add, hsum, Nat.cast_one]

/-- Local derivative at a product gate whose first operand is the use: the second operand. -/
theorem sp_loc_mul_left (C : Circuit ι) (k g : ℕ) (a b : Opd ι) (h : C.gates[k]? = some (.mul a b))
    (ha : a = .gate g) (hb : isRef g b = 0) : loc C k g = opdP C k b := by
  subst ha
  unfold loc
  rw [h]
  dsimp only
  rw [hb]
  simp [isRef]

/-- Local derivative at a product gate whose second operand is the use: the first operand. -/
theorem sp_loc_mul_right (C : Circuit ι) (k g : ℕ) (a b : Opd ι) (h : C.gates[k]? = some (.mul a b))
    (hb : b = .gate g) (ha : isRef g a = 0) : loc C k g = opdP C k a := by
  subst hb
  unfold loc
  rw [h]
  dsimp only
  rw [ha]
  simp [isRef]

/-- The start gate of a walk is its first visited gate. -/
theorem sp_walk_head_mem (C : Circuit ι) (ρ : List Bool) (pos g : ℕ) (h : g < pos) :
    g ∈ walk C ρ pos (.gate g) := by
  cases ρ <;> simp [walk, h]

/-- The last element of a nonempty tail is the last element of the list. -/
theorem sp_getLast_cons (k : ℕ) (w : List ℕ) (hw : w ≠ []) : (k :: w).getLast? = w.getLast? := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x xs => simp

/-- Membership in `Vset` gives the range and the degree bound. -/
theorem sp_vset_mem {k0 : ℕ} {C : Circuit ι} {g : ℕ} (h : g ∈ Vset C k0) : g < C.size ∧ k0 < fdeg C g := by
  simp only [Vset, Finset.mem_filter, Finset.mem_range] at h
  exact h

/-- Under fan-out at most one, a single gate has at most one use of `g`. -/
theorem sp_gateRefs_le (C : Circuit ι) {g k : ℕ} (hgk : g < k) (hk : k < C.size) (G : Gate ι)
    (hG : C.gates[k]? = some G) (hf : fanout C g ≤ 1) : gateRefs g G ≤ 1 := by
  have hmem : k ∈ range C.size := Finset.mem_range.2 hk
  have h1 : spUse C g k ≤ ∑ s ∈ range C.size, spUse C g s :=
    Finset.single_le_sum (f := fun s => spUse C g s) (fun _ _ => Nat.zero_le _) hmem
  have h2 : spUse C g k = gateRefs g G := by
    unfold spUse; rw [if_pos hgk, hG]
  have h3 := sp_fanout_eq C g
  omega

/-- Main induction: the context of the end of a down-path is the sibling product times the context of its start. -/
theorem sp_path_gen (C : Circuit ι) (k0 : ℕ) (hTF : TFC C k0) (ρ : List Bool) : ∀ (pos k v : ℕ),
    (∀ g ∈ walk C ρ pos (.gate k), g ∈ Vset C k0) → (walk C ρ pos (.gate k)).length = ρ.length + 1 →
    (walk C ρ pos (.gate k)).getLast? = some v → ctx C v = sibProd C ρ pos (.gate k) * ctx C k := by
  induction ρ with
  | nil =>
    intro pos k v _ hl hv
    by_cases hkp : k < pos
    · simp [walk, hkp] at hv
      subst hv
      simp [sibProd]
    · simp [walk, hkp] at hl
  | cons s ρ ih =>
    intro pos k v hV hl hv
    by_cases hkp : k < pos
    · rcases hG : C.gates[k]? with _ | G
      · simp [walk, hkp, hG] at hl
      · cases G with
        | add a b =>
          rw [sp_walk_add C s ρ pos k a b hG hkp] at hV hl hv
          rw [sp_sib_add C s ρ pos k a b hG hkp]
          generalize hc : (if s then b else a) = c at hV hl hv ⊢
          cases c with
          | var i => rw [sp_walk_var] at hl; simp at hl
          | const x => rw [sp_walk_const] at hl; simp at hl
          | gate g =>
            by_cases hgk : g < k
            · have hVk : ∀ x ∈ walk C ρ k (.gate g), x ∈ Vset C k0 :=
                fun x hx => hV x (List.mem_cons_of_mem _ hx)
              have hl' : (walk C ρ k (.gate g)).length = ρ.length + 1 := by simp at hl; omega
              have hne : walk C ρ k (.gate g) ≠ [] := by
                intro h0; rw [h0] at hl'; simp at hl'
              have hv' : (walk C ρ k (.gate g)).getLast? = some v := by
                rw [← sp_getLast_cons k _ hne, hv]
              have hgV : g ∈ Vset C k0 :=
                hV g (List.mem_cons_of_mem _ (sp_walk_head_mem C ρ k g hgk))
              have hkV : k ∈ Vset C k0 := hV k (List.mem_cons_self)
              have hgs := sp_vset_mem hgV
              have hks := sp_vset_mem hkV
              have hfg : fanout C g ≤ 1 := (hTF g hgs.1 hgs.2).1
              have hru : isRef g (if s then b else a) = 1 := by rw [hc]; simp [isRef]
              have hsum : 1 ≤ isRef g a + isRef g b := by
                cases s <;> simp at hru <;> omega
              have hsum1 : isRef g a + isRef g b = 1 := by
                have hle := sp_gateRefs_le C hgk hks.1 (.add a b) hG hfg
                simp only [gateRefs] at hle
                omega
              have hloc := sp_loc_add C k g a b hG hsum1
              have hone := sp_ctx_one_use C hgk hks.1 hfg (.add a b) hG (by simp only [gateRefs]; omega)
              rw [ih k g v hVk hl' hv', hone, hloc, one_mul]
            · rw [sp_walk_not_lt C ρ k g hgk] at hl
              simp at hl
        | mul a b =>
          rw [sp_walk_mul C s ρ pos k a b hG hkp] at hV hl hv
          rw [sp_sib_mul C s ρ pos k a b hG hkp]
          generalize hc : (if s then b else a) = c at hV hl hv ⊢
          cases c with
          | var i => rw [sp_walk_var] at hl; simp at hl
          | const x => rw [sp_walk_const] at hl; simp at hl
          | gate g =>
            by_cases hgk : g < k
            · have hVk : ∀ x ∈ walk C ρ k (.gate g), x ∈ Vset C k0 :=
                fun x hx => hV x (List.mem_cons_of_mem _ hx)
              have hl' : (walk C ρ k (.gate g)).length = ρ.length + 1 := by simp at hl; omega
              have hne : walk C ρ k (.gate g) ≠ [] := by
                intro h0; rw [h0] at hl'; simp at hl'
              have hv' : (walk C ρ k (.gate g)).getLast? = some v := by
                rw [← sp_getLast_cons k _ hne, hv]
              have hgV : g ∈ Vset C k0 :=
                hV g (List.mem_cons_of_mem _ (sp_walk_head_mem C ρ k g hgk))
              have hkV : k ∈ Vset C k0 := hV k (List.mem_cons_self)
              have hgs := sp_vset_mem hgV
              have hks := sp_vset_mem hkV
              have hfg : fanout C g ≤ 1 := (hTF g hgs.1 hgs.2).1
              have hru : isRef g (if s then b else a) = 1 := by rw [hc]; simp [isRef]
              have hsum : 1 ≤ isRef g a + isRef g b := by
                cases s <;> simp at hru <;> omega
              have hsum1 : isRef g a + isRef g b = 1 := by
                have hle := sp_gateRefs_le C hgk hks.1 (.mul a b) hG hfg
                simp only [gateRefs] at hle
                omega
              have hloc : loc C k g = (if s then opdP C k a else opdP C k b) := by
                cases s with
                | false =>
                  simp only [Bool.false_eq_true, if_false] at hc
                  subst hc
                  have hb : isRef g b = 0 := by
                    have h1 : isRef g (Opd.gate g : Opd ι) = 1 := by simp [isRef]
                    omega
                  simpa using sp_loc_mul_left C k g (.gate g) b hG rfl hb
                | true =>
                  simp only [if_true] at hc
                  subst hc
                  have ha : isRef g a = 0 := by
                    have h1 : isRef g (Opd.gate g : Opd ι) = 1 := by simp [isRef]
                    omega
                  simpa using sp_loc_mul_right C k g a (.gate g) hG rfl ha
              have hone := sp_ctx_one_use C hgk hks.1 hfg (.mul a b) hG (by simp only [gateRefs]; omega)
              rw [ih k g v hVk hl' hv', hone, hloc]
              ring
            · rw [sp_walk_not_lt C ρ k g hgk] at hl
              simp at hl
    · simp [walk, hkp] at hl

/-- Contexts along a unique down-path: `Q_v` equals the product of the siblings along the path. -/
theorem stab_ctx_path (C : Circuit ι) {k0 : ℕ} (hTF : TFC C k0) (ρ : List Bool)
    (hV : ∀ g ∈ walk C ρ C.size C.out, g ∈ Vset C k0) (hl : (walk C ρ C.size C.out).length = ρ.length + 1)
    {v : ℕ} (hv : pathEnd C ρ = some v) : ctx C v = sibProd C ρ C.size C.out := by
  obtain ⟨k, hO⟩ : ∃ k, C.out = .gate k := by
    cases h : C.out with
    | var i => rw [h, sp_walk_var, List.length_nil] at hl; omega
    | const c => rw [h, sp_walk_const, List.length_nil] at hl; omega
    | gate k => exact ⟨k, rfl⟩
  unfold pathEnd at hv
  rw [hO] at hV hl hv ⊢
  have hk : k < C.size := by
    by_contra hk
    rw [sp_walk_not_lt C ρ C.size k hk] at hl
    simp at hl
  have hkV : k ∈ Vset C k0 := hV k (sp_walk_head_mem C ρ C.size k hk)
  have hks := sp_vset_mem hkV
  have hfk : fanout C k ≤ 1 := (hTF k hks.1 hks.2).1
  have hctx : ctx C k = 1 := sp_ctx_out C hO hk hfk
  rw [sp_path_gen C k0 hTF ρ C.size k v hV hl hv, hctx, mul_one]


end GwExponent.Algebra
