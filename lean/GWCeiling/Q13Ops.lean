-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q12Monotone

/-!
# Q13: the "impossible above" bound in elementary operations (RAM model)

A RAM program over sample positions `T` is a well-founded tree (`Prog T`):
* `read t next` : load the sample `x t` into a new read register (cost 1), continue with `next`;
 control does NOT see the value (it can only be used as an operand later);
* `op n w f args next` : a counted operation of weight `w` (cost `w`) with `n` operands
 (read registers, earlier operation results or constants) computing `v = f (operands)`;
 control continues with `next v` (branching, addressing, stopping on the result);
* `halt dec` : stop with decision `dec ∈ [0, 1]` (a constant of the path, i.e. a function of the
 operation results).
Every use of a data value (arithmetic, comparison, branch, indirect address, table index, output)
is an operation with that value as operand. Arity condition `WF a`: `n ≤ a * w` for every
operation (`a = 2`: binary operations, FMA counted as 2 flops with 3 operands, SIMD per lane).

Main results (namespace `GWCeiling.Q13`):
* `agree_all` / `out_congr_used`: data values at positions that are never operands affect nothing
 (same output, same path, same set of used positions);
* `agree_prefix`: the `k`-th used position (order of first use) depends only on the values at the
 first `k - 1` used positions (lazy reading is predictable);
* `card_used_le_ops`, `card_used_le_reads`, `cost_ge`: `(a + 1) * #used ≤ a * cost` on every path;
* `lazyDesign`, `lazyStop`, `lazyDec`: the lazy algorithm (read a sample only at its first use as an
 operand) as a `GwQ7.Design` with adaptive stopping and decision; `lazy_reduction` collects its
 properties (same output pathwise, `StopAdapted`, `DecAdapted`, reads = #used);
* `ops_power_lt`: Q12's region theorem in operations: if Q11's certificate holds at read budget
 `Cmax` and depth `D`, every program with `a * E₀[cost] ≤ (a + 1) * Cmax` (e.g. `E₀[ops] ≤ 1.5 Cmax`
 for `a = 2`), size `≤ α` has population power `< β` at every depth `D' ≥ D`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace GWCeiling.Q13

/-! ## 1. Programs and their paths -/

/-- Operand of a counted operation: the value loaded by the `i`-th read executed so far, the result
of the `i`-th operation executed so far, or a constant. -/
inductive Operand where
  | rd (i : ℕ)
  | res (i : ℕ)
  | cst (c : ℝ)

/-- RAM program over sample positions `T` (see the module docstring). -/
inductive Prog (T : Type) : Type where
  | halt (dec : ℝ) : Prog T
  | read (t : T) (next : Prog T) : Prog T
  | op (n w : ℕ) (f : (Fin n → ℝ) → ℝ) (args : Fin n → Operand) (next : ℝ → Prog T) : Prog T

/-- Concatenation of `n` lists. -/
def catFin {α : Type} : (n : ℕ) → (Fin n → List α) → List α
  | 0, _ => []
  | n + 1, g => g 0 ++ catFin n (fun i => g i.succ)

lemma mem_catFin {α : Type} : ∀ (n : ℕ) (g : Fin n → List α) (a : α),
    a ∈ catFin n g → ∃ i, a ∈ g i
  | 0, _, _, h => by simp [catFin] at h
  | n + 1, g, a, h => by
      simp only [catFin, List.mem_append] at h
      rcases h with h | h
      · exact ⟨0, h⟩
      · obtain ⟨i, hi⟩ := mem_catFin n _ a h
        exact ⟨i.succ, hi⟩

lemma mem_catFin_of {α : Type} : ∀ (n : ℕ) (g : Fin n → List α) (i : Fin n) (a : α),
    a ∈ g i → a ∈ catFin n g
  | 0, _, i, _, _ => i.elim0
  | n + 1, g, i, a, h => by
      simp only [catFin, List.mem_append]
      induction i using Fin.cases with
      | zero => exact Or.inl h
      | succ j => exact Or.inr (mem_catFin_of n _ j a h)

lemma length_catFin_le {α : Type} : ∀ (n : ℕ) (g : Fin n → List α),
    (∀ i, (g i).length ≤ 1) → (catFin n g).length ≤ n
  | 0, _, _ => by simp [catFin]
  | n + 1, g, h => by
      simp only [catFin, List.length_append]
      have h1 := length_catFin_le n (fun i => g i.succ) (fun i => h i.succ)
      have h2 := h 0
      omega

namespace Prog

variable {T : Type}

/-- Value of an operand. -/
def opdVal (x : T → ℝ) (rds : List T) (env : List ℝ) : Operand → ℝ
  | .rd i => (rds[i]?).elim 0 x
  | .res i => env.getD i 0
  | .cst c => c

/-- Sample position behind an operand (empty unless it is a read register). -/
def opdPos (rds : List T) : Operand → List T
  | .rd i => (rds[i]?).toList
  | _ => []

lemma length_opdPos_le (rds : List T) (o : Operand) : (opdPos rds o).length ≤ 1 := by
  cases o with
  | rd j => unfold opdPos; cases rds[j]? <;> simp
  | res j => simp [opdPos]
  | cst c => simp [opdPos]

/-- Positions of the data operands of one operation, in operand order. -/
def opRefs (rds : List T) (n : ℕ) (args : Fin n → Operand) : List T :=
  catFin n (fun i => opdPos rds (args i))

/-- Result of one operation. -/
def opv (x : T → ℝ) (rds : List T) (env : List ℝ) {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (args : Fin n → Operand) : ℝ :=
  f fun i => opdVal x rds env (args i)

/-- Output (decision) on data `x`; `rds` = positions read so far, `env` = operation results so far. -/
def out : Prog T → (T → ℝ) → List T → List ℝ → ℝ
  | halt d, _, _, _ => d
  | read t p, x, rds, env => out p x (rds ++ [t]) env
  | op _ _ f args next, x, rds, env =>
      out (next (opv x rds env f args)) x rds (env ++ [opv x rds env f args])

/-- Positions read along the path (with repetitions). -/
def readList : Prog T → (T → ℝ) → List T → List ℝ → List T
  | halt _, _, _, _ => []
  | read t p, x, rds, env => t :: readList p x (rds ++ [t]) env
  | op _ _ f args next, x, rds, env =>
      readList (next (opv x rds env f args)) x rds (env ++ [opv x rds env f args])

/-- Counted operations along the path (sum of the weights). -/
def nops : Prog T → (T → ℝ) → List T → List ℝ → ℕ
  | halt _, _, _, _ => 0
  | read t p, x, rds, env => nops p x (rds ++ [t]) env
  | op _ w f args next, x, rds, env =>
      w + nops (next (opv x rds env f args)) x rds (env ++ [opv x rds env f args])

/-- Data positions used as operands along the path, in order of use (with repetitions). -/
def refs : Prog T → (T → ℝ) → List T → List ℝ → List T
  | halt _, _, _, _ => []
  | read t p, x, rds, env => refs p x (rds ++ [t]) env
  | op n _ f args next, x, rds, env =>
      opRefs rds n args ++ refs (next (opv x rds env f args)) x rds (env ++ [opv x rds env f args])

/-- Arity condition: every operation has at most `a` operands per unit of counted cost. -/
def WF (a : ℕ) : Prog T → Prop
  | halt _ => True
  | read _ p => WF a p
  | op n w _ _ next => n ≤ a * w ∧ ∀ v, WF a (next v)

/-- Total cost on data `x`: reads + counted operations. -/
def cost (p : Prog T) (x : T → ℝ) : ℕ := (readList p x [] []).length + nops p x [] []

/-! ## 2. First-use order -/

variable [DecidableEq T]

def addNew (acc : List T) (t : T) : List T := if t ∈ acc then acc else acc ++ [t]

lemma prefix_foldl_addNew : ∀ (l acc : List T), acc <+: l.foldl addNew acc
  | [], acc => List.prefix_refl acc
  | t :: l, acc => by
      simp only [List.foldl_cons]
      refine List.IsPrefix.trans ?_ (prefix_foldl_addNew l _)
      unfold addNew
      split_ifs
      · exact List.prefix_refl _
      · exact List.prefix_append _ _

lemma nodup_foldl_addNew : ∀ (l acc : List T), acc.Nodup → (l.foldl addNew acc).Nodup
  | [], _, h => h
  | t :: l, acc, h => by
      simp only [List.foldl_cons]
      apply nodup_foldl_addNew
      unfold addNew
      split_ifs with ht
      · exact h
      · exact List.Nodup.append h (List.nodup_singleton t) (by
          intro a ha hb
          simp only [List.mem_singleton] at hb
          exact ht (hb ▸ ha))

lemma mem_foldl_addNew : ∀ (l acc : List T) (t : T), t ∈ l.foldl addNew acc ↔ t ∈ acc ∨ t ∈ l
  | [], acc, t => by simp
  | s :: l, acc, t => by
      simp only [List.foldl_cons, mem_foldl_addNew l, List.mem_cons]
      unfold addNew
      split_ifs with hs
      · constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · subst h; exact Or.inl hs
          · exact Or.inr h
      · simp only [List.mem_append, List.mem_singleton]
        tauto

lemma length_foldl_addNew_le : ∀ (l acc : List T), (l.foldl addNew acc).length ≤ acc.length + l.length
  | [], acc => by simp
  | t :: l, acc => by
      simp only [List.foldl_cons, List.length_cons]
      have h1 := length_foldl_addNew_le l (addNew acc t)
      have h2 : (addNew acc t).length ≤ acc.length + 1 := by
        unfold addNew; split_ifs <;> simp
      omega

/-- First-use order of the used positions, started from the list `acc`. -/
def foA (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) (acc : List T) : List T :=
  (refs p x rds env).foldl addNew acc

/-- The distinct sample positions used as operands, in order of first use. -/
def used (p : Prog T) (x : T → ℝ) : List T := foA p x [] [] []

lemma foA_halt (d : ℝ) (x : T → ℝ) (rds env acc) : foA (halt d) x rds env acc = acc := by
  simp [foA, refs]

lemma foA_read (t : T) (p : Prog T) (x : T → ℝ) (rds env acc) :
    foA (read t p) x rds env acc = foA p x (rds ++ [t]) env acc := by
  simp [foA, refs]

lemma foA_op (n w : ℕ) (f : (Fin n → ℝ) → ℝ) (args : Fin n → Operand) (next : ℝ → Prog T)
    (x : T → ℝ) (rds env acc) :
    foA (op n w f args next) x rds env acc =
      foA (next (opv x rds env f args)) x rds (env ++ [opv x rds env f args])
        ((opRefs rds n args).foldl addNew acc) := by
  simp [foA, refs, List.foldl_append]

lemma prefix_foA (p : Prog T) (x : T → ℝ) (rds env acc) : acc <+: foA p x rds env acc :=
  prefix_foldl_addNew _ _

lemma opv_congr {x x' : T → ℝ} {rds : List T} {env : List ℝ} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {args : Fin n → Operand} (h : ∀ t ∈ opRefs rds n args, x' t = x t) :
    opv x' rds env f args = opv x rds env f args := by
  unfold opv
  congr 1
  funext i
  have hi : ∀ t ∈ opdPos rds (args i), x' t = x t := fun t ht => h t (mem_catFin_of n _ i t ht)
  revert hi
  cases args i with
  | rd j =>
    intro hi
    cases hj : rds[j]? with
    | none => simp [opdVal, hj]
    | some t =>
      simp only [opdVal, hj, Option.elim]
      exact hi t (by simp [opdPos, hj])
  | res j => intro _; rfl
  | cst c => intro _; rfl

/-- **A read value that is never an operand affects nothing.** If `x'` agrees with `x` at every
position used as an operand on the path of `x`, the path of `x'` uses the same positions (in the
same first-use order) and gives the same output. -/
theorem agree_all : ∀ (p : Prog T) (x x' : T → ℝ) (rds : List T) (env : List ℝ) (acc : List T),
    (∀ t ∈ foA p x rds env acc, x' t = x t) →
    foA p x' rds env acc = foA p x rds env acc ∧ out p x' rds env = out p x rds env
  | halt d, x, x', rds, env, acc, _ => by simp [foA, refs, out]
  | read t p, x, x', rds, env, acc, h => by
      rw [foA_read] at h
      rw [foA_read, foA_read]
      exact agree_all p x x' (rds ++ [t]) env acc h
  | op n w f args next, x, x', rds, env, acc, h => by
      rw [foA_op] at h
      have hv : opv x' rds env f args = opv x rds env f args := by
        apply opv_congr
        intro t ht
        apply h
        exact (prefix_foA _ _ _ _ _).subset ((mem_foldl_addNew _ _ _).2 (Or.inr ht))
      simp only [foA_op, out]
      rw [hv]
      exact agree_all (next _) x x' rds _ _ h

/-- **Lazy reading is predictable.** If `x'` agrees with `x` at the first `k` used positions of
the path of `x`, the first `k + 1` used positions of `x'` are those of `x`. -/
theorem agree_prefix : ∀ (p : Prog T) (x x' : T → ℝ) (rds : List T) (env : List ℝ) (acc : List T)
    (k : ℕ), (∀ t ∈ (foA p x rds env acc).take k, x' t = x t) →
    (foA p x' rds env acc).take (k + 1) = (foA p x rds env acc).take (k + 1)
  | halt d, x, x', rds, env, acc, k, _ => by simp [foA, refs]
  | read t p, x, x', rds, env, acc, k, h => by
      rw [foA_read] at h
      rw [foA_read, foA_read]
      exact agree_prefix p x x' (rds ++ [t]) env acc k h
  | op n w f args next, x, x', rds, env, acc, k, h => by
      rw [foA_op] at h
      rw [foA_op, foA_op]
      by_cases hk : ((opRefs rds n args).foldl addNew acc).length ≤ k
      · have hv : opv x' rds env f args = opv x rds env f args := by
          apply opv_congr
          intro t ht
          apply h
          have hmem : t ∈ (opRefs rds n args).foldl addNew acc :=
            (mem_foldl_addNew _ _ _).2 (Or.inr ht)
          obtain ⟨u, hu⟩ := prefix_foA (next (opv x rds env f args)) x rds
            (env ++ [opv x rds env f args]) ((opRefs rds n args).foldl addNew acc)
          rw [← hu, List.take_append, List.take_of_length_le hk]
          exact List.mem_append_left _ hmem
        rw [hv]
        exact agree_prefix (next _) x x' rds _ _ k h
      · push_neg at hk
        obtain ⟨u, hu⟩ := prefix_foA (next (opv x rds env f args)) x rds
          (env ++ [opv x rds env f args]) ((opRefs rds n args).foldl addNew acc)
        obtain ⟨u', hu'⟩ := prefix_foA (next (opv x' rds env f args)) x' rds
          (env ++ [opv x' rds env f args]) ((opRefs rds n args).foldl addNew acc)
        rw [← hu, ← hu', List.take_append_of_le_length (Nat.succ_le_of_lt hk),
          List.take_append_of_le_length (Nat.succ_le_of_lt hk)]

theorem out_congr_used (p : Prog T) (x x' : T → ℝ) (h : ∀ t ∈ used p x, x' t = x t) :
    used p x' = used p x ∧ out p x' [] [] = out p x [] [] :=
  agree_all p x x' [] [] [] h

/-! ## 3. Counting: used positions ≤ reads and ≤ a × operations -/

lemma refs_sub : ∀ (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) (t : T),
    t ∈ refs p x rds env → t ∈ rds ∨ t ∈ readList p x rds env
  | halt _, _, _, _, _, h => by simp [refs] at h
  | read s p, x, rds, env, t, h => by
      simp only [refs, readList] at h ⊢
      rcases refs_sub p x _ env t h with h | h
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact Or.inl h
        · subst h; exact Or.inr (by simp)
      · exact Or.inr (List.mem_cons_of_mem _ h)
  | op n w f args next, x, rds, env, t, h => by
      simp only [refs, readList, List.mem_append] at h ⊢
      rcases h with h | h
      · left
        obtain ⟨i, hi⟩ := mem_catFin _ _ _ h
        revert hi
        cases args i with
        | rd j =>
          intro hi
          cases hj : rds[j]? with
          | none => simp [opdPos, hj] at hi
          | some s =>
            simp [opdPos, hj] at hi
            subst hi
            exact List.mem_of_getElem? hj
        | res j => intro hi; simp [opdPos] at hi
        | cst c => intro hi; simp [opdPos] at hi
      · exact refs_sub _ x rds _ t h

lemma length_refs_le (a : ℕ) : ∀ (p : Prog T), WF a p → ∀ (x : T → ℝ) (rds : List T) (env : List ℝ),
    (refs p x rds env).length ≤ a * nops p x rds env
  | halt _, _, _, _, _ => by simp [refs]
  | read s p, h, x, rds, env => by
      simp only [refs, nops]
      exact length_refs_le a p h x _ env
  | op n w f args next, h, x, rds, env => by
      simp only [refs, nops, List.length_append]
      have h1 : (opRefs rds n args).length ≤ n :=
        length_catFin_le n _ (fun i => length_opdPos_le rds (args i))
      have h2 := length_refs_le a (next (opv x rds env f args)) (h.2 _) x rds
        (env ++ [opv x rds env f args])
      rw [Nat.mul_add]
      exact Nat.add_le_add (h1.trans h.1) h2

lemma nodup_used (p : Prog T) (x : T → ℝ) : (used p x).Nodup :=
  nodup_foldl_addNew _ _ List.nodup_nil

theorem card_used_le_reads (p : Prog T) (x : T → ℝ) :
    (used p x).length ≤ (readList p x [] []).length := by
  have hsub : used p x ⊆ readList p x [] [] := by
    intro t ht
    have := (mem_foldl_addNew _ _ _).1 ht
    rcases this with h | h
    · simp at h
    · rcases refs_sub p x [] [] t h with h' | h'
      · simp at h'
      · exact h'
  exact (List.Nodup.subperm (nodup_used p x) hsub).length_le

theorem card_used_le_ops (a : ℕ) (p : Prog T) (hp : WF a p) (x : T → ℝ) :
    (used p x).length ≤ a * nops p x [] [] := by
  have h1 := length_foldl_addNew_le (refs p x [] []) []
  have h2 := length_refs_le a p hp x [] []
  simp only [List.length_nil, zero_add] at h1
  exact h1.trans h2

/-- **Operation count.** On every path, `(a + 1) · #used ≤ a · (reads + operations)`;
for `a = 2`: cost ≥ 1.5 × (number of distinct samples whose value is ever an operand). -/
theorem cost_ge (a : ℕ) (p : Prog T) (hp : WF a p) (x : T → ℝ) :
    (a + 1) * (used p x).length ≤ a * cost p x := by
  have h1 := card_used_le_reads p x
  have h2 := card_used_le_ops a p hp x
  unfold cost
  calc (a + 1) * (used p x).length = a * (used p x).length + (used p x).length := by ring
    _ ≤ a * (readList p x [] []).length + a * nops p x [] [] :=
        Nat.add_le_add (Nat.mul_le_mul_left a h1) h2
    _ = a * ((readList p x [] []).length + nops p x [] []) := by ring

/-! ## 4. The full read order (used positions, then the others) -/

lemma not_mem_take_of_getElem? {l : List T} (hl : l.Nodup) {k : ℕ} {t : T} (hk : l[k]? = some t) :
    t ∉ l.take k := by
  intro ht
  have h0 : (l.drop k)[0]? = some t := by rw [List.getElem?_drop]; simpa using hk
  have hd : t ∈ l.drop k := List.mem_of_getElem? h0
  have h2 : (l.take k ++ l.drop k).Nodup := by rw [List.take_append_drop]; exact hl
  exact (List.nodup_append.mp h2).2.2 t ht t hd rfl

lemma mem_take_of_getElem? {l : List T} {i j : ℕ} {t : T} (h : l[i]? = some t) (hij : i < j) :
    t ∈ l.take j :=
  List.mem_of_getElem? (i := i) (by simpa [List.getElem?_take, hij] using h)

lemma getElem?_of_take_eq {l l' : List T} {n j : ℕ} (h : l.take n = l'.take n) (hj : j < n) :
    l[j]? = l'[j]? := by
  have := congrArg (fun m : List T => m[j]?) h
  simpa [List.getElem?_take, hj] using this

lemma getElem?_inj_of_nodup {l : List T} (hl : l.Nodup) {i j : ℕ} {t : T}
    (hi : l[i]? = some t) (hj : l[j]? = some t) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (mem_take_of_getElem? hi h) (not_mem_take_of_getElem? hl hj)
  · exact h
  · exact absurd (mem_take_of_getElem? hj h) (not_mem_take_of_getElem? hl hi)

lemma mem_take_succ {l : List T} {k : ℕ} {t : T} (h : t ∈ l.take (k + 1)) :
    t ∈ l.take k ∨ l[k]? = some t := by
  rw [List.take_add_one, List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    cases hk : l[k]? with
    | none => rw [hk] at h; simp at h
    | some s => rw [hk] at h; simp at h; rw [h]

variable [Fintype T]

/-- All positions, in a fixed order. -/
def enumT : List T := (Finset.univ : Finset T).toList

/-- A list completed by the positions not in it. -/
def lpad (l : List T) : List T := l ++ enumT.filter (fun t => decide (t ∉ l))

/-- Read order of the lazy algorithm: used positions in first-use order, then the others. -/
def order (p : Prog T) (x : T → ℝ) : List T := lpad (used p x)

lemma lpad_nodup {l : List T} (hl : l.Nodup) : (lpad l).Nodup := by
  refine List.Nodup.append hl ((Finset.nodup_toList _).filter _) ?_
  intro a ha hb
  have : a ∉ l := by simpa using (List.mem_filter.mp hb).2
  exact this ha

lemma mem_lpad (l : List T) (t : T) : t ∈ lpad l := by
  unfold lpad
  by_cases ht : t ∈ l
  · exact List.mem_append_left _ ht
  · refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simpa using ht⟩)
    simp [enumT]

lemma length_lpad {l : List T} (hl : l.Nodup) : (lpad l).length = Fintype.card T := by
  rw [← List.toFinset_card_of_nodup (lpad_nodup hl)]
  have : (lpad l).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 (fun t => List.mem_toFinset.2 (mem_lpad l t))
  rw [this, Finset.card_univ]

lemma order_nodup (p : Prog T) (x : T → ℝ) : (order p x).Nodup := lpad_nodup (nodup_used p x)

lemma length_order (p : Prog T) (x : T → ℝ) : (order p x).length = Fintype.card T :=
  length_lpad (nodup_used p x)

lemma used_prefix_order (p : Prog T) (x : T → ℝ) : used p x <+: order p x := List.prefix_append _ _

/-- Predictability of the full read order. -/
theorem order_prefix (p : Prog T) (x x' : T → ℝ) (k : ℕ)
    (h : ∀ t ∈ (order p x).take k, x' t = x t) :
    (order p x').take (k + 1) = (order p x).take (k + 1) := by
  by_cases hk : k < (used p x).length
  · have hk' : (order p x).take k = (used p x).take k :=
      List.take_append_of_le_length hk.le
    rw [hk'] at h
    have hu := agree_prefix p x x' [] [] [] k h
    -- hu : (used p x').take (k+1) = (used p x).take (k+1)
    have hlen : k + 1 ≤ (used p x').length := by
      have := congrArg List.length hu
      simp only [List.length_take] at this
      unfold used at hk
      unfold used
      omega
    show (lpad (used p x')).take (k + 1) = (lpad (used p x)).take (k + 1)
    unfold lpad
    rw [List.take_append_of_le_length hlen, List.take_append_of_le_length hk]
    exact hu
  · push_neg at hk
    have hall : ∀ t ∈ used p x, x' t = x t := by
      intro t ht
      apply h
      show t ∈ (lpad (used p x)).take k
      unfold lpad
      rw [List.take_append, List.take_of_length_le hk]
      exact List.mem_append_left _ ht
    have := (out_congr_used p x x' hall).1
    unfold order
    rw [this]

/-! ## 5. The lazy algorithm as an adaptive design (`GwQ7.Design`) -/

local notation "NT" => Fintype.card T

/-- `z` at index `k` (0 outside the range). -/
def zAt {N : ℕ} (z : Fin N → ℝ) (k : ℕ) : ℝ := if h : k < N then z ⟨k, h⟩ else 0

/-- Data vector reconstructed from the first `k` transcript values of the lazy algorithm. -/
def xfill (p : Prog T) {N : ℕ} : ℕ → (Fin N → ℝ) → T → ℝ
  | 0, _ => fun _ => 0
  | k + 1, z => fun t => if (order p (xfill p k z))[k]? = some t then zAt z k else xfill p k z t

/-- Position of lazy read `k`. -/
def lpos (p : Prog T) (k : Fin NT) (z : Fin NT → ℝ) : T :=
  ((order p (xfill p k z))[(k : ℕ)]?).getD ((Fintype.equivFin T).symm k)

lemma lpos_spec (p : Prog T) (k : Fin NT) (z : Fin NT → ℝ) :
    (order p (xfill p k z))[(k : ℕ)]? = some (lpos p k z) := by
  unfold lpos
  cases h : (order p (xfill p k z))[(k : ℕ)]? with
  | none =>
    exfalso
    rw [List.getElem?_eq_none_iff, length_order] at h
    exact absurd k.isLt (not_lt.mpr h)
  | some t => rfl

lemma xfill_succ_agree (p : Prog T) {N : ℕ} (k : ℕ) (z : Fin N → ℝ) :
    ∀ t ∈ (order p (xfill p k z)).take k, xfill p (k + 1) z t = xfill p k z t := by
  intro t ht
  show (if (order p (xfill p k z))[k]? = some t then zAt z k else xfill p k z t) = xfill p k z t
  rw [if_neg]
  intro heq
  exact not_mem_take_of_getElem? (order_nodup p _) heq ht

lemma take_xfill_succ (p : Prog T) {N : ℕ} (k : ℕ) (z : Fin N → ℝ) :
    (order p (xfill p (k + 1) z)).take (k + 1) = (order p (xfill p k z)).take (k + 1) :=
  order_prefix p (xfill p k z) (xfill p (k + 1) z) k (xfill_succ_agree p k z)

lemma order_xfill_eq (p : Prog T) {N : ℕ} (z : Fin N → ℝ) (j : ℕ) :
    ∀ k, j ≤ k → (order p (xfill p k z))[j]? = (order p (xfill p j z))[j]? := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    rw [getElem?_of_take_eq (take_xfill_succ p k z) (by omega), ih]

lemma xfill_congr (p : Prog T) {N : ℕ} {z z' : Fin N → ℝ} :
    ∀ k, (∀ j : Fin N, (j : ℕ) < k → z j = z' j) → xfill p k z = xfill p k z'
  | 0, _ => rfl
  | k + 1, h => by
      have ih := xfill_congr p k (fun j hj => h j (by omega))
      have hz : zAt z k = zAt z' k := by
        unfold zAt
        split_ifs with hk
        · exact h ⟨k, hk⟩ (by simp)
        · rfl
      funext t
      show (if (order p (xfill p k z))[k]? = some t then zAt z k else xfill p k z t) =
        (if (order p (xfill p k z'))[k]? = some t then zAt z' k else xfill p k z' t)
      rw [ih, hz]

lemma lpos_eq_of_order (p : Prog T) (z : Fin NT → ℝ) (j : Fin NT) (k : ℕ) (hjk : (j : ℕ) ≤ k) :
    (order p (xfill p k z))[(j : ℕ)]? = some (lpos p j z) := by
  rw [order_xfill_eq p z j k hjk, lpos_spec]

lemma lpos_injective (p : Prog T) (z : Fin NT → ℝ) : Function.Injective fun k => lpos p k z := by
  intro i j hij
  have hij' : lpos p i z = lpos p j z := hij
  have hi := lpos_eq_of_order p z i NT i.isLt.le
  have hj := lpos_eq_of_order p z j NT j.isLt.le
  rw [hij'] at hi
  exact Fin.ext (getElem?_inj_of_nodup (order_nodup p _) hi hj)

lemma lpos_predictable (p : Prog T) (k : Fin NT) (z z' : Fin NT → ℝ)
    (h : ∀ j, j < k → z j = z' j) : lpos p k z = lpos p k z' := by
  have hx : xfill p k z = xfill p k z' := xfill_congr p k (fun j hj => h j hj)
  have h1 := lpos_spec p k z
  have h2 := lpos_spec p k z'
  rw [hx, h2] at h1
  exact (Option.some.inj h1).symm

/-- Measurability of the program, stated on the data: the event "the used positions, in first-use
order, are `l`" is measurable for every list `l` (true for any program built from measurable
operations with measurable branching). -/
def MeasProg (p : Prog T) : Prop := ∀ l : List T, MeasurableSet {x : T → ℝ | used p x = l}

lemma measSet_used {p : Prog T} (hp : MeasProg p) (P : List T → Prop) :
    MeasurableSet {y : T → ℝ | P (used p y)} := by
  have : {y : T → ℝ | P (used p y)} = ⋃ l ∈ {l : List T | P l}, {y | used p y = l} := by
    ext y; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun l _ => hp l)

lemma measSet_order {p : Prog T} (hp : MeasProg p) (P : List T → Prop) :
    MeasurableSet {y : T → ℝ | P (order p y)} :=
  measSet_used hp (fun l => P (lpad l))

lemma measurable_xfill {p : Prog T} (hp : MeasProg p) {N : ℕ} :
    ∀ k, Measurable (xfill p k : (Fin N → ℝ) → T → ℝ)
  | 0 => measurable_const
  | k + 1 => by
      rw [measurable_pi_iff]
      intro t
      have hS : MeasurableSet {z : Fin N → ℝ | (order p (xfill p k z))[k]? = some t} :=
        (measurable_xfill hp k) (measSet_order hp (fun l => l[k]? = some t))
      have hz : Measurable fun z : Fin N → ℝ => zAt z k := by
        by_cases hk : k < N
        · have e : (fun z : Fin N → ℝ => zAt z k) = fun z => z ⟨k, hk⟩ := by
            funext z; simp [zAt, hk]
          rw [e]; exact measurable_pi_apply _
        · have e : (fun z : Fin N → ℝ => zAt z k) = fun _ => 0 := by
            funext z; simp [zAt, hk]
          rw [e]; exact measurable_const
      show Measurable fun z : Fin N → ℝ =>
        if (order p (xfill p k z))[k]? = some t then zAt z k else xfill p k z t
      exact Measurable.ite hS hz ((measurable_pi_apply t).comp (measurable_xfill hp k))

/-- The lazy algorithm: read position `k` = the `k`-th position in first-use order. -/
def lazyDesign (p : Prog T) (hp : MeasProg p) : GwQ7.Design T NT where
  pos := lpos p
  predictable := lpos_predictable p
  distinct := lpos_injective p
  meas := by
    intro k t
    have : {z : Fin NT → ℝ | lpos p k z = t} =
        (xfill p k) ⁻¹' {y | (order p y)[(k : ℕ)]? = some t} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_preimage, lpos_spec]
      exact ⟨fun h => by rw [h], fun h => Option.some.inj h⟩
    rw [this]
    exact (measurable_xfill hp k) (measSet_order hp (fun l => l[(k : ℕ)]? = some t))

/-- Lazy stopping rule: number of distinct samples used. -/
def lazyStop (p : Prog T) (z : Fin NT → ℝ) : ℕ := (used p (xfill p NT z)).length

/-- Lazy decision. -/
def lazyDec (p : Prog T) (z : Fin NT → ℝ) : ℝ := out p (xfill p NT z) [] []

/-- Transcript of `x` written through the read order. -/
def zs (p : Prog T) (x : T → ℝ) : Fin NT → ℝ := fun j => ((order p x)[(j : ℕ)]?).elim 0 x

lemma xfill_zs_agree (p : Prog T) (x : T → ℝ) :
    ∀ k, k ≤ NT → ∀ t ∈ (order p x).take k, xfill p k (zs p x) t = x t
  | 0, _, t, ht => by simp at ht
  | k + 1, hk, t, ht => by
      have ih := xfill_zs_agree p x k (by omega)
      have hord : (order p (xfill p k (zs p x)))[k]? = (order p x)[k]? :=
        getElem?_of_take_eq (order_prefix p x (xfill p k (zs p x)) k ih) (by omega)
      show (if (order p (xfill p k (zs p x)))[k]? = some t then zAt (zs p x) k
        else xfill p k (zs p x) t) = x t
      rw [hord]
      split_ifs with h1
      · unfold zAt
        rw [dif_pos (by omega)]
        show ((order p x)[k]?).elim 0 x = x t
        rw [h1]; rfl
      · rcases mem_take_succ ht with h2 | h2
        · exact ih t h2
        · exact absurd h2 h1

lemma lpos_zs (p : Prog T) (x : T → ℝ) (k : Fin NT) :
    (order p x)[(k : ℕ)]? = some (lpos p k (zs p x)) := by
  have hord : (order p (xfill p k (zs p x)))[(k : ℕ)]? = (order p x)[(k : ℕ)]? :=
    getElem?_of_take_eq (order_prefix p x (xfill p k (zs p x)) k
      (xfill_zs_agree p x k k.isLt.le)) (by omega)
  rw [← hord, lpos_spec]

lemma tr_lazy (p : Prog T) (hp : MeasProg p) (x : T → ℝ) : (lazyDesign p hp).tr x = zs p x := by
  symm
  apply GwQ7.Design.fix_unique
  intro k
  show ((order p x)[(k : ℕ)]?).elim 0 x = x (lpos p k (zs p x))
  rw [lpos_zs p x k]; rfl

lemma used_xfill_zs (p : Prog T) (x : T → ℝ) :
    used p (xfill p NT (zs p x)) = used p x ∧ out p (xfill p NT (zs p x)) [] [] = out p x [] [] := by
  apply out_congr_used
  intro t ht
  apply xfill_zs_agree p x NT le_rfl
  rw [List.take_of_length_le (le_of_eq (length_order p x))]
  exact (used_prefix_order p x).subset ht

/-- The lazy algorithm decides exactly as the program, on every data vector. -/
theorem lazyDec_tr (p : Prog T) (hp : MeasProg p) (x : T → ℝ) :
    lazyDec p ((lazyDesign p hp).tr x) = out p x [] [] := by
  rw [tr_lazy]; exact (used_xfill_zs p x).2

/-- The lazy algorithm reads exactly the distinct samples the program uses as operands. -/
theorem lazyStop_tr (p : Prog T) (hp : MeasProg p) (x : T → ℝ) :
    lazyStop p ((lazyDesign p hp).tr x) = (used p x).length := by
  rw [tr_lazy]; unfold lazyStop; rw [(used_xfill_zs p x).1]

lemma xfill_lpos (p : Prog T) (z : Fin NT → ℝ) (j : Fin NT) :
    ∀ k, (j : ℕ) + 1 ≤ k → k ≤ NT → xfill p k z (lpos p j z) = z j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    show (if (order p (xfill p j z))[(j : ℕ)]? = some (lpos p j z) then zAt z j
      else xfill p j z (lpos p j z)) = z j
    rw [if_pos (lpos_spec p j z)]
    unfold zAt
    rw [dif_pos j.isLt]
  | succ k hjk ih =>
    intro hk
    show (if (order p (xfill p k z))[k]? = some (lpos p j z) then zAt z k
      else xfill p k z (lpos p j z)) = z j
    rw [if_neg]
    · exact ih (by omega)
    · intro heq
      have hk' : k < NT := by omega
      have h1 : (order p (xfill p k z))[k]? = some (lpos p ⟨k, hk'⟩ z) :=
        lpos_eq_of_order p z ⟨k, hk'⟩ k le_rfl
      rw [h1] at heq
      have hkj : (⟨k, hk'⟩ : Fin NT) = j := lpos_injective p z (Option.some.inj heq)
      have hkj' : k = (j : ℕ) := by rw [← hkj]
      omega

/-- Every transcript `z` is the transcript of `xfill p NT z`. -/
lemma zs_xfill (p : Prog T) (z : Fin NT → ℝ) : zs p (xfill p NT z) = z := by
  funext j
  have h1 := lpos_eq_of_order p z j NT j.isLt.le
  show ((order p (xfill p NT z))[(j : ℕ)]?).elim 0 (xfill p NT z) = z j
  rw [h1]
  exact xfill_lpos p z j NT j.isLt le_rfl

lemma adapted_core (p : Prog T) (m : ℕ) (z z' : Fin NT → ℝ)
    (hzz : ∀ j : Fin NT, (j : ℕ) < m → z j = z' j) (hτ : lazyStop p z ≤ m) :
    used p (xfill p NT z') = used p (xfill p NT z) ∧
      out p (xfill p NT z') [] [] = out p (xfill p NT z) [] [] := by
  apply out_congr_used
  intro t ht
  -- t is at index j < m of the read order of y = xfill NT z
  have hpre := used_prefix_order p (xfill p NT z)
  obtain ⟨u, hu⟩ := hpre
  have hτ' : (used p (xfill p NT z)).length ≤ m := hτ
  have ht' : t ∈ (order p (xfill p NT z)).take m := by
    rw [← hu, List.take_append, List.take_of_length_le hτ']
    exact List.mem_append_left _ ht
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht'
  have hjm : j < m := by
    by_contra hc
    push_neg at hc
    simp [not_lt.mpr hc] at hj
  have hj2 : (order p (xfill p NT z))[j]? = some t := by
    simpa [List.getElem?_take, hjm] using hj
  have hjN : j < NT := by
    by_contra hc
    push_neg at hc
    rw [List.getElem?_eq_none_iff.mpr (by rw [length_order]; exact hc)] at hj2
    cases hj2
  have hJ : (order p (xfill p NT z))[j]? = some (lpos p ⟨j, hjN⟩ z) :=
    lpos_eq_of_order p z ⟨j, hjN⟩ NT hjN.le
  have hpos : lpos p ⟨j, hjN⟩ z = t := by
    rw [hJ] at hj2
    exact Option.some.inj hj2
  have hpred : lpos p ⟨j, hjN⟩ z = lpos p ⟨j, hjN⟩ z' :=
    lpos_predictable p _ z z' (fun i hi => hzz i (by
      have : (i : ℕ) < j := hi
      omega))
  rw [← hpos]
  conv_lhs => rw [hpred]
  rw [xfill_lpos p z' ⟨j, hjN⟩ NT hjN le_rfl, xfill_lpos p z ⟨j, hjN⟩ NT hjN le_rfl]
  exact (hzz ⟨j, hjN⟩ hjm).symm

theorem lazyStop_adapted (p : Prog T) : GWCeiling.Q11.StopAdapted (lazyStop p) := by
  intro m z z' hzz hτ
  have := (adapted_core p m z z' hzz hτ).1
  unfold lazyStop at hτ ⊢
  rw [this]; exact hτ

theorem lazyDec_adapted (p : Prog T) : GWCeiling.Q11.DecAdapted (lazyStop p) (lazyDec p) := by
  intro m z z' hzz hτ
  exact (adapted_core p m z z' hzz hτ).2.symm

lemma measurable_lazyStop {p : Prog T} (hp : MeasProg p) : Measurable (lazyStop p) := by
  apply measurable_to_countable'
  intro n
  exact (measurable_xfill hp NT) (measSet_used hp (fun l => l.length = n))

lemma lazyStop_le (p : Prog T) (z : Fin NT → ℝ) : lazyStop p z ≤ NT := by
  unfold lazyStop
  have h := (used_prefix_order p (xfill p NT z)).length_le
  rw [length_order] at h
  exact h

/-- **Lazy reduction** (all properties in one statement): for every measurable program with
arity condition `WF a`, the lazy algorithm is an adaptive design with adaptive stopping and decision,
decides exactly as the program on every data vector, and on every data vector reads
`#used ≤ reads` samples with `(a + 1) · #used ≤ a · cost`. -/
theorem lazy_reduction (a : ℕ) (p : Prog T) (hWF : WF a p) (hp : MeasProg p) :
    GWCeiling.Q11.StopAdapted (lazyStop p) ∧ GWCeiling.Q11.DecAdapted (lazyStop p) (lazyDec p) ∧
    Measurable (lazyStop p) ∧ (∀ z, lazyStop p z ≤ NT) ∧
    ∀ x : T → ℝ, lazyDec p ((lazyDesign p hp).tr x) = out p x [] [] ∧
      lazyStop p ((lazyDesign p hp).tr x) ≤ (readList p x [] []).length ∧
      (a + 1) * lazyStop p ((lazyDesign p hp).tr x) ≤ a * cost p x := by
  refine ⟨lazyStop_adapted p, lazyDec_adapted p, measurable_lazyStop hp, lazyStop_le p, fun x => ?_⟩
  rw [lazyStop_tr, lazyDec_tr]
  exact ⟨rfl, card_used_le_reads p x, cost_ge a p hWF x⟩

end Prog

/-! ## 6. Theorem P in operations -/

section Main

open GWCeiling.Q10 GWCeiling.Q11 GWCeiling.Q12 Prog

variable {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
variable {Θ : Type*} [Fintype Θ] {d : ℕ}

/-- Population-level power of a program (template- and amplitude-averaged rejection probability). -/
def opPower (p : Prog T) (wt : Θ → ℝ) (u : Θ → T → Fin d → ℝ) (π : Measure (Fin d → ℝ)) : ℝ :=
  ∑ θ, wt θ * ∫ m, (∫ x, out p x [] [] ∂GwQ7.dataLaw (GwQ7.signal (u θ) m)) ∂π

lemma mixPower_lazy (p : Prog T) (hp : MeasProg p) (wt : Θ → ℝ) (u : Θ → T → Fin d → ℝ)
    (π : Measure (Fin d → ℝ)) :
    mixPower (lazyDesign p hp) wt u π (lazyDec p) = opPower p wt u π := by
  simp only [mixPower, opPower, lazyDec_tr]

/-- **Theorem P in elementary operations.** Hypotheses `wt … hcert, hL, hDD` are those of Q12's
`power_lt_of_cert_region` (Q11's certificate at read budget `Cmax` and depth `D`). For every RAM
program `p` whose operations have at most `a` operands per unit of counted cost (`WF a`), measurable,
with a [0,1]-valued decision of size `≤ α` and expected total cost (reads + operations) under H0
`E₀[cost] ≤ Cops` with `a · Cops ≤ (a + 1) · Cmax` (for `a = 2`: `Cops ≤ 1.5 Cmax`), the population
power is `< β` at every depth `D' ≥ D`. Model hypothesis M1 is placed on the lazy read order
(`hM1`), exactly as Q11/Q12 place it on the read order of the algorithm. -/
theorem ops_power_lt
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α) (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    {D : ℝ} (hD : 0 < D)
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β)
    {Cmax : ℝ} (hL : Cmax < ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j)
    {D' : ℝ} (hDD : D ≤ D')
    {a : ℕ} (p : Prog T) (hWF : WF a p) (hp : MeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : T → ℝ => out p x [] []))
    (hle : sched (Fin.last K) ≤ Fintype.card T)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin (Fintype.card T) => (k : ℕ) < sched j.succ),
      W j θ ((lazyDesign p hp).pos k z) i * W j θ ((lazyDesign p hp).pos k z) i' =
        if i = i' then 1 else 0)
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    {Cops : ℝ} (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : T → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cops)
    (hbudget : (a : ℝ) * Cops ≤ (a + 1) * Cmax) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p wt u (depthPrior ν D' c)) <
      ENNReal.ofReal β := by
  obtain ⟨hτ, hφa, hτm, hτN, hx⟩ := lazy_reduction a p hWF hp
  have hφ : TauCeti.IsStatisticalTest (lazyDec p) := by
    exact ⟨hout.1.comp (measurable_xfill hp _), fun z => hout.2 _⟩
  have hlevel' : ∫ x, lazyDec p ((lazyDesign p hp).tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α := by
    simp only [fun x => (hx x).1]; exact hlevel
  have hcost' : ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cmax := by
    have hpt : ∀ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ≤ (a / (a + 1) : ℝ) * cost p x := by
      intro x
      have h := (hx x).2.2
      have h' : ((a + 1 : ℕ) : ℝ) * (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ≤
          (a : ℝ) * (cost p x : ℝ) := by exact_mod_cast h
      push_cast at h'
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ)
        ≤ ∫ x, (a / (a + 1) : ℝ) * cost p x ∂GwQ7.dataLaw (0 : T → ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => Nat.cast_nonneg _)
            (hcostI.const_mul _) (ae_of_all _ hpt)
      _ = (a / (a + 1) : ℝ) * ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) := integral_const_mul _ _
      _ ≤ (a / (a + 1) : ℝ) * Cops := by
          apply mul_le_mul_of_nonneg_left hcost; positivity
      _ ≤ Cmax := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
  have hmain := power_lt_of_cert_region wt hw hw1 u ν sched hsched0 hmono W A hA hAlin hsig cF hcF hF
    hα q hq hq1 B hBint hD hB hcert hL (C' := Cmax) le_rfl hDD (lazyDesign p hp) hle hM1
    (lazyStop p) hτm hτN hτ hφ hφa hlevel' hcost'
  simpa only [mixPower_lazy] using hmain

end Main

end GWCeiling.Q13
