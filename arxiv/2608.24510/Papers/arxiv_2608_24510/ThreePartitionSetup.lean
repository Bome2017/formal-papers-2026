module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.Finset.Basic
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unary 3-Partition Definitions, Reduction, and Forward Direction

This module defines `ThreePartitionInstance`, its unary encoding `encUnaryThreePartition`, the
decision problem `ThreePartition`, the mixed-radix reduction `toThreePartition` from
`Cslib.Complexity.ThreeExactCover`, polynomial-time computability of `toThreePartition`, and the
shared mixed-radix/triple-partition infrastructure used by `ThreePartition.lean`.

## Main definitions

* `Papers.arxiv_2608_24510.ThreePartitionInstance`: item-weight list and target triple sum.
* `Papers.arxiv_2608_24510.encUnaryThreePartition`: unary framed encoding of 3-Partition.
* `Papers.arxiv_2608_24510.ThreePartition`: the 3-Partition decision problem.
* `Papers.arxiv_2608_24510.toThreePartition`: carry-free mixed-radix reduction from 3XC.

## Main results

* `Papers.arxiv_2608_24510.computableInPolyTime_toThreePartition`: polynomial-time
  computability into `encUnaryThreePartition`.
* `Papers.arxiv_2608_24510.toThreePartition_of_mem`: forward correctness direction.
-/

public section

namespace Papers.arxiv_2608_24510

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 3-Partition definition and unary encoding -/

/-- An instance of **3-Partition**: a list `items` of natural-number weights and a target triple
sum `bound` (`main.tex:1074`). -/
@[ext]
structure ThreePartitionInstance where
  /-- The multiset (represented as a list) of `3 * n` item weights. -/
  items : List ℕ
  /-- The target sum `B` for each of the `n` triples. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unary encoding of `ThreePartitionInstance` (strong NP-hardness encoding: every weight and the
target bound are encoded in unary via `encUnary`). -/
enc_structure encUnaryThreePartition : ThreePartitionInstance where
  items : (encList encUnary),
  bound : encUnary

/-- The **3-Partition** decision problem (`main.tex:1074-1075`): `x.items` has length `3 * n`,
every item `a` satisfies `B / 4 < a < B / 2` (`bound < 4 * a ∧ 2 * a < bound`), and the `3 * n`
positions can be partitioned into `n` triples each summing to `bound`. -/
def ThreePartition : Set ThreePartitionInstance :=
  {x | ∃ (n : ℕ) (hlen : x.items.length = 3 * n),
    (∀ a ∈ x.items, x.bound < 4 * a ∧ 2 * a < x.bound) ∧
    ∃ f : Fin (3 * n) → Fin n,
      (∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3) ∧
      ∀ j : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (3 * n) ↦ f i = j),
          x.items[i.val]'(by rw [hlen]; exact i.isLt)) = x.bound}

/-- Characterization of membership in `ThreePartition`. -/
theorem mem_ThreePartition {x : ThreePartitionInstance} :
    x ∈ ThreePartition ↔
      ∃ (n : ℕ) (hlen : x.items.length = 3 * n),
        (∀ a ∈ x.items, x.bound < 4 * a ∧ 2 * a < x.bound) ∧
        ∃ f : Fin (3 * n) → Fin n,
          (∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3) ∧
          ∀ j : Fin n,
            (∑ i ∈ Finset.univ.filter (fun i : Fin (3 * n) ↦ f i = j),
              x.items[i.val]'(by rw [hlen]; exact i.isLt)) = x.bound :=
  Iff.rfl

/-! ### Permutation characterization via lists of triples -/

/-- Flatten a list of triples into a list of `3 * ts.length` natural numbers. -/
@[expose] def flattenTriples (ts : List (ℕ × ℕ × ℕ)) : List ℕ :=
  ts.flatMap fun t ↦ [t.1, t.2.1, t.2.2]

/-- Flattening the empty triple list yields `[]`. -/
theorem flattenTriples_nil : flattenTriples [] = [] := rfl

/-- Flattening a cons of triples prepends its three coordinates. -/
theorem flattenTriples_cons (t : ℕ × ℕ × ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    flattenTriples (t :: ts) = [t.1, t.2.1, t.2.2] ++ flattenTriples ts := rfl

/-- Length of `flattenTriples`. -/
theorem flattenTriples_length (ts : List (ℕ × ℕ × ℕ)) :
    (flattenTriples ts).length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [flattenTriples, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Multiplicity of `v` in `flattenTriples ts`. -/
theorem count_flattenTriples (ts : List (ℕ × ℕ × ℕ)) (v : ℕ) :
    (flattenTriples ts).count v =
      (ts.map fun t ↦ ([t.1, t.2.1, t.2.2] : List ℕ).count v).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [flattenTriples, List.flatMap_cons, List.count_append, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

private theorem perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length,
      ∀ i : Fin l₁.length, l₁[i.val]'i.isLt = l₂[(e i).val]'(e i).isLt := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      (finSuccEquiv l₁.length).trans ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
    refine ⟨e', fun i ↦ ?_⟩
    rcases i with ⟨_ | k, hk⟩
    · simp [e', finSuccEquiv]
    · have hk' : k < l₁.length := by simpa using hk
      have he' : e' ⟨k + 1, hk⟩ = Fin.succ (e ⟨k, hk'⟩) := by
        dsimp only [e', Equiv.trans_apply]
        have h1 : finSuccEquiv l₁.length ⟨k + 1, hk⟩ = some ⟨k, hk'⟩ :=
          finSuccEquiv_succ ⟨k, hk'⟩
        rw [h1]
        rfl
      simp only [he', Fin.val_succ, List.getElem_cons_succ]
      exact he ⟨k, hk'⟩
  | swap x y l =>
    let e' : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      (Equiv.swap (⟨0, by simp⟩ : Fin (l.length + 2)) ⟨1, by simp⟩).trans
        (finCongr (by simp))
    refine ⟨e', fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩ <;> simp [e', Equiv.swap_apply_def]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₁; obtain ⟨e₂, h₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (h₁ i).trans (h₂ (e₁ i))⟩

private theorem list_count_eq_card {α : Type*} [DecidableEq α] (l : List α) (v : α) :
    l.count v = (Finset.univ.filter fun i : Fin l.length ↦ l[i.val]'i.isLt = v).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, beq_iff_eq]
    rw [Finset.card_filter]
    have hsum : (∑ i : Fin (a :: l).length, if (a :: l)[i.val]'i.isLt = v then 1 else 0) =
        (if a = v then 1 else 0) + ∑ i : Fin l.length, if l[i.val]'i.isLt = v then 1 else 0 :=
      Fin.sum_univ_succ (n := l.length)
        (fun i : Fin (l.length + 1) ↦ if (a :: l)[i.val]'i.isLt = v then 1 else 0)
    rw [hsum, ← Finset.card_filter, ← ih]
    by_cases h : a = v <;> simp [h, Nat.add_comm]

/-- Sufficient condition for `x ∈ ThreePartition` via a list of triples summing to `x.bound`. -/
theorem mem_ThreePartition_of_triples {x : ThreePartitionInstance}
    (ts : List (ℕ × ℕ × ℕ)) (hperm : x.items.Perm (flattenTriples ts))
    (hsum : ∀ t ∈ ts, t.1 + t.2.1 + t.2.2 = x.bound)
    (hbnd : ∀ a ∈ x.items, x.bound < 4 * a ∧ 2 * a < x.bound) :
    x ∈ ThreePartition := by
  classical
  have hlen : x.items.length = 3 * ts.length := hperm.length_eq.trans (flattenTriples_length ts)
  obtain ⟨e, he⟩ := perm_exists_equiv hperm
  refine ⟨ts.length, hlen, hbnd, ?_⟩
  have hflen : (flattenTriples ts).length = 3 * ts.length := flattenTriples_length ts
  let g : Fin (3 * ts.length) → Fin (flattenTriples ts).length := fun i ↦ e ⟨i.val, by omega⟩
  let f : Fin (3 * ts.length) → Fin ts.length := fun i ↦
    ⟨(g i).val / 3, by have := (g i).isLt; omega⟩
  have hflat_get : ∀ (j : Fin ts.length) (r : Fin 3),
      (flattenTriples ts)[3 * j.val + r.val]'(by have := j.isLt; have := r.isLt; omega) =
        if r.val = 0 then (ts[j.val]'j.isLt).1
        else if r.val = 1 then (ts[j.val]'j.isLt).2.1
        else (ts[j.val]'j.isLt).2.2 := by
    intro j r
    have hidx : ∀ (l : List (ℕ × ℕ × ℕ)) (k : ℕ) (hk : k < l.length) (s : ℕ) (hs : s < 3),
        (flattenTriples l)[3 * k + s]'(by rw [flattenTriples_length]; omega) =
          if s = 0 then (l[k]'hk).1
          else if s = 1 then (l[k]'hk).2.1
          else (l[k]'hk).2.2 := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons t l ih =>
        intro k hk s hs
        cases k with
        | zero =>
          rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
            simp [flattenTriples]
        | succ k' =>
          have hk' : k' < l.length := by simpa using hk
          have hstep : (flattenTriples (t :: l))[3 * (k' + 1) + s]'(by
              rw [flattenTriples_length]; simp; omega) =
              (flattenTriples l)[3 * k' + s]'(by rw [flattenTriples_length]; omega) := by
            simp only [flattenTriples, List.flatMap_cons]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp; omega
          rw [hstep, ih k' hk' s hs]
          simp
    exact hidx ts j.val j.isLt r.val r.isLt
  have hfiber_bij : ∀ j : Fin ts.length,
      (Finset.univ.filter fun i : Fin (3 * ts.length) ↦ f i = j) =
        (Finset.univ : Finset (Fin 3)).image fun r : Fin 3 ↦
          ⟨(e.symm ⟨3 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩).val,
            by have := (e.symm ⟨3 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩).isLt
               omega⟩ := by
    intro j
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f, g]
    constructor
    · intro hfj
      have hdiv : (e ⟨i.val, by omega⟩).val / 3 = j.val := congrArg Fin.val hfj
      let r : Fin 3 := ⟨(e ⟨i.val, by omega⟩).val % 3, Nat.mod_lt _ (by omega)⟩
      refine ⟨r, ?_⟩
      have hpos : (⟨3 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩ :
          Fin (flattenTriples ts).length) = e ⟨i.val, by omega⟩ := by
        apply Fin.ext; dsimp only [r]; omega
      apply Fin.ext
      dsimp only
      rw [hpos, e.symm_apply_apply]
    · rintro ⟨r, rfl⟩
      apply Fin.ext
      dsimp only
      have h1 : (⟨(e.symm ⟨3 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩).val,
          by omega⟩ : Fin x.items.length) =
          e.symm ⟨3 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩ :=
        Fin.ext rfl
      rw [h1, e.apply_symm_apply]
      dsimp only
      have := r.isLt; omega
  have hinj_r : ∀ j : Fin ts.length, Function.Injective (fun r : Fin 3 ↦
      (⟨(e.symm ⟨3 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩).val,
        by have := (e.symm ⟨3 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩).isLt
           omega⟩ : Fin (3 * ts.length))) := by
    intro j r₁ r₂ h
    have hv : (e.symm ⟨3 * j.val + r₁.val, by have := j.isLt; have := r₁.isLt; omega⟩) =
        (e.symm ⟨3 * j.val + r₂.val, by have := j.isLt; have := r₂.isLt; omega⟩) :=
      Fin.ext (congrArg (fun x : Fin (3 * ts.length) ↦ x.val) h)
    have hv3 : 3 * j.val + r₁.val = 3 * j.val + r₂.val :=
      congrArg (fun x : Fin (flattenTriples ts).length ↦ x.val) (e.symm.injective hv)
    exact Fin.ext (by omega)
  refine ⟨f, ?_, ?_⟩
  · intro j
    rw [hfiber_bij j, Finset.card_image_of_injective _ (hinj_r j), Finset.card_univ,
      Fintype.card_fin]
  · intro j
    rw [hfiber_bij j, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj_r j h)]
    have hterm : ∀ r : Fin 3,
        x.items[(e.symm ⟨3 * j.val + r.val,
            by have := j.isLt; have := r.isLt; omega⟩).val]'(by
              have := (e.symm ⟨3 * j.val + r.val,
                by have := j.isLt; have := r.isLt; omega⟩).isLt
              omega) =
        if r.val = 0 then (ts[j.val]'j.isLt).1
        else if r.val = 1 then (ts[j.val]'j.isLt).2.1
        else (ts[j.val]'j.isLt).2.2 := by
      intro r
      have hget := he (e.symm ⟨3 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩)
      rw [e.apply_symm_apply] at hget
      exact hget.trans (hflat_get j r)
    rw [Fin.sum_univ_three]
    dsimp only
    rw [hterm 0, hterm 1, hterm 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero,
      Nat.reduceEqDiff]
    exact hsum (ts[j.val]'j.isLt) (List.getElem_mem j.isLt)

/-- Extract a list of triples summing to `x.bound` from `x ∈ ThreePartition`. -/
theorem exists_triples_of_mem_ThreePartition {x : ThreePartitionInstance}
    (hx : x ∈ ThreePartition) :
    ∃ ts : List (ℕ × ℕ × ℕ), x.items.Perm (flattenTriples ts) ∧
      ∀ t ∈ ts, t.1 + t.2.1 + t.2.2 = x.bound := by
  classical
  rcases hx with ⟨n, hlen, _, f, hcard, hsum⟩
  have hfib_list : ∀ j : Fin n, ∃ a b c : Fin (3 * n),
      (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j) = {a, b, c} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro j
    obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp (hcard j)
    exact ⟨a, b, c, hEq, hab, hac, hbc⟩
  choose fa fb fc hfeq hfab hfac hfbc using hfib_list
  let ts : List (ℕ × ℕ × ℕ) := (List.finRange n).map fun j ↦
    (x.items[(fa j).val]'(by omega),
     x.items[(fb j).val]'(by omega),
     x.items[(fc j).val]'(by omega))
  refine ⟨ts, ?_, ?_⟩
  · rw [List.perm_iff_count]
    intro v
    have hcnt_items : x.items.count v =
        (Finset.univ.filter fun i : Fin (3 * n) ↦ x.items[i.val]'(by omega) = v).card := by
      rw [list_count_eq_card]
      symm
      refine Finset.card_bij (fun (i : Fin (3 * n)) _ ↦ (⟨i.val, by omega⟩ : Fin x.items.length))
        ?_ (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun y : Fin x.items.length ↦ y.val) h)) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, by omega⟩, by simp [hi], Fin.ext rfl⟩
    have hcnt_part :
        (Finset.univ.filter fun i : Fin (3 * n) ↦ x.items[i.val]'(by omega) = v).card =
        ∑ j : Fin n,
          ((Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).filter
            fun i ↦ x.items[i.val]'(by omega) = v).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h ↦ ⟨f i, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
    have hcnt_j : ∀ j : Fin n,
        ((Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).filter
          fun i ↦ x.items[i.val]'(by omega) = v).card =
        ([x.items[(fa j).val]'(by omega), x.items[(fb j).val]'(by omega),
          x.items[(fc j).val]'(by omega)] : List ℕ).count v := by
      intro j
      rw [hfeq j]
      have h1 := hfab j; have h2 := hfac j; have h3 := hfbc j
      simp only [Finset.filter_insert, Finset.filter_singleton, List.count_cons, List.count_nil,
        beq_iff_eq]
      by_cases ha : x.items[(fa j).val]'(by omega) = v <;>
      by_cases hb : x.items[(fb j).val]'(by omega) = v <;>
      by_cases hc : x.items[(fc j).val]'(by omega) = v <;>
      simp [ha, hb, hc, h1, h2, h3]
    rw [hcnt_items, hcnt_part, count_flattenTriples]
    simp only [ts, List.map_map, Function.comp_def]
    have hfinRange_sum :
        ((List.finRange n).map (fun j : Fin n ↦
          ([x.items[(fa j).val]'(by omega), x.items[(fb j).val]'(by omega),
            x.items[(fc j).val]'(by omega)] : List ℕ).count v)).sum =
        ∑ j : Fin n,
          ([x.items[(fa j).val]'(by omega), x.items[(fb j).val]'(by omega),
            x.items[(fc j).val]'(by omega)] : List ℕ).count v := by
      rw [← Fin.sum_univ_def]
    change (∑ j : Fin n, ((Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).filter
        fun i ↦ x.items[i.val]'(by omega) = v).card) = _
    rw [hfinRange_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hcnt_j j
  · intro t ht
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    have hs := hsum j
    rw [hfeq j, Finset.sum_insert (by simp [hfab j, hfac j]),
      Finset.sum_insert (by simp [hfbc j]), Finset.sum_singleton] at hs
    dsimp only
    omega

/-! ### Carry-free mixed-radix encoding and collision-free tags -/

/-- Mixed-radix encoding of 5 digits `(d0, d1, d2, d3, tag)` with bases `(R₀, R₁, R₂, 10)`. -/
def mrEnc (R₀ R₁ R₂ d0 d1 d2 d3 tag : ℕ) : ℕ :=
  d0 + R₀ * (d1 + R₁ * (d2 + R₂ * (d3 + 10 * tag)))

/-- Unfolding equation for `mrEnc`. -/
theorem mrEnc_eq (R₀ R₁ R₂ d0 d1 d2 d3 tag : ℕ) :
    mrEnc R₀ R₁ R₂ d0 d1 d2 d3 tag = d0 + R₀ * (d1 + R₁ * (d2 + R₂ * (d3 + 10 * tag))) := by
  unfold mrEnc; rfl

/-- Congruence lemma for `mrEnc` across its 5 digit arguments. -/
theorem mrEnc_congr {R₀ R₁ R₂ a0 a1 a2 a3 atag b0 b1 b2 b3 btag : ℕ}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : atag = btag) :
    mrEnc R₀ R₁ R₂ a0 a1 a2 a3 atag = mrEnc R₀ R₁ R₂ b0 b1 b2 b3 btag := by
  subst h0 h1 h2 h3 h4; rfl

/-- Extract the top digit `tag` from `mrEnc R₀ R₁ R₂ d0 d1 d2 d3 tag`. -/
def mrTag (R₀ R₁ R₂ v : ℕ) : ℕ := (((v / R₀) / R₁) / R₂) / 10

/-- Coarse magnitude bounds on `mrEnc`. -/
theorem mrEnc_bounds {R₀ R₁ R₂ d0 d1 d2 d3 tag : ℕ}
    (h0 : d0 < R₀) (h1 : d1 < R₁) (h2 : d2 < R₂) :
    R₀ * R₁ * R₂ * (d3 + 10 * tag) ≤ mrEnc R₀ R₁ R₂ d0 d1 d2 d3 tag ∧
    mrEnc R₀ R₁ R₂ d0 d1 d2 d3 tag < R₀ * R₁ * R₂ * (d3 + 10 * tag + 1) := by
  rw [mrEnc_eq]
  have hd1 : d1 + 1 ≤ R₁ := by omega
  have hd2 : d2 + 1 ≤ R₂ := by omega
  have h1' : d0 + R₀ * d1 + 1 ≤ R₀ * R₁ := by nlinarith
  have hmul2 : R₀ * R₁ * (d2 + 1) ≤ R₀ * R₁ * R₂ := Nat.mul_le_mul_left _ hd2
  have h2' : d0 + R₀ * (d1 + R₁ * d2) < R₀ * R₁ * R₂ := by
    have : d0 + R₀ * (d1 + R₁ * d2) = d0 + R₀ * d1 + R₀ * R₁ * d2 := by ring
    have : R₀ * R₁ * (d2 + 1) = R₀ * R₁ * d2 + R₀ * R₁ := by ring
    omega
  have hexp : d0 + R₀ * (d1 + R₁ * (d2 + R₂ * (d3 + 10 * tag))) =
      (d0 + R₀ * (d1 + R₁ * d2)) + R₀ * R₁ * R₂ * (d3 + 10 * tag) := by ring
  have hexp1 : R₀ * R₁ * R₂ * (d3 + 10 * tag + 1) =
      R₀ * R₁ * R₂ + R₀ * R₁ * R₂ * (d3 + 10 * tag) := by ring
  rw [hexp, hexp1]
  exact ⟨Nat.le_add_left _ _, Nat.add_lt_add_right h2' _⟩

/-- Adding three mixed-radix numbers adds digits componentwise. -/
theorem mrEnc_add_three (R₀ R₁ R₂ a0 a1 a2 a3 atag b0 b1 b2 b3 btag
    c0 c1 c2 c3 ctag : ℕ) :
    mrEnc R₀ R₁ R₂ a0 a1 a2 a3 atag + mrEnc R₀ R₁ R₂ b0 b1 b2 b3 btag +
      mrEnc R₀ R₁ R₂ c0 c1 c2 c3 ctag =
    mrEnc R₀ R₁ R₂ (a0 + b0 + c0) (a1 + b1 + c1) (a2 + b2 + c2)
      (a3 + b3 + c3) (atag + btag + ctag) := by
  simp only [mrEnc_eq]; ring

/-- Injectivity of `mrEnc` when all lower digits are strictly below their radices. -/
theorem mrEnc_inj {R₀ R₁ R₂ a0 a1 a2 a3 atag b0 b1 b2 b3 btag : ℕ}
    (ha0 : a0 < R₀) (ha1 : a1 < R₁) (ha2 : a2 < R₂) (ha3 : a3 < 10)
    (hb0 : b0 < R₀) (hb1 : b1 < R₁) (hb2 : b2 < R₂) (hb3 : b3 < 10)
    (heq : mrEnc R₀ R₁ R₂ a0 a1 a2 a3 atag = mrEnc R₀ R₁ R₂ b0 b1 b2 b3 btag) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ atag = btag := by
  have hR0 : 0 < R₀ := by omega
  have hR1 : 0 < R₁ := by omega
  have hR2 : 0 < R₂ := by omega
  have peel : ∀ {R x y p q : ℕ}, 0 < R → x < R → y < R → x + R * p = y + R * q →
      x = y ∧ p = q := by
    intro R x y p q hR hx hy h
    have hmod : x = y := by
      have h1 := congrArg (· % R) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
      exact h1
    refine ⟨hmod, ?_⟩
    subst hmod
    exact Nat.eq_of_mul_eq_mul_left hR (by omega)
  rw [mrEnc_eq, mrEnc_eq] at heq
  obtain ⟨e0, heq1⟩ := peel hR0 ha0 hb0 heq
  obtain ⟨e1, heq2⟩ := peel hR1 ha1 hb1 heq1
  obtain ⟨e2, heq3⟩ := peel hR2 ha2 hb2 heq2
  obtain ⟨e3, e4⟩ := peel (by omega : 0 < 10) ha3 hb3 heq3
  exact ⟨e0, e1, e2, e3, e4⟩

/-- `mrTag` recovers `tag` when lower digits are below their radices. -/
theorem mrTag_mrEnc {R₀ R₁ R₂ d0 d1 d2 d3 tag : ℕ}
    (h0 : d0 < R₀) (h1 : d1 < R₁) (h2 : d2 < R₂) (h3 : d3 < 10) :
    mrTag R₀ R₁ R₂ (mrEnc R₀ R₁ R₂ d0 d1 d2 d3 tag) = tag := by
  unfold mrTag
  rw [mrEnc_eq]
  have hR0 : 0 < R₀ := by omega
  have hR1 : 0 < R₁ := by omega
  have hR2 : 0 < R₂ := by omega
  rw [Nat.add_mul_div_left _ _ hR0, Nat.div_eq_of_lt h0, zero_add,
    Nat.add_mul_div_left _ _ hR1, Nat.div_eq_of_lt h1, zero_add,
    Nat.add_mul_div_left _ _ hR2, Nat.div_eq_of_lt h2, zero_add,
    Nat.add_mul_div_left _ _ (by omega : 0 < 10), Nat.div_eq_of_lt h3, zero_add]

/-- Every item produced in the main branch of `toThreePartition` satisfies `B / 4 < a < B / 2`. -/
theorem mrEnc_quarter_half {R₀ R₁ R₂ U m d0 d1 d2 d3 tag : ℕ}
    (hR0 : R₀ = 3 * U + 1) (hR1 : R₁ = 6 * m + 1) (hR2 : R₂ = 6 * m * m + 1)
    (hd0 : d0 < R₀) (hd1 : d1 < R₁) (hd2 : d2 < R₂)
    (hd3 : d3 ≤ 3) (ht1 : 27 ≤ tag) (ht2 : tag ≤ 45) :
    mrEnc R₀ R₁ R₂ U (2 * m) (2 * m * m) 5 100 < 4 * mrEnc R₀ R₁ R₂ d0 d1 d2 d3 tag ∧
    2 * mrEnc R₀ R₁ R₂ d0 d1 d2 d3 tag < mrEnc R₀ R₁ R₂ U (2 * m) (2 * m * m) 5 100 := by
  have hB := mrEnc_bounds (R₀ := R₀) (R₁ := R₁) (R₂ := R₂)
    (d0 := U) (d1 := 2 * m) (d2 := 2 * m * m) (d3 := 5) (tag := 100)
    (by omega) (by omega) (by nlinarith)
  have ha := mrEnc_bounds hd0 hd1 hd2 (d3 := d3) (tag := tag)
  have hP : 1 ≤ R₀ * R₁ * R₂ := by
    have : 1 ≤ R₀ := by omega
    have : 1 ≤ R₁ := by omega
    have : 1 ≤ R₂ := by omega
    nlinarith
  constructor <;> nlinarith

/-- The 9 collision-free gadget tags in `[27, 45]` whose only 3-element sums equal to `100` are
the 5 intended gadget triple types. -/
@[expose] def tagList : List ℕ := [27, 28, 31, 32, 33, 37, 40, 42, 45]

/-- Membership characterization for `tagList`. -/
theorem mem_tagList_iff (t : ℕ) :
    t ∈ tagList ↔ t = 27 ∨ t = 28 ∨ t = 31 ∨ t = 32 ∨ t = 33 ∨ t = 37 ∨ t = 40 ∨ t = 42 ∨ t = 45 :=
  by simp [tagList]

private def sort3 (a b c : ℕ) : List ℕ :=
  let x := min a b
  let y := max a b
  if c ≤ x then [c, x, y] else if c ≤ y then [x, c, y] else [x, y, c]

private theorem perm_sort3 (a b c : ℕ) : ([a, b, c] : List ℕ).Perm (sort3 a b c) := by
  unfold sort3
  dsimp only
  have h2 : ([a, b, c] : List ℕ).Perm [min a b, max a b, c] := by
    by_cases h : a ≤ b
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right (by omega), max_eq_left (by omega)]
      exact List.Perm.swap _ _ _
  refine h2.trans ?_
  split_ifs
  · exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  · exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · exact List.Perm.refl _

/-- Exhaustive classification of triples from `tagList` summing to `100`. -/
theorem tag_triple_classify {a b c : ℕ}
    (ha : a ∈ tagList) (hb : b ∈ tagList) (hc : c ∈ tagList) (hsum : a + b + c = 100) :
    ([a, b, c] : List ℕ).Perm [27, 28, 45] ∨
    ([a, b, c] : List ℕ).Perm [27, 40, 33] ∨
    ([a, b, c] : List ℕ).Perm [27, 31, 42] ∨
    ([a, b, c] : List ℕ).Perm [28, 40, 32] ∨
    ([a, b, c] : List ℕ).Perm [31, 32, 37] := by
  have hall : tagList.all (fun x ↦ tagList.all (fun y ↦ tagList.all (fun z ↦
      !(x + y + z == 100) ||
      (sort3 x y z == [27, 28, 45] || sort3 x y z == [27, 33, 40] ||
       sort3 x y z == [27, 31, 42] || sort3 x y z == [28, 32, 40] ||
       sort3 x y z == [31, 32, 37])))) = true := by decide
  have h1 := List.all_eq_true.mp hall a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have h3 := List.all_eq_true.mp h2 c hc
  simp only [hsum, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq] at h3
  have hp := perm_sort3 a b c
  rcases h3 with (((h | h) | h) | h) | h
  · exact Or.inl (h ▸ hp)
  · exact Or.inr (Or.inl ((h ▸ hp).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))
  · exact Or.inr (Or.inr (Or.inl (h ▸ hp)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((h ▸ hp).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h ▸ hp))))

/-! ### Helper primitives and the reduction `toThreePartition` -/

/-- Boolean check that a list has length 3 with pairwise distinct elements. -/
def isTriple3P (S : List ℕ) : Bool :=
  (S.length == 3) && (S.headD 0 != S.tail.headD 0) &&
    (S.headD 0 != S.tail.tail.headD 0) && (S.tail.headD 0 != S.tail.tail.headD 0)

/-- Specification of `isTriple3P`. -/
theorem isTriple3P_iff (S : List ℕ) :
    isTriple3P S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp [isTriple3P, List.nodup_cons, and_assoc, and_left_comm, and_comm]

/-- Deduplicated ground universe of a 3XC instance `C`. -/
def univList (C : List (List ℕ)) : List ℕ :=
  (⟨C.flatten, []⟩ : Graph).distinctVertices

/-- `univList C` has no duplicates. -/
theorem univList_nodup (C : List (List ℕ)) : (univList C).Nodup :=
  Graph.nodup_distinctVertices _

/-- Membership in `univList C` coincides with membership in `C.flatten`. -/
theorem mem_univList {C : List (List ℕ)} {u : ℕ} :
    u ∈ univList C ↔ u ∈ C.flatten :=
  Graph.mem_distinctVertices

/-- Zero-based index of `x` in `Ulist` (defaulting to `0` if absent). -/
def rankOf (Ulist : List ℕ) (x : ℕ) : ℕ :=
  ((Ulist.zipIdx.filter fun p ↦ decide (p.1 = x)).headD (0, 0)).2

/-- Specification of `rankOf` for elements of `Ulist`. -/
theorem rankOf_spec {Ulist : List ℕ} {x : ℕ} (hx : x ∈ Ulist) :
    ∃ hlt : rankOf Ulist x < Ulist.length, Ulist[rankOf Ulist x]'hlt = x := by
  have hfil_ne : (Ulist.zipIdx.filter fun p ↦ decide (p.1 = x)) ≠ [] := by
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
    intro hemp
    have hmem : (x, i) ∈ Ulist.zipIdx.filter fun p ↦ decide (p.1 = x) := by
      rw [List.mem_filter]
      refine ⟨?_, by simp⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hget, hi]
    rw [hemp] at hmem; simp at hmem
  have hhead : (Ulist.zipIdx.filter fun p ↦ decide (p.1 = x)).headD (0, 0) ∈
      Ulist.zipIdx.filter fun p ↦ decide (p.1 = x) := by
    cases h : Ulist.zipIdx.filter fun p ↦ decide (p.1 = x) with
    | nil => exact absurd h hfil_ne
    | cons p ps => simp
  rw [List.mem_filter] at hhead
  have hzip := (List.mem_zipIdx_iff_getElem? (l := Ulist)).mp hhead.1
  have hlt : rankOf Ulist x < Ulist.length := by
    by_contra hge
    have hnone : Ulist[rankOf Ulist x]? = none := List.getElem?_eq_none (by omega)
    rw [show Ulist[((Ulist.zipIdx.filter fun p ↦ decide (p.1 = x)).headD (0, 0)).2]? = none from
      hnone] at hzip
    simp at hzip
  refine ⟨hlt, ?_⟩
  have hsome : Ulist[rankOf Ulist x]? =
      some ((Ulist.zipIdx.filter fun p ↦ decide (p.1 = x)).headD (0, 0)).1 := by
    simpa [rankOf] using hzip
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hsome
  exact hsome.trans (of_decide_eq_true hhead.2)

/-- `rankOf` inverts indexing on a duplicate-free list. -/
theorem rankOf_getElem {Ulist : List ℕ} (hnodup : Ulist.Nodup)
    {u : ℕ} (hu : u < Ulist.length) :
    rankOf Ulist (Ulist[u]'hu) = u := by
  obtain ⟨hlt, hget⟩ := rankOf_spec (List.getElem_mem hu)
  exact (List.Nodup.getElem_inj_iff hnodup).mp hget

/-- `rankOf` is injective on elements of `Ulist`. -/
theorem rankOf_inj {Ulist : List ℕ} {x y : ℕ} (hx : x ∈ Ulist) (hy : y ∈ Ulist)
    (heq : rankOf Ulist x = rankOf Ulist y) : x = y := by
  obtain ⟨h1, hg1⟩ := rankOf_spec hx
  obtain ⟨h2, hg2⟩ := rankOf_spec hy
  rw [← hg1, ← hg2]
  simp only [heq]

/-- Decompose a nodup 3-element list into its three distinct elements. -/
theorem triple_elems {S : List ℕ} (hS : S.length = 3 ∧ S.Nodup) :
    S = [S.headD 0, S.tail.headD 0, S.tail.tail.headD 0] ∧
    S.headD 0 ≠ S.tail.headD 0 ∧ S.headD 0 ≠ S.tail.tail.headD 0 ∧
    S.tail.headD 0 ≠ S.tail.tail.headD 0 := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hS
  · simp at hS
  · simp at hS
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    exact ⟨rfl, hS.2.1.1, hS.2.1.2, hS.2.2.1⟩
  · simp at hS

/-- Bounds on `(univList C).length` for nonempty valid 3XC instances. -/
theorem valid_univ_bounds {C : List (List ℕ)} (hne : C ≠ [])
    (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) :
    0 < (univList C).length ∧ (univList C).length ≤ 3 * C.length := by
  constructor
  · cases C with
    | nil => exact absurd rfl hne
    | cons S Cs =>
      have hS := htrip S (by simp)
      cases S with
      | nil => simp at hS
      | cons x xs =>
        have hx : x ∈ univList ((x :: xs) :: Cs) := mem_univList.mpr (by simp)
        exact List.length_pos_of_mem hx
  · have hsub : (univList C).toFinset ⊆ C.flatten.toFinset := fun x hx ↦
      List.mem_toFinset.mpr (mem_univList.mp (List.mem_toFinset.mp hx))
    have h1 : (univList C).length = (univList C).toFinset.card :=
      (List.toFinset_card_of_nodup (univList_nodup C)).symm
    have h2 : (univList C).toFinset.card ≤ C.flatten.toFinset.card := Finset.card_le_card hsub
    have h3 : C.flatten.toFinset.card ≤ C.flatten.length := List.toFinset_card_le _
    have h4 : ∀ L : List (List ℕ), (∀ S ∈ L, S.length = 3 ∧ S.Nodup) →
        L.flatten.length = 3 * L.length := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons S Cs ih =>
        intro hL
        have hS := hL S (by simp)
        have hCs : ∀ T ∈ Cs, T.length = 3 ∧ T.Nodup := fun T hT ↦ hL T (by simp [hT])
        simp only [List.flatten_cons, List.length_append, List.length_cons, hS.1, ih hCs]
        omega
    have hlen4 := h4 C htrip
    omega

/-- Any exact cover `D` of a valid 3XC instance `C` satisfies `(univList C).length = 3 * D.card`. -/
theorem exactCover_univ_mod3 {C : List (List ℕ)} {D : Finset (List ℕ)}
    (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) (hD : IsExactCover C D) :
    (univList C).length = 3 * D.card := by
  classical
  rw [← List.toFinset_card_of_nodup (univList_nodup C)]
  have hsum_eq :
      ∑ u ∈ (univList C).toFinset, (D.filter (u ∈ ·)).card = (univList C).toFinset.card := by
      calc ∑ u ∈ (univList C).toFinset, (D.filter (u ∈ ·)).card
          = ∑ _u ∈ (univList C).toFinset, 1 := Finset.sum_congr rfl fun u hu ↦
              hD.2 u (mem_univList.mp (List.mem_toFinset.mp hu))
        _ = (univList C).toFinset.card := by simp
  rw [← hsum_eq]
  have hswap : ∑ u ∈ (univList C).toFinset, (D.filter (u ∈ ·)).card =
      ∑ S ∈ D, ((univList C).toFinset.filter (· ∈ S)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
  rw [hswap]
  have hS_card : ∀ S ∈ D, ((univList C).toFinset.filter (· ∈ S)).card = 3 := by
    intro S hS
    have hSC : S ∈ C := hD.1 S hS
    have hEq : (univList C).toFinset.filter (· ∈ S) = S.toFinset := by
      ext u
      simp only [Finset.mem_filter, List.mem_toFinset, mem_univList, List.mem_flatten]
      exact ⟨fun h ↦ h.2, fun hu ↦ ⟨⟨S, hSC, hu⟩, hu⟩⟩
    rw [hEq, List.toFinset_card_of_nodup (htrip S hSC).2, (htrip S hSC).1]
  calc ∑ S ∈ D, ((univList C).toFinset.filter (· ∈ S)).card
      = ∑ _S ∈ D, 3 := Finset.sum_congr rfl hS_card
    _ = 3 * D.card := by simp [Nat.mul_comm]

/-- Mixed-radix gadget 3-Partition instance constructed on valid nonempty `ThreeExactCover`
inputs. -/
@[expose] def tpCoreInstance (C : List (List ℕ)) : ThreePartitionInstance :=
  let Ulist := univList C
  let m := C.length
  let U := Ulist.length
  let q := U / 3
  let R₀ := 3 * U + 1
  let R₁ := 6 * m + 1
  let R₂ := 6 * m * m + 1
  let eItems := Ulist.zipIdx.flatMap fun p ↦
    mrEnc R₀ R₁ R₂ p.2 0 0 1 27 ::
      List.replicate ((C.filter fun S ↦ decide (p.1 ∈ S)).length - 1)
        (mrEnc R₀ R₁ R₂ p.2 0 0 2 27)
  let kItems := C.zipIdx.flatMap fun sk ↦
    let S := sk.1
    let k := sk.2
    let a := rankOf Ulist (S.headD 0)
    let b := rankOf Ulist (S.tail.headD 0)
    let c := rankOf Ulist (S.tail.tail.headD 0)
    [ mrEnc R₀ R₁ R₂ (U - a) (2 * m - k) (2 * m * m - k * k) 2 45,
      mrEnc R₀ R₁ R₂ (U - b) (2 * m - k) (2 * m * m - k * k) 2 33,
      mrEnc R₀ R₁ R₂ (U - c) (2 * m - 2 * k) (2 * m * m - 2 * k * k) 2 42,
      mrEnc R₀ R₁ R₂ 0 k (k * k) 2 28,
      mrEnc R₀ R₁ R₂ 0 k (k * k) 1 28,
      mrEnc R₀ R₁ R₂ 0 k (k * k) 2 40,
      mrEnc R₀ R₁ R₂ 0 k (k * k) 1 40,
      mrEnc R₀ R₁ R₂ 0 (2 * k) (2 * k * k) 2 31,
      mrEnc R₀ R₁ R₂ 0 (2 * k) (2 * k * k) 1 31,
      mrEnc R₀ R₁ R₂ U (2 * m - 2 * k) (2 * m * m - 2 * k * k) 3 32,
      mrEnc R₀ R₁ R₂ U (2 * m - 2 * k) (2 * m * m - 2 * k * k) 1 32 ]
  let gItems := List.replicate q (mrEnc R₀ R₁ R₂ 0 0 0 3 37) ++
    List.replicate (m - q) (mrEnc R₀ R₁ R₂ 0 0 0 0 37)
  ⟨eItems ++ kItems ++ gItems, mrEnc R₀ R₁ R₂ U (2 * m) (2 * m * m) 5 100⟩

/-- Polynomial-time mixed-radix reduction from `ThreeExactCover` (`encNatSetList`) to unary
`ThreePartition` (`encUnaryThreePartition`). -/
@[expose] def toThreePartition (C : List (List ℕ)) : ThreePartitionInstance :=
  if C.isEmpty then ⟨[3, 3, 4], 10⟩
  else if C.all isTriple3P && ((univList C).length % 3 == 0) then tpCoreInstance C
  else ⟨[3], 10⟩

/-- On a nonempty invalid input, `toThreePartition` outputs the fixed NO-instance `⟨[3], 10⟩`. -/
theorem toThreePartition_of_invalid {C : List (List ℕ)} (hne : C.isEmpty = false)
    (hinv : (C.all isTriple3P && ((univList C).length % 3 == 0)) = false) :
    toThreePartition C = ⟨[3], 10⟩ := by
  unfold toThreePartition; simp [hne, hinv]

/-- On a nonempty valid input, `toThreePartition C` equals `tpCoreInstance C`. -/
theorem toThreePartition_of_valid {C : List (List ℕ)} (hne : C.isEmpty = false)
    (hval : (C.all isTriple3P && ((univList C).length % 3 == 0)) = true) :
    toThreePartition C = tpCoreInstance C := by
  unfold toThreePartition; simp [hne, hval]

/-- Trivial fixed YES-instance of `ThreePartition`. -/
theorem fixedYes3P_mem : (⟨[3, 3, 4], 10⟩ : ThreePartitionInstance) ∈ ThreePartition := by
  refine mem_ThreePartition_of_triples [(3, 3, 4)] (by simp [flattenTriples])
    (by intro t ht; simp only [List.mem_singleton] at ht; rw [ht]; rfl) ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  dsimp only
  rcases ha with rfl | rfl | rfl <;> omega

/-- Trivial fixed NO-instance of `ThreePartition`. -/
theorem fixedNo3P_notMem : (⟨[3], 10⟩ : ThreePartitionInstance) ∉ ThreePartition := by
  rintro ⟨n, hlen, _, _⟩
  simp only [List.length_singleton] at hlen
  omega

/-! ### Forward correctness direction: `ThreeExactCover → ThreePartition` -/

/-- Forward direction of the reduction: every YES-instance of `ThreeExactCover` maps to a
YES-instance of `ThreePartition`. -/
theorem toThreePartition_of_mem {C : List (List ℕ)} (hC : C ∈ ThreeExactCover) :
    toThreePartition C ∈ ThreePartition := by
  classical
  unfold toThreePartition tpCoreInstance
  by_cases hemp : C.isEmpty = true
  · simp only [hemp, ↓reduceIte]; exact fixedYes3P_mem
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hne : C ≠ [] := fun h ↦ hemp (by simp [h])
    rcases hC with ⟨htrip, D, hDC, hDcov⟩
    set Ulist := univList C
    set m := C.length
    set U := Ulist.length
    have hm_pos : 1 ≤ m := List.length_pos_of_ne_nil hne
    have hU_bnds := valid_univ_bounds hne htrip
    have hU3 : U = 3 * D.card := exactCover_univ_mod3 htrip ⟨hDC, hDcov⟩
    have hvalid : (C.all isTriple3P && (U % 3 == 0)) = true := by
      have h1 : C.all isTriple3P = true :=
        List.all_eq_true.mpr fun S hS ↦ (isTriple3P_iff S).mpr (htrip S hS)
      have h2 : (U % 3 == 0) = true := by rw [hU3]; simp
      simp [h1, h2]
    simp only [hvalid, ↓reduceIte]
    set q := U / 3
    have hDcard : D.card = q := by omega
    have hU_le : U ≤ 3 * m := hU_bnds.2
    have hqm : q ≤ m := by omega
    set R₀ := 3 * U + 1
    set R₁ := 6 * m + 1
    set R₂ := 6 * m * m + 1
    have hR2_eq : R₂ = 6 * m * m + 1 := rfl
    let E_real (u : ℕ) := mrEnc R₀ R₁ R₂ u 0 0 1 27
    let E_dum (u : ℕ) := mrEnc R₀ R₁ R₂ u 0 0 2 27
    let aOf (S : List ℕ) := rankOf Ulist (S.headD 0)
    let bOf (S : List ℕ) := rankOf Ulist (S.tail.headD 0)
    let cOf (S : List ℕ) := rankOf Ulist (S.tail.tail.headD 0)
    let L0 (k a : ℕ) := mrEnc R₀ R₁ R₂ (U - a) (2 * m - k) (2 * m * m - k * k) 2 45
    let L1 (k b : ℕ) := mrEnc R₀ R₁ R₂ (U - b) (2 * m - k) (2 * m * m - k * k) 2 33
    let L2 (k c : ℕ) := mrEnc R₀ R₁ R₂ (U - c) (2 * m - 2 * k) (2 * m * m - 2 * k * k) 2 42
    let S0_hi (k : ℕ) := mrEnc R₀ R₁ R₂ 0 k (k * k) 2 28
    let S0_lo (k : ℕ) := mrEnc R₀ R₁ R₂ 0 k (k * k) 1 28
    let S1_hi (k : ℕ) := mrEnc R₀ R₁ R₂ 0 k (k * k) 2 40
    let S1_lo (k : ℕ) := mrEnc R₀ R₁ R₂ 0 k (k * k) 1 40
    let S2_hi (k : ℕ) := mrEnc R₀ R₁ R₂ 0 (2 * k) (2 * k * k) 2 31
    let S2_lo (k : ℕ) := mrEnc R₀ R₁ R₂ 0 (2 * k) (2 * k * k) 1 31
    let M_hi (k : ℕ) := mrEnc R₀ R₁ R₂ U (2 * m - 2 * k) (2 * m * m - 2 * k * k) 3 32
    let M_lo (k : ℕ) := mrEnc R₀ R₁ R₂ U (2 * m - 2 * k) (2 * m * m - 2 * k * k) 1 32
    let G_in := mrEnc R₀ R₁ R₂ 0 0 0 3 37
    let G_out := mrEnc R₀ R₁ R₂ 0 0 0 0 37
    let eItems := Ulist.zipIdx.flatMap fun p ↦
      E_real p.2 ::
        List.replicate ((C.filter fun S ↦ decide (p.1 ∈ S)).length - 1) (E_dum p.2)
    let kItems := C.zipIdx.flatMap fun sk ↦
      [ L0 sk.2 (aOf sk.1), L1 sk.2 (bOf sk.1), L2 sk.2 (cOf sk.1),
        S0_hi sk.2, S0_lo sk.2, S1_hi sk.2, S1_lo sk.2,
        S2_hi sk.2, S2_lo sk.2, M_hi sk.2, M_lo sk.2 ]
    let gItems := List.replicate q G_in ++ List.replicate (m - q) G_out
    let items := eItems ++ kItems ++ gItems
    have hranks : ∀ S ∈ C,
        aOf S < U ∧ bOf S < U ∧ cOf S < U ∧
        aOf S ≠ bOf S ∧ aOf S ≠ cOf S ∧ bOf S ≠ cOf S ∧
        ∀ u : Fin U, (Ulist[u.val]'u.isLt ∈ S ↔
          u.val = aOf S ∨ u.val = bOf S ∨ u.val = cOf S) := by
      intro S hS
      obtain ⟨hSeq, hab, hac, hbc⟩ := triple_elems (htrip S hS)
      have hma : S.headD 0 ∈ Ulist :=
        mem_univList.mpr (List.mem_flatten.mpr ⟨S, hS, by rw [hSeq]; simp⟩)
      have hmb : S.tail.headD 0 ∈ Ulist :=
        mem_univList.mpr (List.mem_flatten.mpr ⟨S, hS, by rw [hSeq]; simp⟩)
      have hmc : S.tail.tail.headD 0 ∈ Ulist :=
        mem_univList.mpr (List.mem_flatten.mpr ⟨S, hS, by rw [hSeq]; simp⟩)
      obtain ⟨ha1, ha2⟩ := rankOf_spec hma
      obtain ⟨hb1, hb2⟩ := rankOf_spec hmb
      obtain ⟨hc1, hc2⟩ := rankOf_spec hmc
      refine ⟨ha1, hb1, hc1,
        fun h ↦ hab (rankOf_inj hma hmb h),
        fun h ↦ hac (rankOf_inj hma hmc h),
        fun h ↦ hbc (rankOf_inj hmb hmc h), fun u ↦ ?_⟩
      have hmemS : Ulist[u.val]'u.isLt ∈ S ↔
          Ulist[u.val]'u.isLt = S.headD 0 ∨ Ulist[u.val]'u.isLt = S.tail.headD 0 ∨
          Ulist[u.val]'u.isLt = S.tail.tail.headD 0 := by
        conv_lhs => rw [hSeq]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
      rw [hmemS]
      constructor
      · rintro (h | h | h)
        · left; dsimp only [aOf]; rw [← h, rankOf_getElem (univList_nodup C) u.isLt]
        · right; left; dsimp only [bOf]; rw [← h, rankOf_getElem (univList_nodup C) u.isLt]
        · right; right; dsimp only [cOf]; rw [← h, rankOf_getElem (univList_nodup C) u.isLt]
      · rintro (h | h | h)
        · left; dsimp only [aOf] at h; rw [← ha2]; simp only [h]
        · right; left; dsimp only [bOf] at h; rw [← hb2]; simp only [h]
        · right; right; dsimp only [cOf] at h; rw [← hc2]; simp only [h]
    have hitems_qh : ∀ v ∈ items,
        mrEnc R₀ R₁ R₂ U (2 * m) (2 * m * m) 5 100 < 4 * v ∧
        2 * v < mrEnc R₀ R₁ R₂ U (2 * m) (2 * m * m) 5 100 := by
      intro v hv
      simp only [items, List.mem_append] at hv
      rcases hv with (he | hk) | hg
      · simp only [eItems, List.mem_flatMap, List.mem_cons, List.mem_replicate] at he
        rcases he with ⟨p, hp, rfl | ⟨_, rfl⟩⟩
        all_goals
          have hzip := (List.mem_zipIdx_iff_getElem? (l := Ulist)).mp hp
          have hp2 : p.2 < U := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hzip; simp at hzip
          exact mrEnc_quarter_half rfl rfl rfl (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
      · simp only [kItems, List.mem_flatMap] at hk
        rcases hk with ⟨sk, hsk, hv'⟩
        have hzip := (List.mem_zipIdx_iff_getElem? (l := C)).mp hsk
        have hk2 : sk.2 < m := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hzip; simp at hzip
        have hk2sq : sk.2 * sk.2 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        have h2m2 : 2 * m * m < R₂ := by nlinarith
        have hsk : sk.2 * sk.2 < R₂ := by nlinarith
        have h2sk : 2 * sk.2 * sk.2 < R₂ := by nlinarith
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          exact mrEnc_quarter_half rfl rfl rfl (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
      · simp only [gItems, List.mem_append, List.mem_replicate] at hg
        rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩
        all_goals
          exact mrEnc_quarter_half rfl rfl rfl (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
    have hmr_eq_iff : ∀ {a0 a1 a2 a3 atag b0 b1 b2 b3 btag : ℕ},
        a0 ≤ U → a1 ≤ 2 * m → a2 ≤ 2 * m * m → a3 ≤ 3 →
        b0 ≤ U → b1 ≤ 2 * m → b2 ≤ 2 * m * m → b3 ≤ 3 →
        (mrEnc R₀ R₁ R₂ a0 a1 a2 a3 atag = mrEnc R₀ R₁ R₂ b0 b1 b2 b3 btag ↔
          a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ atag = btag) := by
      intro a0 a1 a2 a3 atag b0 b1 b2 b3 btag ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
      have h2m2 : 2 * m * m < R₂ := by nlinarith
      refine ⟨fun h ↦ mrEnc_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) h, ?_⟩
      rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
    have hex_idx : ∀ S ∈ D, ∃ k : Fin m, C[k.val]'k.isLt = S := by
      intro S hS
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hDC S hS)
      exact ⟨⟨k, hk⟩, hget⟩
    let idxOf : List ℕ → Fin m := fun S ↦
      if h : S ∈ D then Classical.choose (hex_idx S h) else ⟨0, hm_pos⟩
    have hidx_eq : ∀ S (hS : S ∈ D), C[(idxOf S).val]'(idxOf S).isLt = S := fun S hS ↦ by
      simp only [idxOf, hS, ↓reduceDIte]; exact Classical.choose_spec (hex_idx S hS)
    let I : Finset (Fin m) := D.image idxOf
    have hI_card : I.card = q := by
      rw [← hDcard]
      refine Finset.card_image_of_injOn fun S₁ h₁ S₂ h₂ heq ↦ ?_
      rw [← hidx_eq S₁ h₁, ← hidx_eq S₂ h₂, heq]
    have hI_cov : ∀ u : Fin U,
        (I.filter fun k : Fin m ↦ Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt).card = 1 := by
      intro u
      have h1 := hDcov (Ulist[u.val]'u.isLt) (mem_univList.mp (List.getElem_mem u.isLt))
      rw [← h1]; symm
      refine Finset.card_bij (fun S _ ↦ idxOf S) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS ⊢
        exact ⟨Finset.mem_image.mpr ⟨S, hS.1, rfl⟩, by rw [hidx_eq S hS.1]; exact hS.2⟩
      · intro S₁ h₁ S₂ h₂ heq
        rw [← hidx_eq S₁ (Finset.mem_filter.mp h₁).1,
          ← hidx_eq S₂ (Finset.mem_filter.mp h₂).1, heq]
      · intro k hk
        rw [Finset.mem_filter] at hk
        rcases Finset.mem_image.mp hk.1 with ⟨S, hSD, rfl⟩
        exact ⟨S, Finset.mem_filter.mpr ⟨hSD, by rw [← hidx_eq S hSD]; exact hk.2⟩, rfl⟩
    let ts : List (ℕ × ℕ × ℕ) := (List.finRange m).flatMap fun k : Fin m ↦
      let S := C[k.val]'k.isLt
      if k ∈ I then
        [ (E_real (aOf S), L0 k.val (aOf S), S0_hi k.val),
          (E_real (bOf S), L1 k.val (bOf S), S1_hi k.val),
          (E_real (cOf S), L2 k.val (cOf S), S2_hi k.val),
          (S0_lo k.val, S1_lo k.val, M_hi k.val),
          (S2_lo k.val, M_lo k.val, G_in) ]
      else
        [ (E_dum (aOf S), L0 k.val (aOf S), S0_lo k.val),
          (E_dum (bOf S), L1 k.val (bOf S), S1_lo k.val),
          (E_dum (cOf S), L2 k.val (cOf S), S2_lo k.val),
          (S0_hi k.val, S1_hi k.val, M_lo k.val),
          (S2_hi k.val, M_hi k.val, G_out) ]
    refine mem_ThreePartition_of_triples ts ?_ ?_ hitems_qh
    · let ePart := (List.finRange m).flatMap fun k : Fin m ↦
        let S := C[k.val]'k.isLt
        if k ∈ I then [E_real (aOf S), E_real (bOf S), E_real (cOf S)]
        else [E_dum (aOf S), E_dum (bOf S), E_dum (cOf S)]
      let kPart := (List.finRange m).flatMap fun k : Fin m ↦
        let S := C[k.val]'k.isLt
        [ L0 k.val (aOf S), L1 k.val (bOf S), L2 k.val (cOf S),
          S0_hi k.val, S0_lo k.val, S1_hi k.val, S1_lo k.val,
          S2_hi k.val, S2_lo k.val, M_hi k.val, M_lo k.val ]
      let gPart := (List.finRange m).map fun k : Fin m ↦ if k ∈ I then G_in else G_out
      have hflat_perm : (flattenTriples ts).Perm (ePart ++ kPart ++ gPart) := by
        rw [List.perm_iff_count]
        intro v
        have hsplit : ∀ (l : List (Fin m)),
            (flattenTriples (l.flatMap fun k ↦
              let S := C[k.val]'k.isLt
              if k ∈ I then
                [ (E_real (aOf S), L0 k.val (aOf S), S0_hi k.val),
                  (E_real (bOf S), L1 k.val (bOf S), S1_hi k.val),
                  (E_real (cOf S), L2 k.val (cOf S), S2_hi k.val),
                  (S0_lo k.val, S1_lo k.val, M_hi k.val),
                  (S2_lo k.val, M_lo k.val, G_in) ]
              else
                [ (E_dum (aOf S), L0 k.val (aOf S), S0_lo k.val),
                  (E_dum (bOf S), L1 k.val (bOf S), S1_lo k.val),
                  (E_dum (cOf S), L2 k.val (cOf S), S2_lo k.val),
                  (S0_hi k.val, S1_hi k.val, M_lo k.val),
                  (S2_hi k.val, M_hi k.val, G_out) ])).count v =
            (l.flatMap fun k ↦
              let S := C[k.val]'k.isLt
              if k ∈ I then [E_real (aOf S), E_real (bOf S), E_real (cOf S)]
              else [E_dum (aOf S), E_dum (bOf S), E_dum (cOf S)]).count v +
            (l.flatMap fun k ↦
              let S := C[k.val]'k.isLt
              [ L0 k.val (aOf S), L1 k.val (bOf S), L2 k.val (cOf S),
                S0_hi k.val, S0_lo k.val, S1_hi k.val, S1_lo k.val,
                S2_hi k.val, S2_lo k.val, M_hi k.val, M_lo k.val ]).count v +
            (l.map fun k ↦ if k ∈ I then G_in else G_out).count v := by
          intro l
          induction l with
          | nil => rfl
          | cons k l ih =>
            simp only [List.flatMap_cons, List.map_cons, flattenTriples, List.flatMap_append,
              List.count_append] at ih ⊢
            by_cases hkI : k ∈ I <;>
            · simp only [hkI, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.count_append, List.count_cons, List.count_nil]
              omega
        simp only [List.count_append]
        exact hsplit (List.finRange m)
      have hk_eq : kItems = kPart := by
        have hzip_fin : C.zipIdx = (List.finRange m).map fun j : Fin m ↦
            (C[j.val]'j.isLt, j.val) := by
          apply List.ext_getElem
          · simp [m]
          · intro i h1 h2; simp
        simp only [kItems, kPart, hzip_fin, List.flatMap_map]
      have hg_perm : gItems.Perm gPart := by
        rw [List.perm_iff_count]
        intro v
        have hcnt_gPart : gPart.count v =
            (∑ k : Fin m, if (if k ∈ I then G_in else G_out) = v then 1 else 0) := by
          have hfin : ∀ (l : List (Fin m)),
              (l.map fun k ↦ if k ∈ I then G_in else G_out).count v =
              (l.map fun k ↦ if (if k ∈ I then G_in else G_out) = v then 1 else 0).sum := by
            intro l; induction l with
            | nil => rfl
            | cons k l ih =>
              simp only [List.map_cons, List.count_cons, List.sum_cons, beq_iff_eq, ih]
              split_ifs <;> omega
          rw [hfin (List.finRange m), ← Fin.sum_univ_def]
        have hGin_ne : G_in ≠ G_out := fun h ↦ by
          have := (hmr_eq_iff (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)).mp h; omega
        rw [hcnt_gPart]
        simp only [gItems, List.count_append, List.count_replicate, beq_iff_eq]
        by_cases hv1 : G_in = v
        · subst hv1; simp only [↓reduceIte, hGin_ne.symm, add_zero]
          rw [show (∑ k : Fin m, if (if k ∈ I then G_in else G_out) = G_in then 1 else 0) =
              I.card by rw [← Finset.card_filter]; congr 1; ext k; simp [hGin_ne.symm], hI_card]
        · by_cases hv2 : G_out = v
          · subst hv2; simp only [hv1, ↓reduceIte, zero_add]
            have hsumIc : (∑ k : Fin m,
                if (if k ∈ I then G_in else G_out) = G_out then 1 else 0) = m - q := by
              have h1 : (∑ k : Fin m,
                  if (if k ∈ I then G_in else G_out) = G_out then 1 else 0) = Iᶜ.card := by
                rw [← Finset.card_filter]; congr 1; ext k; simp [hGin_ne]
              rw [h1, Finset.card_compl, Fintype.card_fin, hI_card]
            exact hsumIc.symm
          · simp only [hv1, hv2, ↓reduceIte, add_zero]
            exact (Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k ∈ I <;> simp [hk, hv1, hv2]).symm
      have he_perm : eItems.Perm ePart := by
        rw [List.perm_iff_count]
        intro v
        have hzip_U : Ulist.zipIdx = (List.finRange U).map fun u : Fin U ↦
            (Ulist[u.val]'u.isLt, u.val) := by
          apply List.ext_getElem
          · simp [U]
          · intro i h1 h2; simp
        have hcnt_eItems : eItems.count v =
            ∑ u : Fin U,
              ((if E_real u.val = v then 1 else 0) +
               (if E_dum u.val = v then
                 (C.filter fun S ↦ decide (Ulist[u.val]'u.isLt ∈ S)).length - 1 else 0)) := by
          have hflat : ∀ (l : List (Fin U)),
              (l.flatMap fun u ↦ E_real u.val ::
                List.replicate ((C.filter fun S ↦ decide (Ulist[u.val]'u.isLt ∈ S)).length - 1)
                  (E_dum u.val)).count v =
              (l.map fun u ↦ (if E_real u.val = v then 1 else 0) +
                (if E_dum u.val = v then
                  (C.filter fun S ↦ decide (Ulist[u.val]'u.isLt ∈ S)).length - 1 else 0)).sum := by
            intro l; induction l with
            | nil => rfl
            | cons u l ih =>
              simp only [List.flatMap_cons, List.count_append, List.count_cons,
                List.count_replicate, beq_iff_eq, List.map_cons, List.sum_cons, ih]
              split_ifs <;> omega
          have hrew : eItems = (List.finRange U).flatMap fun u : Fin U ↦
              E_real u.val ::
                List.replicate ((C.filter fun S ↦ decide (Ulist[u.val]'u.isLt ∈ S)).length - 1)
                  (E_dum u.val) := by
            simp only [eItems, hzip_U, List.flatMap_map]
          rw [hrew, hflat, ← Fin.sum_univ_def]
        have hcnt_ePart : ePart.count v =
            ∑ k : Fin m,
              let S := C[k.val]'k.isLt
              if k ∈ I then
                (if E_real (aOf S) = v then 1 else 0) +
                (if E_real (bOf S) = v then 1 else 0) +
                (if E_real (cOf S) = v then 1 else 0)
              else
                (if E_dum (aOf S) = v then 1 else 0) +
                (if E_dum (bOf S) = v then 1 else 0) +
                (if E_dum (cOf S) = v then 1 else 0) := by
          have hflat : ∀ (l : List (Fin m)),
              (l.flatMap fun k : Fin m ↦
                let S := C[k.val]'k.isLt
                if k ∈ I then [E_real (aOf S), E_real (bOf S), E_real (cOf S)]
                else [E_dum (aOf S), E_dum (bOf S), E_dum (cOf S)]).count v =
              (l.map fun k : Fin m ↦
                let S := C[k.val]'k.isLt
                if k ∈ I then
                  (if E_real (aOf S) = v then 1 else 0) +
                  (if E_real (bOf S) = v then 1 else 0) +
                  (if E_real (cOf S) = v then 1 else 0)
                else
                  (if E_dum (aOf S) = v then 1 else 0) +
                  (if E_dum (bOf S) = v then 1 else 0) +
                  (if E_dum (cOf S) = v then 1 else 0)).sum := by
            intro l; induction l with
            | nil => rfl
            | cons k l ih =>
              simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
              by_cases hk : k ∈ I <;>
              · simp only [hk, ↓reduceIte, List.count_cons, List.count_nil, beq_iff_eq]
                split_ifs <;> omega
          rw [show ePart.count v = _ from hflat (List.finRange m), ← Fin.sum_univ_def]
        have htriple_ind : ∀ (u : Fin U) (k : Fin m),
            (if aOf (C[k.val]'k.isLt) = u.val then 1 else 0) +
            (if bOf (C[k.val]'k.isLt) = u.val then 1 else 0) +
            (if cOf (C[k.val]'k.isLt) = u.val then 1 else 0) =
            if Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt then 1 else 0 := fun u k ↦ by
          obtain ⟨_, _, _, hab, hac, hbc, hmem_iff⟩ := hranks _ (List.getElem_mem k.isLt)
          by_cases hm : Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt
          · simp only [hm, ↓reduceIte]
            rcases (hmem_iff u).mp hm with h | h | h
            · rw [h]; simp [hab.symm, hac.symm]
            · rw [h]; simp [hab, hbc.symm]
            · rw [h]; simp [hac, hbc]
          · have e1 : aOf (C[k.val]'k.isLt) ≠ u.val :=
              fun h ↦ hm ((hmem_iff u).mpr (Or.inl h.symm))
            have e2 : bOf (C[k.val]'k.isLt) ≠ u.val :=
              fun h ↦ hm ((hmem_iff u).mpr (Or.inr (Or.inl h.symm)))
            have e3 : cOf (C[k.val]'k.isLt) ≠ u.val :=
              fun h ↦ hm ((hmem_iff u).mpr (Or.inr (Or.inr h.symm)))
            simp [e1, e2, e3, hm]
        rw [hcnt_eItems, hcnt_ePart]
        by_cases hvR : ∃ u : Fin U, v = E_real u.val
        · obtain ⟨u, rfl⟩ := hvR
          have hEd_ne : ∀ w : Fin U, E_dum w.val ≠ E_real u.val := fun w h ↦ by
            have := (hmr_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)).mp h; omega
          have hEr_iff : ∀ w : Fin U, (E_real w.val = E_real u.val ↔ w = u) := fun w ↦ by
            rw [hmr_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)]
            exact ⟨fun h ↦ Fin.ext h.1, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
          have hlhs : (∑ w : Fin U, ((if E_real w.val = E_real u.val then 1 else 0) +
              (if E_dum w.val = E_real u.val then
                (C.filter fun S ↦ decide (Ulist[w.val]'w.isLt ∈ S)).length - 1 else 0))) = 1 := by
            simp [hEd_ne, hEr_iff]
          have hrhs : (∑ k : Fin m,
              let S := C[k.val]'k.isLt
              if k ∈ I then
                (if E_real (aOf S) = E_real u.val then 1 else 0) +
                (if E_real (bOf S) = E_real u.val then 1 else 0) +
                (if E_real (cOf S) = E_real u.val then 1 else 0)
              else
                (if E_dum (aOf S) = E_real u.val then 1 else 0) +
                (if E_dum (bOf S) = E_real u.val then 1 else 0) +
                (if E_dum (cOf S) = E_real u.val then 1 else 0)) =
              (I.filter fun k : Fin m ↦ Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt).card := by
            have hIcard : (I.filter fun k : Fin m ↦ Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt).card =
                ∑ k : Fin m, if k ∈ I then
                  (if Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt then 1 else 0) else 0 := by
              rw [Finset.card_filter, ← Finset.sum_filter (s := Finset.univ) (p := (· ∈ I))]
              congr 1; ext k; simp
            rw [hIcard]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            obtain ⟨ha, hb, hc, _⟩ := hranks _ (List.getElem_mem k.isLt)
            by_cases hkI : k ∈ I
            · simp only [hkI, ↓reduceIte]
              have h1 := hEr_iff ⟨aOf (C[k.val]'k.isLt), ha⟩
              have h2 := hEr_iff ⟨bOf (C[k.val]'k.isLt), hb⟩
              have h3 := hEr_iff ⟨cOf (C[k.val]'k.isLt), hc⟩
              simp only [Fin.ext_iff] at h1 h2 h3
              simp only [h1, h2, h3]; exact htriple_ind u k
            · simp only [hkI, ↓reduceIte]
              simp [hEd_ne ⟨_, ha⟩, hEd_ne ⟨_, hb⟩, hEd_ne ⟨_, hc⟩]
          rw [hlhs, hrhs, hI_cov u]
        · by_cases hvD : ∃ u : Fin U, v = E_dum u.val
          · obtain ⟨u, rfl⟩ := hvD
            have hEr_ne : ∀ w : Fin U, E_real w.val ≠ E_dum u.val := fun w h ↦ by
              have := (hmr_eq_iff (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)).mp h; omega
            have hEd_iff : ∀ w : Fin U, (E_dum w.val = E_dum u.val ↔ w = u) := fun w ↦ by
              rw [hmr_eq_iff (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)]
              exact ⟨fun h ↦ Fin.ext h.1, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
            have hlhs : (∑ w : Fin U, ((if E_real w.val = E_dum u.val then 1 else 0) +
                (if E_dum w.val = E_dum u.val then
                  (C.filter fun S ↦ decide (Ulist[w.val]'w.isLt ∈ S)).length - 1 else 0))) =
                (C.filter fun S ↦ decide (Ulist[u.val]'u.isLt ∈ S)).length - 1 := by
              simp [hEr_ne, hEd_iff]
            have hrhs : (∑ k : Fin m,
                let S := C[k.val]'k.isLt
                if k ∈ I then
                  (if E_real (aOf S) = E_dum u.val then 1 else 0) +
                  (if E_real (bOf S) = E_dum u.val then 1 else 0) +
                  (if E_real (cOf S) = E_dum u.val then 1 else 0)
                else
                  (if E_dum (aOf S) = E_dum u.val then 1 else 0) +
                  (if E_dum (bOf S) = E_dum u.val then 1 else 0) +
                  (if E_dum (cOf S) = E_dum u.val then 1 else 0)) =
                (Finset.univ.filter fun k : Fin m ↦
                  k ∉ I ∧ Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt).card := by
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              obtain ⟨ha, hb, hc, _⟩ := hranks _ (List.getElem_mem k.isLt)
              by_cases hkI : k ∈ I
              · simp only [hkI, ↓reduceIte, not_true_eq_false, false_and]
                simp [hEr_ne ⟨_, ha⟩, hEr_ne ⟨_, hb⟩, hEr_ne ⟨_, hc⟩]
              · simp only [hkI, ↓reduceIte, not_false_eq_true, true_and]
                have h1 := hEd_iff ⟨aOf (C[k.val]'k.isLt), ha⟩
                have h2 := hEd_iff ⟨bOf (C[k.val]'k.isLt), hb⟩
                have h3 := hEd_iff ⟨cOf (C[k.val]'k.isLt), hc⟩
                simp only [Fin.ext_iff] at h1 h2 h3
                simp only [h1, h2, h3]; exact htriple_ind u k
            have htot : (C.filter fun S ↦ decide (Ulist[u.val]'u.isLt ∈ S)).length =
                (Finset.univ.filter fun k : Fin m ↦ Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt).card :=
              by
                have hfil : ∀ (l : List (List ℕ)),
                    (l.filter fun S ↦ decide (Ulist[u.val]'u.isLt ∈ S)).length =
                    (Finset.univ.filter fun k : Fin l.length ↦
                      Ulist[u.val]'u.isLt ∈ l[k.val]'k.isLt).card := by
                  intro l; induction l with
                  | nil => simp
                  | cons S l ih =>
                    simp only [List.filter_cons]
                    rw [Finset.card_filter]
                    have hsum_s : (∑ k : Fin (S :: l).length,
                        if Ulist[u.val]'u.isLt ∈ (S :: l)[k.val]'k.isLt then 1 else 0) =
                        (if Ulist[u.val]'u.isLt ∈ S then 1 else 0) +
                        ∑ k : Fin l.length,
                          if Ulist[u.val]'u.isLt ∈ l[k.val]'k.isLt then 1 else 0 := by
                      exact Fin.sum_univ_succ (n := l.length)
                        (fun k : Fin (l.length + 1) ↦
                          if Ulist[u.val]'u.isLt ∈ (S :: l)[k.val]'k.isLt then 1 else 0)
                    rw [hsum_s, ← Finset.card_filter, ← ih]
                    by_cases hmem : Ulist[u.val]'u.isLt ∈ S <;> simp [hmem, Nat.add_comm]
                exact hfil C
            have hsplit_u :
                (Finset.univ.filter fun k : Fin m ↦ Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt).card =
                (I.filter fun k : Fin m ↦ Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt).card +
                (Finset.univ.filter fun k : Fin m ↦
                  k ∉ I ∧ Ulist[u.val]'u.isLt ∈ C[k.val]'k.isLt).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext k
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hk : k ∈ I <;> simp [hk]
              · rw [Finset.disjoint_left]; intro k h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact h2.1 h1.1
            rw [hlhs, hrhs, htot, hsplit_u, hI_cov u]; omega
          · push Not at hvR hvD
            have hlhs : (∑ w : Fin U, ((if E_real w.val = v then 1 else 0) +
                (if E_dum w.val = v then
                  (C.filter fun S ↦ decide (Ulist[w.val]'w.isLt ∈ S)).length - 1 else 0))) = 0 :=
              Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm (hvR w), Ne.symm (hvD w)]
            have hrhs : (∑ k : Fin m,
                let S := C[k.val]'k.isLt
                if k ∈ I then
                  (if E_real (aOf S) = v then 1 else 0) +
                  (if E_real (bOf S) = v then 1 else 0) +
                  (if E_real (cOf S) = v then 1 else 0)
                else
                  (if E_dum (aOf S) = v then 1 else 0) +
                  (if E_dum (bOf S) = v then 1 else 0) +
                  (if E_dum (cOf S) = v then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by
                obtain ⟨ha, hb, hc, _⟩ := hranks _ (List.getElem_mem k.isLt)
                by_cases hk : k ∈ I <;>
                  simp [hk, Ne.symm (hvR ⟨_, ha⟩), Ne.symm (hvR ⟨_, hb⟩), Ne.symm (hvR ⟨_, hc⟩),
                    Ne.symm (hvD ⟨_, ha⟩), Ne.symm (hvD ⟨_, hb⟩), Ne.symm (hvD ⟨_, hc⟩)]
            rw [hlhs, hrhs]
      exact ((he_perm.append (hk_eq ▸ List.Perm.refl _)).append hg_perm).trans hflat_perm.symm
    · intro t ht
      simp only [ts, List.mem_flatMap, List.mem_finRange, true_and] at ht
      rcases ht with ⟨k, ht'⟩
      obtain ⟨ha, hb, hc, _⟩ := hranks _ (List.getElem_mem k.isLt)
      have hk2 : k.val * k.val ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      have hk2' : 2 * k.val * k.val ≤ 2 * m * m := by nlinarith
      have hk2'' : k.val * k.val + k.val * k.val = 2 * k.val * k.val := by ring
      by_cases hkI : k ∈ I
      · simp only [hkI, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl | rfl | rfl | rfl
        all_goals
          dsimp only; rw [mrEnc_add_three]
          exact mrEnc_congr (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [hkI, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl | rfl | rfl | rfl
        all_goals
          dsimp only; rw [mrEnc_add_three]
          exact mrEnc_congr (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### Polynomial-time computability of `toThreePartition` -/

/-- Polynomial-time computability of `toThreePartition` into the unary 3-Partition encoding
`encUnaryThreePartition`. -/
theorem computableInPolyTime_toThreePartition :
    ComputableInPolyTime toThreePartition encNatSetList encUnaryThreePartition := by
  have haddU : ∀ {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ},
      ComputableInPolyTime f enc encUnary → ComputableInPolyTime g enc encUnary →
      ComputableInPolyTime (fun a ↦ f a + g a) enc encUnary := fun hf hg ↦
    unary_add.comp (hf.prod hg)
  have hsubU : ∀ {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ},
      ComputableInPolyTime f enc encUnary → ComputableInPolyTime g enc encUnary →
      ComputableInPolyTime (fun a ↦ f a - g a) enc encUnary := fun hf hg ↦
    unary_sub.comp (hf.prod hg)
  have hmulU : ∀ {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ},
      ComputableInPolyTime f enc encUnary → ComputableInPolyTime g enc encUnary →
      ComputableInPolyTime (fun a ↦ f a * g a) enc encUnary := fun hf hg ↦
    unary_mul.comp (hf.prod hg)
  have hmr : ∀ {α : Type} {enc : α ↪ List Bool}
      {r0 r1 r2 d0 d1 d2 d3 tag : α → ℕ},
      ComputableInPolyTime r0 enc encUnary → ComputableInPolyTime r1 enc encUnary →
      ComputableInPolyTime r2 enc encUnary → ComputableInPolyTime d0 enc encUnary →
      ComputableInPolyTime d1 enc encUnary → ComputableInPolyTime d2 enc encUnary →
      ComputableInPolyTime d3 enc encUnary → ComputableInPolyTime tag enc encUnary →
      ComputableInPolyTime (fun a ↦ mrEnc (r0 a) (r1 a) (r2 a) (d0 a) (d1 a) (d2 a) (d3 a) (tag a))
        enc encUnary := fun hr0 hr1 hr2 hd0 hd1 hd2 hd3 htag ↦ by
    unfold mrEnc
    exact haddU hd0 (hmulU hr0 (haddU hd1 (hmulU hr1 (haddU hd2 (hmulU hr2
      (haddU hd3 (hmulU (const 10) htag)))))))
  have hUlist : ComputableInPolyTime univList encNatSetList (encList encNat) := by
    unfold univList
    exact Graph.computableInPolyTime_distinctVertices.comp
      (encGraph_mk_polyTime (flatten encNat) (const []))
  have hm : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encUnary :=
    length_list (encList encNat)
  have hU : ComputableInPolyTime (fun C : List (List ℕ) ↦ (univList C).length)
      encNatSetList encUnary := (length_list encNat).comp hUlist
  have hq : ComputableInPolyTime (fun C : List (List ℕ) ↦ (univList C).length / 3)
      encNatSetList encUnary := unary_div' hU (const 3)
  have hR0 : ComputableInPolyTime (fun C : List (List ℕ) ↦ 3 * (univList C).length + 1)
      encNatSetList encUnary := haddU (hmulU (const 3) hU) (const 1)
  have hR1 : ComputableInPolyTime (fun C : List (List ℕ) ↦ 6 * C.length + 1)
      encNatSetList encUnary := haddU (hmulU (const 6) hm) (const 1)
  have hR2 : ComputableInPolyTime (fun C : List (List ℕ) ↦ 6 * C.length * C.length + 1)
      encNatSetList encUnary := haddU (hmulU (hmulU (const 6) hm) hm) (const 1)
  have hhead0 : ComputableInPolyTime (fun S : List ℕ ↦ S.headD 0) (encList encNat) encNat :=
    headD (encA := encNat) 0
  have hhead1 : ComputableInPolyTime (fun S : List ℕ ↦ S.tail.headD 0) (encList encNat) encNat :=
    hhead0.comp (listTail encNat)
  have hhead2 : ComputableInPolyTime (fun S : List ℕ ↦ S.tail.tail.headD 0)
      (encList encNat) encNat := hhead0.comp ((listTail encNat).comp (listTail encNat))
  have hisTriple : ComputableInPolyTime isTriple3P (encList encNat) encBool := by
    unfold isTriple3P
    have hlen3 : ComputableInPolyTime (fun S : List ℕ ↦ S.length == 3) (encList encNat) encBool :=
      unary_beq (length_list encNat) (const 3)
    have hne01 : ComputableInPolyTime (fun S : List ℕ ↦ S.headD 0 != S.tail.headD 0)
        (encList encNat) encBool := by
      have hfun : (fun S : List ℕ ↦ S.headD 0 != S.tail.headD 0) =
          fun S ↦ !(S.headD 0 == S.tail.headD 0) := by funext S; rfl
      rw [hfun]; exact bool_not.comp (ComputableInPolyTime.beq hhead0 hhead1)
    have hne02 : ComputableInPolyTime (fun S : List ℕ ↦ S.headD 0 != S.tail.tail.headD 0)
        (encList encNat) encBool := by
      have hfun : (fun S : List ℕ ↦ S.headD 0 != S.tail.tail.headD 0) =
          fun S ↦ !(S.headD 0 == S.tail.tail.headD 0) := by funext S; rfl
      rw [hfun]; exact bool_not.comp (ComputableInPolyTime.beq hhead0 hhead2)
    have hne12 : ComputableInPolyTime (fun S : List ℕ ↦ S.tail.headD 0 != S.tail.tail.headD 0)
        (encList encNat) encBool := by
      have hfun : (fun S : List ℕ ↦ S.tail.headD 0 != S.tail.tail.headD 0) =
          fun S ↦ !(S.tail.headD 0 == S.tail.tail.headD 0) := by funext S; rfl
      rw [hfun]; exact bool_not.comp (ComputableInPolyTime.beq hhead1 hhead2)
    exact bool_and.comp ((bool_and.comp ((bool_and.comp (hlen3.prod hne01)).prod hne02)).prod hne12)
  have hrankOf : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ rankOf p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
    unfold rankOf
    have hfil : ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦ p.1.zipIdx.filter fun q ↦ decide (q.1 = p.2))
        (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
      filterWith
        (test := fun q : ℕ × (ℕ × ℕ) ↦ decide (q.2.1 = q.1))
        (decide_eq' ((fst encNat encUnary).comp (snd encNat (encPair encNat encUnary)))
          (fst encNat (encPair encNat encUnary)))
        (snd (encList encNat) encNat)
        ((zipIdx encNat).comp (fst (encList encNat) encNat))
    exact (snd encNat encUnary).comp ((headD (encA := encPair encNat encUnary) (0, 0)).comp hfil)
  have heItems : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ (univList C).zipIdx.flatMap fun p ↦
        mrEnc (3 * (univList C).length + 1) (6 * C.length + 1) (6 * C.length * C.length + 1)
          p.2 0 0 1 27 ::
        List.replicate ((C.filter fun S ↦ decide (p.1 ∈ S)).length - 1)
          (mrEnc (3 * (univList C).length + 1) (6 * C.length + 1) (6 * C.length * C.length + 1)
            p.2 0 0 2 27))
      encNatSetList (encList encUnary) := by
    let encP := encPair encNatSetList (encPair encNat encUnary)
    have hC : ComputableInPolyTime (fun q : List (List ℕ) × (ℕ × ℕ) ↦ q.1) encP encNatSetList :=
      fst encNatSetList (encPair encNat encUnary)
    have hp1 : ComputableInPolyTime (fun q : List (List ℕ) × (ℕ × ℕ) ↦ q.2.1) encP encNat :=
      (fst encNat encUnary).comp (snd encNatSetList (encPair encNat encUnary))
    have hp2 : ComputableInPolyTime (fun q : List (List ℕ) × (ℕ × ℕ) ↦ q.2.2) encP encUnary :=
      (snd encNat encUnary).comp (snd encNatSetList (encPair encNat encUnary))
    have hcnt : ComputableInPolyTime
        (fun q : List (List ℕ) × (ℕ × ℕ) ↦ (q.1.filter fun S ↦ decide (q.2.1 ∈ S)).length - 1)
        encP encUnary :=
      hsubU ((length_list (encList encNat)).comp
        (filterWith
          (test := fun r : ℕ × List ℕ ↦ decide (r.1 ∈ r.2))
          (decide_mem (snd encNat (encList encNat)) (fst encNat (encList encNat)))
          hp1 hC)) (const 1)
    have hreal := hmr (hR0.comp hC) (hR1.comp hC) (hR2.comp hC) hp2
      (const 0) (const 0) (const 1) (const 27)
    have hdum := hmr (hR0.comp hC) (hR1.comp hC) (hR2.comp hC) hp2
      (const 0) (const 0) (const 2) (const 27)
    exact flatMapWith ((cons encUnary).comp (hreal.prod (replicate hcnt hdum))) id'
      ((zipIdx encNat).comp hUlist)
  have hkItems : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ C.zipIdx.flatMap fun sk ↦
        let Ulist := univList C
        let m := C.length
        let U := Ulist.length
        let R₀ := 3 * U + 1
        let R₁ := 6 * m + 1
        let R₂ := 6 * m * m + 1
        let a := rankOf Ulist (sk.1.headD 0)
        let b := rankOf Ulist (sk.1.tail.headD 0)
        let c := rankOf Ulist (sk.1.tail.tail.headD 0)
        [ mrEnc R₀ R₁ R₂ (U - a) (2 * m - sk.2) (2 * m * m - sk.2 * sk.2) 2 45,
          mrEnc R₀ R₁ R₂ (U - b) (2 * m - sk.2) (2 * m * m - sk.2 * sk.2) 2 33,
          mrEnc R₀ R₁ R₂ (U - c) (2 * m - 2 * sk.2) (2 * m * m - 2 * sk.2 * sk.2) 2 42,
          mrEnc R₀ R₁ R₂ 0 sk.2 (sk.2 * sk.2) 2 28,
          mrEnc R₀ R₁ R₂ 0 sk.2 (sk.2 * sk.2) 1 28,
          mrEnc R₀ R₁ R₂ 0 sk.2 (sk.2 * sk.2) 2 40,
          mrEnc R₀ R₁ R₂ 0 sk.2 (sk.2 * sk.2) 1 40,
          mrEnc R₀ R₁ R₂ 0 (2 * sk.2) (2 * sk.2 * sk.2) 2 31,
          mrEnc R₀ R₁ R₂ 0 (2 * sk.2) (2 * sk.2 * sk.2) 1 31,
          mrEnc R₀ R₁ R₂ U (2 * m - 2 * sk.2) (2 * m * m - 2 * sk.2 * sk.2) 3 32,
          mrEnc R₀ R₁ R₂ U (2 * m - 2 * sk.2) (2 * m * m - 2 * sk.2 * sk.2) 1 32 ])
      encNatSetList (encList encUnary) := by
    let encQ := encPair encNatSetList (encPair (encList encNat) encUnary)
    have hC : ComputableInPolyTime (fun q : List (List ℕ) × (List ℕ × ℕ) ↦ q.1)
        encQ encNatSetList := fst encNatSetList (encPair (encList encNat) encUnary)
    have hS : ComputableInPolyTime (fun q : List (List ℕ) × (List ℕ × ℕ) ↦ q.2.1)
        encQ (encList encNat) :=
      (fst (encList encNat) encUnary).comp (snd encNatSetList (encPair (encList encNat) encUnary))
    have hk : ComputableInPolyTime (fun q : List (List ℕ) × (List ℕ × ℕ) ↦ q.2.2)
        encQ encUnary :=
      (snd (encList encNat) encUnary).comp (snd encNatSetList (encPair (encList encNat) encUnary))
    have hUl := hUlist.comp hC
    have hm' := hm.comp hC
    have hU' := hU.comp hC
    have hR0' := hR0.comp hC
    have hR1' := hR1.comp hC
    have hR2' := hR2.comp hC
    have ha := hrankOf.comp (hUl.prod (hhead0.comp hS))
    have hb := hrankOf.comp (hUl.prod (hhead1.comp hS))
    have hc := hrankOf.comp (hUl.prod (hhead2.comp hS))
    have h2m := hmulU (const 2) hm'
    have h2m2 := hmulU h2m hm'
    have hk2 := hmulU hk hk
    have h2k := hmulU (const 2) hk
    have h2k2 := hmulU h2k hk
    have e1 := hmr hR0' hR1' hR2' (hsubU hU' ha) (hsubU h2m hk) (hsubU h2m2 hk2) (const 2)
      (const 45)
    have e2 := hmr hR0' hR1' hR2' (hsubU hU' hb) (hsubU h2m hk) (hsubU h2m2 hk2) (const 2)
      (const 33)
    have e3 := hmr hR0' hR1' hR2' (hsubU hU' hc) (hsubU h2m h2k) (hsubU h2m2 h2k2) (const 2)
      (const 42)
    have e4 := hmr hR0' hR1' hR2' (const 0) hk hk2 (const 2) (const 28)
    have e5 := hmr hR0' hR1' hR2' (const 0) hk hk2 (const 1) (const 28)
    have e6 := hmr hR0' hR1' hR2' (const 0) hk hk2 (const 2) (const 40)
    have e7 := hmr hR0' hR1' hR2' (const 0) hk hk2 (const 1) (const 40)
    have e8 := hmr hR0' hR1' hR2' (const 0) h2k h2k2 (const 2) (const 31)
    have e9 := hmr hR0' hR1' hR2' (const 0) h2k h2k2 (const 1) (const 31)
    have e10 := hmr hR0' hR1' hR2' hU' (hsubU h2m h2k) (hsubU h2m2 h2k2) (const 3) (const 32)
    have e11 := hmr hR0' hR1' hR2' hU' (hsubU h2m h2k) (hsubU h2m2 h2k2) (const 1) (const 32)
    have hcons : ∀ {f : (List (List ℕ) × (List ℕ × ℕ)) → ℕ}
        {g : (List (List ℕ) × (List ℕ × ℕ)) → List ℕ},
        ComputableInPolyTime f encQ encUnary → ComputableInPolyTime g encQ (encList encUnary) →
        ComputableInPolyTime (fun q ↦ f q :: g q) encQ (encList encUnary) := fun hf hg ↦
      (cons encUnary).comp (hf.prod hg)
    have hstep := hcons e1 (hcons e2 (hcons e3 (hcons e4 (hcons e5 (hcons e6
      (hcons e7 (hcons e8 (hcons e9 (hcons e10 (hcons e11 (const [])))))))))))
    exact flatMapWith hstep id' (zipIdx (encList encNat))
  have hgItems : ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        List.replicate ((univList C).length / 3)
          (mrEnc (3 * (univList C).length + 1) (6 * C.length + 1)
            (6 * C.length * C.length + 1) 0 0 0 3 37) ++
        List.replicate (C.length - (univList C).length / 3)
          (mrEnc (3 * (univList C).length + 1) (6 * C.length + 1)
            (6 * C.length * C.length + 1) 0 0 0 0 37))
      encNatSetList (encList encUnary) := by
    have hGin := hmr hR0 hR1 hR2 (const 0) (const 0) (const 0) (const 3) (const 37)
    have hGout := hmr hR0 hR1 hR2 (const 0) (const 0) (const 0) (const 0) (const 37)
    exact (listAppend encUnary).comp ((replicate hq hGin).prod (replicate (hsubU hm hq) hGout))
  have hitems := (listAppend encUnary).comp
    (((listAppend encUnary).comp (heItems.prod hkItems)).prod hgItems)
  have hB := hmr hR0 hR1 hR2 hU (hmulU (const 2) hm) (hmulU (hmulU (const 2) hm) hm)
    (const 5) (const 100)
  have hmain := encUnaryThreePartition_mk_polyTime hitems hB
  have hb_emp : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.isEmpty) encNatSetList encBool :=
    listIsEmpty' (encList encNat)
  have hb_all : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.all isTriple3P)
      encNatSetList encBool :=
    allWith (hisTriple.comp (snd encNatSetList (encList encNat))) id' id'
  have hb_mod : ComputableInPolyTime (fun C : List (List ℕ) ↦ (univList C).length % 3 == 0)
      encNatSetList encBool :=
    unary_beq (unary_mod' hU (const 3)) (const 0)
  have hb_valid := bool_and.comp (hb_all.prod hb_mod)
  unfold toThreePartition tpCoreInstance
  exact ite' hb_emp (const (⟨[3, 3, 4], 10⟩ : ThreePartitionInstance))
    (ite' hb_valid hmain (const (⟨[3], 10⟩ : ThreePartitionInstance)))

end Papers.arxiv_2608_24510
