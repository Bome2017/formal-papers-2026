module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Mathew, Saina Sunny, "Edit Distance
   of Finite-Valued Transducers", arXiv:2605.06269, https://arxiv.org/abs/2605.06269. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
import Mathlib.Data.List.TakeDrop

/-!
# Levenshtein Family of Edit Metrics and Relation Distances

This module formalizes the Levenshtein family of edit distances (Table 1 of `arXiv:2605.06269`,
`main.tex:198-211`), their exact characterization via minimal edit sequences and unified
Lowrance–Wagner scripts, directed and Hausdorff distances between languages, relation distance
(Definition `def:distrel`, `main.tex:223-235`), Example `app:exdistance` (`main.tex:239-268`),
relative distance (Definition `def:relative`, `main.tex:435-439`), Lemma `prop:multusingreldis`
(`main.tex:442-447`), and Proposition `prop:disttoclose` (`main.tex:472-476`).

## Main definitions

* `Papers.arxiv_2605_06269.EditMetric`: the three metrics `lcs` ($d_{lcs}$), `lev` ($d_l$),
  and `dl` ($d_{dl}$) from Table 1.
* `Papers.arxiv_2605_06269.OneStepEdit`, `EditSteps`: single-step and $n$-step edit rewriting.
* `Papers.arxiv_2605_06269.UnifiedOp`, `UnifiedScript`: unified alignment/Lowrance–Wagner
  scripts covering all three metrics.
* `Papers.arxiv_2605_06269.wordDist`: computable exact word edit distance reusing
  `Cslib.Algorithms.Lean.EditDistance.editDist` for `lcs` and `lev` and Lowrance–Wagner DP for
  `dl`.
* `Papers.arxiv_2605_06269.directedDist`, `hausdorffDist`, `relDistance`, `relDist`: lifted
  distances between languages, relations, and a function to a relation.
* `Papers.arxiv_2605_06269.expBinarySearch`: computable exponential-and-binary search computing
  a finite `ENat` from a `≤ k` decider.

## Main results

* `Papers.arxiv_2605_06269.isLeast_wordDist`: `wordDist d u v` is the exact minimum length of
  an edit rewrite sequence from `u` to `v`.
* `Papers.arxiv_2605_06269.wordDist_dl_le_lev`, `wordDist_lev_le_lcs`,
  `wordDist_lcs_le_two_mul_dl`: bi-Lipschitz equivalence of the Levenshtein family.
* `Papers.arxiv_2605_06269.wordDist_lcs_append_left`, `wordDist_lcs_append_right`: exact
  cancellation invariance of $d_{lcs}$.
* `Papers.arxiv_2605_06269.example_exdistance_one`, `example_exdistance_two`: Example
  `app:exdistance`.
* `Papers.arxiv_2605_06269.relDistance_union_eq_relDist`: Lemma `prop:multusingreldis`.
* `Papers.arxiv_2605_06269.computable_relDist_iff`: Proposition `prop:disttoclose`.
-/

public section

namespace Papers.arxiv_2605_06269

open Cslib.Algorithms.Lean.EditDistance

/-! ### Levenshtein family of edit distances (Table 1) -/

/-- The three word edit metrics in the Levenshtein family (Table 1, `main.tex:198-211`):
Longest Common Subsequence (`lcs`), Levenshtein (`lev`), and unrestricted Damerau–Levenshtein
(`dl`). -/
inductive EditMetric where
  /-- Longest Common Subsequence distance $d_{lcs}$ (insertions and deletions). -/
  | lcs
  /-- Levenshtein distance $d_l$ (insertions, deletions, and substitutions). -/
  | lev
  /-- Damerau–Levenshtein distance $d_{dl}$ (insertions, deletions, substitutions, and adjacent
  transpositions). -/
  | dl
  deriving @[expose] DecidableEq, Repr

/-- A single permissible edit operation transforming one word into another under metric `d`. -/
inductive OneStepEdit {B : Type*} : EditMetric → List B → List B → Prop where
  /-- Inserting a single letter anywhere in a word. -/
  | ins (d : EditMetric) (u v : List B) (a : B) :
      OneStepEdit d (u ++ v) (u ++ [a] ++ v)
  /-- Deleting a single letter anywhere in a word. -/
  | del (d : EditMetric) (u v : List B) (a : B) :
      OneStepEdit d (u ++ [a] ++ v) (u ++ v)
  /-- Substituting a single letter anywhere in a word (permitted for `lev` and `dl`). -/
  | sub (d : EditMetric) (hd : d ≠ .lcs) (u v : List B) (a b : B) :
      OneStepEdit d (u ++ [a] ++ v) (u ++ [b] ++ v)
  /-- Swapping two adjacent letters anywhere in a word (permitted for `dl`). -/
  | swap (u v : List B) (a b : B) :
      OneStepEdit .dl (u ++ [a, b] ++ v) (u ++ [b, a] ++ v)

/-- `EditSteps d n u v` holds when `u` can be rewritten into `v` using exactly `n` permissible
single-step edit operations under metric `d`. -/
inductive EditSteps {B : Type*} (d : EditMetric) : ℕ → List B → List B → Prop where
  /-- Zero edits leave a word unchanged. -/
  | refl (w : List B) : EditSteps d 0 w w
  /-- One edit followed by `n` edits takes `n + 1` edits. -/
  | step {n : ℕ} {u v w : List B} :
      OneStepEdit d u v → EditSteps d n v w → EditSteps d (n + 1) u w

section OneStepLemmas

variable {B : Type*} {d : EditMetric}

/-- Single-step edits are symmetric. -/
theorem OneStepEdit.symm {u v : List B} (h : OneStepEdit d u v) : OneStepEdit d v u := by
  cases h with
  | ins d u v a => exact .del d u v a
  | del d u v a => exact .ins d u v a
  | sub d hd u v a b => exact .sub d hd u v b a
  | swap u v a b => exact .swap u v b a

/-- Prepending a common prefix preserves single-step edits. -/
theorem OneStepEdit.append_left (p : List B) {u v : List B} (h : OneStepEdit d u v) :
    OneStepEdit d (p ++ u) (p ++ v) := by
  cases h with
  | ins d u v a =>
    simpa [List.append_assoc] using OneStepEdit.ins d (p ++ u) v a
  | del d u v a =>
    simpa [List.append_assoc] using OneStepEdit.del d (p ++ u) v a
  | sub d hd u v a b =>
    simpa [List.append_assoc] using OneStepEdit.sub d hd (p ++ u) v a b
  | swap u v a b =>
    simpa [List.append_assoc] using OneStepEdit.swap (p ++ u) v a b

/-- Appending a common suffix preserves single-step edits. -/
theorem OneStepEdit.append_right (q : List B) {u v : List B} (h : OneStepEdit d u v) :
    OneStepEdit d (u ++ q) (v ++ q) := by
  cases h with
  | ins d u v a =>
    simpa [List.append_assoc] using OneStepEdit.ins d u (v ++ q) a
  | del d u v a =>
    simpa [List.append_assoc] using OneStepEdit.del d u (v ++ q) a
  | sub d hd u v a b =>
    simpa [List.append_assoc] using OneStepEdit.sub d hd u (v ++ q) a b
  | swap u v a b =>
    simpa [List.append_assoc] using OneStepEdit.swap u (v ++ q) a b

/-- Every single-step edit changes word length by at most `1`. -/
theorem OneStepEdit.length_le {u v : List B} (h : OneStepEdit d u v) :
    u.length ≤ v.length + 1 ∧ v.length ≤ u.length + 1 := by
  cases h <;> simp <;> omega

/-- Transitivity (composition) of multi-step edit sequences. -/
theorem EditSteps.trans {m n : ℕ} {u v w : List B}
    (h1 : EditSteps d m u v) (h2 : EditSteps d n v w) : EditSteps d (m + n) u w := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h2)

/-- Symmetry of multi-step edit sequences. -/
theorem EditSteps.symm {n : ℕ} {u v : List B} (h : EditSteps d n u v) : EditSteps d n v u := by
  induction h with
  | refl => exact .refl _
  | @step k u v w hs _ ih =>
    have := ih.trans (.step hs.symm (.refl u))
    simpa [Nat.add_comm] using this

/-- Prepending a common prefix preserves multi-step edit sequences. -/
theorem EditSteps.append_left (p : List B) {n : ℕ} {u v : List B} (h : EditSteps d n u v) :
    EditSteps d n (p ++ u) (p ++ v) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hs.append_left p) ih

/-- Appending a common suffix preserves multi-step edit sequences. -/
theorem EditSteps.append_right (q : List B) {n : ℕ} {u v : List B} (h : EditSteps d n u v) :
    EditSteps d n (u ++ q) (v ++ q) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hs.append_right q) ih

/-- Concatenating two multi-step edit sequences adds their step counts. -/
theorem EditSteps.append {m n : ℕ} {u₁ v₁ u₂ v₂ : List B}
    (h1 : EditSteps d m u₁ v₁) (h2 : EditSteps d n u₂ v₂) :
    EditSteps d (m + n) (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h1.append_right u₂).trans (h2.append_left v₁)

/-- Deleting an entire word `u` takes `|u|` steps. -/
theorem EditSteps.del_all (u : List B) : EditSteps d u.length u [] := by
  induction u with
  | nil => exact .refl []
  | cons a u ih =>
    have h1 : OneStepEdit d (a :: u) u := by
      simpa using OneStepEdit.del d [] u a
    simpa [Nat.add_comm] using EditSteps.step h1 ih

/-- Inserting an entire word `v` takes `|v|` steps. -/
theorem EditSteps.ins_all (v : List B) : EditSteps d v.length [] v :=
  (EditSteps.del_all v).symm

/-- Every `lcs` single-step edit is a `lev` single-step edit. -/
theorem OneStepEdit.lcs_to_lev {u v : List B} (h : OneStepEdit .lcs u v) :
    OneStepEdit .lev u v := by
  cases h with
  | ins _ u v a => exact .ins .lev u v a
  | del _ u v a => exact .del .lev u v a
  | sub _ hd => exact absurd rfl hd

/-- Every `lev` single-step edit is a `dl` single-step edit. -/
theorem OneStepEdit.lev_to_dl {u v : List B} (h : OneStepEdit .lev u v) :
    OneStepEdit .dl u v := by
  cases h with
  | ins _ u v a => exact .ins .dl u v a
  | del _ u v a => exact .del .dl u v a
  | sub _ _ u v a b => exact .sub .dl (by decide) u v a b

/-- Every `dl` single-step edit can be simulated by at most `2` `lcs` edits. -/
theorem OneStepEdit.dl_to_lcs {u v : List B} (h : OneStepEdit .dl u v) :
    ∃ k ≤ 2, EditSteps .lcs k u v := by
  cases h with
  | ins _ u v a => exact ⟨1, by omega, .step (.ins .lcs u v a) (.refl _)⟩
  | del _ u v a => exact ⟨1, by omega, .step (.del .lcs u v a) (.refl _)⟩
  | sub _ _ u v a b =>
    refine ⟨2, le_rfl, .step (.del .lcs u v a) (.step (.ins .lcs u v b) (.refl _))⟩
  | swap u v a b =>
    have h1 : OneStepEdit .lcs (u ++ [a, b] ++ v) (u ++ [b] ++ v) := by
      simpa [List.append_assoc] using OneStepEdit.del .lcs u (b :: v) a
    have h2 : OneStepEdit .lcs (u ++ [b] ++ v) (u ++ [b, a] ++ v) := by
      simpa [List.append_assoc] using OneStepEdit.ins .lcs (u ++ [b]) v a
    exact ⟨2, le_rfl, .step h1 (.step h2 (.refl _))⟩

/-- `EditSteps` monotonicity from `lcs` to `lev`. -/
theorem EditSteps.lcs_to_lev {n : ℕ} {u v : List B} (h : EditSteps .lcs n u v) :
    EditSteps .lev n u v := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step hs.lcs_to_lev ih

/-- `EditSteps` monotonicity from `lev` to `dl`. -/
theorem EditSteps.lev_to_dl {n : ℕ} {u v : List B} (h : EditSteps .lev n u v) :
    EditSteps .dl n u v := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step hs.lev_to_dl ih

/-- Simulating `n` `dl` edits by at most `2 * n` `lcs` edits. -/
theorem EditSteps.dl_to_lcs {n : ℕ} {u v : List B} (h : EditSteps .dl n u v) :
    ∃ m ≤ 2 * n, EditSteps .lcs m u v := by
  induction h with
  | refl => exact ⟨0, by omega, .refl _⟩
  | step hs _ ih =>
    obtain ⟨k, hk, h1⟩ := hs.dl_to_lcs
    obtain ⟨m, hm, h2⟩ := ih
    exact ⟨k + m, by omega, h1.trans h2⟩

/-- Word length changes by at most `n` in `n` edit steps. -/
theorem EditSteps.length_le {n : ℕ} {u v : List B} (h : EditSteps d n u v) :
    u.length ≤ v.length + n ∧ v.length ≤ u.length + n := by
  induction h with
  | refl => omega
  | step hs _ ih =>
    have h1 := hs.length_le
    omega

end OneStepLemmas

/-! ### Unified alignment / Lowrance–Wagner scripts -/

/-- A unified edit block operation covering LCS, Levenshtein, and unrestricted Damerau–Levenshtein
distances. The `cross` constructor encodes a Lowrance–Wagner crossing pair matching `a₁` with `b₁`
and `a₂` with `b₂`, deleting `uMid` in between and inserting `vMid` in between. -/
inductive UnifiedOp (B : Type*) where
  /-- Delete a single letter. -/
  | del (a : B)
  /-- Insert a single letter. -/
  | ins (b : B)
  /-- Replace `a` by `b` (or keep `a` when `a = b`). -/
  | sub (a b : B)
  /-- Crossing transposition block: consumes `a₁ :: uMid ++ [a₂]` and produces
  `b₂ :: vMid ++ [b₁]`. -/
  | cross (a₁ : B) (uMid : List B) (a₂ : B) (b₂ : B) (vMid : List B) (b₁ : B)
  deriving @[expose] DecidableEq, Repr

/-- A unified edit script is a list of `UnifiedOp`s read left to right. -/
abbrev UnifiedScript (B : Type*) := List (UnifiedOp B)

namespace UnifiedOp

variable {B : Type*}

/-- The source word consumed by a unified edit operation. -/
@[expose] def src : UnifiedOp B → List B
  | del a => [a]
  | ins _ => []
  | sub a _ => [a]
  | cross a₁ uMid a₂ _ _ _ => a₁ :: uMid ++ [a₂]

/-- The target word produced by a unified edit operation. -/
@[expose] def tgt : UnifiedOp B → List B
  | del _ => []
  | ins b => [b]
  | sub _ b => [b]
  | cross _ _ _ b₂ vMid b₁ => b₂ :: vMid ++ [b₁]

/-- Whether an operation is permitted under edit metric `d`. -/
@[expose] def Allowed (d : EditMetric) : UnifiedOp B → Prop
  | del _ => True
  | ins _ => True
  | sub a b => d = .lcs → a = b
  | cross _ _ _ _ _ _ => d = .dl

instance [DecidableEq B] (d : EditMetric) (o : UnifiedOp B) : Decidable (o.Allowed d) := by
  cases o with
  | del _ | ins _ => exact isTrue trivial
  | sub a b => exact inferInstanceAs (Decidable (d = .lcs → a = b))
  | cross _ _ _ _ _ _ => exact inferInstanceAs (Decidable (d = .dl))

/-- The edit cost of a unified operation. -/
@[expose] def cost [DecidableEq B] : UnifiedOp B → ℕ
  | del _ => 1
  | ins _ => 1
  | sub a b => if a = b then 0 else 1
  | cross a₁ uMid a₂ b₂ vMid b₁ =>
    1 + uMid.length + vMid.length + (if a₁ = b₁ then 0 else 1) + (if a₂ = b₂ then 0 else 1)

@[simp] theorem src_del (a : B) : (UnifiedOp.del a).src = [a] := rfl
@[simp] theorem src_ins (b : B) : (UnifiedOp.ins b).src = [] := rfl
@[simp] theorem src_sub (a b : B) : (UnifiedOp.sub a b).src = [a] := rfl
@[simp] theorem src_cross (a₁ : B) (uMid : List B) (a₂ b₂ : B) (vMid : List B) (b₁ : B) :
    (UnifiedOp.cross a₁ uMid a₂ b₂ vMid b₁).src = a₁ :: uMid ++ [a₂] := rfl

@[simp] theorem tgt_del (a : B) : (UnifiedOp.del a).tgt = [] := rfl
@[simp] theorem tgt_ins (b : B) : (UnifiedOp.ins b).tgt = [b] := rfl
@[simp] theorem tgt_sub (a b : B) : (UnifiedOp.sub a b).tgt = [b] := rfl
@[simp] theorem tgt_cross (a₁ : B) (uMid : List B) (a₂ b₂ : B) (vMid : List B) (b₁ : B) :
    (UnifiedOp.cross a₁ uMid a₂ b₂ vMid b₁).tgt = b₂ :: vMid ++ [b₁] := rfl

@[simp] theorem allowed_del (d : EditMetric) (a : B) : (UnifiedOp.del a).Allowed d ↔ True := Iff.rfl
@[simp] theorem allowed_ins (d : EditMetric) (b : B) : (UnifiedOp.ins b).Allowed d ↔ True := Iff.rfl
theorem allowed_sub (d : EditMetric) (a b : B) :
    (UnifiedOp.sub a b).Allowed d ↔ (d = .lcs → a = b) := Iff.rfl
theorem allowed_cross (d : EditMetric) (a₁ : B) (uMid : List B) (a₂ b₂ : B) (vMid : List B)
    (b₁ : B) : (UnifiedOp.cross a₁ uMid a₂ b₂ vMid b₁).Allowed d ↔ d = .dl := Iff.rfl

@[simp] theorem cost_del [DecidableEq B] (a : B) : (UnifiedOp.del a).cost = 1 := rfl
@[simp] theorem cost_ins [DecidableEq B] (b : B) : (UnifiedOp.ins b).cost = 1 := rfl
@[simp] theorem cost_sub [DecidableEq B] (a b : B) :
    (UnifiedOp.sub a b).cost = if a = b then 0 else 1 := rfl
@[simp] theorem cost_cross [DecidableEq B] (a₁ : B) (uMid : List B) (a₂ b₂ : B) (vMid : List B)
    (b₁ : B) :
    (UnifiedOp.cross a₁ uMid a₂ b₂ vMid b₁).cost =
      1 + uMid.length + vMid.length + (if a₁ = b₁ then 0 else 1) + (if a₂ = b₂ then 0 else 1) := rfl

/-- Length-difference bound for a single unified operation. -/
theorem length_diff_le_cost [DecidableEq B] (o : UnifiedOp B) :
    o.src.length ≤ o.tgt.length + o.cost ∧ o.tgt.length ≤ o.src.length + o.cost := by
  cases o with
  | del _ | ins _ => simp [src, tgt, cost]
  | sub _ _ =>
    simp only [src, tgt, cost, List.length_singleton]
    split_ifs <;> omega
  | cross _ _ _ _ _ _ =>
    simp only [src, tgt, cost, List.length_cons, List.length_append]
    split_ifs <;> omega

/-- Every `UnifiedOp` allowed under `d` can be realized by `o.cost` single-step edits. -/
theorem toEditSteps [DecidableEq B] {d : EditMetric} {o : UnifiedOp B} (h : o.Allowed d) :
    EditSteps d o.cost o.src o.tgt := by
  cases o with
  | del a =>
    simpa [src, tgt, cost] using EditSteps.step (OneStepEdit.del d [] [] a) (.refl [])
  | ins b =>
    simpa [src, tgt, cost] using EditSteps.step (OneStepEdit.ins d [] [] b) (.refl [b])
  | sub a b =>
    simp only [src, tgt, cost]
    split_ifs with hab
    · subst hab; exact .refl [a]
    · have hd : d ≠ .lcs := fun h' ↦ hab (h h')
      simpa using EditSteps.step (OneStepEdit.sub d hd [] [] a b) (.refl [b])
  | cross a₁ uMid a₂ b₂ vMid b₁ =>
    have hd : d = .dl := h
    subst hd
    simp only [src, tgt, cost]
    have hdel : EditSteps .dl uMid.length (a₁ :: uMid ++ [a₂]) ([a₁, a₂]) := by
      have := (EditSteps.del_all (d := .dl) uMid).append_left [a₁]
      have := this.append_right [a₂]
      simpa [List.append_assoc] using this
    have hsub1 : EditSteps .dl (if a₁ = b₁ then 0 else 1) [a₁, a₂] [b₁, a₂] := by
      split_ifs with h1
      · subst h1; exact .refl _
      · have hs : OneStepEdit .dl [a₁, a₂] [b₁, a₂] := by
          simpa using OneStepEdit.sub .dl (by decide) [] [a₂] a₁ b₁
        exact .step hs (.refl _)
    have hsub2 : EditSteps .dl (if a₂ = b₂ then 0 else 1) [b₁, a₂] [b₁, b₂] := by
      split_ifs with h2
      · subst h2; exact .refl _
      · have hs : OneStepEdit .dl [b₁, a₂] [b₁, b₂] := by
          simpa using OneStepEdit.sub .dl (by decide) [b₁] [] a₂ b₂
        exact .step hs (.refl _)
    have hsw : EditSteps .dl 1 [b₁, b₂] [b₂, b₁] := by
      have hs : OneStepEdit .dl [b₁, b₂] [b₂, b₁] := by
        simpa using OneStepEdit.swap [] [] b₁ b₂
      exact .step hs (.refl _)
    have hins : EditSteps .dl vMid.length [b₂, b₁] (b₂ :: vMid ++ [b₁]) := by
      have := (EditSteps.ins_all (d := .dl) vMid).append_left [b₂]
      have := this.append_right [b₁]
      simpa [List.append_assoc] using this
    have htot := (((hdel.trans hsub1).trans hsub2).trans hsw).trans hins
    convert htot using 1
    omega

end UnifiedOp

namespace UnifiedScript

variable {B : Type*}

/-- The source word consumed by a unified script. -/
@[expose] def src (s : UnifiedScript B) : List B := s.flatMap UnifiedOp.src

/-- The target word produced by a unified script. -/
@[expose] def tgt (s : UnifiedScript B) : List B := s.flatMap UnifiedOp.tgt

/-- Whether every operation in the script is allowed under metric `d`. -/
@[expose] def Allowed (d : EditMetric) (s : UnifiedScript B) : Prop :=
  ∀ o ∈ s, o.Allowed d

/-- The total edit cost of a unified script. -/
@[expose] def cost [DecidableEq B] (s : UnifiedScript B) : ℕ :=
  (s.map UnifiedOp.cost).sum

@[simp] theorem src_nil : src ([] : UnifiedScript B) = [] := rfl
@[simp] theorem tgt_nil : tgt ([] : UnifiedScript B) = [] := rfl
@[simp] theorem cost_nil [DecidableEq B] : cost ([] : UnifiedScript B) = 0 := rfl

@[simp] theorem src_cons (o : UnifiedOp B) (s : UnifiedScript B) :
    src (o :: s) = o.src ++ src s := List.flatMap_cons

@[simp] theorem tgt_cons (o : UnifiedOp B) (s : UnifiedScript B) :
    tgt (o :: s) = o.tgt ++ tgt s := List.flatMap_cons

@[simp] theorem cost_cons [DecidableEq B] (o : UnifiedOp B) (s : UnifiedScript B) :
    cost (o :: s) = o.cost + cost s := by
  simp only [cost, List.map_cons, List.sum_cons]

theorem src_append (s t : UnifiedScript B) : src (s ++ t) = src s ++ src t :=
  List.flatMap_append

theorem tgt_append (s t : UnifiedScript B) : tgt (s ++ t) = tgt s ++ tgt t :=
  List.flatMap_append

theorem cost_append [DecidableEq B] (s t : UnifiedScript B) :
    cost (s ++ t) = cost s + cost t := by
  simp only [cost, List.map_append, List.sum_append]

theorem allowed_append {d : EditMetric} {s t : UnifiedScript B} :
    Allowed d (s ++ t) ↔ Allowed d s ∧ Allowed d t := by
  simp only [Allowed, List.mem_append]
  aesop

/-- The identity script keeping every letter of `w` at cost `0`. -/
@[expose] def idScript (w : List B) : UnifiedScript B := w.map fun a ↦ .sub a a

theorem src_idScript (w : List B) : src (idScript w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [idScript, List.map_cons, src_cons, UnifiedOp.src, List.singleton_append]
    exact congrArg (a :: ·) ih

theorem tgt_idScript (w : List B) : tgt (idScript w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [idScript, List.map_cons, tgt_cons, UnifiedOp.tgt, List.singleton_append]
    exact congrArg (a :: ·) ih

theorem cost_idScript [DecidableEq B] (w : List B) : cost (idScript w) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [idScript, List.map_cons, cost_cons, UnifiedOp.cost, ↓reduceIte, Nat.zero_add]
    exact ih

theorem allowed_idScript (d : EditMetric) (w : List B) : Allowed d (idScript w) := by
  intro o ho
  simp only [idScript, List.mem_map] at ho
  rcases ho with ⟨a, _, rfl⟩
  simp [UnifiedOp.Allowed]

/-- Length-difference bound for a unified script. -/
theorem length_diff_le_cost [DecidableEq B] (s : UnifiedScript B) :
    (src s).length ≤ (tgt s).length + cost s ∧ (tgt s).length ≤ (src s).length + cost s := by
  induction s with
  | nil => simp
  | cons o s ih =>
    have ho := o.length_diff_le_cost
    simp only [src_cons, tgt_cons, cost_cons, List.length_append]
    omega

/-- Every unified script allowed under `d` compiles to an `EditSteps` sequence of the same cost. -/
theorem toEditSteps [DecidableEq B] {d : EditMetric} {s : UnifiedScript B} (h : Allowed d s) :
    EditSteps d (cost s) (src s) (tgt s) := by
  induction s with
  | nil => exact .refl []
  | cons o s ih =>
    have ho : UnifiedOp.Allowed d o := h o List.mem_cons_self
    have hs : Allowed d s := fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simpa [src_cons, tgt_cons, cost_cons] using (UnifiedOp.toEditSteps ho).append (ih hs)

/-- Converting a `Cslib` `EditScript` into a `UnifiedScript`. -/
@[expose] def ofEditScript : EditScript B → UnifiedScript B
  | [] => []
  | .del a :: s => .del a :: ofEditScript s
  | .ins b :: s => .ins b :: ofEditScript s
  | .sub a b :: s => .sub a b :: ofEditScript s

theorem src_ofEditScript (s : EditScript B) : src (ofEditScript s) = s.src := by
  induction s with
  | nil => simp [ofEditScript]
  | cons o s ih =>
    cases o <;> simp [ofEditScript, EditScript.src_cons, EditOp.src, UnifiedOp.src, ih]

theorem tgt_ofEditScript (s : EditScript B) : tgt (ofEditScript s) = s.tgt := by
  induction s with
  | nil => simp [ofEditScript]
  | cons o s ih =>
    cases o <;> simp [ofEditScript, EditScript.tgt_cons, EditOp.tgt, UnifiedOp.tgt, ih]

theorem cost_ofEditScript_unit [DecidableEq B] (s : EditScript B) :
    cost (ofEditScript s) = s.cost Costs.unit := by
  induction s with
  | nil => simp [ofEditScript]
  | cons o s ih =>
    cases o <;> simp [ofEditScript, EditScript.cost_cons, EditOp.cost, UnifiedOp.cost, ih]

theorem cost_ofEditScript_indel [DecidableEq B] {s : EditScript B} (hs : s.IsIndel) :
    cost (ofEditScript s) = s.cost Costs.indel := by
  induction s with
  | nil => simp [ofEditScript]
  | cons o s ih =>
    rw [EditScript.isIndel_cons] at hs
    cases o with
    | del a | ins b =>
      simp [ofEditScript, EditScript.cost_cons, EditOp.cost, UnifiedOp.cost, ih hs.2]
    | sub a b =>
      have hab : a = b := hs.1 a b rfl
      subst hab
      simp [ofEditScript, EditScript.cost_cons, EditOp.cost, UnifiedOp.cost, ih hs.2]

theorem allowed_ofEditScript_lev (s : EditScript B) : Allowed .lev (ofEditScript s) := by
  induction s with
  | nil => intro _ h; cases h
  | cons o s ih =>
    intro x hx
    cases o <;> simp only [ofEditScript, List.mem_cons] at hx <;>
      rcases hx with rfl | hx <;> [simp [UnifiedOp.Allowed]; exact ih _ hx;
        simp [UnifiedOp.Allowed]; exact ih _ hx;
        simp [UnifiedOp.Allowed]; exact ih _ hx]

theorem allowed_ofEditScript_lcs {s : EditScript B} (hs : s.IsIndel) :
    Allowed .lcs (ofEditScript s) := by
  induction s with
  | nil => intro _ h; cases h
  | cons o s ih =>
    rw [EditScript.isIndel_cons] at hs
    intro x hx
    cases o with
    | del a | ins b =>
      simp only [ofEditScript, List.mem_cons] at hx
      rcases hx with rfl | hx
      · trivial
      · exact ih hs.2 _ hx
    | sub a b =>
      simp only [ofEditScript, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact fun _ ↦ hs.1 a b rfl
      · exact ih hs.2 _ hx

end UnifiedScript

/-! ### Lowrance–Wagner one-step perturbation lemma for Damerau–Levenshtein scripts -/

end Papers.arxiv_2605_06269
