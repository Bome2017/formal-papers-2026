module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Soumya Nalli, Karthikeya Polisetty,
   Jayalal Sarma, "On Condensation of Block Sensitivity, Certificate Complexity and the
   $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity", arXiv:2602.01042,
   https://arxiv.org/abs/2602.01042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01042.ZeroDepth
public import Mathlib.Data.Nat.Log

/-!
# AND-Decision Trees, OR-Decision Trees, and Loff–Mukhopadhyay Simulation

This module formalizes Definitions 2.2 and 2.3 of `arXiv:2602.01042` (`AND`-decision trees and
`OR`-decision trees), their duality and restriction monotonicity, the Loff–Mukhopadhyay
simulation bounds
$\mathsf{D}_0(f) \le \mathsf{D}_\wedge(f) \le \mathsf{D}_0(f)\lceil\log_2(n+1)\rceil$
(and the dual bounds for $\mathsf{D}_1$ and $\mathsf{D}_\vee$), and the discrete intermediate value
property of $\mathsf{D}_\wedge$ and $\mathsf{D}_\vee$ under restrictions.

## Main definitions

* `Papers.arxiv_2602_01042.AndDecisionTree`: decision tree querying conjunctions
  $\bigwedge_{i \in S} x_i$, with `eval`, `depth`, `Computes`, and `complexity`
  ($\mathsf{D}_\wedge$).
* `Papers.arxiv_2602_01042.OrDecisionTree`: decision tree querying disjunctions
  $\bigvee_{i \in S} x_i$, with `eval`, `depth`, `Computes`, and `complexity`
  ($\mathsf{D}_\vee$).
* `Papers.arxiv_2602_01042.mergePartial`: composition of two partial assignments.

## Main results

* `Papers.arxiv_2602_01042.zeroComplexity_le_andComplexity`:
  $\mathsf{D}_0(f) \le \mathsf{D}_\wedge(f)$.
* `Papers.arxiv_2602_01042.oneComplexity_le_orComplexity`:
  $\mathsf{D}_1(f) \le \mathsf{D}_\vee(f)$.
* `Papers.arxiv_2602_01042.andComplexity_le_zeroComplexity_mul_clog`:
  $\mathsf{D}_\wedge(f) \le \mathsf{D}_0(f)\lceil \log_2(|\iota| + 1)\rceil$.
* `Papers.arxiv_2602_01042.orComplexity_le_oneComplexity_mul_clog`:
  $\mathsf{D}_\vee(f) \le \mathsf{D}_1(f)\lceil \log_2(|\iota| + 1)\rceil$.
* `Papers.arxiv_2602_01042.exists_restrict_andComplexity_eq`,
  `exists_restrict_orComplexity_eq`: discrete intermediate value property under restrictions.
-/

public section

namespace Papers.arxiv_2602_01042

open Cslib Cslib.BitString Cslib.DecisionTree

/-! ## AND-Decision Trees (Definition 2.2) -/

/-- An `AND`-decision tree over variables indexed by `ι` with outputs in `β`: each internal node
queries the conjunction $\bigwedge_{i \in S} x_i$ of a subset `S : Finset ι`
(Definition 2.2 of `arXiv:2602.01042`). -/
inductive AndDecisionTree (ι : Type*) (β : Type*) where
  /-- Output `b`. -/
  | leaf (b : β)
  /-- Query $\bigwedge_{i \in S} x_i$, branching to `ifFalse` on `false` and `ifTrue` on `true`. -/
  | node (S : Finset ι) (ifFalse ifTrue : AndDecisionTree ι β)

namespace AndDecisionTree

variable {ι β : Type*}

/-- Evaluate an `AND`-decision tree on an input `x`. -/
@[expose] def eval : AndDecisionTree ι β → (ι → Bool) → β
  | leaf b, _ => b
  | node S t₀ t₁, x => cond (decide (∀ i ∈ S, x i = true)) (t₁.eval x) (t₀.eval x)

/-- Depth (longest root-to-leaf path) of an `AND`-decision tree. -/
@[expose] def depth : AndDecisionTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- An `AND`-decision tree computes `f` if its evaluation agrees with `f` on every input. -/
@[expose] def Computes (t : AndDecisionTree ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x, t.eval x = f x

@[simp] theorem eval_leaf (b : β) (x : ι → Bool) : (leaf b).eval x = b := rfl

@[simp] theorem eval_node (S : Finset ι) (t₀ t₁ : AndDecisionTree ι β) (x : ι → Bool) :
    (node S t₀ t₁).eval x = cond (decide (∀ i ∈ S, x i = true)) (t₁.eval x) (t₀.eval x) := rfl

@[simp] theorem depth_leaf (b : β) : (leaf b : AndDecisionTree ι β).depth = 0 := rfl

@[simp] theorem depth_node (S : Finset ι) (t₀ t₁ : AndDecisionTree ι β) :
    (node S t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl

/-- Relabel the leaves of an `AND`-decision tree. -/
@[expose] def map {γ : Type*} (g : β → γ) : AndDecisionTree ι β → AndDecisionTree ι γ
  | leaf b => leaf (g b)
  | node S t₀ t₁ => node S (t₀.map g) (t₁.map g)

@[simp] theorem eval_map {γ : Type*} (g : β → γ) (t : AndDecisionTree ι β) (x : ι → Bool) :
    (t.map g).eval x = g (t.eval x) := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [map, eval_node, ih₀, ih₁]
    cases decide (∀ i ∈ S, x i = true) <;> rfl

@[simp] theorem depth_map {γ : Type*} (g : β → γ) (t : AndDecisionTree ι β) :
    (t.map g).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ => simp [map, ih₀, ih₁]

/-- Embed a classical decision tree into an `AND`-decision tree via singleton conjunctions. -/
@[expose] def ofDecisionTree : DecisionTree ι β → AndDecisionTree ι β
  | .leaf b => leaf b
  | .node i t₀ t₁ => node {i} (ofDecisionTree t₀) (ofDecisionTree t₁)

@[simp] theorem eval_ofDecisionTree (t : DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [ofDecisionTree, eval_node, DecisionTree.eval_node, Finset.mem_singleton,
      forall_eq, ih₀, ih₁]
    cases x i <;> rfl

@[simp] theorem depth_ofDecisionTree (t : DecisionTree ι β) :
    (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [ofDecisionTree, ih₀, ih₁]

/-- Relabel the coordinates of an `AND`-decision tree along `f : ι → κ`. -/
@[expose] def mapQueries {κ : Type*} [DecidableEq κ] (f : ι → κ) :
    AndDecisionTree ι β → AndDecisionTree κ β
  | leaf b => leaf b
  | node S t₀ t₁ => node (S.image f) (t₀.mapQueries f) (t₁.mapQueries f)

@[simp] theorem eval_mapQueries {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (t : AndDecisionTree ι β) (x : κ → Bool) :
    (t.mapQueries f).eval x = t.eval (x ∘ f) := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [mapQueries, eval_node, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Function.comp_apply, ih₀, ih₁]

@[simp] theorem depth_mapQueries {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (t : AndDecisionTree ι β) : (t.mapQueries f).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ => simp [mapQueries, ih₀, ih₁]

/-- Restrict an `AND`-decision tree by a partial assignment `ρ`. -/
@[expose] def restrict [DecidableEq ι] (ρ : PartialAssignment ι) :
    AndDecisionTree ι β → AndDecisionTree ι β
  | leaf b => leaf b
  | node S t₀ t₁ =>
    if ∃ i ∈ S, ρ i = some false then
      t₀.restrict ρ
    else
      let S' := S.filter (fun i ↦ ρ i = none)
      if S' = ∅ then
        t₁.restrict ρ
      else
        node S' (t₀.restrict ρ) (t₁.restrict ρ)

/-- The restricted `AND`-decision tree evaluates `t` on `ρ.fill x`. -/
theorem eval_restrict [DecidableEq ι] (ρ : PartialAssignment ι) (t : AndDecisionTree ι β)
    (x : ι → Bool) : (t.restrict ρ).eval x = t.eval (ρ.fill x) := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [restrict]
    split_ifs with hfalse hemp
    · obtain ⟨i, hiS, hiρ⟩ := hfalse
      have hnot : ¬ ∀ j ∈ S, ρ.fill x j = true := fun hall ↦ by
        have := hall i hiS
        rw [PartialAssignment.fill_of_eq_some hiρ] at this
        exact Bool.false_ne_true this
      simp only [eval_node, decide_eq_false hnot, Bool.cond_false, ih₀]
    · have hall : ∀ i ∈ S, ρ.fill x i = true := fun i hiS ↦ by
        cases hρ : ρ i with
        | none =>
          exfalso
          have hmem : i ∈ S.filter (fun j ↦ ρ j = none) := Finset.mem_filter.mpr ⟨hiS, hρ⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        | some b =>
          cases b with
          | false => exact absurd ⟨i, hiS, hρ⟩ hfalse
          | true => exact PartialAssignment.fill_of_eq_some hρ x
      simp only [eval_node, decide_eq_true hall, Bool.cond_true, ih₁]
    · have hiff : (∀ i ∈ S.filter (fun j ↦ ρ j = none), x i = true) ↔
          (∀ i ∈ S, ρ.fill x i = true) := by
        constructor
        · intro h i hiS
          cases hρ : ρ i with
          | none =>
            rw [PartialAssignment.fill_of_eq_none hρ]
            exact h i (Finset.mem_filter.mpr ⟨hiS, hρ⟩)
          | some b =>
            cases b with
            | false => exact absurd ⟨i, hiS, hρ⟩ hfalse
            | true => exact PartialAssignment.fill_of_eq_some hρ x
        · intro h i hi
          have ⟨hiS, hρ⟩ := Finset.mem_filter.mp hi
          simpa only [PartialAssignment.fill_of_eq_none hρ] using h i hiS
      simp only [eval_node, ih₀, ih₁]
      by_cases h : ∀ i ∈ S, ρ.fill x i = true
      · simp only [decide_eq_true (hiff.mpr h), decide_eq_true h, Bool.cond_true]
      · simp only [decide_eq_false (mt hiff.mp h), decide_eq_false h, Bool.cond_false]

/-- Restricting an `AND`-decision tree never increases its depth. -/
theorem depth_restrict_le [DecidableEq ι] (ρ : PartialAssignment ι) (t : AndDecisionTree ι β) :
    (t.restrict ρ).depth ≤ t.depth := by
  induction t with
  | leaf => simp [restrict]
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [restrict]
    split_ifs <;> simp only [depth_node] <;> omega

/-- The `AND`-decision tree complexity $\mathsf{D}_\wedge(f)$: minimum depth over `AND`-decision
trees computing `f` (Definition 2.2 of `arXiv:2602.01042`). -/
noncomputable def complexity (f : (ι → Bool) → β) : ℕ :=
  sInf {d | ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}

/-- Any `AND`-decision tree computing `f` upper-bounds `AndDecisionTree.complexity f`. -/
theorem complexity_le_depth {f : (ι → Bool) → β} {t : AndDecisionTree ι β}
    (ht : t.Computes f) : complexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

section Finite

variable [Finite ι]

/-- Every function on finitely many variables has an `AND`-decision tree achieving
`complexity f`. -/
theorem exists_computes_depth_eq_complexity (f : (ι → Bool) → β) :
    ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth = complexity f := by
  have := Fintype.ofFinite ι
  have hne : {d | ∃ t : AndDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}.Nonempty := by
    obtain ⟨t, ht, _⟩ := DecisionTree.exists_computes f
    exact ⟨(ofDecisionTree t).depth, ofDecisionTree t,
      fun x ↦ (eval_ofDecisionTree t x).trans (ht x), le_rfl⟩
  obtain ⟨t, ht, hd⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hd (complexity_le_depth ht)⟩

/-- Lower-bound characterization of `AndDecisionTree.complexity`. -/
theorem le_complexity_iff {f : (ι → Bool) → β} {d : ℕ} :
    d ≤ complexity f ↔ ∀ t : AndDecisionTree ι β, t.Computes f → d ≤ t.depth := by
  constructor
  · intro h t ht
    exact h.trans (complexity_le_depth ht)
  · intro h
    obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
    exact hd ▸ h t ht

/-- `AND`-decision tree complexity is at most classical decision tree complexity:
$\mathsf{D}_\wedge(f) \le \mathsf{D}(f)$. -/
theorem complexity_le_decisionTree_complexity (f : (ι → Bool) → β) :
    complexity f ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  refine (complexity_le_depth (t := ofDecisionTree t) fun x ↦ ?_).trans ?_
  · exact (eval_ofDecisionTree t x).trans (ht x)
  · rw [depth_ofDecisionTree, hd]

/-- Restricting a function does not increase its `AND`-decision tree complexity. -/
theorem complexity_comp_fill_le (ρ : PartialAssignment ι) (f : (ι → Bool) → β) :
    complexity (f ∘ ρ.fill) ≤ complexity f := by
  classical
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  refine (complexity_le_depth (t := t.restrict ρ) fun x ↦ ?_).trans
    ((depth_restrict_le ρ t).trans hd.le)
  rw [eval_restrict, ht, Function.comp_apply]

/-- Post-processing the output does not increase `AND`-decision tree complexity. -/
theorem complexity_comp_le {γ : Type*} (g : β → γ) (f : (ι → Bool) → β) :
    complexity (g ∘ f) ≤ complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  refine (complexity_le_depth (t := t.map g) fun x ↦ ?_).trans ?_
  · rw [eval_map, ht, Function.comp_apply]
  · rw [depth_map, hd]

/-- Negating the output preserves `AND`-decision tree complexity. -/
theorem complexity_not (f : (ι → Bool) → Bool) :
    complexity (fun x ↦ !f x) = complexity f := by
  apply le_antisymm
  · exact complexity_comp_le (!·) f
  · have h := complexity_comp_le (!·) (fun x ↦ !f x)
    have hinv : ((!·) ∘ fun x ↦ !f x) = f := by
      funext x; simp
    rwa [hinv] at h

/-- `AND`-decision tree complexity is zero iff the function is constant. -/
theorem complexity_eq_zero_iff {f : (ι → Bool) → β} :
    complexity f = 0 ↔ Function.IsConst f := by
  constructor
  · intro h
    obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
    cases t with
    | leaf b => exact fun x y ↦ (ht x).symm.trans (ht y)
    | node S t₀ t₁ => simp [h] at hd
  · intro h
    exact Nat.le_zero.mp (complexity_le_depth (t := leaf (f fun _ ↦ false))
      fun x ↦ h (fun _ ↦ false) x)

/-- Fixing a single coordinate drops `AND`-decision tree complexity by at most `1` on at least
one branch. -/
theorem complexity_le_max_update_add_one [DecidableEq ι] (f : (ι → Bool) → β) (i : ι) :
    complexity f ≤
      max (complexity (f ∘ PartialAssignment.fill (Function.update PartialAssignment.empty i
            (some false))))
          (complexity (f ∘ PartialAssignment.fill (Function.update PartialAssignment.empty i
            (some true)))) + 1 := by
  let ρ₀ : PartialAssignment ι := Function.update PartialAssignment.empty i (some false)
  let ρ₁ : PartialAssignment ι := Function.update PartialAssignment.empty i (some true)
  obtain ⟨t₀, ht₀, hd₀⟩ := exists_computes_depth_eq_complexity (f ∘ ρ₀.fill)
  obtain ⟨t₁, ht₁, hd₁⟩ := exists_computes_depth_eq_complexity (f ∘ ρ₁.fill)
  refine (complexity_le_depth (t := node {i} t₀ t₁) fun x ↦ ?_).trans ?_
  · simp only [eval_node, Finset.mem_singleton, forall_eq]
    cases hx : x i with
    | false =>
      simp only [Bool.false_eq_true, decide_false, Bool.cond_false]
      refine (ht₀ x).trans ?_
      simp only [Function.comp_apply]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [ρ₀, PartialAssignment.fill, hx]
      · simp [ρ₀, PartialAssignment.fill, Function.update_of_ne hji]
    | true =>
      simp only [decide_true, Bool.cond_true]
      refine (ht₁ x).trans ?_
      simp only [Function.comp_apply]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [ρ₁, PartialAssignment.fill, hx]
      · simp [ρ₁, PartialAssignment.fill, Function.update_of_ne hji]
  · simp only [depth_node, hd₀, hd₁]
    exact le_rfl

/-- Equivariance of `AndDecisionTree.complexity` under coordinate reindexing. -/
theorem complexity_comp_equiv {κ : Type*} [Finite κ] (e : κ ≃ ι) (f : (ι → Bool) → β) :
    complexity (fun x : κ → Bool ↦ f (x ∘ e.symm)) = complexity f := by
  classical
  apply le_antisymm
  · obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
    refine (complexity_le_depth (t := t.mapQueries e.symm) fun x ↦ ?_).trans ?_
    · exact (eval_mapQueries e.symm t x).trans (ht (x ∘ e.symm))
    · rw [depth_mapQueries, hd]
  · obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity (fun x : κ → Bool ↦ f (x ∘ e.symm))
    refine (complexity_le_depth (t := t.mapQueries e) fun x ↦ ?_).trans ?_
    · refine (eval_mapQueries e t x).trans ((ht (x ∘ e)).trans ?_)
      dsimp only
      congr 1
      funext i
      simp
    · rw [depth_mapQueries, hd]

end Finite

end AndDecisionTree

/-! ## OR-Decision Trees (Definition 2.3) -/

/-- An `OR`-decision tree over variables indexed by `ι` with outputs in `β`: each internal node
queries the disjunction $\bigvee_{i \in S} x_i$ of a subset `S : Finset ι`
(Definition 2.3 of `arXiv:2602.01042`). -/
inductive OrDecisionTree (ι : Type*) (β : Type*) where
  /-- Output `b`. -/
  | leaf (b : β)
  /-- Query $\bigvee_{i \in S} x_i$, branching to `ifFalse` on `false` and `ifTrue` on `true`. -/
  | node (S : Finset ι) (ifFalse ifTrue : OrDecisionTree ι β)

namespace OrDecisionTree

variable {ι β : Type*}

/-- Evaluate an `OR`-decision tree on an input `x`. -/
@[expose] def eval : OrDecisionTree ι β → (ι → Bool) → β
  | leaf b, _ => b
  | node S t₀ t₁, x => cond (decide (∃ i ∈ S, x i = true)) (t₁.eval x) (t₀.eval x)

/-- Depth (longest root-to-leaf path) of an `OR`-decision tree. -/
@[expose] def depth : OrDecisionTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- An `OR`-decision tree computes `f` if its evaluation agrees with `f` on every input. -/
@[expose] def Computes (t : OrDecisionTree ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x, t.eval x = f x

@[simp] theorem eval_leaf (b : β) (x : ι → Bool) : (leaf b).eval x = b := rfl

@[simp] theorem eval_node (S : Finset ι) (t₀ t₁ : OrDecisionTree ι β) (x : ι → Bool) :
    (node S t₀ t₁).eval x = cond (decide (∃ i ∈ S, x i = true)) (t₁.eval x) (t₀.eval x) := rfl

@[simp] theorem depth_leaf (b : β) : (leaf b : OrDecisionTree ι β).depth = 0 := rfl

@[simp] theorem depth_node (S : Finset ι) (t₀ t₁ : OrDecisionTree ι β) :
    (node S t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl

/-- Embed a classical decision tree into an `OR`-decision tree via singleton disjunctions. -/
@[expose] def ofDecisionTree : DecisionTree ι β → OrDecisionTree ι β
  | .leaf b => leaf b
  | .node i t₀ t₁ => node {i} (ofDecisionTree t₀) (ofDecisionTree t₁)

@[simp] theorem eval_ofDecisionTree (t : DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [ofDecisionTree, eval_node, DecisionTree.eval_node, Finset.mem_singleton,
      exists_eq_left, ih₀, ih₁]
    cases x i <;> rfl

@[simp] theorem depth_ofDecisionTree (t : DecisionTree ι β) :
    (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [ofDecisionTree, ih₀, ih₁]

/-- De Morgan dual: convert an `AND`-decision tree into an `OR`-decision tree evaluating the
bitwise-complemented input. -/
@[expose] def ofAndDual : AndDecisionTree ι β → OrDecisionTree ι β
  | .leaf b => leaf b
  | .node S t₀ t₁ => node S (ofAndDual t₁) (ofAndDual t₀)

/-- De Morgan dual: convert an `OR`-decision tree into an `AND`-decision tree evaluating the
bitwise-complemented input. -/
@[expose] def toAndDual : OrDecisionTree ι β → AndDecisionTree ι β
  | leaf b => .leaf b
  | node S t₀ t₁ => .node S t₁.toAndDual t₀.toAndDual

@[simp] theorem eval_ofAndDual (t : AndDecisionTree ι β) (x : ι → Bool) :
    (ofAndDual t).eval x = t.eval (fun i ↦ !x i) := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [ofAndDual, eval_node, AndDecisionTree.eval_node, ih₀, ih₁]
    by_cases h : ∃ i ∈ S, x i = true
    · have hnot : ¬ ∀ i ∈ S, (!x i) = true := by
        obtain ⟨i, hiS, hxi⟩ := h
        intro hall
        have := hall i hiS
        simp [hxi] at this
      simp only [decide_eq_true h, decide_eq_false hnot, Bool.cond_true, Bool.cond_false]
    · have hall : ∀ i ∈ S, (!x i) = true := fun i hiS ↦ by
        cases hx : x i
        · rfl
        · exact absurd ⟨i, hiS, hx⟩ h
      simp only [decide_eq_false h, decide_eq_true hall, Bool.cond_false, Bool.cond_true]

@[simp] theorem depth_ofAndDual (t : AndDecisionTree ι β) :
    (ofAndDual t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [ofAndDual, depth_node, AndDecisionTree.depth_node, ih₀, ih₁, max_comm]

@[simp] theorem eval_toAndDual (t : OrDecisionTree ι β) (x : ι → Bool) :
    t.toAndDual.eval x = t.eval (fun i ↦ !x i) := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [toAndDual, AndDecisionTree.eval_node, eval_node, ih₀, ih₁]
    by_cases h : ∀ i ∈ S, x i = true
    · have hnot : ¬ ∃ i ∈ S, (!x i) = true := by
        rintro ⟨i, hiS, hxi⟩
        have := h i hiS
        simp [this] at hxi
      simp only [decide_eq_true h, decide_eq_false hnot, Bool.cond_true, Bool.cond_false]
    · have hex : ∃ i ∈ S, (!x i) = true := by
        push Not at h
        obtain ⟨i, hiS, hxi⟩ := h
        refine ⟨i, hiS, ?_⟩
        cases hx : x i
        · rfl
        · exact absurd hx hxi
      simp only [decide_eq_false h, decide_eq_true hex, Bool.cond_false, Bool.cond_true]

@[simp] theorem depth_toAndDual (t : OrDecisionTree ι β) :
    t.toAndDual.depth = t.depth := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [toAndDual, AndDecisionTree.depth_node, depth_node, ih₀, ih₁, max_comm]

/-- The `OR`-decision tree complexity $\mathsf{D}_\vee(f)$: minimum depth over `OR`-decision
trees computing `f` (Definition 2.3 of `arXiv:2602.01042`). -/
noncomputable def complexity (f : (ι → Bool) → β) : ℕ :=
  sInf {d | ∃ t : OrDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}

/-- Any `OR`-decision tree computing `f` upper-bounds `OrDecisionTree.complexity f`. -/
theorem complexity_le_depth {f : (ι → Bool) → β} {t : OrDecisionTree ι β}
    (ht : t.Computes f) : complexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

section Finite

variable [Finite ι]

/-- Every function on finitely many variables has an `OR`-decision tree achieving `complexity f`. -/
theorem exists_computes_depth_eq_complexity (f : (ι → Bool) → β) :
    ∃ t : OrDecisionTree ι β, t.Computes f ∧ t.depth = complexity f := by
  have := Fintype.ofFinite ι
  have hne : {d | ∃ t : OrDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}.Nonempty := by
    obtain ⟨t, ht, _⟩ := DecisionTree.exists_computes f
    exact ⟨(ofDecisionTree t).depth, ofDecisionTree t,
      fun x ↦ (eval_ofDecisionTree t x).trans (ht x), le_rfl⟩
  obtain ⟨t, ht, hd⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hd (complexity_le_depth ht)⟩

/-- Lower-bound characterization of `OrDecisionTree.complexity`. -/
theorem le_complexity_iff {f : (ι → Bool) → β} {d : ℕ} :
    d ≤ complexity f ↔ ∀ t : OrDecisionTree ι β, t.Computes f → d ≤ t.depth := by
  constructor
  · intro h t ht
    exact h.trans (complexity_le_depth ht)
  · intro h
    obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
    exact hd ▸ h t ht

/-- De Morgan duality identifies `OR`-decision tree complexity of `f` with `AND`-decision tree
complexity of `x ↦ f (fun i ↦ !x i)`. -/
theorem complexity_eq_andComplexity_comp_not (f : (ι → Bool) → β) :
    complexity f = AndDecisionTree.complexity (fun x ↦ f (fun i ↦ !x i)) := by
  apply le_antisymm
  · obtain ⟨t, ht, hd⟩ :=
      AndDecisionTree.exists_computes_depth_eq_complexity (fun x ↦ f (fun i ↦ !x i))
    refine (complexity_le_depth (t := ofAndDual t) fun x ↦ ?_).trans ?_
    · rw [eval_ofAndDual, ht]
      simp only [Bool.not_not]
    · rw [depth_ofAndDual, hd]
  · obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
    refine (AndDecisionTree.complexity_le_depth (t := t.toAndDual) fun x ↦ ?_).trans ?_
    · rw [eval_toAndDual, ht]
    · rw [depth_toAndDual, hd]

/-- `OR`-decision tree complexity is at most classical decision tree complexity:
$\mathsf{D}_\vee(f) \le \mathsf{D}(f)$. -/
theorem complexity_le_decisionTree_complexity (f : (ι → Bool) → β) :
    complexity f ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  refine (complexity_le_depth (t := ofDecisionTree t) fun x ↦ ?_).trans ?_
  · exact (eval_ofDecisionTree t x).trans (ht x)
  · rw [depth_ofDecisionTree, hd]

/-- Restricting a function does not increase its `OR`-decision tree complexity. -/
theorem complexity_comp_fill_le (ρ : PartialAssignment ι) (f : (ι → Bool) → β) :
    complexity (f ∘ ρ.fill) ≤ complexity f := by
  rw [complexity_eq_andComplexity_comp_not, complexity_eq_andComplexity_comp_not]
  let ρ' : PartialAssignment ι := fun i ↦ (ρ i).map (!·)
  have hcomp : (fun x ↦ (f ∘ ρ.fill) (fun i ↦ !x i)) =
      (fun x ↦ f (fun i ↦ !x i)) ∘ ρ'.fill := by
    funext x
    simp only [Function.comp_apply]
    congr 1
    funext i
    cases hρ : ρ i with
    | none => simp [ρ', PartialAssignment.fill, hρ]
    | some b => simp [ρ', PartialAssignment.fill, hρ]
  rw [hcomp]
  exact AndDecisionTree.complexity_comp_fill_le ρ' _

/-- Equivariance of `OrDecisionTree.complexity` under coordinate reindexing. -/
theorem complexity_comp_equiv {κ : Type*} [Finite κ] (e : κ ≃ ι) (f : (ι → Bool) → β) :
    complexity (fun x : κ → Bool ↦ f (x ∘ e.symm)) = complexity f := by
  rw [complexity_eq_andComplexity_comp_not, complexity_eq_andComplexity_comp_not]
  exact AndDecisionTree.complexity_comp_equiv e (fun x ↦ f (fun i ↦ !x i))

end Finite

end OrDecisionTree

/-! ## Loff–Mukhopadhyay Simulation Bounds (`D₀ ≤ D_∧ ≤ D₀ ⌈log₂(|ι| + 1)⌉`) -/

section LoffMukhopadhyay

variable {ι β : Type*}

/-- Query variables of `l` sequentially, branching to `t₀` on the first `false` and to `t₁` if
all variables of `l` evaluate to `true`. -/
private def queryAndList :
    List ι → DecisionTree ι β → DecisionTree ι β → DecisionTree ι β
  | [], _, t₁ => t₁
  | i :: l, t₀, t₁ => .node i t₀ (queryAndList l t₀ t₁)

private theorem eval_queryAndList (l : List ι) (t₀ t₁ : DecisionTree ι β) (x : ι → Bool) :
    (queryAndList l t₀ t₁).eval x =
      cond (decide (∀ i ∈ l, x i = true)) (t₁.eval x) (t₀.eval x) := by
  induction l with
  | nil => simp [queryAndList]
  | cons i l ih =>
    simp only [queryAndList, DecisionTree.eval_node, ih, List.mem_cons, forall_eq_or_imp]
    cases x i <;> simp

private theorem zeroDepth_queryAndList_le (l : List ι) (t₀ t₁ : DecisionTree ι β) :
    zeroDepth (queryAndList l t₀ t₁) ≤ max (zeroDepth t₀ + 1) (zeroDepth t₁) := by
  induction l with
  | nil => exact le_max_right _ _
  | cons i l ih =>
    simp only [queryAndList, zeroDepth_node]
    exact max_le (le_max_left _ _) ih

private noncomputable def andToDecisionTree : AndDecisionTree ι β → DecisionTree ι β
  | .leaf b => .leaf b
  | .node S t₀ t₁ => queryAndList S.toList (andToDecisionTree t₀) (andToDecisionTree t₁)

private theorem eval_andToDecisionTree (t : AndDecisionTree ι β) (x : ι → Bool) :
    (andToDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [andToDecisionTree, eval_queryAndList, AndDecisionTree.eval_node,
      Finset.mem_toList, ih₀, ih₁]

private theorem zeroDepth_andToDecisionTree_le (t : AndDecisionTree ι β) :
    zeroDepth (andToDecisionTree t) ≤ t.depth := by
  induction t with
  | leaf => exact le_rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [andToDecisionTree, AndDecisionTree.depth_node]
    exact (zeroDepth_queryAndList_le _ _ _).trans (by omega)

/-- **Loff–Mukhopadhyay lower bound** (Section 4 of `arXiv:2602.01042`):
$\mathsf{D}_0(f) \le \mathsf{D}_\wedge(f)$. -/
theorem zeroComplexity_le_andComplexity [Finite ι] (f : (ι → Bool) → β) :
    zeroComplexity f ≤ AndDecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := AndDecisionTree.exists_computes_depth_eq_complexity f
  refine (zeroComplexity_le_zeroDepth (t := andToDecisionTree t) fun x ↦ ?_).trans ?_
  · exact (eval_andToDecisionTree t x).trans (ht x)
  · exact (zeroDepth_andToDecisionTree_le t).trans hd.le

private def queryOrList :
    List ι → DecisionTree ι β → DecisionTree ι β → DecisionTree ι β
  | [], t₀, _ => t₀
  | i :: l, t₀, t₁ => .node i (queryOrList l t₀ t₁) t₁

private theorem eval_queryOrList (l : List ι) (t₀ t₁ : DecisionTree ι β) (x : ι → Bool) :
    (queryOrList l t₀ t₁).eval x =
      cond (decide (∃ i ∈ l, x i = true)) (t₁.eval x) (t₀.eval x) := by
  induction l with
  | nil => simp [queryOrList]
  | cons i l ih =>
    simp only [queryOrList, DecisionTree.eval_node, ih, List.mem_cons, exists_eq_or_imp]
    cases x i <;> simp

private theorem oneDepth_queryOrList_le (l : List ι) (t₀ t₁ : DecisionTree ι β) :
    oneDepth (queryOrList l t₀ t₁) ≤ max (oneDepth t₀) (oneDepth t₁ + 1) := by
  induction l with
  | nil => exact le_max_left _ _
  | cons i l ih =>
    simp only [queryOrList, oneDepth_node]
    exact max_le ih (le_max_right _ _)

private noncomputable def orToDecisionTree : OrDecisionTree ι β → DecisionTree ι β
  | .leaf b => .leaf b
  | .node S t₀ t₁ => queryOrList S.toList (orToDecisionTree t₀) (orToDecisionTree t₁)

private theorem eval_orToDecisionTree (t : OrDecisionTree ι β) (x : ι → Bool) :
    (orToDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [orToDecisionTree, eval_queryOrList, OrDecisionTree.eval_node,
      Finset.mem_toList, ih₀, ih₁]

private theorem oneDepth_orToDecisionTree_le (t : OrDecisionTree ι β) :
    oneDepth (orToDecisionTree t) ≤ t.depth := by
  induction t with
  | leaf => exact le_rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [orToDecisionTree, OrDecisionTree.depth_node]
    exact (oneDepth_queryOrList_le _ _ _).trans (by omega)

/-- **Dual Loff–Mukhopadhyay lower bound** (Section 4 of `arXiv:2602.01042`):
$\mathsf{D}_1(f) \le \mathsf{D}_\vee(f)$. -/
theorem oneComplexity_le_orComplexity [Finite ι] (f : (ι → Bool) → β) :
    oneComplexity f ≤ OrDecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := OrDecisionTree.exists_computes_depth_eq_complexity f
  refine (oneComplexity_le_oneDepth (t := orToDecisionTree t) fun x ↦ ?_).trans ?_
  · exact (eval_orToDecisionTree t x).trans (ht x)
  · exact (oneDepth_orToDecisionTree_le t).trans hd.le

/-! ### Upper bound `D_∧(f) ≤ D₀(f) ⌈log₂(|ι| + 1)⌉` via binary search on the all-`1` spine -/

private def trueSpine : DecisionTree ι β → List (ι × DecisionTree ι β) × β
  | .leaf b => ([], b)
  | .node i t₀ t₁ =>
    let res := trueSpine t₁
    ((i, t₀) :: res.1, res.2)

private theorem trueSpine_length_le_depth (t : DecisionTree ι β) :
    (trueSpine t).1.length ≤ t.depth := by
  induction t with
  | leaf => simp [trueSpine]
  | node i t₀ t₁ _ ih₁ =>
    simp only [trueSpine, List.length_cons, depth_node]
    omega

private theorem zeroDepth_lt_of_mem_trueSpine {t : DecisionTree ι β} {p : ι × DecisionTree ι β}
    (hp : p ∈ (trueSpine t).1) : zeroDepth p.2 + 1 ≤ zeroDepth t := by
  induction t with
  | leaf => simp [trueSpine] at hp
  | node i t₀ t₁ _ ih₁ =>
    simp only [trueSpine, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact le_max_left _ _
    · exact (ih₁ hmem).trans (le_max_right _ _)

private def evalSpine (L : List (ι × AndDecisionTree ι β)) (fb : AndDecisionTree ι β)
    (x : ι → Bool) : β :=
  match L with
  | [] => fb.eval x
  | (i, t₀) :: rest => cond (x i) (evalSpine rest fb x) (t₀.eval x)

private theorem evalSpine_append (L₁ L₂ : List (ι × AndDecisionTree ι β))
    (fb : AndDecisionTree ι β) (x : ι → Bool) :
    evalSpine (L₁ ++ L₂) fb x =
      if ∀ p ∈ L₁, x p.1 = true then evalSpine L₂ fb x else evalSpine L₁ fb x := by
  induction L₁ with
  | nil => simp
  | cons p L₁ ih =>
    rcases p with ⟨i, t₀⟩
    simp only [List.cons_append, evalSpine, List.mem_cons, forall_eq_or_imp]
    cases x i with
    | false => simp
    | true => simpa only [Bool.cond_true, true_and] using ih

private theorem exists_findFirstFalse :
    ∀ n : ℕ, ∀ (L : List (ι × AndDecisionTree ι β)), L.length = n → L ≠ [] →
      ∀ (D : ℕ), (∀ p ∈ L, p.2.depth ≤ D) →
      ∃ t : AndDecisionTree ι β, t.depth ≤ Nat.clog 2 n + D ∧
        ∀ (fb : AndDecisionTree ι β) (x : ι → Bool),
          (¬ ∀ p ∈ L, x p.1 = true) → t.eval x = evalSpine L fb x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hne D hD
    match L with
    | [] => exact absurd rfl hne
    | [(i, t₀)] =>
      have hn1 : n = 1 := by simpa using hlen.symm
      subst hn1
      refine ⟨t₀, ?_, fun fb x hfalse ↦ ?_⟩
      · simpa only [Nat.clog_one_right, zero_add] using hD (i, t₀) (by simp)
      · have hxi : x i = false := by
          cases hx : x i
          · rfl
          · exfalso; exact hfalse (by simp [hx])
        simp [evalSpine, hxi]
    | p₁ :: p₂ :: rest =>
      have hn2 : 2 ≤ n := by rw [← hlen]; simp
      set L0 := p₁ :: p₂ :: rest
      let k := n / 2
      let L₁ := L0.take k
      let L₂ := L0.drop k
      have happ : L₁ ++ L₂ = L0 := List.take_append_drop k L0
      have hlen₁ : L₁.length = k := by
        simp only [L₁, List.length_take, L0, hlen, k]
        omega
      have hlen₂ : L₂.length = n - k := by
        simp only [L₂, List.length_drop, L0, hlen]
      have hk_pos : 0 < k := by omega
      have hnk_pos : 0 < n - k := by omega
      have hne₁ : L₁ ≠ [] := by intro h; rw [h] at hlen₁; simp at hlen₁; omega
      have hne₂ : L₂ ≠ [] := by intro h; rw [h] at hlen₂; simp at hlen₂; omega
      have hD₁ : ∀ p ∈ L₁, p.2.depth ≤ D := fun p hp ↦ hD p (happ ▸ List.mem_append_left L₂ hp)
      have hD₂ : ∀ p ∈ L₂, p.2.depth ≤ D := fun p hp ↦ hD p (happ ▸ List.mem_append_right L₁ hp)
      obtain ⟨t₁, hd₁, he₁⟩ := ih k (by omega) L₁ hlen₁ hne₁ D hD₁
      obtain ⟨t₂, hd₂, he₂⟩ := ih (n - k) (by omega) L₂ hlen₂ hne₂ D hD₂
      refine ⟨.node (L₁.map Prod.fst).toFinset t₁ t₂, ?_, fun fb x hfalse ↦ ?_⟩
      · have hclog : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by decide) (by omega)
        have hc₁ : Nat.clog 2 k ≤ Nat.clog 2 ((n + 1) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        have hc₂ : Nat.clog 2 (n - k) ≤ Nat.clog 2 ((n + 1) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        simp only [AndDecisionTree.depth_node]
        omega
      · simp only [AndDecisionTree.eval_node, List.mem_toFinset, List.mem_map,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        by_cases h1 : ∀ p ∈ L₁, x p.1 = true
        · simp only [decide_eq_true h1, Bool.cond_true]
          have h2 : ¬ ∀ p ∈ L₂, x p.1 = true := fun h2 ↦ hfalse fun p hp ↦ by
            rw [← happ, List.mem_append] at hp
            exact hp.elim (h1 p) (h2 p)
          rw [he₂ fb x h2, ← happ, evalSpine_append, ite_eq_left h1]
        · simp only [decide_eq_false h1, Bool.cond_false]
          rw [he₁ fb x h1, ← happ, evalSpine_append, ite_eq_right h1]

private theorem exists_searchSpine :
    ∀ n : ℕ, ∀ (L : List (ι × AndDecisionTree ι β)) (fb : AndDecisionTree ι β),
      L.length = n → ∀ (D : ℕ), (∀ p ∈ L, p.2.depth ≤ D) → fb.depth ≤ D →
      ∃ t : AndDecisionTree ι β, t.depth ≤ Nat.clog 2 (n + 1) + D ∧
        ∀ x : ι → Bool, t.eval x = evalSpine L fb x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L fb hlen D hD hfb
    match L with
    | [] =>
      have hn0 : n = 0 := by simpa using hlen.symm
      subst hn0
      exact ⟨fb, by simpa using hfb, fun _ ↦ rfl⟩
    | p :: rest =>
      have hn1 : 1 ≤ n := by rw [← hlen]; simp
      set L0 := p :: rest
      let k := (n + 1) / 2
      let L₁ := L0.take k
      let L₂ := L0.drop k
      have happ : L₁ ++ L₂ = L0 := List.take_append_drop k L0
      have hlen₁ : L₁.length = k := by
        simp only [L₁, List.length_take, L0, hlen, k]
        omega
      have hlen₂ : L₂.length = n - k := by
        simp only [L₂, List.length_drop, L0, hlen]
      have hk_pos : 0 < k := by omega
      have hne₁ : L₁ ≠ [] := by intro h; rw [h] at hlen₁; simp at hlen₁; omega
      have hD₁ : ∀ q ∈ L₁, q.2.depth ≤ D := fun q hq ↦ hD q (happ ▸ List.mem_append_left L₂ hq)
      have hD₂ : ∀ q ∈ L₂, q.2.depth ≤ D := fun q hq ↦ hD q (happ ▸ List.mem_append_right L₁ hq)
      obtain ⟨t₁, hd₁, he₁⟩ := exists_findFirstFalse k L₁ hlen₁ hne₁ D hD₁
      obtain ⟨t₂, hd₂, he₂⟩ := ih (n - k) (by omega) L₂ fb hlen₂ D hD₂ hfb
      refine ⟨.node (L₁.map Prod.fst).toFinset t₁ t₂, ?_, fun x ↦ ?_⟩
      · have hclog : Nat.clog 2 (n + 1) = Nat.clog 2 ((n + 2) / 2) + 1 :=
          Nat.clog_of_one_lt (by decide) (by omega)
        have hc₁ : Nat.clog 2 k ≤ Nat.clog 2 ((n + 2) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        have hc₂ : Nat.clog 2 (n - k + 1) ≤ Nat.clog 2 ((n + 2) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        simp only [AndDecisionTree.depth_node]
        omega
      · simp only [AndDecisionTree.eval_node, List.mem_toFinset, List.mem_map,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        by_cases h1 : ∀ q ∈ L₁, x q.1 = true
        · simp only [decide_eq_true h1, Bool.cond_true]
          rw [he₂ x, ← happ, evalSpine_append, ite_eq_left h1]
        · simp only [decide_eq_false h1, Bool.cond_false]
          rw [he₁ fb x h1, ← happ, evalSpine_append, ite_eq_right h1]

private theorem exists_andTree_of_decisionTree (m : ℕ) :
    ∀ d : ℕ, ∀ t : DecisionTree ι β, zeroDepth t ≤ d → t.depth ≤ m →
      ∃ a : AndDecisionTree ι β, (∀ x, a.eval x = t.eval x) ∧
        a.depth ≤ d * Nat.clog 2 (m + 1) := by
  classical
  intro d
  induction d with
  | zero =>
    intro t hz _
    cases t with
    | leaf b => exact ⟨.leaf b, fun _ ↦ rfl, by simp⟩
    | node i t₀ t₁ =>
      simp only [zeroDepth_node] at hz
      omega
  | succ d ih =>
    intro t hz htd
    have hsub_depth : ∀ u : DecisionTree ι β, ∀ p ∈ (trueSpine u).1, p.2.depth ≤ u.depth := by
      intro u
      induction u with
      | leaf => intro p hp; simp [trueSpine] at hp
      | node j u₀ u₁ _ ih₁ =>
        intro p hp
        simp only [trueSpine, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · simp only [depth_node]; omega
        · exact (ih₁ p hmem).trans (by simp only [depth_node]; omega)
    have hbuild : ∀ u : DecisionTree ι β, zeroDepth u ≤ d + 1 → u.depth ≤ m →
        ∃ L : List (ι × AndDecisionTree ι β),
          L.length = (trueSpine u).1.length ∧
          (∀ q ∈ L, q.2.depth ≤ d * Nat.clog 2 (m + 1)) ∧
          (∀ x, evalSpine L (.leaf (trueSpine u).2) x = u.eval x) := by
      intro u hzu hud
      induction u with
      | leaf b => exact ⟨[], rfl, by simp, fun _ ↦ rfl⟩
      | node j u₀ u₁ _ ih₁ =>
        have hzu₀ : zeroDepth u₀ ≤ d := by simp only [zeroDepth_node] at hzu; omega
        have hud₀ : u₀.depth ≤ m := by simp only [depth_node] at hud; omega
        have hzu₁ : zeroDepth u₁ ≤ d + 1 := by simp only [zeroDepth_node] at hzu; omega
        have hud₁ : u₁.depth ≤ m := by simp only [depth_node] at hud; omega
        obtain ⟨a₀, ha₀_eval, ha₀_depth⟩ := ih u₀ hzu₀ hud₀
        obtain ⟨L₁, hL₁_len, hL₁_depth, hL₁_eval⟩ := ih₁ hzu₁ hud₁
        refine ⟨(j, a₀) :: L₁, by simp [trueSpine, hL₁_len], ?_, fun x ↦ ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hmem
          · exact ha₀_depth
          · exact hL₁_depth q hmem
        · simp only [evalSpine, trueSpine, DecisionTree.eval_node]
          cases x j
          · simp [ha₀_eval]
          · simp [hL₁_eval]
    obtain ⟨L, hLlen, hLD, hLeval⟩ := hbuild t hz htd
    have hLlen_le : L.length ≤ m := hLlen ▸ (trueSpine_length_le_depth t).trans htd
    obtain ⟨a, ha_depth, ha_eval⟩ :=
      exists_searchSpine L.length L (.leaf (trueSpine t).2) rfl (d * Nat.clog 2 (m + 1)) hLD
        (by simp)
    refine ⟨a, fun x ↦ (ha_eval x).trans (hLeval x), ?_⟩
    have hclog_le : Nat.clog 2 (L.length + 1) ≤ Nat.clog 2 (m + 1) :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right hLlen_le 1)
    rw [Nat.succ_mul, add_comm]
    omega

/-- **Loff–Mukhopadhyay upper bound** (Section 4 of `arXiv:2602.01042`):
$\mathsf{D}_\wedge(f) \le \mathsf{D}_0(f) \lceil \log_2(|\iota| + 1) \rceil$. -/
theorem andComplexity_le_zeroComplexity_mul_clog [Fintype ι] (f : (ι → Bool) → β) :
    AndDecisionTree.complexity f ≤ zeroComplexity f * Nat.clog 2 (Fintype.card ι + 1) := by
  classical
  obtain ⟨t, ht, hd⟩ := exists_computes_zeroDepth_eq f
  let t' := t.prune PartialAssignment.empty
  have ht' : t'.Computes f := fun x ↦ (eval_prune_empty t x).trans (ht x)
  have hzd' : zeroDepth t' ≤ zeroComplexity f := (zeroDepth_prune_le t _).trans hd.le
  have hdepth' : t'.depth ≤ Fintype.card ι := depth_prune_empty_le_card t
  obtain ⟨a, ha_eval, ha_depth⟩ :=
    exists_andTree_of_decisionTree (Fintype.card ι) (zeroComplexity f) t' hzd' hdepth'
  exact (AndDecisionTree.complexity_le_depth (t := a) fun x ↦ (ha_eval x).trans (ht' x)).trans
    ha_depth

/-- **Dual Loff–Mukhopadhyay upper bound** (Section 4 of `arXiv:2602.01042`):
$\mathsf{D}_\vee(f) \le \mathsf{D}_1(f) \lceil \log_2(|\iota| + 1) \rceil$. -/
theorem orComplexity_le_oneComplexity_mul_clog [Fintype ι] (f : (ι → Bool) → Bool) :
    OrDecisionTree.complexity f ≤ oneComplexity f * Nat.clog 2 (Fintype.card ι + 1) := by
  rw [OrDecisionTree.complexity_eq_andComplexity_comp_not, ← AndDecisionTree.complexity_not]
  have hdual : oneComplexity f = zeroComplexity (fun x ↦ !f (fun i ↦ !x i)) := by
    have h := oneComplexity_dual_eq_zeroComplexity (fun x ↦ !f (fun i ↦ !x i))
    have hinv : (fun x ↦ !(!f (fun i ↦ !(!x i)))) = f := by
      funext x; simp
    rwa [hinv] at h
  rw [hdual]
  exact andComplexity_le_zeroComplexity_mul_clog (fun x ↦ !f (fun i ↦ !x i))

end LoffMukhopadhyay

/-! ## Composition of Partial Assignments & Discrete Intermediate Value Property -/

section DiscreteIVT

variable {ι β : Type*}

/-- Composition of two partial assignments: `σ` takes precedence over `ρ`. -/
@[expose] def mergePartial (σ ρ : PartialAssignment ι) : PartialAssignment ι :=
  fun i ↦ match σ i with
    | some b => some b
    | none => ρ i

/-- Filling with `mergePartial σ ρ` equals filling with `ρ` then `σ`. -/
theorem fill_mergePartial (σ ρ : PartialAssignment ι) (x : ι → Bool) :
    (mergePartial σ ρ).fill x = σ.fill (ρ.fill x) := by
  funext i
  cases hσ : σ i with
  | some b => simp [mergePartial, PartialAssignment.fill, hσ]
  | none =>
    cases hρ : ρ i with
    | some b => simp [mergePartial, PartialAssignment.fill, hσ, hρ]
    | none => simp [mergePartial, PartialAssignment.fill, hσ, hρ]

/-- Free variables of `mergePartial σ ρ` are the intersection `σ.free ∩ ρ.free`. -/
theorem free_mergePartial [Fintype ι] [DecidableEq ι] (σ ρ : PartialAssignment ι) :
    (mergePartial σ ρ).free = σ.free ∩ ρ.free := by
  ext i
  simp only [PartialAssignment.mem_free, Finset.mem_inter, mergePartial]
  cases σ i <;> simp

/-- For any `f` and any `k ≤ D_∧(f)`, there exists a restriction `σ` with `D_∧(f ∘ σ.fill) = k`. -/
theorem exists_restrict_andComplexity_eq [Finite ι] (f : (ι → Bool) → β) {k : ℕ}
    (hk : k ≤ AndDecisionTree.complexity f) :
    ∃ σ : PartialAssignment ι, AndDecisionTree.complexity (f ∘ σ.fill) = k := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ m : ℕ, ∀ σ : PartialAssignment ι, σ.free.card = m →
      k ≤ AndDecisionTree.complexity (f ∘ σ.fill) →
      ∃ τ : PartialAssignment ι, AndDecisionTree.complexity (f ∘ τ.fill) = k by
    have hemp : f ∘ PartialAssignment.empty.fill = f := by funext x; rfl
    exact h (Fintype.card ι) PartialAssignment.empty (by simp) (hemp.symm ▸ hk)
  intro m
  induction m with
  | zero =>
    intro σ hfree hkσ
    have hconst : Function.IsConst (f ∘ σ.fill) := fun x y ↦ by
      simp only [Function.comp_apply]
      congr 1
      funext i
      have hne : σ i ≠ none := fun h ↦ by
        have hmem : i ∈ σ.free := PartialAssignment.mem_free.mpr h
        rw [Finset.card_eq_zero.mp hfree] at hmem
        exact Finset.notMem_empty i hmem
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
      simp [PartialAssignment.fill_of_eq_some hb]
    have h0 : AndDecisionTree.complexity (f ∘ σ.fill) = 0 :=
      AndDecisionTree.complexity_eq_zero_iff.mpr hconst
    exact ⟨σ, by omega⟩
  | succ m ih =>
    intro σ hfree hkσ
    by_cases heq : AndDecisionTree.complexity (f ∘ σ.fill) = k
    · exact ⟨σ, heq⟩
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < σ.free.card)
      have hstep := AndDecisionTree.complexity_le_max_update_add_one (f ∘ σ.fill) i
      rw [PartialAssignment.comp_fill_update_empty_of_mem_free hi false f,
          PartialAssignment.comp_fill_update_empty_of_mem_free hi true f] at hstep
      have hcard₀ : (PartialAssignment.free (Function.update σ i (some false))).card = m := by
        rw [PartialAssignment.free_update]
        have := Finset.card_erase_add_one hi
        omega
      have hcard₁ : (PartialAssignment.free (Function.update σ i (some true))).card = m := by
        rw [PartialAssignment.free_update]
        have := Finset.card_erase_add_one hi
        omega
      by_cases h0 : k ≤ AndDecisionTree.complexity
          (f ∘ PartialAssignment.fill (Function.update σ i (some false)))
      · exact ih _ hcard₀ h0
      · exact ih _ hcard₁ (by omega)

/-- For any `f` and any `k ≤ D_∨(f)`, there exists a restriction `σ` with `D_∨(f ∘ σ.fill) = k`. -/
theorem exists_restrict_orComplexity_eq [Finite ι] (f : (ι → Bool) → β) {k : ℕ}
    (hk : k ≤ OrDecisionTree.complexity f) :
    ∃ σ : PartialAssignment ι, OrDecisionTree.complexity (f ∘ σ.fill) = k := by
  rw [OrDecisionTree.complexity_eq_andComplexity_comp_not] at hk
  obtain ⟨σ, hσ⟩ := exists_restrict_andComplexity_eq (fun x ↦ f (fun i ↦ !x i)) hk
  let σ' : PartialAssignment ι := fun i ↦ (σ i).map (!·)
  refine ⟨σ', ?_⟩
  rw [OrDecisionTree.complexity_eq_andComplexity_comp_not]
  have hcomp : (fun x ↦ (f ∘ σ'.fill) (fun i ↦ !x i)) =
      (fun x ↦ f (fun i ↦ !x i)) ∘ σ.fill := by
    funext x
    simp only [Function.comp_apply]
    congr 1
    funext i
    cases h : σ i with
    | none => simp [σ', PartialAssignment.fill, h]
    | some b => simp [σ', PartialAssignment.fill, h]
  rw [hcomp, hσ]

end DiscreteIVT

end Papers.arxiv_2602_01042
