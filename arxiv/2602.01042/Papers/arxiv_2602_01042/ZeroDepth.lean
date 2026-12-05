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

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Dual
public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Computability.DecisionTree.Restrict

/-!
# Zero-Depth and One-Depth Decision Tree Complexity

This module formalizes Definition 2.1 of `arXiv:2602.01042`: the `0`-depth and `1`-depth of a
deterministic decision tree `Cslib.DecisionTree`, together with the corresponding query complexity
measures $\mathsf{D}_0(f)$ and $\mathsf{D}_1(f)$, duality, pruning, and restriction monotonicity.

## Main definitions

* `Papers.arxiv_2602_01042.zeroDepth`, `oneDepth`: maximum number of `0`-answered (resp.
  `1`-answered) queries along any root-to-leaf path.
* `Papers.arxiv_2602_01042.zeroCost`, `oneCost`: number of `0`-answered (resp. `1`-answered)
  queries on a given input.
* `Papers.arxiv_2602_01042.zeroComplexity`, `oneComplexity`: $\mathsf{D}_0(f)$ and
  $\mathsf{D}_1(f)$, the minimum `0`-depth and `1`-depth over decision trees computing `f`.

## Main results

* `Papers.arxiv_2602_01042.zeroCost_le_zeroDepth`, `oneCost_le_oneDepth`: pathwise cost bounds.
* `Papers.arxiv_2602_01042.zeroDepth_prune_le`, `oneDepth_prune_le`: pruning never increases
  `0`-depth or `1`-depth.
* `Papers.arxiv_2602_01042.oneComplexity_dual_eq_zeroComplexity`: De Morgan duality exchanges
  $\mathsf{D}_0$ and $\mathsf{D}_1$.
-/

public section

namespace Papers.arxiv_2602_01042

open Cslib Cslib.BitString Cslib.DecisionTree

variable {ι β : Type*}

/-- The `0`-depth of a deterministic decision tree: maximum number of queries answered `false`
along any root-to-leaf path (Definition 2.1 of `arXiv:2602.01042`). -/
@[expose] def zeroDepth : DecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max (zeroDepth t₀ + 1) (zeroDepth t₁)

/-- The `1`-depth of a deterministic decision tree: maximum number of queries answered `true`
along any root-to-leaf path (Definition 2.1 of `arXiv:2602.01042`). -/
@[expose] def oneDepth : DecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max (oneDepth t₀) (oneDepth t₁ + 1)

@[simp] theorem zeroDepth_leaf (b : β) : zeroDepth (DecisionTree.leaf b : DecisionTree ι β) = 0 :=
  rfl

@[simp] theorem zeroDepth_node (i : ι) (t₀ t₁ : DecisionTree ι β) :
    zeroDepth (DecisionTree.node i t₀ t₁) = max (zeroDepth t₀ + 1) (zeroDepth t₁) :=
  rfl

@[simp] theorem oneDepth_leaf (b : β) : oneDepth (DecisionTree.leaf b : DecisionTree ι β) = 0 :=
  rfl

@[simp] theorem oneDepth_node (i : ι) (t₀ t₁ : DecisionTree ι β) :
    oneDepth (DecisionTree.node i t₀ t₁) = max (oneDepth t₀) (oneDepth t₁ + 1) :=
  rfl

/-- The `0`-depth of a decision tree is at most its depth. -/
theorem zeroDepth_le_depth (t : DecisionTree ι β) : zeroDepth t ≤ t.depth := by
  induction t with
  | leaf => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [zeroDepth_node, depth_node]
    omega

/-- The `1`-depth of a decision tree is at most its depth. -/
theorem oneDepth_le_depth (t : DecisionTree ι β) : oneDepth t ≤ t.depth := by
  induction t with
  | leaf => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [oneDepth_node, depth_node]
    omega

/-- Number of queries answered `false` along the execution path of `x`. -/
@[expose] def zeroCost : DecisionTree ι β → (ι → Bool) → ℕ
  | .leaf _, _ => 0
  | .node i t₀ t₁, x => cond (x i) (zeroCost t₁ x) (zeroCost t₀ x + 1)

/-- Number of queries answered `true` along the execution path of `x`. -/
@[expose] def oneCost : DecisionTree ι β → (ι → Bool) → ℕ
  | .leaf _, _ => 0
  | .node i t₀ t₁, x => cond (x i) (oneCost t₁ x + 1) (oneCost t₀ x)

@[simp] theorem zeroCost_leaf (b : β) (x : ι → Bool) :
    zeroCost (DecisionTree.leaf b : DecisionTree ι β) x = 0 := rfl

@[simp] theorem zeroCost_node (i : ι) (t₀ t₁ : DecisionTree ι β) (x : ι → Bool) :
    zeroCost (DecisionTree.node i t₀ t₁) x = cond (x i) (zeroCost t₁ x) (zeroCost t₀ x + 1) := rfl

@[simp] theorem oneCost_leaf (b : β) (x : ι → Bool) :
    oneCost (DecisionTree.leaf b : DecisionTree ι β) x = 0 := rfl

@[simp] theorem oneCost_node (i : ι) (t₀ t₁ : DecisionTree ι β) (x : ι → Bool) :
    oneCost (DecisionTree.node i t₀ t₁) x = cond (x i) (oneCost t₁ x + 1) (oneCost t₀ x) := rfl

/-- The number of `0`-answered queries on any input is at most `zeroDepth`. -/
theorem zeroCost_le_zeroDepth (t : DecisionTree ι β) (x : ι → Bool) :
    zeroCost t x ≤ zeroDepth t := by
  induction t with
  | leaf => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [zeroCost_node, zeroDepth_node]
    cases x i <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- The number of `1`-answered queries on any input is at most `oneDepth`. -/
theorem oneCost_le_oneDepth (t : DecisionTree ι β) (x : ι → Bool) :
    oneCost t x ≤ oneDepth t := by
  induction t with
  | leaf => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [oneCost_node, oneDepth_node]
    cases x i <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- On any input, `zeroCost + oneCost = cost`. -/
theorem zeroCost_add_oneCost (t : DecisionTree ι β) (x : ι → Bool) :
    zeroCost t x + oneCost t x = t.cost x := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [zeroCost_node, oneCost_node, cost_node]
    cases x i <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Relabeling queries preserves `zeroDepth`. -/
@[simp] theorem zeroDepth_mapQueries {κ : Type*} (f : ι → κ) (t : DecisionTree ι β) :
    zeroDepth (t.mapQueries f) = zeroDepth t := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [mapQueries, ih₀, ih₁]

/-- Relabeling queries preserves `oneDepth`. -/
@[simp] theorem oneDepth_mapQueries {κ : Type*} (f : ι → κ) (t : DecisionTree ι β) :
    oneDepth (t.mapQueries f) = oneDepth t := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [mapQueries, ih₀, ih₁]

/-- Relabeling leaves preserves `zeroDepth`. -/
@[simp] theorem zeroDepth_map {γ : Type*} (f : β → γ) (t : DecisionTree ι β) :
    zeroDepth (t.map f) = zeroDepth t := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [DecisionTree.map, ih₀, ih₁]

/-- Relabeling leaves preserves `oneDepth`. -/
@[simp] theorem oneDepth_map {γ : Type*} (f : β → γ) (t : DecisionTree ι β) :
    oneDepth (t.map f) = oneDepth t := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [DecisionTree.map, ih₀, ih₁]

/-- Taking the dual tree swaps `0`-depth and `1`-depth. -/
@[simp] theorem zeroDepth_dual (t : DecisionTree ι Bool) :
    zeroDepth t.dual = oneDepth t := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dual_node, zeroDepth_node, oneDepth_node, ih₀, ih₁, max_comm]

/-- Taking the dual tree swaps `1`-depth and `0`-depth. -/
@[simp] theorem oneDepth_dual (t : DecisionTree ι Bool) :
    oneDepth t.dual = zeroDepth t := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dual_node, oneDepth_node, zeroDepth_node, ih₀, ih₁, max_comm]

/-- Pruning repeated queries never increases `zeroDepth`. -/
theorem zeroDepth_prune_le [DecidableEq ι] (t : DecisionTree ι β) (ρ : PartialAssignment ι) :
    zeroDepth (t.prune ρ) ≤ zeroDepth t := by
  induction t generalizing ρ with
  | leaf => simp [prune]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        simp only [prune, hρ, zeroDepth_node]
        exact (ih₀ ρ).trans (by omega)
      | true =>
        simp only [prune, hρ, zeroDepth_node]
        exact (ih₁ ρ).trans (by omega)
    | none =>
      simp only [prune, hρ, zeroDepth_node]
      have h₀ := ih₀ (Function.update ρ i (some false))
      have h₁ := ih₁ (Function.update ρ i (some true))
      omega

/-- Pruning repeated queries never increases `oneDepth`. -/
theorem oneDepth_prune_le [DecidableEq ι] (t : DecisionTree ι β) (ρ : PartialAssignment ι) :
    oneDepth (t.prune ρ) ≤ oneDepth t := by
  induction t generalizing ρ with
  | leaf => simp [prune]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        simp only [prune, hρ, oneDepth_node]
        exact (ih₀ ρ).trans (by omega)
      | true =>
        simp only [prune, hρ, oneDepth_node]
        exact (ih₁ ρ).trans (by omega)
    | none =>
      simp only [prune, hρ, oneDepth_node]
      have h₀ := ih₀ (Function.update ρ i (some false))
      have h₁ := ih₁ (Function.update ρ i (some true))
      omega

/-- Restricting a decision tree never increases `zeroDepth`. -/
theorem zeroDepth_restrict_le (ρ : PartialAssignment ι) (t : DecisionTree ι β) :
    zeroDepth (t.restrict ρ) ≤ zeroDepth t := by
  induction t with
  | leaf => simp [restrict]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrict, zeroDepth_node]
    cases ρ i with
    | none =>
      simp only [zeroDepth_node]
      omega
    | some b =>
      cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Restricting a decision tree never increases `oneDepth`. -/
theorem oneDepth_restrict_le (ρ : PartialAssignment ι) (t : DecisionTree ι β) :
    oneDepth (t.restrict ρ) ≤ oneDepth t := by
  induction t with
  | leaf => simp [restrict]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrict, oneDepth_node]
    cases ρ i with
    | none =>
      simp only [oneDepth_node]
      omega
    | some b =>
      cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- The `0`-query complexity $\mathsf{D}_0(f)$: minimum `0`-depth over deterministic decision trees
computing `f` (Definition 2.1 of `arXiv:2602.01042`). -/
noncomputable def zeroComplexity (f : (ι → Bool) → β) : ℕ :=
  sInf {d | ∃ t : DecisionTree ι β, t.Computes f ∧ zeroDepth t ≤ d}

/-- The `1`-query complexity $\mathsf{D}_1(f)$: minimum `1`-depth over deterministic decision trees
computing `f` (Definition 2.1 of `arXiv:2602.01042`). -/
noncomputable def oneComplexity (f : (ι → Bool) → β) : ℕ :=
  sInf {d | ∃ t : DecisionTree ι β, t.Computes f ∧ oneDepth t ≤ d}

/-- Any tree computing `f` upper-bounds `zeroComplexity f`. -/
theorem zeroComplexity_le_zeroDepth {f : (ι → Bool) → β} {t : DecisionTree ι β}
    (ht : t.Computes f) : zeroComplexity f ≤ zeroDepth t :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Any tree computing `f` upper-bounds `oneComplexity f`. -/
theorem oneComplexity_le_oneDepth {f : (ι → Bool) → β} {t : DecisionTree ι β}
    (ht : t.Computes f) : oneComplexity f ≤ oneDepth t :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

section Finite

variable [Finite ι]

/-- Some decision tree computing `f` achieves `zeroComplexity f`. -/
theorem exists_computes_zeroDepth_eq (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι β, t.Computes f ∧ zeroDepth t = zeroComplexity f := by
  have := Fintype.ofFinite ι
  have hne : {d | ∃ t : DecisionTree ι β, t.Computes f ∧ zeroDepth t ≤ d}.Nonempty := by
    obtain ⟨t, ht, _⟩ := exists_computes f
    exact ⟨zeroDepth t, t, ht, le_rfl⟩
  obtain ⟨t, ht, hd⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hd (zeroComplexity_le_zeroDepth ht)⟩

/-- Some decision tree computing `f` achieves `oneComplexity f`. -/
theorem exists_computes_oneDepth_eq (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι β, t.Computes f ∧ oneDepth t = oneComplexity f := by
  have := Fintype.ofFinite ι
  have hne : {d | ∃ t : DecisionTree ι β, t.Computes f ∧ oneDepth t ≤ d}.Nonempty := by
    obtain ⟨t, ht, _⟩ := exists_computes f
    exact ⟨oneDepth t, t, ht, le_rfl⟩
  obtain ⟨t, ht, hd⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hd (oneComplexity_le_oneDepth ht)⟩

/-- Lower-bound characterization of `zeroComplexity`. -/
theorem le_zeroComplexity_iff {f : (ι → Bool) → β} {d : ℕ} :
    d ≤ zeroComplexity f ↔ ∀ t : DecisionTree ι β, t.Computes f → d ≤ zeroDepth t := by
  constructor
  · intro h t ht
    exact h.trans (zeroComplexity_le_zeroDepth ht)
  · intro h
    obtain ⟨t, ht, hd⟩ := exists_computes_zeroDepth_eq f
    exact hd ▸ h t ht

/-- Lower-bound characterization of `oneComplexity`. -/
theorem le_oneComplexity_iff {f : (ι → Bool) → β} {d : ℕ} :
    d ≤ oneComplexity f ↔ ∀ t : DecisionTree ι β, t.Computes f → d ≤ oneDepth t := by
  constructor
  · intro h t ht
    exact h.trans (oneComplexity_le_oneDepth ht)
  · intro h
    obtain ⟨t, ht, hd⟩ := exists_computes_oneDepth_eq f
    exact hd ▸ h t ht

/-- `0`-query complexity is at most ordinary decision tree complexity. -/
theorem zeroComplexity_le_complexity (f : (ι → Bool) → β) :
    zeroComplexity f ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  exact (zeroComplexity_le_zeroDepth ht).trans ((zeroDepth_le_depth t).trans hd.le)

/-- `1`-query complexity is at most ordinary decision tree complexity. -/
theorem oneComplexity_le_complexity (f : (ι → Bool) → β) :
    oneComplexity f ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  exact (oneComplexity_le_oneDepth ht).trans ((oneDepth_le_depth t).trans hd.le)

/-- De Morgan duality swaps `0`-query complexity and `1`-query complexity. -/
theorem oneComplexity_dual_eq_zeroComplexity (f : (ι → Bool) → Bool) :
    oneComplexity (fun x ↦ !f (fun i ↦ !x i)) = zeroComplexity f := by
  apply le_antisymm
  · obtain ⟨t, ht, hd⟩ := exists_computes_zeroDepth_eq f
    exact (oneComplexity_le_oneDepth ht.dual).trans (by rw [oneDepth_dual, hd])
  · obtain ⟨t, ht, hd⟩ := exists_computes_oneDepth_eq (fun x ↦ !f (fun i ↦ !x i))
    have ht' : t.dual.Computes f := fun x ↦ by
      have h := ht (fun i ↦ !x i)
      simp only [eval_dual, Bool.not_not] at h ⊢
      rw [h, Bool.not_not]
    exact (zeroComplexity_le_zeroDepth ht').trans (by rw [zeroDepth_dual, hd])

/-- Equivariance of `zeroComplexity` under reindexing coordinates by an equivalence. -/
theorem zeroComplexity_comp_equiv {κ : Type*} [Finite κ] (e : κ ≃ ι) (f : (ι → Bool) → β) :
    zeroComplexity (fun x : κ → Bool ↦ f (x ∘ e.symm)) = zeroComplexity f := by
  apply le_antisymm
  · obtain ⟨t, ht, hd⟩ := exists_computes_zeroDepth_eq f
    refine (zeroComplexity_le_zeroDepth (t := t.mapQueries e.symm) fun x ↦ ?_).trans ?_
    · exact (eval_mapQueries e.symm t x).trans (ht (x ∘ e.symm))
    · rw [zeroDepth_mapQueries, hd]
  · obtain ⟨t, ht, hd⟩ := exists_computes_zeroDepth_eq (fun x : κ → Bool ↦ f (x ∘ e.symm))
    refine (zeroComplexity_le_zeroDepth (t := t.mapQueries e) fun x ↦ ?_).trans ?_
    · refine (eval_mapQueries e t x).trans ((ht (x ∘ e)).trans ?_)
      dsimp only
      congr 1
      funext i
      simp
    · rw [zeroDepth_mapQueries, hd]

/-- Equivariance of `oneComplexity` under reindexing coordinates by an equivalence. -/
theorem oneComplexity_comp_equiv {κ : Type*} [Finite κ] (e : κ ≃ ι) (f : (ι → Bool) → β) :
    oneComplexity (fun x : κ → Bool ↦ f (x ∘ e.symm)) = oneComplexity f := by
  apply le_antisymm
  · obtain ⟨t, ht, hd⟩ := exists_computes_oneDepth_eq f
    refine (oneComplexity_le_oneDepth (t := t.mapQueries e.symm) fun x ↦ ?_).trans ?_
    · exact (eval_mapQueries e.symm t x).trans (ht (x ∘ e.symm))
    · rw [oneDepth_mapQueries, hd]
  · obtain ⟨t, ht, hd⟩ := exists_computes_oneDepth_eq (fun x : κ → Bool ↦ f (x ∘ e.symm))
    refine (oneComplexity_le_oneDepth (t := t.mapQueries e) fun x ↦ ?_).trans ?_
    · refine (eval_mapQueries e t x).trans ((ht (x ∘ e)).trans ?_)
      dsimp only
      congr 1
      funext i
      simp
    · rw [oneDepth_mapQueries, hd]

/-- Equivariance of `DecisionTree.complexity` under reindexing coordinates by an equivalence. -/
theorem decisionTree_complexity_comp_equiv {κ : Type*} [Finite κ] (e : κ ≃ ι)
    (f : (ι → Bool) → β) :
    DecisionTree.complexity (fun x : κ → Bool ↦ f (x ∘ e.symm)) = DecisionTree.complexity f := by
  apply le_antisymm
  · obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
    refine (DecisionTree.complexity_le_depth (t := t.mapQueries e.symm) fun x ↦ ?_).trans ?_
    · exact (eval_mapQueries e.symm t x).trans (ht (x ∘ e.symm))
    · rw [depth_mapQueries, hd]
  · obtain ⟨t, ht, hd⟩ :=
      DecisionTree.exists_computes_depth_eq_complexity (fun x : κ → Bool ↦ f (x ∘ e.symm))
    refine (DecisionTree.complexity_le_depth (t := t.mapQueries e) fun x ↦ ?_).trans ?_
    · refine (eval_mapQueries e t x).trans ((ht (x ∘ e)).trans ?_)
      dsimp only
      congr 1
      funext i
      simp
    · rw [depth_mapQueries, hd]

end Finite

end Papers.arxiv_2602_01042
