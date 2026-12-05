module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Akkaya, Emre Can Yayla, Buse Şen,
   Mustafa Ç. Pınar, "Sparsity Regularized and Robust Mean Variance Portfolio Selection Under
   Ellipsoidal Uncertainty", arXiv:2609.11749, https://arxiv.org/abs/2609.11749. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11749.RiskMinimizationSubproblem
public import Papers.arxiv_2609_11749.ReturnMaximizationSubproblem

/-!
# Branch-and-Bound Node Transitions and Subtree Pruning Bounds

This module formalizes Sections 5.1–5.3 and Proposition 11 (`\label{prop:pruning}`, lines 734–819)
of *Sparsity Regularized and Robust Mean Variance Portfolio Selection Under Ellipsoidal
Uncertainty* (`arXiv:2609.11749`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_11749.BnBNode`, `Papers.arxiv_2609_11749.BnBNode.IsValid`: search-tree
  node state `(x, lb, ub, P, S)` and disjointness invariant `Disjoint S P` (lines 737–744).
* `Papers.arxiv_2609_11749.warmStartDeficit`, `Papers.arxiv_2609_11749.warmStartUpdate`:
  warm-start deficit `b[i] - |u_P[i]|` and candidate elimination `P \ J_k` (Section 5.1).
* `Papers.arxiv_2609_11749.lagrangianGradEntry`,
  `Papers.arxiv_2609_11749.varianceToReturnRatio`: branching selection criteria for `S ≠ ∅`
  and `S = ∅` (Section 5.2, lines 760–773).
* `Papers.arxiv_2609_11749.leftSupport`, `Papers.arxiv_2609_11749.rightCand`,
  `Papers.arxiv_2609_11749.rightSupport`, `Papers.arxiv_2609_11749.rightLowerBoundP1`,
  `Papers.arxiv_2609_11749.leftUpperBoundP1`, `Papers.arxiv_2609_11749.leftLowerBoundP1`,
  `Papers.arxiv_2609_11749.rightChildP1`, `Papers.arxiv_2609_11749.leftChildP1`,
  `Papers.arxiv_2609_11749.rightPruneCond`: child node transitions, bounds, and pruning test
  (Sections 5.2–5.3).
* `Papers.arxiv_2609_11749.right_node_pruning_P1`,
  `Papers.arxiv_2609_11749.card_pruned_supports_eq`,
  `Papers.arxiv_2609_11749.right_node_pruning_P2`: Proposition 11,
  the exponential subtree support count `2 ^ |P^R| - 1`, and the analogous `(𝒫²)` pruning bound.
* `Papers.arxiv_2609_11749.leftChildP1_ub_sound`,
  `Papers.arxiv_2609_11749.branching_partition_supports`,
  `Papers.arxiv_2609_11749.branching_partition_exact`: child upper-bound soundness and exact
  support partitioning.

## Source correspondence

* Section 5, Sections 5.1–5.3, and Proposition 11,
  lines 734–819 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11749

open Matrix Finset

section PrivateHelpers

private lemma objP1_eq {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (x : Fin N → ℝ) :
    objP1 D β x = dotProduct x (D *ᵥ x) + β * l0Norm x := rfl

private lemma objP2_eq {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (x : Fin N → ℝ) :
    objP2 D rC rHat γ β x =
      γ * matNorm D x - dotProduct (excessReturn rHat rC) x + β * l0Norm x := rfl

private lemma excessReturn_apply {N : ℕ} (rHat : Fin N → ℝ) (rC : ℝ) (i : Fin N) :
    excessReturn rHat rC i = rHat i - rC := rfl

private lemma targetWealthAssumption_iff (rBar rC : ℝ) :
    TargetWealthAssumption rBar rC ↔ rC < rBar := Iff.rfl

end PrivateHelpers

section NodeStateAndTransitions

variable {N : ℕ}

/-- Search-tree node state `(x, lb, ub, P, S)` maintained in the priority queue of the
enumeration-based branch-and-bound algorithm (Section 5, lines 737–744). -/
@[ext]
structure BnBNode (N : ℕ) where
  /-- Current subproblem portfolio vector `x ∈ ℝ^N`. -/
  x : Fin N → ℝ
  /-- Lower score `lb` used as priority key and subtree lower estimate. -/
  lb : ℝ
  /-- Upper bound `ub` on the optimal objective value obtained at this node. -/
  ub : ℝ
  /-- Set `P ⊆ 𝕀_N` of undecided candidate assets available for branching. -/
  cand : Finset (Fin N)
  /-- Set `S ⊆ 𝕀_N` of assets already fixed in the support at this node. -/
  fixed : Finset (Fin N)

/-- Structural invariant of a branch-and-bound node `(x, lb, ub, P, S)`: the fixed support `S`
and undecided candidate set `P` are disjoint (Section 5, lines 742–743). -/
def BnBNode.IsValid (node : BnBNode N) : Prop :=
  Disjoint node.fixed node.cand

@[simp]
lemma BnBNode.isValid_iff (node : BnBNode N) :
    node.IsValid ↔ Disjoint node.fixed node.cand := by
  simp [BnBNode.IsValid]

/-- Warm-start elimination deficit `b[i] - |u_P[i]|` comparing the componentwise lower bound `b[i]`
against the full-support portfolio weight `|u_P[i]|` (Section 5.1, lines 756, 830). -/
def warmStartDeficit (b uP : Fin N → ℝ) (i : Fin N) : ℝ :=
  b i - |uP i|

@[simp]
lemma warmStartDeficit_apply (b uP : Fin N → ℝ) (i : Fin N) :
    warmStartDeficit b uP i = b i - |uP i| := by
  simp [warmStartDeficit]

/-- Candidate asset set update `P \ J_k` after removing the eliminated index set `elim` in the
warm-start heuristic (Section 5.1, lines 756, 830). -/
def warmStartUpdate (cand elim : Finset (Fin N)) : Finset (Fin N) :=
  cand \ elim

lemma warmStartUpdate_def (cand elim : Finset (Fin N)) :
    warmStartUpdate cand elim = cand \ elim := by
  simp [warmStartUpdate]

@[simp]
lemma mem_warmStartUpdate_iff {cand elim : Finset (Fin N)} {i : Fin N} :
    i ∈ warmStartUpdate cand elim ↔ i ∈ cand ∧ i ∉ elim := by
  simp [warmStartUpdate]

lemma warmStartUpdate_subset (cand elim : Finset (Fin N)) :
    warmStartUpdate cand elim ⊆ cand := by
  rw [warmStartUpdate_def]
  exact Finset.sdiff_subset

@[simp]
lemma warmStartUpdate_empty (cand : Finset (Fin N)) :
    warmStartUpdate cand ∅ = cand := by
  simp [warmStartUpdate]

/-- Lagrangian gradient component `(∇L)_i` evaluated at `(Ξ(S), μ*)` for a nonempty fixed
support `S`, defined by
`(∇L)_i = 2 (D Ξ(S))_i - μ* (𝔯[i] - (γ / ‖ξ(S)‖_{D_S}) (D Ξ(S))_i)`. -/
noncomputable def lagrangianGradEntry (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (S : Finset (Fin N)) (i : Fin N) : ℝ :=
  let μStar := lagrangeMultiplierSubproblem D rBar rC rHat γ S
  let ξS := xiSubproblem D rBar rC rHat γ S
  let dXi : ℝ := ∑ k : Fin S.card, D i (supportEmb S k) * ξS k
  2 * dXi - μStar * (excessReturn rHat rC i - (γ / matNorm (submat S D) ξS) * dXi)

lemma lagrangianGradEntry_def (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (S : Finset (Fin N)) (i : Fin N) :
    lagrangianGradEntry D rBar rC rHat γ S i =
      2 * (∑ k : Fin S.card, D i (supportEmb S k) * xiSubproblem D rBar rC rHat γ S k) -
        lagrangeMultiplierSubproblem D rBar rC rHat γ S *
          (excessReturn rHat rC i -
            (γ / matNorm (submat S D) (xiSubproblem D rBar rC rHat γ S)) *
              (∑ k : Fin S.card, D i (supportEmb S k) * xiSubproblem D rBar rC rHat γ S k)) := by
  simp [lagrangianGradEntry]

lemma lagrangianGradEntry_eq_mulVec_xiPadded (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (S : Finset (Fin N)) (i : Fin N) :
    lagrangianGradEntry D rBar rC rHat γ S i =
      2 * (D *ᵥ xiPadded D rBar rC rHat γ S) i -
        lagrangeMultiplierSubproblem D rBar rC rHat γ S *
          (excessReturn rHat rC i -
            (γ / matNorm (submat S D) (xiSubproblem D rBar rC rHat γ S)) *
              (D *ᵥ xiPadded D rBar rC rHat γ S) i) := by
  have hmul :
      ∑ k : Fin S.card, D i (supportEmb S k) * xiSubproblem D rBar rC rHat γ S k =
        (D *ᵥ xiPadded D rBar rC rHat γ S) i := by
    rw [xiPadded_def]
    change dotProduct (subvec S (fun j ↦ D i j)) (xiSubproblem D rBar rC rHat γ S) =
      dotProduct (fun j ↦ D i j) (zeroPad S (xiSubproblem D rBar rC rHat γ S))
    exact dotProduct_subvec_zeroPad S (fun j ↦ D i j) _
  rw [lagrangianGradEntry_def, hmul]

/-- KKT stationarity consistency: for every `i ∈ S`, the Lagrangian gradient entry
`(∇L)_i` at `(Ξ(S), μ*)` vanishes. -/
theorem lagrangianGradEntry_eq_zero_of_mem {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {S : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ S) :
    lagrangianGradEntry D rBar rC rHat γ S i = 0 := by
  have hS : S.Nonempty := ⟨i, hi⟩
  obtain ⟨k, hk⟩ := mem_range_supportEmb.mpr hi
  subst hk
  have hkkt := (xiSubproblem_lagrange_multiplier hD htw hfeas hS).2.1
  have hkkt_k := congrFun hkkt k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, subvec_apply] at hkkt_k
  have hrow :
      ∑ m : Fin S.card, D (supportEmb S k) (supportEmb S m) * xiSubproblem D rBar rC rHat γ S m =
        (submat S D *ᵥ xiSubproblem D rBar rC rHat γ S) k := rfl
  rw [lagrangianGradEntry_def, hrow]
  linarith

/-- Variance-to-excess-return ratio `D[i,i] / 𝔯[i]` used as the branching criterion when the
fixed support `S` is empty. -/
noncomputable def varianceToReturnRatio (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  D i i / excessReturn rHat rC i

@[simp]
lemma varianceToReturnRatio_apply (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (i : Fin N) :
    varianceToReturnRatio D rC rHat i = D i i / excessReturn rHat rC i := by
  simp [varianceToReturnRatio]

/-- Left-branch fixed support `S^L = S ∪ {j}` including asset `j` (Section 5.2, line 776). -/
def leftSupport (S : Finset (Fin N)) (j : Fin N) : Finset (Fin N) :=
  insert j S

@[simp]
lemma leftSupport_eq (S : Finset (Fin N)) (j : Fin N) :
    leftSupport S j = insert j S := by
  simp [leftSupport]

/-- Right-branch candidate set `P^R = P \ {j}` excluding asset `j` (Section 5.2, line 780). -/
def rightCand (P : Finset (Fin N)) (j : Fin N) : Finset (Fin N) :=
  P.erase j

@[simp]
lemma rightCand_eq (P : Finset (Fin N)) (j : Fin N) :
    rightCand P j = P.erase j := by
  simp [rightCand]

/-- Right-branch reachable support `S^R = S ∪ (P \ {j})` (Section 5.2, line 781). -/
def rightSupport (S P : Finset (Fin N)) (j : Fin N) : Finset (Fin N) :=
  S ∪ P.erase j

@[simp]
lemma rightSupport_eq (S P : Finset (Fin N)) (j : Fin N) :
    rightSupport S P j = S ∪ P.erase j := by
  simp [rightSupport]

/-- Lower bound `lb^R = ξ(S^R)ᵀ D_{S^R} ξ(S^R) + β |S|` assigned to the right child node of `(𝒫¹)`
(Section 5.3, equation `eq:right_lb`, line 793). -/
noncomputable def rightLowerBoundP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β : ℝ) (S P : Finset (Fin N)) (j : Fin N) : ℝ :=
  let SR := rightSupport S P j
  let ξR := xiSubproblem D rBar rC rHat γ SR
  dotProduct ξR (submat SR D *ᵥ ξR) + β * (S.card : ℝ)

lemma rightLowerBoundP1_def (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β : ℝ) (S P : Finset (Fin N)) (j : Fin N) :
    rightLowerBoundP1 D rBar rC rHat γ β S P j =
      dotProduct (xiSubproblem D rBar rC rHat γ (rightSupport S P j))
          (submat (rightSupport S P j) D *ᵥ
            xiSubproblem D rBar rC rHat γ (rightSupport S P j)) +
        β * (S.card : ℝ) := by
  simp [rightLowerBoundP1]

/-- Upper bound `ub^L = ξ(S^L)ᵀ D_{S^L} ξ(S^L) + β |S^L|` assigned to the left child node of
`(𝒫¹)` (Section 5.3, line 787). -/
noncomputable def leftUpperBoundP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β : ℝ) (S : Finset (Fin N)) (j : Fin N) : ℝ :=
  let SL := leftSupport S j
  let ξL := xiSubproblem D rBar rC rHat γ SL
  dotProduct ξL (submat SL D *ᵥ ξL) + β * (SL.card : ℝ)

lemma leftUpperBoundP1_def (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β : ℝ) (S : Finset (Fin N)) (j : Fin N) :
    leftUpperBoundP1 D rBar rC rHat γ β S j =
      dotProduct (xiSubproblem D rBar rC rHat γ (leftSupport S j))
          (submat (leftSupport S j) D *ᵥ
            xiSubproblem D rBar rC rHat γ (leftSupport S j)) +
        β * ((leftSupport S j).card : ℝ) := by
  simp [leftUpperBoundP1]

/-- Lower bound `lb^L = lb + β` assigned to the left child node (Section 5.3, line 787). -/
def leftLowerBoundP1 (lb β : ℝ) : ℝ :=
  lb + β

@[simp]
lemma leftLowerBoundP1_apply (lb β : ℝ) :
    leftLowerBoundP1 lb β = lb + β := by
  simp [leftLowerBoundP1]

/-- Right child node `(x, lb^R, ub, P^R, S)` generated when branching on `j` in Algorithm 1
(Section 5.3, line 791, and Algorithm 1 `\label{algo:pseudo1}`, line 853). -/
noncomputable def rightChildP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β : ℝ) (node : BnBNode N) (j : Fin N) : BnBNode N where
  x := node.x
  lb := rightLowerBoundP1 D rBar rC rHat γ β node.fixed node.cand j
  ub := node.ub
  cand := rightCand node.cand j
  fixed := node.fixed

@[simp]
lemma rightChildP1_x (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (rightChildP1 D rBar rC rHat γ β node j).x = node.x := by
  simp [rightChildP1]

@[simp]
lemma rightChildP1_lb (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (rightChildP1 D rBar rC rHat γ β node j).lb =
      rightLowerBoundP1 D rBar rC rHat γ β node.fixed node.cand j := by
  simp [rightChildP1]

@[simp]
lemma rightChildP1_ub (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (rightChildP1 D rBar rC rHat γ β node j).ub = node.ub := by
  simp [rightChildP1]

@[simp]
lemma rightChildP1_cand (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (rightChildP1 D rBar rC rHat γ β node j).cand = rightCand node.cand j := by
  simp [rightChildP1]

@[simp]
lemma rightChildP1_fixed (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (rightChildP1 D rBar rC rHat γ β node j).fixed = node.fixed := by
  simp [rightChildP1]

/-- Left child node `(Ξ(S^L), lb + β, ub^L, P^R, S^L)` generated when branching on `j` in
Algorithm 1 (Section 5.3, line 787, and Algorithm 1 `\label{algo:pseudo1}`, line 858). -/
noncomputable def leftChildP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β : ℝ) (node : BnBNode N) (j : Fin N) : BnBNode N where
  x := xiPadded D rBar rC rHat γ (leftSupport node.fixed j)
  lb := leftLowerBoundP1 node.lb β
  ub := leftUpperBoundP1 D rBar rC rHat γ β node.fixed j
  cand := rightCand node.cand j
  fixed := leftSupport node.fixed j

@[simp]
lemma leftChildP1_x (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (leftChildP1 D rBar rC rHat γ β node j).x =
      xiPadded D rBar rC rHat γ (leftSupport node.fixed j) := by
  simp [leftChildP1]

@[simp]
lemma leftChildP1_lb (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (leftChildP1 D rBar rC rHat γ β node j).lb = leftLowerBoundP1 node.lb β := by
  simp [leftChildP1]

@[simp]
lemma leftChildP1_ub (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (leftChildP1 D rBar rC rHat γ β node j).ub =
      leftUpperBoundP1 D rBar rC rHat γ β node.fixed j := by
  simp [leftChildP1]

@[simp]
lemma leftChildP1_cand (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (leftChildP1 D rBar rC rHat γ β node j).cand = rightCand node.cand j := by
  simp [leftChildP1]

@[simp]
lemma leftChildP1_fixed (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) (j : Fin N) :
    (leftChildP1 D rBar rC rHat γ β node j).fixed = leftSupport node.fixed j := by
  simp [leftChildP1]

/-- Right-subtree pruning predicate `ub^* - ε ≤ lb^R + β` (Section 5.3, line 797). -/
def rightPruneCond (lbR β ubStar eps : ℝ) : Prop :=
  ubStar - eps ≤ lbR + β

@[simp]
lemma rightPruneCond_iff (lbR β ubStar eps : ℝ) :
    rightPruneCond lbR β ubStar eps ↔ ubStar - eps ≤ lbR + β := by
  simp [rightPruneCond]

end NodeStateAndTransitions

section PruningAndSubtreeBounds

variable {N : ℕ}

/-- Proposition 11 (`\label{prop:pruning}`, lines 801–803): if `ub^* - ε ≤ lb^R + β`, then every
feasible portfolio `x ∈ 𝒳` whose support satisfies `S ⊂ σ(x) ⊆ S^R` satisfies
`ub^* - ε ≤ ℱ_β(x)`, so every strict descendant support in the right subtree can be pruned. -/
theorem right_node_pruning_P1 {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 < β)
    {S P : Finset (Fin N)} {j : Fin N} {ubStar eps : ℝ}
    (hprune : rightPruneCond (rightLowerBoundP1 D rBar rC rHat γ β S P j) β ubStar eps)
    {x : Fin N → ℝ} (hx : x ∈ feasibleSetP1 D rBar rC rHat γ)
    (hsub_strict : S ⊂ support x) (hsub_SR : support x ⊆ rightSupport S P j) :
    ubStar - eps ≤ objP1 D β x := by
  let SR := rightSupport S P j
  have hcard_lt : S.card < (support x).card := Finset.card_lt_card hsub_strict
  have hcard_le : (support x).card ≤ SR.card := Finset.card_le_card hsub_SR
  have hSR_ne : SR.Nonempty := Finset.card_pos.mp (by omega)
  have hx_subspace : x ∈ supportSubspace SR :=
    mem_supportSubspace_iff_support_subset.mpr hsub_SR
  have hmin := (xiPadded_isUniqueMin hD htw hfeas hSR_ne ⟨hx, hx_subspace⟩).1
  have hquad_eq :
      dotProduct (xiPadded D rBar rC rHat γ SR) (D *ᵥ xiPadded D rBar rC rHat γ SR) =
        dotProduct (xiSubproblem D rBar rC rHat γ SR)
          (submat SR D *ᵥ xiSubproblem D rBar rC rHat γ SR) := by
    rw [xiPadded_def]
    exact (dotProduct_submat_zeroPad SR D _ _).symm
  rw [hquad_eq] at hmin
  have hcard_succ : (S.card : ℝ) + 1 ≤ l0Norm x := by
    rw [l0Norm_def]
    exact_mod_cast (Nat.succ_le_of_lt hcard_lt)
  have hpen : β * ((S.card : ℝ) + 1) ≤ β * l0Norm x :=
    mul_le_mul_of_nonneg_left hcard_succ hβ.le
  rw [rightPruneCond_iff, rightLowerBoundP1_def] at hprune
  rw [objP1_eq]
  dsimp only [SR] at hmin
  linarith

/-- Exponential pruning count (Section 5.3, lines 815–818): when `Disjoint S P` and `j ∈ P`, the
finset of strict descendant supports `{S' : S ⊂ S' ∧ S' ⊆ S^R}` in the right subtree has
cardinality `2 ^ |P^R| - 1 = ∑_{i=1}^{|P^R|} choose(|P^R|, i) = 2 ^ (|P| - 1) - 1`. -/
theorem card_pruned_supports_eq {S P : Finset (Fin N)} (hdisj : Disjoint S P)
    {j : Fin N} (hj : j ∈ P) :
    (Finset.univ.powerset.filter
        (fun S' : Finset (Fin N) ↦ S ⊂ S' ∧ S' ⊆ rightSupport S P j)).card =
      2 ^ (rightCand P j).card - 1 ∧
    (Finset.univ.powerset.filter
        (fun S' : Finset (Fin N) ↦ S ⊂ S' ∧ S' ⊆ rightSupport S P j)).card =
      ∑ i ∈ Finset.Icc 1 (rightCand P j).card, Nat.choose (rightCand P j).card i ∧
    (Finset.univ.powerset.filter
        (fun S' : Finset (Fin N) ↦ S ⊂ S' ∧ S' ⊆ rightSupport S P j)).card =
      2 ^ (P.card - 1) - 1 := by
  let PR := rightCand P j
  have hdisjR : Disjoint S PR := hdisj.mono_right (Finset.erase_subset j P)
  have hcard_bij :
      (Finset.univ.powerset.filter
          (fun S' : Finset (Fin N) ↦ S ⊂ S' ∧ S' ⊆ rightSupport S P j)).card =
        (PR.powerset.erase ∅).card := by
    refine Finset.card_bij (fun S' _ ↦ S' \ S) ?_ ?_ ?_
    · intro S' hS'
      rw [Finset.mem_filter] at hS'
      rcases hS'.2 with ⟨hstrict, hsubSR⟩
      rw [rightSupport_eq] at hsubSR
      rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro hemp
        have hle : S' ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact hstrict.not_subset hle
      · intro i hi
        rw [Finset.mem_sdiff] at hi
        rcases Finset.mem_union.mp (hsubSR hi.1) with hiS | hiPR
        · exact absurd hiS hi.2
        · exact hiPR
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      have h1 : S ∪ (S₁ \ S) = S₁ := Finset.union_sdiff_of_subset hS₁.2.1.le
      have h2 : S ∪ (S₂ \ S) = S₂ := Finset.union_sdiff_of_subset hS₂.2.1.le
      rw [← h1, ← h2, heq]
    · intro T hT
      rw [Finset.mem_erase, Finset.mem_powerset] at hT
      rcases hT with ⟨hT_ne, hT_sub⟩
      have hdisjT : Disjoint S T := hdisjR.mono_right hT_sub
      refine ⟨S ∪ T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset, rightSupport_eq]
        refine ⟨Finset.subset_univ _, ?_, Finset.union_subset_union_right hT_sub⟩
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
        intro heq
        have hle : T ⊆ S := heq ▸ Finset.subset_union_right
        have hemp : T = ∅ :=
          (Finset.inter_eq_right.mpr hle).symm.trans (Finset.disjoint_iff_inter_eq_empty.mp hdisjT)
        exact hT_ne hemp
      · rw [Finset.union_sdiff_cancel_left hdisjT]
  have herase_card : (PR.powerset.erase ∅).card = 2 ^ PR.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset PR), Finset.card_powerset]
  have hchoose_sum :
      ∑ i ∈ Finset.Icc 1 PR.card, Nat.choose PR.card i = 2 ^ PR.card - 1 := by
    have hfull := Nat.sum_range_choose PR.card
    have hrange : Finset.range (PR.card + 1) = insert 0 (Finset.Icc 1 PR.card) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right] at hfull
    omega
  have hPR_card : PR.card = P.card - 1 := Finset.card_erase_of_mem hj
  refine ⟨hcard_bij.trans herase_card, ?_, ?_⟩
  · rw [hcard_bij, herase_card, hchoose_sum]
  · rw [hcard_bij, herase_card, hPR_card]

/-- Lower bound `lb^R` for the right child node in `(𝒫²)` obtained by fixing `S` and restricting
the remaining candidates to `P^R = P \ {j}` (Section 5.3, line 819). -/
noncomputable def rightLowerBoundP2 (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ)
    (rHat : Fin N → ℝ) (γ β T : ℝ) (S P : Finset (Fin N)) (j : Fin N) : ℝ :=
  let SR := rightSupport S P j
  let πR := piSubproblem D rC rHat T SR
  γ * matNorm (submat SR D) πR -
    dotProduct (subvec SR (excessReturn rHat rC)) πR + β * (S.card : ℝ)

lemma rightLowerBoundP2_def (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ)
    (rHat : Fin N → ℝ) (γ β T : ℝ) (S P : Finset (Fin N)) (j : Fin N) :
    rightLowerBoundP2 D rC rHat γ β T S P j =
      γ * matNorm (submat (rightSupport S P j) D)
          (piSubproblem D rC rHat T (rightSupport S P j)) -
        dotProduct (subvec (rightSupport S P j) (excessReturn rHat rC))
          (piSubproblem D rC rHat T (rightSupport S P j)) +
        β * (S.card : ℝ) := by
  simp [rightLowerBoundP2]

/-- Analogous right-subtree pruning theorem for `(𝒫²)` (Section 5.3, line 819): if
`ub^* - ε ≤ lb^R₂ + β`, then every feasible portfolio `x ∈ 𝒴` with `S ⊂ σ(x) ⊆ S^R` satisfies
`ub^* - ε ≤ 𝒢_β(x)`. -/
theorem right_node_pruning_P2 {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hT : 0 < T) (hβ : 0 < β)
    {S P : Finset (Fin N)} {j : Fin N} {ubStar eps : ℝ}
    (hprune : rightPruneCond (rightLowerBoundP2 D rC rHat γ β T S P j) β ubStar eps)
    {x : Fin N → ℝ} (hx : x ∈ feasibleSetP2 D T)
    (hsub_strict : S ⊂ support x) (hsub_SR : support x ⊆ rightSupport S P j) :
    ubStar - eps ≤ objP2 D rC rHat γ β x := by
  let SR := rightSupport S P j
  have hcard_lt : S.card < (support x).card := Finset.card_lt_card hsub_strict
  have hcard_le : (support x).card ≤ SR.card := Finset.card_le_card hsub_SR
  have hSR_ne : SR.Nonempty := Finset.card_pos.mp (by omega)
  have hx_subspace : x ∈ supportSubspace SR :=
    mem_supportSubspace_iff_support_subset.mpr hsub_SR
  have hmin := (piPadded_isUniqueMin hD hfeas hSR_ne hT ⟨hx, hx_subspace⟩).1
  have hred_eq :
      γ * matNorm D (piPadded D rC rHat T SR) -
          dotProduct (excessReturn rHat rC) (piPadded D rC rHat T SR) =
        γ * matNorm (submat SR D) (piSubproblem D rC rHat T SR) -
          dotProduct (subvec SR (excessReturn rHat rC)) (piSubproblem D rC rHat T SR) := by
    rw [piPadded_def]
    exact subproblemP2_equiv_obj D rC rHat γ SR _
  rw [hred_eq] at hmin
  have hcard_succ : (S.card : ℝ) + 1 ≤ l0Norm x := by
    rw [l0Norm_def]
    exact_mod_cast (Nat.succ_le_of_lt hcard_lt)
  have hpen : β * ((S.card : ℝ) + 1) ≤ β * l0Norm x :=
    mul_le_mul_of_nonneg_left hcard_succ hβ.le
  rw [rightPruneCond_iff, rightLowerBoundP2_def] at hprune
  rw [objP2_eq]
  dsimp only [SR] at hmin
  linarith

/-- Algorithm 1 (`\label{algo:pseudo1}`, lines 857–858) left-child upper-bound soundness: for
`S^L = insert j S` and `0 ≤ β`, `Ξ(S^L)` is feasible for `(𝒫¹)` and its objective value is
bounded above by `ub^L = leftUpperBoundP1 D rBar rC rHat γ β S j`. -/
theorem leftChildP1_ub_sound {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 ≤ β)
    (S : Finset (Fin N)) (j : Fin N) :
    xiPadded D rBar rC rHat γ (leftSupport S j) ∈ feasibleSetP1 D rBar rC rHat γ ∧
      objP1 D β (xiPadded D rBar rC rHat γ (leftSupport S j)) ≤
        leftUpperBoundP1 D rBar rC rHat γ β S j := by
  let SL := leftSupport S j
  have hSL_ne : SL.Nonempty := Finset.insert_nonempty j S
  refine ⟨(xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas hSL_ne).1, ?_⟩
  rw [objP1_eq, leftUpperBoundP1_def]
  have hquad :
      dotProduct (xiPadded D rBar rC rHat γ SL) (D *ᵥ xiPadded D rBar rC rHat γ SL) =
        dotProduct (xiSubproblem D rBar rC rHat γ SL)
          (submat SL D *ᵥ xiSubproblem D rBar rC rHat γ SL) := by
    rw [xiPadded_def]
    exact (dotProduct_submat_zeroPad SL D _ _).symm
  have hl0 : l0Norm (xiPadded D rBar rC rHat γ SL) ≤ (SL.card : ℝ) := by
    rw [l0Norm_def, xiPadded_def]
    exact Nat.cast_le.mpr (card_support_zeroPad_le SL _)
  rw [hquad]
  nlinarith

/-- Algorithm 1 (`\label{algo:pseudo1}`, lines 848–859) branching partition and node-validity
invariance: branching on `j` partitions every support `ω ⊆ S ∪ P` into the right subtree
`ω ⊆ S^R` (`j ∉ ω`) or the left subtree `S^L ⊆ ω ∪ S` with `j ∈ ω`, and both child nodes
preserve `BnBNode.IsValid`. -/
theorem branching_partition_supports (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β : ℝ) {node : BnBNode N} (hval : node.IsValid) (j : Fin N) :
    (∀ ω : Finset (Fin N), ω ⊆ node.fixed ∪ node.cand →
      ω ⊆ rightSupport node.fixed node.cand j ∨
        (leftSupport node.fixed j ⊆ ω ∪ node.fixed ∧ j ∈ ω)) ∧
    (rightChildP1 D rBar rC rHat γ β node j).IsValid ∧
    (leftChildP1 D rBar rC rHat γ β node j).IsValid := by
  refine ⟨fun ω hω ↦ ?_, ?_, ?_⟩
  · by_cases hjω : j ∈ ω
    · right
      refine ⟨?_, hjω⟩
      rw [leftSupport_eq]
      exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_left _ hjω, Finset.subset_union_right⟩
    · left
      rw [rightSupport_eq]
      intro i hi
      rcases Finset.mem_union.mp (hω hi) with hiS | hiP
      · exact Finset.mem_union_left _ hiS
      · have hij : i ≠ j := fun h ↦ hjω (h ▸ hi)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hij, hiP⟩)
  · rw [BnBNode.isValid_iff, rightChildP1_fixed, rightChildP1_cand, rightCand_eq]
    exact hval.mono_right (Finset.erase_subset j node.cand)
  · rw [BnBNode.isValid_iff, leftChildP1_fixed, leftChildP1_cand, leftSupport_eq, rightCand_eq,
      Finset.disjoint_insert_left]
    exact ⟨Finset.notMem_erase j node.cand, hval.mono_right (Finset.erase_subset j node.cand)⟩

/-- Exact branching partition when `node.fixed ⊆ ω`: any support `ω` satisfying
`node.fixed ⊆ ω ⊆ node.fixed ∪ node.cand` falls into either the right child region
`node.fixed ⊆ ω ⊆ rightSupport node.fixed node.cand j` (when `j ∉ ω`) or the left child region
`leftSupport node.fixed j ⊆ ω ⊆ leftSupport node.fixed j ∪ rightCand node.cand j` (when `j ∈ ω`).
-/
theorem branching_partition_exact {node : BnBNode N} {j : Fin N} {ω : Finset (Fin N)}
    (hS : node.fixed ⊆ ω) (hSP : ω ⊆ node.fixed ∪ node.cand) :
    (node.fixed ⊆ ω ∧ ω ⊆ rightSupport node.fixed node.cand j) ∨
      (leftSupport node.fixed j ⊆ ω ∧
        ω ⊆ leftSupport node.fixed j ∪ rightCand node.cand j) := by
  by_cases hjω : j ∈ ω
  · right
    refine ⟨Finset.insert_subset_iff.mpr ⟨hjω, hS⟩, fun i hi ↦ ?_⟩
    by_cases hij : i = j
    · exact Finset.mem_union_left _ (hij ▸ Finset.mem_insert_self j node.fixed)
    · rcases Finset.mem_union.mp (hSP hi) with hiS | hiP
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hiS)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hij, hiP⟩)
  · left
    refine ⟨hS, fun i hi ↦ ?_⟩
    rcases Finset.mem_union.mp (hSP hi) with hiS | hiP
    · exact Finset.mem_union_left _ hiS
    · have hij : i ≠ j := fun h ↦ hjω (h ▸ hi)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hij, hiP⟩)


end PruningAndSubtreeBounds

end Papers.arxiv_2609_11749
