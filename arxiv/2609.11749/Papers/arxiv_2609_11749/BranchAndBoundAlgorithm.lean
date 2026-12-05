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

public import Papers.arxiv_2609_11749.BranchAndBound

/-!
# Priority-Queue Execution, Global `ε`-Optimality, and Market Witness for Algorithm 1

This module formalizes the priority-queue execution, termination, and global `ε`-optimality of
Algorithm 1 (`\label{algo:pseudo1}`, Section 5.4, lines 820–864) of *Sparsity Regularized and
Robust Mean Variance Portfolio Selection Under Ellipsoidal Uncertainty* (`arXiv:2609.11749`) under
standard Lean axioms, together with a concrete non-degenerate 3-asset correlated market witness
establishing joint satisfiability of the standing assumptions.

## Main declarations

* `Papers.arxiv_2609_11749.warmStartElimSet`, `Papers.arxiv_2609_11749.selectBranchIndex`:
  top-`k` warm-start elimination `J_k ⊆ P` and branching index selection (Sections 5.1–5.2).
* `Papers.arxiv_2609_11749.NodeBoundInvariant`,
  `Papers.arxiv_2609_11749.children_preserve_invariant`: node lower-bound and leaf upper-bound
  soundness invariants preserved across left/right child branching.
* `Papers.arxiv_2609_11749.BnBState`, `Papers.arxiv_2609_11749.bnbStep`,
  `Papers.arxiv_2609_11749.bnbRun`, `Papers.arxiv_2609_11749.bnbRun_terminates`,
  `Papers.arxiv_2609_11749.bnbRun_eps_optimal`: priority-queue state transitions, finite
  termination, and global `ε`-optimality of Algorithm 1.
* `Papers.arxiv_2609_11749.witnessCov`, `Papers.arxiv_2609_11749.witnessCov_posDef`,
  `Papers.arxiv_2609_11749.witness_joint_assumptions`: non-degenerate 3-asset correlated market
  instance jointly satisfying Assumptions 1, 2, and 3.

## Source correspondence

* Section 5, Sections 5.1–5.4, and Algorithm 1,
  lines 734–864 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11749

open Matrix Finset

section PrivateHelpers

private lemma objP1_eq {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (x : Fin N → ℝ) :
    objP1 D β x = dotProduct x (D *ᵥ x) + β * l0Norm x := rfl

private lemma excessReturn_apply {N : ℕ} (rHat : Fin N → ℝ) (rC : ℝ) (i : Fin N) :
    excessReturn rHat rC i = rHat i - rC := rfl

private lemma targetWealthAssumption_iff (rBar rC : ℝ) :
    TargetWealthAssumption rBar rC ↔ rC < rBar := Iff.rfl

end PrivateHelpers

section AlgorithmExecutionAndSoundness

variable {N : ℕ}

/-- Top-`k` warm-start elimination set `J_k ⊆ P` removing the `min k |P|` candidate assets with
largest warm-start deficit `b[i] - |u_P[i]|`. -/
noncomputable def warmStartElimSet (b uP : Fin N → ℝ) (cand : Finset (Fin N)) (k : ℕ) :
    Finset (Fin N) := by
  classical
  let le : Fin N → Fin N → Bool := fun i j ↦
    decide (warmStartDeficit b uP j < warmStartDeficit b uP i ∨
      (warmStartDeficit b uP j = warmStartDeficit b uP i ∧ i ≤ j))
  exact (((cand.sort (· ≤ ·)).mergeSort le).take k).toFinset

lemma warmStartElimSet_subset (b uP : Fin N → ℝ) (cand : Finset (Fin N)) (k : ℕ) :
    warmStartElimSet b uP cand k ⊆ cand := by
  classical
  intro i hi
  dsimp only [warmStartElimSet] at hi
  exact (Finset.mem_sort _).mp
    ((List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)))

lemma warmStartElimSet_zero (b uP : Fin N → ℝ) (cand : Finset (Fin N)) :
    warmStartElimSet b uP cand 0 = ∅ := by
  classical
  simp [warmStartElimSet]

lemma warmStartUpdate_eq_self_of_zero (b uP : Fin N → ℝ) (cand : Finset (Fin N)) :
    warmStartUpdate cand (warmStartElimSet b uP cand 0) = cand := by
  rw [warmStartElimSet_zero, warmStartUpdate_empty]

/-- Branching index selected from a nonempty candidate set `P`: maximizes `|∇L_i|` when `S ≠ ∅`,
and minimizes `D[i,i] / 𝔯[i]` when `S = ∅`. -/
noncomputable def selectBranchIndex (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (cand fixed : Finset (Fin N)) (hcand : cand.Nonempty) : Fin N :=
  if fixed.Nonempty then
    (cand.exists_max_image (fun i ↦ |lagrangianGradEntry D rBar rC rHat γ fixed i|) hcand).choose
  else
    (cand.exists_min_image (fun i ↦ varianceToReturnRatio D rC rHat i) hcand).choose

lemma selectBranchIndex_mem (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) {cand fixed : Finset (Fin N)} (hcand : cand.Nonempty) :
    selectBranchIndex D rBar rC rHat γ cand fixed hcand ∈ cand := by
  unfold selectBranchIndex
  split_ifs
  · exact (cand.exists_max_image
      (fun i ↦ |lagrangianGradEntry D rBar rC rHat γ fixed i|) hcand).choose_spec.1
  · exact (cand.exists_min_image
      (fun i ↦ varianceToReturnRatio D rC rHat i) hcand).choose_spec.1

lemma selectBranchIndex_opt (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) {cand fixed : Finset (Fin N)} (hcand : cand.Nonempty) :
    (fixed.Nonempty → ∀ i ∈ cand,
      |lagrangianGradEntry D rBar rC rHat γ fixed i| ≤
        |lagrangianGradEntry D rBar rC rHat γ fixed
          (selectBranchIndex D rBar rC rHat γ cand fixed hcand)|) ∧
    (¬ fixed.Nonempty → ∀ i ∈ cand,
      varianceToReturnRatio D rC rHat
          (selectBranchIndex D rBar rC rHat γ cand fixed hcand) ≤
        varianceToReturnRatio D rC rHat i) := by
  unfold selectBranchIndex
  constructor
  · intro hne
    simp only [hne, ↓reduceIte]
    exact (cand.exists_max_image
      (fun i ↦ |lagrangianGradEntry D rBar rC rHat γ fixed i|) hcand).choose_spec.2
  · intro hnot
    simp only [hnot, ↓reduceIte]
    exact (cand.exists_min_image
      (fun i ↦ varianceToReturnRatio D rC rHat i) hcand).choose_spec.2

/-- Subproblem quadratic objective `ξ(ω)ᵀ D_ω ξ(ω)` used for root and right-child lower bounds.
-/
noncomputable def subproblemQuadObjP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) : ℝ :=
  dotProduct (xiSubproblem D rBar rC rHat γ ω)
    (submat ω D *ᵥ xiSubproblem D rBar rC rHat γ ω)

lemma subproblemQuadObjP1_eq_xiPadded (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) :
    subproblemQuadObjP1 D rBar rC rHat γ ω =
      dotProduct (xiPadded D rBar rC rHat γ ω) (D *ᵥ xiPadded D rBar rC rHat γ ω) := by
  rw [subproblemQuadObjP1, xiPadded_def]
  exact dotProduct_submat_zeroPad ω D _ _

lemma subproblemQuadObjP1_mono {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω₁ ω₂ : Finset (Fin N)}
    (hω₁ : ω₁.Nonempty) (hsub : ω₁ ⊆ ω₂) :
    subproblemQuadObjP1 D rBar rC rHat γ ω₂ ≤ subproblemQuadObjP1 D rBar rC rHat γ ω₁ := by
  have hω₂ : ω₂.Nonempty := hω₁.mono hsub
  have hmem₁ := xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas hω₁
  have hsub₂ : xiPadded D rBar rC rHat γ ω₁ ∈ supportSubspace ω₂ :=
    mem_supportSubspace_iff_support_subset.mpr
      ((mem_supportSubspace_iff_support_subset.mp hmem₁.2).trans hsub)
  rw [subproblemQuadObjP1_eq_xiPadded, subproblemQuadObjP1_eq_xiPadded]
  exact (xiPadded_isUniqueMin hD htw hfeas hω₂ ⟨hmem₁.1, hsub₂⟩).1

/-- Right-child lower bound `lb^R` equals `subproblemQuadObjP1(S^R) + β |S|`. -/
lemma rightLowerBoundP1_eq (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (S P : Finset (Fin N)) (j : Fin N) :
    rightLowerBoundP1 D rBar rC rHat γ β S P j =
      subproblemQuadObjP1 D rBar rC rHat γ (rightSupport S P j) + β * (S.card : ℝ) := by
  rw [rightLowerBoundP1_def, subproblemQuadObjP1]

/-- Monotonicity of right-child lower bounds: if `lb ≤ subproblemQuadObjP1(S ∪ P) + β |S|`
and `S^R ≠ ∅`, then `lb ≤ lb^R`. -/
theorem rightLowerBoundP1_ge_of_le {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {S P : Finset (Fin N)} {j : Fin N}
    (hSR_ne : (rightSupport S P j).Nonempty) {lb : ℝ}
    (hlb : lb ≤ subproblemQuadObjP1 D rBar rC rHat γ (S ∪ P) + β * (S.card : ℝ)) :
    lb ≤ rightLowerBoundP1 D rBar rC rHat γ β S P j := by
  have hsub : rightSupport S P j ⊆ S ∪ P := by
    rw [rightSupport_eq]
    exact Finset.union_subset_union_right (Finset.erase_subset j P)
  have hmono := subproblemQuadObjP1_mono hD htw hfeas hSR_ne hsub
  rw [rightLowerBoundP1_eq]
  linarith

/-- Soundness of `rightLowerBoundP1` for every feasible portfolio `x ∈ 𝒳` whose support lies
between `S` and `S^R`: `S ⊆ σ(x) ⊆ S^R → lb^R ≤ ℱ_β(x)` (including `σ(x) = S`). -/
theorem rightLowerBoundP1_sound {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 ≤ β)
    {S P : Finset (Fin N)} {j : Fin N} {x : Fin N → ℝ}
    (hx : x ∈ feasibleSetP1 D rBar rC rHat γ) (hS : S ⊆ support x)
    (hSR : support x ⊆ rightSupport S P j) :
    rightLowerBoundP1 D rBar rC rHat γ β S P j ≤ objP1 D β x := by
  let SR := rightSupport S P j
  have hx_ne : x ≠ 0 := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hx
  have hσ_ne : (support x).Nonempty := support_nonempty_iff.mpr hx_ne
  have hSR_ne : SR.Nonempty := hσ_ne.mono hSR
  have hx_sub : x ∈ supportSubspace SR := mem_supportSubspace_iff_support_subset.mpr hSR
  have hmin := (xiPadded_isUniqueMin hD htw hfeas hSR_ne ⟨hx, hx_sub⟩).1
  rw [← subproblemQuadObjP1_eq_xiPadded] at hmin
  have hcard : (S.card : ℝ) ≤ l0Norm x := by
    rw [l0Norm_def]
    exact Nat.cast_le.mpr (Finset.card_le_card hS)
  have hpen : β * (S.card : ℝ) ≤ β * l0Norm x := mul_le_mul_of_nonneg_left hcard hβ
  rw [rightLowerBoundP1_eq, objP1_eq]
  linarith

/-- Inductive lower-bound soundness for `leftLowerBoundP1`: if the parent lower bound `lb`
bounds the pure quadratic objective from below (`lb ≤ xᵀ D x + β |S|` for every `x ∈ 𝒳` with
`S ⊆ σ(x)`), then `lb^L = lb + β` bounds `xᵀ D x + β (|S| + 1)` from below on `S^L = S ∪ {j}`
whenever `j ∉ S`. -/
theorem leftLowerBoundP1_sound {D : Matrix (Fin N) (Fin N) ℝ}
    {rBar rC : ℝ} {rHat : Fin N → ℝ} {γ β : ℝ} (hβ : 0 ≤ β)
    {S : Finset (Fin N)} {j : Fin N} (hjS : j ∉ S) {lb : ℝ}
    (hlb_parent : ∀ x ∈ feasibleSetP1 D rBar rC rHat γ, S ⊆ support x →
      lb ≤ dotProduct x (D *ᵥ x) + β * (S.card : ℝ)) :
    ∀ x ∈ feasibleSetP1 D rBar rC rHat γ, leftSupport S j ⊆ support x →
      leftLowerBoundP1 lb β ≤ dotProduct x (D *ᵥ x) + β * ((leftSupport S j).card : ℝ) ∧
        leftLowerBoundP1 lb β ≤ objP1 D β x := by
  intro x hx hxL
  rw [leftSupport_eq] at hxL ⊢
  have hS : S ⊆ support x := (Finset.subset_insert j S).trans hxL
  have hpar := hlb_parent x hx hS
  have hcardL : ((insert j S).card : ℝ) = (S.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem hjS, Nat.cast_add, Nat.cast_one]
  have hcard_le : ((insert j S).card : ℝ) ≤ l0Norm x := by
    rw [l0Norm_def]
    exact Nat.cast_le.mpr (Finset.card_le_card hxL)
  rw [leftLowerBoundP1_apply, hcardL, objP1_eq]
  refine ⟨by linarith, ?_⟩
  have hpen : β * ((S.card : ℝ) + 1) ≤ β * l0Norm x := by
    rw [← hcardL]
    exact mul_le_mul_of_nonneg_left hcard_le hβ
  linarith

/-- Root node `(u_P, lb_0, ub_0, P \ J_k, ∅)` constructed at initialization, using the full
candidate solution `u_P = Ξ(P)` and root lower score `lb_0 = ξ(P)ᵀ D_P ξ(P)`. -/
noncomputable def rootNodeP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ ub0 : ℝ) (b : Fin N → ℝ) (k : ℕ) : BnBNode N :=
  let uP := xiPadded D rBar rC rHat γ Finset.univ
  let lb0 := subproblemQuadObjP1 D rBar rC rHat γ Finset.univ
  let cand0 := warmStartUpdate Finset.univ (warmStartElimSet b uP Finset.univ k)
  ⟨uP, lb0, ub0, cand0, ∅⟩

lemma rootNodeP1_isValid (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ ub0 : ℝ) (b : Fin N → ℝ) (k : ℕ) :
    (rootNodeP1 D rBar rC rHat γ ub0 b k).IsValid := by
  simp [rootNodeP1]

lemma rootNodeP1_zero_elim_cand (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ ub0 : ℝ) (b : Fin N → ℝ) :
    (rootNodeP1 D rBar rC rHat γ ub0 b 0).cand = Finset.univ := by
  simp [rootNodeP1, warmStartUpdate_eq_self_of_zero]

/-- Root lower-bound soundness: `lb_0 = ξ(𝕀_N)ᵀ D ξ(𝕀_N)` bounds `xᵀ D x` and `ℱ_β(x)` from
below for every feasible portfolio `x ∈ 𝒳`. -/
theorem rootNodeP1_lb_sound {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 ≤ β)
    (ub0 : ℝ) (b : Fin N → ℝ) (k : ℕ) {x : Fin N → ℝ} (hx : x ∈ feasibleSetP1 D rBar rC rHat γ) :
    (rootNodeP1 D rBar rC rHat γ ub0 b k).lb ≤
        dotProduct x (D *ᵥ x) + β * ((rootNodeP1 D rBar rC rHat γ ub0 b k).fixed.card : ℝ) ∧
      (rootNodeP1 D rBar rC rHat γ ub0 b k).lb ≤ objP1 D β x := by
  have hx_ne : x ≠ 0 := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hx
  obtain ⟨i, _⟩ := support_nonempty_iff.mpr hx_ne
  have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hx_sub : x ∈ feasibleSetP1 D rBar rC rHat γ ∩ supportSubspace Finset.univ :=
    ⟨hx, mem_supportSubspace_iff_support_subset.mpr (Finset.subset_univ _)⟩
  have hmin := (xiPadded_isUniqueMin hD htw hfeas hN_ne hx_sub).1
  rw [← subproblemQuadObjP1_eq_xiPadded] at hmin
  simp only [rootNodeP1, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  refine ⟨hmin, ?_⟩
  rw [objP1_eq]
  have hpen : 0 ≤ β * l0Norm x := mul_nonneg hβ (l0Norm_nonneg x)
  linarith

/-- Soundness invariant carried by every node `(x, lb, ub, P, S)` in the branch-and-bound queue:
`S` and `P` are disjoint, and `lb` lower-bounds the penalized objective on all feasible portfolios
supported within the subtree `S ⊆ σ(x) ⊆ S ∪ P`. -/
def NodeBoundInvariant (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (node : BnBNode N) : Prop :=
  node.IsValid ∧
    (∀ x ∈ feasibleSetP1 D rBar rC rHat γ,
      node.fixed ⊆ support x → support x ⊆ node.fixed ∪ node.cand →
        node.lb ≤ dotProduct x (D *ᵥ x) + β * (node.fixed.card : ℝ) ∧
          node.lb ≤ objP1 D β x) ∧
    (∀ x ∈ feasibleSetP1 D rBar rC rHat γ,
      support x = node.fixed → node.ub ≤ objP1 D β x)

/-- Child nodes generated by the `Branch&Bound` subroutine preserve `NodeBoundInvariant` whenever
`j ∈ node.cand` and `S^R` is nonempty for the right child. -/
theorem children_preserve_invariant {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 ≤ β) {node : BnBNode N}
    (hinv : NodeBoundInvariant D rBar rC rHat γ β node) {j : Fin N} (hj : j ∈ node.cand) :
    ((rightSupport node.fixed node.cand j).Nonempty →
      NodeBoundInvariant D rBar rC rHat γ β (rightChildP1 D rBar rC rHat γ β node j)) ∧
    NodeBoundInvariant D rBar rC rHat γ β (leftChildP1 D rBar rC rHat γ β node j) := by
  have hpart := branching_partition_supports D rBar rC rHat γ β hinv.1 j
  refine ⟨fun hSR_ne ↦ ⟨hpart.2.1, fun x hx hS hSR ↦ ?_,
      fun x hx hsupp ↦ by
        rw [rightChildP1_ub]
        exact hinv.2.2 x hx (by simpa [rightChildP1_fixed] using hsupp)⟩,
    ⟨hpart.2.2, fun x hx hSL hSR_L ↦ ?_, fun x hx hsupp ↦ ?_⟩⟩
  · rw [rightChildP1_fixed] at hS
    rw [rightChildP1_fixed, rightChildP1_cand, rightCand_eq, ← rightSupport_eq] at hSR
    have hquad_min :
        subproblemQuadObjP1 D rBar rC rHat γ (rightSupport node.fixed node.cand j) ≤
          dotProduct x (D *ᵥ x) := by
      have hx_sub : x ∈ supportSubspace (rightSupport node.fixed node.cand j) :=
        mem_supportSubspace_iff_support_subset.mpr hSR
      have hmin := (xiPadded_isUniqueMin hD htw hfeas hSR_ne ⟨hx, hx_sub⟩).1
      rwa [← subproblemQuadObjP1_eq_xiPadded] at hmin
    have hcard : (node.fixed.card : ℝ) ≤ l0Norm x := by
      rw [l0Norm_def]
      exact Nat.cast_le.mpr (Finset.card_le_card hS)
    have hpen : β * (node.fixed.card : ℝ) ≤ β * l0Norm x := mul_le_mul_of_nonneg_left hcard hβ
    rw [rightChildP1_lb, rightChildP1_fixed, rightLowerBoundP1_eq, objP1_eq]
    exact ⟨by linarith, by linarith⟩
  · have hjS : j ∉ node.fixed := Finset.disjoint_right.mp ((BnBNode.isValid_iff node).mp hinv.1) hj
    rw [leftChildP1_fixed] at hSL ⊢
    rw [leftChildP1_fixed, leftChildP1_cand] at hSR_L
    rw [leftChildP1_lb]
    have hle : leftSupport node.fixed j ∪ rightCand node.cand j ⊆ node.fixed ∪ node.cand := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiL | hiR
      · rw [leftSupport_eq, Finset.mem_insert] at hiL
        rcases hiL with rfl | hiS
        · exact Finset.mem_union_right _ hj
        · exact Finset.mem_union_left _ hiS
      · rw [rightCand_eq] at hiR
        exact Finset.mem_union_right _ (Finset.erase_subset j node.cand hiR)
    have hparent : ∀ z ∈ feasibleSetP1 D rBar rC rHat γ, node.fixed ⊆ support z →
        support z ⊆ leftSupport node.fixed j ∪ rightCand node.cand j →
        node.lb ≤ dotProduct z (D *ᵥ z) + β * (node.fixed.card : ℝ) :=
      fun z hz hzS hzSR ↦ (hinv.2.1 z hz hzS (hzSR.trans hle)).1
    have hxS : node.fixed ⊆ support x := by
      rw [leftSupport_eq] at hSL
      exact (Finset.subset_insert j node.fixed).trans hSL
    have hparx := hparent x hx hxS hSR_L
    have hcardL : ((leftSupport node.fixed j).card : ℝ) = (node.fixed.card : ℝ) + 1 := by
      rw [leftSupport_eq, Finset.card_insert_of_notMem hjS, Nat.cast_add, Nat.cast_one]
    have hcard_le : ((leftSupport node.fixed j).card : ℝ) ≤ l0Norm x := by
      rw [l0Norm_def]
      exact Nat.cast_le.mpr (Finset.card_le_card hSL)
    have hpen : β * ((leftSupport node.fixed j).card : ℝ) ≤ β * l0Norm x :=
      mul_le_mul_of_nonneg_left hcard_le hβ
    rw [hcardL] at hpen
    rw [leftLowerBoundP1_apply, hcardL, objP1_eq]
    exact ⟨by linarith, by linarith⟩
  · rw [leftChildP1_fixed] at hsupp
    rw [leftChildP1_ub, leftUpperBoundP1_def]
    have hSL_ne : (leftSupport node.fixed j).Nonempty := by
      rw [leftSupport_eq]
      exact Finset.insert_nonempty j node.fixed
    have hx_sub : x ∈ supportSubspace (leftSupport node.fixed j) :=
      mem_supportSubspace_iff_support_subset.mpr hsupp.le
    have hmin := (xiPadded_isUniqueMin hD htw hfeas hSL_ne ⟨hx, hx_sub⟩).1
    have hquad := subproblemQuadObjP1_eq_xiPadded D rBar rC rHat γ (leftSupport node.fixed j)
    rw [subproblemQuadObjP1] at hquad
    have hl0_eq : ((leftSupport node.fixed j).card : ℝ) = l0Norm x := by
      rw [l0Norm_def, hsupp]
    rw [hquad, hl0_eq, objP1_eq]
    linarith

/-- Single node-expansion subroutine matching `Branch&Bound(q, x, lb, ub, P, S)` in Algorithm 1:
if `P` is nonempty, selects `j ∈ P`, enqueues the right child when `S^R` is nonempty and
`lb^R + β < ub* - ε`, and enqueues the left child. -/
noncomputable def branchAndBoundChildren (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β ubStar eps : ℝ) (node : BnBNode N) : List (BnBNode N) :=
  if hcand : node.cand.Nonempty then
    let j := selectBranchIndex D rBar rC rHat γ node.cand node.fixed hcand
    let rc := rightChildP1 D rBar rC rHat γ β node j
    let lc := leftChildP1 D rBar rC rHat γ β node j
    let rightList :=
      if (rightSupport node.fixed node.cand j).Nonempty ∧ rc.lb + β < ubStar - eps then
        [rc]
      else []
    rightList ++ [lc]
  else []

/-- Tree-size potential `∑_{node ∈ q} (2 * 2 ^ |node.cand| - 1)` counting the maximum remaining
subproblem evaluations in queue `q`; strictly decreases on every node expansion step. -/
def queueMeasure (q : List (BnBNode N)) : ℕ :=
  (q.map (fun node ↦ 2 * 2 ^ node.cand.card - 1)).sum

lemma queueMeasure_append (q₁ q₂ : List (BnBNode N)) :
    queueMeasure (q₁ ++ q₂) = queueMeasure q₁ + queueMeasure q₂ := by
  simp [queueMeasure]

lemma queueMeasure_children_lt (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β ubStar eps : ℝ) (node : BnBNode N) :
    queueMeasure (branchAndBoundChildren D rBar rC rHat γ β ubStar eps node) <
      2 * 2 ^ node.cand.card - 1 := by
  have hpow_pos : ∀ m : ℕ, 0 < 2 ^ m := fun m ↦ Nat.pos_of_ne_zero (pow_ne_zero m two_ne_zero)
  dsimp only [branchAndBoundChildren, queueMeasure]
  by_cases hcand : node.cand.Nonempty
  · simp only [hcand, ↓reduceDIte]
    set j := selectBranchIndex D rBar rC rHat γ node.cand node.fixed hcand
    have hj : j ∈ node.cand := selectBranchIndex_mem D rBar rC rHat γ hcand
    have hcard : (rightCand node.cand j).card = node.cand.card - 1 := by
      rw [rightCand_eq, Finset.card_erase_of_mem hj]
    have hpos : 0 < node.cand.card := Finset.card_pos.mpr hcand
    have hsucc : node.cand.card = (node.cand.card - 1) + 1 := by omega
    have hp1 : 0 < 2 ^ (node.cand.card - 1) := hpow_pos _
    by_cases hR : (rightSupport node.fixed node.cand j).Nonempty ∧
        (rightChildP1 D rBar rC rHat γ β node j).lb + β < ubStar - eps
    · simp only [hR, and_self]
      simp only [↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, rightChildP1_cand, leftChildP1_cand, hcard]
      conv_rhs => rw [hsucc, pow_succ']
      omega
    · simp only [hR, ↓reduceIte, List.map_append, List.map_nil, List.sum_append, List.sum_nil,
        zero_add, List.map_cons, List.sum_cons, add_zero, leftChildP1_cand, hcard]
      conv_rhs => rw [hsucc, pow_succ']
      omega
  · simp only [hcand, ↓reduceDIte, List.map_nil, List.sum_nil]
    have hp := hpow_pos node.cand.card
    omega

/-- Auxiliary recursion for extracting a minimum-`lb` node from a priority queue while
preserving FIFO tie-breaking. -/
noncomputable def popMinNodeGo (best : BnBNode N) (prefixRev : List (BnBNode N)) :
    List (BnBNode N) → BnBNode N × List (BnBNode N)
  | [] => (best, prefixRev.reverse)
  | n :: rest =>
    if n.lb < best.lb then
      popMinNodeGo n (best :: prefixRev) rest
    else
      popMinNodeGo best (n :: prefixRev) rest

/-- Extracts a minimum-`lb` node from a nonempty priority queue (preserving FIFO tie-breaking:
strict improvement `<` replaces the incumbent minimum, while equal `lb` keeps the earlier entry),
returning `(minNode, remainingQueue)`. -/
noncomputable def popMinNode : (q : List (BnBNode N)) → BnBNode N × List (BnBNode N)
  | [] => (⟨0, 0, 0, ∅, ∅⟩, [])
  | hd :: tl => popMinNodeGo hd [] tl

private lemma popMinNode_go_spec {best : BnBNode N} {prefixRev rest : List (BnBNode N)}
    (hbest : ∀ n ∈ prefixRev, best.lb ≤ n.lb) :
    let res := popMinNodeGo best prefixRev rest
    (∀ n, n ∈ best :: (prefixRev ++ rest) ↔ n = res.1 ∨ n ∈ res.2) ∧
      (∀ n ∈ best :: (prefixRev ++ rest), res.1.lb ≤ n.lb) ∧
      queueMeasure (res.1 :: res.2) = queueMeasure (best :: (prefixRev ++ rest)) := by
  induction rest generalizing best prefixRev with
  | nil =>
    simp only [popMinNodeGo, List.append_nil]
    refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_reverse]
    · rcases List.mem_cons.mp hn with rfl | hn
      · exact le_rfl
      · exact hbest n hn
    · simp [queueMeasure]
  | cons a rest ih =>
    simp only [popMinNodeGo]
    split_ifs with hlt
    · have hbest' : ∀ n ∈ best :: prefixRev, a.lb ≤ n.lb := by
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact hlt.le
        · exact le_trans hlt.le (hbest n hn)
      obtain ⟨hmem, hmin, hmeas⟩ := ih hbest'
      refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
      · rw [← hmem n]
        simp only [List.mem_cons, List.mem_append]
        tauto
      · apply hmin
        simp only [List.mem_cons, List.mem_append] at hn ⊢
        tauto
      · rw [hmeas]
        simp only [queueMeasure, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
        ring
    · have hbest' : ∀ n ∈ a :: prefixRev, best.lb ≤ n.lb := by
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact not_lt.mp hlt
        · exact hbest n hn
      obtain ⟨hmem, hmin, hmeas⟩ := ih hbest'
      refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
      · rw [← hmem n]
        simp only [List.mem_cons, List.mem_append]
        tauto
      · apply hmin
        simp only [List.mem_cons, List.mem_append] at hn ⊢
        tauto
      · rw [hmeas]
        simp only [queueMeasure, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
        ring

lemma popMinNode_spec {hd : BnBNode N} {tl : List (BnBNode N)} :
    let res := popMinNode (hd :: tl)
    (∀ n, n ∈ hd :: tl ↔ n = res.1 ∨ n ∈ res.2) ∧
      (∀ n ∈ hd :: tl, res.1.lb ≤ n.lb) ∧
      queueMeasure (res.1 :: res.2) = queueMeasure (hd :: tl) := by
  simpa [popMinNode] using
    (popMinNode_go_spec (best := hd) (prefixRev := ([] : List (BnBNode N))) (rest := tl)
      (fun _ h ↦ absurd h List.not_mem_nil))

/-- Execution state `(q, ub*, x*, minPopLb)` of Algorithm 1: priority queue `q`, incumbent
objective value `ub*`, incumbent portfolio `x*`, and optional lowest `lb` encountered at
termination when stopping early via `ub* - lb ≤ ε`. -/
structure BnBState (N : ℕ) where
  /-- Current active priority queue of branch-and-bound nodes. -/
  queue : List (BnBNode N)
  /-- Best upper bound `ub*` found so far. -/
  ubStar : ℝ
  /-- Incumbent feasible portfolio `x*` (when initialized from a feasible root). -/
  xStar : Fin N → ℝ
  /-- Minimum popped node lower bound when stopped by `ub* - node.lb ≤ ε`. -/
  stopLb : Option ℝ

/-- Global coverage and soundness invariant for a branch-and-bound state `st`:
1. every node in `st.queue` satisfies `NodeBoundInvariant`;
2. `st.xStar` is feasible in `𝒳` with `objP1 D β st.xStar ≤ st.ubStar`;
3. every feasible `x ∈ 𝒳` either already satisfies `st.ubStar - eps ≤ objP1 D β x` or lies in
   the subtree `node.fixed ⊆ σ(x) ⊆ node.fixed ∪ node.cand` of some queued node `node ∈ st.queue`;
4. if `st.stopLb = some lb`, then `st.ubStar - eps ≤ lb` and `lb ≤ objP1 D β x` for all queued
   subtree members. -/
def BnBState.Invariant (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β eps : ℝ) (st : BnBState N) : Prop :=
  (∀ node ∈ st.queue, NodeBoundInvariant D rBar rC rHat γ β node) ∧
    st.xStar ∈ feasibleSetP1 D rBar rC rHat γ ∧
    objP1 D β st.xStar ≤ st.ubStar ∧
    (∀ x ∈ feasibleSetP1 D rBar rC rHat γ,
      st.ubStar - eps ≤ objP1 D β x ∨
        ∃ node ∈ st.queue, node.fixed ⊆ support x ∧ support x ⊆ node.fixed ∪ node.cand) ∧
    (∀ lb, st.stopLb = some lb → st.ubStar - eps ≤ lb ∧
      ∀ node ∈ st.queue, lb ≤ node.lb)

/-- Initial branch-and-bound state for Algorithm 1 with warm-start parameter `k`. When `k = 0`,
`rootNode.cand = Finset.univ` covers all portfolios. -/
noncomputable def bnbInitState (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ β : ℝ) (b : Fin N → ℝ) (k : ℕ) : BnBState N :=
  let uP := xiPadded D rBar rC rHat γ Finset.univ
  let ub0 := objP1 D β uP
  let root := rootNodeP1 D rBar rC rHat γ ub0 b k
  ⟨[root], ub0, uP, none⟩

theorem bnbInitState_zero_invariant [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 ≤ β) (eps : ℝ) (b : Fin N → ℝ) :
    (bnbInitState D rBar rC rHat γ β b 0).Invariant D rBar rC rHat γ β eps := by
  refine ⟨?_, ?_, le_rfl, ?_, fun _ h ↦ by simp [bnbInitState] at h⟩
  · intro node hnode
    rw [bnbInitState, List.mem_singleton] at hnode
    subst hnode
    refine ⟨rootNodeP1_isValid D rBar rC rHat γ _ b 0,
      fun x hx _ _ ↦ rootNodeP1_lb_sound hD htw hfeas hβ _ b 0 hx,
      fun x hx hsupp ↦ ?_⟩
    simp only [rootNodeP1] at hsupp
    have hx_ne := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hx
    obtain ⟨i, hi⟩ := support_nonempty_iff.mpr hx_ne
    rw [hsupp] at hi
    exact absurd hi (Finset.notMem_empty i)
  · exact (xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas
      Finset.univ_nonempty).1
  · intro x _hx
    right
    refine ⟨rootNodeP1 D rBar rC rHat γ
        (objP1 D β (xiPadded D rBar rC rHat γ Finset.univ)) b 0, ?_, ?_, ?_⟩
    · simp [bnbInitState]
    · simp [rootNodeP1]
    · rw [rootNodeP1_zero_elim_cand]
      exact (Finset.subset_univ _).trans Finset.subset_union_right

/-- Single priority-queue iteration matching the `while` body of Algorithm 1: pops the highest
priority (minimum `lb`, FIFO tie-breaking) node, updates the incumbent `(ub*, x*)`, checks
`ub* - lb ≤ ε`, and otherwise replaces the node by `branchAndBoundChildren`. -/
noncomputable def bnbStep (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β eps : ℝ) (st : BnBState N) : BnBState N :=
  match st.queue with
  | [] => st
  | hd :: tl =>
    let pop := popMinNode (hd :: tl)
    let node := pop.1
    let rest := pop.2
    let ubStar' := if node.ub < st.ubStar then node.ub else st.ubStar
    let xStar' := if node.ub < st.ubStar then node.x else st.xStar
    if ubStar' - node.lb ≤ eps then
      ⟨hd :: tl, ubStar', xStar', some node.lb⟩
    else
      let children := branchAndBoundChildren D rBar rC rHat γ β ubStar' eps node
      ⟨rest ++ children, ubStar', xStar', none⟩

lemma bnbStep_measure_lt {D : Matrix (Fin N) (Fin N) ℝ} {rBar rC : ℝ} {rHat : Fin N → ℝ}
    {γ β eps : ℝ} {st : BnBState N} {hd : BnBNode N} {tl : List (BnBNode N)}
    (hq : st.queue = hd :: tl) (hnone : (bnbStep D rBar rC rHat γ β eps st).stopLb = none) :
    queueMeasure (bnbStep D rBar rC rHat γ β eps st).queue < queueMeasure st.queue := by
  dsimp only [bnbStep] at hnone ⊢
  rw [hq] at hnone ⊢
  dsimp only at hnone ⊢
  set pop := popMinNode (hd :: tl)
  set node := pop.1
  set rest := pop.2
  set ubStar' := if node.ub < st.ubStar then node.ub else st.ubStar
  by_cases hstop : ubStar' - node.lb ≤ eps
  · simp only [hstop, ↓reduceIte] at hnone
    simp at hnone
  · simp only [hstop, ↓reduceIte]
    obtain ⟨_, _, hmeas⟩ := popMinNode_spec (hd := hd) (tl := tl)
    rw [← hmeas, queueMeasure_append]
    have hch := queueMeasure_children_lt D rBar rC rHat γ β ubStar' eps node
    change queueMeasure rest + queueMeasure
        (branchAndBoundChildren D rBar rC rHat γ β ubStar' eps node) <
      queueMeasure (node :: rest)
    simp only [queueMeasure, List.map_cons, List.sum_cons] at hch ⊢
    omega

/-- Executes the Algorithm 1 priority-queue loop to completion by well-founded recursion on
`queueMeasure st.queue`, terminating when either the queue is empty or `ub* - lb ≤ ε`. -/
noncomputable def bnbRun (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β eps : ℝ) (st : BnBState N) : BnBState N :=
  if h : st.queue = [] ∨ st.stopLb.isSome then
    st
  else
    let st' := bnbStep D rBar rC rHat γ β eps st
    if hnone : st'.stopLb = none then
      match hq : st.queue with
      | [] => absurd hq (by tauto)
      | hd :: tl =>
        have hmeas : queueMeasure st'.queue < queueMeasure st.queue :=
          bnbStep_measure_lt hq hnone
        bnbRun D rBar rC rHat γ β eps st'
    else
      st'
termination_by queueMeasure st.queue

/-- Finite termination characterization of `bnbRun`: the returned state satisfies either
`queue = []` or `stopLb = some lb` with `ub* - lb ≤ ε` (assuming valid input `stopLb = none`). -/
theorem bnbRun_terminates (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β eps : ℝ) (st : BnBState N) (hinit : st.stopLb = none) :
    let res := bnbRun D rBar rC rHat γ β eps st
    res.queue = [] ∨ ∃ lb, res.stopLb = some lb ∧ res.ubStar - lb ≤ eps := by
  fun_induction bnbRun D rBar rC rHat γ β eps st with
  | case1 st h =>
    rcases h with hq | hsome
    · exact Or.inl hq
    · rw [hinit] at hsome; simp at hsome
  | case2 st h st' hnone hd tl hq hwf ih =>
    exact ih hnone
  | case3 st h st' hne =>
    dsimp only [st'] at hne ⊢
    rcases hq : st.queue with _ | ⟨hd, tl⟩
    · exact absurd (Or.inl hq) h
    · dsimp only [bnbStep] at hne ⊢
      rw [hq] at hne ⊢
      dsimp only at hne ⊢
      set pop := popMinNode (hd :: tl)
      set node := pop.1
      set ubStar' := if node.ub < st.ubStar then node.ub else st.ubStar
      by_cases hstop : ubStar' - node.lb ≤ eps
      · simp only [hstop, ↓reduceIte]
        exact Or.inr ⟨node.lb, rfl, hstop⟩
      · simp only [hstop, ↓reduceIte] at hne
        exact absurd trivial hne

private lemma bnbStep_preserves_invariant {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β eps : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 ≤ β) (heps : 0 ≤ eps) {st : BnBState N}
    (hinv : st.Invariant D rBar rC rHat γ β eps)
    (hfeas_nodes : ∀ node ∈ st.queue, node.x ∈ feasibleSetP1 D rBar rC rHat γ ∧
      objP1 D β node.x ≤ node.ub) :
    (bnbStep D rBar rC rHat γ β eps st).Invariant D rBar rC rHat γ β eps ∧
      (∀ node ∈ (bnbStep D rBar rC rHat γ β eps st).queue,
        node.x ∈ feasibleSetP1 D rBar rC rHat γ ∧ objP1 D β node.x ≤ node.ub) := by
  rcases hq : st.queue with _ | ⟨hd, tl⟩
  · have hstep_eq : bnbStep D rBar rC rHat γ β eps st = st := by simp [bnbStep, hq]
    rw [hstep_eq]
    exact ⟨hinv, hfeas_nodes⟩
  · obtain ⟨hnodes, hxStar_feas, hxStar_ub, hcov, _⟩ := hinv
    obtain ⟨hmem_pop, hmin_pop, _⟩ := popMinNode_spec (hd := hd) (tl := tl)
    set pop := popMinNode (hd :: tl)
    set node := pop.1
    set rest := pop.2
    have hnode_mem : node ∈ st.queue := hq ▸ (hmem_pop node).mpr (Or.inl rfl)
    have hnode_feas := hfeas_nodes node hnode_mem
    have hnode_inv := hnodes node hnode_mem
    let ubStar' := if node.ub < st.ubStar then node.ub else st.ubStar
    let xStar' := if node.ub < st.ubStar then node.x else st.xStar
    have hxStar'_feas : xStar' ∈ feasibleSetP1 D rBar rC rHat γ := by
      dsimp only [xStar']; split_ifs; exacts [hnode_feas.1, hxStar_feas]
    have hxStar'_ub : objP1 D β xStar' ≤ ubStar' := by
      dsimp only [xStar', ubStar']; split_ifs; exacts [hnode_feas.2, hxStar_ub]
    have hub_le : ubStar' ≤ st.ubStar := by
      dsimp only [ubStar']; split_ifs with h <;> [exact h.le; exact le_rfl]
    have hubStar'_le_node : ubStar' ≤ node.ub := by
      dsimp only [ubStar']; split_ifs with h <;> linarith
    dsimp only [bnbStep]
    rw [hq]
    dsimp only
    change (if ubStar' - node.lb ≤ eps then
        ({ queue := hd :: tl, ubStar := ubStar', xStar := xStar',
           stopLb := some node.lb } : BnBState N)
      else
        { queue := rest ++ branchAndBoundChildren D rBar rC rHat γ β ubStar' eps node,
          ubStar := ubStar', xStar := xStar', stopLb := none }).Invariant
        D rBar rC rHat γ β eps ∧
      (∀ m ∈ (if ubStar' - node.lb ≤ eps then
          ({ queue := hd :: tl, ubStar := ubStar', xStar := xStar',
             stopLb := some node.lb } : BnBState N)
        else
          { queue := rest ++ branchAndBoundChildren D rBar rC rHat γ β ubStar' eps node,
            ubStar := ubStar', xStar := xStar', stopLb := none }).queue,
        m.x ∈ feasibleSetP1 D rBar rC rHat γ ∧ objP1 D β m.x ≤ m.ub)
    by_cases hstop : ubStar' - node.lb ≤ eps
    · simp only [hstop, ↓reduceIte]
      dsimp only [BnBState.Invariant]
      refine ⟨⟨fun m hm ↦ hnodes m (hq ▸ hm), hxStar'_feas, hxStar'_ub, ?_, ?_⟩,
        fun m hm ↦ hfeas_nodes m (hq ▸ hm)⟩
      · intro x hx
        rcases hcov x hx with hcut | ⟨m, hm, hS, hSP⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨m, hq ▸ hm, hS, hSP⟩
      · intro lb hlb
        simp only [Option.some.injEq] at hlb
        subst hlb
        exact ⟨by linarith, hmin_pop⟩
    · simp only [hstop, ↓reduceIte]
      push Not at hstop
      dsimp only [BnBState.Invariant]
      have hch_inv : ∀ c ∈ branchAndBoundChildren D rBar rC rHat γ β ubStar' eps node,
          NodeBoundInvariant D rBar rC rHat γ β c ∧
            c.x ∈ feasibleSetP1 D rBar rC rHat γ ∧ objP1 D β c.x ≤ c.ub := by
        intro c hc
        unfold branchAndBoundChildren at hc
        split_ifs at hc with hcand
        · set j := selectBranchIndex D rBar rC rHat γ node.cand node.fixed hcand
          have hj : j ∈ node.cand := selectBranchIndex_mem D rBar rC rHat γ hcand
          have hch := children_preserve_invariant hD htw hfeas hβ hnode_inv hj
          have hlc_feas :
              (leftChildP1 D rBar rC rHat γ β node j).x ∈ feasibleSetP1 D rBar rC rHat γ ∧
              objP1 D β (leftChildP1 D rBar rC rHat γ β node j).x ≤
                (leftChildP1 D rBar rC rHat γ β node j).ub := by
            rw [leftChildP1_x, leftChildP1_ub]
            exact leftChildP1_ub_sound hD htw hfeas hβ node.fixed j
          rcases List.mem_append.mp hc with hrc | hlc
          · split_ifs at hrc with hcond
            · rw [List.mem_singleton] at hrc; subst hrc
              exact ⟨hch.1 hcond.1, by simpa using hnode_feas.1, by simpa using hnode_feas.2⟩
            · simp at hrc
          · rw [List.mem_singleton] at hlc; subst hlc
            exact ⟨hch.2, hlc_feas.1, hlc_feas.2⟩
        · simp at hc
      refine ⟨⟨fun m hm ↦ ?_, hxStar'_feas, hxStar'_ub, ?_, fun _ h ↦ by simp at h⟩,
          fun m hm ↦ ?_⟩
      · rcases List.mem_append.mp hm with hm_rest | hm_ch
        · exact hnodes m (hq ▸ (hmem_pop m).mpr (Or.inr hm_rest))
        · exact (hch_inv m hm_ch).1
      · intro x hx
        rcases hcov x hx with hcut | ⟨m, hm, hS, hSP⟩
        · exact Or.inl (by linarith)
        · have hm_pop := (hmem_pop m).mp (hq ▸ hm)
          rcases hm_pop with rfl | hm_rest
          · by_cases hcand : node.cand.Nonempty
            · set j := selectBranchIndex D rBar rC rHat γ node.cand node.fixed hcand
              rcases branching_partition_exact hS hSP with
                  ⟨hSR_S, hSR_sub⟩ | ⟨hSL_S, hSL_sub⟩
              · have hx_ne : x ≠ 0 := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hx
                have hSR_ne : (rightSupport node.fixed node.cand j).Nonempty :=
                  (support_nonempty_iff.mpr hx_ne).mono hSR_sub
                by_cases hprune :
                    (rightChildP1 D rBar rC rHat γ β node j).lb + β < ubStar' - eps
                · right
                  refine ⟨rightChildP1 D rBar rC rHat γ β node j,
                    List.mem_append_right rest ?_, by simpa using hSR_S, ?_⟩
                  · unfold branchAndBoundChildren
                    simp only [hcand, ↓reduceDIte]
                    split_ifs with hcond
                    · exact List.mem_append_left _ (List.mem_singleton_self _)
                    · exact absurd ⟨hSR_ne, hprune⟩ hcond
                  · simpa using hSR_sub
                · push Not at hprune
                  by_cases hstrict : node.fixed ⊂ support x
                  · left
                    rcases lt_or_eq_of_le hβ with hβ_pos | hβ0
                    · exact right_node_pruning_P1 hD htw hfeas hβ_pos
                        (by simpa [rightChildP1_lb] using hprune) hx hstrict hSR_sub
                    · subst hβ0
                      have hsr_le := rightLowerBoundP1_sound hD htw hfeas le_rfl hx hS hSR_sub
                      simp only [rightChildP1_lb, add_zero] at hprune
                      linarith
                  · left
                    have hsupp_eq : support x = node.fixed := by
                      apply Finset.Subset.antisymm _ hS
                      intro i hi
                      by_contra hin
                      exact hstrict ⟨hS, fun hsub ↦ hin (hsub hi)⟩
                    have hub_x : node.ub ≤ objP1 D β x := hnode_inv.2.2 x hx hsupp_eq
                    linarith
              · right
                refine ⟨leftChildP1 D rBar rC rHat γ β node j,
                  List.mem_append_right rest ?_, ?_, ?_⟩
                · simp only [branchAndBoundChildren, hcand, ↓reduceDIte]
                  exact List.mem_append_right _ (List.mem_singleton_self _)
                · simpa using hSL_S
                · simpa using hSL_sub
            · left
              have hcand_empty : node.cand = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcand
              have hsupp_eq : support x = node.fixed :=
                Finset.Subset.antisymm (by simpa [hcand_empty] using hSP) hS
              have hub_x : node.ub ≤ objP1 D β x := hnode_inv.2.2 x hx hsupp_eq
              linarith
          · exact Or.inr ⟨m, List.mem_append_left _ hm_rest, hS, hSP⟩
      · rcases List.mem_append.mp hm with hm_rest | hm_ch
        · exact hfeas_nodes m (hq ▸ (hmem_pop m).mpr (Or.inr hm_rest))
        · exact (hch_inv m hm_ch).2

private lemma bnbRun_preserves_invariant {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β eps : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 ≤ β) (heps : 0 ≤ eps) (st : BnBState N)
    (hinv : st.Invariant D rBar rC rHat γ β eps)
    (hfeas_nodes : ∀ node ∈ st.queue, node.x ∈ feasibleSetP1 D rBar rC rHat γ ∧
      objP1 D β node.x ≤ node.ub) :
    (bnbRun D rBar rC rHat γ β eps st).Invariant D rBar rC rHat γ β eps := by
  fun_induction bnbRun D rBar rC rHat γ β eps st with
  | case1 st h => exact hinv
  | case2 st h st' hnone hd tl hq hwf ih =>
    have hstep := bnbStep_preserves_invariant hD htw hfeas hβ heps hinv hfeas_nodes
    exact ih hstep.1 hstep.2
  | case3 st h st' hne =>
    exact (bnbStep_preserves_invariant hD htw hfeas hβ heps hinv hfeas_nodes).1

/-- Global `ε`-optimality of Algorithm 1 without warm-start elimination (`k = 0`): for
`N ≥ 1`, `D ≻ 0`, Assumptions 1–2, `β > 0`, and any tolerance `ε ≥ 0`, executing `bnbRun` from
`bnbInitState ... 0` terminates with a feasible portfolio `x* ∈ 𝒳` satisfying
`ℱ_β(x*) ≤ ub*` and `ub* - ε ≤ ℱ_β(x)` for every feasible portfolio `x ∈ 𝒳`. -/
theorem bnbRun_eps_optimal [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 < β) {eps : ℝ} (heps : 0 ≤ eps)
    (b : Fin N → ℝ) :
    let res := bnbRun D rBar rC rHat γ β eps (bnbInitState D rBar rC rHat γ β b 0)
    res.xStar ∈ feasibleSetP1 D rBar rC rHat γ ∧
      objP1 D β res.xStar ≤ res.ubStar ∧
      ∀ x ∈ feasibleSetP1 D rBar rC rHat γ, res.ubStar - eps ≤ objP1 D β x := by
  let st0 := bnbInitState D rBar rC rHat γ β b 0
  have hinv0 := bnbInitState_zero_invariant hD htw hfeas hβ.le eps b
  have hfeas0 : ∀ node ∈ st0.queue, node.x ∈ feasibleSetP1 D rBar rC rHat γ ∧
      objP1 D β node.x ≤ node.ub := by
    intro node hnode
    dsimp only [st0, bnbInitState] at hnode
    rw [List.mem_singleton] at hnode
    subst hnode
    exact ⟨(xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas
      Finset.univ_nonempty).1, le_rfl⟩
  have hterm := bnbRun_terminates D rBar rC rHat γ β eps st0 rfl
  have hinv := bnbRun_preserves_invariant hD htw hfeas hβ.le heps st0 hinv0 hfeas0
  obtain ⟨hnodes, hxStar, hub, hcov, hstop⟩ := hinv
  refine ⟨hxStar, hub, fun x hx ↦ ?_⟩
  rcases hcov x hx with hcut | ⟨m, hm, hS, hSP⟩
  · exact hcut
  · rcases hterm with hq | ⟨lb, hsome, hgap⟩
    · change (bnbRun D rBar rC rHat γ β eps st0).queue = [] at hq
      rw [hq] at hm
      exact absurd hm List.not_mem_nil
    · obtain ⟨hgap', hlb_le⟩ := hstop lb hsome
      have hm_le : m.lb ≤ objP1 D β x := ((hnodes m hm).2.1 x hx hS hSP).2
      have hlb_m : lb ≤ m.lb := hlb_le m hm
      linarith

end AlgorithmExecutionAndSoundness

section ConcreteMarketWitness

/-- Non-degenerate 3-asset tridiagonal correlated covariance matrix `D` with unit variances and
adjacent correlation `1/4` (`D[0,1] = D[1,0] = D[1,2] = D[2,1] = 1/4`, `D[0,2] = D[2,0] = 0`). -/
noncomputable def witnessCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1 / 4, 0], ![1 / 4, 1, 1 / 4], ![0, 1 / 4, 1]]

lemma witnessCov_def :
    witnessCov = Matrix.of ![![1, 1 / 4, 0], ![1 / 4, 1, 1 / 4], ![0, 1 / 4, 1]] := by
  simp [witnessCov]

/-- Risk-free period return `r_c = 1/50` for the 3-asset market witness. -/
noncomputable def witnessRC : ℝ := 1 / 50

lemma witnessRC_def : witnessRC = 1 / 50 := by simp [witnessRC]

/-- Target portfolio return `r̄ = 1/10 > r_c` for the 3-asset market witness. -/
noncomputable def witnessRBar : ℝ := 1 / 10

lemma witnessRBar_def : witnessRBar = 1 / 10 := by simp [witnessRBar]

/-- Heterogeneous nominal asset expected returns `r̂ = (1/10, 3/20, 1/5)` for the 3-asset market
witness. -/
noncomputable def witnessRHat : Fin 3 → ℝ :=
  ![1 / 10, 3 / 20, 1 / 5]

lemma witnessRHat_def : witnessRHat = ![1 / 10, 3 / 20, 1 / 5] := by simp [witnessRHat]

/-- Uncertainty ellipsoid radius `γ = 1/25` for the 3-asset market witness. -/
noncomputable def witnessGamma : ℝ := 1 / 25

lemma witnessGamma_def : witnessGamma = 1 / 25 := by simp [witnessGamma]

/-- Sparsity regularization weight `β = 1/100` for the 3-asset market witness. -/
noncomputable def witnessBeta : ℝ := 1 / 100

lemma witnessBeta_def : witnessBeta = 1 / 100 := by simp [witnessBeta]

/-- Risk budget `T = 1` for `(𝒫²)` in the 3-asset market witness. -/
def witnessT : ℝ := 1

lemma witnessT_def : witnessT = 1 := by simp [witnessT]

/-- The 3-asset correlated covariance matrix `witnessCov` is symmetric positive definite. -/
theorem witnessCov_posDef : witnessCov.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessCov]
  · have hquad : star x ⬝ᵥ (witnessCov *ᵥ x) =
        (x 0 + x 1 / 4) ^ 2 + (15 / 16) * (x 1 + 4 / 15 * x 2) ^ 2 + (14 / 15) * x 2 ^ 2 := by
      simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, witnessCov]
      ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have h0 : 0 ≤ (x 0 + x 1 / 4) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (15 / 16 : ℝ) * (x 1 + 4 / 15 * x 2) ^ 2 := by positivity
    have h2 : 0 ≤ (14 / 15 : ℝ) * x 2 ^ 2 := by positivity
    have hx2_sq : x 2 ^ 2 = 0 := by nlinarith
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp hx2_sq
    have hx1_sq : (x 1 + 4 / 15 * x 2) ^ 2 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by
      have := sq_eq_zero_iff.mp hx1_sq
      linarith
    have hx0_sq : (x 0 + x 1 / 4) ^ 2 = 0 := by nlinarith
    have hx0 : x 0 = 0 := by
      have := sq_eq_zero_iff.mp hx0_sq
      linarith
    apply hx
    funext i
    fin_cases i <;> assumption

/-- Joint satisfiability witness: the 3-asset correlated market `(witnessCov, witnessRBar,
witnessRC, witnessRHat, witnessGamma, witnessBeta, witnessT)` simultaneously satisfies
Assumption 1 (`TargetWealthAssumption`), Assumption 2 (`FeasibilityAssumption`), and
Assumption 3 (`ReturnMaxRiskAssumption`). -/
theorem witness_joint_assumptions :
    TargetWealthAssumption witnessRBar witnessRC ∧
      FeasibilityAssumption witnessCov witnessRC witnessRHat witnessGamma ∧
      ReturnMaxRiskAssumption witnessCov witnessRC witnessRHat witnessGamma witnessBeta
        witnessT := by
  have htw : TargetWealthAssumption witnessRBar witnessRC := by
    rw [targetWealthAssumption_iff, witnessRBar_def, witnessRC_def]
    norm_num
  have hfeas : FeasibilityAssumption witnessCov witnessRC witnessRHat witnessGamma := by
    refine ⟨by rw [witnessGamma_def]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;>
      simp [witnessCov, witnessRC, witnessRHat, witnessGamma, excessReturn_apply] <;>
      norm_num
  have hret :
      ReturnMaxRiskAssumption witnessCov witnessRC witnessRHat witnessGamma witnessBeta
        witnessT := by
    refine ⟨hfeas, ?_⟩
    rw [Finset.inf'_lt_iff]
    refine ⟨2, Finset.mem_univ 2, ?_⟩
    simp [witnessCov, witnessRC, witnessRHat, witnessGamma, witnessBeta, witnessT,
      excessReturn_apply]
    norm_num
  exact ⟨htw, hfeas, hret⟩

end ConcreteMarketWitness

end Papers.arxiv_2609_11749
