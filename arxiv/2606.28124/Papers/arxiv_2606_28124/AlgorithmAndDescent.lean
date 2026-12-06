module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Shima Shabani, Michael
   Breuss, "Reservoir Zero-Coordinatewise Projected Subspace Search for Minimization Over Sparse
   Symmetric Sets in Machine Learning", arXiv:2606.28124, https://arxiv.org/abs/2606.28124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2606_28124.SparseProjection
public import Papers.arxiv_2606_28124.Stationarity

import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Reservoir Subspace Search, Simple-CW Candidates, Descent, and Support Stabilization

Formalization of reservoir-induced projected subspaces, simple-CW swap candidates, ZCW warm starts,
sublevel compactness, inexact candidate-set descent, projected-gradient basic-feasibility cluster
limits, and deterministic support stabilization under the safeguard of `arXiv:2606.28124`:

1. **Reservoir-induced projected subspaces**: `prelimDir`, `reducedObj`,
   exact reduced gradient `hasFDerivAt_reducedObj` / `hasGradientAt_reducedObj`, and
   `IsProjectedSubspaceCandidate`.
2. **Simple-CW swap candidates, active-coordinate refinement, and ZCW warm start**:
   `simpleCWPlus`, `simpleCWMinus`, `simpleCWCandidates`, `simpleCWCandidates_subset_feasible`,
   `zcwWarmStart`, `activeCoordMinVal`, `IsActiveCoordRefinementIndex`, `activeCoordBestVal`,
   `simpleCWBestVal`, `IsActiveCoordStepsize`, and `IsActiveCoordOrSimpleCWStep`.
3. **Sublevel compactness, candidate descent, and basic-feasibility bridge**: `feasibleSublevel`,
   `LipschitzGradOnBounded`, `candMin`, `candGap`, `safeguardAdmissible`,
   `antitone_obj_of_relError`, `tendsto_obj_and_deltas_of_subproblemAccuracy`, and
   `isBasicFeasible_of_pg_candidate_cluster_of_lipschitzGradOnBounded`.
4. **Safeguard support stabilization**:
   `safeguardAdmissible_nonempty_of_init` and `eventual_fullSupport_stabilization_of_safeguard`.

## Main declarations

- `Papers.arxiv_2606_28124.prelimDir`, `Papers.arxiv_2606_28124.reducedObj`,
  `Papers.arxiv_2606_28124.hasFDerivAt_reducedObj`,
  `Papers.arxiv_2606_28124.hasGradientAt_reducedObj`,
  `Papers.arxiv_2606_28124.IsProjectedSubspaceCandidate`.
- `Papers.arxiv_2606_28124.simpleCWPlus`, `Papers.arxiv_2606_28124.simpleCWMinus`,
  `Papers.arxiv_2606_28124.simpleCWCandidates`,
  `Papers.arxiv_2606_28124.simpleCWCandidates_subset_feasible`,
  `Papers.arxiv_2606_28124.zcwWarmStart`,
  `Papers.arxiv_2606_28124.zcwWarmStart_mem_liftedFixedSupport`,
  `Papers.arxiv_2606_28124.activeCoordMinVal`,
  `Papers.arxiv_2606_28124.IsActiveCoordRefinementIndex`,
  `Papers.arxiv_2606_28124.activeCoordBestVal`,
  `Papers.arxiv_2606_28124.simpleCWBestVal`,
  `Papers.arxiv_2606_28124.IsActiveCoordStepsize`,
  `Papers.arxiv_2606_28124.IsActiveCoordOrSimpleCWStep`.
- `Papers.arxiv_2606_28124.feasibleSublevel`,
  `Papers.arxiv_2606_28124.isCompact_feasibleSublevel`,
  `Papers.arxiv_2606_28124.LipschitzGradOnBounded`, `Papers.arxiv_2606_28124.candMin`,
  `Papers.arxiv_2606_28124.candGap`, `Papers.arxiv_2606_28124.safeguardAdmissible`,
  `Papers.arxiv_2606_28124.sufficient_descent_of_accept`,
  `Papers.arxiv_2606_28124.antitone_obj_of_relError`,
  `Papers.arxiv_2606_28124.tendsto_obj_and_deltas_of_subproblemAccuracy`,
  `Papers.arxiv_2606_28124.activeSupportPGTrial`,
  `Papers.arxiv_2606_28124.activeSupportPGTrial_def`,
  `Papers.arxiv_2606_28124.isBasicFeasible_of_pg_candidate_cluster`,
  `Papers.arxiv_2606_28124.exists_backtracking_activeSupportPGTrial_of_lipschitzGradOnBounded`,
  `Papers.arxiv_2606_28124.isBasicFeasible_of_pg_candidate_cluster_of_lipschitzGradOnBounded`.
- `Papers.arxiv_2606_28124.safeguardAdmissible_nonempty_of_init`,
  `Papers.arxiv_2606_28124.eventual_fullSupport_stabilization_of_safeguard`.

## Source correspondence

- Section 3.1, Eq. (9): `prelimDir`, `reducedObj`,
  `hasFDerivAt_reducedObj`, `IsProjectedSubspaceCandidate` (Eq. (8) Gram-Schmidt/QR
  construction is abstracted via a general `LinearIsometry` `U`).
- Eq. (10), Eq. (19): `activeCoordMinVal`, `IsActiveCoordRefinementIndex`,
  `activeCoordBestVal`, `simpleCWPlus`, `simpleCWMinus`, `simpleCWCandidates`, `simpleCWBestVal`,
  `IsActiveCoordStepsize`, `IsActiveCoordOrSimpleCWStep`, `zcwWarmStart`.
- Assumption 1, Eq. (28):
  `feasibleSublevel`, `LipschitzGradOnBounded`, `candMin`, `candGap`, `safeguardAdmissible`,
  `sufficient_descent_of_accept`, `tendsto_obj_and_deltas_of_subproblemAccuracy`.
- Lemma 6, Eq. (30):
  `safeguardAdmissible_nonempty_of_init`, `eventual_fullSupport_stabilization_of_safeguard`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2606_28124

private lemma toDual_eq_innerSL {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) v = innerSL ℝ v := by
  ext; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-! ### 1. Reservoir-induced projected subspaces and reduced optimization -/

section ReservoirSubspaces

variable {n m : ℕ}

/-- Preliminary reservoir direction `d_ℓ` retaining coordinates in `activeSupport x ∪ {j}` of
`r - x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prelimDir (x r : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) := embedSupport (activeSupport x ∪ {j}) (restrictSupport _ (r - x))
/-- Definitional unfolding of `prelimDir`. -/
theorem prelimDir_def (x r : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    prelimDir x r j = embedSupport (activeSupport x ∪ {j}) (restrictSupport _ (r - x)) := rfl
/-- Coordinate evaluation of `prelimDir x r j` on `activeSupport x ∪ {j}`. -/
@[simp, grind =]
theorem prelimDir_apply_mem {x r : EuclideanSpace ℝ (Fin n)} {j i : Fin n}
    (hi : i ∈ activeSupport x ∪ {j}) : prelimDir x r j i = r i - x i := by
  rw [prelimDir_def, embedSupport_apply_mem _ hi, restrictSupport_apply]; rfl
/-- Coordinate evaluation of `prelimDir x r j` outside `activeSupport x ∪ {j}`. -/
@[simp, grind =]
theorem prelimDir_apply_notMem {x r : EuclideanSpace ℝ (Fin n)} {j i : Fin n}
    (hi : i ∉ activeSupport x ∪ {j}) : prelimDir x r j i = 0 := by
  rw [prelimDir_def, embedSupport_apply_notMem _ hi]
/-- The active support of `prelimDir x r j` is contained in `activeSupport x ∪ {j}`. -/
theorem activeSupport_prelimDir_subset (x r : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    activeSupport (prelimDir x r j) ⊆ activeSupport x ∪ {j} := activeSupport_embedSupport_subset _ _
/-- The $\ell_0$ cardinality of `prelimDir x r j` is at most `l0Norm x + 1`. -/
theorem l0Norm_prelimDir_le (x r : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    EuclideanSpace.l0Norm (prelimDir x r j) ≤ EuclideanSpace.l0Norm x + 1 :=
  (l0Norm_embedSupport_le _ _).trans <| by simpa using Finset.card_union_le (activeSupport x) {j}

/-- Reduced subspace objective $\phi(\alpha) = f(x + U\alpha)$ over an orthonormal basis `U`. -/
@[expose, nolint defsWithUnderscore]
def reducedObj (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (α : EuclideanSpace ℝ (Fin m)) : ℝ := f (x + U α)
/-- Definitional unfolding of `reducedObj`. -/
theorem reducedObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (α : EuclideanSpace ℝ (Fin m)) : reducedObj f x U α = f (x + U α) := rfl
/-- Evaluation of `reducedObj`. -/
@[simp, grind =]
theorem reducedObj_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (α : EuclideanSpace ℝ (Fin m)) : reducedObj f x U α = f (x + U α) := rfl

/-- Exact reduced Fréchet derivative $\nabla\phi(\alpha) = U^\top g(x + U\alpha)$. -/
theorem hasFDerivAt_reducedObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {α : EuclideanSpace ℝ (Fin m)} (hf : HasFDerivAt f (innerSL ℝ (g (x + U α))) (x + U α)) :
    HasFDerivAt (reducedObj f x U)
      (innerSL ℝ (U.toContinuousLinearMap.adjoint (g (x + U α)))) α := by
  have hline : HasFDerivAt (fun β ↦ x + U β) U.toContinuousLinearMap α := by
    simpa using U.toContinuousLinearMap.hasFDerivAt.const_add x
  have heq : (innerSL ℝ (g (x + U α))).comp U.toContinuousLinearMap =
      innerSL ℝ (U.toContinuousLinearMap.adjoint (g (x + U α))) := by
    ext h; simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply]
    exact (ContinuousLinearMap.adjoint_inner_left U.toContinuousLinearMap h (g (x + U α))).symm
  exact heq ▸ hf.comp α hline

/-- Exact reduced gradient $\nabla\phi(\alpha) = U^\top g(x + U\alpha)$ in `HasGradientAt` form. -/
theorem hasGradientAt_reducedObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {α : EuclideanSpace ℝ (Fin m)} (hf : HasFDerivAt f (innerSL ℝ (g (x + U α))) (x + U α)) :
    HasGradientAt (reducedObj f x U) (U.toContinuousLinearMap.adjoint (g (x + U α))) α := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]; exact hasFDerivAt_reducedObj U hf

/-- Projected subspace candidate predicate. -/
@[expose, nolint defsWithUnderscore]
def IsProjectedSubspaceCandidate (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (αStar : EuclideanSpace ℝ (Fin m)) (xPlus : EuclideanSpace ℝ (Fin n)) : Prop :=
  xPlus ∈ NormedSpace.metricProjSet (C ∩ sparseSet n s) (x + U αStar)
/-- Definitional unfolding of `IsProjectedSubspaceCandidate`. -/
theorem isProjectedSubspaceCandidate_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (αStar : EuclideanSpace ℝ (Fin m)) (xPlus : EuclideanSpace ℝ (Fin n)) :
    IsProjectedSubspaceCandidate C s x U αStar xPlus =
      (xPlus ∈ NormedSpace.metricProjSet (C ∩ sparseSet n s) (x + U αStar)) := rfl
/-- Simplification characterization for `IsProjectedSubspaceCandidate`. -/
@[simp, grind =]
theorem isProjectedSubspaceCandidate_iff {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {αStar : EuclideanSpace ℝ (Fin m)} {xPlus : EuclideanSpace ℝ (Fin n)} :
    IsProjectedSubspaceCandidate C s x U αStar xPlus ↔
      xPlus ∈ NormedSpace.metricProjSet (C ∩ sparseSet n s) (x + U αStar) := Iff.rfl
/-- Every projected subspace candidate lies in `C ∩ sparseSet n s`. -/
theorem IsProjectedSubspaceCandidate.mem_feasible {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {αStar : EuclideanSpace ℝ (Fin m)} {xPlus : EuclideanSpace ℝ (Fin n)}
    (hx : IsProjectedSubspaceCandidate C s x U αStar xPlus) : xPlus ∈ C ∩ sparseSet n s :=
  NormedSpace.metricProjSet_subset (C ∩ sparseSet n s) (x + U αStar) hx

end ReservoirSubspaces

/-! ### 2. Simple-CW swap candidates and ZCW warm start -/

section SimpleCWAndWarmStart

variable {n : ℕ}

/-- Simple-CW $+$-swap candidate $x_+^{q \to j} = x - x_q e_q + x_q e_j$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simpleCWPlus (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  x - x q • EuclideanSpace.single q 1 + x q • EuclideanSpace.single j 1
/-- Definitional unfolding of `simpleCWPlus`. -/
theorem simpleCWPlus_def (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    simpleCWPlus x q j =
      x - x q • EuclideanSpace.single q 1 + x q • EuclideanSpace.single j 1 := rfl
/-- Coordinate evaluation of `simpleCWPlus x q j`. -/
@[simp, grind =]
theorem simpleCWPlus_apply (x : EuclideanSpace ℝ (Fin n)) (q j i : Fin n) :
    simpleCWPlus x q j i = x i - (if i = q then x q else 0) + (if i = j then x q else 0) := by
  simp [simpleCWPlus_def, PiLp.single_apply]

/-- Simple-CW $-$-swap candidate $x_-^{q \to j} = x - x_q e_q - x_q e_j$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simpleCWMinus (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  x - x q • EuclideanSpace.single q 1 - x q • EuclideanSpace.single j 1
/-- Definitional unfolding of `simpleCWMinus`. -/
theorem simpleCWMinus_def (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    simpleCWMinus x q j =
      x - x q • EuclideanSpace.single q 1 - x q • EuclideanSpace.single j 1 := rfl
/-- Coordinate evaluation of `simpleCWMinus x q j`. -/
@[simp, grind =]
theorem simpleCWMinus_apply (x : EuclideanSpace ℝ (Fin n)) (q j i : Fin n) :
    simpleCWMinus x q j i = x i - (if i = q then x q else 0) - (if i = j then x q else 0) := by
  simp [simpleCWMinus_def, PiLp.single_apply]

/-- Simple-CW candidate set $\mathcal{S}_{\mathrm{CW}}(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simpleCWCandidates (kind : SymmetryKind) (x : EuclideanSpace ℝ (Fin n))
    (q j : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  match kind with
  | .type2 => {simpleCWPlus x q j, simpleCWMinus x q j}
  | .nonnegType1 => {simpleCWPlus x q j}
/-- Definitional unfolding of `simpleCWCandidates`. -/
theorem simpleCWCandidates_def (kind : SymmetryKind) (x : EuclideanSpace ℝ (Fin n))
    (q j : Fin n) :
    simpleCWCandidates kind x q j =
      match kind with
      | .type2 => {simpleCWPlus x q j, simpleCWMinus x q j}
      | .nonnegType1 => {simpleCWPlus x q j} := rfl
/-- Membership characterization for `simpleCWCandidates` in the nonnegative type-1 case. -/
@[simp, grind =]
theorem mem_simpleCWCandidates_nonnegType1_iff {x y : EuclideanSpace ℝ (Fin n)} {q j : Fin n} :
    y ∈ simpleCWCandidates .nonnegType1 x q j ↔ y = simpleCWPlus x q j := Iff.rfl
/-- Membership characterization for `simpleCWCandidates` in the type-2 case. -/
@[simp, grind =]
theorem mem_simpleCWCandidates_type2_iff {x y : EuclideanSpace ℝ (Fin n)} {q j : Fin n} :
    y ∈ simpleCWCandidates .type2 x q j ↔
      y = simpleCWPlus x q j ∨ y = simpleCWMinus x q j := Iff.rfl
/-- `simpleCWPlus x q j` always belongs to `simpleCWCandidates kind x q j`. -/
theorem simpleCWPlus_mem_simpleCWCandidates (kind : SymmetryKind)
    (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    simpleCWPlus x q j ∈ simpleCWCandidates kind x q j := by cases kind <;> simp
/-- `simpleCWCandidates kind x q j` is always nonempty. -/
theorem simpleCWCandidates_nonempty (kind : SymmetryKind) (x : EuclideanSpace ℝ (Fin n))
    (q j : Fin n) : (simpleCWCandidates kind x q j).Nonempty :=
  ⟨simpleCWPlus x q j, simpleCWPlus_mem_simpleCWCandidates kind x q j⟩
/-- `simpleCWCandidates kind x q j` is always finite. -/
theorem simpleCWCandidates_finite (kind : SymmetryKind) (x : EuclideanSpace ℝ (Fin n))
    (q j : Fin n) : (simpleCWCandidates kind x q j).Finite := by
  cases kind <;> simp [simpleCWCandidates]

/-- When `q ∈ activeSupport x` and `j ∈ inactiveSupport x`, `simpleCWPlus x q j` equals
`permVec (Equiv.swap q j) x`. -/
theorem simpleCWPlus_eq_permVec {x : EuclideanSpace ℝ (Fin n)} {q j : Fin n}
    (hq : q ∈ activeSupport x) (hj : j ∈ inactiveSupport x) :
    simpleCWPlus x q j = permVec (Equiv.swap q j) x := by
  have hxj : x j = 0 := mem_inactiveSupport_iff.mp hj
  have hqj : q ≠ j := fun h ↦ mem_activeSupport_iff.mp hq (h ▸ hxj)
  ext i; rw [simpleCWPlus_apply, permVec_apply]
  rcases eq_or_ne i q with rfl | hiq <;> rcases eq_or_ne i j with rfl | hij <;>
    simp [Equiv.swap_apply_of_ne_of_ne, *]

/-- When `q ∈ activeSupport x` and `j ∈ inactiveSupport x`, `simpleCWMinus x q j` equals a sign
flip at `j` applied to `permVec (Equiv.swap q j) x`. -/
theorem simpleCWMinus_eq_signFlip_permVec {x : EuclideanSpace ℝ (Fin n)} {q j : Fin n}
    (hq : q ∈ activeSupport x) (hj : j ∈ inactiveSupport x) :
    simpleCWMinus x q j =
      BoxProjection.signFlip (Function.update (fun _ : Fin n ↦ (1 : ℝ)) j (-1))
        (permVec (Equiv.swap q j) x) := by
  have hxj : x j = 0 := mem_inactiveSupport_iff.mp hj
  have hqj : q ≠ j := fun h ↦ mem_activeSupport_iff.mp hq (h ▸ hxj)
  ext i; rw [simpleCWMinus_apply, BoxProjection.signFlip_apply, permVec_apply]
  rcases eq_or_ne i q with rfl | hiq <;> rcases eq_or_ne i j with rfl | hij <;>
    simp [Equiv.swap_apply_of_ne_of_ne, *]

private lemma activeSupport_swap_eq {x : EuclideanSpace ℝ (Fin n)} {q j : Fin n}
    (hq : q ∈ activeSupport x) (hj : j ∈ inactiveSupport x) :
    activeSupport (permVec (Equiv.swap q j) x) = (activeSupport x ∪ {j}) \ {q} := by
  have hqj : q ≠ j := fun h ↦ mem_activeSupport_iff.mp hq (h ▸ mem_inactiveSupport_iff.mp hj)
  have hj_not : j ∉ activeSupport x :=
    Finset.disjoint_right.mp (disjoint_activeSupport_inactiveSupport x) hj
  ext i
  rw [mem_activeSupport_permVec_iff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_singleton]
  by_cases hiq : i = q
  · subst hiq; simp [hqj, hj_not]
  · by_cases hij : i = j
    · subst hij; simp [Ne.symm hqj, hq]
    · simp [hiq, hij, Equiv.swap_apply_of_ne_of_ne hiq hij]

/-- **Symmetry feasibility of simple-CW candidates**: under `IsSymmetricConstraint kind C`,
`x ∈ C ∩ sparseSet n s`, `q ∈ activeSupport x`, `j ∈ inactiveSupport x`, every
`y ∈ simpleCWCandidates kind x q j` lies in `C ∩ sparseSet n s` with support
`(activeSupport x ∪ {j}) \ {q}` and `l0Norm y = l0Norm x`. -/
theorem simpleCWCandidates_subset_feasible {s : ℕ} {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSymmetricConstraint kind C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C ∩ sparseSet n s)
    {q j : Fin n} (hq : q ∈ activeSupport x) (hj : j ∈ inactiveSupport x) :
    ∀ y ∈ simpleCWCandidates kind x q j, y ∈ C ∩ sparseSet n s ∧
      activeSupport y = (activeSupport x ∪ {j}) \ {q} ∧
      EuclideanSpace.l0Norm y = EuclideanSpace.l0Norm x := by
  have hswapC : permVec (Equiv.swap q j) x ∈ C := hC.isType1Symmetric x (Equiv.swap q j) hx.1
  have hplus_supp : activeSupport (simpleCWPlus x q j) = (activeSupport x ∪ {j}) \ {q} := by
    rw [simpleCWPlus_eq_permVec hq hj, activeSupport_swap_eq hq hj]
  have hplus_l0 : EuclideanSpace.l0Norm (simpleCWPlus x q j) = EuclideanSpace.l0Norm x := by
    rw [simpleCWPlus_eq_permVec hq hj, l0Norm_permVec]
  have hplus_mem : simpleCWPlus x q j ∈ C ∩ sparseSet n s :=
    ⟨simpleCWPlus_eq_permVec hq hj ▸ hswapC,
      mem_sparseSet_iff.mpr (hplus_l0 ▸ mem_sparseSet_iff.mp hx.2)⟩
  intro y hy
  cases hkind : kind with
  | nonnegType1 =>
    rw [hkind, mem_simpleCWCandidates_nonnegType1_iff] at hy; subst hy
    exact ⟨hplus_mem, hplus_supp, hplus_l0⟩
  | type2 =>
    rw [hkind, mem_simpleCWCandidates_type2_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨hplus_mem, hplus_supp, hplus_l0⟩
    · have hminusC : simpleCWMinus x q j ∈ C := by
        rw [simpleCWMinus_eq_signFlip_permVec hq hj]
        refine hC.signFlip_mem hkind (fun i ↦ by by_cases hij : i = j <;> simp [hij]) hswapC
      have hminus_supp : activeSupport (simpleCWMinus x q j) = (activeSupport x ∪ {j}) \ {q} := by
        rw [← activeSupport_swap_eq hq hj]
        ext i; rw [mem_activeSupport_iff, mem_activeSupport_iff,
          simpleCWMinus_eq_signFlip_permVec hq hj, BoxProjection.signFlip_apply]
        by_cases hij : i = j <;> simp [hij]
      have hminus_l0 : EuclideanSpace.l0Norm (simpleCWMinus x q j) = EuclideanSpace.l0Norm x := by
        rw [← card_activeSupport_eq_l0Norm, hminus_supp, ← activeSupport_swap_eq hq hj,
          card_activeSupport_eq_l0Norm, l0Norm_permVec]
      exact ⟨⟨hminusC, mem_sparseSet_iff.mpr (hminus_l0 ▸ mem_sparseSet_iff.mp hx.2)⟩,
        hminus_supp, hminus_l0⟩

/-- ZCW restricted subproblem warm start $\tilde{x}^k$ transferring `x q` onto coordinate `j`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def zcwWarmStart (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    EuclideanSpace ℝ (Fin n) := simpleCWPlus x q j
/-- Definitional unfolding of `zcwWarmStart`. -/
theorem zcwWarmStart_def (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    zcwWarmStart x q j = simpleCWPlus x q j := rfl
/-- At the incoming coordinate `j`, `zcwWarmStart x q j` takes value `x q`. -/
@[simp, grind =]
theorem zcwWarmStart_apply_enter {x : EuclideanSpace ℝ (Fin n)} {q j : Fin n}
    (hq : q ∈ activeSupport x) (hj : j ∈ inactiveSupport x) :
    zcwWarmStart x q j j = x q := by
  have hqj : q ≠ j := fun h ↦ mem_activeSupport_iff.mp hq (h ▸ mem_inactiveSupport_iff.mp hj)
  simp [zcwWarmStart_def, hqj.symm, mem_inactiveSupport_iff.mp hj]
/-- At the departing coordinate `q`, `zcwWarmStart x q j` vanishes. -/
@[simp, grind =]
theorem zcwWarmStart_apply_leave {x : EuclideanSpace ℝ (Fin n)} {q j : Fin n}
    (hq : q ∈ activeSupport x) (hj : j ∈ inactiveSupport x) :
    zcwWarmStart x q j q = 0 := by
  have hqj : q ≠ j := fun h ↦ mem_activeSupport_iff.mp hq (h ▸ mem_inactiveSupport_iff.mp hj)
  simp [zcwWarmStart_def, hqj]
/-- Under `IsSymmetricConstraint kind C`, `x ∈ C`, `q ∈ activeSupport x`, `j ∈ inactiveSupport x`,
and `(activeSupport x \ {q}) ∪ {j} ⊆ T`, `zcwWarmStart x q j ∈ liftedFixedSupport C T`. -/
theorem zcwWarmStart_mem_liftedFixedSupport {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSymmetricConstraint kind C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) {q j : Fin n} (hq : q ∈ activeSupport x)
    (hj : j ∈ inactiveSupport x) {T : Finset (Fin n)} (hT : (activeSupport x \ {q}) ∪ {j} ⊆ T) :
    zcwWarmStart x q j ∈ liftedFixedSupport C T := by
  have hqj : q ≠ j := fun h ↦ mem_activeSupport_iff.mp hq (h ▸ mem_inactiveSupport_iff.mp hj)
  have hsupp_eq : activeSupport (zcwWarmStart x q j) = (activeSupport x \ {q}) ∪ {j} := by
    rw [zcwWarmStart_def, simpleCWPlus_eq_permVec hq hj, activeSupport_swap_eq hq hj]
    ext i; by_cases hiq : i = q <;> by_cases hij : i = j <;> simp [hiq, hij, hqj, hqj.symm]
  exact mem_liftedFixedSupport_iff.mpr ⟨by
    rw [zcwWarmStart_def, simpleCWPlus_eq_permVec hq hj]; exact hC.isType1Symmetric x _ hx,
    hsupp_eq ▸ hT⟩

/-- Minimum objective value $f_i^k = \inf_{t \in \mathbb{R}} f(x + t e_i)$ attainable along
coordinate `i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def activeCoordMinVal (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  sInf (Set.range fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1))
/-- Definitional unfolding of `activeCoordMinVal`. -/
theorem activeCoordMinVal_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    activeCoordMinVal f x i =
      sInf (Set.range fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) := rfl
/-- When the coordinate slice `t ↦ f (x + t • e_i)` is bounded below, `activeCoordMinVal f x i`
minorizes every slice value `f (x + t • e_i)`. -/
theorem activeCoordMinVal_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hbdd : BddBelow (Set.range fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)))
    (t : ℝ) : activeCoordMinVal f x i ≤ f (x + t • EuclideanSpace.single i 1) :=
  csInf_le hbdd ⟨t, rfl⟩
/-- When the coordinate slice is bounded below, `activeCoordMinVal f x i ≤ f x`. -/
theorem activeCoordMinVal_le_self {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hbdd : BddBelow (Set.range fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1))) :
    activeCoordMinVal f x i ≤ f x := by
  simpa using activeCoordMinVal_le hbdd 0

/-- Active-coordinate refinement index predicate: `i₁`
minimizes `activeCoordMinVal f x i` over `i ∈ activeSupport x`. -/
@[expose, nolint defsWithUnderscore]
def IsActiveCoordRefinementIndex (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i₁ : Fin n) : Prop :=
  i₁ ∈ activeSupport x ∧
    ∀ i ∈ activeSupport x, activeCoordMinVal f x i₁ ≤ activeCoordMinVal f x i
/-- Definitional unfolding of `IsActiveCoordRefinementIndex`. -/
theorem isActiveCoordRefinementIndex_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i₁ : Fin n) :
    IsActiveCoordRefinementIndex f x i₁ = (i₁ ∈ activeSupport x ∧
      ∀ i ∈ activeSupport x, activeCoordMinVal f x i₁ ≤ activeCoordMinVal f x i) := rfl
/-- Characterization of `IsActiveCoordRefinementIndex`. -/
@[simp, grind =]
theorem isActiveCoordRefinementIndex_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i₁ : Fin n} :
    IsActiveCoordRefinementIndex f x i₁ ↔ i₁ ∈ activeSupport x ∧
      ∀ i ∈ activeSupport x, activeCoordMinVal f x i₁ ≤ activeCoordMinVal f x i := Iff.rfl
/-- Whenever `activeSupport x` is nonempty, an active-coordinate refinement index exists. -/
theorem exists_isActiveCoordRefinementIndex (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hne : (activeSupport x).Nonempty) :
    ∃ i₁, IsActiveCoordRefinementIndex f x i₁ :=
  (activeSupport x).exists_min_image (fun i ↦ activeCoordMinVal f x i) hne

/-- Optimal active-coordinate refinement value
$D_1^k = \min_{i \in I_1(x)} f_i^k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def activeCoordBestVal (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun i ↦ activeCoordMinVal f x i) '' (activeSupport x : Set (Fin n)))
/-- Definitional unfolding of `activeCoordBestVal`. -/
theorem activeCoordBestVal_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    activeCoordBestVal f x =
      sInf ((fun i ↦ activeCoordMinVal f x i) '' (activeSupport x : Set (Fin n))) := rfl
/-- Any active-coordinate refinement index achieves `activeCoordBestVal f x`. -/
theorem activeCoordBestVal_eq_of_isActiveCoordRefinementIndex
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {i₁ : Fin n}
    (hi₁ : IsActiveCoordRefinementIndex f x i₁) :
    activeCoordBestVal f x = activeCoordMinVal f x i₁ := by
  rw [activeCoordBestVal_def]
  refine le_antisymm
    (csInf_le ((activeSupport x).finite_toSet.image _).bddBelow ⟨i₁, hi₁.1, rfl⟩)
    (le_csInf ⟨activeCoordMinVal f x i₁, i₁, hi₁.1, rfl⟩ ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact hi₁.2 i hi

/-- Simple-CW swap value $D_2^k = \min \{f(y) : y \in \mathcal{S}_{\mathrm{CW}}(x)\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simpleCWBestVal (kind : SymmetryKind) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) : ℝ :=
  sInf (f '' simpleCWCandidates kind x q j)
/-- Definitional unfolding of `simpleCWBestVal`. -/
theorem simpleCWBestVal_def (kind : SymmetryKind) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    simpleCWBestVal kind f x q j = sInf (f '' simpleCWCandidates kind x q j) := rfl
/-- For nonnegative type-1 constraints, `simpleCWBestVal` equals `f (simpleCWPlus x q j)`. -/
@[simp, grind =]
theorem simpleCWBestVal_nonnegType1 (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    simpleCWBestVal .nonnegType1 f x q j = f (simpleCWPlus x q j) := by
  rw [simpleCWBestVal_def, simpleCWCandidates_def, Set.image_singleton, csInf_singleton]
/-- For type-2 constraints, `simpleCWBestVal` equals the minimum of `+`-swap and `-`-swap
values. -/
@[simp, grind =]
theorem simpleCWBestVal_type2 (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) :
    simpleCWBestVal .type2 f x q j =
      min (f (simpleCWPlus x q j)) (f (simpleCWMinus x q j)) := by
  rw [simpleCWBestVal_def, simpleCWCandidates_def, Set.image_insert_eq, Set.image_singleton]
  refine le_antisymm (le_min ?_ ?_) (le_csInf ?_ ?_)
  · exact csInf_le ((Set.Finite.insert _ (Set.finite_singleton _)).bddBelow) (Or.inl rfl)
  · exact csInf_le ((Set.Finite.insert _ (Set.finite_singleton _)).bddBelow) (Or.inr rfl)
  · exact ⟨_, Or.inl rfl⟩
  · rintro _ (rfl | rfl)
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Optimal 1D active-coordinate stepsize predicate:
`t₁` minimizes `t ↦ f (x + t • e_i)`. -/
@[expose, nolint defsWithUnderscore]
def IsActiveCoordStepsize (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t₁ : ℝ) : Prop :=
  ∀ t : ℝ, f (x + t₁ • EuclideanSpace.single i 1) ≤ f (x + t • EuclideanSpace.single i 1)
/-- Definitional unfolding of `IsActiveCoordStepsize`. -/
theorem isActiveCoordStepsize_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t₁ : ℝ) :
    IsActiveCoordStepsize f x i t₁ =
      (∀ t : ℝ, f (x + t₁ • EuclideanSpace.single i 1) ≤ f (x + t • EuclideanSpace.single i 1)) :=
  rfl
/-- Characterization of `IsActiveCoordStepsize`. -/
theorem isActiveCoordStepsize_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} {t₁ : ℝ} :
    IsActiveCoordStepsize f x i t₁ ↔
      ∀ t : ℝ, f (x + t₁ • EuclideanSpace.single i 1) ≤ f (x + t • EuclideanSpace.single i 1) :=
  Iff.rfl
/-- Any minimizing stepsize `t₁` achieves `activeCoordMinVal f x i`. -/
theorem activeCoordMinVal_eq_of_isActiveCoordStepsize {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} {t₁ : ℝ}
    (ht₁ : IsActiveCoordStepsize f x i t₁) :
    activeCoordMinVal f x i = f (x + t₁ • EuclideanSpace.single i 1) := by
  rw [activeCoordMinVal_def]
  refine le_antisymm (csInf_le ⟨f (x + t₁ • EuclideanSpace.single i 1),
      fun _ ⟨t, ht⟩ ↦ ht ▸ ht₁ t⟩ ⟨t₁, rfl⟩)
    (le_csInf ⟨_, t₁, rfl⟩ fun _ ⟨t, ht⟩ ↦ ht ▸ ht₁ t)

/-- Step **S1c** active-coordinate vs. simple-CW update relation
(Eqs. (17)–(19)): when
`activeCoordBestVal f x < simpleCWBestVal kind f x q j`, `xNext` takes a minimizing 1D step along
an optimal active coordinate `i₁`; otherwise `xNext` minimizes `f` over
`simpleCWCandidates kind x q j`. -/
@[expose, nolint defsWithUnderscore]
def IsActiveCoordOrSimpleCWStep (kind : SymmetryKind) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) (xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  (activeCoordBestVal f x < simpleCWBestVal kind f x q j →
    ∃ i₁ t₁, IsActiveCoordRefinementIndex f x i₁ ∧ IsActiveCoordStepsize f x i₁ t₁ ∧
      xNext = x + t₁ • EuclideanSpace.single i₁ 1) ∧
  (simpleCWBestVal kind f x q j ≤ activeCoordBestVal f x →
    xNext ∈ simpleCWCandidates kind x q j ∧ ∀ y ∈ simpleCWCandidates kind x q j, f xNext ≤ f y)
/-- Definitional unfolding of `IsActiveCoordOrSimpleCWStep`. -/
theorem isActiveCoordOrSimpleCWStep_def (kind : SymmetryKind) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q j : Fin n) (xNext : EuclideanSpace ℝ (Fin n)) :
    IsActiveCoordOrSimpleCWStep kind f x q j xNext =
      ((activeCoordBestVal f x < simpleCWBestVal kind f x q j →
        ∃ i₁ t₁, IsActiveCoordRefinementIndex f x i₁ ∧ IsActiveCoordStepsize f x i₁ t₁ ∧
          xNext = x + t₁ • EuclideanSpace.single i₁ 1) ∧
      (simpleCWBestVal kind f x q j ≤ activeCoordBestVal f x →
        xNext ∈ simpleCWCandidates kind x q j ∧
          ∀ y ∈ simpleCWCandidates kind x q j, f xNext ≤ f y)) := rfl
/-- Under `IsActiveCoordOrSimpleCWStep`, `f xNext = min D₁ D₂`. -/
theorem f_eq_min_of_isActiveCoordOrSimpleCWStep {kind : SymmetryKind}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {q j : Fin n}
    {xNext : EuclideanSpace ℝ (Fin n)}
    (hstep : IsActiveCoordOrSimpleCWStep kind f x q j xNext) :
    f xNext = min (activeCoordBestVal f x) (simpleCWBestVal kind f x q j) := by
  rcases lt_or_ge (activeCoordBestVal f x) (simpleCWBestVal kind f x q j) with hlt | hge
  · obtain ⟨i₁, t₁, hi₁, ht₁, rfl⟩ := hstep.1 hlt
    rw [← activeCoordMinVal_eq_of_isActiveCoordStepsize ht₁,
      ← activeCoordBestVal_eq_of_isActiveCoordRefinementIndex hi₁, min_eq_left hlt.le]
  · obtain ⟨hxNext_mem, hxNext_min⟩ := hstep.2 hge
    have heq : f xNext = simpleCWBestVal kind f x q j := by
      rw [simpleCWBestVal_def]
      refine le_antisymm (le_csInf ⟨f xNext, xNext, hxNext_mem, rfl⟩ ?_) (csInf_le
        ((simpleCWCandidates_finite kind x q j).image f).bddBelow ⟨xNext, hxNext_mem, rfl⟩)
      rintro _ ⟨y, hy, rfl⟩; exact hxNext_min y hy
    rw [heq, min_eq_right hge]

end SimpleCWAndWarmStart

/-! ### 3. Sublevel compactness, candidate acceptance, descent, and PG basic feasibility -/

section AssumptionsAndDescent

variable {n : ℕ}

/-- Feasible initial sublevel set $\mathcal L(x^0) = \{x \in C \cap C_s : f(x) \le f(x^0)\}$. -/
@[expose, nolint defsWithUnderscore]
def feasibleSublevel (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := {x ∈ C ∩ sparseSet n s | f x ≤ f x0}
/-- Definitional unfolding of `feasibleSublevel`. -/
theorem feasibleSublevel_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    feasibleSublevel C s f x0 = {x ∈ C ∩ sparseSet n s | f x ≤ f x0} := rfl
/-- Membership characterization for `feasibleSublevel`. -/
@[simp, grind =]
theorem mem_feasibleSublevel_iff {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSublevel C s f x0 ↔ x ∈ C ∩ sparseSet n s ∧ f x ≤ f x0 := Iff.rfl
/-- A feasible initial point `x0 ∈ C ∩ sparseSet n s` belongs to `feasibleSublevel C s f x0`. -/
theorem self_mem_feasibleSublevel {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ C ∩ sparseSet n s) : x0 ∈ feasibleSublevel C s f x0 := ⟨hx0, le_rfl⟩
/-- `feasibleSublevel C s f x0` is contained in `Optimization.sublevelSet f x0`. -/
theorem feasibleSublevel_subset_sublevelSet (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    feasibleSublevel C s f x0 ⊆ Optimization.sublevelSet f x0 := fun _ hx ↦ hx.2
/-- When `C` is closed and `f` is continuous, `feasibleSublevel C s f x0` is closed. -/
theorem isClosed_feasibleSublevel {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (s : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (x0 : EuclideanSpace ℝ (Fin n)) :
    IsClosed (feasibleSublevel C s f x0) :=
  (hC.inter (isClosed_sparseSet n s)).inter (isClosed_le hf continuous_const)
/-- Compactness of a bounded `feasibleSublevel C s f x0`. -/
theorem isCompact_feasibleSublevel {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (s : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) {x0 : EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded (feasibleSublevel C s f x0)) :
    IsCompact (feasibleSublevel C s f x0) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleSublevel hC s hf x0) hbdd
/-- Lower-boundedness of `f` on a bounded `feasibleSublevel C s f x0`. -/
theorem bddBelow_feasibleSublevel {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (s : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) {x0 : EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded (feasibleSublevel C s f x0)) :
    BddBelow (f '' feasibleSublevel C s f x0) :=
  ((isCompact_feasibleSublevel hC s hf hbdd).image hf).bddBelow

/-- Differentiability of `f` with gradient `g` Lipschitz on bounded subsets of `C`. -/
@[expose, nolint defsWithUnderscore]
def LipschitzGradOnBounded (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ B ⊆ C, Bornology.IsBounded B → ∃ L ≥ 0, ∀ u ∈ B, ∀ v ∈ B, ‖g u - g v‖ ≤ L * ‖u - v‖
/-- Definitional unfolding of `LipschitzGradOnBounded`. -/
theorem lipschitzGradOnBounded_def (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    LipschitzGradOnBounded C f g = ((∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
      ∀ B ⊆ C, Bornology.IsBounded B → ∃ L ≥ 0, ∀ u ∈ B, ∀ v ∈ B, ‖g u - g v‖ ≤ L * ‖u - v‖) := rfl
/-- Characterization of `LipschitzGradOnBounded`. -/
theorem lipschitzGradOnBounded_iff {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    LipschitzGradOnBounded C f g ↔ (∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
      ∀ B ⊆ C, Bornology.IsBounded B → ∃ L ≥ 0, ∀ u ∈ B, ∀ v ∈ B, ‖g u - g v‖ ≤ L * ‖u - v‖ :=
  Iff.rfl
/-- Under `LipschitzGradOnBounded`, `f` has gradient `g x` everywhere. -/
theorem LipschitzGradOnBounded.hasGradientAt {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : LipschitzGradOnBounded C f g) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt f (g x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]; exact hlip.1 x
/-- Under `LipschitzGradOnBounded`, `f` is continuous everywhere. -/
theorem LipschitzGradOnBounded.continuous {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : LipschitzGradOnBounded C f g) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (hlip.1 x).continuousAt

/-- Minimum objective value $\min_{z \in \Omega^k} f(z)$ over a candidate set `Ωk`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def candMin (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ωk : Set (EuclideanSpace ℝ (Fin n))) : ℝ := sInf (f '' Ωk)
/-- Definitional unfolding of `candMin`. -/
theorem candMin_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (Ωk : Set (EuclideanSpace ℝ (Fin n))) :
    candMin f Ωk = sInf (f '' Ωk) := rfl
/-- On a finite candidate set `Ωk`, `candMin f Ωk ≤ f z` for every `z ∈ Ωk`. -/
theorem candMin_le (f : EuclideanSpace ℝ (Fin n) → ℝ) {Ωk : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : Ωk.Finite) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Ωk) : candMin f Ωk ≤ f z :=
  csInf_le (hfin.image f).bddBelow ⟨z, hz, rfl⟩
/-- Candidate optimality gap $\delta^k = f(x^k) - \min_{z \in \Omega^k} f(z)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def candGap (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (Ωk : Set (EuclideanSpace ℝ (Fin n))) : ℝ := f xk - candMin f Ωk
/-- Definitional unfolding of `candGap`. -/
theorem candGap_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (Ωk : Set (EuclideanSpace ℝ (Fin n))) : candGap f xk Ωk = f xk - candMin f Ωk := rfl
/-- When `xk ∈ Ωk` and `Ωk` is finite, `0 ≤ candGap f xk Ωk`. -/
theorem candGap_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) {xk : EuclideanSpace ℝ (Fin n)}
    {Ωk : Set (EuclideanSpace ℝ (Fin n))} (hfin : Ωk.Finite) (hx : xk ∈ Ωk) :
    0 ≤ candGap f xk Ωk := sub_nonneg.mpr (candMin_le f hfin hx)

/-- Safeguarded admissible candidate set $\widehat{\Omega}^k$. -/
@[expose, nolint defsWithUnderscore]
def safeguardAdmissible (s : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Ωk : Set (EuclideanSpace ℝ (Fin n))) (α δ_supp : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ Ωk | IsFullSupport s y ∧ (∀ i ∈ activeSupport y, α ≤ |y i|) ∧
    (activeSupport y = activeSupport xk ∨ f xk - f y ≥ δ_supp)}
/-- Definitional unfolding of `safeguardAdmissible`. -/
theorem safeguardAdmissible_def (s : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Ωk : Set (EuclideanSpace ℝ (Fin n))) (α δ_supp : ℝ) :
    safeguardAdmissible s f xk Ωk α δ_supp = {y ∈ Ωk | IsFullSupport s y ∧
      (∀ i ∈ activeSupport y, α ≤ |y i|) ∧
      (activeSupport y = activeSupport xk ∨ f xk - f y ≥ δ_supp)} := rfl
/-- Membership characterization for `safeguardAdmissible`. -/
@[simp, grind =]
theorem mem_safeguardAdmissible_iff {s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk y : EuclideanSpace ℝ (Fin n)} {Ωk : Set (EuclideanSpace ℝ (Fin n))} {α δ_supp : ℝ} :
    y ∈ safeguardAdmissible s f xk Ωk α δ_supp ↔ y ∈ Ωk ∧ IsFullSupport s y ∧
      (∀ i ∈ activeSupport y, α ≤ |y i|) ∧
      (activeSupport y = activeSupport xk ∨ f xk - f y ≥ δ_supp) := Iff.rfl

/-- An accepted candidate `xNext ∈ Ωk` with `f xNext ≤ candMin f Ωk + ξ` forces `0 ≤ ξ`. -/
theorem nonneg_inexactness_of_accept {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ωk : Set (EuclideanSpace ℝ (Fin n))} {xNext : EuclideanSpace ℝ (Fin n)} {ξ : ℝ}
    (hxNext : xNext ∈ Ωk) (hfin : Ωk.Finite) (hacc : f xNext ≤ candMin f Ωk + ξ) : 0 ≤ ξ := by
  have hmin := candMin_le f hfin hxNext; linarith
/-- Sufficient descent inequality (Eq. (34)): `candGap f xk Ωk - ξ ≤ f xk - f xNext`. -/
theorem sufficient_descent_of_accept {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk xNext : EuclideanSpace ℝ (Fin n)} {Ωk : Set (EuclideanSpace ℝ (Fin n))} {ξ : ℝ}
    (hacc : f xNext ≤ candMin f Ωk + ξ) : candGap f xk Ωk - ξ ≤ f xk - f xNext := by
  rw [candGap_def]; linarith

/-- Under relative subproblem inexactness (`ξ k ≤ η * candGap f (x k) (Ω k)` with
`η ∈ Ioo 0 1`), the objective sequence `k ↦ f (x k)` is automatically nonincreasing. -/
theorem antitone_obj_of_relError {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ξ : ℕ → ℝ}
    (hmem : ∀ k, x k ∈ Ω k) (hfin : ∀ k, (Ω k).Finite)
    (hacc : ∀ k, f (x (k + 1)) ≤ candMin f (Ω k) + ξ k)
    (hrel : ∃ η ∈ Ioo (0 : ℝ) 1, ∀ k, ξ k ≤ η * candGap f (x k) (Ω k)) :
    Antitone (fun k ↦ f (x k)) := by
  obtain ⟨η, ⟨_, hη_lt⟩, hξ_le⟩ := hrel
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hgap_nn := candGap_nonneg f (hfin k) (hmem k)
  have hdesc := sufficient_descent_of_accept (xk := x k) (hacc k)
  linarith [hξ_le k, mul_nonneg (show 0 ≤ 1 - η by linarith) hgap_nn]

/-- **Objective convergence and vanishing candidate gap** (auxiliary descent lemma under
bounded sublevel sets and inexact candidate descent). -/
theorem tendsto_obj_and_deltas_of_subproblemAccuracy {C : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ξ : ℕ → ℝ}
    (hC_closed : IsClosed C) (hf_cont : Continuous f)
    (hbdd : Bornology.IsBounded (feasibleSublevel C s f (x 0)))
    (hx_feas : ∀ k, x k ∈ C ∩ sparseSet n s) (hΩ_fin : ∀ k, (Ω k).Finite)
    (hx_mem : ∀ k, x k ∈ Ω k) (hx_next : ∀ k, x (k + 1) ∈ Ω k)
    (hacc : ∀ k, f (x (k + 1)) ≤ candMin f (Ω k) + ξ k)
    (hmono : ∀ k, f (x (k + 1)) ≤ f (x k))
    (hξ : Summable ξ ∨ ∃ η ∈ Ioo (0 : ℝ) 1, ∀ k, ξ k ≤ η * candGap f (x k) (Ω k)) :
    (∀ k, x k ∈ feasibleSublevel C s f (x 0)) ∧
      (∃ fLim, Tendsto (fun k ↦ f (x k)) atTop (𝓝 fLim)) ∧
      Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ candGap f (x k) (Ω k)) atTop (𝓝 0) ∧ Tendsto ξ atTop (𝓝 0) := by
  have hanti : Antitone (fun k ↦ f (x k)) := antitone_nat_of_succ_le hmono
  have hx_sub : ∀ k, x k ∈ feasibleSublevel C s f (x 0) := fun k ↦
    ⟨hx_feas k, hanti (Nat.zero_le k)⟩
  have hbdd_range : BddBelow (Set.range fun k ↦ f (x k)) :=
    (bddBelow_feasibleSublevel hC_closed s hf_cont hbdd).mono
      (Set.range_subset_iff.mpr fun k ↦ Set.mem_image_of_mem f (hx_sub k))
  have htend_f := tendsto_atTop_ciInf hanti hbdd_range
  have htend_Δ : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using
      htend_f.sub (htend_f.comp (tendsto_add_atTop_nat 1))
  have hξ_nn : ∀ k, 0 ≤ ξ k := fun k ↦ nonneg_inexactness_of_accept (hx_next k) (hΩ_fin k) (hacc k)
  have hgap_nn : ∀ k, 0 ≤ candGap f (x k) (Ω k) := fun k ↦ candGap_nonneg f (hΩ_fin k) (hx_mem k)
  have hdesc : ∀ k, candGap f (x k) (Ω k) - ξ k ≤ f (x k) - f (x (k + 1)) := fun k ↦
    sufficient_descent_of_accept (hacc k)
  refine ⟨hx_sub, ⟨_, htend_f⟩, htend_Δ, ?_⟩
  rcases hξ with hsum | ⟨η, ⟨_, hη_lt⟩, hrel⟩
  · have htend_ξ := hsum.tendsto_atTop_zero
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using htend_Δ.add htend_ξ)
      hgap_nn (fun k ↦ by linarith [hdesc k]), htend_ξ⟩
  · have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt
    have htend_gap := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using htend_Δ.div_const (1 - η)) hgap_nn
      fun k ↦ (le_div_iff₀ h1η_pos).mpr (by linarith [hdesc k, hrel k])
    exact ⟨htend_gap, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using tendsto_const_nhds.mul htend_gap) hξ_nn hrel⟩

/-- Along any subsequence `ℓ ↦ x (φ ℓ)` of `s`-sparse vectors converging to a full-support point
`xStar`, the active support eventually stabilizes to `activeSupport xStar`. -/
theorem eventually_activeSupport_eq_of_isFullSupport_tendsto {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_sparse : ∀ k, x k ∈ sparseSet n s) (hfull : IsFullSupport s xStar)
    (htend : Tendsto (fun ℓ ↦ x (φ ℓ)) atTop (𝓝 xStar)) :
    ∀ᶠ ℓ in atTop, activeSupport (x (φ ℓ)) = activeSupport xStar := by
  have hT_sub : ∀ᶠ ℓ in atTop, ∀ i : Fin n, i ∈ activeSupport xStar →
      i ∈ activeSupport (x (φ ℓ)) := by
    rw [Filter.eventually_all]; intro i
    by_cases hi : i ∈ activeSupport xStar
    · have hcoord := ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt.tendsto).comp
        htend
      filter_upwards [hcoord.eventually_ne (mem_activeSupport_iff.mp hi)] with ℓ hℓ _
      exact mem_activeSupport_iff.mpr hℓ
    · exact Eventually.of_forall fun _ h ↦ absurd h hi
  filter_upwards [hT_sub] with ℓ hsub
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_activeSupport_eq_l0Norm, card_activeSupport_eq_l0Norm, isFullSupport_iff.mp hfull]
  exact mem_sparseSet_iff.mp (hx_sparse (φ ℓ))

/-- **Projected-gradient basic-feasibility cluster bridge**: if `x (φ ℓ) → xStar` with
`IsFullSupport s xStar`, `candGap f (x (φ ℓ)) (Ω (φ ℓ)) → 0`, `g` is `L_lip`-Lipschitz with
`L_lip < 2 * L` on a convex set `B` eventually containing `x (φ ℓ)` and the restricted
projected-gradient trial point with step `1 / L`, and that trial point lies in `Ω (φ ℓ)`, then
`IsBasicFeasible C s g xStar`. -/
theorem isBasicFeasible_of_pg_candidate_cluster {C B : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {φ : ℕ → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L L_lip : ℝ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hB_conv : Convex ℝ B)
    (hgrad : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hg_cont : ContinuousAt g xStar)
    (hx_feas : ∀ k, x k ∈ C ∩ sparseSet n s) (hfull : IsFullSupport s xStar)
    (htend_x : Tendsto (fun ℓ ↦ x (φ ℓ)) atTop (𝓝 xStar))
    (hΩ_fin : ∀ᶠ ℓ in atTop, (Ω (φ ℓ)).Finite)
    (hgap : Tendsto (fun ℓ ↦ candGap f (x (φ ℓ)) (Ω (φ ℓ))) atTop (𝓝 0))
    (hL : 0 < L) (hL_lip : L_lip < 2 * L) (hlip : ∀ u ∈ B, ∀ v ∈ B, ‖g u - g v‖ ≤ L_lip * ‖u - v‖)
    (hx_B : ∀ᶠ ℓ in atTop, x (φ ℓ) ∈ B)
    (htrial_B : ∀ᶠ ℓ in atTop, embedSupport (activeSupport (x (φ ℓ)))
      (Optimization.metricProj (restrictedSet C (activeSupport (x (φ ℓ))))
        (restrictSupport (activeSupport (x (φ ℓ))) (x (φ ℓ)) -
          (1 / L) • restrictSupport (activeSupport (x (φ ℓ))) (g (x (φ ℓ))))) ∈ B)
    (htrial_Ω : ∀ᶠ ℓ in atTop, embedSupport (activeSupport (x (φ ℓ)))
      (Optimization.metricProj (restrictedSet C (activeSupport (x (φ ℓ))))
        (restrictSupport (activeSupport (x (φ ℓ))) (x (φ ℓ)) -
          (1 / L) • restrictSupport (activeSupport (x (φ ℓ))) (g (x (φ ℓ))))) ∈ Ω (φ ℓ)) :
    IsBasicFeasible C s g xStar := by
  have hxStar_feas : xStar ∈ C ∩ sparseSet n s :=
    (hC_closed.inter (isClosed_sparseSet n s)).mem_of_tendsto htend_x
      (Eventually.of_forall fun ℓ ↦ hx_feas (φ ℓ))
  set T : Finset (Fin n) := activeSupport xStar
  let projStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ T := fun z ↦
    Optimization.metricProj (restrictedSet C T)
      (restrictSupport T z - (1 / L) • restrictSupport T (g z))
  have hgrad_eq : ∀ z, ∇ f z = g z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (by rw [toDual_eq_innerSL]; exact hgrad z)).gradient
  have hev_supp := eventually_activeSupport_eq_of_isFullSupport_tendsto
    (fun k ↦ (hx_feas k).2) hfull htend_x
  have hbound : ∀ᶠ ℓ in atTop,
      (L - L_lip / 2) * ‖projStep (x (φ ℓ)) - restrictSupport T (x (φ ℓ))‖ ^ 2 ≤
        candGap f (x (φ ℓ)) (Ω (φ ℓ)) := by
    filter_upwards [hev_supp, hΩ_fin, hx_B, htrial_B, htrial_Ω] with
      ℓ hsupp hfin hB_x hB_tr hΩ_tr
    have hB_trT : embedSupport T (projStep (x (φ ℓ))) ∈ B := by
      dsimp only [projStep]; revert hB_tr; rw [hsupp]; exact id
    have hΩ_trT : embedSupport T (projStep (x (φ ℓ))) ∈ Ω (φ ℓ) := by
      dsimp only [projStep]; revert hΩ_tr; rw [hsupp]; exact id
    set w := restrictSupport T (x (φ ℓ)); set wTilde := projStep (x (φ ℓ))
    have hdiff_eq : embedSupport T wTilde - x (φ ℓ) = embedSupport T (wTilde - w) := by
      rw [← embedSupport_restrictSupport_of_subset hsupp.le, ← map_sub]
    have htaylor := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn
      (f := f) (Ω := B) (L := L_lip) hB_conv (fun z _ ↦ (hgrad z).differentiableAt)
      (fun u hu v hv ↦ by simpa only [hgrad_eq] using hlip u hu v hv) hB_x hB_trT
    rw [hgrad_eq, hdiff_eq, LinearIsometry.norm_map, inner_eq_inner_restrictSupport] at htaylor
    have hvi := Optimization.inner_neg_smul_metricProj_le (isClosed_restrictedSet hC_closed T)
      (convex_restrictedSet hC_conv T)
      (restrictSupport_mem_restrictedSet (hx_feas (φ ℓ)).1 hsupp.le)
      (restrictSupport T (g (x (φ ℓ)))) (one_div_pos.mpr hL)
    simp only [one_div_one_div] at hvi
    have hcand := candMin_le f hfin hΩ_trT; rw [candGap_def]; linarith
  have hc_pos : 0 < L - L_lip / 2 := by linarith
  have htend_scaled := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
    (Eventually.of_forall fun ℓ ↦ mul_nonneg hc_pos.le (sq_nonneg _)) hbound
  have htend_norm_sq : Tendsto
      (fun ℓ ↦ ‖projStep (x (φ ℓ)) - restrictSupport T (x (φ ℓ))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using (htend_scaled.div_const (L - L_lip / 2)).congr
      fun ℓ ↦ mul_div_cancel_left₀ _ hc_pos.ne'
  have htend_proj : Tendsto (fun ℓ ↦ projStep (x (φ ℓ))) atTop (𝓝 (projStep xStar)) :=
    ((Optimization.continuous_metricProj (restrictedSet C T)).continuousAt.tendsto).comp
      ((((restrictSupport T).continuous.continuousAt.tendsto).comp htend_x).sub
        (tendsto_const_nhds.smul
          (((restrictSupport T).continuous.continuousAt.tendsto).comp
            (hg_cont.tendsto.comp htend_x))))
  have htend_lim :=
    (htend_proj.sub (((restrictSupport T).continuous.continuousAt.tendsto).comp htend_x)).norm.pow 2
  have hfix : projStep xStar = restrictSupport T xStar := sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique htend_lim htend_norm_sq)))
  refine (isBasicFeasible_iff_metricProj_eq hC_closed hC_conv (one_div_pos.mpr hL)).mpr
    ⟨hxStar_feas, fun L' hL' ↦ ?_⟩
  obtain rfl := (isSuperSupport_iff_eq_activeSupport hfull).mp hL'; exact hfix

/-- Restricted projected-gradient trial point on `activeSupport x` with step size `1 / L`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def activeSupportPGTrial (C : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  embedSupport (activeSupport x)
    (Optimization.metricProj (restrictedSet C (activeSupport x))
      (restrictSupport (activeSupport x) x -
        (1 / L) • restrictSupport (activeSupport x) (g x)))

/-- Definitional unfolding of `activeSupportPGTrial`. -/
theorem activeSupportPGTrial_def (C : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    activeSupportPGTrial C L g x =
      embedSupport (activeSupport x)
        (Optimization.metricProj (restrictedSet C (activeSupport x))
          (restrictSupport (activeSupport x) x -
            (1 / L) • restrictSupport (activeSupport x) (g x))) := rfl

private lemma activeSupportPGTrial_mem_closedBall_inter
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hxC : x ∈ C) {L₀ L Rx Rg : ℝ}
    (hL₀ : 0 < L₀) (hL_ge : L₀ ≤ L) (hx_norm : ‖x‖ ≤ Rx) (hg_norm : ‖g x‖ ≤ Rg) :
    activeSupportPGTrial C L g x ∈ Metric.closedBall 0 (Rx + Rg / L₀) ∩ C := by
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀ hL_ge
  set T : Finset (Fin n) := activeSupport x
  set w : EuclideanSpace ℝ T := restrictSupport T x
  set v : EuclideanSpace ℝ T := w - (1 / L) • restrictSupport T (g x)
  set wTilde : EuclideanSpace ℝ T := Optimization.metricProj (restrictedSet C T) v
  have hw_mem := restrictSupport_mem_restrictedSet hxC Finset.Subset.rfl
  have hwTilde_mem := Optimization.metricProj_mem ⟨w, hw_mem⟩
    (isClosed_restrictedSet hC_closed T) (convex_restrictedSet hC_conv T) v
  have hlip_proj : ‖wTilde - w‖ ≤ (1 / L) * ‖g x‖ := by
    have h1 := (Optimization.lipschitzWith_one_metricProj
      (restrictedSet C T)).dist_le_mul v w
    rw [NNReal.coe_one, one_mul, Optimization.metricProj_eq_self hw_mem, dist_eq_norm,
      dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (one_div_pos.mpr hL_pos).le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_restrictSupport_le T _)
      (one_div_pos.mpr hL_pos).le)
  refine ⟨?_, mem_restrictedSet_iff.mp hwTilde_mem⟩
  rw [activeSupportPGTrial_def, Metric.mem_closedBall, dist_zero_right, LinearIsometry.norm_map]
  have hdiv : (1 / L) * ‖g x‖ ≤ Rg / L₀ := by
    rw [one_div_mul_eq_div]
    exact (div_le_div_of_nonneg_right hg_norm hL_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith [norm_nonneg (g x)]) hL₀ hL_ge)
  linarith [norm_le_norm_add_norm_sub' wTilde w, norm_restrictSupport_le T x]

/-- **Existence of backtracking projected-gradient steps under `LipschitzGradOnBounded`**: on any
bounded subset `S ⊆ C`, doubling from `L₀ > 0` terminates at a step-size parameter `L ≥ L₀`
satisfying the quadratic majorization bound at `activeSupportPGTrial C L g x` and the
backtracking-minimality condition (`L₀ < L →` majorization fails at `L / 2`), with a uniform
upper bound `L ≤ L_max` across `S`. -/
theorem exists_backtracking_activeSupportPGTrial_of_lipschitzGradOnBounded
    {C S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L₀ : ℝ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hlip_bdd : LipschitzGradOnBounded C f g) (hS_sub : S ⊆ C) (hS_bdd : Bornology.IsBounded S)
    (hL₀ : 0 < L₀) :
    ∃ L_max ≥ L₀, ∀ x ∈ S, ∃ L ≥ L₀, L ≤ L_max ∧
      (let pg := activeSupportPGTrial C L g x
       f pg ≤ f x + ⟪g x, pg - x⟫_ℝ + (L / 2) * ‖pg - x‖ ^ 2) ∧
      (L₀ < L →
        L₀ ≤ L / 2 ∧ L ≤ 2 * (L / 2) ∧
          let pg' := activeSupportPGTrial C (L / 2) g x
          f x + ⟪g x, pg' - x⟫_ℝ + ((L / 2) / 2) * ‖pg' - x‖ ^ 2 < f pg') := by
  classical
  by_cases hS_emp : S = ∅
  · exact ⟨L₀, le_rfl, fun x hx ↦ absurd (hS_emp ▸ hx) (Set.notMem_empty x)⟩
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_emp
  obtain ⟨R, hR_pos, hS_ball⟩ := hS_bdd.subset_closedBall_lt 0 0
  obtain ⟨L_S, hL_S_nn, hlip_S⟩ := hlip_bdd.2 S hS_sub hS_bdd
  let Rg : ℝ := ‖g x₀‖ + L_S * (2 * R)
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (R + Rg / L₀) ∩ C
  obtain ⟨L_B, hL_B_nn, hlip_B₀⟩ := hlip_bdd.2 B₀ Set.inter_subset_right
    (Metric.isBounded_closedBall.subset Set.inter_subset_left)
  have hgrad_eq : ∀ z, ∇ f z = g z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (by rw [toDual_eq_innerSL]; exact hlip_bdd.1 z)).gradient
  refine ⟨max L₀ (2 * L_B), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by
    have := hS_ball hx; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hx₀_norm : ‖x₀‖ ≤ R := by
    have := hS_ball hx₀; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hg_norm : ‖g x‖ ≤ Rg := by
    have hdiff : ‖x - x₀‖ ≤ 2 * R := by
      calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
        _ ≤ R + R := add_le_add hx_norm hx₀_norm
        _ = 2 * R := by ring
    calc ‖g x‖ ≤ ‖g x₀‖ + ‖g x - g x₀‖ := norm_le_norm_add_norm_sub' (g x) (g x₀)
      _ ≤ ‖g x₀‖ + L_S * ‖x - x₀‖ := add_le_add le_rfl (hlip_S x hx x₀ hx₀)
      _ ≤ ‖g x₀‖ + L_S * (2 * R) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff hL_S_nn)
  have hB₀_conv : Convex ℝ B₀ := (convex_closedBall 0 (R + Rg / L₀)).inter hC_conv
  have hx_B₀ : x ∈ B₀ := ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hRg_nn : 0 ≤ Rg := le_trans (norm_nonneg _) hg_norm
    linarith [div_nonneg hRg_nn hL₀.le], hS_sub hx⟩
  have hmaj_of_ge : ∀ L' ≥ L₀, L_B ≤ L' →
      let pg := activeSupportPGTrial C L' g x
      f pg ≤ f x + ⟪g x, pg - x⟫_ℝ + (L' / 2) * ‖pg - x‖ ^ 2 := by
    intro L' hL'₀ hL'_B pg
    have hpg_B₀ : pg ∈ B₀ := activeSupportPGTrial_mem_closedBall_inter hC_closed hC_conv
      (hS_sub hx) hL₀ hL'₀ hx_norm hg_norm
    have htaylor := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn
      (f := f) (Ω := B₀) (L := L_B) hB₀_conv (fun z _ ↦ (hlip_bdd.1 z).differentiableAt)
      (fun u hu v hv ↦ by simpa only [hgrad_eq] using hlip_B₀ u hu v hv) hx_B₀ hpg_B₀
    rw [hgrad_eq] at htaylor
    have hsq : (L_B / 2) * ‖pg - x‖ ^ 2 ≤ (L' / 2) * ‖pg - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hex : ∃ m : ℕ,
      let L' := L₀ * (2 : ℝ) ^ m
      let pg := activeSupportPGTrial C L' g x
      f pg ≤ f x + ⟪g x, pg - x⟫_ℝ + (L' / 2) * ‖pg - x‖ ^ 2 := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (L_B / L₀) one_lt_two
    refine ⟨m, ?_⟩
    have hge₀ : L₀ ≤ L₀ * (2 : ℝ) ^ m := le_mul_of_one_le_right hL₀.le (one_le_pow₀ (by norm_num))
    have hge_B : L_B ≤ L₀ * (2 : ℝ) ^ m := by
      have := (div_lt_iff₀ hL₀).mp hm
      linarith
    exact hmaj_of_ge _ hge₀ hge_B
  let m : ℕ := Nat.find hex
  let L : ℝ := L₀ * (2 : ℝ) ^ m
  have hL_ge : L₀ ≤ L := le_mul_of_one_le_right hL₀.le (one_le_pow₀ (by norm_num))
  have hmaj_L : let pg := activeSupportPGTrial C L g x
      f pg ≤ f x + ⟪g x, pg - x⟫_ℝ + (L / 2) * ‖pg - x‖ ^ 2 := Nat.find_spec hex
  have hm_eq : m = 0 ∨ 1 ≤ m := by omega
  have hL_le : L ≤ max L₀ (2 * L_B) := by
    rcases hm_eq with hm0 | hm1
    · have : L = L₀ := by simp [L, hm0]
      rw [this]; exact le_max_left _ _
    · have hm_lt : m - 1 < m := Nat.sub_lt hm1 Nat.zero_lt_one
      have hfail := Nat.find_min hex hm_lt
      dsimp only at hfail
      push Not at hfail
      have hhalf_lt : L / 2 < L_B := by
        have hhalf_eq : L / 2 = L₀ * (2 : ℝ) ^ (m - 1) := by
          dsimp only [L]
          conv_lhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm1).symm, pow_succ]
          ring
        rw [← hhalf_eq] at hfail
        by_contra hge
        push Not at hge
        have hhalf_ge₀ : L₀ ≤ L / 2 := by
          rw [hhalf_eq]; exact le_mul_of_one_le_right hL₀.le (one_le_pow₀ (by norm_num))
        exact not_lt_of_ge (hmaj_of_ge (L / 2) hhalf_ge₀ hge) hfail
      exact (show L ≤ 2 * L_B by linarith).trans (le_max_right _ _)
  refine ⟨L, hL_ge, hL_le, hmaj_L, fun hlt ↦ ?_⟩
  have hm_ne : m ≠ 0 := by
    intro hm0; simp [L, hm0] at hlt
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  have hhalf_eq : L / 2 = L₀ * (2 : ℝ) ^ (m - 1) := by
    dsimp only [L]
    conv_lhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm1).symm, pow_succ]
    ring
  have hfail := Nat.find_min hex (Nat.sub_lt hm1 Nat.zero_lt_one)
  dsimp only at hfail
  push Not at hfail
  rw [← hhalf_eq] at hfail
  exact ⟨by rw [hhalf_eq]; exact le_mul_of_one_le_right hL₀.le (one_le_pow₀ (by norm_num)),
    by linarith, hfail⟩

private lemma activeSupportPGTrial_eq_of_activeSupport_eq
    {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {T : Finset (Fin n)} (hT : activeSupport x = T) :
    activeSupportPGTrial C L g x =
      embedSupport T (Optimization.metricProj (restrictedSet C T)
        (restrictSupport T x - (1 / L) • restrictSupport T (g x))) := by
  subst hT; rfl

/-- Corollary using `LipschitzGradOnBounded C f g` directly when the candidate set eventually
dominates (or contains) a single adaptive restricted projected-gradient step
`activeSupportPGTrial C (L k) g (x k)` chosen with `L₀ ≤ L k` by backtracking majorization:
`activeSupportPGTrial C (L k) g (x k)` satisfies the quadratic upper bound at rate `L k`, and
whenever `L₀ < L k`, some trial parameter `L' ≥ L₀` with `L k ≤ 2 * L'` failed that quadratic
upper bound. Under `LipschitzGradOnBounded C f g`, `L (φ ℓ)` stays bounded above, yielding
`IsBasicFeasible C s g xStar`. -/
theorem isBasicFeasible_of_pg_candidate_cluster_of_lipschitzGradOnBounded
    {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {φ : ℕ → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L : ℕ → ℝ} {L₀ : ℝ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hlip_bdd : LipschitzGradOnBounded C f g) (hg_cont : ContinuousAt g xStar)
    (hx_feas : ∀ k, x k ∈ C ∩ sparseSet n s) (hfull : IsFullSupport s xStar)
    (htend_x : Tendsto (fun ℓ ↦ x (φ ℓ)) atTop (𝓝 xStar))
    (hΩ_fin : ∀ᶠ ℓ in atTop, (Ω (φ ℓ)).Finite)
    (hgap : Tendsto (fun ℓ ↦ candGap f (x (φ ℓ)) (Ω (φ ℓ))) atTop (𝓝 0)) (hL₀ : 0 < L₀)
    (hL_ge : ∀ᶠ ℓ in atTop, L₀ ≤ L (φ ℓ))
    (htrial_Ω : ∀ᶠ ℓ in atTop, ∃ z ∈ Ω (φ ℓ),
      f z ≤ f (activeSupportPGTrial C (L (φ ℓ)) g (x (φ ℓ))))
    (hmaj : ∀ᶠ ℓ in atTop,
      let pg := activeSupportPGTrial C (L (φ ℓ)) g (x (φ ℓ))
      f pg ≤ f (x (φ ℓ)) + ⟪g (x (φ ℓ)), pg - x (φ ℓ)⟫_ℝ +
        (L (φ ℓ) / 2) * ‖pg - x (φ ℓ)‖ ^ 2)
    (hbacktrack : ∀ᶠ ℓ in atTop, L₀ < L (φ ℓ) →
      ∃ L' ≥ L₀, L (φ ℓ) ≤ 2 * L' ∧
        let pg' := activeSupportPGTrial C L' g (x (φ ℓ))
        f (x (φ ℓ)) + ⟪g (x (φ ℓ)), pg' - x (φ ℓ)⟫_ℝ + (L' / 2) * ‖pg' - x (φ ℓ)‖ ^ 2 <
          f pg') :
    IsBasicFeasible C s g xStar := by
  have hxStar_feas : xStar ∈ C ∩ sparseSet n s :=
    (hC_closed.inter (isClosed_sparseSet n s)).mem_of_tendsto htend_x
      (Eventually.of_forall fun ℓ ↦ hx_feas (φ ℓ))
  set T : Finset (Fin n) := activeSupport xStar
  let projStep : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ T := fun L' z ↦
    Optimization.metricProj (restrictedSet C T)
      (restrictSupport T z - (1 / L') • restrictSupport T (g z))
  have hgrad_eq : ∀ z, ∇ f z = g z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (by rw [toDual_eq_innerSL]; exact hlip_bdd.1 z)).gradient
  let R₀ : ℝ := ‖xStar‖ + 1 + (‖g xStar‖ + 1) / L₀
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R₀ ∩ C
  have hB₀_conv : Convex ℝ B₀ := (convex_closedBall 0 R₀).inter hC_conv
  obtain ⟨L_B, _, hlip_B₀⟩ := hlip_bdd.2 B₀ Set.inter_subset_right
    (Metric.isBounded_closedBall.subset Set.inter_subset_left)
  have hx_norm_ev : ∀ᶠ ℓ in atTop, ‖x (φ ℓ)‖ ≤ ‖xStar‖ + 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp htend_x) 1 zero_lt_one] with ℓ hℓ
    rw [dist_eq_norm] at hℓ; linarith [norm_le_norm_add_norm_sub' (x (φ ℓ)) xStar]
  have hg_norm_ev : ∀ᶠ ℓ in atTop, ‖g (x (φ ℓ))‖ ≤ ‖g xStar‖ + 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp (hg_cont.tendsto.comp htend_x)) 1 zero_lt_one]
      with ℓ hℓ
    dsimp only [Function.comp_def] at hℓ; rw [dist_eq_norm] at hℓ
    linarith [norm_le_norm_add_norm_sub' (g (x (φ ℓ))) (g xStar)]
  have hx_B₀ : ∀ᶠ ℓ in atTop, x (φ ℓ) ∈ B₀ := by
    filter_upwards [hx_norm_ev] with ℓ hℓ
    have hnn : 0 ≤ (‖g xStar‖ + 1) / L₀ := by positivity
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, (hx_feas (φ ℓ)).1⟩
  have hL_bdd : ∀ᶠ ℓ in atTop, L (φ ℓ) ∈ Icc L₀ (max L₀ (2 * L_B)) := by
    filter_upwards [hL_ge, hbacktrack, hx_norm_ev, hg_norm_ev, hx_B₀] with
      ℓ hL_geℓ hbt hxn hgn hxB
    refine ⟨hL_geℓ, ?_⟩
    rcases eq_or_lt_of_le hL_geℓ with h_eq | h_lt
    · exact h_eq ▸ le_max_left _ _
    · obtain ⟨L', hL'₀, hL_le, hfail⟩ := hbt h_lt
      have hpg'_B₀ : activeSupportPGTrial C L' g (x (φ ℓ)) ∈ B₀ :=
        activeSupportPGTrial_mem_closedBall_inter hC_closed hC_conv (hx_feas (φ ℓ)).1 hL₀ hL'₀
          hxn hgn
      have htaylor := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn
        (f := f) (Ω := B₀) (L := L_B) hB₀_conv (fun z _ ↦ (hlip_bdd.1 z).differentiableAt)
        (fun u hu v hv ↦ by simpa only [hgrad_eq] using hlip_B₀ u hu v hv) hxB hpg'_B₀
      rw [hgrad_eq] at htaylor
      have hsq_lt : (L' / 2) * ‖activeSupportPGTrial C L' g (x (φ ℓ)) - x (φ ℓ)‖ ^ 2 <
          (L_B / 2) * ‖activeSupportPGTrial C L' g (x (φ ℓ)) - x (φ ℓ)‖ ^ 2 := by linarith
      have hsq_nn : 0 ≤ ‖activeSupportPGTrial C L' g (x (φ ℓ)) - x (φ ℓ)‖ ^ 2 := sq_nonneg _
      have hL'_lt_B : L' < L_B := by
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (mul_le_mul_of_nonneg_right (by linarith) hsq_nn) hsq_lt
      exact (show L (φ ℓ) ≤ 2 * L_B by linarith).trans (le_max_right _ _)
  have hev_supp := eventually_activeSupport_eq_of_isFullSupport_tendsto
    (fun k ↦ (hx_feas k).2) hfull htend_x
  have hbound : ∀ᶠ ℓ in atTop,
      (L₀ / 2) * ‖projStep (L (φ ℓ)) (x (φ ℓ)) - restrictSupport T (x (φ ℓ))‖ ^ 2 ≤
        candGap f (x (φ ℓ)) (Ω (φ ℓ)) := by
    filter_upwards [hev_supp, hΩ_fin, hL_ge, htrial_Ω, hmaj] with
      ℓ hsupp hfin hL_geℓ ⟨z, hzΩ, hz_le⟩ hmajℓ
    set w := restrictSupport T (x (φ ℓ))
    set wTilde := projStep (L (φ ℓ)) (x (φ ℓ))
    have hL_pos : 0 < L (φ ℓ) := lt_of_lt_of_le hL₀ hL_geℓ
    have hpg_eq : activeSupportPGTrial C (L (φ ℓ)) g (x (φ ℓ)) = embedSupport T wTilde :=
      activeSupportPGTrial_eq_of_activeSupport_eq hsupp
    have hdiff_eq : embedSupport T wTilde - x (φ ℓ) = embedSupport T (wTilde - w) := by
      rw [← embedSupport_restrictSupport_of_subset hsupp.le, ← map_sub]
    dsimp only at hmajℓ
    rw [hpg_eq, hdiff_eq, LinearIsometry.norm_map, inner_eq_inner_restrictSupport] at hmajℓ
    have hvi := Optimization.inner_neg_smul_metricProj_le (isClosed_restrictedSet hC_closed T)
      (convex_restrictedSet hC_conv T)
      (restrictSupport_mem_restrictedSet (hx_feas (φ ℓ)).1 hsupp.le)
      (restrictSupport T (g (x (φ ℓ)))) (one_div_pos.mpr hL_pos)
    simp only [one_div_one_div] at hvi
    have hcand := (candMin_le f hfin hzΩ).trans hz_le
    rw [hpg_eq] at hcand
    have hL_sq : (L₀ / 2) * ‖wTilde - w‖ ^ 2 ≤ (L (φ ℓ) / 2) * ‖wTilde - w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [candGap_def]
    linarith
  have hc_pos : 0 < L₀ / 2 := half_pos hL₀
  have htend_scaled := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
    (Eventually.of_forall fun ℓ ↦ mul_nonneg hc_pos.le (sq_nonneg _)) hbound
  have htend_norm_sq : Tendsto
      (fun ℓ ↦ ‖projStep (L (φ ℓ)) (x (φ ℓ)) - restrictSupport T (x (φ ℓ))‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_div] using (htend_scaled.div_const (L₀ / 2)).congr
      fun ℓ ↦ mul_div_cancel_left₀ _ hc_pos.ne'
  obtain ⟨ℓ₀, hℓ₀⟩ := Filter.eventually_atTop.mp hL_bdd
  let φ' : ℕ → ℕ := fun ℓ ↦ φ (ℓ + ℓ₀)
  have hshift_tend : Tendsto (fun ℓ ↦ ℓ + ℓ₀) atTop atTop := tendsto_add_atTop_nat ℓ₀
  obtain ⟨LStar, hLStar_mem, ψ, hψ_mono, hψ_tend⟩ :=
    isCompact_Icc.tendsto_subseq (fun ℓ ↦ hℓ₀ (ℓ + ℓ₀) (Nat.le_add_left ℓ₀ ℓ))
  have hLStar_pos : 0 < LStar := lt_of_lt_of_le hL₀ hLStar_mem.1
  let θ : ℕ → ℕ := fun ℓ ↦ φ' (ψ ℓ)
  have hθ_tend_atTop : Tendsto (fun ℓ ↦ ψ ℓ + ℓ₀) atTop atTop :=
    hshift_tend.comp hψ_mono.tendsto_atTop
  have htend_xθ : Tendsto (fun ℓ ↦ x (θ ℓ)) atTop (𝓝 xStar) := htend_x.comp hθ_tend_atTop
  have htend_Lθ : Tendsto (fun ℓ ↦ L (θ ℓ)) atTop (𝓝 LStar) := hψ_tend
  have htend_invL : Tendsto (fun ℓ ↦ 1 / L (θ ℓ)) atTop (𝓝 (1 / LStar)) :=
    tendsto_const_nhds.div htend_Lθ hLStar_pos.ne'
  have htend_proj : Tendsto (fun ℓ ↦ projStep (L (θ ℓ)) (x (θ ℓ)))
      atTop (𝓝 (projStep LStar xStar)) :=
    ((Optimization.continuous_metricProj (restrictedSet C T)).continuousAt.tendsto).comp
      ((((restrictSupport T).continuous.continuousAt.tendsto).comp htend_xθ).sub
        (htend_invL.smul
          (((restrictSupport T).continuous.continuousAt.tendsto).comp
            (hg_cont.tendsto.comp htend_xθ))))
  have htend_lim :=
    (htend_proj.sub (((restrictSupport T).continuous.continuousAt.tendsto).comp htend_xθ)).norm.pow
      2
  have htend_norm_sqθ : Tendsto
      (fun ℓ ↦ ‖projStep (L (θ ℓ)) (x (θ ℓ)) - restrictSupport T (x (θ ℓ))‖ ^ 2)
      atTop (𝓝 0) := htend_norm_sq.comp hθ_tend_atTop
  have hfix : projStep LStar xStar = restrictSupport T xStar := sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique htend_lim htend_norm_sqθ)))
  refine (isBasicFeasible_iff_metricProj_eq hC_closed hC_conv (one_div_pos.mpr hLStar_pos)).mpr
    ⟨hxStar_feas, fun L' hL' ↦ ?_⟩
  obtain rfl := (isSuperSupport_iff_eq_activeSupport hfull).mp hL'; exact hfix

end AssumptionsAndDescent

/-! ### 4. Deterministic safeguard stabilization
-/

section SafeguardStabilization

variable {n : ℕ}

private lemma mem_of_mapClusterPt_of_isClosed {X : Type*} [TopologicalSpace X]
    {x : ℕ → X} {xBar : X} {S : Set X} (hS : IsClosed S)
    (hclust : MapClusterPt xBar atTop x) (hev : ∀ᶠ k in atTop, x k ∈ S) : xBar ∈ S := by
  by_contra hnot
  exact hclust.neBot.ne <| Filter.empty_mem_iff_bot.mp <| by
    simpa only [Set.compl_inter_self] using
      Filter.inter_mem_inf (hS.isOpen_compl.mem_nhds hnot) (Filter.mem_map.mpr hev)

/-- **Safeguard nonemptiness by induction**: under full-support initialization, `x k ∈
safeguardAdmissible s f (x k) (Ω k) α δ_supp`,
`IsFullSupport s (x k)`, and `∀ i ∈ activeSupport (x k), α ≤ |x k i|` for every `k`. -/
theorem safeguardAdmissible_nonempty_of_init {s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {α δ_supp : ℝ}
    (hx_mem : ∀ k, x k ∈ Ω k) (hfull0 : IsFullSupport s (x 0))
    (halpha0 : ∀ i ∈ activeSupport (x 0), α ≤ |x 0 i|)
    (hsafe : ∀ k, x (k + 1) ∈ safeguardAdmissible s f (x k) (Ω k) α δ_supp) :
    ∀ k, x k ∈ safeguardAdmissible s f (x k) (Ω k) α δ_supp ∧
      (safeguardAdmissible s f (x k) (Ω k) α δ_supp).Nonempty ∧
      IsFullSupport s (x k) ∧ ∀ i ∈ activeSupport (x k), α ≤ |x k i| := by
  rintro (_ | m)
  · have hx0 : x 0 ∈ safeguardAdmissible s f (x 0) (Ω 0) α δ_supp :=
      ⟨hx_mem 0, hfull0, halpha0, Or.inl rfl⟩
    exact ⟨hx0, ⟨x 0, hx0⟩, hfull0, halpha0⟩
  · obtain ⟨_, hfull_s, halpha_s, _⟩ := hsafe m
    have hxm : x (m + 1) ∈ safeguardAdmissible s f (x (m + 1)) (Ω (m + 1)) α δ_supp :=
      ⟨hx_mem (m + 1), hfull_s, halpha_s, Or.inl rfl⟩
    exact ⟨hxm, ⟨x (m + 1), hxm⟩, hfull_s, halpha_s⟩

/-- **Eventual full-support stabilization under the safeguard**: under bounded-below sublevel
iterates,
nonincreasing objectives, `0 < α`, `0 < δ_supp`, full-support initialization, and the safeguard
rule, the active support stabilizes after finitely many steps to `TStar` (`TStar.card = s`), and
every accumulation point `xBar` satisfies `activeSupport xBar = TStar` and `IsFullSupport s xBar`.
-/
theorem eventual_fullSupport_stabilization_of_safeguard {C : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {α δ_supp : ℝ}
    (hx_sub : ∀ k, x k ∈ feasibleSublevel C s f (x 0))
    (hbdd : BddBelow (f '' feasibleSublevel C s f (x 0)))
    (hmono : ∀ k, f (x (k + 1)) ≤ f (x k)) (hα : 0 < α) (hδ : 0 < δ_supp)
    (hfull0 : IsFullSupport s (x 0)) (halpha0 : ∀ i ∈ activeSupport (x 0), α ≤ |x 0 i|)
    (hsafe : ∀ k, x (k + 1) ∈ safeguardAdmissible s f (x k) (Ω k) α δ_supp) :
    ∃ K : ℕ, ∃ TStar : Finset (Fin n), TStar.card = s ∧
      (∀ k ≥ K, activeSupport (x k) = TStar ∧ ∀ i ∈ TStar, α ≤ |x k i|) ∧
      ∀ xBar, MapClusterPt xBar atTop x →
        activeSupport xBar = TStar ∧ IsFullSupport s xBar := by
  classical
  have hfull_all : ∀ k, IsFullSupport s (x k) := by
    rintro (_ | m); exacts [hfull0, (hsafe m).2.1]
  have halpha_all : ∀ k, ∀ i ∈ activeSupport (x k), α ≤ |x k i| := by
    rintro (_ | m); exacts [halpha0, (hsafe m).2.2.1]
  have hchange_fin : {k : ℕ | activeSupport (x (k + 1)) ≠ activeSupport (x k)}.Finite := by
    by_contra hinf
    obtain ⟨m, hm⟩ := hbdd
    obtain ⟨M, hM⟩ := exists_nat_gt ((f (x 0) - m) / δ_supp)
    obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq M
    let N : ℕ := F.sup id + 1
    let S := (Finset.range N).filter fun k ↦ activeSupport (x (k + 1)) ≠ activeSupport (x k)
    have hFS : F ⊆ S := fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)), hF_sub hk⟩
    have hM_le_S : (M : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (hF_card ▸ Finset.card_le_card hFS)
    have hsum_delta : (S.card : ℝ) * δ_supp ≤ f (x 0) - m := by
      calc (S.card : ℝ) * δ_supp = ∑ _k ∈ S, δ_supp := by simp
        _ ≤ ∑ k ∈ S, (f (x k) - f (x (k + 1))) := Finset.sum_le_sum fun k hk ↦
            (hsafe k).2.2.2.resolve_left (Finset.mem_filter.mp hk).2
        _ ≤ ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun k _ _ ↦ sub_nonneg.mpr (hmono k)
        _ = f (x 0) - f (x N) := Finset.sum_range_sub' (fun k ↦ f (x k)) N
        _ ≤ f (x 0) - m := sub_le_sub_left (hm ⟨x N, hx_sub N, rfl⟩) _
    rw [div_lt_iff₀ hδ] at hM; linarith [mul_le_mul_of_nonneg_right hM_le_S hδ.le]
  obtain ⟨K₀, hK₀⟩ := hchange_fin.bddAbove; let K : ℕ := K₀ + 1
  have hstep_eq : ∀ k ≥ K, activeSupport (x (k + 1)) = activeSupport (x k) := fun k hk ↦ by
    by_contra hne; exact absurd (hK₀ hne) (by omega)
  have hstab : ∀ k ≥ K, activeSupport (x k) = activeSupport (x K) := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, hstep_eq (K + d) (Nat.le_add_right K d)]; exact ih (by omega)
  set TStar : Finset (Fin n) := activeSupport (x K)
  have hT_card : TStar.card = s := by
    rw [card_activeSupport_eq_l0Norm, isFullSupport_iff.mp (hfull_all K)]
  refine ⟨K, TStar, hT_card, fun k hk ↦ ⟨hstab k hk, fun i hi ↦ halpha_all k i (hstab k hk ▸ hi)⟩,
    fun xBar hxBar ↦ ?_⟩
  have hxBar_sparse := mem_of_mapClusterPt_of_isClosed (isClosed_sparseSet n s) hxBar
    (Eventually.of_forall fun k ↦ (hx_sub k).1.2)
  have hT_sub : TStar ⊆ activeSupport xBar := fun i hi ↦ by
    have hSi_closed : IsClosed {z : EuclideanSpace ℝ (Fin n) | α ≤ |z i|} :=
      isClosed_le continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ i))
    have hSi_ev : ∀ᶠ k in atTop, x k ∈ {z : EuclideanSpace ℝ (Fin n) | α ≤ |z i|} :=
      Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ halpha_all k i (hstab k hk ▸ hi)⟩
    exact mem_activeSupport_iff.mpr
      (abs_pos.mp (lt_of_lt_of_le hα (mem_of_mapClusterPt_of_isClosed hSi_closed hxBar hSi_ev)))
  have hcard_le : (activeSupport xBar).card ≤ TStar.card := by
    rw [hT_card, card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hxBar_sparse
  have heq : activeSupport xBar = TStar := (Finset.eq_of_subset_of_card_le hT_sub hcard_le).symm
  exact ⟨heq, by rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, heq, hT_card]⟩

end SafeguardStabilization

end Papers.arxiv_2606_28124
