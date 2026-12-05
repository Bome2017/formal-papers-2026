module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25745.EuclideanEstimates
public import Papers.arxiv_2610_25745.ExhaustionODE
public import Papers.arxiv_2610_25745.HyperbolicEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Short-Time Existence and Time-Continuity of Combinatorial Calabi Flows

Establishes short-time existence, $C^\infty_t$ smoothness, preservation of
$(\epsilon / 2)$-uniform nondegeneracy, uniform $L^\infty(V)$ Lipschitz bounds, and
$C([0, T]; L^\infty(V))$ time-continuity for both the Euclidean and hyperbolic combinatorial
Calabi flows associated with vertex scalings on infinitely triangulated connected surfaces
without boundary of bounded vertex degree, proved under standard Lean axioms via finite
distance-ball ODE exhaustions, uniform second-derivative estimates, Arzelà–Ascoli compactness,
Cantor diagonal extraction, and coordinate-wise $C^\infty$ bootstrap.

## Main declarations

- `Papers.arxiv_2610_25745.isUniformlyNondegenerate_mono`: monotonicity of
  `IsUniformlyNondegenerate` in the angle threshold.
- `Papers.arxiv_2610_25745.euclidDiscreteLaplacian`,
  `Papers.arxiv_2610_25745.hyperDiscreteLaplacian`,
  `Papers.arxiv_2610_25745.finite_support_euclidDiscreteLaplacian`,
  `Papers.arxiv_2610_25745.finite_support_hyperDiscreteLaplacian`,
  `Papers.arxiv_2610_25745.euclidDiscreteLaplacian_curvature_eq_flowRHS`,
  `Papers.arxiv_2610_25745.hyperDiscreteLaplacian_curvature_eq_flowRHS`: discrete Laplace
  operators (`Def:VCLBF`) and their equivalence with the combinatorial Calabi flow operators.
- `Papers.arxiv_2610_25745.euclidCurvatureFlowRHS_congr_two_ball`,
  `Papers.arxiv_2610_25745.hyperCurvatureFlowRHS_congr_two_ball`: two-step combinatorial
  neighborhood locality of the Euclidean and hyperbolic Calabi flow operators.
- `Papers.arxiv_2610_25745.continuousInLInf_of_euclidCalabiFlow`,
  `Papers.arxiv_2610_25745.continuousInLInf_of_hyperCalabiFlow`: $L^\infty(V)$ Lipschitz
  regularity and `ContinuousInLInf` time-continuity of uniformly nondegenerate Calabi flow
  solutions.
- `Papers.arxiv_2610_25745.euclidExistenceTime_pos_of_nondegenerate`,
  `Papers.arxiv_2610_25745.exists_euclidCalabiFlow_shortTime`: Euclidean short-time existence
  and $L^\infty$ time-continuity on `[0, euclidExistenceTime ε D]`.
- `Papers.arxiv_2610_25745.hyperExistenceTime_pos_of_nondegenerate`,
  `Papers.arxiv_2610_25745.exists_hyperCalabiFlow_shortTime`: hyperbolic short-time existence
  and $L^\infty$ time-continuity on `[0, hyperExistenceTime ε D]`.

## Source correspondence

Corresponds to Section 1.2 (`Def:VCLBF`, uniform nondegeneracy monotonicity, Theorem `thm:vxste`
parts (a) and (b)), the finite-exhaustion proofs and uniform $C^2$ estimates in Sections 2.2 and
3.2, Remarks `rem:euclidean-existence-continuity` and `rem:hyperbolic-existence-continuity`, and
the closing Remark of Section 4 in Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows on
Infinitely Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Filter Set Topology
open scoped ContDiff

section ExistenceSection

variable {V : Type*}

/-! ### 0. Discrete Laplace Operators and Nondegeneracy Monotonicity (`Def:VCLBF`) -/

/-- Monotonicity of Euclidean `ε`-uniform nondegeneracy: if `0 < ε₁ ≤ ε₂`, every `ε₂`-uniformly
nondegenerate PL metric is also `ε₁`-uniformly nondegenerate. -/
theorem isUniformlyNondegenerate_mono {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h2 : IsUniformlyNondegenerate T l ε₂) :
    IsUniformlyNondegenerate T l ε₁ :=
  isUniformlyNondegenerate_iff.mpr
    ⟨h1, fun i j k htri ↦ h12.trans ((isUniformlyNondegenerate_iff.mp h2).2 i j k htri)⟩

/-- Euclidean discrete Laplace operator `(Δ f)_i = - ∑_{j ∈ V} (∂K_i / ∂u_j) f_j` evaluated at
vertex-scaling conformal factor `u` (`Def:VCLBF`). -/
noncomputable def euclidDiscreteLaplacian (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u f : V → ℝ) (i : V) : ℝ :=
  - ∑ᶠ j : V, euclidCurvatureDeriv T l₀ u i j * f j

theorem euclidDiscreteLaplacian_def (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u f : V → ℝ) :
    euclidDiscreteLaplacian T l₀ u f =
      fun i ↦ - ∑ᶠ j : V, euclidCurvatureDeriv T l₀ u i j * f j := by rfl

@[simp, grind =]
theorem euclidDiscreteLaplacian_apply (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u f : V → ℝ) (i : V) :
    euclidDiscreteLaplacian T l₀ u f i =
      - ∑ᶠ j : V, euclidCurvatureDeriv T l₀ u i j * f j := by rfl

/-- For each fixed vertex `i`, the sum defining `euclidDiscreteLaplacian T l₀ u f i` has finite
support (`Def:VCLBF`). -/
theorem finite_support_euclidDiscreteLaplacian {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) (u f : V → ℝ) (i : V) :
    {j : V | euclidCurvatureDeriv T l₀ u i j * f j ≠ 0}.Finite := by
  refine ((Set.finite_singleton i).union (hT.adj_finite i)).subset fun j hj ↦ ?_
  by_contra hmem
  rw [Set.mem_union, Set.mem_singleton_iff, not_or] at hmem
  exact hj (by rw [euclidCurvatureDeriv_eq_zero_of_ne_not_adj T l₀ u hmem.1 hmem.2, zero_mul])

/-- Explicit star-sum formula `(Δ f)_i = ∑_{j ~ i} w_{ij} (f_j - f_i)` for
`euclidDiscreteLaplacian`. -/
theorem euclidDiscreteLaplacian_eq_sum_adj {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) (u f : V → ℝ) (i : V) :
    euclidDiscreteLaplacian T l₀ u f i =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        cotanWeight T (conformalScale u l₀) i j.1 * (f j.1 - f i) := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let sA : Finset V := Finset.univ.image (Subtype.val : {j : V // T.oneSkeleton.Adj i j} → V)
  have hi_not : i ∉ sA := by
    simp only [sA, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨⟨j, hj⟩, heq⟩
    exact hj.ne heq.symm
  have hsupp : Function.support (fun j : V ↦ euclidCurvatureDeriv T l₀ u i j * f j) ⊆
      ↑(insert i sA) := by
    intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.coe_insert, Set.mem_insert_iff]
    by_cases hji : j = i
    · exact Or.inl hji
    · refine Or.inr ?_
      have hadj : T.oneSkeleton.Adj i j := by
        by_contra hnadj
        exact hj (by rw [euclidCurvatureDeriv_eq_zero_of_ne_not_adj T l₀ u hji hnadj, zero_mul])
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j, hadj⟩, Finset.mem_univ _, rfl⟩)
  rw [euclidDiscreteLaplacian_apply, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_insert hi_not, euclidCurvatureDeriv_diag, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  have hsA_sum : (∑ j ∈ sA, euclidCurvatureDeriv T l₀ u i j * f j) =
      -∑ j : {j : V // T.oneSkeleton.Adj i j},
        cotanWeight T (conformalScale u l₀) i j.1 * f j.1 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [euclidCurvatureDeriv_offDiag T l₀ u j.2]; ring
  rw [hsA_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Applying `euclidDiscreteLaplacian` to the discrete Gaussian curvature recovers
`euclidCurvatureFlowRHS` (`Def:VCLBF`, `Eq:EVCLBF`). -/
theorem euclidDiscreteLaplacian_curvature_eq_flowRHS {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) (u : V → ℝ) (i : V) :
    euclidDiscreteLaplacian T l₀ u (discreteCurvature T (conformalScale u l₀)) i =
      euclidCurvatureFlowRHS T l₀ u i := by
  rw [euclidDiscreteLaplacian_eq_sum_adj hT, euclidCurvatureFlowRHS_def]

/-- Equivalence between `IsEuclidCalabiFlowSolution` and the discrete-Laplacian form
`du_i/dt = (Δ K)_i` of `Def:VCLBF` (`Eq:VCLBF`). -/
theorem isEuclidCalabiFlowSolution_iff_laplacian {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) (u : ℝ → V → ℝ) (T_end : ℝ) :
    IsEuclidCalabiFlowSolution T l₀ u T_end ↔
      (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧
        (∀ i : V, u 0 i = 0) ∧
        (∀ t ∈ Icc 0 T_end, IsPLMetric T (conformalScale (u t) l₀)) ∧
        (∀ t ∈ Icc 0 T_end, ∀ i : V,
          HasDerivWithinAt (fun s ↦ u s i)
            (euclidDiscreteLaplacian T l₀ (u t)
              (discreteCurvature T (conformalScale (u t) l₀)) i)
            (Icc 0 T_end) t) := by
  rw [isEuclidCalabiFlowSolution_iff]
  simp_rw [euclidDiscreteLaplacian_curvature_eq_flowRHS hT]

/-- Hyperbolic discrete Laplace operator `(Δ f)_i = - ∑_{j ∈ V} (∂K_i / ∂u_j) f_j` evaluated at
vertex-scaling conformal factor `u` (`Def:VCLBF`). -/
noncomputable def hyperDiscreteLaplacian (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u f : V → ℝ) (i : V) : ℝ :=
  - ∑ᶠ j : V, hyperCurvatureDeriv T d₀ u i j * f j

theorem hyperDiscreteLaplacian_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u f : V → ℝ) :
    hyperDiscreteLaplacian T d₀ u f =
      fun i ↦ - ∑ᶠ j : V, hyperCurvatureDeriv T d₀ u i j * f j := by rfl

@[simp, grind =]
theorem hyperDiscreteLaplacian_apply (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u f : V → ℝ) (i : V) :
    hyperDiscreteLaplacian T d₀ u f i =
      - ∑ᶠ j : V, hyperCurvatureDeriv T d₀ u i j * f j := by rfl

/-- For each fixed vertex `i`, the sum defining `hyperDiscreteLaplacian T d₀ u f i` has finite
support (`Def:VCLBF`). -/
theorem finite_support_hyperDiscreteLaplacian {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) (u f : V → ℝ) (i : V) :
    {j : V | hyperCurvatureDeriv T d₀ u i j * f j ≠ 0}.Finite := by
  refine ((Set.finite_singleton i).union (hT.adj_finite i)).subset fun j hj ↦ ?_
  by_contra hmem
  rw [Set.mem_union, Set.mem_singleton_iff, not_or] at hmem
  exact hj (by rw [hyperCurvatureDeriv_eq_zero_of_ne_not_adj T d₀ u hmem.1 hmem.2, zero_mul])

/-- Explicit star-sum formula `(Δ f)_i = ∑_{j ~ i} B_{ij} (f_j - f_i) - A_i f_i` for
`hyperDiscreteLaplacian`. -/
theorem hyperDiscreteLaplacian_eq_sum_adj {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) (u f : V → ℝ) (i : V) :
    let d := hyperConformalScale u d₀
    hyperDiscreteLaplacian T d₀ u f i =
      (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, hyperEdgeWeightB T d i j.1 * (f j.1 - f i)) -
        hyperAreaWeightA T d i * f i := by
  classical
  intro d
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let sA : Finset V := Finset.univ.image (Subtype.val : {j : V // T.oneSkeleton.Adj i j} → V)
  have hi_not : i ∉ sA := by
    simp only [sA, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨⟨j, hj⟩, heq⟩
    exact hj.ne heq.symm
  have hsupp : Function.support (fun j : V ↦ hyperCurvatureDeriv T d₀ u i j * f j) ⊆
      ↑(insert i sA) := by
    intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.coe_insert, Set.mem_insert_iff]
    by_cases hji : j = i
    · exact Or.inl hji
    · refine Or.inr ?_
      have hadj : T.oneSkeleton.Adj i j := by
        by_contra hnadj
        exact hj (by rw [hyperCurvatureDeriv_eq_zero_of_ne_not_adj T d₀ u hji hnadj, zero_mul])
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j, hadj⟩, Finset.mem_univ _, rfl⟩)
  rw [hyperDiscreteLaplacian_apply, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_insert hi_not, hyperCurvatureDeriv_diag, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  have hsA_sum : (∑ j ∈ sA, hyperCurvatureDeriv T d₀ u i j * f j) =
      -∑ j : {j : V // T.oneSkeleton.Adj i j}, hyperEdgeWeightB T d i j.1 * f j.1 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hyperCurvatureDeriv_offDiag T d₀ u j.2]; ring
  rw [hsA_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Applying `hyperDiscreteLaplacian` to the hyperbolic combinatorial curvature recovers
`hyperCurvatureFlowRHS` (`Def:VCLBF`, `Eq:hVCLBF`). -/
theorem hyperDiscreteLaplacian_curvature_eq_flowRHS {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) (u : V → ℝ) (i : V) :
    hyperDiscreteLaplacian T d₀ u (hyperCurvature T (hyperConformalScale u d₀)) i =
      hyperCurvatureFlowRHS T d₀ u i := by
  rw [hyperDiscreteLaplacian_eq_sum_adj hT, hyperCurvatureFlowRHS_def]

/-- Equivalence between `IsHyperCalabiFlowSolution` and the discrete-Laplacian form
`du_i/dt = (Δ K)_i` of `Def:VCLBF` (`Eq:VCLBF`). -/
theorem isHyperCalabiFlowSolution_iff_laplacian {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) (u : ℝ → V → ℝ) (T_end : ℝ) :
    IsHyperCalabiFlowSolution T d₀ u T_end ↔
      (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧
        (∀ i : V, u 0 i = 0) ∧
        (∀ t ∈ Icc 0 T_end, IsPHMetric T (hyperConformalScale (u t) d₀)) ∧
        (∀ t ∈ Icc 0 T_end, ∀ i : V,
          HasDerivWithinAt (fun s ↦ u s i)
            (hyperDiscreteLaplacian T d₀ (u t)
              (hyperCurvature T (hyperConformalScale (u t) d₀)) i)
            (Icc 0 T_end) t) := by
  rw [isHyperCalabiFlowSolution_iff]
  simp_rw [hyperDiscreteLaplacian_curvature_eq_flowRHS hT]

/-! ### 1. Interior Exhaustion Finsets, Zero-Extension Embedding, and $2$-Ball Locality -/

/-- Finite set of interior vertices of `B_{n+1}(i₀)` used as the active ODE coordinates at
step `n` of the combinatorial ball exhaustion. -/
private noncomputable def innerBallFinset (T : AbstractSimplicialComplex V) {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i₀ : V) (n : ℕ) : Finset V := by
  classical
  exact (ballFinset T hT i₀ (n + 1)).filter
    (fun v ↦ v ∈ innerVertices T (ballVertices T i₀ (n + 1)))

private lemma mem_innerBallFinset {T : AbstractSimplicialComplex V} {D : ℕ}
    {hT : IsInfiniteSurfaceTriangulation T D} {i₀ v : V} {n : ℕ} :
    v ∈ innerBallFinset T hT i₀ n ↔
      v ∈ ballFinset T hT i₀ (n + 1) ∧
        v ∈ innerVertices T (ballVertices T i₀ (n + 1)) := by
  classical
  change v ∈ (ballFinset T hT i₀ (n + 1)).filter _ ↔ _
  exact Finset.mem_filter

private lemma mem_ballFinset_of_mem_innerBallFinset {T : AbstractSimplicialComplex V} {D : ℕ}
    {hT : IsInfiniteSurfaceTriangulation T D} {i₀ v : V} {n : ℕ}
    (hv : v ∈ innerBallFinset T hT i₀ n) :
    v ∈ ballFinset T hT i₀ (n + 1) :=
  (mem_innerBallFinset.mp hv).1

private lemma mem_innerBallFinset_of_mem_ballVertices {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {i₀ v : V} {n : ℕ}
    (hv : v ∈ ballVertices T i₀ n) :
    v ∈ innerBallFinset T hT i₀ n :=
  mem_innerBallFinset.mpr ⟨mem_ballFinset_iff.mpr (ballVertices_mono i₀ (Nat.le_succ n) hv),
    ballVertices_subset_innerVertices hT i₀ n hv⟩

private lemma innerBallFinset_subset_ballFinset_add_three {T : AbstractSimplicialComplex V}
    {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D) (i₀ : V) (n : ℕ) :
    innerBallFinset T hT i₀ n ⊆ ballFinset T hT i₀ (n + 3) := fun _ hv ↦
  mem_ballFinset_iff.mpr (ballVertices_mono i₀ (by omega)
    (mem_ballFinset_iff.mp (mem_ballFinset_of_mem_innerBallFinset hv)))

private lemma eventually_mem_innerBallFinset (T : AbstractSimplicialComplex V) {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (i₀ i : V) :
    ∀ᶠ n in Filter.atTop, i ∈ innerBallFinset T hT i₀ n :=
  Filter.eventually_atTop.mpr ⟨T.oneSkeleton.dist i₀ i, fun _ hn ↦
    mem_innerBallFinset_of_mem_ballVertices hT (by rwa [mem_ballVertices_iff])⟩

private lemma abs_extend_le {S : Finset V} {w : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ j : S, |w j| ≤ C) (v : V) :
    |Function.extend Subtype.val w 0 v| ≤ C := by
  classical
  by_cases hv : v ∈ S
  · rw [Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩]
    exact hw ⟨v, hv⟩
  · rw [Function.extend_apply' (f := Subtype.val) w 0 v
        (by rintro ⟨⟨j, hj⟩, rfl⟩; exact hv hj),
      Pi.zero_apply, abs_zero]
    exact hC

private lemma abs_extend_le_of_mem_ball {S : Finset V} {w₀ : S → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hw₀ : w₀ ∈ Metric.ball (0 : S → ℝ) δ₀) (v : V) :
    |Function.extend Subtype.val w₀ 0 v| ≤ δ₀ := by
  rw [Metric.mem_ball, dist_zero_right] at hw₀
  refine abs_extend_le hδ₀.le (fun j ↦ ?_) v
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm w₀ j).trans hw₀.le

/-- Pulls back smoothness (`ContDiffAt`) of a zero-extended finite-dimensional functional along a
finset inclusion `S₁ ⊆ S₂`. -/
private lemma contDiffAt_extend_comp_subset {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    (F : (V → ℝ) → ℝ) (w₀ : S₁ → ℝ) {n : ℕ∞ω}
    (hF : ∀ w₂ : S₂ → ℝ,
      Function.extend Subtype.val w₂ 0 = Function.extend Subtype.val w₀ 0 →
      ContDiffAt ℝ n (fun w : S₂ → ℝ ↦ F (Function.extend Subtype.val w 0)) w₂) :
    ContDiffAt ℝ n (fun w : S₁ → ℝ ↦ F (Function.extend Subtype.val w 0)) w₀ := by
  classical
  let ι : (S₁ → ℝ) → (S₂ → ℝ) := fun w v ↦ if h : v.1 ∈ S₁ then w ⟨v.1, h⟩ else 0
  have hι_ext : ∀ w : S₁ → ℝ,
      Function.extend Subtype.val (ι w) 0 = Function.extend Subtype.val w 0 := by
    intro w
    ext x
    by_cases hx₁ : x ∈ S₁
    · have hx₂ : x ∈ S₂ := hsub hx₁
      rw [Subtype.val_injective.extend_apply (ι w) 0 ⟨x, hx₂⟩,
        Subtype.val_injective.extend_apply w 0 ⟨x, hx₁⟩]
      simp [ι, hx₁]
    · by_cases hx₂ : x ∈ S₂
      · rw [Subtype.val_injective.extend_apply (ι w) 0 ⟨x, hx₂⟩,
          Function.extend_apply' (f := Subtype.val) w 0 x
            (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx₁ hy),
          Pi.zero_apply]
        simp [ι, hx₁]
      · rw [Function.extend_apply' (f := Subtype.val) (ι w) 0 x
            (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx₂ hy),
          Function.extend_apply' (f := Subtype.val) w 0 x
            (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx₁ hy)]
  have hι_cd : ContDiff ℝ n ι := by
    refine contDiff_pi.mpr fun v ↦ ?_
    by_cases hv : v.1 ∈ S₁
    · have heq : (fun w : S₁ → ℝ ↦ ι w v) = fun w ↦ w ⟨v.1, hv⟩ := by
        ext w; simp [ι, hv]
      rw [heq]
      exact contDiff_apply ℝ (fun _ : S₁ ↦ ℝ) ⟨v.1, hv⟩
    · have heq : (fun w : S₁ → ℝ ↦ ι w v) = fun _ ↦ 0 := by
        ext w; simp [ι, hv]
      rw [heq]
      exact contDiff_const
  refine ((hF (ι w₀) (hι_ext w₀)).comp w₀ hι_cd.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hι_ext w]

private lemma triAngle_conformalScale_congr (l₀ : V → V → ℝ) {w₁ w₂ : V → ℝ} {a b c : V}
    (ha : w₁ a = w₂ a) (hb : w₁ b = w₂ b) (hc : w₁ c = w₂ c) :
    triAngle (conformalScale w₁ l₀) a b c = triAngle (conformalScale w₂ l₀) a b c := by
  rw [triAngle_def, triAngle_def, triCosAngle_def, triCosAngle_def,
    conformalScale_apply, conformalScale_apply, conformalScale_apply,
    conformalScale_apply, conformalScale_apply, conformalScale_apply, ha, hb, hc]

private lemma discreteCurvature_conformalScale_congr (T : AbstractSimplicialComplex V)
    (l₀ : V → V → ℝ) {w₁ w₂ : V → ℝ} {a : V} (ha : w₁ a = w₂ a)
    (hadj : ∀ b : V, T.oneSkeleton.Adj a b → w₁ b = w₂ b) :
    discreteCurvature T (conformalScale w₁ l₀) a =
      discreteCurvature T (conformalScale w₂ l₀) a := by
  rw [discreteCurvature_def, discreteCurvature_def]
  congr 2
  exact finsum_congr fun p ↦
    triAngle_conformalScale_congr l₀ ha (hadj p.1.1 p.2.adj_12) (hadj p.1.2 p.2.adj_13)

/-- Two-ball locality of the Euclidean combinatorial Calabi flow operator: at vertex `i`,
`euclidCurvatureFlowRHS T l₀ w i` depends only on the values of `w` at `i` and at vertices within
combinatorial distance at most `2` from `i`. -/
theorem euclidCurvatureFlowRHS_congr_two_ball (T : AbstractSimplicialComplex V)
    (l₀ : V → V → ℝ) {w₁ w₂ : V → ℝ} {i : V} (hi : w₁ i = w₂ i)
    (hstar : ∀ j : V, T.oneSkeleton.Adj i j →
      w₁ j = w₂ j ∧ ∀ k : V, T.oneSkeleton.Adj j k → w₁ k = w₂ k) :
    euclidCurvatureFlowRHS T l₀ w₁ i = euclidCurvatureFlowRHS T l₀ w₂ i := by
  rw [euclidCurvatureFlowRHS_def, euclidCurvatureFlowRHS_def]
  refine finsum_congr fun j ↦ ?_
  have hcot : cotanWeight T (conformalScale w₁ l₀) i j.1 =
      cotanWeight T (conformalScale w₂ l₀) i j.1 := by
    rw [cotanWeight_def, cotanWeight_def]
    congr 1
    exact finsum_congr fun k ↦
      congrArg Real.cot
        (triAngle_conformalScale_congr l₀ (hstar k.1 k.2.adj_13).1 hi (hstar j.1 j.2).1)
  have hKi : discreteCurvature T (conformalScale w₁ l₀) i =
      discreteCurvature T (conformalScale w₂ l₀) i :=
    discreteCurvature_conformalScale_congr T l₀ hi fun b hb ↦ (hstar b hb).1
  have hKj : discreteCurvature T (conformalScale w₁ l₀) j.1 =
      discreteCurvature T (conformalScale w₂ l₀) j.1 :=
    discreteCurvature_conformalScale_congr T l₀ (hstar j.1 j.2).1 (hstar j.1 j.2).2
  rw [hcot, hKj, hKi]

private lemma euclidCurvatureFlowRHS_congr_ballFinset {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) (i₀ i : V)
    {w₁ w₂ : V → ℝ}
    (hw : ∀ v ∈ ballFinset T hT i₀ (T.oneSkeleton.dist i₀ i + 2), w₁ v = w₂ v) :
    euclidCurvatureFlowRHS T l₀ w₁ i = euclidCurvatureFlowRHS T l₀ w₂ i := by
  have h2 := mem_ballFinset_two_ball hT (i₀ := i₀) (i := i)
    (mem_ballFinset_iff.mpr (mem_ballVertices_iff.mpr le_rfl))
  exact euclidCurvatureFlowRHS_congr_two_ball T l₀ (hw i h2.1)
    fun j hij ↦ ⟨hw j (h2.2 j hij).1, fun k hjk ↦ hw k ((h2.2 j hij).2 k hjk)⟩

private lemma hyperTriAngle_conformalScale_congr (d₀ : V → V → ℝ) {w₁ w₂ : V → ℝ} {a b c : V}
    (ha : w₁ a = w₂ a) (hb : w₁ b = w₂ b) (hc : w₁ c = w₂ c) :
    hyperTriAngle (hyperConformalScale w₁ d₀) a b c =
      hyperTriAngle (hyperConformalScale w₂ d₀) a b c := by
  rw [hyperTriAngle_def, hyperTriAngle_def, hyperTriCosAngle_def, hyperTriCosAngle_def,
    hyperConformalScale_apply, hyperConformalScale_apply, hyperConformalScale_apply,
    hyperConformalScale_apply, hyperConformalScale_apply, hyperConformalScale_apply, ha, hb, hc]

private lemma hyperHalfAngleDiff_conformalScale_congr (d₀ : V → V → ℝ) {w₁ w₂ : V → ℝ}
    {a b c : V} (ha : w₁ a = w₂ a) (hb : w₁ b = w₂ b) (hc : w₁ c = w₂ c) :
    hyperHalfAngleDiff (hyperConformalScale w₁ d₀) a b c =
      hyperHalfAngleDiff (hyperConformalScale w₂ d₀) a b c := by
  rw [hyperHalfAngleDiff_def, hyperHalfAngleDiff_def,
    hyperTriAngle_conformalScale_congr d₀ ha hb hc,
    hyperTriAngle_conformalScale_congr d₀ hb hc ha,
    hyperTriAngle_conformalScale_congr d₀ hc ha hb]

private lemma hyperCurvature_conformalScale_congr (T : AbstractSimplicialComplex V)
    (d₀ : V → V → ℝ) {w₁ w₂ : V → ℝ} {a : V} (ha : w₁ a = w₂ a)
    (hadj : ∀ b : V, T.oneSkeleton.Adj a b → w₁ b = w₂ b) :
    hyperCurvature T (hyperConformalScale w₁ d₀) a =
      hyperCurvature T (hyperConformalScale w₂ d₀) a := by
  rw [hyperCurvature_def, hyperCurvature_def]
  congr 2
  exact finsum_congr fun p ↦
    hyperTriAngle_conformalScale_congr d₀ ha (hadj p.1.1 p.2.adj_12) (hadj p.1.2 p.2.adj_13)

/-- Two-ball locality of the hyperbolic combinatorial Calabi flow operator: at vertex `i`,
`hyperCurvatureFlowRHS T d₀ w i` depends only on the values of `w` at `i` and at vertices within
combinatorial distance at most `2` from `i`. -/
theorem hyperCurvatureFlowRHS_congr_two_ball (T : AbstractSimplicialComplex V)
    (d₀ : V → V → ℝ) {w₁ w₂ : V → ℝ} {i : V} (hi : w₁ i = w₂ i)
    (hstar : ∀ j : V, T.oneSkeleton.Adj i j →
      w₁ j = w₂ j ∧ ∀ k : V, T.oneSkeleton.Adj j k → w₁ k = w₂ k) :
    hyperCurvatureFlowRHS T d₀ w₁ i = hyperCurvatureFlowRHS T d₀ w₂ i := by
  rw [hyperCurvatureFlowRHS_def, hyperCurvatureFlowRHS_def]
  have hKi : hyperCurvature T (hyperConformalScale w₁ d₀) i =
      hyperCurvature T (hyperConformalScale w₂ d₀) i :=
    hyperCurvature_conformalScale_congr T d₀ hi fun b hb ↦ (hstar b hb).1
  have hB : ∀ j : V, T.oneSkeleton.Adj i j →
      hyperEdgeWeightB T (hyperConformalScale w₁ d₀) i j =
        hyperEdgeWeightB T (hyperConformalScale w₂ d₀) i j := by
    intro j hij
    rw [hyperEdgeWeightB_def, hyperEdgeWeightB_def,
      hyperConformalScale_apply, hyperConformalScale_apply, hi, (hstar j hij).1]
    congr 1
    exact finsum_congr fun k ↦
      congrArg Real.tan
        (hyperHalfAngleDiff_conformalScale_congr d₀ hi (hstar j hij).1 (hstar k.1 k.2.adj_13).1)
  have hA : hyperAreaWeightA T (hyperConformalScale w₁ d₀) i =
      hyperAreaWeightA T (hyperConformalScale w₂ d₀) i := by
    rw [hyperAreaWeightA_def, hyperAreaWeightA_def]
    refine finsum_congr fun j ↦ ?_
    rw [hyperConformalScale_apply, hyperConformalScale_apply, hi, (hstar j.1 j.2).1]
    congr 1
    exact finsum_congr fun k ↦
      congrArg Real.tan
        (hyperHalfAngleDiff_conformalScale_congr d₀ hi (hstar j.1 j.2).1
          (hstar k.1 k.2.adj_13).1)
  have hsum : (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        hyperEdgeWeightB T (hyperConformalScale w₁ d₀) i j.1 *
          (hyperCurvature T (hyperConformalScale w₁ d₀) j.1 -
            hyperCurvature T (hyperConformalScale w₁ d₀) i)) =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        hyperEdgeWeightB T (hyperConformalScale w₂ d₀) i j.1 *
          (hyperCurvature T (hyperConformalScale w₂ d₀) j.1 -
            hyperCurvature T (hyperConformalScale w₂ d₀) i) :=
    finsum_congr fun j ↦ by
      rw [hB j.1 j.2,
        hyperCurvature_conformalScale_congr T d₀ (hstar j.1 j.2).1 (hstar j.1 j.2).2, hKi]
  rw [hsum, hA, hKi]

private lemma hyperCurvatureFlowRHS_congr_ballFinset {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) (i₀ i : V)
    {w₁ w₂ : V → ℝ}
    (hw : ∀ v ∈ ballFinset T hT i₀ (T.oneSkeleton.dist i₀ i + 2), w₁ v = w₂ v) :
    hyperCurvatureFlowRHS T d₀ w₁ i = hyperCurvatureFlowRHS T d₀ w₂ i := by
  have h2 := mem_ballFinset_two_ball hT (i₀ := i₀) (i := i)
    (mem_ballFinset_iff.mpr (mem_ballVertices_iff.mpr le_rfl))
  exact hyperCurvatureFlowRHS_congr_two_ball T d₀ (hw i h2.1)
    fun j hij ↦ ⟨hw j (h2.2 j hij).1, fun k hjk ↦ hw k ((h2.2 j hij).2 k hjk)⟩

/-! ### 2. Shared Exhaustion-ODE, Uniform $C^2$ Estimate, and Diagonal Limit Engine -/

/-- Shared finite-exhaustion, Arzelà–Ascoli diagonal limit, and coordinate-wise $C^\infty$
bootstrap engine for two-ball-local curvature flows on infinitely triangulated surfaces. -/
private theorem exists_flow_of_local_estimates {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D)
    {δ₀ T_end M₁ M₂ : ℝ} (hδ₀ : 0 < δ₀) (hT_end : 0 < T_end) (hM₁ : 0 ≤ M₁)
    (F : (V → ℝ) → V → ℝ) (hMT : M₁ * T_end ≤ δ₀ / 2)
    (hF_local : ∀ (i₀ i : V) (w₁ w₂ : V → ℝ),
      (∀ v ∈ ballFinset T hT i₀ (T.oneSkeleton.dist i₀ i + 2), w₁ v = w₂ v) →
      F w₁ i = F w₂ i)
    (hF_cd_two_ball : ∀ (S : Finset V) (i : V), i ∈ S →
      (∀ j : V, T.oneSkeleton.Adj i j → j ∈ S ∧ ∀ k : V, T.oneSkeleton.Adj j k → k ∈ S) →
      ∀ w₀ : S → ℝ, (∀ v : V, |Function.extend Subtype.val w₀ 0 v| ≤ δ₀) →
      ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
        (fun w : S → ℝ ↦ F (Function.extend Subtype.val w 0) i) w₀)
    (hF_bound : ∀ u : V → ℝ, (∀ v : V, |u v| ≤ δ₀) → ∀ i : V, |F u i| ≤ M₁)
    (hF_snd_bound : ∀ (u : ℝ → V → ℝ) (S_act : Set V) (t₀ : ℝ), t₀ ∈ Icc 0 T_end →
      (∀ v : V, |u t₀ v| ≤ δ₀) →
      (∀ v ∈ S_act, ∀ t ∈ Icc 0 T_end,
        HasDerivWithinAt (fun τ ↦ u τ v) (F (u t) v) (Icc 0 T_end) t) →
      (∀ v ∉ S_act, ∀ t ∈ Icc 0 T_end, u t v = 0) →
      ∀ i : V, ∃ u''_i : ℝ,
        HasDerivWithinAt (fun t ↦ derivWithin (fun τ ↦ u τ i) (Icc 0 T_end) t)
          u''_i (Icc 0 T_end) t₀ ∧
        |derivWithin (fun t ↦ derivWithin (fun τ ↦ u τ i) (Icc 0 T_end) t)
          (Icc 0 T_end) t₀| ≤ M₂) :
    ∃ u : ℝ → V → ℝ,
      (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧
      (∀ i : V, u 0 i = 0) ∧
      (∀ t ∈ Icc 0 T_end, ∀ i : V, |u t i| ≤ M₁ * t) ∧
      (∀ t ∈ Icc 0 T_end, ∀ i : V, |u t i| ≤ δ₀ / 2) ∧
      (∀ t ∈ Icc 0 T_end, linfNorm (u t) ≤ δ₀ / 2) ∧
      (∀ t ∈ Icc 0 T_end, ∀ i : V,
        HasDerivWithinAt (fun s ↦ u s i) (F (u t) i) (Icc 0 T_end) t) := by
  have : Nonempty V := hT.nonempty
  have : Countable V := countable_of_infiniteSurface hT
  obtain ⟨i₀⟩ := hT.nonempty
  have huniq : UniqueDiffOn ℝ (Icc 0 T_end) := uniqueDiffOn_Icc hT_end
  have hfin : ∀ n : ℕ, ∃ u : ℝ → V → ℝ,
      (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧
      (∀ i : V, u 0 i = 0) ∧
      (∀ t ∈ Icc 0 T_end, ∀ i : V, |u t i| ≤ M₁ * t) ∧
      (∀ i ∈ innerBallFinset T hT i₀ n, ∀ t ∈ Icc 0 T_end,
        HasDerivWithinAt (fun s ↦ u s i) (F (u t) i) (Icc 0 T_end) t) ∧
      (∀ i ∉ innerBallFinset T hT i₀ n, ∀ t : ℝ, u t i = 0) := by
    intro n
    let S₁ := innerBallFinset T hT i₀ n
    let S₂ := ballFinset T hT i₀ (n + 3)
    have hsub : S₁ ⊆ S₂ := innerBallFinset_subset_ballFinset_add_three hT i₀ n
    refine exists_finite_ball_ode_solution S₁ hδ₀ hT_end hM₁ hMT F
      (fun w₀ hw₀ i ↦ ?_) (fun w hw i ↦ ?_)
    · have hi_ball : i.1 ∈ ballFinset T hT i₀ (n + 1) :=
        mem_ballFinset_of_mem_innerBallFinset i.2
      have h2 := mem_ballFinset_two_ball hT hi_ball
      refine contDiffAt_extend_comp_subset hsub (fun u ↦ F u i.1) w₀ fun w₂ hw₂ ↦ ?_
      refine hF_cd_two_ball S₂ i.1 h2.1 h2.2 w₂ fun v ↦ ?_
      rw [hw₂]
      exact abs_extend_le_of_mem_ball hδ₀ hw₀ v
    · refine hF_bound (Function.extend Subtype.val w 0) (fun v ↦ ?_) i.1
      exact abs_extend_le hδ₀.le (fun j ↦ (hw j).trans (by linarith)) v
  let u_seq : ℕ → ℝ → V → ℝ := fun n ↦ (hfin n).choose
  let du_seq : ℕ → ℝ → V → ℝ := fun n t i ↦
    derivWithin (fun s ↦ u_seq n s i) (Icc 0 T_end) t
  have hu_init : ∀ n i, u_seq n 0 i = 0 := fun n ↦ (hfin n).choose_spec.2.1
  have hu_lin : ∀ n, ∀ t ∈ Icc 0 T_end, ∀ i : V, |u_seq n t i| ≤ M₁ * t :=
    fun n ↦ (hfin n).choose_spec.2.2.1
  have hu_act : ∀ n, ∀ i ∈ innerBallFinset T hT i₀ n, ∀ t ∈ Icc 0 T_end,
      HasDerivWithinAt (fun s ↦ u_seq n s i) (F (u_seq n t) i) (Icc 0 T_end) t :=
    fun n ↦ (hfin n).choose_spec.2.2.2.1
  have hu_inact : ∀ n, ∀ i ∉ innerBallFinset T hT i₀ n, ∀ t : ℝ, u_seq n t i = 0 :=
    fun n ↦ (hfin n).choose_spec.2.2.2.2
  have hu_bound : ∀ n i, ∀ t ∈ Icc 0 T_end, |u_seq n t i| ≤ δ₀ / 2 := fun n i t ht ↦
    (hu_lin n t ht i).trans ((mul_le_mul_of_nonneg_left ht.2 hM₁).trans hMT)
  have hu_le_δ₀ : ∀ n, ∀ t ∈ Icc 0 T_end, ∀ v : V, |u_seq n t v| ≤ δ₀ := fun n t ht v ↦
    (hu_bound n v t ht).trans (by linarith)
  have hdu_mem : ∀ n, ∀ i ∈ innerBallFinset T hT i₀ n, ∀ t ∈ Icc 0 T_end,
      du_seq n t i = F (u_seq n t) i := fun n i hi t ht ↦
    (hu_act n i hi t ht).derivWithin (huniq t ht)
  have hderiv_and_bd : ∀ n i, ∀ t ∈ Icc 0 T_end,
      HasDerivWithinAt (fun s ↦ u_seq n s i) (du_seq n t i) (Icc 0 T_end) t ∧
        |du_seq n t i| ≤ M₁ := by
    intro n i t ht
    by_cases hi : i ∈ innerBallFinset T hT i₀ n
    · have heq := hdu_mem n i hi t ht
      exact ⟨heq ▸ hu_act n i hi t ht,
        heq ▸ hF_bound (u_seq n t) (hu_le_δ₀ n t ht) i⟩
    · have h0 : HasDerivWithinAt (fun s ↦ u_seq n s i) 0 (Icc 0 T_end) t :=
        (hasDerivWithinAt_const t (Icc 0 T_end) (0 : ℝ)).congr
          (fun τ _ ↦ hu_inact n i hi τ) (hu_inact n i hi t)
      have heq : du_seq n t i = 0 := h0.derivWithin (huniq t ht)
      exact ⟨heq ▸ h0, by rw [heq, abs_zero]; exact hM₁⟩
  have hdu_lip : ∀ n i, ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
      |du_seq n s i - du_seq n t i| ≤ M₂ * |s - t| := by
    intro n i
    have hsnd : ∀ t₀ ∈ Icc 0 T_end,
        HasDerivWithinAt (fun t ↦ du_seq n t i)
          (derivWithin (fun t ↦ du_seq n t i) (Icc 0 T_end) t₀) (Icc 0 T_end) t₀ ∧
        |derivWithin (fun t ↦ du_seq n t i) (Icc 0 T_end) t₀| ≤ M₂ := by
      intro t₀ ht₀
      obtain ⟨u''_i, hder2, hbd2⟩ := hF_snd_bound (u_seq n)
        (innerBallFinset T hT i₀ n : Set V) t₀ ht₀ (hu_le_δ₀ n t₀ ht₀)
        (fun v hv t ht ↦ hu_act n v (Finset.mem_coe.mp hv) t ht)
        (fun v hv t _ ↦ hu_inact n v (fun h ↦ hv (Finset.mem_coe.mpr h)) t) i
      exact ⟨(hder2.derivWithin (huniq t₀ ht₀)) ▸ hder2, hbd2⟩
    exact lipschitz_on_Icc_of_hasDerivWithinAt_bound
      (fun t ht ↦ (hsnd t ht).1) (fun t ht ↦ (hsnd t ht).2)
  obtain ⟨φ, u_lim, du_lim, hφ, hu_unif, hdu_unif, hu_lim_half, -, -, hlim_deriv⟩ :=
    exists_diagonal_subseq_tendstoUniformly hT_end.le u_seq du_seq hu_bound
      (fun n i t ht ↦ (hderiv_and_bd n i t ht).1)
      (fun n i t ht ↦ (hderiv_and_bd n i t ht).2) hdu_lip
  have hu_lim_init : ∀ i : V, u_lim 0 i = 0 := fun i ↦
    eq_of_tendstoUniformlyOn_apply (g := fun t ↦ u_lim t i) (t := 0) (hu_unif i)
      ⟨le_rfl, hT_end.le⟩ fun n ↦ hu_init (φ n) i
  have hu_lim_lin : ∀ t ∈ Icc 0 T_end, ∀ i : V, |u_lim t i| ≤ M₁ * t := fun t ht i ↦
    le_of_tendsto ((continuous_abs.tendsto (u_lim t i)).comp ((hu_unif i).tendsto_at ht))
      (Filter.Eventually.of_forall fun n ↦ hu_lin (φ n) t ht i)
  have hu_lim_norm : ∀ t ∈ Icc 0 T_end, linfNorm (u_lim t) ≤ δ₀ / 2 := fun t ht ↦
    linfNorm_le_of_forall_abs_le fun i ↦ hu_lim_half i t ht
  have hlocal_cd : ∀ i : V, ∀ t ∈ Icc 0 T_end,
      let S_i := ballFinset T hT i₀ (T.oneSkeleton.dist i₀ i + 2)
      ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
        (fun w : S_i → ℝ ↦ F (Function.extend Subtype.val w 0) i)
        (fun j : S_i ↦ u_lim t j.1) := by
    intro i t ht S_i
    have h2 := mem_ballFinset_two_ball hT (i₀ := i₀) (i := i)
      (mem_ballFinset_iff.mpr (mem_ballVertices_iff.mpr le_rfl))
    refine hF_cd_two_ball S_i i h2.1 h2.2 (fun j : S_i ↦ u_lim t j.1) fun v ↦ ?_
    exact abs_extend_le hδ₀.le (fun j ↦ (hu_lim_half j.1 t ht).trans (by linarith)) v
  have hdu_lim_eq : ∀ i : V, ∀ t ∈ Icc 0 T_end, du_lim t i = F (u_lim t) i := by
    intro i t ht
    let S_i := ballFinset T hT i₀ (T.oneSkeleton.dist i₀ i + 2)
    have hcont : ContinuousAt
        (fun w : S_i → ℝ ↦ F (Function.extend Subtype.val w 0) i)
        (fun j : S_i ↦ u_lim t j.1) :=
      ((hlocal_cd i t ht).differentiableAt (by simp)).continuousAt
    have hevent : ∀ᶠ n in Filter.atTop, du_seq (φ n) t i = F (u_seq (φ n) t) i :=
      (hφ.tendsto_atTop.eventually (eventually_mem_innerBallFinset T hT i₀ i)).mono
        fun n hn ↦ hdu_mem (φ n) i hn t ht
    exact limit_eq_local_rhs S_i (hF_local i₀ i) hcont hevent
      (fun j _ ↦ (hu_unif j).tendsto_at ht) ((hdu_unif i).tendsto_at ht)
  have hode_lim : ∀ i : V, ∀ t ∈ Icc 0 T_end,
      HasDerivWithinAt (fun s ↦ u_lim s i) (F (u_lim t) i) (Icc 0 T_end) t :=
    fun i t ht ↦ (hdu_lim_eq i t ht) ▸ hlim_deriv i t ht
  have hcd_lim : ∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u_lim t i) (Icc 0 T_end) :=
    contDiffOn_infty_of_local_rhs hT_end.le F u_lim hode_lim fun i ↦
      ⟨ballFinset T hT i₀ (T.oneSkeleton.dist i₀ i + 2),
        hF_local i₀ i, fun t ht ↦ hlocal_cd i t ht⟩
  exact ⟨u_lim, hcd_lim, hu_lim_init, hu_lim_lin,
    fun t ht i ↦ hu_lim_half i t ht, hu_lim_norm, fun t ht i ↦ hode_lim i t ht⟩

/-! ### 3. Time-Continuity in $L^\infty(V)$ from Uniform Nondegeneracy -/

/-- Any Euclidean combinatorial Calabi flow solution on `[0, T_end]` (`0 < T_end`) whose deformed
metrics remain `ε`-uniformly nondegenerate on `[0, T_end]` satisfies the `L^∞(V)` Lipschitz
bound with constant `π D^2 cot ε` and hence belongs to `ContinuousInLInf u T_end`. -/
theorem continuousInLInf_of_euclidCalabiFlow {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} {u : ℝ → V → ℝ}
    {T_end : ℝ} (hT_end : 0 < T_end) (hu : IsEuclidCalabiFlowSolution T l₀ u T_end)
    {ε : ℝ}
    (hnd_t : ∀ t ∈ Icc 0 T_end, IsUniformlyNondegenerate T (conformalScale (u t) l₀) ε) :
    (∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
      linfNorm (fun i ↦ u t i - u s i) ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot ε * |t - s|) ∧
      ContinuousInLInf u T_end := by
  have : Nonempty V := hT.nonempty
  obtain ⟨i₀⟩ := hT.nonempty
  let C : ℝ := Real.pi * (D : ℝ) ^ 2 * Real.cot ε
  have huniq : UniqueDiffOn ℝ (Icc 0 T_end) := uniqueDiffOn_Icc hT_end
  have hder_bd : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ u s i) (derivWithin (fun s ↦ u s i) (Icc 0 T_end) t)
        (Icc 0 T_end) t ∧
      |derivWithin (fun s ↦ u s i) (Icc 0 T_end) t| ≤ C := fun t ht i ↦
    ⟨(hu.hasDerivWithinAt ht i).derivWithin (huniq t ht) ▸ hu.hasDerivWithinAt ht i,
      (abs_derivWithinAt_euclidCalabiFlow_le hT hT_end hu ht (hnd_t t ht) i).2⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hder_bd 0 ⟨le_rfl, hT_end.le⟩ i₀).2
  have hlip_pt : ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end, ∀ i : V,
      |u s i - u t i| ≤ C * |s - t| := fun s hs t ht i ↦
    lipschitz_on_Icc_of_hasDerivWithinAt_bound
      (fun τ hτ ↦ (hder_bd τ hτ i).1) (fun τ hτ ↦ (hder_bd τ hτ i).2) s hs t ht
  have hu0 : IsLInfBounded (u 0) := by
    rw [show u 0 = 0 from funext hu.init]
    exact isLInfBounded_zero
  exact ⟨fun s hs t ht ↦ linfNorm_le_of_forall_abs_le fun i ↦ hlip_pt t ht s hs i,
    continuousInLInf_of_lipschitz hT_end.le hu0 ⟨C, hC, hlip_pt⟩⟩

/-- Any hyperbolic combinatorial Calabi flow solution on `[0, T_end]` (`0 < T_end`) whose deformed
metrics remain `ε`-uniformly nondegenerate on `[0, T_end]` satisfies the `L^∞(V)` Lipschitz
bound with constant `hyperC1 ε D` and hence belongs to `ContinuousInLInf u T_end`. -/
theorem continuousInLInf_of_hyperCalabiFlow {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} {u : ℝ → V → ℝ}
    {T_end : ℝ} (hT_end : 0 < T_end) (hu : IsHyperCalabiFlowSolution T d₀ u T_end)
    {ε : ℝ}
    (hnd_t : ∀ t ∈ Icc 0 T_end,
      IsPHUniformlyNondegenerate T (hyperConformalScale (u t) d₀) ε) :
    (∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
      linfNorm (fun i ↦ u t i - u s i) ≤ hyperC1 ε D * |t - s|) ∧
      ContinuousInLInf u T_end := by
  have : Nonempty V := hT.nonempty
  obtain ⟨i₀⟩ := hT.nonempty
  let C : ℝ := hyperC1 ε D
  have huniq : UniqueDiffOn ℝ (Icc 0 T_end) := uniqueDiffOn_Icc hT_end
  have hder_bd : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ u s i) (derivWithin (fun s ↦ u s i) (Icc 0 T_end) t)
        (Icc 0 T_end) t ∧
      |derivWithin (fun s ↦ u s i) (Icc 0 T_end) t| ≤ C := fun t ht i ↦
    ⟨(hu.hasDerivWithinAt ht i).derivWithin (huniq t ht) ▸ hu.hasDerivWithinAt ht i,
      (abs_derivWithinAt_hyperCalabiFlow_le hT hT_end hu ht (hnd_t t ht) i).2⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hder_bd 0 ⟨le_rfl, hT_end.le⟩ i₀).2
  have hlip_pt : ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end, ∀ i : V,
      |u s i - u t i| ≤ C * |s - t| := fun s hs t ht i ↦
    lipschitz_on_Icc_of_hasDerivWithinAt_bound
      (fun τ hτ ↦ (hder_bd τ hτ i).1) (fun τ hτ ↦ (hder_bd τ hτ i).2) s hs t ht
  have hu0 : IsLInfBounded (u 0) := by
    rw [show u 0 = 0 from funext hu.init]
    exact isLInfBounded_zero
  exact ⟨fun s hs t ht ↦ linfNorm_le_of_forall_abs_le fun i ↦ hlip_pt t ht s hs i,
    continuousInLInf_of_lipschitz hT_end.le hu0 ⟨C, hC, hlip_pt⟩⟩

/-! ### 4. Euclidean Combinatorial Calabi Flow Short-Time Existence -/

/-- Positivity of the Euclidean short-time existence horizon `euclidExistenceTime ε D` for any
`ε`-uniformly nondegenerate PL metric on an infinite triangulated surface of degree bound `D`. -/
theorem euclidExistenceTime_pos_of_nondegenerate {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T l₀ ε) :
    0 < euclidExistenceTime ε D := by
  have hε_le : ε ≤ Real.pi / 3 := hT.epsilon_le_pi_div_three hl₀ hnd
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  exact euclidExistenceTime_pos hnd.1 (by linarith [Real.pi_pos]) hD

/-- Short-time existence and $L^\infty(V)$ time-continuity for the Euclidean combinatorial Calabi
flow on an infinitely triangulated surface of bounded vertex degree `D` starting from an
`ε`-uniformly nondegenerate PL metric `l₀`, on `[0, euclidExistenceTime ε D]`. -/
theorem exists_euclidCalabiFlow_shortTime {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T l₀ ε) :
    ∃ u : ℝ → V → ℝ,
      IsEuclidCalabiFlowSolution T l₀ u (euclidExistenceTime ε D) ∧
        (∀ t ∈ Icc 0 (euclidExistenceTime ε D),
          ∀ i : V, |u t i| ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot (ε / 2) * t) ∧
        (∀ t ∈ Icc 0 (euclidExistenceTime ε D),
          linfNorm (u t) ≤ euclidDelta0 ε / 2) ∧
        (∀ t ∈ Icc 0 (euclidExistenceTime ε D),
          IsUniformlyNondegenerate T (conformalScale (u t) l₀) (ε / 2)) ∧
        (∀ s ∈ Icc 0 (euclidExistenceTime ε D),
          ∀ t ∈ Icc 0 (euclidExistenceTime ε D),
            linfNorm (fun i ↦ u t i - u s i) ≤
              Real.pi * (D : ℝ) ^ 2 * Real.cot (ε / 2) * |t - s|) ∧
        ContinuousInLInf u (euclidExistenceTime ε D) := by
  have hε : 0 < ε := hnd.1
  have hε_le : ε ≤ Real.pi / 3 := hT.epsilon_le_pi_div_three hl₀ hnd
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have hδ₀ : 0 < euclidDelta0 ε := euclidDelta0_pos hε
  have hT₁ : 0 < euclidExistenceTime ε D :=
    euclidExistenceTime_pos_of_nondegenerate hT hl₀ hnd
  have hcot : 0 < Real.cot (ε / 2) :=
    cot_pos_of_pos_lt_pi_div_two (half_pos hε) (by linarith [Real.pi_pos])
  have hM₁ : 0 ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot (ε / 2) := by
    have := Real.pi_pos; positivity
  have hMT : Real.pi * (D : ℝ) ^ 2 * Real.cot (ε / 2) * euclidExistenceTime ε D ≤
      euclidDelta0 ε / 2 :=
    (pi_mul_sq_mul_cot_mul_euclidExistenceTime hε (by linarith [Real.pi_pos]) hD).le
  obtain ⟨u, hu_cd, hu_init, hu_lin, hu_half, hu_norm, hu_ode⟩ :=
    exists_flow_of_local_estimates (M₂ := euclidC2 (ε / 2) D) hT hδ₀ hT₁ hM₁
      (euclidCurvatureFlowRHS T l₀) hMT
      (fun i₀ i _ _ hw ↦ euclidCurvatureFlowRHS_congr_ballFinset hT l₀ i₀ i hw)
      (fun S i hi h2 w₀ hw₀ ↦
        contDiffAt_euclidCurvatureFlowRHS hT hl₀.symm hi h2
          (isStarAdmissible_of_le_euclidDelta0 hl₀ hnd hw₀ i)
          (fun j _ ↦ isStarAdmissible_of_le_euclidDelta0 hl₀ hnd hw₀ j))
      (fun w hw i ↦
        let ⟨hPL, hND⟩ := isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0 hl₀ hnd hw
        abs_euclidCurvatureFlowRHS_le hT l₀ hPL hND i)
      (fun w S_act t₀ ht₀ hw₀ hact hinact i ↦
        let ⟨hPL, hND⟩ := isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0 hl₀ hnd hw₀
        euclid_higherDer_bounds_of_activeSet hT hl₀ (uniqueDiffOn_Icc hT₁) ht₀ hPL hND S_act
          hact hinact i)
  have hPL_ND : ∀ t ∈ Icc 0 (euclidExistenceTime ε D),
      IsPLMetric T (conformalScale (u t) l₀) ∧
        IsUniformlyNondegenerate T (conformalScale (u t) l₀) (ε / 2) := fun t ht ↦
    isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0 hl₀ hnd
      fun i ↦ (hu_half t ht i).trans (by linarith)
  have hu_sol : IsEuclidCalabiFlowSolution T l₀ u (euclidExistenceTime ε D) :=
    isEuclidCalabiFlowSolution_iff.mpr ⟨hu_cd, hu_init, fun t ht ↦ (hPL_ND t ht).1, hu_ode⟩
  have hcont := continuousInLInf_of_euclidCalabiFlow hT hT₁ hu_sol fun t ht ↦ (hPL_ND t ht).2
  exact ⟨u, hu_sol, hu_lin, hu_norm, fun t ht ↦ (hPL_ND t ht).2, hcont.1, hcont.2⟩

/-! ### 5. Hyperbolic Combinatorial Calabi Flow Short-Time Existence -/

/-- Positivity of the hyperbolic short-time existence horizon `hyperExistenceTime ε D` for any
`ε`-uniformly nondegenerate PH metric on an infinite triangulated surface of degree bound `D`. -/
theorem hyperExistenceTime_pos_of_nondegenerate {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε : ℝ} (hnd : IsPHUniformlyNondegenerate T d₀ ε) :
    0 < hyperExistenceTime ε D := by
  have hε : 0 < ε := (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hε_lt : ε < Real.pi / 3 := hyper_epsilon_lt_pi_div_three hT hd₀ hnd
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  exact hyperExistenceTime_pos hε (by linarith [Real.pi_pos]) hD

/-- Short-time existence and $L^\infty(V)$ time-continuity for the hyperbolic combinatorial Calabi
flow on an infinitely triangulated surface of bounded vertex degree `D` starting from an
`ε`-uniformly nondegenerate PH metric `d₀`, on `[0, hyperExistenceTime ε D]`. -/
theorem exists_hyperCalabiFlow_shortTime {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε : ℝ} (hnd : IsPHUniformlyNondegenerate T d₀ ε) :
    ∃ u : ℝ → V → ℝ,
      IsHyperCalabiFlowSolution T d₀ u (hyperExistenceTime ε D) ∧
        (∀ t ∈ Icc 0 (hyperExistenceTime ε D),
          ∀ i : V, |u t i| ≤ hyperC1 (ε / 2) D * t) ∧
        (∀ t ∈ Icc 0 (hyperExistenceTime ε D),
          linfNorm (u t) ≤ hyperDelta0 ε / 2) ∧
        (∀ t ∈ Icc 0 (hyperExistenceTime ε D),
          IsPHUniformlyNondegenerate T (hyperConformalScale (u t) d₀) (ε / 2)) ∧
        (∀ s ∈ Icc 0 (hyperExistenceTime ε D),
          ∀ t ∈ Icc 0 (hyperExistenceTime ε D),
            linfNorm (fun i ↦ u t i - u s i) ≤ hyperC1 (ε / 2) D * |t - s|) ∧
        ContinuousInLInf u (hyperExistenceTime ε D) := by
  have hε : 0 < ε := (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hε_lt : ε < Real.pi / 3 := hyper_epsilon_lt_pi_div_three hT hd₀ hnd
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have hδ₀ : 0 < hyperDelta0 ε := hyperDelta0_pos hε
  have hT₂ : 0 < hyperExistenceTime ε D :=
    hyperExistenceTime_pos_of_nondegenerate hT hd₀ hnd
  have hM₁ : 0 ≤ hyperC1 (ε / 2) D :=
    (hyperC1_pos (half_pos hε) (by linarith [Real.pi_pos]) hD).le
  have hMT : hyperC1 (ε / 2) D * hyperExistenceTime ε D ≤ hyperDelta0 ε / 2 :=
    (hyperC1_mul_hyperExistenceTime hε (by linarith [Real.pi_pos]) hD).le
  obtain ⟨u, hu_cd, hu_init, hu_lin, hu_half, hu_norm, hu_ode⟩ :=
    exists_flow_of_local_estimates (M₂ := hyperC3 (ε / 2) D) hT hδ₀ hT₂ hM₁
      (hyperCurvatureFlowRHS T d₀) hMT
      (fun i₀ i _ _ hw ↦ hyperCurvatureFlowRHS_congr_ballFinset hT d₀ i₀ i hw)
      (fun S i hi h2 w₀ hw₀ ↦
        contDiffAt_hyperCurvatureFlowRHS hT hd₀ hi h2
          (isHyperStarAdmissible_of_le_hyperDelta0 hd₀ hnd hw₀ i)
          (fun j _ ↦ isHyperStarAdmissible_of_le_hyperDelta0 hd₀ hnd hw₀ j))
      (fun w hw i ↦
        let ⟨hPH, hND⟩ :=
          isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0 hd₀ hnd hw
        abs_hyperCurvatureFlowRHS_le hT d₀ hPH hND i)
      (fun w S_act t₀ ht₀ hw₀ hact hinact i ↦
        let ⟨hPH, hND⟩ :=
          isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0 hd₀ hnd hw₀
        hyper_higherDer_bounds_of_activeSet hT d₀ (uniqueDiffOn_Icc hT₂) ht₀ hPH hND S_act
          hact hinact i)
  have hPH_ND : ∀ t ∈ Icc 0 (hyperExistenceTime ε D),
      IsPHMetric T (hyperConformalScale (u t) d₀) ∧
        IsPHUniformlyNondegenerate T (hyperConformalScale (u t) d₀) (ε / 2) := fun t ht ↦
    isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0 hd₀ hnd
      fun i ↦ (hu_half t ht i).trans (by linarith)
  have hu_sol : IsHyperCalabiFlowSolution T d₀ u (hyperExistenceTime ε D) :=
    isHyperCalabiFlowSolution_iff.mpr ⟨hu_cd, hu_init, fun t ht ↦ (hPH_ND t ht).1, hu_ode⟩
  have hcont := continuousInLInf_of_hyperCalabiFlow hT hT₂ hu_sol fun t ht ↦ (hPH_ND t ht).2
  exact ⟨u, hu_sol, hu_lin, hu_norm, fun t ht ↦ (hPH_ND t ht).2, hcont.1, hcont.2⟩

end ExistenceSection

end Papers.arxiv_2610_25745
