module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Gould, Chih-Yuan Chiu, Antoine P.
   Leeman, Kyriakos G. Vamvoudakis, Samuel Coogan, Glen Chou, "Over-Approximating Minimizer Sets
   of Constrained Convex Programs with Parametric Uncertainty via Reachability Analysis",
   arXiv:2604.27355v1, https://arxiv.org/abs/2604.27355v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27355.ProblemAndPGD
public import Papers.arxiv_2604_27355.SLSErrorSystem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed

/-!
# Smooth PGD Affine Projections, Vector/Matrix Norms, and Linearization Bounds

Formalization under standard Lean axioms of the norm inequalities, affine-constraint projection
regularity, trajectory convex-hull boundedness, smooth PGD curvature bounds, and quadratic
linearization error bounds in Sections 5.1–5.2 of `5_Methods.tex`.

## Main declarations (`namespace Papers.«arxiv-2604.27355»`)

* **Vector and matrix norms**: `vecLInfNorm`, `vecL1Norm`, `matLInfOpNorm` and comparison
  inequalities relating $\ell_\infty$, $\ell_1$, and Euclidean $\ell_2$ norms.
* **Affine-subspace projection regularity**: `IsAffineConstraint`, `isAffineConstraint_univ`,
  `isAffineConstraint_of_eq_ker_mulVec`, `metricProj_eq_starProjection_add`,
  `exists_affine_metricProj`, `contDiff_metricProj_of_isAffine`.
* **Trajectory convex hull and smooth Jacobians**: `trajConvexHull`, `isBounded_trajConvexHull`,
  `contDiff_fullPgdStep_of_isAffine`, `lipschitzOn_fderiv_fullPgdStep_of_isAffine`,
  `gradFullPgdCoord`, `trajStateControlDomain`, `exists_hessianBound_pgd`
  (`\label{Prop: Lipschitz Continuity of Gradient of PGD Dynamics}`).
* **Quadratic linearization error bounds**: `abs_linearizationError_le`,
  `abs_linearizationError_pgd_le` (`\label{Prop: Quadratic Bound on Linearization Error}`).

## Source correspondence

Read against `5_Methods.tex`:

* `\label{Eqn: Convex Hull of all Trajectories}`: `trajConvexHull`.
* `\label{Prop: Lipschitz Continuity of Gradient of PGD Dynamics}`: `isBounded_trajConvexHull`,
  `exists_hessianBound_pgd`.
* `\label{Prop: Quadratic Bound on Linearization Error}`: `abs_linearizationError_le`,
  `abs_linearizationError_pgd_le`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set TauCeti Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_27355

section NormsAndHelpers

/-- Vector $\ell_\infty$ norm $\|x\|_\infty = \sup_i |x_i|$ on finite function types `ι → ℝ`. -/
def vecLInfNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ‖x‖

lemma vecLInfNorm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) : vecLInfNorm x = ‖x‖ := rfl

@[simp] lemma vecLInfNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ vecLInfNorm x := norm_nonneg x

lemma abs_apply_le_vecLInfNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ vecLInfNorm x := norm_le_pi_norm x i

lemma vecLInfNorm_le_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    vecLInfNorm x ≤ r ↔ ∀ i, |x i| ≤ r := by
  rw [vecLInfNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

/-- Vector $\ell_1$ norm $\|x\|_1 = \sum_i |x_i|$ on finite function types `ι → ℝ`. -/
def vecL1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i : ι, |x i|

lemma vecL1Norm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    vecL1Norm x = ∑ i : ι, |x i| := rfl

@[simp] lemma vecL1Norm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ vecL1Norm x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma abs_dotProduct_le_vecL1Norm_mul_vecLInfNorm {ι : Type*} [Fintype ι] (a x : ι → ℝ) :
    |a ⬝ᵥ x| ≤ vecL1Norm a * vecLInfNorm x := by
  calc |a ⬝ᵥ x| = |∑ i : ι, a i * x i| := rfl
    _ ≤ ∑ i : ι, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |a i| * |x i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : ι, |a i| * vecLInfNorm x :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (abs_apply_le_vecLInfNorm x i) (abs_nonneg _)
    _ = vecL1Norm a * vecLInfNorm x := by rw [← Finset.sum_mul, vecL1Norm_def]

/-- Matrix $\ell_\infty$ induced operator norm $\|M\|_\infty = \max_i \sum_j |M_{ij}|$. -/
def matLInfOpNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ)

lemma matLInfOpNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matLInfOpNorm M = ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) := rfl

lemma matLInfOpNorm_eq_sup_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matLInfOpNorm M = ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) := rfl

lemma matLInfOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ matLInfOpNorm M :=
  NNReal.coe_nonneg _

lemma vecLInfNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) :
    vecLInfNorm (M *ᵥ x) ≤ matLInfOpNorm M * vecLInfNorm x := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  rw [vecLInfNorm_def, matLInfOpNorm_def, ← Matrix.linfty_opNorm_def M]
  exact Matrix.linfty_opNorm_mulVec M x

lemma matLInfOpNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    matLInfOpNorm (A * B) ≤ matLInfOpNorm A * matLInfOpNorm B := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := l) (n := m) (α := ℝ)
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAddCommGroup (m := l) (n := n) (α := ℝ)
  rw [matLInfOpNorm_def, matLInfOpNorm_def, matLInfOpNorm_def,
    ← Matrix.linfty_opNorm_def (A * B), ← Matrix.linfty_opNorm_def A, ← Matrix.linfty_opNorm_def B]
  exact Matrix.linfty_opNorm_mul A B

lemma row_vecL1Norm_le_matLInfOpNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) :
    vecL1Norm (fun j ↦ M i j) ≤ matLInfOpNorm M := by
  rw [matLInfOpNorm_eq_sup_sum, vecL1Norm_def]
  have hle : (∑ j : n, ‖M i j‖₊) ≤ Finset.univ.sup (fun i' : m ↦ ∑ j : n, ‖M i' j‖₊) :=
    Finset.le_sup (f := fun i' : m ↦ ∑ j : n, ‖M i' j‖₊) (Finset.mem_univ i)
  have hreal : ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤
      ((Finset.univ.sup (fun i' : m ↦ ∑ j : n, ‖M i' j‖₊) : ℝ≥0) : ℝ) := by
    exact_mod_cast hle
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using hreal

lemma vecLInfNorm_rowVec_mul_eq_vecL1Norm {n : Type*} [Fintype n] (v : n → ℝ) :
    matLInfOpNorm (Matrix.of fun (_ : Unit) (j : n) ↦ v j) = vecL1Norm v := by
  rw [matLInfOpNorm_eq_sup_sum, vecL1Norm_def]
  rw [show (fun (_ : Unit) ↦ ∑ j : n, ‖(Matrix.of fun (_ : Unit) (j : n) ↦ v j) () j‖₊) =
      fun (_ : Unit) ↦ ∑ j : n, ‖v j‖₊ from rfl]
  rw [Finset.univ_unique, Finset.sup_singleton, NNReal.coe_sum]
  simp [Real.norm_eq_abs]

lemma vecLInfNorm_sum_elim {α β : Type*} [Fintype α] [Fintype β]
    (x : α → ℝ) (y : β → ℝ) :
    vecLInfNorm (Sum.elim x y) = max (vecLInfNorm x) (vecLInfNorm y) := by
  refine le_antisymm ?_ ?_
  · rw [vecLInfNorm_le_iff (le_max_of_le_left (vecLInfNorm_nonneg x))]
    rintro (a | b)
    · exact (abs_apply_le_vecLInfNorm x a).trans (le_max_left _ _)
    · exact (abs_apply_le_vecLInfNorm y b).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [vecLInfNorm_le_iff (vecLInfNorm_nonneg _)]
      intro a
      simpa using abs_apply_le_vecLInfNorm (Sum.elim x y) (Sum.inl a)
    · rw [vecLInfNorm_le_iff (vecLInfNorm_nonneg _)]
      intro b
      simpa using abs_apply_le_vecLInfNorm (Sum.elim x y) (Sum.inr b)

lemma vecLInfNorm_stateVecOfPair {n d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    vecLInfNorm (stateVecOfPair ξ θ) = max (vecLInfNorm ξ.ofLp) (vecLInfNorm θ.ofLp) := by
  rw [stateVecOfPair_def, vecLInfNorm_sum_elim]

lemma vecLInfNorm_le_euclidNorm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    vecLInfNorm x.ofLp ≤ ‖x‖ := by
  rw [vecLInfNorm_le_iff (norm_nonneg x)]
  intro i
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma euclidNorm_le_sqrt_mul_vecLInfNorm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * vecLInfNorm x.ofLp := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * vecLInfNorm x.ofLp) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, (x.ofLp i) ^ 2
        ≤ ∑ _i : ι, (vecLInfNorm x.ofLp) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (x.ofLp i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_vecLInfNorm x.ofLp i) 2
      _ = (Fintype.card ι : ℝ) * (vecLInfNorm x.ofLp) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (sq_le_sq₀ (norm_nonneg x)
    (mul_nonneg (Real.sqrt_nonneg _) (vecLInfNorm_nonneg _))).1 hsq

lemma vecL1Norm_le_sqrt_mul_euclidNorm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    vecL1Norm x.ofLp ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |x.ofLp i|)
  have hsq1 : (∑ _i : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by simp
  have hsq2 : (∑ i : ι, |x.ofLp i| ^ 2) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [sq_abs]
  rw [hsq1, hsq2, Real.sqrt_sq (norm_nonneg x)] at hcs
  simpa [vecL1Norm_def] using hcs

lemma euclidNorm_le_vecL1Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ vecL1Norm x.ofLp := by
  have hsq : ‖x‖ ^ 2 ≤ (vecL1Norm x.ofLp) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, vecL1Norm_def]
    have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset ι))
      (f := fun i ↦ |x.ofLp i|) (fun _ _ ↦ abs_nonneg _)
    simpa [sq_abs] using hsum
  exact (sq_le_sq₀ (norm_nonneg x) (vecL1Norm_nonneg _)).1 hsq

/-- Bound the $\ell_\infty$ norm of `stateVecCLE n d p` by the product Euclidean norm `‖p‖`. -/
lemma norm_stateVecCLE_le {n d : ℕ} (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    vecLInfNorm (stateVecCLE n d p) ≤ ‖p‖ := by
  rw [stateVecCLE_apply, vecLInfNorm_stateVecOfPair]
  refine max_le ?_ ?_
  · exact (vecLInfNorm_le_euclidNorm p.1).trans (norm_fst_le p)
  · exact (vecLInfNorm_le_euclidNorm p.2).trans (norm_snd_le p)

lemma vecLInfNorm_sub_param_le_diam {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ : IsCompact Θ) {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    vecLInfNorm (θ.ofLp - θ'.ofLp) ≤ Metric.diam Θ := by
  have hbd : Bornology.IsBounded Θ := hΘ.isBounded
  have h1 : vecLInfNorm (θ.ofLp - θ'.ofLp) ≤ ‖θ - θ'‖ :=
    vecLInfNorm_le_euclidNorm (θ - θ')
  have h2 : ‖θ - θ'‖ ≤ Metric.diam Θ := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hbd hθ hθ'
  exact h1.trans h2

end NormsAndHelpers

section AffineConstraintProjection

/-- Predicate asserting that `C ⊆ ℝ^n` is an affine subspace (including `Set.univ`). -/
def IsAffineConstraint {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)), (S : Set (EuclideanSpace ℝ (Fin n))) = C

lemma isAffineConstraint_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineConstraint C =
      ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)), (S : Set (EuclideanSpace ℝ (Fin n))) = C :=
  rfl

@[simp, grind =] lemma isAffineConstraint_iff {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineConstraint C ↔
      ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)), (S : Set (EuclideanSpace ℝ (Fin n))) = C :=
  Iff.rfl

/-- Unconstrained space `Set.univ` satisfies `IsAffineConstraint`. -/
theorem isAffineConstraint_univ (n : ℕ) :
    IsAffineConstraint (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨⊤, by simp⟩

/-- Any nonempty affine solution set `{ξ | M *ᵥ ξ.ofLp = b}` satisfies `IsAffineConstraint`. -/
theorem isAffineConstraint_of_eq_ker_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hsol : ∃ ξ : EuclideanSpace ℝ (Fin n), M *ᵥ ξ.ofLp = b) :
    IsAffineConstraint {ξ : EuclideanSpace ℝ (Fin n) | M *ᵥ ξ.ofLp = b} := by
  rcases hsol with ⟨ξ₀, hξ₀⟩
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x ↦ M *ᵥ x.ofLp
      map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    AffineSubspace.mk' ξ₀ (LinearMap.ker L)
  refine ⟨S, ?_⟩
  ext ξ
  simp only [SetLike.mem_coe, S, AffineSubspace.mem_mk', LinearMap.mem_ker, L,
    LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, Set.mem_ofPred_eq]
  rw [show (ξ - ξ₀).ofLp = ξ.ofLp - ξ₀.ofLp from rfl, Matrix.mulVec_sub, hξ₀, sub_eq_zero]

/-- A nonempty affine subspace `C ⊆ ℝ^n` automatically satisfies `ConstraintAssumptions`. -/
theorem IsAffineConstraint.constraintAssumptions {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (haff : IsAffineConstraint C) :
    ConstraintAssumptions C := by
  rcases haff with ⟨S, rfl⟩
  refine ⟨hC_ne, S.convex, ?_⟩
  rw [← AffineSubspace.isClosed_direction_iff S]
  exact Submodule.isClosed_of_finiteDimensional S.direction

/-- On a nonempty affine subspace `S` with base point `p₀ ∈ S`, `Optimization.metricProj S ξ` equals
the shifted orthogonal direction projection `S.direction.starProjection (ξ - p₀) + p₀`. -/
theorem metricProj_eq_starProjection_add {n : ℕ}
    (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) {p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : p₀ ∈ S) (ξ : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (S : Set (EuclideanSpace ℝ (Fin n))) ξ =
      S.direction.starProjection (ξ - p₀) + p₀ := by
  have hC : ConstraintAssumptions (S : Set (EuclideanSpace ℝ (Fin n))) :=
    (isAffineConstraint_iff _ |>.mpr ⟨S, rfl⟩).constraintAssumptions ⟨p₀, hp₀⟩
  let p : EuclideanSpace ℝ (Fin n) := S.direction.starProjection (ξ - p₀) + p₀
  have hp_mem : p ∈ (S : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa [p, vadd_eq_add] using S.vadd_mem_of_mem_direction
      (Submodule.starProjection_apply_mem S.direction (ξ - p₀)) hp₀
  rw [eq_comm, Optimization.eq_metricProj_iff hC.nonempty hC.isClosed hC.convex]
  refine ⟨hp_mem, fun y hy ↦ ?_⟩
  have hy_dir : y - p ∈ S.direction := by
    simpa [vsub_eq_sub] using S.vsub_mem_direction hy hp_mem
  have hinner : ⟪(ξ - p₀) - S.direction.starProjection (ξ - p₀), y - p⟫_ℝ = 0 :=
    S.direction.starProjection_inner_eq_zero (ξ - p₀) (y - p) hy_dir
  have hdiff : ξ - p = (ξ - p₀) - S.direction.starProjection (ξ - p₀) := by
    dsimp only [p]; abel
  rw [hdiff]
  exact hinner.le

/-- When `C` is a nonempty affine subspace, `Optimization.metricProj C` is an affine map with a
constant continuous linear part `P_C : ℝ^n →L[ℝ] ℝ^n`. -/
theorem exists_affine_metricProj {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (haff : IsAffineConstraint C) :
    ∃ (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (c : EuclideanSpace ℝ (Fin n)),
      ∀ ξ : EuclideanSpace ℝ (Fin n), Optimization.metricProj C ξ = P ξ + c := by
  rcases haff with ⟨S, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hC_ne
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := S.direction.starProjection
  let c : EuclideanSpace ℝ (Fin n) := p₀ - P p₀
  refine ⟨P, c, fun ξ ↦ ?_⟩
  rw [metricProj_eq_starProjection_add S hp₀ ξ]
  simp only [P, c, map_sub]
  abel

/-- On a nonempty affine constraint `C`, `Optimization.metricProj C` is smooth of order `2` and has
globally Lipschitz Fréchet derivative (in fact constant derivative `P`). -/
theorem contDiff_metricProj_of_isAffine {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (haff : IsAffineConstraint C) :
    ContDiff ℝ 2 (Optimization.metricProj C) ∧
      ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ (Optimization.metricProj C)) := by
  obtain ⟨P, c, hP⟩ := exists_affine_metricProj hC_ne haff
  have heq : Optimization.metricProj C = fun ξ ↦ P ξ + c := funext hP
  rw [heq]
  refine ⟨P.contDiff.add contDiff_const, 0, ?_⟩
  have hfd : fderiv ℝ (fun ξ ↦ P ξ + c) = fun _ ↦ P := by
    ext1 ξ
    exact (P.hasFDerivAt.add_const c).fderiv
  rw [hfd]
  exact LipschitzWith.const P

end AffineConstraintProjection

section TrajConvexHullAndSmoothJacobian

variable {n d : ℕ}

/-- Convex hull of all forward reachable sets across all horizons $k \ge 0$, initial states
$\xi_0 \in \mathcal{S}_\xi^0$, and steplength sequences $\alpha_{0:k-1} \in [c_\alpha, C_\alpha]^k$.
-/
def trajConvexHull (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C S₀ : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (cAlpha CAlpha : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (⋃ (k : ℕ) (ξ₀ ∈ S₀)
    (α ∈ {α : Fin k → ℝ | ∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha}),
    forwardReachableSet J C Θ ξ₀ k α)

lemma trajConvexHull_def (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C S₀ : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (cAlpha CAlpha : ℝ) :
    trajConvexHull J C S₀ Θ cAlpha CAlpha =
      convexHull ℝ (⋃ (k : ℕ) (ξ₀ ∈ S₀)
        (α ∈ {α : Fin k → ℝ | ∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha}),
        forwardReachableSet J C Θ ξ₀ k α) := rfl

lemma forwardReachableSet_subset_trajConvexHull
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C S₀ : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (cAlpha CAlpha : ℝ) {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ S₀)
    (k : ℕ) {α : Fin k → ℝ} (hα : ∀ j : Fin k, α j ∈ Set.Icc cAlpha CAlpha) :
    forwardReachableSet J C Θ ξ₀ k α ⊆ trajConvexHull J C S₀ Θ cAlpha CAlpha := by
  refine subset_trans ?_ (subset_convexHull ℝ _)
  intro y hy
  simp only [mem_iUnion, exists_prop]
  exact ⟨k, ξ₀, hξ₀, α, hα, hy⟩

lemma convex_trajConvexHull
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C S₀ : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (cAlpha CAlpha : ℝ) : Convex ℝ (trajConvexHull J C S₀ Θ cAlpha CAlpha) :=
  convex_convexHull ℝ _

/-- Uniform boundedness of `trajConvexHull` under Assumptions 1–4 and `0 < c_α ≤ C_α < 2 / L`. -/
theorem isBounded_trajConvexHull
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (hS₀ : InitialAssumptions C S₀)
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha) (hCα : CAlpha < 2 / L) :
    Bornology.IsBounded (trajConvexHull J C S₀ Θ cAlpha CAlpha) := by
  obtain ⟨R, hR, hbd⟩ := uniform_bound_forwardReachableSet hJ hC hΘ hS₀ hcα hcC hCα
  refine Bornology.IsBounded.subset
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).isBounded ?_
  rw [trajConvexHull_def]
  refine convexHull_min ?_ (convex_closedBall 0 R)
  rintro y hy
  simp only [mem_iUnion, exists_prop] at hy
  rcases hy with ⟨k, ξ₀, hξ₀, α, hα, hy⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hbd k ξ₀ hξ₀ α hα y hy

private def fullPgdEuc {n d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) :=
  fun q ↦ (pgdStep J C q.1.1 q.1.2 q.2, q.1.2)

private lemma fullPgdStep_eq_conj_fullPgdEuc {n d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    (fun p : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) p.1 p.2) =
      fun p ↦ stateVecCLE n d (fullPgdEuc J C ((stateVecCLE n d).symm p.1, p.2)) := by
  ext p idx
  rfl

private def fullPgdInputCLE (n d : ℕ) :
    ((StateIdx n d → ℝ) × ℝ) ≃L[ℝ]
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ) :=
  (stateVecCLE n d).symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

private lemma fderiv_smul_uncurry_gradXi {n d : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) :
    let E := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ
    let g : E → EuclideanSpace ℝ (Fin n) := fun q ↦ q.1.1 - q.2 • gradXi J q.1.1 q.1.2
    let DF := fderiv ℝ (Function.uncurry (gradXi J))
    let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) ℝ
    let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) ℝ
    let fst1L := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))
    ContDiff ℝ 1 g ∧ ∀ q : E, fderiv ℝ g q =
      fst1L.comp fstL - (q.2 • ((DF q.1).comp fstL) + sndL.smulRight (gradXi J q.1.1 q.1.2)) := by
  intro E g DF fstL sndL fst1L
  have hgrad_c1 := hJ.contDiff_gradXi
  have hg_c1 : ContDiff ℝ 1 g :=
    (contDiff_fst.comp contDiff_fst).sub (contDiff_snd.smul (hgrad_c1.comp contDiff_fst))
  refine ⟨hg_c1, fun q ↦ ?_⟩
  have h1 : HasFDerivAt (fun q : E ↦ q.1.1) (fst1L.comp fstL) q :=
    (fst1L.comp fstL).hasFDerivAt
  have hα : HasFDerivAt (fun q : E ↦ q.2) sndL q := sndL.hasFDerivAt
  have hG : HasFDerivAt (fun q : E ↦ gradXi J q.1.1 q.1.2) ((DF q.1).comp fstL) q :=
    ((hgrad_c1.differentiable one_ne_zero) q.1).hasFDerivAt.comp q fstL.hasFDerivAt
  exact (h1.sub (hα.smul hG)).fderiv

private lemma fullPgdEuc_contDiff_and_lipschitz_fderiv {n d : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC_ne : C.Nonempty) (haff : IsAffineConstraint C) :
    ContDiff ℝ 1 (fullPgdEuc J C) ∧
      ∀ S : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ),
        Bornology.IsBounded S →
        ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (fullPgdEuc J C)) S := by
  obtain ⟨P, c, hP⟩ := exists_affine_metricProj hC_ne haff
  let E := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ
  let g : E → EuclideanSpace ℝ (Fin n) := fun q ↦ q.1.1 - q.2 • gradXi J q.1.1 q.1.2
  have heq : fullPgdEuc J C = fun q : E ↦ (P (g q) + c, q.1.2) := by
    funext q
    simp only [fullPgdEuc, pgdStep_def, hP, g]
  obtain ⟨hg_c1, hg_fderiv⟩ := fderiv_smul_uncurry_gradXi hJ
  have hf_c1 : ContDiff ℝ 1 (fullPgdEuc J C) := by
    rw [heq]
    exact ((P.contDiff.comp hg_c1).add contDiff_const).prodMk (contDiff_snd.comp contDiff_fst)
  refine ⟨hf_c1, fun S hS ↦ ?_⟩
  obtain ⟨B, hB⟩ := hS.subset_closedBall 0
  let R : ℝ := max B 0
  have hS_sub : S ⊆ closedBall (0 : E) R :=
    hB.trans (closedBall_subset_closedBall (le_max_left B 0))
  have hcomp_R : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨Kgrad, hKgrad⟩ := hJ.lipschitz_fderiv_gradXi
  let DF := fderiv ℝ (Function.uncurry (gradXi J))
  have hfd_grad_cont : Continuous DF := hJ.contDiff_gradXi.continuous_fderiv one_ne_zero
  obtain ⟨Mdf, hMdf⟩ :=
    (hcomp_R.image continuous_fst).exists_bound_of_continuousOn hfd_grad_cont.continuousOn
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) ℝ
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) ℝ
  let snd1L := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))
  let M₁ : ℝ := max Mdf 0
  have hM₁ : 0 ≤ M₁ := le_max_right Mdf 0
  have hRnn : 0 ≤ R := le_max_right B 0
  let Kval : ℝ := ‖sndL‖ * M₁ + M₁ * ‖fstL‖ + R * ((Kgrad : ℝ) * ‖fstL‖)
  let K : ℝ≥0 := ⟨Kval, by positivity⟩
  have hg_lip : LipschitzOnWith K (fderiv ℝ g) (closedBall (0 : E) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun q hq q' hq' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hg_fderiv q, hg_fderiv q']
    have hq_norm : ‖q‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hq
    have hq'_norm : ‖q'‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hq'
    have hq2_norm : |q.2| ≤ R := (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans hq_norm
    have hq1_mem : q.1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) R := by
      simpa [mem_closedBall, dist_zero_right] using (norm_fst_le q).trans hq_norm
    have hq'1_mem : q'.1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) R := by
      simpa [mem_closedBall, dist_zero_right] using (norm_fst_le q').trans hq'_norm
    have hDF_bd : ‖DF q'.1‖ ≤ M₁ :=
      (hMdf q'.1 ⟨q', hq', rfl⟩).trans (le_max_left _ _)
    have hgrad_lip_seg : ‖gradXi J q.1.1 q.1.2 - gradXi J q'.1.1 q'.1.2‖ ≤
        M₁ * ‖q.1 - q'.1‖ := by
      refine ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))
        R).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (hJ.contDiff_gradXi.differentiable one_ne_zero) x)
        (fun x hx ↦ ?_) hq'1_mem hq1_mem).trans_eq (by rw [norm_sub_rev])
      have hx_mem : x ∈ Prod.fst '' closedBall (0 : E) R := by
        refine ⟨(x, 0), ?_, rfl⟩
        rw [mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero,
          max_eq_left (norm_nonneg _)]
        simpa [mem_closedBall, dist_zero_right] using hx
      exact (hMdf x hx_mem).trans (le_max_left _ _)
    have hterm1 : ‖sndL.smulRight (gradXi J q.1.1 q.1.2) -
        sndL.smulRight (gradXi J q'.1.1 q'.1.2)‖ ≤ ‖sndL‖ * M₁ * ‖q - q'‖ := by
      have hrew : sndL.smulRight (gradXi J q.1.1 q.1.2) -
          sndL.smulRight (gradXi J q'.1.1 q'.1.2) =
          sndL.smulRight (gradXi J q.1.1 q.1.2 - gradXi J q'.1.1 q'.1.2) := by
        apply ContinuousLinearMap.ext; intro v; simp [smul_sub]
      rw [hrew, mul_assoc]
      refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
      exact mul_le_mul_of_nonneg_left
        (hgrad_lip_seg.trans (mul_le_mul_of_nonneg_left (norm_fst_le (q - q')) hM₁))
        (norm_nonneg sndL)
    have hterm2 : ‖q.2 • ((DF q.1).comp fstL) - q'.2 • ((DF q'.1).comp fstL)‖ ≤
        (M₁ * ‖fstL‖ + R * ((Kgrad : ℝ) * ‖fstL‖)) * ‖q - q'‖ := by
      have hrew : q.2 • ((DF q.1).comp fstL) - q'.2 • ((DF q'.1).comp fstL) =
          (q.2 - q'.2) • ((DF q'.1).comp fstL) + q.2 • ((DF q.1 - DF q'.1).comp fstL) := by
        apply ContinuousLinearMap.ext; intro v; simp [sub_smul, smul_sub]
      rw [hrew]
      have ha : ‖(q.2 - q'.2) • ((DF q'.1).comp fstL)‖ ≤ (M₁ * ‖fstL‖) * ‖q - q'‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : |q.2 - q'.2| ≤ ‖q - q'‖ := Real.norm_eq_abs (q.2 - q'.2) ▸ norm_snd_le (q - q')
        have h2 : ‖(DF q'.1).comp fstL‖ ≤ M₁ * ‖fstL‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right hDF_bd (norm_nonneg fstL))
        calc |q.2 - q'.2| * ‖(DF q'.1).comp fstL‖
            ≤ ‖q - q'‖ * (M₁ * ‖fstL‖) := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
          _ = (M₁ * ‖fstL‖) * ‖q - q'‖ := by ring
      have hb : ‖q.2 • ((DF q.1 - DF q'.1).comp fstL)‖ ≤
          (R * ((Kgrad : ℝ) * ‖fstL‖)) * ‖q - q'‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hDF_lip : ‖DF q.1 - DF q'.1‖ ≤ (Kgrad : ℝ) * ‖q - q'‖ := by
          have h1 := hKgrad.dist_le_mul q.1 q'.1
          rw [dist_eq_norm, dist_eq_norm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (norm_fst_le (q - q')) (NNReal.coe_nonneg _))
        have h2 : ‖(DF q.1 - DF q'.1).comp fstL‖ ≤ ((Kgrad : ℝ) * ‖fstL‖) * ‖q - q'‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_right hDF_lip (norm_nonneg fstL)).trans_eq (by ring))
        exact (mul_le_mul hq2_norm h2 (norm_nonneg _) hRnn).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by linarith)
    have hdiff_eq :
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))).comp
          fstL - (q.2 • ((DF q.1).comp fstL) + sndL.smulRight (gradXi J q.1.1 q.1.2))) -
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))).comp
          fstL - (q'.2 • ((DF q'.1).comp fstL) + sndL.smulRight (gradXi J q'.1.1 q'.1.2))) =
        -((sndL.smulRight (gradXi J q.1.1 q.1.2) - sndL.smulRight (gradXi J q'.1.1 q'.1.2)) +
          (q.2 • ((DF q.1).comp fstL) - q'.2 • ((DF q'.1).comp fstL))) := by
      abel
    rw [hdiff_eq, norm_neg]
    exact (norm_add_le _ _).trans (by change _ ≤ Kval * ‖q - q'‖; dsimp only [Kval]; linarith)
  have hf_fderiv : ∀ q, fderiv ℝ (fullPgdEuc J C) q =
      (P.comp (fderiv ℝ g q)).prod (snd1L.comp fstL) := by
    intro q; rw [heq]
    have hgq : HasFDerivAt g (fderiv ℝ g q) q := ((hg_c1.differentiable one_ne_zero) q).hasFDerivAt
    exact (((P.hasFDerivAt.comp q hgq).add_const c).prodMk (snd1L.comp fstL).hasFDerivAt).fderiv
  refine ⟨‖P‖₊ * K,
    (LipschitzOnWith.of_dist_le_mul fun q hq q' hq' ↦ ?_).mono hS_sub⟩
  rw [dist_eq_norm, dist_eq_norm, hf_fderiv q, hf_fderiv q']
  have hprod_sub : (P.comp (fderiv ℝ g q)).prod (snd1L.comp fstL) -
      (P.comp (fderiv ℝ g q')).prod (snd1L.comp fstL) =
      (P.comp (fderiv ℝ g q - fderiv ℝ g q')).prod (0 : E →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_sub]
  rw [hprod_sub]
  have hnorm_prod : ‖(P.comp (fderiv ℝ g q - fderiv ℝ g q')).prod
      (0 : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ ‖P.comp (fderiv ℝ g q - fderiv ℝ g q')‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simp only [ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _)]
    exact ContinuousLinearMap.le_opNorm _ v
  have hKg_dist := hg_lip.dist_le_mul q hq q' hq'
  rw [dist_eq_norm, dist_eq_norm] at hKg_dist
  refine hnorm_prod.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left hKg_dist (norm_nonneg P)).trans_eq
    (by simp only [NNReal.coe_mul, coe_nnNorm]; ring)

/-- Under `ObjAssumptions` and a nonempty affine constraint `C`, the full augmented PGD map
`(ζ, α) ↦ fullPgdStep (pgdStep J C) ζ α` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_fullPgdStep_of_isAffine
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC_ne : C.Nonempty) (haff : IsAffineConstraint C) :
    ContDiff ℝ 1 (fun p : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) p.1 p.2) := by
  rw [fullPgdStep_eq_conj_fullPgdEuc]
  have hc1 := (fullPgdEuc_contDiff_and_lipschitz_fderiv hJ hC_ne haff).1
  exact (stateVecCLE n d).contDiff.comp (hc1.comp (fullPgdInputCLE n d).contDiff)

/-- On every bounded set `S` in `(StateIdx n d → ℝ) × ℝ`, the Fréchet derivative of
`fullPgdStep (pgdStep J C)` is Lipschitz continuous. -/
theorem lipschitzOn_fderiv_fullPgdStep_of_isAffine
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC_ne : C.Nonempty) (haff : IsAffineConstraint C)
    {S : Set ((StateIdx n d → ℝ) × ℝ)} (hS : Bornology.IsBounded S) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) p.1 p.2)) S := by
  have hcle := fullPgdEuc_contDiff_and_lipschitz_fderiv hJ hC_ne haff
  let T : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ) :=
    (fullPgdInputCLE n d) '' S
  have hT : Bornology.IsBounded T :=
    (fullPgdInputCLE n d).toContinuousLinearMap.lipschitzWith.isBounded_image hS
  obtain ⟨K₀, hK₀⟩ := hcle.2 T hT
  have heq : (fun p : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) p.1 p.2) =
      fun p ↦ stateVecCLE n d (fullPgdEuc J C (fullPgdInputCLE n d p)) := by
    ext p idx; rfl
  have hfd : ∀ p, fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) p.1 p.2) p =
      ((stateVecCLE n d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
        (StateIdx n d → ℝ)).comp (fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d p))).comp
        (fullPgdInputCLE n d : ((StateIdx n d → ℝ) × ℝ) →L[ℝ]
          ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) × ℝ)) := by
    intro p; rw [heq]
    have hf : HasFDerivAt (fullPgdEuc J C)
        (fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d p)) (fullPgdInputCLE n d p) :=
      ((hcle.1.differentiable one_ne_zero) _).hasFDerivAt
    exact ((stateVecCLE n d).toContinuousLinearMap.hasFDerivAt.comp p
      (hf.comp p (fullPgdInputCLE n d).toContinuousLinearMap.hasFDerivAt)).fderiv
  let L₁ : ℝ≥0 := ‖(stateVecCLE n d).toContinuousLinearMap‖₊
  let L₂ : ℝ≥0 := ‖(fullPgdInputCLE n d).toContinuousLinearMap‖₊
  refine ⟨L₁ * K₀ * L₂ * L₂, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hfd p, hfd q]
  have hsub :
      (((stateVecCLE n d).toContinuousLinearMap.comp
          (fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d p))).comp
        (fullPgdInputCLE n d).toContinuousLinearMap) -
      (((stateVecCLE n d).toContinuousLinearMap.comp
          (fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d q))).comp
        (fullPgdInputCLE n d).toContinuousLinearMap) =
      ((stateVecCLE n d).toContinuousLinearMap.comp
        (fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d p) -
         fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d q))).comp
        (fullPgdInputCLE n d).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro v
    simp [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  rw [hsub]
  have hnorm1 := ContinuousLinearMap.opNorm_comp_le
    ((stateVecCLE n d).toContinuousLinearMap.comp
      (fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d p) -
       fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d q)))
    (fullPgdInputCLE n d).toContinuousLinearMap
  have hnorm2 := ContinuousLinearMap.opNorm_comp_le
    (stateVecCLE n d).toContinuousLinearMap
    (fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d p) -
     fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d q))
  have hK₀_dist := hK₀.dist_le_mul (fullPgdInputCLE n d p) ⟨p, hp, rfl⟩
    (fullPgdInputCLE n d q) ⟨q, hq, rfl⟩
  rw [dist_eq_norm, dist_eq_norm] at hK₀_dist
  have hcle_norm : ‖fullPgdInputCLE n d p - fullPgdInputCLE n d q‖ ≤ (L₂ : ℝ) * ‖p - q‖ := by
    rw [← map_sub]; exact (fullPgdInputCLE n d).toContinuousLinearMap.le_opNorm (p - q)
  have hmid : ‖fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d p) -
      fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d q)‖ ≤
      (K₀ : ℝ) * ((L₂ : ℝ) * ‖p - q‖) :=
    hK₀_dist.trans (mul_le_mul_of_nonneg_left hcle_norm (NNReal.coe_nonneg _))
  calc _ ≤ _ * (L₂ : ℝ) := hnorm1
    _ ≤ ((L₁ : ℝ) * ‖fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d p) -
          fderiv ℝ (fullPgdEuc J C) (fullPgdInputCLE n d q)‖) * (L₂ : ℝ) :=
        mul_le_mul_of_nonneg_right hnorm2 (NNReal.coe_nonneg _)
    _ ≤ ((L₁ : ℝ) * ((K₀ : ℝ) * ((L₂ : ℝ) * ‖p - q‖))) * (L₂ : ℝ) := by gcongr
    _ = ((L₁ * K₀ * L₂ * L₂ : ℝ≥0) : ℝ) * ‖p - q‖ := by push_cast; ring

/-- Component gradient $\nabla_{(\zeta, \alpha)} f_i(\zeta, \alpha)$ as a vector on
`StateIdx n d ⊕ Unit`. -/
noncomputable def gradFullPgdCoord {n d : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (i : StateIdx n d) (ζ : StateIdx n d → ℝ) (α : ℝ) : StateIdx n d ⊕ Unit → ℝ
  | Sum.inl j => fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) (Pi.single j 1, 0)
  | Sum.inr _ => fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) (0, 1)

lemma gradFullPgdCoord_def {n d : ℕ} (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (i : StateIdx n d) (ζ : StateIdx n d → ℝ) (α : ℝ) :
    gradFullPgdCoord f i ζ α = Sum.elim
      (fun j ↦ fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) (Pi.single j 1, 0))
      (fun _ ↦ fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) (0, 1)) := by
  ext (j | _) <;> rfl

@[simp, grind =] lemma gradFullPgdCoord_inl {n d : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (i : StateIdx n d) (ζ : StateIdx n d → ℝ) (α : ℝ) (j : StateIdx n d) :
    gradFullPgdCoord f i ζ α (Sum.inl j) =
      fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) (Pi.single j 1, 0) := rfl

@[simp, grind =] lemma gradFullPgdCoord_inr {n d : ℕ}
    (f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ))
    (i : StateIdx n d) (ζ : StateIdx n d → ℝ) (α : ℝ) (u : Unit) :
    gradFullPgdCoord f i ζ α (Sum.inr u) =
      fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) (0, 1) := rfl

private lemma pi_prod_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : (ι → ℝ) × ℝ) :
    (∑ j : ι, (v.1 j • Pi.single j (1 : ℝ), (0 : ℝ))) + ((0 : ι → ℝ), v.2 • (1 : ℝ)) = v := by
  ext j
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum]

lemma dotProduct_gradFullPgdCoord_eq_fderiv {n d : ℕ}
    {f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ)}
    {ζ : StateIdx n d → ℝ} {α : ℝ}
    (hf : DifferentiableAt ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζ, α))
    (i : StateIdx n d) (Δζ : StateIdx n d → ℝ) (Δα : ℝ) :
    gradFullPgdCoord f i ζ α ⬝ᵥ Sum.elim Δζ (fun _ ↦ Δα) =
      fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζ, α) (Δζ, Δα) i := by
  let projI : (StateIdx n d → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply i }
  have hfi : fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) =
      projI.comp (fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζ, α)) :=
    (projI.hasFDerivAt.comp (ζ, α) hf.hasFDerivAt).fderiv
  let D := fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α)
  have hD_apply : D (Δζ, Δα) =
      (∑ j : StateIdx n d, Δζ j * D (Pi.single j 1, 0)) + Δα * D (0, 1) := by
    have hbasis := pi_prod_eq_sum_basis (Δζ, Δα)
    conv_lhs => rw [← hbasis]
    rw [map_add, map_sum]
    have h1 : ∀ j : StateIdx n d,
        D (Δζ j • Pi.single j (1 : ℝ), (0 : ℝ)) = Δζ j * D (Pi.single j 1, 0) := fun j ↦ by
      rw [← show Δζ j • (Pi.single j (1 : ℝ), (0 : ℝ)) =
          (Δζ j • Pi.single j (1 : ℝ), (0 : ℝ)) from by ext <;> simp, D.map_smul, smul_eq_mul]
    have h2 : D ((0 : StateIdx n d → ℝ), Δα • (1 : ℝ)) = Δα * D (0, 1) := by
      rw [← show Δα • ((0 : StateIdx n d → ℝ), (1 : ℝ)) =
          ((0 : StateIdx n d → ℝ), Δα • (1 : ℝ)) from by ext <;> simp, D.map_smul, smul_eq_mul]
    simp_rw [h1, h2]
  have hdot : gradFullPgdCoord f i ζ α ⬝ᵥ Sum.elim Δζ (fun _ ↦ Δα) = D (Δζ, Δα) := by
    simp [dotProduct, Fintype.sum_sum_type, gradFullPgdCoord_def, hD_apply, D, mul_comm]
  rw [hdot]; dsimp only [D]; rw [hfi]; rfl

lemma gradFullPgdCoord_eq_jacobian {n d : ℕ}
    {f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ)}
    {ζ : StateIdx n d → ℝ} {α : ℝ}
    (hf : DifferentiableAt ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζ, α))
    (i : StateIdx n d) :
    gradFullPgdCoord f i ζ α =
      Sum.elim (fun j ↦ jacobianState f ζ α i j) (fun _ ↦ jacobianControl f ζ α i ()) := by
  let projI : (StateIdx n d → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply i }
  have hfi : fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) =
      projI.comp (fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζ, α)) :=
    (projI.hasFDerivAt.comp (ζ, α) hf.hasFDerivAt).fderiv
  ext (j | u)
  · have h1 := fderiv_prod_eq_jacobianState_add_jacobianControl hf (Pi.single j 1) 0
    have hval : gradFullPgdCoord f i ζ α (Sum.inl j) =
        fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζ, α) (Pi.single j 1, 0) i := by
      change fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) (Pi.single j 1, 0) = _
      rw [hfi]; rfl
    rw [hval, h1]
    simp [mulVec, dotProduct]
  · have h1 := fderiv_prod_eq_jacobianState_add_jacobianControl hf 0 1
    have hval : gradFullPgdCoord f i ζ α (Sum.inr u) =
        fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2) (ζ, α) (0, 1) i := by
      change fderiv ℝ (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2 i) (ζ, α) (0, 1) = _
      rw [hfi]; rfl
    rw [hval, h1]
    simp [mulVec, dotProduct]

/-- Domain of trajectories $\mathcal{S}_{\xi,\mathrm{CH}} \times \Theta \times [c_\alpha, C_\alpha]$
packed into `(StateIdx n d → ℝ) × ℝ`. -/
def trajStateControlDomain {n d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C S₀ : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (cAlpha CAlpha : ℝ) : Set ((StateIdx n d → ℝ) × ℝ) :=
  {p | (pairOfStateVec p.1).1 ∈ trajConvexHull J C S₀ Θ cAlpha CAlpha ∧
       (pairOfStateVec p.1).2 ∈ Θ ∧ p.2 ∈ Set.Icc cAlpha CAlpha}

lemma trajStateControlDomain_def {n d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C S₀ : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (cAlpha CAlpha : ℝ) :
    trajStateControlDomain J C S₀ Θ cAlpha CAlpha =
      {p | (pairOfStateVec p.1).1 ∈ trajConvexHull J C S₀ Θ cAlpha CAlpha ∧
           (pairOfStateVec p.1).2 ∈ Θ ∧ p.2 ∈ Set.Icc cAlpha CAlpha} := rfl

@[simp, grind =] lemma mem_trajStateControlDomain_iff {n d : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {cAlpha CAlpha : ℝ} {p : (StateIdx n d → ℝ) × ℝ} :
    p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha ↔
      (pairOfStateVec p.1).1 ∈ trajConvexHull J C S₀ Θ cAlpha CAlpha ∧
      (pairOfStateVec p.1).2 ∈ Θ ∧ p.2 ∈ Set.Icc cAlpha CAlpha := Iff.rfl

lemma convex_trajStateControlDomain {n d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C S₀ : Set (EuclideanSpace ℝ (Fin n))) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ : Convex ℝ Θ) (cAlpha CAlpha : ℝ) :
    Convex ℝ (trajStateControlDomain J C S₀ Θ cAlpha CAlpha) := by
  rintro ⟨ζ₁, α₁⟩ ⟨hξ₁, hθ₁, hα₁⟩ ⟨ζ₂, α₂⟩ ⟨hξ₂, hθ₂, hα₂⟩ a b ha hb hab
  refine ⟨?_, ?_, convex_Icc cAlpha CAlpha hα₁ hα₂ ha hb hab⟩
  · simpa [pairOfStateVec_add, pairOfStateVec_smul] using
      (convex_trajConvexHull J C S₀ Θ cAlpha CAlpha) hξ₁ hξ₂ ha hb hab
  · simpa [pairOfStateVec_add, pairOfStateVec_smul] using hΘ hθ₁ hθ₂ ha hb hab

lemma isBounded_trajStateControlDomain {n d : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (hS₀ : InitialAssumptions C S₀)
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha) (hCα : CAlpha < 2 / L) :
    Bornology.IsBounded (trajStateControlDomain J C S₀ Θ cAlpha CAlpha) := by
  have hS_bd := isBounded_trajConvexHull hJ hC hΘ hS₀ hcα hcC hCα
  have hΘ_bd : Bornology.IsBounded Θ := hΘ.isCompact.isBounded
  have hI_bd : Bornology.IsBounded (Set.Icc cAlpha CAlpha) := isBounded_Icc cAlpha CAlpha
  have hprod_bd : Bornology.IsBounded
      ((trajConvexHull J C S₀ Θ cAlpha CAlpha ×ˢ Θ) ×ˢ Set.Icc cAlpha CAlpha) :=
    (hS_bd.prod hΘ_bd).prod hI_bd
  have himg :=
    (fullPgdInputCLE n d).symm.toContinuousLinearMap.lipschitzWith.isBounded_image hprod_bd
  refine himg.subset ?_
  rintro ⟨ζ, α⟩ ⟨hξ, hθ, hα⟩
  refine ⟨(((pairOfStateVec ζ).1, (pairOfStateVec ζ).2), α), ⟨⟨hξ, hθ⟩, hα⟩, ?_⟩
  ext x
  · cases x <;> rfl
  · rfl

/-- Lipschitz gradient constants for smooth PGD dynamics: over
`trajStateControlDomain J C S₀ Θ cAlpha CAlpha`, each component gradient
`∇ (fullPgdStep (pgdStep J C))_i` is `μ_i`-Lipschitz from `(ℓ∞)` to `(ℓ₁)` with `0 < μ_i`. -/
theorem exists_hessianBound_pgd
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (haff : IsAffineConstraint C)
    (hΘ : ParamAssumptions Θ) (hS₀ : InitialAssumptions C S₀)
    {cAlpha CAlpha : ℝ} (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha) (hCα : CAlpha < 2 / L) :
    ∃ μ : StateIdx n d → ℝ, (∀ i, 0 < μ i) ∧
      ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
        ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
          ∀ i : StateIdx n d,
            vecL1Norm (gradFullPgdCoord (fullPgdStep (pgdStep J C)) i p.1 p.2 -
              gradFullPgdCoord (fullPgdStep (pgdStep J C)) i q.1 q.2) ≤
              μ i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)) := by
  have hC_ne : C.Nonempty := hS₀.nonempty.mono hS₀.subset
  have hC := haff.constraintAssumptions hC_ne
  have hdom_bd := isBounded_trajStateControlDomain hJ hC hΘ hS₀ hcα hcC hCα
  obtain ⟨K, hK⟩ := lipschitzOn_fderiv_fullPgdStep_of_isAffine hJ hC_ne haff hdom_bd
  let dim : ℕ := Fintype.card (StateIdx n d ⊕ Unit)
  let c₀ : ℝ := max (dim : ℝ) 1 * max (K : ℝ) 1 * 2
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨fun _ ↦ c₀, fun _ ↦ hc₀_pos, fun p hp q hq i ↦ ?_⟩
  let Dp := fderiv ℝ (fun r : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) r.1 r.2) p
  let Dq := fderiv ℝ (fun r : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) r.1 r.2) q
  have hK_dist := hK.dist_le_mul p hp q hq
  rw [dist_eq_norm, dist_eq_norm] at hK_dist
  have hnorm_pq : ‖p - q‖ ≤ vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)) := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change vecLInfNorm (p.1 - q.1) ≤ _
      rw [vecLInfNorm_le_iff (vecLInfNorm_nonneg _)]
      intro j
      simpa using abs_apply_le_vecLInfNorm
        (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)) (Sum.inl j)
    · simpa [Real.norm_eq_abs] using
        abs_apply_le_vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)) (Sum.inr ())
  let projI : (StateIdx n d → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply i }
  have hdiff_p : DifferentiableAt ℝ
      (fun r : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) r.1 r.2) p :=
    ((contDiff_fullPgdStep_of_isAffine hJ hC_ne haff).differentiable one_ne_zero) p
  have hdiff_q : DifferentiableAt ℝ
      (fun r : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) r.1 r.2) q :=
    ((contDiff_fullPgdStep_of_isAffine hJ hC_ne haff).differentiable one_ne_zero) q
  have hcoord : ∀ idx : StateIdx n d ⊕ Unit,
      |gradFullPgdCoord (fullPgdStep (pgdStep J C)) i p.1 p.2 idx -
        gradFullPgdCoord (fullPgdStep (pgdStep J C)) i q.1 q.2 idx| ≤
        (K : ℝ) * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)) := by
    intro idx
    have hfd_eq (r : (StateIdx n d → ℝ) × ℝ)
        (hr : DifferentiableAt ℝ
          (fun x : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) x.1 x.2) r)
        (v : (StateIdx n d → ℝ) × ℝ) :
        fderiv ℝ (fun x : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) x.1 x.2 i) r v =
          fderiv ℝ (fun x : (StateIdx n d → ℝ) × ℝ ↦ fullPgdStep (pgdStep J C) x.1 x.2) r v i := by
      have hcomp := (projI.hasFDerivAt.comp r hr.hasFDerivAt).fderiv
      change fderiv ℝ (projI ∘ fun x : (StateIdx n d → ℝ) × ℝ ↦
          fullPgdStep (pgdStep J C) x.1 x.2) r v = _
      rw [hcomp]; rfl
    rcases idx with j | _
    · have hval : gradFullPgdCoord (fullPgdStep (pgdStep J C)) i p.1 p.2 (Sum.inl j) -
          gradFullPgdCoord (fullPgdStep (pgdStep J C)) i q.1 q.2 (Sum.inl j) =
          (Dp - Dq) (Pi.single j 1, 0) i := by
        change fderiv ℝ (fun x : (StateIdx n d → ℝ) × ℝ ↦
              fullPgdStep (pgdStep J C) x.1 x.2 i) p (Pi.single j 1, 0) -
            fderiv ℝ (fun x : (StateIdx n d → ℝ) × ℝ ↦
              fullPgdStep (pgdStep J C) x.1 x.2 i) q (Pi.single j 1, 0) = _
        rw [hfd_eq p hdiff_p, hfd_eq q hdiff_q]; rfl
      rw [hval]
      have h1 : |(Dp - Dq) (Pi.single j 1, 0) i| ≤ ‖(Dp - Dq) (Pi.single j 1, 0)‖ :=
        Real.norm_eq_abs _ ▸ norm_le_pi_norm _ i
      have h2 : ‖(Dp - Dq) (Pi.single j 1, 0)‖ ≤
          ‖Dp - Dq‖ * ‖((Pi.single j (1 : ℝ) : StateIdx n d → ℝ), (0 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h3 : ‖((Pi.single j (1 : ℝ) : StateIdx n d → ℝ), (0 : ℝ))‖ = 1 := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Pi.norm_single, norm_one]
      rw [h3, mul_one] at h2
      exact h1.trans (h2.trans (hK_dist.trans (mul_le_mul_of_nonneg_left hnorm_pq
        (NNReal.coe_nonneg _))))
    · have hval : gradFullPgdCoord (fullPgdStep (pgdStep J C)) i p.1 p.2 (Sum.inr ()) -
          gradFullPgdCoord (fullPgdStep (pgdStep J C)) i q.1 q.2 (Sum.inr ()) =
          (Dp - Dq) (0, 1) i := by
        change fderiv ℝ (fun x : (StateIdx n d → ℝ) × ℝ ↦
              fullPgdStep (pgdStep J C) x.1 x.2 i) p (0, 1) -
            fderiv ℝ (fun x : (StateIdx n d → ℝ) × ℝ ↦
              fullPgdStep (pgdStep J C) x.1 x.2 i) q (0, 1) = _
        rw [hfd_eq p hdiff_p, hfd_eq q hdiff_q]; rfl
      rw [hval]
      have h1 : |(Dp - Dq) (0, 1) i| ≤ ‖(Dp - Dq) (0, 1)‖ :=
        Real.norm_eq_abs _ ▸ norm_le_pi_norm _ i
      have h2 : ‖(Dp - Dq) (0, 1)‖ ≤ ‖Dp - Dq‖ * ‖((0 : StateIdx n d → ℝ), (1 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h3 : ‖((0 : StateIdx n d → ℝ), (1 : ℝ))‖ = 1 := by
        rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
      rw [h3, mul_one] at h2
      exact h1.trans (h2.trans (hK_dist.trans (mul_le_mul_of_nonneg_left hnorm_pq
        (NNReal.coe_nonneg _))))
  rw [vecL1Norm_def]
  calc ∑ idx : StateIdx n d ⊕ Unit,
        |gradFullPgdCoord (fullPgdStep (pgdStep J C)) i p.1 p.2 idx -
          gradFullPgdCoord (fullPgdStep (pgdStep J C)) i q.1 q.2 idx|
      ≤ ∑ _idx : StateIdx n d ⊕ Unit,
          (K : ℝ) * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)) :=
        Finset.sum_le_sum fun idx _ ↦ hcoord idx
    _ = (dim : ℝ) * ((K : ℝ) *
          vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ c₀ * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)) := by
        have hle1 : (dim : ℝ) ≤ max (dim : ℝ) 1 := le_max_left _ _
        have hle2 : (K : ℝ) ≤ max (K : ℝ) 1 * 2 := by
          linarith [le_max_left (K : ℝ) 1, le_max_right (K : ℝ) 1]
        have hdimK : (dim : ℝ) * (K : ℝ) ≤ c₀ :=
          (mul_le_mul hle1 hle2 (NNReal.coe_nonneg _) (by positivity)).trans_eq (by ring)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hdimK (vecLInfNorm_nonneg _)

end TrajConvexHullAndSmoothJacobian

section LinearizationErrorBound

variable {n d : ℕ}

/-- General quadratic linearization error bound on any convex domain `D` where a $C^1$ map `f`
has `μ_i`-Lipschitz component gradients in `(ℓ∞ → ℓ₁)`. -/
theorem abs_linearizationError_le
    {f : (StateIdx n d → ℝ) → ℝ → (StateIdx n d → ℝ)}
    {D : Set ((StateIdx n d → ℝ) × ℝ)} (hD : Convex ℝ D)
    (hf : ContDiff ℝ 1 (fun p : (StateIdx n d → ℝ) × ℝ ↦ f p.1 p.2))
    {μ : StateIdx n d → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ : ∀ p ∈ D, ∀ q ∈ D, ∀ i : StateIdx n d,
      vecL1Norm (gradFullPgdCoord f i p.1 p.2 - gradFullPgdCoord f i q.1 q.2) ≤
        μ i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)))
    {ζ ζHat : StateIdx n d → ℝ} {α αHat : ℝ}
    (hp : (ζ, α) ∈ D) (hq : (ζHat, αHat) ∈ D) (i : StateIdx n d) :
    |linearizationError f ζ α ζHat αHat i| ≤
      μ i * (vecLInfNorm (Sum.elim (ζ - ζHat) (fun _ : Unit ↦ α - αHat))) ^ 2 := by
  let Δζ := ζ - ζHat
  let Δα := α - αHat
  let Δ : StateIdx n d ⊕ Unit → ℝ := Sum.elim Δζ (fun _ : Unit ↦ Δα)
  let φ : ℝ → ℝ := fun t ↦ f (ζHat + t • Δζ) (αHat + t • Δα) i
  let c_path : ℝ → (StateIdx n d → ℝ) × ℝ := fun t ↦ (ζHat + t • Δζ, αHat + t • Δα)
  have hc_deriv : ∀ t : ℝ, HasDerivAt c_path (Δζ, Δα) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ζHat + s • Δζ) Δζ t := by
      simpa using ((hasDerivAt_id t).smul_const Δζ).const_add ζHat
    have h2 : HasDerivAt (fun s : ℝ ↦ αHat + s • Δα) Δα t := by
      simpa using ((hasDerivAt_id t).smul_const Δα).const_add αHat
    exact h1.prodMk h2
  have hf_diff : ∀ p : (StateIdx n d → ℝ) × ℝ,
      DifferentiableAt ℝ (fun r : (StateIdx n d → ℝ) × ℝ ↦ f r.1 r.2) p :=
    fun p ↦ (hf.differentiable one_ne_zero) p
  let projI : (StateIdx n d → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply i }
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (gradFullPgdCoord f i (c_path t).1 (c_path t).2 ⬝ᵥ Δ) t := fun t ↦ by
    have hcomp : HasDerivAt φ
        (projI (fderiv ℝ (fun r : (StateIdx n d → ℝ) × ℝ ↦ f r.1 r.2) (c_path t) (Δζ, Δα))) t := by
      have hfd := projI.hasFDerivAt.comp (c_path t) (hf_diff (c_path t)).hasFDerivAt
      exact hfd.comp_hasDerivAt t (hc_deriv t)
    rwa [dotProduct_gradFullPgdCoord_eq_fderiv (hf_diff (c_path t)) i Δζ Δα]
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ gradFullPgdCoord f i (c_path t).1 (c_path t).2 ⬝ᵥ Δ)
    zero_lt_one (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hφ_deriv s)
  have hφ0 : φ 0 = f ζHat αHat i := by simp [φ, Δζ, Δα]
  have hφ1 : φ 1 = f ζ α i := by simp [φ, Δζ, Δα]
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  have hlin_err : linearizationError f ζ α ζHat αHat i =
      (gradFullPgdCoord f i (c_path t).1 (c_path t).2 - gradFullPgdCoord f i ζHat αHat) ⬝ᵥ Δ := by
    have hdiff_val : f ζ α i - f ζHat αHat i =
        gradFullPgdCoord f i (c_path t).1 (c_path t).2 ⬝ᵥ Δ := hslope.symm
    have hlin0 : jacobianState f ζHat αHat *ᵥ Δζ + jacobianControl f ζHat αHat *ᵥ (fun _ ↦ Δα) =
        fderiv ℝ (fun r : (StateIdx n d → ℝ) × ℝ ↦ f r.1 r.2) (ζHat, αHat) (Δζ, Δα) :=
      (fderiv_prod_eq_jacobianState_add_jacobianControl (hf_diff (ζHat, αHat)) Δζ Δα).symm
    have hdot0 := dotProduct_gradFullPgdCoord_eq_fderiv (hf_diff (ζHat, αHat)) i Δζ Δα
    rw [linearizationError_def]
    simp only [Pi.sub_apply]
    have hsub_i : (f ζ α i - f ζHat αHat i) -
        ((jacobianState f ζHat αHat *ᵥ Δζ) i + (jacobianControl f ζHat αHat *ᵥ (fun _ ↦ Δα)) i) =
        (gradFullPgdCoord f i (c_path t).1 (c_path t).2 ⬝ᵥ Δ) -
          (gradFullPgdCoord f i ζHat αHat ⬝ᵥ Δ) := by
      rw [hdiff_val, hdot0, ← hlin0]; rfl
    rw [sub_dotProduct]
    linarith [hsub_i]
  have hct_mem : c_path t ∈ D := by
    have ht1 : 0 ≤ t := ht.1.le
    have ht2 : t ≤ 1 := ht.2.le
    have hconv := hD hq hp (sub_nonneg.mpr ht2) ht1 (sub_add_cancel 1 t)
    convert hconv using 1
    ext
    · simp [c_path, Δζ, smul_sub, sub_smul]; abel
    · simp [c_path, Δα]; ring
  let Δc : StateIdx n d ⊕ Unit → ℝ :=
    Sum.elim ((c_path t).1 - ζHat) (fun _ : Unit ↦ (c_path t).2 - αHat)
  have hdiff_c : Δc = t • Δ := by ext (j | u) <;> simp [Δc, c_path, Δ, Δζ, Δα]
  have hnorm_c : vecLInfNorm Δc ≤ vecLInfNorm Δ := by
    rw [hdiff_c, vecLInfNorm_def, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (vecLInfNorm_nonneg _) ht.2.le
  rw [hlin_err]
  calc |(gradFullPgdCoord f i (c_path t).1 (c_path t).2 - gradFullPgdCoord f i ζHat αHat) ⬝ᵥ Δ|
      ≤ vecL1Norm (gradFullPgdCoord f i (c_path t).1 (c_path t).2 -
            gradFullPgdCoord f i ζHat αHat) * vecLInfNorm Δ :=
        abs_dotProduct_le_vecL1Norm_mul_vecLInfNorm _ _
    _ ≤ (μ i * vecLInfNorm Δc) * vecLInfNorm Δ :=
        mul_le_mul_of_nonneg_right (hμ (c_path t) hct_mem (ζHat, αHat) hq i) (vecLInfNorm_nonneg _)
    _ ≤ (μ i * vecLInfNorm Δ) * vecLInfNorm Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_c (hμ_nn i))
          (vecLInfNorm_nonneg _)
    _ = μ i * (vecLInfNorm Δ) ^ 2 := by ring

/-- Quadratic linearization error bound for smooth PGD dynamics: under objective regularity,
parameter compactness, and a nonempty affine constraint `C`, for any curvature constants `μ ≥ 0`
bounding the `(ℓ∞ → ℓ₁)` gradient Lipschitz constant of `fullPgdStep (pgdStep J C)` on
`trajStateControlDomain`, any reachable states `ξ ∈ forwardReachableSet J C Θ ξ₀ k αPre` and
`ξHat ∈ forwardReachableSet J C Θ ξ₀Hat k αHatPre` with `θ, θHat ∈ Θ` and
`αk, αHatk ∈ [cAlpha, CAlpha]` satisfy
`|r_i((ξ, θ), αk, (ξHat, θHat), αHatk)| ≤ μ_i ‖(Δζ, Δα)‖_∞^2`. -/
theorem abs_linearizationError_pgd_le
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))} {m L : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC_ne : C.Nonempty) (haff : IsAffineConstraint C)
    (hΘ : ParamAssumptions Θ)
    {cAlpha CAlpha : ℝ}
    {μ : StateIdx n d → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ i : StateIdx n d,
        vecL1Norm (gradFullPgdCoord (fullPgdStep (pgdStep J C)) i p.1 p.2 -
          gradFullPgdCoord (fullPgdStep (pgdStep J C)) i q.1 q.2) ≤
          μ i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)))
    {k : ℕ} {ξ₀ ξ₀Hat : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ S₀) (hξ₀Hat : ξ₀Hat ∈ S₀)
    {αPre αHatPre : Fin k → ℝ}
    (hαPre : ∀ j : Fin k, αPre j ∈ Set.Icc cAlpha CAlpha)
    (hαHatPre : ∀ j : Fin k, αHatPre j ∈ Set.Icc cAlpha CAlpha)
    {ξ ξHat : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ forwardReachableSet J C Θ ξ₀ k αPre)
    (hξHat : ξHat ∈ forwardReachableSet J C Θ ξ₀Hat k αHatPre)
    {θ θHat : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθHat : θHat ∈ Θ)
    {αk αHatk : ℝ} (hαk : αk ∈ Set.Icc cAlpha CAlpha) (hαHatk : αHatk ∈ Set.Icc cAlpha CAlpha)
    (i : StateIdx n d) :
    let ζ := stateVecOfPair ξ θ
    let ζHat := stateVecOfPair ξHat θHat
    |linearizationError (fullPgdStep (pgdStep J C)) ζ αk ζHat αHatk i| ≤
      μ i * (vecLInfNorm (Sum.elim (ζ - ζHat) (fun _ : Unit ↦ αk - αHatk))) ^ 2 := by
  intro ζ ζHat
  have hc1 := contDiff_fullPgdStep_of_isAffine hJ hC_ne haff
  have hconv := convex_trajStateControlDomain J C S₀ hΘ.convex cAlpha CAlpha
  have hp : (ζ, αk) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha := by
    refine ⟨?_, ?_, hαk⟩
    · simpa [ζ] using forwardReachableSet_subset_trajConvexHull
        J C S₀ Θ cAlpha CAlpha hξ₀ k hαPre hξ
    · simpa [ζ] using hθ
  have hq : (ζHat, αHatk) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha := by
    refine ⟨?_, ?_, hαHatk⟩
    · simpa [ζHat] using forwardReachableSet_subset_trajConvexHull
        J C S₀ Θ cAlpha CAlpha hξ₀Hat k hαHatPre hξHat
    · simpa [ζHat] using hθHat
  exact abs_linearizationError_le hconv hc1 hμ_nn hμ hp hq i

end LinearizationErrorBound

end Papers.arxiv_2604_27355

end
