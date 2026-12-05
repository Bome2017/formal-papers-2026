module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "CORAL: Constrained Oblique Rotation with Anchored Loadings for
   Fidelity-Constrained Decorrelation", arXiv:2608.15319, https://arxiv.org/abs/2608.15319.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lawrence V. Fulton, Christopher P. Fulton,
Arvind Sharma, and Aleksandar Tomić, "CORAL: Constrained Oblique Rotation with Anchored Loadings
for Fidelity-Constrained Decorrelation", arXiv:2608.15319 (v1), https://arxiv.org/abs/2608.15319.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2608.15319/README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Optimization.Nonconvex.ObliqueManifold.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2608_15319.Formulation

/-!
# Oblique-Manifold Reparameterization, Geometric Interpretation, ALM, and Dual Budget

Formalization under standard Lean axioms of Section 2.2 (oblique-manifold reparameterization,
compactness and attainment, geometric interpretation in Figure 1, and Augmented Lagrangian
formulation) and Section 2.3 (dual decorrelation-budget optimization problem, attainment,
monotonicity, and primal-dual bridge) of Lawrence V. Fulton, Christopher P. Fulton, Arvind Sharma,
and Aleksandar Tomić, *CORAL: Constrained Oblique Rotation with Anchored Loadings for
Fidelity-Constrained Decorrelation* (`arXiv:2608.15319v1`, https://arxiv.org/abs/2608.15319).

## Main declarations

- **Section 2.2 — Oblique manifold `\mathcal{OB}(p, p)` (`Matrix.unitColNormSet`) and equivalence**:
  `obliqueManifold`, `mem_obliqueManifold_iff_diagProj`, `isCompact_obliqueManifold`,
  `obliqueSphereHomeomorph`, `toOblique_mem_obliqueManifold_iff`,
  `ofOblique_mem_hasUnitTransformedVar_iff`, `orthogonalGroup_subset_obliqueManifold`,
  `obliqueSquaredDecorrelation`, `obliqueSquaredDecorrelation_toOblique`,
  `coralSquaredDecorrelation_ofOblique`, `coralObliqueFeasibleSet`,
  `toOblique_mem_coralObliqueFeasibleSet_iff`, `isCompact_coralObliqueFeasibleSet`,
  `isCompact_coralPrimalFeasibleSet`, `coralPrimalMinResidual`, `coralObliqueMinResidual`,
  `coralPrimalMinResidual_eq_coralObliqueMinResidual`,
  `exists_mem_coralPrimalFeasibleSet_eq_coralPrimalMinResidual`,
  `exists_mem_coralObliqueFeasibleSet_eq_coralObliqueMinResidual`,
  `nonempty_coralPrimalFeasibleSet_iff`, `coralPrimalFeasibleSet_eq_empty_iff`,
  `nonempty_coralPrimalFeasibleSet_iff_of_isStandardized`,
  `nonempty_coralObliqueFeasibleSet_iff`,
  `mem_coralPrimalFeasibleSet_and_eq_minResidual_iff_toOblique`,
  `mem_coralObliqueFeasibleSet_and_eq_minResidual_iff_ofOblique`.
- **Figure 1 (`\label{fig:coral-geometry}`) — Ellipsoids, spherical caps, and cosine-squared
  angle objective (`InnerProductGeometry.angle`)**:
  `ellipsoidFeasibleRegion`, `sphereFidelityCap`, `ellipsoidFeasibleEquivSphereFidelityCap`,
  `col_dotProduct_eq_cos_angle_of_mem_obliqueManifold`,
  `obliqueSquaredDecorrelation_eq_sum_cos_sq_angle`,
  `obliqueSquaredDecorrelation_eq_zero_iff_orthogonalGroup`,
  `mem_coralObliqueFeasibleSet_and_zero_iff`, `sourceCorrVec_ofOblique_diag_ge`.
- **Section 2.2 — Augmented Lagrangian (`\eqref{eq:alm}`)**:
  `fidelityViolation`, `coralAugmentedLagrangian`, `almMultiplierUpdate`,
  `almMultiplierUpdate_nonneg`, `almPenaltyTerm_eq_of_pos`, `almPenaltyTerm_eq_of_nonpos`,
  `almPenaltyTerm_nonpos_of_feasible_nonneg_multiplier`, `almPenaltyTerm_pos_of_infeasible`,
  `coralAugmentedLagrangian_eq_of_complementary_slackness`.
- **Section 2.3 — Dual decorrelation-budget optimization (`\eqref{eq:dual}`)**:
  `minSourceFidelity`, `abs_sourceFidelity_le_sqrt_diag`, `sourceFidelity_le_one_of_isStandardized`,
  `coralDualFeasibleMatrices`, `coralDualFeasibleMatrices_eq_empty_of_lt_zero`,
  `coralDualFeasibleSet_eq_empty_of_lt_zero`, `coralDualMaxFidelity`,
  `exists_mem_coralDualFeasibleSet_eq_coralDualMaxFidelity`, `isGreatest_dualFidelityValues`,
  `coralDualMaxFidelity_monotone`,
  `exists_mem_coralPrimalFeasibleSet_le_iff_le_coralDualMaxFidelity`.

## Source correspondence

From `sn-article.tex`:

- Section 2.2 (`\label{sec:oblique}`, lines 107–572): `\eqref{eq:primal}`,
  `\eqref{eq:reparameterization}`, `\eqref{eq:oblique}`, `\eqref{eq:primal-oblique}`,
  Figure 1 (`\label{fig:coral-geometry}`, panels (a)–(d)), and Augmented Lagrangian
  `\eqref{eq:alm}`.
- Section 2.3 (`\label{sec:dual}`, lines 573–587): `\eqref{eq:dual}`.

-/

public section

namespace Papers.arxiv_2608_15319

open Matrix
open scoped Matrix

/-! ### Section 2.2: Oblique manifold, primal-oblique equivalence, and attainment -/

section ObliqueReparameterization

/-- The oblique manifold `\mathcal{OB}(p, p) = {W : \mathrm{diag}(W^\top W) = 1}`
(`\eqref{eq:oblique}`), instantiated on the canonical shared carrier `Matrix.unitColNormSet`. -/
abbrev obliqueManifold (p : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  Matrix.unitColNormSet (Fin p) (Fin p)

/-- Membership in `obliqueManifold p` expressed columnwise as `∑ i, (W i j)^2 = 1`. -/
theorem mem_obliqueManifold_iff {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ} :
    W ∈ obliqueManifold p ↔ ∀ j : Fin p, ∑ i : Fin p, (W i j) ^ 2 = 1 :=
  Matrix.mem_unitColNormSet_iff

/-- Diagonal-projection characterization `\mathrm{diag}(W^\top W) = 1` of `obliqueManifold p`
(`\eqref{eq:oblique}`). -/
theorem mem_obliqueManifold_iff_diagProj {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ} :
    W ∈ obliqueManifold p ↔ Matrix.diagonal (Matrix.diag (Wᵀ * W)) = 1 := by
  rw [mem_obliqueManifold_iff]
  constructor
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.mul_apply, transpose_apply, sq] using h i
    · simp [hij]
  · intro h j
    have hjj := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M j j) h
    simpa [Matrix.mul_apply, transpose_apply, sq] using hjj

/-- Columnwise dot-product characterization `w_jᵀ w_j = 1` of `obliqueManifold p`. -/
theorem mem_obliqueManifold_iff_col_dotProduct_self {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ} :
    W ∈ obliqueManifold p ↔ ∀ j : Fin p, W.col j ⬝ᵥ W.col j = 1 := by
  rw [mem_obliqueManifold_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [dotProduct, col_apply, sq]

/-- Euclidean column-norm characterization `‖w_j‖₂ = 1` of `obliqueManifold p`. -/
theorem mem_obliqueManifold_iff_norm_col {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ} :
    W ∈ obliqueManifold p ↔
      ∀ j : Fin p, ‖(WithLp.toLp 2 (W.col j) : EuclideanSpace ℝ (Fin p))‖ = 1 :=
  Matrix.mem_unitColNormSet_iff_norm_col

/-- The oblique manifold `obliqueManifold p` is closed in `Matrix (Fin p) (Fin p) ℝ`. -/
theorem isClosed_obliqueManifold (p : ℕ) : IsClosed (obliqueManifold p) :=
  Matrix.isClosed_unitColNormSet (Fin p) (Fin p)

/-- The oblique manifold `obliqueManifold p` is compact in `Matrix (Fin p) (Fin p) ℝ`. -/
theorem isCompact_obliqueManifold (p : ℕ) : IsCompact (obliqueManifold p) :=
  Matrix.isCompact_unitColNormSet (Fin p) (Fin p)

/-- Canonical product-of-spheres homeomorphism
`\mathcal{OB}(p, p) ≃ₜ (Fin p → S^{p-1})`. -/
noncomputable def obliqueSphereHomeomorph (p : ℕ) :
    obliqueManifold p ≃ₜ (Fin p → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) where
  toFun W j :=
    ⟨WithLp.toLp 2 (W.1.col j),
      mem_sphere_zero_iff_norm.mpr (mem_obliqueManifold_iff_norm_col.mp W.2 j)⟩
  invFun f :=
    ⟨Matrix.of fun i j ↦ (f j).1 i,
      mem_obliqueManifold_iff_norm_col.mpr fun j ↦ by
        have h : (WithLp.toLp 2 ((Matrix.of fun i k ↦ (f k).1 i).col j) :
            EuclideanSpace ℝ (Fin p)) = (f j).1 := by
          ext i
          rfl
        rw [h]
        exact mem_sphere_zero_iff_norm.mp (f j).2⟩
  left_inv W := Subtype.ext (by ext i j; rfl)
  right_inv f := funext fun j ↦ Subtype.ext (by ext i; rfl)
  continuous_toFun := by
    refine continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
    have heq : (fun W : obliqueManifold p ↦
          (WithLp.toLp 2 (W.1.col j) : EuclideanSpace ℝ (Fin p))) =
        fun W : obliqueManifold p ↦ (EuclideanSpace.equiv (Fin p) ℝ).symm (W.1.col j) := rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_subtype_val.matrix_elem i j)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun f : Fin p → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      ((EuclideanSpace.equiv (Fin p) ℝ) (f j).1) i
    exact (continuous_apply i).comp
      ((EuclideanSpace.equiv (Fin p) ℝ).continuous.comp
        (continuous_subtype_val.comp (continuous_apply j)))

/-- Every orthogonal matrix `Q ∈ O(p)` belongs to `obliqueManifold p`. -/
theorem orthogonalGroup_subset_obliqueManifold (p : ℕ) :
    (Matrix.orthogonalGroup (Fin p) ℝ : Set (Matrix (Fin p) (Fin p) ℝ)) ⊆ obliqueManifold p := by
  intro Q hQ
  rw [mem_obliqueManifold_iff_diagProj, (mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- For positive-definite `R`, `toOblique R T` lies in `obliqueManifold p` if and only if
`HasUnitTransformedVar R T`. -/
theorem toOblique_mem_obliqueManifold_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) : toOblique R T ∈ obliqueManifold p ↔ HasUnitTransformedVar R T := by
  rw [mem_obliqueManifold_iff_col_dotProduct_self, hasUnitTransformedVar_def]
  exact forall_congr' fun j ↦ by rw [col_toOblique_dotProduct_self hR T j]

/-- For positive-definite `R`, `ofOblique R W` satisfies `HasUnitTransformedVar R (ofOblique R W)`
if and only if `W ∈ obliqueManifold p`. -/
theorem ofOblique_mem_hasUnitTransformedVar_iff {p : ℕ} {R W : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) : HasUnitTransformedVar R (ofOblique R W) ↔ W ∈ obliqueManifold p := by
  rw [← toOblique_mem_obliqueManifold_iff hR, toOblique_ofOblique hR]

/-- The squared-decorrelation objective on the oblique manifold:
`D_2(W) = ∑_{i < j} (w_iᵀ w_j)^2` (`\eqref{eq:primal-oblique}`). -/
def obliqueSquaredDecorrelation {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ ij : {x : Fin p × Fin p // x.1 < x.2}, (W.col ij.1.1 ⬝ᵥ W.col ij.1.2) ^ 2

/-- Definitional equation for `obliqueSquaredDecorrelation`. -/
theorem obliqueSquaredDecorrelation_def {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) :
    obliqueSquaredDecorrelation W =
      ∑ ij : {x : Fin p × Fin p // x.1 < x.2}, (W.col ij.1.1 ⬝ᵥ W.col ij.1.2) ^ 2 := by
  rw [obliqueSquaredDecorrelation]

/-- The oblique squared-decorrelation criterion is everywhere nonnegative. -/
theorem obliqueSquaredDecorrelation_nonneg {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ obliqueSquaredDecorrelation W :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For positive-definite `R`, `obliqueSquaredDecorrelation (toOblique R T)` equals
`coralSquaredDecorrelation R T`. -/
theorem obliqueSquaredDecorrelation_toOblique {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (T : Matrix (Fin p) (Fin p) ℝ) :
    obliqueSquaredDecorrelation (toOblique R T) = coralSquaredDecorrelation R T := by
  rw [obliqueSquaredDecorrelation_def, coralSquaredDecorrelation_def]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have h := congrArg (fun M ↦ M ij.1.1 ij.1.2) (transpose_toOblique_mul_self hR T)
  have hL : ((toOblique R T)ᵀ * toOblique R T) ij.1.1 ij.1.2 =
      (toOblique R T).col ij.1.1 ⬝ᵥ (toOblique R T).col ij.1.2 := by
    simp [Matrix.mul_apply, dotProduct]
  have hR' : (Tᵀ * R * T) ij.1.1 ij.1.2 = T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2 := by
    rw [← coralTransformedCov_def, coralTransformedCov_apply]
  rw [← hL, ← hR', h]

/-- For positive-definite `R`, `coralSquaredDecorrelation R (ofOblique R W)` equals
`obliqueSquaredDecorrelation W`. -/
theorem coralSquaredDecorrelation_ofOblique {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (W : Matrix (Fin p) (Fin p) ℝ) :
    coralSquaredDecorrelation R (ofOblique R W) = obliqueSquaredDecorrelation W := by
  rw [← obliqueSquaredDecorrelation_toOblique hR, toOblique_ofOblique hR]

private theorem continuous_col_dotProduct_mulVec_opt {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦ T.col i ⬝ᵥ R *ᵥ T.col j) := by
  have heq : (fun T : Matrix (Fin p) (Fin p) ℝ ↦ T.col i ⬝ᵥ R *ᵥ T.col j) =
      (fun T : Matrix (Fin p) (Fin p) ℝ ↦ (Tᵀ * R * T) i j) := by
    ext T
    rw [← coralTransformedCov_def, coralTransformedCov_apply]
  rw [heq]
  exact ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
    continuous_id).matrix_elem i j

/-- Continuity of `T ↦ coralSquaredDecorrelation R T`. -/
theorem continuous_coralSquaredDecorrelation {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦ coralSquaredDecorrelation R T) := by
  simp only [coralSquaredDecorrelation_def]
  suffices ∀ s : Finset {x : Fin p × Fin p // x.1 < x.2},
      Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦
        ∑ ij ∈ s, (T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2) ^ 2) from
    this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact ((continuous_col_dotProduct_mulVec_opt R a.1.1 a.1.2).pow 2).add ih

/-- Continuity of `W ↦ obliqueSquaredDecorrelation W`. -/
theorem continuous_obliqueSquaredDecorrelation (p : ℕ) :
    Continuous (fun W : Matrix (Fin p) (Fin p) ℝ ↦ obliqueSquaredDecorrelation W) := by
  have heq : (fun W : Matrix (Fin p) (Fin p) ℝ ↦ obliqueSquaredDecorrelation W) =
      (fun W : Matrix (Fin p) (Fin p) ℝ ↦
        coralSquaredDecorrelation (1 : Matrix (Fin p) (Fin p) ℝ) W) := by
    ext W
    simp [obliqueSquaredDecorrelation_def, coralSquaredDecorrelation_def]
  rw [heq]
  exact continuous_coralSquaredDecorrelation 1

/-- The oblique-manifold feasible set
`{W ∈ obliqueManifold p | ∀ j, ρ_min ≤ e_jᵀ R^{1/2} w_j}` (`\eqref{eq:primal-oblique}`). -/
def coralObliqueFeasibleSet {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ) :=
  {W ∈ obliqueManifold p | ∀ j : Fin p, ρ_min ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ W.col j}

/-- Definitional equation for `coralObliqueFeasibleSet`. -/
theorem coralObliqueFeasibleSet_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    coralObliqueFeasibleSet R ρ_min =
      {W ∈ obliqueManifold p | ∀ j : Fin p, ρ_min ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ W.col j} := by
  rw [coralObliqueFeasibleSet]

@[simp, grind =]
theorem mem_coralObliqueFeasibleSet_iff {p : ℕ} {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ} :
    W ∈ coralObliqueFeasibleSet R ρ_min ↔
      W ∈ obliqueManifold p ∧ ∀ j : Fin p, ρ_min ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ W.col j :=
  Iff.rfl

/-- For positive-definite `R`, `toOblique R T` lies in `coralObliqueFeasibleSet R ρ_min` if and
only if `T` lies in `coralPrimalFeasibleSet R ρ_min`. -/
theorem toOblique_mem_coralObliqueFeasibleSet_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ρ_min : ℝ) :
    toOblique R T ∈ coralObliqueFeasibleSet R ρ_min ↔ T ∈ coralPrimalFeasibleSet R ρ_min := by
  rw [mem_coralObliqueFeasibleSet_iff, mem_coralPrimalFeasibleSet_iff,
    toOblique_mem_obliqueManifold_iff hR, satisfiesFidelityFloor_def]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [sourceFidelity_eq_single_dotProduct_covSqrt_toOblique hR]

/-- For positive-definite `R`, `ofOblique R W` lies in `coralPrimalFeasibleSet R ρ_min` if and
only if `W` lies in `coralObliqueFeasibleSet R ρ_min`. -/
theorem ofOblique_mem_coralPrimalFeasibleSet_iff {p : ℕ} {R W : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ρ_min : ℝ) :
    ofOblique R W ∈ coralPrimalFeasibleSet R ρ_min ↔ W ∈ coralObliqueFeasibleSet R ρ_min := by
  rw [← toOblique_mem_coralObliqueFeasibleSet_iff hR ρ_min, toOblique_ofOblique hR]

/-- For positive-definite `R`, `ofOblique R` maps `coralObliqueFeasibleSet R ρ_min` onto
`coralPrimalFeasibleSet R ρ_min`. -/
theorem image_ofOblique_coralObliqueFeasibleSet {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ρ_min : ℝ) :
    ofOblique R '' coralObliqueFeasibleSet R ρ_min = coralPrimalFeasibleSet R ρ_min := by
  ext T
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact (ofOblique_mem_coralPrimalFeasibleSet_iff hR ρ_min).mpr hW
  · intro hT
    exact ⟨toOblique R T, (toOblique_mem_coralObliqueFeasibleSet_iff hR ρ_min).mpr hT,
      ofOblique_toOblique hR T⟩

/-- The oblique feasible set `coralObliqueFeasibleSet R ρ_min` is closed. -/
theorem isClosed_coralObliqueFeasibleSet {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    IsClosed (coralObliqueFeasibleSet R ρ_min) := by
  have heq : coralObliqueFeasibleSet R ρ_min = obliqueManifold p ∩
      ⋂ j : Fin p, {W : Matrix (Fin p) (Fin p) ℝ | ρ_min ≤ (covSqrt R * W) j j} := by
    ext W
    simp only [mem_coralObliqueFeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    have hmul : Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ W.col j = (covSqrt R * W) j j := by
      rw [← col_mul_eq_mulVec_col, single_one_dotProduct, col_apply]
    rw [hmul]
  rw [heq]
  refine (isClosed_obliqueManifold p).inter (isClosed_iInter fun j ↦ ?_)
  exact isClosed_Ici.preimage ((continuous_const.matrix_mul continuous_id).matrix_elem j j)

/-- The oblique feasible set `coralObliqueFeasibleSet R ρ_min` is compact. -/
theorem isCompact_coralObliqueFeasibleSet {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    IsCompact (coralObliqueFeasibleSet R ρ_min) :=
  (isCompact_obliqueManifold p).of_isClosed_subset (isClosed_coralObliqueFeasibleSet R ρ_min)
    (fun _ hW ↦ hW.1)

/-- For positive-definite `R`, the primal feasible set `coralPrimalFeasibleSet R ρ_min` is
compact. -/
theorem isCompact_coralPrimalFeasibleSet {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    (ρ_min : ℝ) : IsCompact (coralPrimalFeasibleSet R ρ_min) := by
  rw [← image_ofOblique_coralObliqueFeasibleSet hR ρ_min]
  have hcont : Continuous (ofOblique R) := by
    rw [show ofOblique R = fun W ↦ posDefInvSqrt R * W from funext (ofOblique_def R)]
    exact continuous_const.matrix_mul continuous_id
  exact (isCompact_coralObliqueFeasibleSet R ρ_min).image hcont

/-- Optimal value of the primal CORAL program (`\eqref{eq:primal}`):
`\inf_{T \in \mathrm{PrimalFeasible}} D_2(T)`. -/
noncomputable def coralPrimalMinResidual {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) : ℝ :=
  sInf (coralSquaredDecorrelation R '' coralPrimalFeasibleSet R ρ_min)

/-- Definitional equation for `coralPrimalMinResidual`. -/
theorem coralPrimalMinResidual_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    coralPrimalMinResidual R ρ_min =
      sInf (coralSquaredDecorrelation R '' coralPrimalFeasibleSet R ρ_min) := by
  rw [coralPrimalMinResidual]

/-- Optimal value of the oblique-manifold CORAL program (`\eqref{eq:primal-oblique}`):
`\inf_{W \in \mathrm{ObliqueFeasible}} D_2(W)`. -/
noncomputable def coralObliqueMinResidual {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) : ℝ :=
  sInf (obliqueSquaredDecorrelation '' coralObliqueFeasibleSet R ρ_min)

/-- Definitional equation for `coralObliqueMinResidual`. -/
theorem coralObliqueMinResidual_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    coralObliqueMinResidual R ρ_min =
      sInf (obliqueSquaredDecorrelation '' coralObliqueFeasibleSet R ρ_min) := by
  rw [coralObliqueMinResidual]

/-- Exact equivalence of the primal `\eqref{eq:primal}` and oblique-manifold
`\eqref{eq:primal-oblique}` optimization problems for positive-definite `R`. -/
theorem coralPrimalMinResidual_eq_coralObliqueMinResidual {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ρ_min : ℝ) :
    coralPrimalMinResidual R ρ_min = coralObliqueMinResidual R ρ_min := by
  rw [coralPrimalMinResidual_def, coralObliqueMinResidual_def]
  congr 1
  ext y
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨toOblique R T, (toOblique_mem_coralObliqueFeasibleSet_iff hR ρ_min).mpr hT,
      obliqueSquaredDecorrelation_toOblique hR T⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨ofOblique R W, (ofOblique_mem_coralPrimalFeasibleSet_iff hR ρ_min).mpr hW,
      coralSquaredDecorrelation_ofOblique hR W⟩

/-- Whenever `coralObliqueFeasibleSet R ρ_min` is nonempty, the oblique minimum
`coralObliqueMinResidual R ρ_min` is attained (`\eqref{eq:primal-oblique}`). -/
theorem exists_mem_coralObliqueFeasibleSet_eq_coralObliqueMinResidual {p : ℕ}
    (R : Matrix (Fin p) (Fin p) ℝ) {ρ_min : ℝ} (hne : (coralObliqueFeasibleSet R ρ_min).Nonempty) :
    ∃ W ∈ coralObliqueFeasibleSet R ρ_min,
      obliqueSquaredDecorrelation W = coralObliqueMinResidual R ρ_min := by
  have hcomp : IsCompact (obliqueSquaredDecorrelation '' coralObliqueFeasibleSet R ρ_min) :=
    (isCompact_coralObliqueFeasibleSet R ρ_min).image (continuous_obliqueSquaredDecorrelation p)
  exact (hcomp.isLeast_sInf (hne.image _)).1

/-- Whenever `R.PosDef` and `coralPrimalFeasibleSet R ρ_min` is nonempty, the primal minimum
`coralPrimalMinResidual R ρ_min` is attained (`\eqref{eq:primal}`). -/
theorem exists_mem_coralPrimalFeasibleSet_eq_coralPrimalMinResidual {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {ρ_min : ℝ}
    (hne : (coralPrimalFeasibleSet R ρ_min).Nonempty) :
    ∃ T ∈ coralPrimalFeasibleSet R ρ_min,
      coralSquaredDecorrelation R T = coralPrimalMinResidual R ρ_min := by
  have hcomp : IsCompact (coralSquaredDecorrelation R '' coralPrimalFeasibleSet R ρ_min) :=
    (isCompact_coralPrimalFeasibleSet hR ρ_min).image (continuous_coralSquaredDecorrelation R)
  exact (hcomp.isLeast_sInf (hne.image _)).1

end ObliqueReparameterization

/-! ### Figure 1 (`\label{fig:coral-geometry}`): Geometric interpretation in panels (a)–(d) -/

section GeometricInterpretation

/-- Figure 1(a): coordinate-specific feasible region `\mathcal{T}_j` on the unit-variance
ellipsoid in `t`-space (`{t | tᵀ R t = 1 ∧ ρ_min ≤ e_jᵀ R t}`). -/
def ellipsoidFeasibleRegion {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) (j : Fin p) :
    Set (Fin p → ℝ) :=
  {t | t ⬝ᵥ R *ᵥ t = 1 ∧ ρ_min ≤ Pi.single j 1 ⬝ᵥ R *ᵥ t}

/-- Definitional equation for `ellipsoidFeasibleRegion`. -/
theorem ellipsoidFeasibleRegion_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ)
    (j : Fin p) :
    ellipsoidFeasibleRegion R ρ_min j =
      {t | t ⬝ᵥ R *ᵥ t = 1 ∧ ρ_min ≤ Pi.single j 1 ⬝ᵥ R *ᵥ t} := by
  rw [ellipsoidFeasibleRegion]

@[simp, grind =]
theorem mem_ellipsoidFeasibleRegion_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ}
    {j : Fin p} {t : Fin p → ℝ} :
    t ∈ ellipsoidFeasibleRegion R ρ_min j ↔
      t ⬝ᵥ R *ᵥ t = 1 ∧ ρ_min ≤ Pi.single j 1 ⬝ᵥ R *ᵥ t :=
  Iff.rfl

/-- Figure 1(a): `T` is primal-feasible iff each column `T.col j` lies in `\mathcal{T}_j`. -/
theorem mem_coralPrimalFeasibleSet_iff_forall_col_mem_ellipsoidFeasibleRegion {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ} :
    T ∈ coralPrimalFeasibleSet R ρ_min ↔
      ∀ j : Fin p, T.col j ∈ ellipsoidFeasibleRegion R ρ_min j := by
  rw [mem_coralPrimalFeasibleSet_iff, hasUnitTransformedVar_def, satisfiesFidelityFloor_def]
  simp only [sourceFidelity_def, mem_ellipsoidFeasibleRegion_iff, forall_and]

/-- Figure 1(b): coordinate-specific spherical fidelity cap `\mathcal{F}_j` on the unit
hypersphere in `w`-space (`{w | wᵀ w = 1 ∧ ρ_min ≤ e_jᵀ R^{1/2} w}`). -/
def sphereFidelityCap {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) (j : Fin p) :
    Set (Fin p → ℝ) :=
  {w | w ⬝ᵥ w = 1 ∧ ρ_min ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ w}

/-- Definitional equation for `sphereFidelityCap`. -/
theorem sphereFidelityCap_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) (j : Fin p) :
    sphereFidelityCap R ρ_min j = {w | w ⬝ᵥ w = 1 ∧ ρ_min ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ w} := by
  rw [sphereFidelityCap]

@[simp, grind =]
theorem mem_sphereFidelityCap_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ}
    {j : Fin p} {w : Fin p → ℝ} :
    w ∈ sphereFidelityCap R ρ_min j ↔ w ⬝ᵥ w = 1 ∧ ρ_min ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ w :=
  Iff.rfl

/-- Figure 1(b)–(c): `W ∈ coralObliqueFeasibleSet R ρ_min` if and only if each column `W.col j`
lies in the fidelity cap `\mathcal{F}_j`. -/
theorem mem_coralObliqueFeasibleSet_iff_forall_col_mem_sphereFidelityCap {p : ℕ}
    {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ} :
    W ∈ coralObliqueFeasibleSet R ρ_min ↔ ∀ j : Fin p, W.col j ∈ sphereFidelityCap R ρ_min j := by
  rw [mem_coralObliqueFeasibleSet_iff, mem_obliqueManifold_iff_col_dotProduct_self]
  simp only [mem_sphereFidelityCap_iff, forall_and]

/-- Figure 1(a)→(b): for positive-definite `R`, `t ↦ R^{1/2} *ᵥ t` preserves membership between
`\mathcal{T}_j` and `\mathcal{F}_j`. -/
theorem mulVec_covSqrt_mem_sphereFidelityCap_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ρ_min : ℝ) (j : Fin p) (t : Fin p → ℝ) :
    covSqrt R *ᵥ t ∈ sphereFidelityCap R ρ_min j ↔ t ∈ ellipsoidFeasibleRegion R ρ_min j := by
  have hsym : (covSqrt R)ᵀ = covSqrt R := isSymm_covSqrt R
  have hnorm : (covSqrt R *ᵥ t) ⬝ᵥ (covSqrt R *ᵥ t) = t ⬝ᵥ R *ᵥ t := by
    calc (covSqrt R *ᵥ t) ⬝ᵥ (covSqrt R *ᵥ t)
      _ = (covSqrt R *ᵥ t) ᵥ* covSqrt R ⬝ᵥ t := dotProduct_mulVec _ _ _
      _ = t ᵥ* ((covSqrt R)ᵀ * covSqrt R) ⬝ᵥ t := by rw [vecMul_mulVec]
      _ = t ᵥ* R ⬝ᵥ t := by rw [hsym, hR.posSemidef.covSqrt_mul_self]
      _ = t ⬝ᵥ R *ᵥ t := (dotProduct_mulVec _ _ _).symm
  have hfid : Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ (covSqrt R *ᵥ t) = Pi.single j 1 ⬝ᵥ R *ᵥ t := by
    rw [mulVec_mulVec, hR.posSemidef.covSqrt_mul_self]
  simp only [mem_sphereFidelityCap_iff, mem_ellipsoidFeasibleRegion_iff, hnorm, hfid]

/-- Figure 1(b)→(a): for positive-definite `R`, `w ↦ R^{-1/2} *ᵥ w` sends `\mathcal{F}_j` into
`\mathcal{T}_j`. -/
theorem mulVec_posDefInvSqrt_mem_ellipsoidFeasibleRegion_iff {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) (j : Fin p) (w : Fin p → ℝ) :
    posDefInvSqrt R *ᵥ w ∈ ellipsoidFeasibleRegion R ρ_min j ↔ w ∈ sphereFidelityCap R ρ_min j := by
  rw [← mulVec_covSqrt_mem_sphereFidelityCap_iff hR, mulVec_mulVec, hR.covSqrt_mul_posDefInvSqrt,
    one_mulVec]

/-- Bijection between the coordinate-specific ellipsoid feasible region `\mathcal{T}_j` and the
spherical fidelity cap `\mathcal{F}_j` induced by `t ↦ R^{1/2} *ᵥ t` (Figure 1(a)–(b)). -/
noncomputable def ellipsoidFeasibleEquivSphereFidelityCap {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) (j : Fin p) :
    ellipsoidFeasibleRegion R ρ_min j ≃ sphereFidelityCap R ρ_min j where
  toFun t := ⟨covSqrt R *ᵥ t.1, (mulVec_covSqrt_mem_sphereFidelityCap_iff hR ρ_min j t.1).mpr t.2⟩
  invFun w := ⟨posDefInvSqrt R *ᵥ w.1,
    (mulVec_posDefInvSqrt_mem_ellipsoidFeasibleRegion_iff hR ρ_min j w.1).mpr w.2⟩
  left_inv t := Subtype.ext <| by
    dsimp only
    rw [mulVec_mulVec, hR.posDefInvSqrt_mul_covSqrt, one_mulVec]
  right_inv w := Subtype.ext <| by
    dsimp only
    rw [mulVec_mulVec, hR.covSqrt_mul_posDefInvSqrt, one_mulVec]

@[simp, grind =]
theorem ellipsoidFeasibleEquivSphereFidelityCap_apply {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) (j : Fin p)
    (t : ellipsoidFeasibleRegion R ρ_min j) :
    (ellipsoidFeasibleEquivSphereFidelityCap hR ρ_min j t : Fin p → ℝ) = covSqrt R *ᵥ t.1 := by
  rw [ellipsoidFeasibleEquivSphereFidelityCap]
  rfl

@[simp, grind =]
theorem ellipsoidFeasibleEquivSphereFidelityCap_symm_apply {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) (j : Fin p)
    (w : sphereFidelityCap R ρ_min j) :
    ((ellipsoidFeasibleEquivSphereFidelityCap hR ρ_min j).symm w : Fin p → ℝ) =
      posDefInvSqrt R *ᵥ w.1 := by
  rw [ellipsoidFeasibleEquivSphereFidelityCap]
  rfl

/-- Image characterization of the bijection between `ellipsoidFeasibleRegion` and
`sphereFidelityCap`. -/
theorem image_ellipsoidFeasibleRegion_eq_sphereFidelityCap {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) (j : Fin p) :
    (fun t : Fin p → ℝ ↦ covSqrt R *ᵥ t) '' ellipsoidFeasibleRegion R ρ_min j =
      sphereFidelityCap R ρ_min j := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (mulVec_covSqrt_mem_sphereFidelityCap_iff hR ρ_min j t).mpr ht
  · intro hw
    refine ⟨posDefInvSqrt R *ᵥ w,
      (mulVec_posDefInvSqrt_mem_ellipsoidFeasibleRegion_iff hR ρ_min j w).mpr hw, ?_⟩
    dsimp only
    rw [mulVec_mulVec, hR.covSqrt_mul_posDefInvSqrt, one_mulVec]

/-- Figure 1(c): for any `W ∈ obliqueManifold p`, the pairwise inner product `w_iᵀ w_j` equals the
cosine of the unoriented Euclidean angle `InnerProductGeometry.angle` between `w_i` and `w_j`. -/
theorem col_dotProduct_eq_cos_angle_of_mem_obliqueManifold {p : ℕ}
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W ∈ obliqueManifold p) (i j : Fin p) :
    W.col i ⬝ᵥ W.col j =
      Real.cos (InnerProductGeometry.angle
        (WithLp.toLp 2 (W.col i) : EuclideanSpace ℝ (Fin p))
        (WithLp.toLp 2 (W.col j) : EuclideanSpace ℝ (Fin p))) := by
  have hnorm := mem_obliqueManifold_iff_norm_col.mp hW
  have hcos := InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (hnorm i) (hnorm j)
  have hdot : inner ℝ (WithLp.toLp 2 (W.col i) : EuclideanSpace ℝ (Fin p))
      (WithLp.toLp 2 (W.col j) : EuclideanSpace ℝ (Fin p)) = W.col i ⬝ᵥ W.col j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  exact hdot.symm.trans hcos

/-- Figure 1(c): for `W ∈ obliqueManifold p`, `obliqueSquaredDecorrelation W` equals the sum of
squared cosines `∑_{i < j} cos^2 θ_{ij}` (`sn-article.tex:472-480`). -/
theorem obliqueSquaredDecorrelation_eq_sum_cos_sq_angle {p : ℕ}
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W ∈ obliqueManifold p) :
    obliqueSquaredDecorrelation W =
      ∑ ij : {x : Fin p × Fin p // x.1 < x.2},
        (Real.cos (InnerProductGeometry.angle
          (WithLp.toLp 2 (W.col ij.1.1) : EuclideanSpace ℝ (Fin p))
          (WithLp.toLp 2 (W.col ij.1.2) : EuclideanSpace ℝ (Fin p)))) ^ 2 := by
  rw [obliqueSquaredDecorrelation_def]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [col_dotProduct_eq_cos_angle_of_mem_obliqueManifold hW ij.1.1 ij.1.2]

/-- For `W ∈ obliqueManifold p`, `obliqueSquaredDecorrelation W = 0` if and only if
`W ∈ O(p)`. -/
theorem obliqueSquaredDecorrelation_eq_zero_iff_orthogonalGroup {p : ℕ}
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W ∈ obliqueManifold p) :
    obliqueSquaredDecorrelation W = 0 ↔ W ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  have hunit1 : HasUnitTransformedVar (1 : Matrix (Fin p) (Fin p) ℝ) W := by
    rw [hasUnitTransformedVar_def]
    intro j
    simpa [one_mulVec] using (mem_obliqueManifold_iff_col_dotProduct_self.mp hW) j
  have hdecor : obliqueSquaredDecorrelation W = coralSquaredDecorrelation 1 W := by
    simp [obliqueSquaredDecorrelation_def, coralSquaredDecorrelation_def]
  rw [hdecor, coralSquaredDecorrelation_eq_zero_iff_mul_eq_one isSymm_one hunit1,
    Matrix.mul_one, mem_orthogonalGroup_iff']

/-- Figure 1(c) exact-decorrelation caption (`sn-article.tex:536`): exact decorrelation on the
fidelity caps `\mathcal{F}_j` occurs if and only if the caps admit an orthogonal frame
`W ∈ O(p)`. -/
theorem mem_coralObliqueFeasibleSet_and_zero_iff {p : ℕ}
    {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ} :
    (W ∈ coralObliqueFeasibleSet R ρ_min ∧ obliqueSquaredDecorrelation W = 0) ↔
      (W ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
        ∀ j : Fin p, W.col j ∈ sphereFidelityCap R ρ_min j) := by
  constructor
  · rintro ⟨hW, hz⟩
    exact ⟨(obliqueSquaredDecorrelation_eq_zero_iff_orthogonalGroup hW.1).mp hz,
      mem_coralObliqueFeasibleSet_iff_forall_col_mem_sphereFidelityCap.mp hW⟩
  · rintro ⟨hQ, hcaps⟩
    have hWob : W ∈ obliqueManifold p := orthogonalGroup_subset_obliqueManifold p hQ
    exact ⟨mem_coralObliqueFeasibleSet_iff_forall_col_mem_sphereFidelityCap.mpr hcaps,
      (obliqueSquaredDecorrelation_eq_zero_iff_orthogonalGroup hWob).mpr hQ⟩

/-- Figure 1(d): mapping `W` back via `t_j = R^{-1/2} w_j` gives `c_j = R t_j = R^{1/2} w_j`
whose `j`-th entry satisfies `c_{jj} ≥ ρ_min` whenever `w_j ∈ sphereFidelityCap R ρ_min j`. -/
theorem sourceCorrVec_ofOblique_diag_ge {p : ℕ} {R W : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) {ρ_min : ℝ} {j : Fin p} (hw : W.col j ∈ sphereFidelityCap R ρ_min j) :
    ρ_min ≤ sourceCorrVec R (ofOblique R W) j j := by
  rw [sourceCorrVec_ofOblique hR W j, ← single_one_dotProduct j (covSqrt R *ᵥ W.col j)]
  exact hw.2

end GeometricInterpretation

/-! ### Section 2.2: Augmented Lagrangian formulation (`\eqref{eq:alm}`) -/

section AugmentedLagrangian

/-- The `j`-th fidelity violation `g_j(W) = ρ_min - e_jᵀ R^{1/2} w_j` in the oblique-manifold
parameterization (`sn-article.tex:543`). -/
noncomputable def fidelityViolation {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ)
    (j : Fin p) : ℝ :=
  ρ_min - Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ W.col j

/-- Definitional equation for `fidelityViolation`. -/
theorem fidelityViolation_def {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) (j : Fin p) :
    fidelityViolation R W ρ_min j = ρ_min - Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ W.col j := by
  rw [fidelityViolation]

/-- Nonpositivity of `fidelityViolation R W ρ_min j` is equivalent to satisfying the `j`-th
source-fidelity floor in `W`-coordinates. -/
theorem fidelityViolation_le_zero_iff {p : ℕ} {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min : ℝ}
    {j : Fin p} :
    fidelityViolation R W ρ_min j ≤ 0 ↔ ρ_min ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ W.col j := by
  rw [fidelityViolation_def, sub_nonpos]

/-- The Augmented Lagrangian objective `\mathcal{L}_\eta(W, \lambda)` on the oblique manifold
(`\eqref{eq:alm}`):
`D_2(W) + (1 / (2 * η)) * ∑ j, (max(0, λ_j + η g_j(W))^2 - λ_j^2)`. -/
noncomputable def coralAugmentedLagrangian {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ)
    (ρ_min η : ℝ) (lam : Fin p → ℝ) : ℝ :=
  obliqueSquaredDecorrelation W +
    (1 / (2 * η)) * ∑ j : Fin p,
      ((max 0 (lam j + η * fidelityViolation R W ρ_min j)) ^ 2 - (lam j) ^ 2)

/-- Definitional equation for `coralAugmentedLagrangian`. -/
theorem coralAugmentedLagrangian_def {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ) (ρ_min η : ℝ)
    (lam : Fin p → ℝ) :
    coralAugmentedLagrangian R W ρ_min η lam =
      obliqueSquaredDecorrelation W +
        (1 / (2 * η)) * ∑ j : Fin p,
          ((max 0 (lam j + η * fidelityViolation R W ρ_min j)) ^ 2 - (lam j) ^ 2) := by
  rw [coralAugmentedLagrangian]

/-- The projected ALM dual multiplier update `max 0 (λ_j + η g_j(W))` (`sn-article.tex:560-563`). -/
noncomputable def almMultiplierUpdate {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ) (ρ_min η : ℝ)
    (lam : Fin p → ℝ) (j : Fin p) : ℝ :=
  max 0 (lam j + η * fidelityViolation R W ρ_min j)

/-- Definitional equation for `almMultiplierUpdate`. -/
theorem almMultiplierUpdate_def {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ) (ρ_min η : ℝ)
    (lam : Fin p → ℝ) (j : Fin p) :
    almMultiplierUpdate R W ρ_min η lam j =
      max 0 (lam j + η * fidelityViolation R W ρ_min j) := by
  rw [almMultiplierUpdate]

/-- Every updated ALM dual multiplier is nonnegative. -/
theorem almMultiplierUpdate_nonneg {p : ℕ} (R W : Matrix (Fin p) (Fin p) ℝ) (ρ_min η : ℝ)
    (lam : Fin p → ℝ) (j : Fin p) :
    0 ≤ almMultiplierUpdate R W ρ_min η lam j :=
  le_max_left 0 _

/-- When `η ≠ 0` and the shifted multiplier `λ_j + η g_j(W)` is strictly positive, the `j`-th
augmented penalty term reduces to `λ_j g_j(W) + (η / 2) g_j(W)^2` (`sn-article.tex:566-568`). -/
theorem almPenaltyTerm_eq_of_pos {p : ℕ} {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min η : ℝ}
    {lam : Fin p → ℝ} {j : Fin p} (hη : η ≠ 0)
    (hpos : 0 < lam j + η * fidelityViolation R W ρ_min j) :
    ((max 0 (lam j + η * fidelityViolation R W ρ_min j)) ^ 2 - (lam j) ^ 2) / (2 * η) =
      lam j * fidelityViolation R W ρ_min j + (η / 2) * (fidelityViolation R W ρ_min j) ^ 2 := by
  rw [max_eq_right hpos.le]
  field_simp [hη]
  ring

/-- When `λ_j + η g_j(W) ≤ 0`, the `j`-th augmented penalty term reduces to `-λ_j^2 / (2 η)`. -/
theorem almPenaltyTerm_eq_of_nonpos {p : ℕ} {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min η : ℝ}
    {lam : Fin p → ℝ} {j : Fin p} (hle : lam j + η * fidelityViolation R W ρ_min j ≤ 0) :
    ((max 0 (lam j + η * fidelityViolation R W ρ_min j)) ^ 2 - (lam j) ^ 2) / (2 * η) =
      -(lam j) ^ 2 / (2 * η) := by
  rw [max_eq_left hle]
  ring

/-- For `η > 0`, `lam j ≥ 0`, and feasible `W` (`fidelityViolation R W ρ_min j ≤ 0`), the `j`-th
ALM penalty term is nonpositive, preventing satisfied inequality constraints from incurring a
positive penalty (`sn-article.tex:568-570`). -/
theorem almPenaltyTerm_nonpos_of_feasible_nonneg_multiplier {p : ℕ}
    {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min η : ℝ} {lam : Fin p → ℝ} {j : Fin p}
    (hη : 0 < η) (hlam : 0 ≤ lam j) (hg : fidelityViolation R W ρ_min j ≤ 0) :
    ((max 0 (lam j + η * fidelityViolation R W ρ_min j)) ^ 2 - (lam j) ^ 2) / (2 * η) ≤ 0 := by
  have hshift : lam j + η * fidelityViolation R W ρ_min j ≤ lam j := by
    nlinarith
  have hmax_le : max 0 (lam j + η * fidelityViolation R W ρ_min j) ≤ lam j :=
    max_le hlam hshift
  have hsq : (max 0 (lam j + η * fidelityViolation R W ρ_min j)) ^ 2 ≤ (lam j) ^ 2 :=
    sq_le_sq' (by linarith [le_max_left 0 (lam j + η * fidelityViolation R W ρ_min j)]) hmax_le
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by positivity)

/-- For `η > 0`, `lam j ≥ 0`, and infeasible `W` at coordinate `j`
(`0 < fidelityViolation R W ρ_min j`), the `j`-th ALM penalty term is strictly positive. -/
theorem almPenaltyTerm_pos_of_infeasible {p : ℕ}
    {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min η : ℝ} {lam : Fin p → ℝ} {j : Fin p}
    (hη : 0 < η) (hlam : 0 ≤ lam j) (hg : 0 < fidelityViolation R W ρ_min j) :
    0 < ((max 0 (lam j + η * fidelityViolation R W ρ_min j)) ^ 2 - (lam j) ^ 2) / (2 * η) := by
  have hpos : 0 < lam j + η * fidelityViolation R W ρ_min j := by nlinarith
  rw [almPenaltyTerm_eq_of_pos hη.ne' hpos]
  nlinarith [sq_pos_of_pos hg]

/-- Under primal feasibility (`∀ j, g_j(W) ≤ 0`), nonnegative multipliers (`∀ j, 0 ≤ lam j`), and
complementary slackness (`∀ j, lam j * g_j(W) = 0`), the Augmented Lagrangian equals
`obliqueSquaredDecorrelation W` exactly. -/
theorem coralAugmentedLagrangian_eq_of_complementary_slackness {p : ℕ}
    {R W : Matrix (Fin p) (Fin p) ℝ} {ρ_min η : ℝ} {lam : Fin p → ℝ} (hη : 0 < η)
    (hlam : ∀ j : Fin p, 0 ≤ lam j) (hg : ∀ j : Fin p, fidelityViolation R W ρ_min j ≤ 0)
    (hcs : ∀ j : Fin p, lam j * fidelityViolation R W ρ_min j = 0) :
    coralAugmentedLagrangian R W ρ_min η lam = obliqueSquaredDecorrelation W := by
  rw [coralAugmentedLagrangian_def]
  have hsum : ∑ j : Fin p,
      ((max 0 (lam j + η * fidelityViolation R W ρ_min j)) ^ 2 - (lam j) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases mul_eq_zero.mp (hcs j) with hlj | hgj
    · have hnonpos : lam j + η * fidelityViolation R W ρ_min j ≤ 0 := by
        rw [hlj, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hη.le (hg j)
      rw [max_eq_left hnonpos, hlj]
      ring
    · rw [hgj, mul_zero, add_zero, max_eq_right (hlam j), sub_self]
  rw [hsum, mul_zero, add_zero]

end AugmentedLagrangian

/-! ### Section 2.3: Dual decorrelation-budget optimization (`\eqref{eq:dual}`) -/

section DualOptimization

/-- Minimum source fidelity `\min_j e_jᵀ R t_j` achieved across all `p` transformed coordinates by
`T` (`\eqref{eq:dual}`). -/
noncomputable def minSourceFidelity {p : ℕ} [NeZero p] (R T : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ sourceFidelity R T j)

/-- Definitional equation for `minSourceFidelity`. -/
theorem minSourceFidelity_def {p : ℕ} [NeZero p] (R T : Matrix (Fin p) (Fin p) ℝ) :
    minSourceFidelity R T =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ sourceFidelity R T j) := by
  rw [minSourceFidelity]

/-- Every coordinate's source fidelity `sourceFidelity R T j` is at least
`minSourceFidelity R T`. -/
theorem minSourceFidelity_le {p : ℕ} [NeZero p] (R T : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    minSourceFidelity R T ≤ sourceFidelity R T j :=
  Finset.inf'_le (fun k : Fin p ↦ sourceFidelity R T k) (Finset.mem_univ j)

@[simp, grind =]
theorem le_minSourceFidelity_iff {p : ℕ} [NeZero p] {R T : Matrix (Fin p) (Fin p) ℝ} {γ : ℝ} :
    γ ≤ minSourceFidelity R T ↔ ∀ j : Fin p, γ ≤ sourceFidelity R T j := by
  simp [minSourceFidelity_def]

/-- `SatisfiesFidelityFloor R T γ` holds if and only if `γ ≤ minSourceFidelity R T`. -/
theorem satisfiesFidelityFloor_iff_le_minSourceFidelity {p : ℕ} [NeZero p]
    {R T : Matrix (Fin p) (Fin p) ℝ} {γ : ℝ} :
    SatisfiesFidelityFloor R T γ ↔ γ ≤ minSourceFidelity R T :=
  (satisfiesFidelityFloor_def R T γ).trans le_minSourceFidelity_iff.symm

/-- Continuity of `T ↦ minSourceFidelity R T`. -/
theorem continuous_minSourceFidelity {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦ minSourceFidelity R T) := by
  have hcoord (j : Fin p) :
      Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦ sourceFidelity R T j) := by
    have heq : (fun T : Matrix (Fin p) (Fin p) ℝ ↦ sourceFidelity R T j) =
        (fun T : Matrix (Fin p) (Fin p) ℝ ↦ (R * T) j j) := by
      ext T
      exact sourceFidelity_eq_mul_apply R T j
    rw [heq]
    exact (continuous_const.matrix_mul continuous_id).matrix_elem j j
  have hind (s : Finset (Fin p)) (hs : s.Nonempty) :
      Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦
        s.inf' hs (fun j ↦ sourceFidelity R T j)) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j => simpa only [Finset.inf'_singleton] using hcoord j
    | cons j s hjs hs ih => simpa only [Finset.inf'_cons hs] using (hcoord j).inf ih
  simp_rw [minSourceFidelity_def]
  exact hind Finset.univ Finset.univ_nonempty

/-- Cauchy–Schwarz bound on source fidelity: for positive-definite `R` and any unit-variance column
`t_jᵀ R t_j = 1`, `|sourceFidelity R T j| ≤ √(R j j)`. -/
theorem abs_sourceFidelity_le_sqrt_diag {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) {j : Fin p} (hunit : T.col j ⬝ᵥ R *ᵥ T.col j = 1) :
    |sourceFidelity R T j| ≤ Real.sqrt (R j j) := by
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (covSqrt R *ᵥ Pi.single j 1)
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (covSqrt R *ᵥ T.col j)
  have hsym : (covSqrt R)ᵀ = covSqrt R := isSymm_covSqrt R
  have hinner : inner ℝ u v = sourceFidelity R T j := by
    have hdot : inner ℝ u v = (covSqrt R *ᵥ Pi.single j 1) ⬝ᵥ (covSqrt R *ᵥ T.col j) := by
      simp only [u, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot, dotProduct_mulVec, vecMul_mulVec, hsym, hR.posSemidef.covSqrt_mul_self,
      ← dotProduct_mulVec, sourceFidelity_def]
  have hu_norm : ‖u‖ = Real.sqrt (R j j) := by
    have hu_sq : ‖u‖ ^ 2 = R j j := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hdot : (covSqrt R *ᵥ Pi.single j 1) ⬝ᵥ (covSqrt R *ᵥ Pi.single j 1) = R j j := by
        rw [dotProduct_mulVec, vecMul_mulVec, hsym, hR.posSemidef.covSqrt_mul_self,
          ← dotProduct_mulVec, single_one_dotProduct, mulVec_single_one, col_apply]
      simpa only [u, dotProduct, sq] using hdot
    rw [← hu_sq, Real.sqrt_sq (norm_nonneg u)]
  have hv_norm : ‖v‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hdot : (covSqrt R *ᵥ T.col j) ⬝ᵥ (covSqrt R *ᵥ T.col j) = 1 := by
        rw [dotProduct_mulVec, vecMul_mulVec, hsym, hR.posSemidef.covSqrt_mul_self,
          ← dotProduct_mulVec, hunit]
      simpa only [v, dotProduct, sq] using hdot
    nlinarith [norm_nonneg v]
  have hcs := abs_real_inner_le_norm u v
  rwa [hinner, hu_norm, hv_norm, mul_one] at hcs

/-- For a positive-definite standardized correlation matrix `R` (`R j j = 1`), any transformation
column with unit transformed variance satisfies `sourceFidelity R T j ≤ 1`. -/
theorem sourceFidelity_le_one_of_isStandardized {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (hstd : R.IsStandardized) {j : Fin p} (hunit : T.col j ⬝ᵥ R *ᵥ T.col j = 1) :
    sourceFidelity R T j ≤ 1 := by
  have habs := abs_sourceFidelity_le_sqrt_diag hR hunit
  rw [hstd j, Real.sqrt_one] at habs
  exact (abs_le.mp habs).2

/-- For a positive-definite standardized correlation matrix `R` and `HasUnitTransformedVar R T`,
`minSourceFidelity R T ≤ 1`. -/
theorem minSourceFidelity_le_one_of_hasUnitTransformedVar {p : ℕ} [NeZero p]
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hstd : R.IsStandardized)
    (hT : HasUnitTransformedVar R T) : minSourceFidelity R T ≤ 1 :=
  (minSourceFidelity_le R T 0).trans
    (sourceFidelity_le_one_of_isStandardized hR hstd ((hasUnitTransformedVar_def R T).mp hT 0))

/-- Transformation matrices `T` eligible at dual decorrelation budget `ε`:
`{T | HasUnitTransformedVar R T ∧ coralSquaredDecorrelation R T ≤ ε}` (`\eqref{eq:dual}`). -/
def coralDualFeasibleMatrices {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ) :=
  {T | HasUnitTransformedVar R T ∧ coralSquaredDecorrelation R T ≤ ε}

/-- Definitional equation for `coralDualFeasibleMatrices`. -/
theorem coralDualFeasibleMatrices_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    coralDualFeasibleMatrices R ε =
      {T | HasUnitTransformedVar R T ∧ coralSquaredDecorrelation R T ≤ ε} := by
  rw [coralDualFeasibleMatrices]

@[simp, grind =]
theorem mem_coralDualFeasibleMatrices_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ} :
    T ∈ coralDualFeasibleMatrices R ε ↔
      HasUnitTransformedVar R T ∧ coralSquaredDecorrelation R T ≤ ε :=
  Iff.rfl

/-- Bridge between `(T, γ) ∈ coralDualFeasibleSet R ε` and `coralDualFeasibleMatrices R ε`. -/
theorem mem_coralDualFeasibleSet_iff_mem_coralDualFeasibleMatrices {p : ℕ} [NeZero p]
    {R T : Matrix (Fin p) (Fin p) ℝ} {γ ε : ℝ} :
    (T, γ) ∈ coralDualFeasibleSet R ε ↔
      T ∈ coralDualFeasibleMatrices R ε ∧ γ ≤ minSourceFidelity R T := by
  rw [mem_coralDualFeasibleSet_iff, mem_coralDualFeasibleMatrices_iff,
    satisfiesFidelityFloor_iff_le_minSourceFidelity]
  tauto

/-- For positive-definite `R` and nonnegative budget `0 ≤ ε`, `posDefInvSqrt R` belongs to
`coralDualFeasibleMatrices R ε`. -/
theorem nonempty_coralDualFeasibleMatrices {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    (coralDualFeasibleMatrices R ε).Nonempty := by
  refine ⟨posDefInvSqrt R, ?_, ?_⟩
  · exact hasUnitTransformedVar_of_mem_exactDecorrelatorSet
      (posDefInvSqrt_mem_exactDecorrelatorSet hR)
  · rw [coralSquaredDecorrelation_eq_zero_of_mem_exactDecorrelatorSet
      (posDefInvSqrt_mem_exactDecorrelatorSet hR)]
    exact hε

/-- For positive-definite `R`, `coralDualFeasibleMatrices R ε` is compact. -/
theorem isCompact_coralDualFeasibleMatrices {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ε : ℝ) : IsCompact (coralDualFeasibleMatrices R ε) := by
  have heq : coralDualFeasibleMatrices R ε =
      (ofOblique R '' obliqueManifold p) ∩
        {T : Matrix (Fin p) (Fin p) ℝ | coralSquaredDecorrelation R T ≤ ε} := by
    ext T
    simp only [mem_coralDualFeasibleMatrices_iff, Set.mem_inter_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    refine and_congr_left fun _ ↦ ⟨fun hT ↦ ?_, ?_⟩
    · exact ⟨toOblique R T, (toOblique_mem_obliqueManifold_iff hR).mpr hT,
        ofOblique_toOblique hR T⟩
    · rintro ⟨W, hW, rfl⟩
      exact (ofOblique_mem_hasUnitTransformedVar_iff hR).mpr hW
  rw [heq]
  have hcont : Continuous (ofOblique R) := by
    rw [show ofOblique R = fun W ↦ posDefInvSqrt R * W from funext (ofOblique_def R)]
    exact continuous_const.matrix_mul continuous_id
  have hcomp : IsCompact (ofOblique R '' obliqueManifold p) :=
    (isCompact_obliqueManifold p).image hcont
  have hclosed : IsClosed {T : Matrix (Fin p) (Fin p) ℝ | coralSquaredDecorrelation R T ≤ ε} :=
    isClosed_Iic.preimage (continuous_coralSquaredDecorrelation R)
  exact hcomp.inter_right hclosed

/-- Optimal value of the dual CORAL decorrelation-budget problem (`\eqref{eq:dual}`):
`\sup {γ : ℝ | ∃ T, (T, γ) ∈ coralDualFeasibleSet R ε}`. -/
noncomputable def coralDualMaxFidelity {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) : ℝ :=
  sSup {γ : ℝ | ∃ T : Matrix (Fin p) (Fin p) ℝ, (T, γ) ∈ coralDualFeasibleSet R ε}

/-- Definitional equation for `coralDualMaxFidelity`. -/
theorem coralDualMaxFidelity_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    coralDualMaxFidelity R ε =
      sSup {γ : ℝ | ∃ T : Matrix (Fin p) (Fin p) ℝ, (T, γ) ∈ coralDualFeasibleSet R ε} := by
  rw [coralDualMaxFidelity]

/-- Attainment and greatest-element characterization for the dual program (`\eqref{eq:dual}`):
for positive-definite `R` and `0 ≤ ε`, there exists `T` such that
`(T, coralDualMaxFidelity R ε) ∈ coralDualFeasibleSet R ε`, and `coralDualMaxFidelity R ε` is the
greatest dual-feasible fidelity floor. -/
theorem isGreatest_dualFidelityValues {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest {γ : ℝ | ∃ T : Matrix (Fin p) (Fin p) ℝ, (T, γ) ∈ coralDualFeasibleSet R ε}
      (coralDualMaxFidelity R ε) := by
  have hcomp : IsCompact (minSourceFidelity R '' coralDualFeasibleMatrices R ε) :=
    (isCompact_coralDualFeasibleMatrices hR ε).image (continuous_minSourceFidelity R)
  have hne : (minSourceFidelity R '' coralDualFeasibleMatrices R ε).Nonempty :=
    (nonempty_coralDualFeasibleMatrices hR hε).image _
  obtain ⟨Tstar, hTstar, hmax⟩ := hcomp.sSup_mem hne
  let gstar : ℝ := sSup (minSourceFidelity R '' coralDualFeasibleMatrices R ε)
  have hgstar_mem : gstar ∈ {γ : ℝ | ∃ T, (T, γ) ∈ coralDualFeasibleSet R ε} := by
    refine ⟨Tstar, ?_⟩
    rw [mem_coralDualFeasibleSet_iff_mem_coralDualFeasibleMatrices]
    exact ⟨hTstar, hmax.ge⟩
  have hgstar_ub : gstar ∈ upperBounds
      {γ : ℝ | ∃ T, (T, γ) ∈ coralDualFeasibleSet R ε} := by
    rintro γ ⟨T, hT⟩
    rw [mem_coralDualFeasibleSet_iff_mem_coralDualFeasibleMatrices] at hT
    exact hT.2.trans (le_csSup hcomp.bddAbove ⟨T, hT.1, rfl⟩)
  have heq : coralDualMaxFidelity R ε = gstar := by
    rw [coralDualMaxFidelity_def]
    exact IsGreatest.csSup_eq ⟨hgstar_mem, hgstar_ub⟩
  rw [heq]
  exact ⟨hgstar_mem, hgstar_ub⟩

/-- Dual attainment (`\eqref{eq:dual}`): for positive-definite `R` and `0 ≤ ε`, there exists a
transformation matrix `T` achieving `(T, coralDualMaxFidelity R ε) ∈ coralDualFeasibleSet R ε`. -/
theorem exists_mem_coralDualFeasibleSet_eq_coralDualMaxFidelity {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ T : Matrix (Fin p) (Fin p) ℝ, (T, coralDualMaxFidelity R ε) ∈ coralDualFeasibleSet R ε :=
  (isGreatest_dualFidelityValues hR hε).1

/-- Monotonicity of `coralDualMaxFidelity R` in the residual-correlation budget `ε`. -/
theorem coralDualMaxFidelity_monotone {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    coralDualMaxFidelity R ε₁ ≤ coralDualMaxFidelity R ε₂ := by
  have hε₂ : 0 ≤ ε₂ := hε₁.trans hle
  obtain ⟨T, hT⟩ := exists_mem_coralDualFeasibleSet_eq_coralDualMaxFidelity hR hε₁
  have hT₂ : (T, coralDualMaxFidelity R ε₁) ∈ coralDualFeasibleSet R ε₂ := by
    rw [mem_coralDualFeasibleSet_iff] at hT ⊢
    exact ⟨hT.1, hT.2.1, hT.2.2.trans hle⟩
  exact (isGreatest_dualFidelityValues hR hε₂).2 ⟨T, hT₂⟩

/-- Primal-dual trade-off equivalence (`sn-article.tex:586-587`): for positive-definite `R` and
`0 ≤ ε`, a primal-feasible solution at fidelity floor `ρ_min` with `D_2(T) ≤ ε` exists if and only
if `ρ_min ≤ coralDualMaxFidelity R ε`. -/
theorem exists_mem_coralPrimalFeasibleSet_le_iff_le_coralDualMaxFidelity {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ T ∈ coralPrimalFeasibleSet R ρ_min, coralSquaredDecorrelation R T ≤ ε) ↔
      ρ_min ≤ coralDualMaxFidelity R ε := by
  constructor
  · rintro ⟨T, hT, hle⟩
    have hdual : (T, ρ_min) ∈ coralDualFeasibleSet R ε :=
      mem_coralDualFeasibleSet_iff_mem_coralPrimalFeasibleSet.mpr ⟨hT, hle⟩
    exact (isGreatest_dualFidelityValues hR hε).2 ⟨T, hdual⟩
  · intro hle
    obtain ⟨T, hT⟩ := exists_mem_coralDualFeasibleSet_eq_coralDualMaxFidelity hR hε
    rw [mem_coralDualFeasibleSet_iff] at hT
    refine ⟨T, mem_coralPrimalFeasibleSet_iff.mpr ⟨hT.1,
      (satisfiesFidelityFloor_def R T ρ_min).mpr
        fun j ↦ hle.trans ((satisfiesFidelityFloor_def R T _).mp hT.2.1 j)⟩, hT.2.2⟩

/-- For any positive-definite standardized correlation matrix `R` and `0 ≤ ε`,
`coralDualMaxFidelity R ε ≤ 1`. -/
theorem coralDualMaxFidelity_le_one_of_isStandardized {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hstd : R.IsStandardized) {ε : ℝ}
    (hε : 0 ≤ ε) : coralDualMaxFidelity R ε ≤ 1 := by
  obtain ⟨T, hT⟩ := exists_mem_coralDualFeasibleSet_eq_coralDualMaxFidelity hR hε
  rw [mem_coralDualFeasibleSet_iff_mem_coralDualFeasibleMatrices] at hT
  exact hT.2.trans (minSourceFidelity_le_one_of_hasUnitTransformedVar hR hstd hT.1.1)

/-- For any negative residual-correlation budget `ε < 0`, `coralDualFeasibleMatrices R ε` is empty
(guarding the totalized `sSup ∅ = 0` case in `coralDualMaxFidelity`). -/
theorem coralDualFeasibleMatrices_eq_empty_of_lt_zero {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    {ε : ℝ} (hε : ε < 0) : coralDualFeasibleMatrices R ε = ∅ := by
  ext T
  simp only [Set.mem_empty_iff_false, iff_false, mem_coralDualFeasibleMatrices_iff]
  rintro ⟨_, hle⟩
  exact hε.not_ge ((coralSquaredDecorrelation_nonneg R T).trans hle)

/-- For any negative residual-correlation budget `ε < 0`, `coralDualFeasibleSet R ε` is empty
(guarding the totalized `sSup ∅ = 0` case in `coralDualMaxFidelity`). -/
theorem coralDualFeasibleSet_eq_empty_of_lt_zero {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    {ε : ℝ} (hε : ε < 0) : coralDualFeasibleSet R ε = ∅ := by
  ext ⟨T, γ⟩
  simp only [Set.mem_empty_iff_false, iff_false, mem_coralDualFeasibleSet_iff]
  rintro ⟨_, _, hle⟩
  exact hε.not_ge ((coralSquaredDecorrelation_nonneg R T).trans hle)

/-- Necessary and sufficient condition for nonemptiness of `coralPrimalFeasibleSet R ρ_min`:
for positive-definite `R`, primal feasibility holds if and only if `ρ_min ≤ Real.sqrt (R j j)`
for every coordinate `j` (achieved by the diagonal rescaling `diagonal (fun j ↦ (√(R j j))⁻¹)`). -/
theorem nonempty_coralPrimalFeasibleSet_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ρ_min : ℝ) :
    (coralPrimalFeasibleSet R ρ_min).Nonempty ↔ ∀ j : Fin p, ρ_min ≤ Real.sqrt (R j j) := by
  constructor
  · rintro ⟨T, hT⟩ j
    rw [mem_coralPrimalFeasibleSet_iff] at hT
    have hcs := abs_sourceFidelity_le_sqrt_diag hR ((hasUnitTransformedVar_def R T).mp hT.1 j)
    have hfid := (satisfiesFidelityFloor_def R T ρ_min).mp hT.2 j
    exact hfid.trans ((le_abs_self _).trans hcs)
  · intro hle
    let d : Fin p → ℝ := fun j ↦ (Real.sqrt (R j j))⁻¹
    let T : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal d
    refine ⟨T, mem_coralPrimalFeasibleSet_iff.mpr ⟨?_, ?_⟩⟩
    · rw [hasUnitTransformedVar_iff_diag_eq_one]
      intro j
      have hpos : 0 < R j j := hR.diag_pos
      have hsq : Real.sqrt (R j j) * Real.sqrt (R j j) = R j j := Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (R j j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [T, d, diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
      field_simp [hne]
      linarith [hsq]
    · rw [satisfiesFidelityFloor_def]
      intro j
      have hpos : 0 < R j j := hR.diag_pos
      have hsq : Real.sqrt (R j j) * Real.sqrt (R j j) = R j j := Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (R j j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [sourceFidelity_eq_mul_apply]
      have hmul : (R * T) j j = Real.sqrt (R j j) := by
        simp only [T, d, Matrix.mul_diagonal]
        field_simp [hne]
        linarith [hsq]
      rw [hmul]
      exact hle j

/-- Emptiness characterization for `coralPrimalFeasibleSet R ρ_min` (guarding totalized `sInf ∅ = 0`
in `coralPrimalMinResidual`): `coralPrimalFeasibleSet R ρ_min = ∅` iff some diagonal entry has
`Real.sqrt (R j j) < ρ_min`. -/
theorem coralPrimalFeasibleSet_eq_empty_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ρ_min : ℝ) :
    coralPrimalFeasibleSet R ρ_min = ∅ ↔ ∃ j : Fin p, Real.sqrt (R j j) < ρ_min := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_coralPrimalFeasibleSet_iff hR]
  push Not
  rfl

/-- For any positive-definite standardized correlation matrix `R` in nonzero dimension `p`,
`coralPrimalFeasibleSet R ρ_min` is nonempty if and only if `ρ_min ≤ 1`. -/
theorem nonempty_coralPrimalFeasibleSet_iff_of_isStandardized {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hstd : R.IsStandardized) (ρ_min : ℝ) :
    (coralPrimalFeasibleSet R ρ_min).Nonempty ↔ ρ_min ≤ 1 := by
  rw [nonempty_coralPrimalFeasibleSet_iff hR]
  simp only [hstd _, Real.sqrt_one]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Necessary and sufficient condition for nonemptiness of `coralObliqueFeasibleSet R ρ_min`:
for positive-definite `R`, oblique feasibility holds iff `∀ j, ρ_min ≤ Real.sqrt (R j j)`. -/
theorem nonempty_coralObliqueFeasibleSet_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (ρ_min : ℝ) :
    (coralObliqueFeasibleSet R ρ_min).Nonempty ↔ ∀ j : Fin p, ρ_min ≤ Real.sqrt (R j j) := by
  rw [← nonempty_coralPrimalFeasibleSet_iff hR ρ_min,
    ← image_ofOblique_coralObliqueFeasibleSet hR ρ_min]
  exact Set.image_nonempty.symm

/-- Primal-oblique minimizer bijection (`toOblique` direction): for positive-definite `R`, `T` is
a global minimizer of `coralPrimalMinResidual R ρ_min` if and only if `toOblique R T` is a global
minimizer of `coralObliqueMinResidual R ρ_min`. -/
theorem mem_coralPrimalFeasibleSet_and_eq_minResidual_iff_toOblique {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) :
    (T ∈ coralPrimalFeasibleSet R ρ_min ∧
      coralSquaredDecorrelation R T = coralPrimalMinResidual R ρ_min) ↔
      (toOblique R T ∈ coralObliqueFeasibleSet R ρ_min ∧
        obliqueSquaredDecorrelation (toOblique R T) = coralObliqueMinResidual R ρ_min) := by
  rw [toOblique_mem_coralObliqueFeasibleSet_iff hR ρ_min,
    obliqueSquaredDecorrelation_toOblique hR T,
    coralPrimalMinResidual_eq_coralObliqueMinResidual hR ρ_min]

/-- Primal-oblique minimizer bijection (`ofOblique` direction): for positive-definite `R`, `W` is
a global minimizer of `coralObliqueMinResidual R ρ_min` if and only if `ofOblique R W` is a global
minimizer of `coralPrimalMinResidual R ρ_min`. -/
theorem mem_coralObliqueFeasibleSet_and_eq_minResidual_iff_ofOblique {p : ℕ}
    {R W : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) :
    (W ∈ coralObliqueFeasibleSet R ρ_min ∧
      obliqueSquaredDecorrelation W = coralObliqueMinResidual R ρ_min) ↔
      (ofOblique R W ∈ coralPrimalFeasibleSet R ρ_min ∧
        coralSquaredDecorrelation R (ofOblique R W) = coralPrimalMinResidual R ρ_min) := by
  rw [ofOblique_mem_coralPrimalFeasibleSet_iff hR ρ_min, coralSquaredDecorrelation_ofOblique hR W,
    coralPrimalMinResidual_eq_coralObliqueMinResidual hR ρ_min]

end DualOptimization

/-! ### Non-vacuity and geometric/dual witnesses on `coralWitnessCorr` (`Fin 2`) -/

section Witnesses

private lemma fin2_strictUpperPairs_eq_singleton :
    (Finset.univ : Finset {x : Fin 2 × Fin 2 // x.1 < x.2}) = {⟨(0, 1), by decide⟩} := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, true_iff]
  fin_cases i <;> fin_cases j <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd hij (by decide)

/-- Non-vacuity and Fig. 1 / ALM / dual witness on `coralWitnessCorr`:
- at budget `ε = 9 / 25`, the identity transformation `1` achieves `coralDualMaxFidelity = 1`
  with zero ALM penalty when multipliers satisfy complementary slackness;
- at zero budget `ε = 0`, ZCA whitening attains common source fidelity
  `3 / √10 ≤ coralDualMaxFidelity 0`;
- the zero matrix lies outside `obliqueManifold 2`. -/
theorem coralOptimization_witnesses :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ coralPrimalFeasibleSet coralWitnessCorr 1 ∧
    coralSquaredDecorrelation coralWitnessCorr 1 = 9 / 25 ∧
    coralObliqueMinResidual coralWitnessCorr 1 = coralPrimalMinResidual coralWitnessCorr 1 ∧
    coralDualMaxFidelity coralWitnessCorr (9 / 25) = 1 ∧
    (3 : ℝ) / Real.sqrt 10 ≤ coralDualMaxFidelity coralWitnessCorr 0 ∧
    coralAugmentedLagrangian coralWitnessCorr (toOblique coralWitnessCorr 1) 1 1 0 =
      9 / 25 ∧
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ obliqueManifold 2 := by
  have hunit1 : HasUnitTransformedVar coralWitnessCorr 1 := by
    rw [hasUnitTransformedVar_iff_diag_eq_one]
    intro j
    fin_cases j <;> simp [coralWitnessCorr_apply]
  have hfid1 : SatisfiesFidelityFloor coralWitnessCorr 1 1 := by
    rw [satisfiesFidelityFloor_iff]
    intro j
    fin_cases j <;> simp [coralWitnessCorr_apply]
  have hprimal1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ coralPrimalFeasibleSet coralWitnessCorr 1 :=
    mem_coralPrimalFeasibleSet_iff.mpr ⟨hunit1, hfid1⟩
  have hdecor1 : coralSquaredDecorrelation coralWitnessCorr 1 = 9 / 25 := by
    have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ).col 0 ⬝ᵥ
        coralWitnessCorr *ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).col 1 = 3 / 5 := by
      rw [← coralTransformedCov_apply, coralTransformedCov_def]
      simp [coralWitnessCorr_apply]
    rw [coralSquaredDecorrelation_def, fin2_strictUpperPairs_eq_singleton, Finset.sum_singleton,
      h01]
    norm_num
  have hmin_eq :
      coralObliqueMinResidual coralWitnessCorr 1 = coralPrimalMinResidual coralWitnessCorr 1 :=
    (coralPrimalMinResidual_eq_coralObliqueMinResidual coralWitnessCorr_posDef 1).symm
  have hdual_eps : coralDualMaxFidelity coralWitnessCorr (9 / 25) = 1 := by
    refine le_antisymm
      (coralDualMaxFidelity_le_one_of_isStandardized coralWitnessCorr_posDef
        coralWitnessCorr_isStandardized (by norm_num)) ?_
    exact (exists_mem_coralPrimalFeasibleSet_le_iff_le_coralDualMaxFidelity
      coralWitnessCorr_posDef 1 (by norm_num)).mp ⟨1, hprimal1, le_of_eq hdecor1⟩
  have hdual_zero : (3 : ℝ) / Real.sqrt 10 ≤ coralDualMaxFidelity coralWitnessCorr 0 := by
    have hzca_exact := posDefInvSqrt_mem_exactDecorrelatorSet coralWitnessCorr_posDef
    have hzca_fid : SatisfiesFidelityFloor coralWitnessCorr (posDefInvSqrt coralWitnessCorr)
        (3 / Real.sqrt 10) := by
      rw [satisfiesFidelityFloor_def]
      intro j
      rw [sourceFidelity_posDefInvSqrt coralWitnessCorr_posDef, covSqrt_coralWitnessCorr]
      simp
    have hzca_primal : posDefInvSqrt coralWitnessCorr ∈
        coralPrimalFeasibleSet coralWitnessCorr (3 / Real.sqrt 10) :=
      mem_coralPrimalFeasibleSet_iff.mpr
        ⟨hasUnitTransformedVar_of_mem_exactDecorrelatorSet hzca_exact, hzca_fid⟩
    have hzca_res :
        coralSquaredDecorrelation coralWitnessCorr (posDefInvSqrt coralWitnessCorr) ≤ 0 :=
      le_of_eq (coralSquaredDecorrelation_eq_zero_of_mem_exactDecorrelatorSet hzca_exact)
    exact (exists_mem_coralPrimalFeasibleSet_le_iff_le_coralDualMaxFidelity
      coralWitnessCorr_posDef (3 / Real.sqrt 10) le_rfl).mp ⟨_, hzca_primal, hzca_res⟩
  have halm :
      coralAugmentedLagrangian coralWitnessCorr (toOblique coralWitnessCorr 1) 1 1 0 = 9 / 25 := by
    have hob1 : toOblique coralWitnessCorr 1 ∈ coralObliqueFeasibleSet coralWitnessCorr 1 :=
      (toOblique_mem_coralObliqueFeasibleSet_iff coralWitnessCorr_posDef 1).mpr hprimal1
    have hg : ∀ j : Fin 2,
        fidelityViolation coralWitnessCorr (toOblique coralWitnessCorr 1) 1 j ≤ 0 :=
      fun j ↦ fidelityViolation_le_zero_iff.mpr (hob1.2 j)
    rw [coralAugmentedLagrangian_eq_of_complementary_slackness one_pos (lam := 0)
      (fun _ ↦ le_rfl) hg (fun _ ↦ zero_mul _),
      obliqueSquaredDecorrelation_toOblique coralWitnessCorr_posDef 1, hdecor1]
  have hzero_notMem : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ obliqueManifold 2 := by
    intro h0
    have h00 := (mem_obliqueManifold_iff.mp h0) 0
    simp at h00
  exact ⟨hprimal1, hdecor1, hmin_eq, hdual_eps, hdual_zero, halm, hzero_notMem⟩

end Witnesses

end Papers.arxiv_2608_15319
