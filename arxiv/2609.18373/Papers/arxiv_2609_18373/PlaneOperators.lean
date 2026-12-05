module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, "The sharp step-size constant for
one-call reflection splittings on monotone inclusions", arXiv:2609.18373 (v1),
https://arxiv.org/abs/2609.18373. Original paper copyright (c) 2026 Yekini Shehu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Complex.QuadraticRecurrence
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

/-!
# Planar Skew-Rotation Operators, Complex Identification, and Resolvent Calculus

This module constructs the genuine two-dimensional real Hilbert-plane models underlying Yekini
Shehu, *"The sharp step-size constant for one-call reflection splittings on monotone inclusions"*
(`arXiv:2609.18373v1`) on `EuclideanSpace ℝ (Fin 2)`:

1. **Planar Hilbert-to-complex linear isometry (`MonotoneOperator.planeComplexEquiv`)**:
   the `ℝ`-linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` identifying
   `x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I` with inverse `z ↦ WithLp.toLp 2 ![z.re, z.im]`,
   together with coordinate, real/imaginary-part, norm, and filter-limit transfer lemmas.
2. **Counterclockwise `π / 2` rotation (`MonotoneOperator.planeRotJ`)**:
   the continuous linear skew-adjoint operator `J(u, v) = (-v, u)` on `EuclideanSpace ℝ (Fin 2)`
   corresponding to multiplication by `Complex.I` under `planeComplexEquiv`, satisfying
   `‖planeRotJ x‖ = ‖x‖`, `⟪x, planeRotJ x⟫_ℝ = 0`, `planeRotJ.comp planeRotJ = -id`, and
   `L`-Lipschitz continuity of `L • planeRotJ` for `L ≥ 0`.
3. **Normal planar operator family `a I + γ J` (`MonotoneOperator.normalPlaneCLM`,
   `MonotoneOperator.normalPlaneOp`)**:
   monotonicity and maximal monotonicity for `a ≥ 0` and arbitrary `γ ∈ ℝ`, exact closed-form
   complex resolvent formulas for `resolvent (normalPlaneOp a b) lam` and
   `resolvent (ofFun (b • planeRotJ)) lam` (`lam > 0`), and the complete zero-set dichotomy for
   `opAdd (normalPlaneOp a γ) (ofFun (b • planeRotJ))` (`{0}` away from `a = 0 ∧ γ + b = 0`, and
   `Set.univ` at the cancelling pair `(a, γ, b) = (0, -1, 1)`).
4. **Planar generic initial-data sets (`MonotoneOperator.planeGenericPairSet`)**:
   the open, dense initial-data locus `{p | planeComplexEquiv p.1 ≠ r₂ * planeComplexEquiv p.2}` in
   `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` pulled back from
   `Complex.genericTwoStepSet r₂`.

## Main declarations

* `MonotoneOperator.planeComplexEquiv`, `MonotoneOperator.planeComplexEquiv_apply`,
  `MonotoneOperator.planeComplexEquiv_re`, `MonotoneOperator.planeComplexEquiv_im`,
  `MonotoneOperator.planeComplexEquiv_symm_apply_zero`,
  `MonotoneOperator.planeComplexEquiv_symm_apply_one`,
  `MonotoneOperator.norm_planeComplexEquiv`.
* `MonotoneOperator.planeRotJ`, `MonotoneOperator.planeRotJ_apply_zero`,
  `MonotoneOperator.planeRotJ_apply_one`, `MonotoneOperator.planeComplexEquiv_planeRotJ`,
  `MonotoneOperator.norm_planeRotJ`, `MonotoneOperator.inner_planeRotJ_self`,
  `MonotoneOperator.inner_planeRotJ_right`, `MonotoneOperator.planeRotJ_comp_planeRotJ`,
  `MonotoneOperator.lipschitzWith_one_planeRotJ`, `MonotoneOperator.lipschitzWith_smul_planeRotJ`.
* `MonotoneOperator.normalPlaneCLM`, `MonotoneOperator.normalPlaneOp`,
  `MonotoneOperator.planeComplexEquiv_normalPlaneCLM`,
  `MonotoneOperator.inner_normalPlaneCLM_self`,
  `MonotoneOperator.isMonotoneOperator_normalPlaneCLM`,
  `MonotoneOperator.isMonotoneOperator_smul_planeRotJ`,
  `MonotoneOperator.isMonotoneOperator_planeRotJ`,
  `MonotoneOperator.isMaximalMonotone_normalPlaneOp`,
  `MonotoneOperator.isMaximalMonotone_ofFun_smul_planeRotJ`.
* `MonotoneOperator.one_add_mul_normalComplex_ne_zero`,
  `MonotoneOperator.planeComplexEquiv_resolvent_normalPlaneOp`,
  `MonotoneOperator.planeComplexEquiv_resolvent_smul_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_normalPlaneOp_smul_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_smul_planeRotJ_self`,
  `MonotoneOperator.zeroSet_opAdd_normalPlaneOp_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_smul_planeRotJ_planeRotJ`,
  `MonotoneOperator.opAdd_normalPlaneOp_zero_neg_one_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_normalPlaneOp_zero_neg_one_planeRotJ`.
* `MonotoneOperator.planeGenericPairSet`, `MonotoneOperator.isOpen_planeGenericPairSet`,
  `MonotoneOperator.dense_planeGenericPairSet`,
  `MonotoneOperator.mem_planeGenericPairSet_zero_right`,
  `MonotoneOperator.mem_planeGenericPairSet_diag`,
  `MonotoneOperator.tendsto_plane_iff_tendsto_planeComplexEquiv`,
  `MonotoneOperator.exists_tendsto_plane_iff`.

## Source correspondence

In `main.tex` (`arXiv:2609.18373v1`):

* `\label{thm:main}` (planar rotation `J(u, v) = (-v, u)`, complex identification with
  multiplication by `i`, monotonicity/`L`-Lipschitz/maximal monotonicity of `L J`, resolvent of
  `λ L J`, `zer(A + B) = {0}`, and generic initial-data locus):
  `MonotoneOperator.planeComplexEquiv`, `MonotoneOperator.planeRotJ`,
  `MonotoneOperator.lipschitzWith_smul_planeRotJ`,
  `MonotoneOperator.isMonotoneOperator_smul_planeRotJ`,
  `MonotoneOperator.isMonotoneOperator_planeRotJ`,
  `MonotoneOperator.isMaximalMonotone_ofFun_smul_planeRotJ`,
  `MonotoneOperator.planeComplexEquiv_resolvent_smul_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_smul_planeRotJ_self`,
  `MonotoneOperator.planeGenericPairSet`, `MonotoneOperator.isOpen_planeGenericPairSet`,
  `MonotoneOperator.dense_planeGenericPairSet`.
* `\label{thm:curve}` and `\label{thm:phase}` (normal operator family `A = a I + γ J` with `a ≥ 0`,
  `B = J`, complex resolvent formula `(1 + λ (a + i γ))⁻¹`, and zero-set dichotomy distinguishing
  `(a, γ) ≠ (0, -1)` from `(a, γ) = (0, -1)` where `A + B = 0` and `zer(A + B) = ℝ²`):
  `MonotoneOperator.normalPlaneCLM`, `MonotoneOperator.normalPlaneOp`,
  `MonotoneOperator.isMaximalMonotone_normalPlaneOp`,
  `MonotoneOperator.planeComplexEquiv_resolvent_normalPlaneOp`,
  `MonotoneOperator.zeroSet_opAdd_normalPlaneOp_smul_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_normalPlaneOp_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_smul_planeRotJ_planeRotJ`,
  `MonotoneOperator.opAdd_normalPlaneOp_zero_neg_one_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_normalPlaneOp_zero_neg_one_planeRotJ`.

-/

@[expose] public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_18373

/-! ### 1. Planar Hilbert-Space Isometry `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` -/

/-- The `ℝ`-linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending
`x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I` with inverse `z ↦ WithLp.toLp 2 ![z.re, z.im]`. -/
noncomputable def planeComplexEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  map_add' x y := by
    simp only [PiLp.add_apply, Complex.ofReal_add]
    ring
  map_smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  norm_map' x := by
    change ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    ring

/-- Definitional formula for `MonotoneOperator.planeComplexEquiv` on `x`. -/
theorem planeComplexEquiv_def (x : EuclideanSpace ℝ (Fin 2)) :
    planeComplexEquiv x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := rfl

/-- Evaluation of `MonotoneOperator.planeComplexEquiv` as `(x 0 : ℂ) + (x 1 : ℂ) * Complex.I`. -/
@[grind =]
theorem planeComplexEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeComplexEquiv x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := rfl

/-- The real part of `planeComplexEquiv x` is the `0`-th coordinate `x 0`. -/
@[simp, grind =]
theorem planeComplexEquiv_re (x : EuclideanSpace ℝ (Fin 2)) :
    (planeComplexEquiv x).re = x 0 := by
  simp [planeComplexEquiv_apply]

/-- The imaginary part of `planeComplexEquiv x` is the `1`-st coordinate `x 1`. -/
@[simp, grind =]
theorem planeComplexEquiv_im (x : EuclideanSpace ℝ (Fin 2)) :
    (planeComplexEquiv x).im = x 1 := by
  simp [planeComplexEquiv_apply]

/-- The `0`-th coordinate of `planeComplexEquiv.symm z` is `z.re`. -/
@[simp, grind =]
theorem planeComplexEquiv_symm_apply_zero (z : ℂ) :
    (planeComplexEquiv.symm z) 0 = z.re := rfl

/-- The `1`-st coordinate of `planeComplexEquiv.symm z` is `z.im`. -/
@[simp, grind =]
theorem planeComplexEquiv_symm_apply_one (z : ℂ) :
    (planeComplexEquiv.symm z) 1 = z.im := rfl

/-- `MonotoneOperator.planeComplexEquiv` preserves Euclidean `L²` norms. -/
theorem norm_planeComplexEquiv (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planeComplexEquiv x‖ = ‖x‖ :=
  planeComplexEquiv.norm_map x

/-! ### 2. Counterclockwise `π / 2` Rotation `planeRotJ` -/

/-- The counterclockwise `π / 2` rotation `J(u, v) = (-v, u)` on `EuclideanSpace ℝ (Fin 2)`,
realized as a continuous `ℝ`-linear map conjugate to multiplication by `Complex.I` via
`MonotoneOperator.planeComplexEquiv`. -/
noncomputable def planeRotJ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planeComplexEquiv.symm.toLinearIsometry.comp
    ({ toFun := fun z : ℂ ↦ Complex.I * z
       map_add' := fun z w ↦ mul_add Complex.I z w
       map_smul' := fun r z ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
       norm_map' := fun z ↦ by
         change ‖Complex.I * z‖ = ‖z‖
         rw [norm_mul, Complex.norm_I, one_mul] :
         ℂ →ₗᵢ[ℝ] ℂ }.comp
      planeComplexEquiv.toLinearIsometry)).toContinuousLinearMap

/-- Definitional formula for `MonotoneOperator.planeRotJ` via `planeComplexEquiv`. -/
theorem planeRotJ_def (x : EuclideanSpace ℝ (Fin 2)) :
    planeRotJ x = planeComplexEquiv.symm (Complex.I * planeComplexEquiv x) := by
  simp [planeRotJ]

/-- Under `planeComplexEquiv`, `planeRotJ` acts as multiplication by `Complex.I`. -/
@[simp, grind =]
theorem planeComplexEquiv_planeRotJ (x : EuclideanSpace ℝ (Fin 2)) :
    planeComplexEquiv (planeRotJ x) = Complex.I * planeComplexEquiv x := by
  rw [planeRotJ_def, planeComplexEquiv.apply_symm_apply]

/-- First coordinate of `planeRotJ x`: `(planeRotJ x) 0 = -x 1`. -/
@[simp, grind =]
theorem planeRotJ_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (planeRotJ x) 0 = -x 1 := by
  rw [planeRotJ_def, planeComplexEquiv_symm_apply_zero]
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, planeComplexEquiv_im,
    zero_sub]

/-- Second coordinate of `planeRotJ x`: `(planeRotJ x) 1 = x 0`. -/
@[simp, grind =]
theorem planeRotJ_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (planeRotJ x) 1 = x 0 := by
  rw [planeRotJ_def, planeComplexEquiv_symm_apply_one]
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, planeComplexEquiv_re,
    zero_add]

/-- `planeRotJ` is an isometry: `‖planeRotJ x‖ = ‖x‖`. -/
@[simp]
theorem norm_planeRotJ (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planeRotJ x‖ = ‖x‖ := by
  rw [planeRotJ_def, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_I, one_mul,
    LinearIsometryEquiv.norm_map]

/-- `planeRotJ` is orthogonal to the identity at every vector: `⟪x, planeRotJ x⟫_ℝ = 0`. -/
@[simp]
theorem inner_planeRotJ_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, planeRotJ x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planeRotJ_apply_zero, planeRotJ_apply_one]
  ring

/-- Skew-symmetry of `planeRotJ`: `⟪x, planeRotJ y⟫_ℝ = -⟪planeRotJ x, y⟫_ℝ`. -/
theorem inner_planeRotJ_right (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, planeRotJ y⟫_ℝ = -⟪planeRotJ x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planeRotJ_apply_zero, planeRotJ_apply_one]
  ring

/-- `J ∘ J = -I` as continuous linear maps on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem planeRotJ_comp_planeRotJ :
    planeRotJ.comp planeRotJ = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i
  fin_cases i <;> simp

/-- `planeRotJ` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_one_planeRotJ : LipschitzWith 1 planeRotJ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, norm_planeRotJ]

/-- For every `L ≥ 0`, the scaled skew-rotation `L • planeRotJ` is `L`-Lipschitz. -/
theorem lipschitzWith_smul_planeRotJ {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith L.toNNReal (L • planeRotJ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖L • planeRotJ (x - y)‖ ≤ L * ‖x - y‖
  rw [norm_smul, norm_planeRotJ, Real.norm_eq_abs, abs_of_nonneg hL]

/-! ### 3. Normal Planar Operator Family `a I + γ J`, Resolvents, and Zero Sets -/

/-- The normal planar continuous linear operator `a I + γ J` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def normalPlaneCLM (a γ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + γ • planeRotJ

/-- Definitional formula for `MonotoneOperator.normalPlaneCLM`. -/
theorem normalPlaneCLM_def (a γ : ℝ) :
    normalPlaneCLM a γ =
      a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + γ • planeRotJ := rfl

/-- Pointwise evaluation of `MonotoneOperator.normalPlaneCLM`. -/
@[grind =]
theorem normalPlaneCLM_apply (a γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalPlaneCLM a γ x = a • x + γ • planeRotJ x := rfl

/-- At `a = 0`, `normalPlaneCLM 0 γ` reduces to the pure skew-rotation `γ • planeRotJ`. -/
@[simp]
theorem normalPlaneCLM_zero_left (γ : ℝ) :
    normalPlaneCLM 0 γ = γ • planeRotJ := by
  rw [normalPlaneCLM_def, zero_smul, zero_add]

/-- Under `planeComplexEquiv`, `normalPlaneCLM a γ` acts as multiplication by `a + γ i`. -/
@[simp, grind =]
theorem planeComplexEquiv_normalPlaneCLM (a γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeComplexEquiv (normalPlaneCLM a γ x) =
      ((a : ℂ) + (γ : ℂ) * Complex.I) * planeComplexEquiv x := by
  rw [normalPlaneCLM_apply, map_add, map_smul, map_smul, planeComplexEquiv_planeRotJ,
    Complex.real_smul, Complex.real_smul]
  ring

/-- Set-valued lift `ofFun (normalPlaneCLM a γ)` of the normal planar operator `a I + γ J`. -/
noncomputable def normalPlaneOp (a γ : ℝ) :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  ofFun (normalPlaneCLM a γ)

/-- Definitional formula for `MonotoneOperator.normalPlaneOp`. -/
theorem normalPlaneOp_def (a γ : ℝ) :
    normalPlaneOp a γ = ofFun (normalPlaneCLM a γ) := rfl

/-- Membership characterization for `MonotoneOperator.normalPlaneOp`. -/
@[simp, grind =]
theorem mem_normalPlaneOp_iff {a γ : ℝ} {x u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ normalPlaneOp a γ x ↔ u = normalPlaneCLM a γ x := by
  rw [normalPlaneOp_def, mem_ofFun_iff]

/-- Quadratic form of `normalPlaneCLM a γ`: `⟪x, (a I + γ J) x⟫_ℝ = a * ‖x‖ ^ 2`. -/
theorem inner_normalPlaneCLM_self (a γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, normalPlaneCLM a γ x⟫_ℝ = a * ‖x‖ ^ 2 := by
  rw [normalPlaneCLM_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_planeRotJ_self, mul_zero, add_zero]

/-- Whenever `a ≥ 0`, `normalPlaneCLM a γ` is a single-valued monotone operator for every
`γ : ℝ`. -/
theorem isMonotoneOperator_normalPlaneCLM {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) :
    IsMonotoneOperator (normalPlaneCLM a γ) := by
  rw [isMonotoneOperator_iff]
  intro x y
  rw [← map_sub, real_inner_comm, inner_normalPlaneCLM_self]
  exact mul_nonneg ha (sq_nonneg _)

/-- Every scalar multiple `b • planeRotJ` (`b : ℝ`) is a single-valued monotone operator. -/
theorem isMonotoneOperator_smul_planeRotJ (b : ℝ) :
    IsMonotoneOperator (b • planeRotJ) := by
  simpa only [normalPlaneCLM_zero_left] using isMonotoneOperator_normalPlaneCLM le_rfl b

/-- `planeRotJ` itself is a single-valued monotone operator. -/
theorem isMonotoneOperator_planeRotJ : IsMonotoneOperator planeRotJ := by
  simpa only [one_smul] using isMonotoneOperator_smul_planeRotJ 1

/-- Whenever `a ≥ 0`, `normalPlaneOp a γ` is maximally monotone on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMaximalMonotone_normalPlaneOp {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) :
    IsMaximalMonotone (normalPlaneOp a γ) := by
  rw [normalPlaneOp_def]
  exact isMaximalMonotone_ofFun_continuousLinearMap fun x ↦ by
    rw [inner_normalPlaneCLM_self]
    exact mul_nonneg ha (sq_nonneg _)

/-- Every skew-rotation operator `ofFun (b • planeRotJ)` (`b : ℝ`) is maximally monotone on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMaximalMonotone_ofFun_smul_planeRotJ (b : ℝ) :
    IsMaximalMonotone (ofFun (b • planeRotJ)) :=
  isMaximalMonotone_ofFun_continuousLinearMap (S := b • planeRotJ) fun x ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, real_inner_smul_right, inner_planeRotJ_self, mul_zero]

/-- For `a ≥ 0` and `lam > 0`, the complex resolvent denominator `1 + lam * (a + b * I)` has
real part `1 + lam * a ≥ 1 > 0` and is therefore nonzero. -/
theorem one_add_mul_normalComplex_ne_zero {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    (1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hre : ((1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)).re = 1 + lam * a := by
    simp
  have h0 : (0 : ℝ) = 1 + lam * a := by
    simpa [hre] using (congrArg Complex.re hzero).symm
  nlinarith [mul_nonneg hlam.le ha]

/-- **Exact complex resolvent formula for `normalPlaneOp a b`**: for `a ≥ 0`, `b : ℝ`, and
`lam > 0`, under `planeComplexEquiv` the resolvent `resolvent (normalPlaneOp a b) lam y` is
division by `1 + lam * (a + b * I)`. -/
theorem planeComplexEquiv_resolvent_normalPlaneOp {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin 2)) :
    planeComplexEquiv (resolvent (normalPlaneOp a b) lam y) =
      planeComplexEquiv y / ((1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) := by
  have hden := one_add_mul_normalComplex_ne_zero ha b hlam
  let w : ℂ := planeComplexEquiv y / ((1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I))
  have hx_eq : planeComplexEquiv.symm w = resolvent (normalPlaneOp a b) lam y := by
    rw [(isMaximalMonotone_normalPlaneOp ha b).eq_resolvent_iff hlam]
    refine ⟨normalPlaneCLM a b (planeComplexEquiv.symm w), ?_, ?_⟩
    · rw [mem_normalPlaneOp_iff]
    · apply planeComplexEquiv.injective
      rw [map_add, map_smul, planeComplexEquiv_normalPlaneCLM,
        planeComplexEquiv.apply_symm_apply, Complex.real_smul]
      calc w + (lam : ℂ) * (((a : ℂ) + (b : ℂ) * Complex.I) * w)
          = ((1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) * w := by ring
        _ = planeComplexEquiv y := mul_div_cancel₀ (planeComplexEquiv y) hden
  rw [← hx_eq, planeComplexEquiv.apply_symm_apply]

/-- **Exact complex resolvent formula for `ofFun (b • planeRotJ)`**: for any `b : ℝ` and `lam > 0`,
under `planeComplexEquiv` the resolvent `resolvent (ofFun (b • planeRotJ)) lam y` is division by
`1 + I * (lam * b)`. -/
theorem planeComplexEquiv_resolvent_smul_planeRotJ (b : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin 2)) :
    planeComplexEquiv (resolvent (ofFun (b • planeRotJ)) lam y) =
      planeComplexEquiv y / ((1 : ℂ) + Complex.I * ((lam * b : ℝ) : ℂ)) := by
  have hop : ofFun (b • ⇑planeRotJ) = normalPlaneOp 0 b := by
    rw [normalPlaneOp_def, normalPlaneCLM_zero_left]
    rfl
  rw [hop, planeComplexEquiv_resolvent_normalPlaneOp le_rfl b hlam y]
  congr 1
  push_cast
  ring

/-- **Zero-set criterion for `opAdd (normalPlaneOp a γ) (ofFun (b • planeRotJ))`**: whenever
`¬ (a = 0 ∧ γ + b = 0)`, the sum `(a I + γ J) + b J` has unique zero `{0}`. -/
theorem zeroSet_opAdd_normalPlaneOp_smul_planeRotJ {a γ b : ℝ} (h : ¬ (a = 0 ∧ γ + b = 0)) :
    zeroSet (opAdd (normalPlaneOp a γ) (ofFun (b • planeRotJ))) = {0} := by
  rw [normalPlaneOp_def, opAdd_ofFun, zeroSet_ofFun]
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hcx :
        ((a : ℂ) + ((γ + b : ℝ) : ℂ) * Complex.I) * planeComplexEquiv x = 0 := by
      have hm := congrArg planeComplexEquiv hx
      rw [map_add, planeComplexEquiv_normalPlaneCLM, Pi.smul_apply, map_smul,
        planeComplexEquiv_planeRotJ, Complex.real_smul, map_zero] at hm
      push_cast
      linear_combination hm
    have hcoef_ne : (a : ℂ) + ((γ + b : ℝ) : ℂ) * Complex.I ≠ 0 := by
      intro hc0
      have ha0 : a = 0 := by simpa using congrArg Complex.re hc0
      have hgb0 : γ + b = 0 := by simpa using congrArg Complex.im hc0
      exact h ⟨ha0, hgb0⟩
    exact planeComplexEquiv.map_eq_zero_iff.mp ((mul_eq_zero.mp hcx).resolve_left hcoef_ne)
  · rintro rfl
    simp

/-- For `L > 0`, the matched skew-rotation pair `A = L J`, `B = L J` satisfies
`zeroSet (opAdd (ofFun ⇑(L • planeRotJ)) (ofFun ⇑(L • planeRotJ))) = {0}`. -/
theorem zeroSet_opAdd_smul_planeRotJ_self {L : ℝ} (hL : 0 < L) :
    zeroSet (opAdd (ofFun ⇑(L • planeRotJ)) (ofFun ⇑(L • planeRotJ))) = {0} := by
  have hop : ofFun ⇑(L • planeRotJ) = normalPlaneOp 0 L := by
    rw [normalPlaneOp_def, normalPlaneCLM_zero_left]
  nth_rw 1 [hop]
  rw [FunLike.coe_smul]
  exact zeroSet_opAdd_normalPlaneOp_smul_planeRotJ (by rintro ⟨_, h2⟩; linarith)

/-- Whenever `(a, γ) ≠ (0, -1)`, `opAdd (normalPlaneOp a γ) (ofFun ⇑planeRotJ)` has unique zero
`{0}`. -/
theorem zeroSet_opAdd_normalPlaneOp_planeRotJ {a γ : ℝ} (h : ¬ (a = 0 ∧ γ = -1)) :
    zeroSet (opAdd (normalPlaneOp a γ) (ofFun ⇑planeRotJ)) = {0} := by
  have h1 : ofFun (⇑planeRotJ) = ofFun ((1 : ℝ) • ⇑planeRotJ) := by rw [one_smul]
  rw [h1]
  exact zeroSet_opAdd_normalPlaneOp_smul_planeRotJ (by
    rintro ⟨ha, hγ1⟩
    exact h ⟨ha, by linarith⟩)

/-- Whenever `γ ≠ -1`, the skew-rotation family `A = γ J`, `B = J` satisfies
`zeroSet (opAdd (ofFun ⇑(γ • planeRotJ)) (ofFun ⇑planeRotJ)) = {0}`. -/
theorem zeroSet_opAdd_smul_planeRotJ_planeRotJ {γ : ℝ} (hγ : γ ≠ -1) :
    zeroSet (opAdd (ofFun ⇑(γ • planeRotJ)) (ofFun ⇑planeRotJ)) = {0} := by
  have hop : ofFun ⇑(γ • planeRotJ) = normalPlaneOp 0 γ := by
    rw [normalPlaneOp_def, normalPlaneCLM_zero_left]
  rw [hop]
  exact zeroSet_opAdd_normalPlaneOp_planeRotJ (fun ⟨_, h1⟩ ↦ hγ h1)

/-- At `(a, γ) = (0, -1)` with `B = J`, the operator sum `(-J) + J` collapses identically to
`ofFun 0`. -/
theorem opAdd_normalPlaneOp_zero_neg_one_planeRotJ :
    opAdd (normalPlaneOp 0 (-1)) (ofFun ⇑planeRotJ) =
      ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  rw [normalPlaneOp_def, normalPlaneCLM_zero_left, opAdd_ofFun]
  congr 1
  ext x i
  simp

/-- At `(a, γ) = (0, -1)` with `B = J`, the zero set of `(-J) + J` is the entire plane
`Set.univ`. -/
theorem zeroSet_opAdd_normalPlaneOp_zero_neg_one_planeRotJ :
    zeroSet (opAdd (normalPlaneOp 0 (-1)) (ofFun ⇑planeRotJ)) = Set.univ := by
  rw [opAdd_normalPlaneOp_zero_neg_one_planeRotJ, zeroSet_ofFun]
  ext x
  simp

/-! ### 4. Planar Generic Initial-Data Sets and Sequence Convergence Transfer -/

/-- The **planar generic initial-data locus** in
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` corresponding under `planeComplexEquiv` to
`Complex.genericTwoStepSet r₂` (`planeComplexEquiv p.1 ≠ r₂ * planeComplexEquiv p.2`). -/
def planeGenericPairSet (r₂ : ℂ) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {p | planeComplexEquiv p.1 ≠ r₂ * planeComplexEquiv p.2}

/-- Definitional formula for `MonotoneOperator.planeGenericPairSet`. -/
theorem planeGenericPairSet_def (r₂ : ℂ) :
    planeGenericPairSet r₂ = {p | planeComplexEquiv p.1 ≠ r₂ * planeComplexEquiv p.2} := rfl

/-- Membership in `planeGenericPairSet r₂` holds iff the complexified state pair belongs to
`Complex.genericTwoStepSet r₂`. -/
@[simp, grind =]
theorem mem_planeGenericPairSet_iff {r₂ : ℂ}
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    p ∈ planeGenericPairSet r₂ ↔
      (planeComplexEquiv p.1, planeComplexEquiv p.2) ∈ Complex.genericTwoStepSet r₂ := by
  rw [planeGenericPairSet_def, Set.mem_ofPred_eq, Complex.mem_genericTwoStepSet_iff]

/-- `MonotoneOperator.planeGenericPairSet r₂` is an open subset of
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_planeGenericPairSet (r₂ : ℂ) : IsOpen (planeGenericPairSet r₂) := by
  let e := planeComplexEquiv.toHomeomorph.prodCongr planeComplexEquiv.toHomeomorph
  have hpre : planeGenericPairSet r₂ = e ⁻¹' Complex.genericTwoStepSet r₂ := by
    ext p
    exact mem_planeGenericPairSet_iff
  rw [hpre]
  exact (Complex.isOpen_genericTwoStepSet r₂).preimage e.continuous

/-- `MonotoneOperator.planeGenericPairSet r₂` is dense in
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem dense_planeGenericPairSet (r₂ : ℂ) : Dense (planeGenericPairSet r₂) := by
  let e := planeComplexEquiv.toHomeomorph.prodCongr planeComplexEquiv.toHomeomorph
  rw [dense_iff_inter_open]
  intro U hU ⟨p₀, hp₀⟩
  have hV_open : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hV_ne : (e.symm ⁻¹' U).Nonempty := ⟨e p₀, by simpa using hp₀⟩
  obtain ⟨q, hqU, hqG⟩ :=
    dense_iff_inter_open.mp (Complex.dense_genericTwoStepSet r₂) (e.symm ⁻¹' U) hV_open hV_ne
  refine ⟨e.symm q, hqU, ?_⟩
  rw [mem_planeGenericPairSet_iff]
  have heq : (planeComplexEquiv (e.symm q).1, planeComplexEquiv (e.symm q).2) = q := by
    ext <;> simp [e]
  rwa [heq]

/-- Every initial pair `(x₀, 0)` with `x₀ ≠ 0` lies in `planeGenericPairSet r₂`. -/
theorem mem_planeGenericPairSet_zero_right {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0)
    (r₂ : ℂ) :
    (x₀, 0) ∈ planeGenericPairSet r₂ := by
  rw [mem_planeGenericPairSet_iff, map_zero]
  exact Complex.mem_genericTwoStepSet_zero_right (planeComplexEquiv.map_ne_zero_iff.mpr hx₀) r₂

/-- Every diagonal initial pair `(x₀, x₀)` with `x₀ ≠ 0` and `r₂ ≠ 1` lies in
`planeGenericPairSet r₂`. -/
theorem mem_planeGenericPairSet_diag {x₀ : EuclideanSpace ℝ (Fin 2)} {r₂ : ℂ} (hx₀ : x₀ ≠ 0)
    (hr₂ : r₂ ≠ 1) :
    (x₀, x₀) ∈ planeGenericPairSet r₂ := by
  rw [mem_planeGenericPairSet_iff]
  exact Complex.mem_genericTwoStepSet_diag (planeComplexEquiv.map_ne_zero_iff.mpr hx₀) hr₂

/-- A planar sequence `u : ℕ → EuclideanSpace ℝ (Fin 2)` converges to `xStar` if and only if its
complexification `fun k ↦ planeComplexEquiv (u k)` converges to `planeComplexEquiv xStar`. -/
theorem tendsto_plane_iff_tendsto_planeComplexEquiv {u : ℕ → EuclideanSpace ℝ (Fin 2)}
    {xStar : EuclideanSpace ℝ (Fin 2)} :
    Tendsto u atTop (𝓝 xStar) ↔
      Tendsto (fun k ↦ planeComplexEquiv (u k)) atTop (𝓝 (planeComplexEquiv xStar)) := by
  constructor
  · intro hu
    exact planeComplexEquiv.continuous.continuousAt.tendsto.comp hu
  · intro hc
    have hsymm := planeComplexEquiv.symm.continuous.continuousAt.tendsto.comp hc
    rw [planeComplexEquiv.symm_apply_apply] at hsymm
    exact hsymm.congr fun k ↦ planeComplexEquiv.symm_apply_apply (u k)

/-- A planar sequence `u : ℕ → EuclideanSpace ℝ (Fin 2)` converges to some limit in
`EuclideanSpace ℝ (Fin 2)` if and only if `fun k ↦ planeComplexEquiv (u k)` converges in `ℂ`. -/
theorem exists_tendsto_plane_iff {u : ℕ → EuclideanSpace ℝ (Fin 2)} :
    (∃ xStar : EuclideanSpace ℝ (Fin 2), Tendsto u atTop (𝓝 xStar)) ↔
      (∃ w : ℂ, Tendsto (fun k ↦ planeComplexEquiv (u k)) atTop (𝓝 w)) := by
  constructor
  · rintro ⟨xStar, hx⟩
    exact ⟨planeComplexEquiv xStar, tendsto_plane_iff_tendsto_planeComplexEquiv.mp hx⟩
  · rintro ⟨w, hw⟩
    refine ⟨planeComplexEquiv.symm w, tendsto_plane_iff_tendsto_planeComplexEquiv.mpr ?_⟩
    rwa [planeComplexEquiv.apply_symm_apply]

end Papers.arxiv_2609_18373
