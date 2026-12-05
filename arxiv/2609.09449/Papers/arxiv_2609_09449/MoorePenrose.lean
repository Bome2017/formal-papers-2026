module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09449.Setup
public import Papers.arxiv_2609_09449.DriftAndSetLimits

/-!
# Row-Coercive Operators, Moore–Penrose Pseudo-Inverse, and Orthogonal Projections

Operator-theoretic foundations for ADMM and sGS-ADMM on linear conic programming
(`arXiv:2609.09449v1`), proved under standard Lean axioms:

1. **Row coercivity and Gram invertibility**: uniform Gram coercivity `IsRowCoercive`
   ($\mathcal{A}\mathcal{A}^* \succeq_Y \kappa\,\mathrm{Id}_Y$, $\kappa > 0$), metric-operator
   structure on $\mathcal{A}\mathcal{A}^*$, and totalized Gram inverse `gramInv`.
2. **Moore–Penrose pseudo-inverse and orthogonal subspace projections**:
   right pseudo-inverse `moorePenrose` ($\mathcal{A}^\dagger = \mathcal{A}^*(\mathcal{A}
   \mathcal{A}^*)^{-1}$), orthogonal projections `rangeAdjProj` ($P_{\mathcal{A}} =
   \mathcal{A}^\dagger \mathcal{A}$ onto $\mathrm{ran}(\mathcal{A}^*)$) and `kerOpProj`
   ($P_{\mathcal{A}}^\perp = \mathrm{Id}_X - P_{\mathcal{A}}$ onto $\ker(\mathcal{A})$), mutual
   orthogonality, Pythagorean norm identity, operator-norm bounds, and infimal-distance formula
   $\|P_{\mathcal{A}}^\perp z\| = \mathrm{dist}(z, \mathrm{ran}(\mathcal{A}^*))$.
3. **Uniform operator-Lipschitz perturbation bounds**: explicit Lipschitz constant `admmOpLipConst`
   governing $\|\mathcal{A}^\dagger - {\mathcal{A}'}^\dagger\|$ and
   $\|P_{\mathcal{A}} - P_{\mathcal{A}'}\| = \|P_{\mathcal{A}}^\perp - P_{\mathcal{A}'}^\perp\|$
   over bounded row-coercive operator classes.

## Main declarations

- Row coercivity & Gram inverse: `IsRowCoercive`, `IsRowCoercive.isMetricOperator_comp_adjoint`,
  `gramInv`, `gramInv_comp_self`, `comp_adjoint_comp_gramInv`, `norm_gramInv_le`.
- Moore–Penrose pseudo-inverse & projections: `moorePenrose`, `rangeAdjProj`, `kerOpProj`,
  `op_comp_moorePenrose`, `op_moorePenrose_apply`, `moorePenrose_injective`,
  `IsRowCoercive.adjoint_injective`, `rangeAdjProj_idem`, `rangeAdjProj_isSymmetric`,
  `kerOpProj_idem`, `kerOpProj_isSymmetric`, `rangeAdjProj_comp_kerOpProj`,
  `kerOpProj_comp_rangeAdjProj`, `rangeAdjProj_comp_moorePenrose`, `kerOpProj_comp_moorePenrose`,
  `op_comp_rangeAdjProj`, `op_comp_kerOpProj`, `inner_rangeAdjProj_kerOpProj`,
  `norm_sq_eq_rangeAdjProj_add_kerOpProj`, `norm_rangeAdjProj_le_one`, `norm_kerOpProj_le_one`,
  `norm_moorePenrose_le`, `kerOpProj_eq_zero_iff_mem_range_adjoint`, `norm_kerOpProj_eq_infDist`.
- Operator-Lipschitz estimates: `admmOpLipConst`, `admmOpLipConst_nonneg`,
  `norm_moorePenrose_and_proj_sub_le_admmOpLipConst`, `exists_moorePenrose_proj_lipschitz`.

## Source correspondence

Anchored to `sections/afterimage.tex` (line 10) and
`sections/appendix.tex`:
- `IsRowCoercive`, `gramInv`, `moorePenrose`, `rangeAdjProj`, `kerOpProj`,
  `op_comp_moorePenrose`, `norm_moorePenrose_le`, `norm_rangeAdjProj_le_one`,
  `norm_kerOpProj_le_one`, `norm_kerOpProj_eq_infDist`,
  `norm_moorePenrose_and_proj_sub_le_admmOpLipConst`, `exists_moorePenrose_proj_lipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_09449

section RowCoerciveAndProjections

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Uniform Gram row-coercivity $\mathcal{A}\mathcal{A}^* \succeq_Y \kappa\,\mathrm{Id}_Y$ with
strictly positive constant $\kappa > 0$. -/
def IsRowCoercive (κ : ℝ) (A : X →L[ℝ] Y) : Prop :=
  0 < κ ∧ ∀ y : Y, κ * ‖y‖ ^ 2 ≤ ⟪y, A (ContinuousLinearMap.adjoint A y)⟫_ℝ

/-- Definitional unfolding of `IsRowCoercive`. -/
theorem isRowCoercive_def (κ : ℝ) (A : X →L[ℝ] Y) :
    IsRowCoercive κ A =
      (0 < κ ∧ ∀ y : Y, κ * ‖y‖ ^ 2 ≤ ⟪y, A (ContinuousLinearMap.adjoint A y)⟫_ℝ) := rfl

@[simp, grind =]
theorem isRowCoercive_iff {κ : ℝ} {A : X →L[ℝ] Y} :
    IsRowCoercive κ A ↔
      0 < κ ∧ ∀ y : Y, κ * ‖y‖ ^ 2 ≤ ⟪y, A (ContinuousLinearMap.adjoint A y)⟫_ℝ := Iff.rfl

/-- Positivity $\kappa > 0$ extracted from `IsRowCoercive κ A`. -/
theorem IsRowCoercive.pos {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) : 0 < κ := hA.1

/-- Pointwise quadratic lower bound
$\kappa \|y\|^2 \le \langle y, \mathcal{A}\mathcal{A}^* y\rangle$. -/
theorem IsRowCoercive.le {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (y : Y) :
    κ * ‖y‖ ^ 2 ≤ ⟪y, A (ContinuousLinearMap.adjoint A y)⟫_ℝ := hA.2 y

/-- Equivalent adjoint-norm coercivity $\kappa \|y\|^2 \le \|\mathcal{A}^* y\|^2$. -/
theorem IsRowCoercive.le_norm_adjoint_sq {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A)
    (y : Y) : κ * ‖y‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint A y‖ ^ 2 := by
  have h := hA.le y
  rwa [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] at h

/-- When $Y$ is nontrivial, $\kappa$-row-coercivity forces $\sqrt{\kappa} \le \|\mathcal{A}\|$. -/
theorem IsRowCoercive.sqrt_le_opNorm [Nontrivial Y] {κ : ℝ} {A : X →L[ℝ] Y}
    (hA : IsRowCoercive κ A) : √κ ≤ ‖A‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsq : (√κ * ‖y‖) ^ 2 ≤ (‖A‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA.pos.le]
    calc κ * ‖y‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint A y‖ ^ 2 := hA.le_norm_adjoint_sq y
      _ ≤ (‖ContinuousLinearMap.adjoint A‖ * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.adjoint A).le_opNorm y) 2
      _ = (‖A‖ * ‖y‖) ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map]
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hy_pos.le),
    abs_of_nonneg (mul_nonneg (norm_nonneg A) hy_pos.le)] at habs
  exact le_of_mul_le_mul_right habs hy_pos

/-- When $Y$ is nontrivial, any row-coercive operator has strictly positive operator norm. -/
theorem IsRowCoercive.opNorm_pos [Nontrivial Y] {κ : ℝ} {A : X →L[ℝ] Y}
    (hA : IsRowCoercive κ A) : 0 < ‖A‖ :=
  (Real.sqrt_pos.mpr hA.pos).trans_le hA.sqrt_le_opNorm

/-- Under `IsRowCoercive κ A`, the Gram operator $\mathcal{A}\mathcal{A}^* : Y \to_L Y$ is a
self-adjoint positive-definite metric operator with spectral bounds $(\kappa, \|\mathcal{A}\|^2)$.
-/
theorem IsRowCoercive.isMetricOperator_comp_adjoint {κ : ℝ} {A : X →L[ℝ] Y}
    (hA : IsRowCoercive κ A) :
    IsMetricOperator (A.comp (ContinuousLinearMap.adjoint A)) κ (‖A‖ ^ 2) := by
  rw [isMetricOperator_iff]
  refine ⟨fun u v ↦ ?_, hA.pos, hA.le, fun y ↦ ?_⟩
  · change ⟪A (ContinuousLinearMap.adjoint A u), v⟫_ℝ =
      ⟪u, A (ContinuousLinearMap.adjoint A v)⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  · change ⟪y, A (ContinuousLinearMap.adjoint A y)⟫_ℝ ≤ ‖A‖ ^ 2 * ‖y‖ ^ 2
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    calc ‖ContinuousLinearMap.adjoint A y‖ ^ 2
        ≤ (‖ContinuousLinearMap.adjoint A‖ * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.adjoint A).le_opNorm y) 2
      _ = ‖A‖ ^ 2 * ‖y‖ ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map, mul_pow]

/-- Totalized inverse $(\mathcal{A}\mathcal{A}^*)^{-1} \in \mathcal{L}(Y, Y)$ of the Gram operator
$\mathcal{A}\mathcal{A}^*$, returning the continuous linear inverse when $\mathcal{A}$ is
row-coercive for some $\kappa > 0$ and $0$ otherwise. -/
noncomputable def gramInv (A : X →L[ℝ] Y) : Y →L[ℝ] Y := by
  classical
  exact if h : ∃ κ : ℝ, IsRowCoercive κ A then
    h.choose_spec.isMetricOperator_comp_adjoint.toContinuousLinearEquiv.symm.toContinuousLinearMap
  else 0

/-- Definitional unfolding of `gramInv`. -/
theorem gramInv_def (A : X →L[ℝ] Y) :
    gramInv A = (by
      classical
      exact if h : ∃ κ : ℝ, IsRowCoercive κ A then
        (h.choose_spec.isMetricOperator_comp_adjoint).toContinuousLinearEquiv.symm
          |>.toContinuousLinearMap
      else 0) := rfl

/-- Moore–Penrose right pseudo-inverse
$\mathcal{A}^\dagger = \mathcal{A}^* (\mathcal{A}\mathcal{A}^*)^{-1} \in \mathcal{L}(Y, X)$. -/
noncomputable def moorePenrose (A : X →L[ℝ] Y) : Y →L[ℝ] X :=
  (ContinuousLinearMap.adjoint A).comp (gramInv A)

/-- Definitional unfolding of `moorePenrose`. -/
theorem moorePenrose_def (A : X →L[ℝ] Y) :
    moorePenrose A = (ContinuousLinearMap.adjoint A).comp (gramInv A) := rfl

@[simp, grind =]
theorem moorePenrose_apply (A : X →L[ℝ] Y) (y : Y) :
    moorePenrose A y = ContinuousLinearMap.adjoint A (gramInv A y) := rfl

/-- Orthogonal projection $P_{\mathcal{A}} = \mathcal{A}^\dagger \mathcal{A} \in \mathcal{L}(X, X)$
onto $\mathrm{ran}(\mathcal{A}^*)$ under row coercivity. -/
noncomputable def rangeAdjProj (A : X →L[ℝ] Y) : X →L[ℝ] X :=
  (moorePenrose A).comp A

/-- Definitional unfolding of `rangeAdjProj`. -/
theorem rangeAdjProj_def (A : X →L[ℝ] Y) : rangeAdjProj A = (moorePenrose A).comp A := rfl

/-- Complementary orthogonal projection
$P_{\mathcal{A}}^\perp = \mathrm{Id}_X - P_{\mathcal{A}} \in \mathcal{L}(X, X)$ onto
$\ker(\mathcal{A})$ under row coercivity. -/
noncomputable def kerOpProj (A : X →L[ℝ] Y) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - rangeAdjProj A

/-- Definitional unfolding of `kerOpProj`. -/
theorem kerOpProj_def (A : X →L[ℝ] Y) :
    kerOpProj A = ContinuousLinearMap.id ℝ X - rangeAdjProj A := rfl

@[simp, grind =]
theorem kerOpProj_apply (A : X →L[ℝ] Y) (x : X) : kerOpProj A x = x - rangeAdjProj A x := rfl

/-- Complementary decomposition $P_{\mathcal{A}} x + P_{\mathcal{A}}^\perp x = x$. -/
theorem rangeAdjProj_add_kerOpProj (A : X →L[ℝ] Y) (x : X) :
    rangeAdjProj A x + kerOpProj A x = x := add_sub_cancel _ _

/-- Left-inverse identity $(\mathcal{A}\mathcal{A}^*)^{-1} (\mathcal{A}\mathcal{A}^*) =
\mathrm{Id}_Y$ under row coercivity. -/
theorem gramInv_comp_self {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (gramInv A).comp (A.comp (ContinuousLinearMap.adjoint A)) = ContinuousLinearMap.id ℝ Y := by
  classical
  have hex : ∃ κ' : ℝ, IsRowCoercive κ' A := ⟨κ, hA⟩
  ext y
  simp only [gramInv_def, hex, ↓reduceDIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply]
  exact hex.choose_spec.isMetricOperator_comp_adjoint.toContinuousLinearEquiv.symm_apply_apply y

/-- Right-inverse identity $(\mathcal{A}\mathcal{A}^*) (\mathcal{A}\mathcal{A}^*)^{-1} =
\mathrm{Id}_Y$ under row coercivity. -/
theorem comp_adjoint_comp_gramInv {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (A.comp (ContinuousLinearMap.adjoint A)).comp (gramInv A) = ContinuousLinearMap.id ℝ Y := by
  classical
  have hex : ∃ κ' : ℝ, IsRowCoercive κ' A := ⟨κ, hA⟩
  ext y
  simp only [gramInv_def, hex, ↓reduceDIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply]
  exact hex.choose_spec.isMetricOperator_comp_adjoint.toContinuousLinearEquiv.apply_symm_apply y

private lemma gramInv_isSymmetric {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (gramInv A).toLinearMap.IsSymmetric := by
  intro u v
  have hu : A (ContinuousLinearMap.adjoint A (gramInv A u)) = u :=
    DFunLike.congr_fun (comp_adjoint_comp_gramInv hA) u
  have hv : A (ContinuousLinearMap.adjoint A (gramInv A v)) = v :=
    DFunLike.congr_fun (comp_adjoint_comp_gramInv hA) v
  change ⟪gramInv A u, v⟫_ℝ = ⟪u, gramInv A v⟫_ℝ
  conv_lhs => rw [← hv]
  conv_rhs => rw [← hu]
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Right-inverse property $\mathcal{A} \mathcal{A}^\dagger = \mathrm{Id}_Y$ under row coercivity.
-/
theorem op_comp_moorePenrose {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    A.comp (moorePenrose A) = ContinuousLinearMap.id ℝ Y := by
  rw [moorePenrose_def, ← ContinuousLinearMap.comp_assoc]
  exact comp_adjoint_comp_gramInv hA

/-- Pointwise right-inverse identity $\mathcal{A}(\mathcal{A}^\dagger y) = y$ under row coercivity.
-/
theorem op_moorePenrose_apply {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (y : Y) :
    A (moorePenrose A y) = y :=
  DFunLike.congr_fun (op_comp_moorePenrose hA) y

/-- Injectivity of the Moore–Penrose pseudo-inverse $\mathcal{A}^\dagger$ under row coercivity. -/
theorem moorePenrose_injective {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    Function.Injective (moorePenrose A) :=
  Function.LeftInverse.injective (op_moorePenrose_apply hA)

/-- Injectivity of $\mathcal{A}^*$ under row coercivity. -/
theorem IsRowCoercive.adjoint_injective {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    Function.Injective (ContinuousLinearMap.adjoint A) := by
  intro y₁ y₂ h
  have hsub : ContinuousLinearMap.adjoint A (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
  have h0 : κ * ‖y₁ - y₂‖ ^ 2 ≤ 0 := by
    simpa [hsub] using hA.le_norm_adjoint_sq (y₁ - y₂)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h0 hA.pos) (sq_nonneg _))))

/-- Idempotence $P_{\mathcal{A}}^2 = P_{\mathcal{A}}$ under row coercivity. -/
theorem rangeAdjProj_idem {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (rangeAdjProj A).comp (rangeAdjProj A) = rangeAdjProj A := by
  rw [rangeAdjProj_def, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc A,
    op_comp_moorePenrose hA, ContinuousLinearMap.id_comp]

/-- Pointwise idempotence $P_{\mathcal{A}}(P_{\mathcal{A}} x) = P_{\mathcal{A}} x$ under row
coercivity. -/
theorem rangeAdjProj_rangeAdjProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (x : X) :
    rangeAdjProj A (rangeAdjProj A x) = rangeAdjProj A x :=
  DFunLike.congr_fun (rangeAdjProj_idem hA) x

/-- Symmetry of $P_{\mathcal{A}}$ under row coercivity. -/
theorem rangeAdjProj_isSymmetric {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (rangeAdjProj A).toLinearMap.IsSymmetric := by
  intro u v
  have hsym : ⟪gramInv A (A u), A v⟫_ℝ = ⟪A u, gramInv A (A v)⟫_ℝ :=
    gramInv_isSymmetric hA (A u) (A v)
  change ⟪ContinuousLinearMap.adjoint A (gramInv A (A u)), v⟫_ℝ =
    ⟪u, ContinuousLinearMap.adjoint A (gramInv A (A v))⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, hsym]

/-- Idempotence $(P_{\mathcal{A}}^\perp)^2 = P_{\mathcal{A}}^\perp$ under row coercivity. -/
theorem kerOpProj_idem {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (kerOpProj A).comp (kerOpProj A) = kerOpProj A := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, kerOpProj_apply, map_sub]
  rw [rangeAdjProj_rangeAdjProj hA, sub_self, sub_zero]

/-- Pointwise idempotence $P_{\mathcal{A}}^\perp(P_{\mathcal{A}}^\perp x) = P_{\mathcal{A}}^\perp x$
under row coercivity. -/
theorem kerOpProj_kerOpProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (x : X) :
    kerOpProj A (kerOpProj A x) = kerOpProj A x :=
  DFunLike.congr_fun (kerOpProj_idem hA) x

/-- Symmetry of $P_{\mathcal{A}}^\perp$ under row coercivity. -/
theorem kerOpProj_isSymmetric {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (kerOpProj A).toLinearMap.IsSymmetric := by
  intro u v
  have hsym : ⟪rangeAdjProj A u, v⟫_ℝ = ⟪u, rangeAdjProj A v⟫_ℝ :=
    rangeAdjProj_isSymmetric hA u v
  change ⟪u - rangeAdjProj A u, v⟫_ℝ = ⟪u, v - rangeAdjProj A v⟫_ℝ
  rw [inner_sub_left, inner_sub_right, hsym]

/-- Mutual annihilation $P_{\mathcal{A}} P_{\mathcal{A}}^\perp = 0$ under row coercivity. -/
theorem rangeAdjProj_comp_kerOpProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (rangeAdjProj A).comp (kerOpProj A) = 0 := by
  ext x
  simpa [kerOpProj_apply, map_sub, sub_eq_zero] using (rangeAdjProj_rangeAdjProj hA x).symm

/-- Pointwise annihilation $P_{\mathcal{A}}(P_{\mathcal{A}}^\perp x) = 0$ under row coercivity. -/
theorem rangeAdjProj_kerOpProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (x : X) :
    rangeAdjProj A (kerOpProj A x) = 0 :=
  DFunLike.congr_fun (rangeAdjProj_comp_kerOpProj hA) x

/-- Mutual annihilation $P_{\mathcal{A}}^\perp P_{\mathcal{A}} = 0$ under row coercivity. -/
theorem kerOpProj_comp_rangeAdjProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (kerOpProj A).comp (rangeAdjProj A) = 0 := by
  ext x
  simpa [kerOpProj_apply, sub_eq_zero] using (rangeAdjProj_rangeAdjProj hA x).symm

/-- Pointwise annihilation $P_{\mathcal{A}}^\perp(P_{\mathcal{A}} x) = 0$ under row coercivity. -/
theorem kerOpProj_rangeAdjProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (x : X) :
    kerOpProj A (rangeAdjProj A x) = 0 :=
  DFunLike.congr_fun (kerOpProj_comp_rangeAdjProj hA) x

/-- Absorption $P_{\mathcal{A}} \mathcal{A}^\dagger = \mathcal{A}^\dagger$ under row coercivity. -/
theorem rangeAdjProj_comp_moorePenrose {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (rangeAdjProj A).comp (moorePenrose A) = moorePenrose A := by
  rw [rangeAdjProj_def, ContinuousLinearMap.comp_assoc, op_comp_moorePenrose hA,
    ContinuousLinearMap.comp_id]

/-- Pointwise absorption $P_{\mathcal{A}}(\mathcal{A}^\dagger y) = \mathcal{A}^\dagger y$ under row
coercivity. -/
theorem rangeAdjProj_moorePenrose {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (y : Y) :
    rangeAdjProj A (moorePenrose A y) = moorePenrose A y :=
  DFunLike.congr_fun (rangeAdjProj_comp_moorePenrose hA) y

/-- Annihilation $P_{\mathcal{A}}^\perp \mathcal{A}^\dagger = 0$ under row coercivity. -/
theorem kerOpProj_comp_moorePenrose {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    (kerOpProj A).comp (moorePenrose A) = 0 := by
  ext y
  simpa [kerOpProj_apply, sub_eq_zero] using (rangeAdjProj_moorePenrose hA y).symm

/-- Pointwise annihilation $P_{\mathcal{A}}^\perp(\mathcal{A}^\dagger y) = 0$ under row coercivity.
-/
theorem kerOpProj_moorePenrose {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (y : Y) :
    kerOpProj A (moorePenrose A y) = 0 :=
  DFunLike.congr_fun (kerOpProj_comp_moorePenrose hA) y

/-- Action of $P_{\mathcal{A}}$ on $\mathrm{ran}(\mathcal{A}^*)$:
$P_{\mathcal{A}}(\mathcal{A}^* y) = \mathcal{A}^* y$ under row coercivity. -/
theorem rangeAdjProj_adjoint_apply {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (y : Y) :
    rangeAdjProj A (ContinuousLinearMap.adjoint A y) = ContinuousLinearMap.adjoint A y := by
  change ContinuousLinearMap.adjoint A
    (((gramInv A).comp (A.comp (ContinuousLinearMap.adjoint A))) y) =
    ContinuousLinearMap.adjoint A y
  rw [gramInv_comp_self hA, ContinuousLinearMap.id_apply]

/-- Action of $P_{\mathcal{A}}^\perp$ on $\mathrm{ran}(\mathcal{A}^*)$:
$P_{\mathcal{A}}^\perp(\mathcal{A}^* y) = 0$ under row coercivity. -/
theorem kerOpProj_adjoint_apply {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (y : Y) :
    kerOpProj A (ContinuousLinearMap.adjoint A y) = 0 := by
  rw [kerOpProj_apply, rangeAdjProj_adjoint_apply hA, sub_self]

/-- Absorption $\mathcal{A} P_{\mathcal{A}} = \mathcal{A}$ under row coercivity. -/
theorem op_comp_rangeAdjProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    A.comp (rangeAdjProj A) = A := by
  rw [rangeAdjProj_def, ← ContinuousLinearMap.comp_assoc, op_comp_moorePenrose hA,
    ContinuousLinearMap.id_comp]

/-- Kernel property $\mathcal{A} P_{\mathcal{A}}^\perp = 0$ under row coercivity. -/
theorem op_comp_kerOpProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    A.comp (kerOpProj A) = 0 := by
  ext x
  simpa [kerOpProj_apply, map_sub, sub_eq_zero] using
    (DFunLike.congr_fun (op_comp_rangeAdjProj hA) x).symm

/-- Orthogonality $\langle P_{\mathcal{A}} u, P_{\mathcal{A}}^\perp v \rangle = 0$ under row
coercivity. -/
theorem inner_rangeAdjProj_kerOpProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (u v : X) :
    ⟪rangeAdjProj A u, kerOpProj A v⟫_ℝ = 0 := by
  have hsym : ⟪rangeAdjProj A u, kerOpProj A v⟫_ℝ = ⟪u, rangeAdjProj A (kerOpProj A v)⟫_ℝ :=
    rangeAdjProj_isSymmetric hA u (kerOpProj A v)
  rw [hsym, rangeAdjProj_kerOpProj hA, inner_zero_right]

/-- Pythagorean norm decomposition
$\|x\|^2 = \|P_{\mathcal{A}} x\|^2 + \|P_{\mathcal{A}}^\perp x\|^2$ under row coercivity. -/
theorem norm_sq_eq_rangeAdjProj_add_kerOpProj {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A)
    (x : X) : ‖x‖ ^ 2 = ‖rangeAdjProj A x‖ ^ 2 + ‖kerOpProj A x‖ ^ 2 := by
  conv_lhs => rw [← rangeAdjProj_add_kerOpProj A x]
  rw [norm_add_sq_real, inner_rangeAdjProj_kerOpProj hA, mul_zero, add_zero]

/-- Pointwise nonexpansiveness $\|P_{\mathcal{A}} x\| \le \|x\|$ under row coercivity. -/
theorem norm_rangeAdjProj_apply_le {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (x : X) :
    ‖rangeAdjProj A x‖ ≤ ‖x‖ := by
  have hsq : ‖rangeAdjProj A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_rangeAdjProj_add_kerOpProj hA x]
    linarith [sq_nonneg ‖kerOpProj A x‖]
  nlinarith [norm_nonneg (rangeAdjProj A x), norm_nonneg x]

/-- Pointwise nonexpansiveness $\|P_{\mathcal{A}}^\perp x\| \le \|x\|$ under row coercivity. -/
theorem norm_kerOpProj_apply_le {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (x : X) :
    ‖kerOpProj A x‖ ≤ ‖x‖ := by
  have hsq : ‖kerOpProj A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_rangeAdjProj_add_kerOpProj hA x]
    linarith [sq_nonneg ‖rangeAdjProj A x‖]
  nlinarith [norm_nonneg (kerOpProj A x), norm_nonneg x]

/-- Operator-norm bound $\|P_{\mathcal{A}}\| \le 1$ under row coercivity. -/
theorem norm_rangeAdjProj_le_one {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    ‖rangeAdjProj A‖ ≤ 1 :=
  (rangeAdjProj A).opNorm_le_bound zero_le_one fun x ↦ by
    simpa using norm_rangeAdjProj_apply_le hA x

/-- Operator-norm bound $\|P_{\mathcal{A}}^\perp\| \le 1$ under row coercivity. -/
theorem norm_kerOpProj_le_one {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    ‖kerOpProj A‖ ≤ 1 :=
  (kerOpProj A).opNorm_le_bound zero_le_one fun x ↦ by
    simpa using norm_kerOpProj_apply_le hA x

/-- Operator-norm bound $\|(\mathcal{A}\mathcal{A}^*)^{-1}\| \le \kappa^{-1}$ under
`IsRowCoercive κ A`. -/
theorem norm_gramInv_le {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    ‖gramInv A‖ ≤ κ⁻¹ := by
  refine (gramInv A).opNorm_le_bound (inv_nonneg.mpr hA.pos.le) fun y ↦ ?_
  set u := gramInv A y
  have hu : A (ContinuousLinearMap.adjoint A u) = y :=
    DFunLike.congr_fun (comp_adjoint_comp_gramInv hA) y
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hA.pos.le) (norm_nonneg y)
  · have hle : κ * ‖u‖ ^ 2 ≤ ‖u‖ * ‖y‖ :=
      (hA.le u).trans (hu ▸ real_inner_le_norm u y)
    have hmul : ‖u‖ * κ ≤ ‖y‖ := le_of_mul_le_mul_right (by nlinarith) hpos
    exact (le_inv_mul_iff₀' hA.pos).mpr hmul

/-- Operator-norm bound $\|\mathcal{A}^\dagger\| \le \kappa^{-1/2}$ under `IsRowCoercive κ A`. -/
theorem norm_moorePenrose_le {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) :
    ‖moorePenrose A‖ ≤ κ ^ (-(1 / 2 : ℝ)) := by
  have hsp : 0 < √κ := Real.sqrt_pos.mpr hA.pos
  have hrpow : κ ^ (-(1 / 2 : ℝ)) = (√κ)⁻¹ := by
    rw [Real.rpow_neg hA.pos.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  refine (moorePenrose A).opNorm_le_bound (inv_nonneg.mpr hsp.le) fun y ↦ ?_
  set u := gramInv A y
  have hu : A (ContinuousLinearMap.adjoint A u) = y :=
    DFunLike.congr_fun (comp_adjoint_comp_gramInv hA) y
  have hnorm_sq : ‖moorePenrose A y‖ ^ 2 = ⟪u, y⟫_ℝ := by
    rw [moorePenrose_apply, ← real_inner_self_eq_norm_sq,
      ContinuousLinearMap.adjoint_inner_left, hu]
  rcases eq_or_lt_of_le (norm_nonneg (moorePenrose A y)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hsp.le) (norm_nonneg y)
  · have hku : √κ * ‖u‖ ≤ ‖moorePenrose A y‖ := by
      have hsq : (√κ * ‖u‖) ^ 2 ≤ ‖moorePenrose A y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA.pos.le]
        exact hA.le_norm_adjoint_sq u
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (mul_nonneg hsp.le (norm_nonneg u)), abs_of_pos hpos] at habs
    have h1 : √κ * ‖moorePenrose A y‖ ^ 2 ≤ ‖moorePenrose A y‖ * ‖y‖ := by
      calc √κ * ‖moorePenrose A y‖ ^ 2
          = √κ * ⟪u, y⟫_ℝ := by rw [hnorm_sq]
        _ ≤ √κ * (‖u‖ * ‖y‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm u y) hsp.le
        _ = (√κ * ‖u‖) * ‖y‖ := by ring
        _ ≤ ‖moorePenrose A y‖ * ‖y‖ := mul_le_mul_of_nonneg_right hku (norm_nonneg y)
    have h2 : ‖moorePenrose A y‖ * √κ ≤ ‖y‖ := le_of_mul_le_mul_right (by nlinarith) hpos
    exact (le_inv_mul_iff₀' hsp).mpr h2

/-- Kernel of $P_{\mathcal{A}}^\perp$ equals $\mathrm{ran}(\mathcal{A}^*)$ under row coercivity. -/
theorem kerOpProj_eq_zero_iff_mem_range_adjoint {κ : ℝ} {A : X →L[ℝ] Y}
    (hA : IsRowCoercive κ A) {z : X} :
    kerOpProj A z = 0 ↔ z ∈ Set.range (ContinuousLinearMap.adjoint A) := by
  refine ⟨fun hz ↦ ⟨gramInv A (A z), ?_⟩, ?_⟩
  · exact (sub_eq_zero.mp hz).symm
  · rintro ⟨y, rfl⟩
    exact kerOpProj_adjoint_apply hA y

/-- Exact infimal-distance formula $\|P_{\mathcal{A}}^\perp z\| =
\mathrm{dist}(z, \mathrm{ran}(\mathcal{A}^*))$ under row coercivity. -/
theorem norm_kerOpProj_eq_infDist {κ : ℝ} {A : X →L[ℝ] Y} (hA : IsRowCoercive κ A) (z : X) :
    ‖kerOpProj A z‖ = Metric.infDist z (Set.range (ContinuousLinearMap.adjoint A)) := by
  have hne : (Set.range (ContinuousLinearMap.adjoint A)).Nonempty := ⟨0, 0, map_zero _⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨y, rfl⟩
    rw [dist_eq_norm]
    have hdecomp : z - ContinuousLinearMap.adjoint A y =
        ContinuousLinearMap.adjoint A (gramInv A (A z) - y) + kerOpProj A z := by
      rw [map_sub]
      change z - ContinuousLinearMap.adjoint A y =
        (rangeAdjProj A z - ContinuousLinearMap.adjoint A y) + (z - rangeAdjProj A z)
      abel
    have horth : ⟪ContinuousLinearMap.adjoint A (gramInv A (A z) - y), kerOpProj A z⟫_ℝ = 0 := by
      rw [← rangeAdjProj_adjoint_apply hA (gramInv A (A z) - y)]
      exact inner_rangeAdjProj_kerOpProj hA _ z
    have hsq : ‖kerOpProj A z‖ ^ 2 ≤ ‖z - ContinuousLinearMap.adjoint A y‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
      linarith [sq_nonneg ‖ContinuousLinearMap.adjoint A (gramInv A (A z) - y)‖]
    nlinarith [norm_nonneg (kerOpProj A z), norm_nonneg (z - ContinuousLinearMap.adjoint A y)]
  · have hmem : rangeAdjProj A z ∈ Set.range (ContinuousLinearMap.adjoint A) :=
      ⟨gramInv A (A z), rfl⟩
    simpa [dist_eq_norm, kerOpProj_apply] using Metric.infDist_le_dist_of_mem hmem

/-- Operator-Lipschitz constant governing $\mathcal{A}^\dagger$, $P_{\mathcal{A}}$, and
$P_{\mathcal{A}}^\perp$ over operators with row-coercivity constant $\kappa$ and norm at most
$M_A$. -/
noncomputable def admmOpLipConst (κ M_A : ℝ) : ℝ :=
  (|κ|⁻¹ + 2 * M_A ^ 2 * |κ|⁻¹ ^ 2) * (1 + max 0 M_A) + |κ| ^ (-(1 / 2 : ℝ))

/-- Nonnegativity of `admmOpLipConst κ M_A`. -/
theorem admmOpLipConst_nonneg (κ M_A : ℝ) : 0 ≤ admmOpLipConst κ M_A := by
  dsimp only [admmOpLipConst]
  have h1 : 0 ≤ |κ|⁻¹ + 2 * M_A ^ 2 * |κ|⁻¹ ^ 2 := by positivity
  have h2 : 0 ≤ 1 + max 0 M_A := by positivity
  have h3 : 0 ≤ |κ| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg κ) _
  positivity

/-- Uniform operator-Lipschitz estimates for $\mathcal{A}^\dagger$, $P_{\mathcal{A}}$, and
$P_{\mathcal{A}}^\perp$ over bounded row-coercive operator classes:
$\|\mathcal{A}^\dagger - {\mathcal{A}'}^\dagger\| \le c_U \|\mathcal{A} - \mathcal{A}'\|$ and
$\|P_{\mathcal{A}} - P_{\mathcal{A}'}\| = \|P_{\mathcal{A}}^\perp - P_{\mathcal{A}'}^\perp\| \le
c_U \|\mathcal{A} - \mathcal{A}'\|$. -/
theorem norm_moorePenrose_and_proj_sub_le_admmOpLipConst {κ M_A : ℝ} {A A' : X →L[ℝ] Y}
    (hA : IsRowCoercive κ A) (hA' : IsRowCoercive κ A') (hMA : ‖A‖ ≤ M_A) (hMA' : ‖A'‖ ≤ M_A) :
    ‖moorePenrose A - moorePenrose A'‖ ≤ admmOpLipConst κ M_A * ‖A - A'‖ ∧
      ‖rangeAdjProj A - rangeAdjProj A'‖ = ‖kerOpProj A - kerOpProj A'‖ ∧
      ‖rangeAdjProj A - rangeAdjProj A'‖ ≤ admmOpLipConst κ M_A * ‖A - A'‖ := by
  have hκ_pos : 0 < κ := hA.pos
  have hMA_nn : 0 ≤ M_A := (norm_nonneg A).trans hMA
  have habs_κ : |κ| = κ := abs_of_pos hκ_pos
  let G := A.comp (ContinuousLinearMap.adjoint A)
  let G' := A'.comp (ContinuousLinearMap.adjoint A')
  have hres : gramInv A - gramInv A' =
      (gramInv A).comp ((G' - G).comp (gramInv A')) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      show G'.comp (gramInv A') = ContinuousLinearMap.id ℝ Y from comp_adjoint_comp_gramInv hA',
      ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc (gramInv A) G,
      show (gramInv A).comp G = ContinuousLinearMap.id ℝ Y from gramInv_comp_self hA,
      ContinuousLinearMap.id_comp]
  have hGdiff : G - G' =
      (A - A').comp (ContinuousLinearMap.adjoint A) +
        A'.comp (ContinuousLinearMap.adjoint (A - A')) := by
    ext y
    change A (ContinuousLinearMap.adjoint A y) - A' (ContinuousLinearMap.adjoint A' y) =
      (A - A') (ContinuousLinearMap.adjoint A y) + A' (ContinuousLinearMap.adjoint (A - A') y)
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]
    abel
  have hGnorm : ‖G' - G‖ ≤ 2 * M_A * ‖A - A'‖ := by
    rw [norm_sub_rev, hGdiff]
    calc ‖(A - A').comp (ContinuousLinearMap.adjoint A) +
            A'.comp (ContinuousLinearMap.adjoint (A - A'))‖
        ≤ ‖(A - A').comp (ContinuousLinearMap.adjoint A)‖ +
            ‖A'.comp (ContinuousLinearMap.adjoint (A - A'))‖ := norm_add_le _ _
      _ ≤ ‖A - A'‖ * ‖ContinuousLinearMap.adjoint A‖ +
            ‖A'‖ * ‖ContinuousLinearMap.adjoint (A - A')‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ = ‖A - A'‖ * ‖A‖ + ‖A'‖ * ‖A - A'‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A - A'‖ * M_A + M_A * ‖A - A'‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hMA (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hMA' (norm_nonneg _))
      _ = 2 * M_A * ‖A - A'‖ := by ring
  have hginv : ‖gramInv A - gramInv A'‖ ≤ (2 * M_A * κ⁻¹ ^ 2) * ‖A - A'‖ := by
    rw [hres]
    calc ‖(gramInv A).comp ((G' - G).comp (gramInv A'))‖
        ≤ ‖gramInv A‖ * ‖(G' - G).comp (gramInv A')‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖gramInv A‖ * (‖G' - G‖ * ‖gramInv A'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ κ⁻¹ * ((2 * M_A * ‖A - A'‖) * κ⁻¹) :=
          mul_le_mul (norm_gramInv_le hA)
            (mul_le_mul hGnorm (norm_gramInv_le hA') (norm_nonneg _) (by positivity))
            (by positivity) (inv_nonneg.mpr hκ_pos.le)
      _ = (2 * M_A * κ⁻¹ ^ 2) * ‖A - A'‖ := by ring
  set c_mp : ℝ := κ⁻¹ + 2 * M_A ^ 2 * κ⁻¹ ^ 2
  have hc_mp_nn : 0 ≤ c_mp := by dsimp only [c_mp]; positivity
  have hmp_diff : moorePenrose A - moorePenrose A' =
      (ContinuousLinearMap.adjoint (A - A')).comp (gramInv A) +
        (ContinuousLinearMap.adjoint A').comp (gramInv A - gramInv A') := by
    ext y
    change moorePenrose A y - moorePenrose A' y =
      ContinuousLinearMap.adjoint (A - A') (gramInv A y) +
        ContinuousLinearMap.adjoint A' ((gramInv A - gramInv A') y)
    simp only [moorePenrose_apply, FunLike.coe_sub, Pi.sub_apply, map_sub]
    abel
  have hmp : ‖moorePenrose A - moorePenrose A'‖ ≤ c_mp * ‖A - A'‖ := by
    rw [hmp_diff]
    calc ‖(ContinuousLinearMap.adjoint (A - A')).comp (gramInv A) +
            (ContinuousLinearMap.adjoint A').comp (gramInv A - gramInv A')‖
        ≤ ‖(ContinuousLinearMap.adjoint (A - A')).comp (gramInv A)‖ +
            ‖(ContinuousLinearMap.adjoint A').comp (gramInv A - gramInv A')‖ := norm_add_le _ _
      _ ≤ ‖ContinuousLinearMap.adjoint (A - A')‖ * ‖gramInv A‖ +
            ‖ContinuousLinearMap.adjoint A'‖ * ‖gramInv A - gramInv A'‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ = ‖A - A'‖ * ‖gramInv A‖ + ‖A'‖ * ‖gramInv A - gramInv A'‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A - A'‖ * κ⁻¹ + M_A * ((2 * M_A * κ⁻¹ ^ 2) * ‖A - A'‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_gramInv_le hA) (norm_nonneg _))
            (mul_le_mul hMA' hginv (norm_nonneg _) hMA_nn)
      _ = c_mp * ‖A - A'‖ := by dsimp only [c_mp]; ring
  have hproj_diff : rangeAdjProj A - rangeAdjProj A' =
      (moorePenrose A - moorePenrose A').comp A + (moorePenrose A').comp (A - A') := by
    ext x
    change moorePenrose A (A x) - moorePenrose A' (A' x) =
      (moorePenrose A - moorePenrose A') (A x) + moorePenrose A' ((A - A') x)
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]
    abel
  have hproj : ‖rangeAdjProj A - rangeAdjProj A'‖ ≤
      (c_mp * M_A + κ ^ (-(1 / 2 : ℝ))) * ‖A - A'‖ := by
    rw [hproj_diff]
    calc ‖(moorePenrose A - moorePenrose A').comp A + (moorePenrose A').comp (A - A')‖
        ≤ ‖(moorePenrose A - moorePenrose A').comp A‖ + ‖(moorePenrose A').comp (A - A')‖ :=
          norm_add_le _ _
      _ ≤ ‖moorePenrose A - moorePenrose A'‖ * ‖A‖ + ‖moorePenrose A'‖ * ‖A - A'‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ (c_mp * ‖A - A'‖) * M_A + κ ^ (-(1 / 2 : ℝ)) * ‖A - A'‖ :=
          add_le_add (mul_le_mul hmp hMA (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right (norm_moorePenrose_le hA') (norm_nonneg _))
      _ = (c_mp * M_A + κ ^ (-(1 / 2 : ℝ))) * ‖A - A'‖ := by ring
  have hker_eq : kerOpProj A - kerOpProj A' = -(rangeAdjProj A - rangeAdjProj A') := by
    ext x; simp [kerOpProj_apply]
  have hr_nn : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ_pos.le _
  have hc_le1 : c_mp ≤ admmOpLipConst κ M_A := by
    dsimp only [admmOpLipConst]
    rw [habs_κ, max_eq_right hMA_nn]
    change c_mp ≤ c_mp * (1 + M_A) + κ ^ (-(1 / 2 : ℝ))
    nlinarith
  have hc_le2 : c_mp * M_A + κ ^ (-(1 / 2 : ℝ)) ≤ admmOpLipConst κ M_A := by
    dsimp only [admmOpLipConst]
    rw [habs_κ, max_eq_right hMA_nn]
    change c_mp * M_A + κ ^ (-(1 / 2 : ℝ)) ≤ c_mp * (1 + M_A) + κ ^ (-(1 / 2 : ℝ))
    linarith
  exact ⟨hmp.trans (mul_le_mul_of_nonneg_right hc_le1 (norm_nonneg _)),
    by rw [hker_eq, norm_neg],
    hproj.trans (mul_le_mul_of_nonneg_right hc_le2 (norm_nonneg _))⟩

/-- Existence of a finite operator-Lipschitz constant $c_U \ge 0$ depending only on $\kappa$ and
$M_A$ bounding differences of $\mathcal{A}^\dagger$, $P_{\mathcal{A}}$, and
$P_{\mathcal{A}}^\perp$. -/
theorem exists_moorePenrose_proj_lipschitz (κ M_A : ℝ) :
    ∃ c_U ≥ 0, ∀ {A A' : X →L[ℝ] Y},
      IsRowCoercive κ A → IsRowCoercive κ A' → ‖A‖ ≤ M_A → ‖A'‖ ≤ M_A →
        ‖moorePenrose A - moorePenrose A'‖ ≤ c_U * ‖A - A'‖ ∧
        ‖rangeAdjProj A - rangeAdjProj A'‖ = ‖kerOpProj A - kerOpProj A'‖ ∧
        ‖rangeAdjProj A - rangeAdjProj A'‖ ≤ c_U * ‖A - A'‖ :=
  ⟨admmOpLipConst κ M_A, admmOpLipConst_nonneg κ M_A, fun hA hA' hMA hMA' ↦
    norm_moorePenrose_and_proj_sub_le_admmOpLipConst hA hA' hMA hMA'⟩

end RowCoerciveAndProjections

end Papers.arxiv_2609_09449
