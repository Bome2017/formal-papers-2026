module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Operator Geometry of Hilbert
   Ball Automorphisms", arXiv:2606.18736, https://arxiv.org/abs/2606.18736v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.NormedSpace.Orthogonality
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Operator Geometry of Hilbert Ball Automorphisms: Definitions and Block Operator Calculus

This module defines the Möbius automorphisms $\phi_{a, U}$ of the open unit ball $B$ of a
complex Hilbert space $\mathcal{H}$, their block operator matrix representations $M_{\phi_{a, U}}$
and normalized $J$-unitary versions $\widetilde{M}_{\phi_{a, U}}$ in
$\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$, the smooth-point and Birkhoff--James orthogonality
predicates on complex normed spaces, and the left- or right-symmetric predicates
on $M(\mathcal{H})$.

## Main declarations

* `alpha`, `projLine`, `projOrth`, `mobiusMap`: parameters and Möbius automorphisms
  $\phi_{a, U}$ of the unit ball of a complex Hilbert space.
* `blockOp`, `normBlockOp`, `signatureOp`, `autBlockSet`: block operator representation
  $M_{\phi_{a, U}}$, normalized operator $\widetilde{M}_{\phi_{a, U}}$, signature operator
  $J = \mathrm{diag}(I_{\mathcal{H}}, -1)$, and subset $M(\mathcal{H}) \subset
  \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$.
* `blockOp_j_contraction`, `normBlockOp_j_unitary`, `one_sub_norm_mobiusMap_sq`:
  $J$-contraction and $J$-unitary identities and the hyperbolic kernel identity.
* `IsPureRotation`, `IsSmoothPoint`, `BirkhoffOrth`, `IsNormingSeq`,
  `IsLeftSymmetricInM`, `IsRightSymmetricInM`, `IsSymmetricInM`: geometric predicates.

## Source correspondence

* `Manuscript.tex` (`arXiv:2606.18736`):
  - Section 1 (Introduction): $\alpha(a)$, $P_a$, $Q_a$, $\phi_{a, U}$, $M_{\phi_{a, U}}$,
    $M(\mathcal{H})$, pure rotations, smooth points, Birkhoff--James orthogonality $\perp_B$,
    left- or right-symmetric points, $\widetilde{M}_{\phi_{a, U}}$.
  - Section 2: norming sequences, $J$-contraction identity
    $M_{\phi_{a, U}}^* J M_{\phi_{a, U}} = \alpha(a)^2 J$, and $J$-unitary identity
    $\widetilde{M}_{a, U}^* J \widetilde{M}_{a, U} = J$.
  - Section 5: `one_sub_norm_mobiusMap_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18736

open Filter Topology Metric ContinuousLinearMap
open scoped InnerProductSpace NNReal

section AlphaDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- The radial scaling factor $\alpha(a) = \sqrt{1 - \|a\|^2}$ for $a \in H$. -/
noncomputable def alpha (a : H) : ℝ :=
  Real.sqrt (1 - ‖a‖ ^ 2)

/-- Definitional unfolding of `alpha`. -/
theorem alpha_def (a : H) : alpha a = Real.sqrt (1 - ‖a‖ ^ 2) := by rfl

@[simp]
theorem alpha_zero : alpha (0 : H) = 1 := by
  simp [alpha_def]

@[simp]
theorem alpha_neg (a : H) : alpha (-a) = alpha a := by
  simp [alpha_def]

theorem alpha_nonneg (a : H) : 0 ≤ alpha a :=
  Real.sqrt_nonneg _

theorem alpha_pos {a : H} (ha : a ∈ ball (0 : H) 1) : 0 < alpha a := by
  rw [mem_ball_zero_iff] at ha
  rw [alpha_def, Real.sqrt_pos]
  nlinarith [norm_nonneg a]

theorem alpha_ne_zero {a : H} (ha : a ∈ ball (0 : H) 1) : alpha a ≠ 0 :=
  (alpha_pos ha).ne'

theorem alpha_sq {a : H} (ha : a ∈ ball (0 : H) 1) : alpha a ^ 2 = 1 - ‖a‖ ^ 2 := by
  rw [mem_ball_zero_iff] at ha
  rw [alpha_def, Real.sq_sqrt]
  nlinarith [norm_nonneg a]

end AlphaDefs

section HilbertProjDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Orthogonal projection $P_a$ onto $\mathbb{C} a$. -/
noncomputable def projLine (a : H) : H →L[ℂ] H :=
  (ℂ ∙ a).starProjection

/-- Orthogonal projection $Q_a$ onto $(\mathbb{C} a)^\perp$. -/
noncomputable def projOrth (a : H) : H →L[ℂ] H :=
  (ℂ ∙ a)ᗮ.starProjection

theorem projLine_def (a : H) : projLine a = (ℂ ∙ a).starProjection := by rfl

theorem projOrth_def (a : H) : projOrth a = (ℂ ∙ a)ᗮ.starProjection := by rfl

@[simp]
theorem projLine_zero : projLine (0 : H) = 0 := by
  simp [projLine_def]

@[simp]
theorem projOrth_zero : projOrth (0 : H) = 1 := by
  ext x
  simp [projOrth_def, Submodule.starProjection_eq_self_iff]

theorem projLine_add_projOrth (a x : H) : projLine a x + projOrth a x = x :=
  Submodule.starProjection_add_starProjection_orthogonal x

theorem projOrth_apply (a x : H) : projOrth a x = x - projLine a x :=
  Submodule.starProjection_orthogonal_val x

@[simp]
theorem projLine_self (a : H) : projLine a a = a :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self a)

@[simp]
theorem projOrth_self (a : H) : projOrth a a = 0 := by
  simp [projOrth_apply]

theorem projLine_apply (a x : H) : projLine a x = (⟪a, x⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
  rw [projLine_def, Submodule.starProjection_singleton]
  simp

theorem projLine_apply_of_inner_eq_zero {a x : H} (hx : ⟪a, x⟫_ℂ = 0) : projLine a x = 0 := by
  simp [projLine_apply, hx]

theorem projOrth_apply_of_inner_eq_zero {a x : H} (hx : ⟪a, x⟫_ℂ = 0) : projOrth a x = x := by
  simp [projOrth_apply, projLine_apply_of_inner_eq_zero hx]

theorem inner_projLine_left (a x y : H) : ⟪projLine a x, y⟫_ℂ = ⟪x, projLine a y⟫_ℂ :=
  (ℂ ∙ a).starProjection_isSymmetric x y

theorem inner_projOrth_left (a x y : H) : ⟪projOrth a x, y⟫_ℂ = ⟪x, projOrth a y⟫_ℂ :=
  (ℂ ∙ a)ᗮ.starProjection_isSymmetric x y

theorem projLine_adjoint [CompleteSpace H] (a : H) : (projLine a).adjoint = projLine a := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (inner_projLine_left a x y).symm

theorem projOrth_adjoint [CompleteSpace H] (a : H) : (projOrth a).adjoint = projOrth a := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (inner_projOrth_left a x y).symm

theorem inner_self_projOrth (a x : H) : ⟪a, projOrth a x⟫_ℂ = 0 := by
  rw [← inner_projOrth_left, projOrth_self, inner_zero_left]

theorem inner_projOrth_self (a x : H) : ⟪projOrth a x, a⟫_ℂ = 0 := by
  rw [inner_projOrth_left, projOrth_self, inner_zero_right]

theorem norm_sq_projLine_add_projOrth (a x : H) :
    ‖projLine a x‖ ^ 2 + ‖projOrth a x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : ⟪projLine a x, projOrth a x⟫_ℂ = 0 := by
    rw [projLine_apply, inner_smul_left, inner_self_projOrth, mul_zero]
  have hsum := norm_add_sq (𝕜 := ℂ) (projLine a x) (projOrth a x)
  rw [projLine_add_projOrth, horth] at hsum
  simp at hsum
  linarith

theorem one_sub_inner_ne_zero {a z : H} (ha : a ∈ ball (0 : H) 1) (hz : ‖z‖ ≤ 1) :
    1 - ⟪a, z⟫_ℂ ≠ 0 := by
  rw [mem_ball_zero_iff] at ha
  intro h
  have heq : ⟪a, z⟫_ℂ = 1 := sub_eq_zero.mp h |>.symm
  have hnorm : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  rw [heq, norm_one] at hnorm
  nlinarith [norm_nonneg a, norm_nonneg z]

end HilbertProjDefs

section HilbertBallDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Möbius automorphism
$\phi_{a, U}(z) = U \frac{(P_a + \alpha(a) Q_a)z - a}{1 - \langle z, a \rangle}$
of the unit ball of `H` (using Mathlib's conjugate-linear-first inner product `⟪a, z⟫`). -/
noncomputable def mobiusMap (a : H) (U : unitary (H →L[ℂ] H)) (z : H) : H :=
  (1 - ⟪a, z⟫_ℂ)⁻¹ • ((U : H →L[ℂ] H) (projLine a z + alpha a • projOrth a z - a))

theorem mobiusMap_def (a : H) (U : unitary (H →L[ℂ] H)) (z : H) :
    mobiusMap a U z =
      (1 - ⟪a, z⟫_ℂ)⁻¹ • ((U : H →L[ℂ] H) (projLine a z + alpha a • projOrth a z - a)) := by rfl

@[simp]
theorem mobiusMap_zero_left (U : unitary (H →L[ℂ] H)) (z : H) :
    mobiusMap (0 : H) U z = (U : H →L[ℂ] H) z := by
  simp [mobiusMap_def]

theorem mobiusMap_zero_right (a : H) (U : unitary (H →L[ℂ] H)) :
    mobiusMap a U 0 = -((U : H →L[ℂ] H) a) := by
  simp [mobiusMap_def]

theorem mobiusMap_self (a : H) (U : unitary (H →L[ℂ] H)) :
    mobiusMap a U a = 0 := by
  simp [mobiusMap_def]

theorem mobiusMap_unitary_left (a : H) (U : unitary (H →L[ℂ] H)) (z : H) :
    mobiusMap a U z = (U : H →L[ℂ] H) (mobiusMap a 1 z) := by
  simp [mobiusMap_def, map_smul]

theorem mobiusMap_neg_div_norm {a : H} (ha0 : a ≠ 0) :
    mobiusMap a 1 (-((‖a‖ : ℂ)⁻¹) • a) = -((‖a‖ : ℂ)⁻¹) • a := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  have hnaC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna
  have h1 : 1 - ⟪a, -((‖a‖ : ℂ)⁻¹) • a⟫_ℂ = 1 + (‖a‖ : ℂ) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    field_simp
    ring
  have h1ne : (1 : ℂ) + ‖a‖ ≠ 0 := by
    exact_mod_cast (by linarith [norm_nonneg a] : (1 : ℝ) + ‖a‖ ≠ 0)
  rw [mobiusMap_def, h1]
  simp only [OneMemClass.coe_one, one_apply_eq_self, map_smul, projLine_self, projOrth_self,
    smul_zero, add_zero]
  have hsub : -((‖a‖ : ℂ)⁻¹) • a - a = (-((‖a‖ : ℂ)⁻¹ + 1)) • a := by module
  rw [hsub, smul_smul]
  congr 1
  field_simp

theorem unitary_norm_apply (U : unitary (H →L[ℂ] H)) (x : H) :
    ‖(U : H →L[ℂ] H) x‖ = ‖x‖ := by
  have hU : (U : H →L[ℂ] H).adjoint.comp (U : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := by
    ext y
    have hmul : star (U : H →L[ℂ] H) * (U : H →L[ℂ] H) = 1 :=
      Unitary.coe_star_mul_self U
    exact DFunLike.congr_fun hmul y
  have hsq : RCLike.ofReal (K := ℂ) (‖(U : H →L[ℂ] H) x‖ ^ 2) =
      RCLike.ofReal (K := ℂ) (‖x‖ ^ 2) := by
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      ← ContinuousLinearMap.adjoint_inner_left]
    have hx := DFunLike.congr_fun hU x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx
    rw [hx]
  have hsqR : ‖(U : H →L[ℂ] H) x‖ ^ 2 = ‖x‖ ^ 2 := Complex.ofReal_injective hsq
  nlinarith [norm_nonneg ((U : H →L[ℂ] H) x), norm_nonneg x]

theorem unitary_inner_apply (U : unitary (H →L[ℂ] H)) (x y : H) :
    ⟪(U : H →L[ℂ] H) x, (U : H →L[ℂ] H) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have hmul : star (U : H →L[ℂ] H) * (U : H →L[ℂ] H) = 1 :=
    Unitary.coe_star_mul_self U
  have hx := DFunLike.congr_fun hmul x
  exact congrArg (fun z ↦ ⟪z, y⟫_ℂ) hx

theorem unitary_star_apply_apply (U : unitary (H →L[ℂ] H)) (x : H) :
    (star U : unitary (H →L[ℂ] H)).1 ((U : H →L[ℂ] H) x) = x := by
  have hmul : (star (U : H →L[ℂ] H)) * (U : H →L[ℂ] H) = 1 :=
    Unitary.coe_star_mul_self U
  exact DFunLike.congr_fun hmul x

theorem unitary_apply_star_apply (U : unitary (H →L[ℂ] H)) (x : H) :
    (U : H →L[ℂ] H) ((star U : unitary (H →L[ℂ] H)).1 x) = x := by
  have hmul : (U : H →L[ℂ] H) * (star (U : H →L[ℂ] H)) = 1 :=
    Unitary.coe_mul_star_self U
  exact DFunLike.congr_fun hmul x

theorem unitary_projLine (W : unitary (H →L[ℂ] H)) (a x : H) :
    projLine ((W : H →L[ℂ] H) a) ((W : H →L[ℂ] H) x) = (W : H →L[ℂ] H) (projLine a x) := by
  rw [projLine_apply, projLine_apply, unitary_inner_apply, unitary_norm_apply, map_smul]

theorem unitary_projOrth (W : unitary (H →L[ℂ] H)) (a x : H) :
    projOrth ((W : H →L[ℂ] H) a) ((W : H →L[ℂ] H) x) = (W : H →L[ℂ] H) (projOrth a x) := by
  rw [projOrth_apply, projOrth_apply, unitary_projLine, map_sub]

theorem mobiusMap_unitary_conj (W : unitary (H →L[ℂ] H)) (a : H)
    (U : unitary (H →L[ℂ] H)) (z : H) :
    mobiusMap ((W : H →L[ℂ] H) a) (W * U * star W) ((W : H →L[ℂ] H) z) =
      (W : H →L[ℂ] H) (mobiusMap a U z) := by
  rw [mobiusMap_def, mobiusMap_def, unitary_inner_apply, unitary_projLine, unitary_projOrth,
    alpha_def, unitary_norm_apply, ← alpha_def]
  conv_lhs =>
    arg 2
    rw [← ContinuousLinearMap.map_smul_of_tower, ← map_add, ← map_sub]
  simp only [Submonoid.coe_mul, mul_apply_eq_comp, unitary_star_apply_apply]
  rw [← map_smul]

/-- The block operator matrix $M_{\phi_{a, U}} \in \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$
associated to $\phi_{a, U} \in \mathrm{Aut}(B)$. -/
noncomputable def blockOp (a : H) (U : unitary (H →L[ℂ] H)) :
    WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
  ContinuousLinearMap.blockOp
    ((U : H →L[ℂ] H).comp (projLine a + alpha a • projOrth a))
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-((U : H →L[ℂ] H) a)))
    (-(InnerProductSpace.toDual ℂ H a))
    (ContinuousLinearMap.id ℂ ℂ)

@[simp]
theorem blockOp_apply (a : H) (U : unitary (H →L[ℂ] H)) (v : WithLp 2 (H × ℂ)) :
    blockOp a U v = WithLp.toLp 2
      ((U : H →L[ℂ] H) (projLine a v.fst + alpha a • projOrth a v.fst) - v.snd • (U : H →L[ℂ] H) a,
       - ⟪a, v.fst⟫_ℂ + v.snd) := by
  simp only [blockOp, ContinuousLinearMap.blockOp_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_neg, ← sub_eq_add_neg, neg_apply,
    InnerProductSpace.toDual_apply_apply, id_apply]

theorem blockOp_zero_left (U : unitary (H →L[ℂ] H)) :
    blockOp (0 : H) U = (U : H →L[ℂ] H).withLpProdMap 2 (ContinuousLinearMap.id ℂ ℂ) := by
  ext v
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_ <;> simp [blockOp_apply, ContinuousLinearMap.withLpProdMap_apply]

theorem blockOp_unitary_left (a : H) (U : unitary (H →L[ℂ] H)) :
    blockOp a U = (blockOp 0 U).comp (blockOp a 1) := by
  ext v
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp [blockOp_apply, map_sub]
  · simp [blockOp_apply]

theorem blockOp_unitary_conj (W : unitary (H →L[ℂ] H)) (a : H) (U : unitary (H →L[ℂ] H)) :
    blockOp ((W : H →L[ℂ] H) a) (W * U * star W) =
      (blockOp 0 W).comp ((blockOp a U).comp (blockOp 0 (star W))) := by
  have hαW : alpha ((W : H →L[ℂ] H) a) = alpha a := by
    simp [alpha_def, unitary_norm_apply]
  ext v
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [blockOp_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      projLine_zero, zero_apply, projOrth_zero, one_apply_eq_self, alpha_zero, one_smul,
      zero_add, map_zero, smul_zero, sub_zero, Submonoid.coe_mul, mul_apply_eq_comp, hαW]
    conv_lhs => rw [← unitary_apply_star_apply W v.fst]
    rw [unitary_projLine, unitary_projOrth]
    simp only [map_add, ContinuousLinearMap.map_smul_of_tower, map_sub, unitary_star_apply_apply,
      inner_zero_left, neg_zero, zero_add]
  · simp only [blockOp_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      projLine_zero, zero_apply, projOrth_zero, one_apply_eq_self, alpha_zero, one_smul,
      zero_add, map_zero, smul_zero, sub_zero, inner_zero_left, neg_zero]
    congr 2
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      Unitary.coe_star, star_star]

theorem blockOp_adjoint_one (a : H) :
    (blockOp a (1 : unitary (H →L[ℂ] H))).adjoint = blockOp a 1 := by
  ext u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [WithLp.prod_inner_apply, blockOp_apply, OneMemClass.coe_one,
    one_apply_eq_self, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.inner_apply, inner_projLine_left, map_add, map_neg]
  have hadj : starRingEnd ℂ ⟪a, u.fst⟫_ℂ = ⟪u.fst, a⟫_ℂ := inner_conj_symm _ _
  have horth : ⟪u.ofLp.1, alpha a • projOrth a v.fst⟫_ℂ =
      ⟪alpha a • projOrth a u.fst, v.ofLp.1⟫_ℂ := by
    rw [← algebraMap_smul ℂ (alpha a), ← algebraMap_smul ℂ (alpha a),
      inner_smul_right, inner_smul_left, Complex.coe_algebraMap, Complex.conj_ofReal,
      inner_projOrth_left]
    rfl
  rw [hadj, horth]
  dsimp only [WithLp.fst, WithLp.snd]
  ring

theorem blockOp_zero_unitary (U : unitary (H →L[ℂ] H)) :
    blockOp (0 : H) U ∈ unitary (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) := by
  rw [Unitary.mem_iff]
  have hstar : star (blockOp (0 : H) U) = blockOp (0 : H) (star U) := by
    ext u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    simp only [WithLp.prod_inner_apply, blockOp_apply, projLine_zero, zero_apply,
      projOrth_zero, one_apply_eq_self, alpha_zero, one_smul, zero_add,
      inner_zero_left, neg_zero, map_zero, smul_zero, sub_zero]
    rw [← ContinuousLinearMap.adjoint_inner_left (A := (U : H →L[ℂ] H))]
    rfl
  rw [hstar]
  constructor
  · ext v
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp only [mul_apply_eq_comp, blockOp_apply, projLine_zero, zero_apply, projOrth_zero,
        one_apply_eq_self, alpha_zero, one_smul, zero_add, map_zero, smul_zero, sub_zero,
        WithLp.toLp_fst]
      exact unitary_star_apply_apply U v.fst
    · simp [mul_apply_eq_comp, blockOp_apply]
  · ext v
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp only [mul_apply_eq_comp, blockOp_apply, projLine_zero, zero_apply, projOrth_zero,
        one_apply_eq_self, alpha_zero, one_smul, zero_add, map_zero, smul_zero, sub_zero,
        WithLp.toLp_fst]
      exact unitary_apply_star_apply U v.fst
    · simp [mul_apply_eq_comp, blockOp_apply]

theorem blockOp_zero_norm_apply (U : unitary (H →L[ℂ] H)) (v : WithLp 2 (H × ℂ)) :
    ‖blockOp (0 : H) U v‖ = ‖v‖ := by
  have heq : blockOp (0 : H) U v = WithLp.toLp 2 ((U : H →L[ℂ] H) v.fst, v.snd) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;> simp [blockOp_apply]
  have hsq1 := WithLp.prod_norm_sq_eq_of_L2 (blockOp (0 : H) U v)
  have hsq2 := WithLp.prod_norm_sq_eq_of_L2 v
  rw [heq] at hsq1
  have hn : ‖WithLp.toLp 2 ((U : H →L[ℂ] H) v.fst, v.snd)‖ ^ 2 =
      ‖(U : H →L[ℂ] H) v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 := hsq1
  rw [unitary_norm_apply, ← heq] at hn
  have hsq_eq : ‖blockOp (0 : H) U v‖ ^ 2 = ‖v‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (blockOp (0 : H) U v), norm_nonneg v]

theorem blockOp_apply_unit_vec_self {a : H} (ha0 : a ≠ 0)
    (U : unitary (H →L[ℂ] H)) :
    blockOp a U (WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • a, (-1 : ℂ))) =
      -((1 + ‖a‖ : ℂ)) • WithLp.toLp 2 (mobiusMap a U (-((‖a‖ : ℂ)⁻¹) • a), (1 : ℂ)) := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  have hnaC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna
  rw [mobiusMap_unitary_left, mobiusMap_neg_div_norm ha0]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_neg, WithLp.ofLp_smul,
      Prod.fst_neg, Prod.smul_fst, map_smul, projLine_self, projOrth_self, smul_zero,
      add_zero, neg_smul, sub_neg_eq_add, one_smul, map_neg, smul_neg, neg_neg]
    have hcoeff : ((‖a‖ : ℂ)⁻¹ + 1) = (1 + (‖a‖ : ℂ)) * (‖a‖ : ℂ)⁻¹ := by
      field_simp
    have hvec : ((‖a‖ : ℂ)⁻¹) • (U : H →L[ℂ] H) a + (U : H →L[ℂ] H) a =
        ((‖a‖ : ℂ)⁻¹ + 1) • (U : H →L[ℂ] H) a := by module
    rw [hvec, hcoeff, mul_smul]
  · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_smul,
      Prod.smul_snd, inner_smul_right, inner_self_eq_norm_sq_to_K, smul_eq_mul,
      RCLike.ofReal_eq_complex_ofReal]
    field_simp
    ring

theorem blockOp_apply_unit_vec_other {a b : H} (ha0 : a ≠ 0) (hb : b ∈ ball (0 : H) 1)
    (V : unitary (H →L[ℂ] H)) :
    blockOp b V (WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • a, (-1 : ℂ))) =
      -(1 + ⟪b, ((‖a‖ : ℂ)⁻¹) • a⟫_ℂ) •
        WithLp.toLp 2 (mobiusMap b V (-((‖a‖ : ℂ)⁻¹) • a), (1 : ℂ)) := by
  have hdenom : 1 - ⟪b, -((‖a‖ : ℂ)⁻¹) • a⟫_ℂ = 1 + ⟪b, ((‖a‖ : ℂ)⁻¹) • a⟫_ℂ := by
    rw [inner_smul_right, inner_smul_right, neg_mul, sub_neg_eq_add]
  have hden_ne : 1 + ⟪b, ((‖a‖ : ℂ)⁻¹) • a⟫_ℂ ≠ 0 := by
    rw [← hdenom]
    refine one_sub_inner_ne_zero hb ?_
    rw [norm_smul, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg a), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
  rw [mobiusMap_def, hdenom]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_smul,
      Prod.smul_fst]
    have hneg1 : (-(1 + ⟪b, ((‖a‖ : ℂ)⁻¹) • a⟫_ℂ)) * (1 + ⟪b, ((‖a‖ : ℂ)⁻¹) • a⟫_ℂ)⁻¹ = -1 := by
      rw [neg_mul, mul_inv_cancel₀ hden_ne]
    rw [smul_smul, hneg1, neg_one_smul, sub_neg_eq_add, ← map_add, neg_one_smul, ← map_neg]
    congr 1
    rw [← algebraMap_smul ℂ (alpha b), ← algebraMap_smul ℂ (alpha b)]
    simp only [neg_smul, map_neg, smul_neg]
    module
  · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_smul,
      Prod.smul_snd, smul_eq_mul]
    ring

/-- The normalized block matrix $\widetilde{M}_{\phi_{a, U}} = \frac{1}{\alpha(a)} M_{\phi_{a, U}}$.
-/
noncomputable def normBlockOp (a : H) (U : unitary (H →L[ℂ] H)) :
    WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
  ((alpha a)⁻¹ : ℂ) • blockOp a U

theorem normBlockOp_def (a : H) (U : unitary (H →L[ℂ] H)) :
    normBlockOp a U = ((alpha a)⁻¹ : ℂ) • blockOp a U := by rfl

@[simp]
theorem normBlockOp_apply (a : H) (U : unitary (H →L[ℂ] H)) (v : WithLp 2 (H × ℂ)) :
    normBlockOp a U v = ((alpha a)⁻¹ : ℂ) • blockOp a U v := by rfl

end HilbertBallDefs

section SignatureOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- The signature operator $J = \mathrm{diag}(I_{\mathcal{H}}, -1)$ on
$\mathcal{H} \oplus \mathbb{C}$. -/
noncomputable def signatureOp :
    WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
  (ContinuousLinearMap.id ℂ H).withLpProdMap 2 (-ContinuousLinearMap.id ℂ ℂ)

@[simp]
theorem signatureOp_apply (v : WithLp 2 (H × ℂ)) :
    signatureOp H v = WithLp.toLp 2 (v.fst, -v.snd) := by
  simp [signatureOp, ContinuousLinearMap.withLpProdMap_apply]

theorem signatureOp_adjoint [CompleteSpace H] : (signatureOp H).adjoint = signatureOp H := by
  ext u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [WithLp.prod_inner_apply, signatureOp_apply, inner_neg_left, inner_neg_right]
  rfl

theorem signatureOp_comp_self :
    (signatureOp H).comp (signatureOp H) = ContinuousLinearMap.id ℂ _ := by
  ext v
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_ <;> simp

theorem inner_signatureOp_apply (v : WithLp 2 (H × ℂ)) :
    ⟪signatureOp H v, v⟫_ℂ = (‖v.fst‖ ^ 2 : ℂ) - (‖v.snd‖ ^ 2 : ℂ) := by
  simp only [WithLp.prod_inner_apply, signatureOp_apply, inner_neg_left]
  change ⟪v.fst, v.fst⟫_ℂ + -⟪v.snd, v.snd⟫_ℂ = (‖v.fst‖ ^ 2 : ℂ) - (‖v.snd‖ ^ 2 : ℂ)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp [sub_eq_add_neg]

end SignatureOp

section HilbertBallBlockProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The $J$-contraction identity $M_{\phi_{a, U}}^* J M_{\phi_{a, U}} = \alpha(a)^2 J$. -/
theorem blockOp_j_contraction {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    (blockOp a U).adjoint.comp ((signatureOp H).comp (blockOp a U)) =
      ((alpha a ^ 2 : ℝ) : ℂ) • signatureOp H := by
  ext u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, smul_apply]
  have h1 : ⟪signatureOp H (blockOp a U u), blockOp a U v⟫_ℂ =
      ⟪(U : H →L[ℂ] H) (projLine a u.fst + alpha a • projOrth a u.fst) -
          u.snd • (U : H →L[ℂ] H) a,
       (U : H →L[ℂ] H) (projLine a v.fst + alpha a • projOrth a v.fst) -
          v.snd • (U : H →L[ℂ] H) a⟫_ℂ -
      ⟪- ⟪a, u.fst⟫_ℂ + u.snd, - ⟪a, v.fst⟫_ℂ + v.snd⟫_ℂ := by
    simp only [WithLp.prod_inner_apply, signatureOp_apply, blockOp_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, inner_neg_left]
    ring
  rw [h1]
  have hpo1 : ⟪projLine a u.fst, projOrth a v.fst⟫_ℂ = 0 := by
    rw [projLine_apply, inner_smul_left, inner_self_projOrth, mul_zero]
  have hpo2 : ⟪projOrth a u.fst, projLine a v.fst⟫_ℂ = 0 := by
    rw [projLine_apply, inner_smul_right, inner_projOrth_self, mul_zero]
  have hpo3 : ⟪projOrth a u.fst, a⟫_ℂ = 0 := inner_projOrth_self a u.fst
  have hpo4 : ⟪a, projOrth a v.fst⟫_ℂ = 0 := inner_self_projOrth a v.fst
  have hpl1 : ⟪projLine a u.fst, a⟫_ℂ = ⟪u.fst, a⟫_ℂ := by
    rw [inner_projLine_left, projLine_self]
  have hpl2 : ⟪a, projLine a v.fst⟫_ℂ = ⟪a, v.fst⟫_ℂ := by
    rw [← inner_projLine_left, projLine_self]
  have hplpl : ⟪projLine a u.fst, projLine a v.fst⟫_ℂ + ⟪projOrth a u.fst, projOrth a v.fst⟫_ℂ =
      ⟪u.fst, v.fst⟫_ℂ := by
    calc
      ⟪projLine a u.fst, projLine a v.fst⟫_ℂ + ⟪projOrth a u.fst, projOrth a v.fst⟫_ℂ
        = (⟪projLine a u.fst, projLine a v.fst⟫_ℂ + ⟪projLine a u.fst, projOrth a v.fst⟫_ℂ) +
            (⟪projOrth a u.fst, projLine a v.fst⟫_ℂ + ⟪projOrth a u.fst, projOrth a v.fst⟫_ℂ) := by
          rw [hpo1, hpo2]; ring
      _ = ⟪projLine a u.fst + projOrth a u.fst, projLine a v.fst + projOrth a v.fst⟫_ℂ := by
          rw [inner_add_left, inner_add_right, inner_add_right]
      _ = ⟪u.fst, v.fst⟫_ℂ := by rw [projLine_add_projOrth, projLine_add_projOrth]
  have hasq : ((alpha a ^ 2 : ℝ) : ℂ) = 1 - ⟪a, a⟫_ℂ := by
    rw [alpha_sq ha, inner_self_eq_norm_sq_to_K]
    simp
  rw [← algebraMap_smul ℂ (alpha a) (projOrth a u.fst),
    ← algebraMap_smul ℂ (alpha a) (projOrth a v.fst)]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, unitary_inner_apply, Complex.coe_algebraMap,
    Complex.conj_ofReal, hpl1, hpl2]
  rw [hpo1, hpo2, hpo3, hpo4]
  have hconj_u : starRingEnd ℂ ⟪a, u.fst⟫_ℂ = ⟪u.fst, a⟫_ℂ := inner_conj_symm _ _
  simp only [RCLike.inner_apply, map_neg, zero_add]
  rw [hconj_u]
  have hpo_sq : ((alpha a : ℂ) * ((alpha a : ℂ) * ⟪projOrth a u.fst, projOrth a v.fst⟫_ℂ)) =
      (1 - ⟪a, a⟫_ℂ) * (⟪u.fst, v.fst⟫_ℂ - ⟪projLine a u.fst, projLine a v.fst⟫_ℂ) := by
    have hmul : (alpha a : ℂ) * (alpha a : ℂ) = ((alpha a ^ 2 : ℝ) : ℂ) := by push_cast; ring
    calc
      (alpha a : ℂ) * ((alpha a : ℂ) * ⟪projOrth a u.fst, projOrth a v.fst⟫_ℂ)
        = ((alpha a : ℂ) * (alpha a : ℂ)) * ⟪projOrth a u.fst, projOrth a v.fst⟫_ℂ := by ring
      _ = (1 - ⟪a, a⟫_ℂ) * (⟪u.fst, v.fst⟫_ℂ - ⟪projLine a u.fst, projLine a v.fst⟫_ℂ) := by
        rw [hmul, hasq, ← hplpl]; ring
  rw [hpo_sq]
  have hrhs : ((alpha a ^ 2 : ℝ) : ℂ) * ⟪signatureOp H u, v⟫_ℂ =
      (1 - ⟪a, a⟫_ℂ) * (⟪u.fst, v.fst⟫_ℂ - starRingEnd ℂ u.snd * v.snd) := by
    simp only [WithLp.prod_inner_apply, signatureOp_apply, RCLike.inner_apply, map_neg, hasq]
    dsimp only [WithLp.fst, WithLp.snd]
    ring
  rw [hrhs]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [projLine_zero, zero_apply, inner_zero_left, inner_zero_right]
    dsimp only [WithLp.fst, WithLp.snd]
    ring
  · have hna : (‖a‖ : ℂ) ^ 2 ≠ 0 := by
      have : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
      exact_mod_cast this
    have hna1 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
    have hpl_prod : ⟪a, a⟫_ℂ * ⟪projLine a u.fst, projLine a v.fst⟫_ℂ =
        ⟪u.fst, a⟫_ℂ * ⟪a, v.fst⟫_ℂ := by
      rw [projLine_apply, projLine_apply, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal]
      push_cast
      have hstar_div : starRingEnd ℂ (⟪a, u.fst⟫_ℂ / (‖a‖ : ℂ) ^ 2) =
          ⟪u.fst, a⟫_ℂ / (‖a‖ : ℂ) ^ 2 := by
        rw [map_div₀, inner_conj_symm, map_pow, Complex.conj_ofReal]
      rw [hstar_div]
      field_simp
    dsimp only [WithLp.fst, WithLp.snd] at *
    linear_combination hpl_prod

/-- The $J$-unitary identity $\widetilde{M}_{\phi_{a, U}}^* J \widetilde{M}_{\phi_{a, U}} = J$. -/
theorem normBlockOp_j_unitary {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    (normBlockOp a U).adjoint.comp ((signatureOp H).comp (normBlockOp a U)) = signatureOp H := by
  have ha_ne : (alpha a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alpha_ne_zero ha)
  rw [normBlockOp_def]
  ext u
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  have h1 : (((alpha a)⁻¹ : ℂ) • blockOp a U).adjoint =
      ((alpha a)⁻¹ : ℂ) • (blockOp a U).adjoint := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [h1, smul_apply, smul_smul]
  have hstep := DFunLike.congr_fun (blockOp_j_contraction ha U) u
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at hstep
  rw [hstep, smul_smul]
  have hinv : ((alpha a : ℂ)⁻¹ * (alpha a : ℂ)⁻¹) * ((alpha a ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
  rw [hinv, one_smul]

/-- Hyperbolic kernel identity:
$1 - \|\phi_{a, I}(b)\|^2 = \frac{(1 - \|a\|^2)(1 - \|b\|^2)}{|1 - \langle b, a \rangle|^2}$
for $a, b \in B$. -/
theorem one_sub_norm_mobiusMap_sq {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1) :
    1 - ‖mobiusMap a 1 b‖ ^ 2 = ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) / ‖1 - ⟪a, b⟫_ℂ‖ ^ 2 := by
  let v : WithLp 2 (H × ℂ) := WithLp.toLp 2 (b, (1 : ℂ))
  have hJ := DFunLike.congr_fun (normBlockOp_j_unitary ha 1) v
  simp only [ContinuousLinearMap.comp_apply] at hJ
  have hinner : ⟪(normBlockOp a 1).adjoint (signatureOp H (normBlockOp a 1 v)), v⟫_ℂ =
      ⟪signatureOp H v, v⟫_ℂ := by rw [hJ]
  rw [ContinuousLinearMap.adjoint_inner_left, inner_signatureOp_apply] at hinner
  have hne : 1 - ⟪a, b⟫_ℂ ≠ 0 := one_sub_inner_ne_zero ha (le_of_lt (mem_ball_zero_iff.mp hb))
  have hmv : normBlockOp a 1 v =
      (((alpha a)⁻¹ : ℂ) * (1 - ⟪a, b⟫_ℂ)) • WithLp.toLp 2 (mobiusMap a 1 b, (1 : ℂ)) := by
    rw [normBlockOp_apply, mobiusMap_def]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp only [blockOp_apply, v, WithLp.toLp_fst, WithLp.toLp_snd, OneMemClass.coe_one,
        one_apply_eq_self, one_smul, WithLp.ofLp_smul, Prod.smul_fst, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    · simp only [blockOp_apply, v, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_smul,
        Prod.smul_snd, smul_eq_mul]
      ring
  have hmv_fst : (normBlockOp a 1 v).fst =
      (((alpha a)⁻¹ : ℂ) * (1 - ⟪a, b⟫_ℂ)) • mobiusMap a 1 b := by
    rw [hmv]; rfl
  have hmv_snd : (normBlockOp a 1 v).snd =
      ((alpha a)⁻¹ : ℂ) * (1 - ⟪a, b⟫_ℂ) := by
    rw [hmv]; simp
  rw [hmv_fst, hmv_snd, norm_smul] at hinner
  simp only [v, inner_signatureOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, norm_one]
    at hinner
  have hinnerR : (‖((alpha a)⁻¹ : ℂ) * (1 - ⟪a, b⟫_ℂ)‖ * ‖mobiusMap a 1 b‖) ^ 2 -
      ‖((alpha a)⁻¹ : ℂ) * (1 - ⟪a, b⟫_ℂ)‖ ^ 2 = ‖b‖ ^ 2 - 1 := by
    exact Complex.ofReal_injective (by push_cast at hinner ⊢; linear_combination hinner)
  have ha_sq := alpha_sq ha
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by rw [← ha_sq]; exact sq_pos_of_pos (alpha_pos ha)
  have hden_ne : ‖1 - ⟪a, b⟫_ℂ‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hprod : ‖((alpha a)⁻¹ : ℂ) * (1 - ⟪a, b⟫_ℂ)‖ ^ 2 * (‖mobiusMap a 1 b‖ ^ 2 - 1) =
      ‖b‖ ^ 2 - 1 := by
    linarith [mul_pow ‖((alpha a)⁻¹ : ℂ) * (1 - ⟪a, b⟫_ℂ)‖ ‖mobiusMap a 1 b‖ 2]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (alpha_nonneg a),
    mul_pow, inv_pow, ha_sq] at hprod
  field_simp at hprod ⊢
  linarith

theorem mobiusMap_mem_ball {a b : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H))
    (hb : b ∈ ball (0 : H) 1) :
    mobiusMap a U b ∈ ball (0 : H) 1 := by
  have ha' := ha
  rw [mem_ball_zero_iff, mobiusMap_unitary_left, unitary_norm_apply]
  have hid := one_sub_norm_mobiusMap_sq ha hb
  rw [mem_ball_zero_iff] at ha hb
  have hpos : 0 < ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) / ‖1 - ⟪a, b⟫_ℂ‖ ^ 2 := by
    refine div_pos (mul_pos ?_ ?_)
      (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_inner_ne_zero ha' (le_of_lt hb))))
    · nlinarith [norm_nonneg a]
    · nlinarith [norm_nonneg b]
  have hlt1 : ‖mobiusMap a 1 b‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (mobiusMap a 1 b)]

theorem mobiusMap_norm_eq_one {a z : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H))
    (hz : ‖z‖ = 1) :
    ‖mobiusMap a U z‖ = 1 := by
  rw [mobiusMap_unitary_left, unitary_norm_apply, mobiusMap_def, norm_smul, norm_inv]
  simp only [OneMemClass.coe_one, one_apply_eq_self]
  have hden : ‖1 - ⟪a, z⟫_ℂ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_inner_ne_zero ha (le_of_eq hz))
  rw [inv_mul_eq_one₀ hden]
  have hsq : ‖projLine a z + alpha a • projOrth a z - a‖ ^ 2 = ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 := by
    have h1 : ‖projLine a z + alpha a • projOrth a z - a‖ ^ 2 =
        ‖projLine a z - a‖ ^ 2 + alpha a ^ 2 * ‖projOrth a z‖ ^ 2 := by
      have horth : ⟪projLine a z - a, alpha a • projOrth a z⟫_ℂ = 0 := by
        rw [← algebraMap_smul ℂ (alpha a) (projOrth a z), inner_smul_right, inner_sub_left,
          inner_self_projOrth, sub_zero, projLine_apply, inner_smul_left, inner_self_projOrth,
          mul_zero, mul_zero]
      have h := norm_add_sq (𝕜 := ℂ) (projLine a z - a) (alpha a • projOrth a z)
      rw [horth, norm_smul, Real.norm_of_nonneg (alpha_nonneg a)] at h
      simp only [map_zero, mul_zero, add_zero] at h
      calc
        ‖projLine a z + alpha a • projOrth a z - a‖ ^ 2
          = ‖projLine a z - a + alpha a • projOrth a z‖ ^ 2 := by abel_nf
        _ = ‖projLine a z - a‖ ^ 2 + (alpha a * ‖projOrth a z‖) ^ 2 := h
        _ = ‖projLine a z - a‖ ^ 2 + alpha a ^ 2 * ‖projOrth a z‖ ^ 2 := by ring
    have h2 : ‖projLine a z - a‖ ^ 2 = ‖projLine a z‖ ^ 2 - 2 * (⟪a, z⟫_ℂ).re + ‖a‖ ^ 2 := by
      have h := norm_sub_sq (𝕜 := ℂ) (projLine a z) a
      have hin : ⟪projLine a z, a⟫_ℂ = ⟪z, a⟫_ℂ := by
        rw [inner_projLine_left, projLine_self]
      rw [hin, inner_re_symm] at h
      exact h
    have h3 : ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 = 1 - 2 * (⟪a, z⟫_ℂ).re + ‖⟪a, z⟫_ℂ‖ ^ 2 := by
      have h := norm_sub_sq (𝕜 := ℂ) (1 : ℂ) ⟪a, z⟫_ℂ
      simp only [norm_one, one_pow, RCLike.inner_apply, map_one, mul_one,
        RCLike.re_to_complex] at h
      exact h
    have h4 : ‖a‖ ^ 2 * ‖projLine a z‖ ^ 2 = ‖⟪a, z⟫_ℂ‖ ^ 2 := by
      by_cases ha0 : a = 0
      · subst ha0; simp
      · rw [projLine_apply, norm_smul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
        have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
        field_simp
    have h5 := norm_sq_projLine_add_projOrth a z
    rw [hz, one_pow] at h5
    rw [h1, h2, h3, alpha_sq ha]
    nlinarith
  nlinarith [norm_nonneg (projLine a z + alpha a • projOrth a z - a), norm_nonneg (1 - ⟪a, z⟫_ℂ)]

theorem mobiusMap_inv_left {a z : H} (ha : a ∈ ball (0 : H) 1) (hz : ‖z‖ ≤ 1) :
    mobiusMap (-a) 1 (mobiusMap a 1 z) = z := by
  have hden1 : 1 - ⟪a, z⟫_ℂ ≠ 0 := one_sub_inner_ne_zero ha hz
  have hspan : ℂ ∙ (-a) = ℂ ∙ a := by
    ext x
    simp only [Submodule.mem_span_singleton]
    constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨-c, by simp⟩
  have hpl_neg : projLine (-a) = projLine a := by simp [projLine_def, hspan]
  have hpo_neg : projOrth (-a) = projOrth a := by simp [projOrth_def, hspan]
  have hα : alpha (-a) = alpha a := alpha_neg a
  let w := projLine a z + alpha a • projOrth a z - a
  have hmw : mobiusMap a 1 z = (1 - ⟪a, z⟫_ℂ)⁻¹ • w := by
    simp [mobiusMap_def, w]
  have hinner_w : ⟪a, w⟫_ℂ = ⟪a, z⟫_ℂ - ‖a‖ ^ 2 := by
    dsimp only [w]
    rw [← algebraMap_smul ℂ (alpha a) (projOrth a z)]
    simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_self_projOrth,
      mul_zero, add_zero, ← inner_projLine_left, projLine_self, inner_self_eq_norm_sq_to_K]
    rfl
  have hden2 : 1 - ⟪-a, mobiusMap a 1 z⟫_ℂ =
      (1 - ⟪a, z⟫_ℂ)⁻¹ * (1 - ‖a‖ ^ 2) := by
    rw [hmw, inner_neg_left, inner_smul_right, hinner_w]
    field_simp
    ring
  have hden2_ne : 1 - ⟪-a, mobiusMap a 1 z⟫_ℂ ≠ 0 := by
    rw [hden2]
    refine mul_ne_zero (inv_ne_zero hden1) ?_
    have : (1 : ℝ) - ‖a‖ ^ 2 ≠ 0 := by
      rw [← alpha_sq ha]; exact pow_ne_zero 2 (alpha_ne_zero ha)
    exact_mod_cast this
  rw [mobiusMap_def, hpl_neg, hpo_neg, hα, hmw]
  simp only [OneMemClass.coe_one, one_apply_eq_self, map_smul]
  have hnum : (1 - ⟪a, z⟫_ℂ)⁻¹ • projLine a w + alpha a • ((1 - ⟪a, z⟫_ℂ)⁻¹ • projOrth a w) - -a =
      (1 - ⟪a, z⟫_ℂ)⁻¹ • ((projLine a w + alpha a • projOrth a w) + (1 - ⟪a, z⟫_ℂ) • a) := by
    rw [smul_add, smul_add, smul_comm (alpha a) (1 - ⟪a, z⟫_ℂ)⁻¹, ← mul_smul,
      inv_mul_cancel₀ hden1, one_smul, sub_neg_eq_add]
  rw [hnum, smul_smul, ← hmw, hden2, mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel₀ hden1, mul_one]
  have hpl_w : projLine a w = projLine a z - a := by
    dsimp only [w]
    rw [← algebraMap_smul ℂ (alpha a) (projOrth a z)]
    simp only [map_sub, map_add, map_smul, projLine_self]
    have hpl_id : projLine a (projLine a z) = projLine a z :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)
    have hpl_orth : projLine a (projOrth a z) = 0 :=
      projLine_apply_of_inner_eq_zero (inner_self_projOrth a z)
    rw [hpl_id, hpl_orth, smul_zero, add_zero]
  have hpo_w : projOrth a w = alpha a • projOrth a z := by
    dsimp only [w]
    rw [← algebraMap_smul ℂ (alpha a) (projOrth a z)]
    simp only [map_sub, map_add, map_smul, projOrth_self, sub_zero]
    have h1 : projOrth a (projLine a z) = 0 := by
      rw [projOrth_apply, projLine_apply, map_smul, projLine_self, sub_self]
    have h2 : projOrth a (projOrth a z) = projOrth a z := by
      rw [projOrth_apply, projLine_apply_of_inner_eq_zero (inner_self_projOrth a z), sub_zero]
    rw [h1, h2, zero_add]
  rw [hpl_w, hpo_w, smul_smul]
  have hpo_term : (alpha a * alpha a) • projOrth a z = (1 - ⟪a, a⟫_ℂ) • projOrth a z := by
    rw [← algebraMap_smul ℂ (alpha a * alpha a), ← sq, alpha_sq ha,
      inner_self_eq_norm_sq_to_K]
    simp
  rw [hpo_term]
  have hpl_eq : ⟪a, z⟫_ℂ • a = ((‖a‖ ^ 2 : ℝ) : ℂ) • projLine a z := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [projLine_apply, smul_smul]
      have hna : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
        exact_mod_cast this
      rw [mul_div_cancel₀ _ hna]
  have hcomb : projLine a z - a + (1 - ⟪a, a⟫_ℂ) • projOrth a z + (1 - ⟪a, z⟫_ℂ) • a =
      (1 - ⟪a, a⟫_ℂ) • z := by
    have hscalar : (1 : ℂ) - ⟪a, a⟫_ℂ = 1 - (‖a‖ : ℂ) ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    have hpl_eq' : ⟪a, z⟫_ℂ • a = ((‖a‖ : ℂ) ^ 2) • projLine a z := by
      rw [hpl_eq, Complex.ofReal_pow]
    rw [sub_smul (1 : ℂ) ⟪a, z⟫_ℂ a, one_smul, hpl_eq', hscalar]
    conv_rhs => rw [← projLine_add_projOrth a z]
    rw [smul_add, sub_smul (1 : ℂ) ((‖a‖ : ℂ) ^ 2) (projLine a z), one_smul]
    abel
  rw [hcomb, smul_smul]
  have hinv_a : (1 - (‖a‖ : ℂ) ^ 2)⁻¹ * (1 - ⟪a, a⟫_ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    refine inv_mul_cancel₀ ?_
    have : (1 : ℝ) - ‖a‖ ^ 2 ≠ 0 := by
      rw [← alpha_sq ha]; exact pow_ne_zero 2 (alpha_ne_zero ha)
    exact_mod_cast this
  rw [hinv_a, one_smul]

theorem mobiusMap_inv_right {a z : H} (ha : a ∈ ball (0 : H) 1) (hz : ‖z‖ ≤ 1) :
    mobiusMap a 1 (mobiusMap (-a) 1 z) = z := by
  have hneg : -a ∈ ball (0 : H) 1 := by simpa using ha
  simpa using mobiusMap_inv_left hneg hz

theorem mobiusMap_eq_zero_iff {a z : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H))
    (hz : ‖z‖ ≤ 1) :
    mobiusMap a U z = 0 ↔ z = a := by
  constructor
  · intro h
    rw [mobiusMap_unitary_left] at h
    have h1 : mobiusMap a 1 z = 0 := by
      have := congrArg (star U : unitary (H →L[ℂ] H)).1 h
      rw [unitary_star_apply_apply, map_zero] at this
      exact this
    have h2 := congrArg (mobiusMap (-a) 1) h1
    rw [mobiusMap_inv_left ha hz, mobiusMap_zero_right, OneMemClass.coe_one,
      one_apply_eq_self, neg_neg] at h2
    exact h2
  · rintro rfl
    exact mobiusMap_self z U

theorem blockOp_injective :
    Function.Injective (fun p : ball (0 : H) 1 × unitary (H →L[ℂ] H) ↦ blockOp p.1.1 p.2) := by
  rintro ⟨⟨a, ha⟩, U⟩ ⟨⟨b, hb⟩, V⟩ h
  have h0 := DFunLike.congr_fun h (WithLp.toLp 2 (0, (1 : ℂ)))
  have hfst0 : -((U : H →L[ℂ] H) a) = -((V : H →L[ℂ] H) b) := by
    simpa [blockOp_apply] using congrArg WithLp.fst h0
  have hnorm_ab : ‖a‖ = ‖b‖ := by
    have h1 := congrArg norm hfst0
    simpa [norm_neg, unitary_norm_apply] using h1
  have halpha_ab : alpha a = alpha b := by simp [alpha_def, hnorm_ab]
  have hx : ∀ x : H, -⟪a, x⟫_ℂ = -⟪b, x⟫_ℂ := fun x ↦ by
    have hx0 := DFunLike.congr_fun h (WithLp.toLp 2 (x, (0 : ℂ)))
    simpa [blockOp_apply] using congrArg WithLp.snd hx0
  have hab : a = b := by
    apply ext_inner_right ℂ
    intro x
    exact neg_inj.mp (hx x)
  subst hab
  have hUV : U = V := by
    apply Subtype.ext
    ext x
    have h1 : (U : H →L[ℂ] H) (projLine a x) = (V : H →L[ℂ] H) (projLine a x) := by
      have hp := congrArg WithLp.fst (DFunLike.congr_fun h (WithLp.toLp 2 (projLine a x, (0 : ℂ))))
      have hpl : projLine a (projLine a x) = projLine a x :=
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)
      have hpo : projOrth a (projLine a x) = 0 := by
        rw [projOrth_apply, hpl, sub_self]
      simpa [blockOp_apply, hpl, hpo] using hp
    have h2 : (U : H →L[ℂ] H) (projOrth a x) = (V : H →L[ℂ] H) (projOrth a x) := by
      have hp := congrArg WithLp.fst (DFunLike.congr_fun h (WithLp.toLp 2 (projOrth a x, (0 : ℂ))))
      have hpl : projLine a (projOrth a x) = 0 :=
        projLine_apply_of_inner_eq_zero (inner_self_projOrth a x)
      have hpo : projOrth a (projOrth a x) = projOrth a x := by
        rw [projOrth_apply, hpl, sub_zero]
      simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, hpl, hpo, zero_add, zero_smul,
        sub_zero] at hp
      rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
        ← algebraMap_smul ℂ (alpha a), ← algebraMap_smul ℂ (alpha a)] at hp
      have hα_ne : (alpha a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alpha_ne_zero ha)
      exact smul_right_injective H hα_ne hp
    rw [← projLine_add_projOrth a x, map_add, map_add, h1, h2]
  exact Prod.ext (Subtype.ext rfl) hUV

theorem normBlockOp_injective :
    Function.Injective (fun p : ball (0 : H) 1 × unitary (H →L[ℂ] H) ↦ normBlockOp p.1.1 p.2) := by
  rintro ⟨⟨a, ha⟩, U⟩ ⟨⟨b, hb⟩, V⟩ h
  have h1 : ∀ x : H, -((alpha a)⁻¹ : ℂ) * ⟪a, x⟫_ℂ = -((alpha b)⁻¹ : ℂ) * ⟪b, x⟫_ℂ := fun x ↦ by
    have hx := congrArg WithLp.snd (DFunLike.congr_fun h (WithLp.toLp 2 (x, (0 : ℂ))))
    simpa [normBlockOp_apply, blockOp_apply] using hx
  have hvec : ((alpha a)⁻¹ : ℂ) • a = ((alpha b)⁻¹ : ℂ) • b := by
    apply ext_inner_right ℂ
    intro x
    rw [inner_smul_left, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      map_inv₀, Complex.conj_ofReal]
    have := h1 x
    linear_combination -this
  have hnorm_sq : ‖a‖ ^ 2 / (1 - ‖a‖ ^ 2) = ‖b‖ ^ 2 / (1 - ‖b‖ ^ 2) := by
    have hn := congrArg (fun v : H ↦ ‖v‖ ^ 2) hvec
    simp only [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (alpha_nonneg _), mul_pow, inv_pow, alpha_sq ha, alpha_sq hb] at hn
    linarith [div_eq_mul_inv (‖a‖ ^ 2) (1 - ‖a‖ ^ 2), div_eq_mul_inv (‖b‖ ^ 2) (1 - ‖b‖ ^ 2)]
  have ha1 : 1 - ‖a‖ ^ 2 ≠ 0 := by rw [← alpha_sq ha]; exact pow_ne_zero 2 (alpha_ne_zero ha)
  have hb1 : 1 - ‖b‖ ^ 2 ≠ 0 := by rw [← alpha_sq hb]; exact pow_ne_zero 2 (alpha_ne_zero hb)
  have hna_nb : ‖a‖ = ‖b‖ := by
    field_simp at hnorm_sq
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hα_eq : alpha a = alpha b := by simp [alpha_def, hna_nb]
  dsimp only at h
  rw [normBlockOp_def, normBlockOp_def, hα_eq] at h
  have hblock : blockOp a U = blockOp b V :=
    smul_right_injective _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (alpha_ne_zero hb))) h
  exact blockOp_injective hblock

theorem mobiusMap_inv_unitary_left {b z : H} (hb : b ∈ ball (0 : H) 1)
    (V : unitary (H →L[ℂ] H)) (hz : ‖z‖ ≤ 1) :
    mobiusMap (-b) 1 ((star V : unitary (H →L[ℂ] H)).1 (mobiusMap b V z)) = z := by
  rw [mobiusMap_unitary_left (-b), mobiusMap_unitary_left b, unitary_star_apply_apply,
    mobiusMap_inv_left hb hz]
  simp

theorem mobiusMap_inv_unitary_right {b z : H} (hb : b ∈ ball (0 : H) 1)
    (V : unitary (H →L[ℂ] H)) (hz : ‖z‖ ≤ 1) :
    mobiusMap b V (mobiusMap (-b) 1 ((star V : unitary (H →L[ℂ] H)).1 z)) = z := by
  rw [mobiusMap_unitary_left, mobiusMap_inv_right hb]
  · exact unitary_apply_star_apply V z
  · rw [unitary_norm_apply]
    exact hz

theorem mobiusMap_inv_conj_left {b z : H} (hb : b ∈ ball (0 : H) 1)
    (V : unitary (H →L[ℂ] H)) (hz : ‖z‖ ≤ 1) :
    mobiusMap (-((V : H →L[ℂ] H) b)) (star V) (mobiusMap b V z) = z := by
  have hV : V * star V = 1 := Subtype.ext (Unitary.coe_mul_star_self V)
  rw [mobiusMap_unitary_left (-((V : H →L[ℂ] H) b)) (star V),
    mobiusMap_unitary_left b V z, ← map_neg (V : H →L[ℂ] H) b]
  have hconj := mobiusMap_unitary_conj V (-b) 1 (mobiusMap b 1 z)
  rw [mul_one, hV] at hconj
  rw [hconj, mobiusMap_inv_left hb hz, unitary_star_apply_apply]

theorem mobiusMap_inv_conj_right {b z : H} (hb : b ∈ ball (0 : H) 1)
    (V : unitary (H →L[ℂ] H)) (hz : ‖z‖ ≤ 1) :
    mobiusMap b V (mobiusMap (-((V : H →L[ℂ] H) b)) (star V) z) = z := by
  have hV : V * star V = 1 := Subtype.ext (Unitary.coe_mul_star_self V)
  have hz' : z = (V : H →L[ℂ] H) ((star V : unitary (H →L[ℂ] H)).1 z) :=
    (unitary_apply_star_apply V z).symm
  rw [hz', mobiusMap_unitary_left (-((V : H →L[ℂ] H) b)) (star V),
    ← map_neg (V : H →L[ℂ] H) b]
  have hconj := mobiusMap_unitary_conj V (-b) 1 ((star V : unitary (H →L[ℂ] H)).1 z)
  rw [mul_one, hV] at hconj
  rw [hconj, unitary_star_apply_apply, mobiusMap_unitary_left b V, mobiusMap_inv_right hb]
  rw [unitary_norm_apply]
  exact hz

theorem blockOp_eq_iff {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1)
    (U V : unitary (H →L[ℂ] H)) :
    blockOp a U = blockOp b V ↔ a = b ∧ U = V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp : ((⟨a, ha⟩, U) : ball (0 : H) 1 × unitary (H →L[ℂ] H)) = (⟨b, hb⟩, V) :=
      blockOp_injective h
    exact ⟨congrArg (fun p : ball (0 : H) 1 × unitary (H →L[ℂ] H) ↦ p.1.1) hp,
      congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem normBlockOp_eq_iff {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1)
    (U V : unitary (H →L[ℂ] H)) :
    normBlockOp a U = normBlockOp b V ↔ a = b ∧ U = V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp : ((⟨a, ha⟩, U) : ball (0 : H) 1 × unitary (H →L[ℂ] H)) = (⟨b, hb⟩, V) :=
      normBlockOp_injective h
    exact ⟨congrArg (fun p : ball (0 : H) 1 × unitary (H →L[ℂ] H) ↦ p.1.1) hp,
      congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable (H) in
/-- The subset $M(\mathcal{H}) \subset \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ of block
operator matrices representing automorphisms of the unit ball $B \subset \mathcal{H}$. -/
def autBlockSet :
    Set (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) :=
  {M | ∃ a ∈ ball (0 : H) 1, ∃ U : unitary (H →L[ℂ] H), M = blockOp a U}

@[simp]
theorem mem_autBlockSet_iff {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} :
    M ∈ autBlockSet H ↔
      ∃ a ∈ ball (0 : H) 1, ∃ U : unitary (H →L[ℂ] H), M = blockOp a U :=
  Iff.rfl

theorem blockOp_mem_autBlockSet {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    blockOp a U ∈ autBlockSet H :=
  ⟨a, ha, U, rfl⟩

/-- An operator $M \in \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ represents a pure rotation
$\phi_{0, U}$ when $M = M_{\phi_{0, U}} = \mathrm{diag}(U, 1)$ for some unitary $U$. -/
def IsPureRotation (M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) : Prop :=
  ∃ U : unitary (H →L[ℂ] H), M = blockOp 0 U

@[simp]
theorem isPureRotation_iff {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} :
    IsPureRotation M ↔ ∃ U : unitary (H →L[ℂ] H), M = blockOp 0 U :=
  Iff.rfl

theorem isPureRotation_blockOp_iff {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    IsPureRotation (blockOp a U) ↔ a = 0 := by
  constructor
  · rintro ⟨V, hV⟩
    have h : (⟨a, ha⟩, U) =
        ((⟨0, mem_ball_self zero_lt_one⟩, V) : ball (0 : H) 1 × unitary (H →L[ℂ] H)) :=
      blockOp_injective hV
    exact congrArg (fun p : ball (0 : H) 1 × unitary (H →L[ℂ] H) ↦ p.1.1) h
  · rintro rfl
    exact ⟨U, rfl⟩

/-- A nonzero point $x$ in a complex normed space $X$ is a smooth point if the norm on $X$ is
Gâteaux differentiable at $x$. -/
def IsSmoothPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) : Prop :=
  x ≠ 0 ∧ GateauxDifferentiableAt ℝ (fun y : X ↦ ‖y‖) x

@[simp]
theorem isSmoothPoint_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) :
    IsSmoothPoint x ↔ x ≠ 0 ∧ GateauxDifferentiableAt ℝ (fun y : X ↦ ‖y‖) x :=
  Iff.rfl

/-- Birkhoff--James orthogonality $x \perp_B y$ in a complex normed space $X$:
$\|x + \lambda y\| \geq \|x\|$ for all scalars $\lambda \in \mathbb{C}$. -/
def BirkhoffOrth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x y : X) : Prop :=
  NormedSpace.IsBirkhoffOrthogonal ℂ x y

@[simp]
theorem birkhoffOrth_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x y : X) :
    BirkhoffOrth x y ↔ ∀ c : ℂ, ‖x‖ ≤ ‖x + c • y‖ :=
  NormedSpace.isBirkhoffOrthogonal_def

theorem birkhoffOrth_iff_isBirkhoffOrthogonal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (x y : X) :
    BirkhoffOrth x y ↔ NormedSpace.IsBirkhoffOrthogonal ℂ x y :=
  Iff.rfl

/-- A sequence of unit vectors $(x_n)$ is a norming sequence for $A \in \mathcal{B}(X, Y)$ if
$\|x_n\| = 1$ for all $n$ and $\lim_{n \to \infty} \|A x_n\| = \|A\|$. -/
def IsNormingSeq {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] (A : X →L[ℂ] Y) (x : ℕ → X) : Prop :=
  (∀ n, ‖x n‖ = 1) ∧ Tendsto (fun n ↦ ‖A (x n)‖) atTop (𝓝 ‖A‖)

@[simp]
theorem isNormingSeq_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] (A : X →L[ℂ] Y) (x : ℕ → X) :
    IsNormingSeq A x ↔ (∀ n, ‖x n‖ = 1) ∧ Tendsto (fun n ↦ ‖A (x n)‖) atTop (𝓝 ‖A‖) :=
  Iff.rfl

/-- $M \in M(\mathcal{H})$ is left-symmetric in $M(\mathcal{H})$ if
$M \perp_B N \implies N \perp_B M$ for all $N \in M(\mathcal{H})$. -/
def IsLeftSymmetricInM (M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) : Prop :=
  M ∈ autBlockSet H ∧ ∀ N ∈ autBlockSet H, BirkhoffOrth M N → BirkhoffOrth N M

@[simp]
theorem isLeftSymmetricInM_iff {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} :
    IsLeftSymmetricInM M ↔
      M ∈ autBlockSet H ∧ ∀ N ∈ autBlockSet H, BirkhoffOrth M N → BirkhoffOrth N M :=
  Iff.rfl

/-- $M \in M(\mathcal{H})$ is right-symmetric in $M(\mathcal{H})$ if
$N \perp_B M \implies M \perp_B N$ for all $N \in M(\mathcal{H})$. -/
def IsRightSymmetricInM (M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) : Prop :=
  M ∈ autBlockSet H ∧ ∀ N ∈ autBlockSet H, BirkhoffOrth N M → BirkhoffOrth M N

@[simp]
theorem isRightSymmetricInM_iff {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} :
    IsRightSymmetricInM M ↔
      M ∈ autBlockSet H ∧ ∀ N ∈ autBlockSet H, BirkhoffOrth N M → BirkhoffOrth M N :=
  Iff.rfl

/-- $M \in M(\mathcal{H})$ is symmetric in $M(\mathcal{H})$ if it is both left- and
right-symmetric. -/
def IsSymmetricInM (M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) : Prop :=
  IsLeftSymmetricInM M ∧ IsRightSymmetricInM M

@[simp]
theorem isSymmetricInM_iff {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} :
    IsSymmetricInM M ↔ IsLeftSymmetricInM M ∧ IsRightSymmetricInM M :=
  Iff.rfl

end HilbertBallBlockProps

end Papers.arxiv_2606_18736
