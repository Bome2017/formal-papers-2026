module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Topological
   shadowing for linear operators", arXiv:2608.12862 (v1), https://arxiv.org/abs/2608.12862v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hyperbolic.Splitting
public import PaperLib.Dynamics.LinearDynamics.TopologicalShadowing
public import Mathlib.Analysis.Normed.Operator.Basic

import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mather-Adapted Spaces and Hyperbolic Operators with Topological Shadowing

This module develops the Mather-adapted normed space `MatherAdaptedSpace` associated with a
discrete exponential dichotomy (`Dynamics.HasDiscreteDichotomyWith`) and proves the spectral
dichotomy for hyperbolic continuous linear automorphisms on complex Banach spaces with the
topological shadowing property (Lemma 7 of Y. Yang and C. A. Morales, *"Topological shadowing for
linear operators"*, `arXiv:2608.12862v1`):

1. **Mather-adapted normed space (`MatherAdaptedSpace`, `matherAdaptedLinearEquiv`,
   `isLipeomorphism_matherAdaptedEquiv`, `matherAdaptedLiftCLE`)**:
   equips the vector space underlying `hDich : HasDiscreteDichotomyWith T P C lam` with Mather's
   adapted norm, proves that the identity linear isomorphism is a Lipeomorphism, and lifts `T` to
   a continuous linear automorphism `matherAdaptedLiftCLE hDich`.
2. **Hyperbolic operators with topological shadowing
   (`spectrum_subset_ball_or_compl_closedBall_of_isHyperbolicCLM`)**:
   if `L : X ≃L[ℂ] X` on a complex Banach space is hyperbolic (`Dynamics.IsHyperbolicCLM L`) and
   has the topological shadowing property, then `spectrum ℂ (L : X →L[ℂ] X)` lies either inside
   `Metric.ball 0 1` or inside `(Metric.closedBall 0 1)ᶜ`.

## Main declarations

- `Papers.arxiv_2608_12862.MatherAdaptedSpace`: normed space equipped with Mather's adapted norm
  for a discrete dichotomy `HasDiscreteDichotomyWith T P C lam`.
- `Papers.arxiv_2608_12862.matherAdaptedLinearEquiv`,
  `Papers.arxiv_2608_12862.isLipeomorphism_matherAdaptedEquiv`,
  `Papers.arxiv_2608_12862.matherAdaptedLiftCLE`: linear equivalence, Lipeomorphism property, and
  lifted continuous linear automorphism on `MatherAdaptedSpace`.
- `Papers.arxiv_2608_12862.spectrum_subset_ball_or_compl_closedBall_of_isHyperbolicCLM`:
  spectral dichotomy for hyperbolic operators with topological shadowing.

## Source correspondence

Corresponds to Section 2, Lemma 7 (`\label{sim}`, lines 405–517) of
`topological_shadowing_for_linear_operators_arxiv1.tex`
(`arXiv:2608.12862v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12862

open Complex Dynamics Filter Function Metric Set TauCeti.Contour Topology
open scoped NNReal Real Topology

/-! ### 1. Mather-adapted normed space -/

section MatherAdaptedSpace

private lemma cle_one_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (x : X) : (1 : X ≃L[𝕜] X) x = x :=
  rfl

private lemma cle_mul_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L₁ L₂ : X ≃L[𝕜] X) (x : X) : (L₁ * L₂) x = L₁ (L₂ x) :=
  rfl

private lemma cle_pow_toCLM {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℕ) :
    ((L ^ n : X ≃L[𝕜] X) : X →L[𝕜] X) = (L : X →L[𝕜] X) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    ext x
    change L ((L ^ k) x) = ((L : X →L[𝕜] X) * ((L : X →L[𝕜] X) ^ k)) x
    rw [mul_apply_eq_comp, ← ih]
    rfl

private lemma cle_zpow_symm_natCast {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℕ) :
    (L ^ (- (n : ℤ))) = (L.symm ^ n) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  rfl

private lemma coe_toEquiv_zpow_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℤ) (x : X) :
    (L.toEquiv ^ n) x = (L ^ n) x := by
  let φ : (X ≃L[𝕜] X) →* (X ≃ X) :=
    { toFun := fun Q ↦ Q.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact DFunLike.congr_fun (map_zpow φ L n).symm x

/-- Copy of `E` equipped with Mather's adapted norm associated with a discrete dichotomy
`hDich : HasDiscreteDichotomyWith T P C lam`. -/
@[ext]
structure MatherAdaptedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) where
  /-- Underlying vector in `E`. -/
  val : E

/-- Zero element of `MatherAdaptedSpace`. -/
@[instance_reducible]
instance instZeroMatherAdaptedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) : Zero (MatherAdaptedSpace hDich) :=
  ⟨⟨0⟩⟩

/-- Addition on `MatherAdaptedSpace`. -/
@[instance_reducible]
instance instAddMatherAdaptedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) : Add (MatherAdaptedSpace hDich) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `MatherAdaptedSpace`. -/
@[instance_reducible]
instance instNegMatherAdaptedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) : Neg (MatherAdaptedSpace hDich) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `MatherAdaptedSpace`. -/
@[instance_reducible]
instance instSubMatherAdaptedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) : Sub (MatherAdaptedSpace hDich) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication by `ℝ` on `MatherAdaptedSpace`. -/
@[instance_reducible]
instance instSMulRealMatherAdaptedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) : SMul ℝ (MatherAdaptedSpace hDich) :=
  ⟨fun c v ↦ ⟨c • v.val⟩⟩

@[simp]
private theorem matherAdaptedSpace_zero_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} :
    (0 : MatherAdaptedSpace hDich).val = 0 := by
  rfl

@[simp]
private theorem matherAdaptedSpace_add_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} (u v : MatherAdaptedSpace hDich) :
    (u + v).val = u.val + v.val := by
  rfl

@[simp]
private theorem matherAdaptedSpace_neg_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} (v : MatherAdaptedSpace hDich) :
    (-v).val = -v.val := by
  rfl

@[simp]
private theorem matherAdaptedSpace_sub_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} (u v : MatherAdaptedSpace hDich) :
    (u - v).val = u.val - v.val := by
  rfl

@[simp]
private theorem matherAdaptedSpace_smul_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} (c : ℝ) (v : MatherAdaptedSpace hDich) :
    (c • v).val = c • v.val := by
  rfl

/-- Additive commutative group structure on `MatherAdaptedSpace`. -/
@[instance_reducible]
instance instAddCommGroupMatherAdaptedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) : AddCommGroup (MatherAdaptedSpace hDich) where
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zero_add x := MatherAdaptedSpace.ext (by simp)
  add_zero x := MatherAdaptedSpace.ext (by simp)
  nsmul_zero x := MatherAdaptedSpace.ext (by
    change (0 : ℕ) • x.val = 0
    exact zero_nsmul x.val)
  nsmul_succ n x := MatherAdaptedSpace.ext (by
    change (n + 1) • x.val = n • x.val + x.val
    exact succ_nsmul x.val n)
  zsmul_zero' x := MatherAdaptedSpace.ext (by
    change (0 : ℤ) • x.val = 0
    exact zero_zsmul x.val)
  zsmul_succ' n x := MatherAdaptedSpace.ext <| by
    change (n.succ : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := MatherAdaptedSpace.ext <| by
    change Int.negSucc n • x.val = -((n.succ : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel x := MatherAdaptedSpace.ext (by simp)
  add_comm x y := MatherAdaptedSpace.ext (by simp [add_comm])
  add_assoc x y z := MatherAdaptedSpace.ext (by simp [add_assoc])
  sub_eq_add_neg x y := MatherAdaptedSpace.ext (by simp [sub_eq_add_neg])

/-- Normed additive commutative group structure on `MatherAdaptedSpace`. -/
@[instance_reducible]
noncomputable instance instNormedAddCommGroupMatherAdaptedSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) :
    NormedAddCommGroup (MatherAdaptedSpace hDich) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun v ↦ matherAdaptedNorm T P lam v.val
      map_zero' := by simp [matherAdaptedNorm_zero]
      add_le' := fun u v ↦ by
        simp only [matherAdaptedSpace_add_val]
        exact matherAdaptedNorm_add_le hDich le_rfl u.val v.val
      neg' := fun v ↦ by
        simp only [matherAdaptedSpace_neg_val]
        exact matherAdaptedNorm_neg T P lam v.val
      eq_zero_of_map_eq_zero' := fun v hv ↦ by
        have hle := half_norm_le_matherAdaptedNorm hDich le_rfl v.val
        rw [hv] at hle
        exact MatherAdaptedSpace.ext
          (by simpa using norm_le_zero_iff.mp (by linarith)) }

/-- Evaluation of the norm on `MatherAdaptedSpace` as `matherAdaptedNorm T P lam v.val`. -/
@[simp, grind =]
theorem matherAdaptedSpace_norm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} (v : MatherAdaptedSpace hDich) :
    ‖v‖ = matherAdaptedNorm T P lam v.val := by
  rfl

/-- Evaluation of the distance on `MatherAdaptedSpace`. -/
theorem matherAdaptedSpace_dist_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} (u v : MatherAdaptedSpace hDich) :
    dist u v = matherAdaptedNorm T P lam (u.val - v.val) := by
  rw [dist_eq_norm, matherAdaptedSpace_norm_eq, matherAdaptedSpace_sub_val]

/-- Real normed vector space structure on `MatherAdaptedSpace`. -/
@[instance_reducible]
noncomputable instance instNormedSpaceMatherAdaptedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) :
    NormedSpace ℝ (MatherAdaptedSpace hDich) where
  one_smul v := MatherAdaptedSpace.ext (by simp)
  mul_smul a b v := MatherAdaptedSpace.ext (by simp [mul_smul])
  smul_zero a := MatherAdaptedSpace.ext (by simp)
  smul_add a u v := MatherAdaptedSpace.ext (by simp [smul_add])
  add_smul a b v := MatherAdaptedSpace.ext (by simp [add_smul])
  zero_smul v := MatherAdaptedSpace.ext (by simp)
  norm_smul_le c v := by
    rw [matherAdaptedSpace_norm_eq, matherAdaptedSpace_norm_eq, matherAdaptedSpace_smul_val,
      matherAdaptedNorm_smul, Real.norm_eq_abs]

/-- Underlying linear equivalence `E ≃ₗ[ℝ] MatherAdaptedSpace hDich`. -/
def matherAdaptedLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) : E ≃ₗ[ℝ] MatherAdaptedSpace hDich where
  toFun v := ⟨v⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := MatherAdaptedSpace.ext (by simp)
  map_smul' _ _ := MatherAdaptedSpace.ext (by simp)

/-- Evaluation of `matherAdaptedLinearEquiv` on the underlying vector. -/
@[simp, grind =]
theorem matherAdaptedLinearEquiv_apply_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) (v : E) :
    (matherAdaptedLinearEquiv hDich v).val = v := by
  rfl

/-- Evaluation of `(matherAdaptedLinearEquiv hDich).symm`. -/
@[simp, grind =]
theorem matherAdaptedLinearEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) (v : MatherAdaptedSpace hDich) :
    (matherAdaptedLinearEquiv hDich).symm v = v.val := by
  rfl

/-- The identity bijection `E ≃ MatherAdaptedSpace hDich` is a Lipeomorphism. -/
theorem isLipeomorphism_matherAdaptedEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) :
    IsLipeomorphism (matherAdaptedLinearEquiv hDich).toEquiv := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hDich.one_le_const
  rw [isLipeomorphism_iff]
  refine ⟨⟨⟨C, hC_pos.le⟩, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩,
    ⟨2, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩⟩
  · rw [matherAdaptedSpace_dist_eq, dist_eq_norm, LinearEquiv.coe_toEquiv,
      matherAdaptedLinearEquiv_apply_val, matherAdaptedLinearEquiv_apply_val]
    exact matherAdaptedNorm_le_mul_norm hDich le_rfl (u - v)
  · rw [matherAdaptedSpace_dist_eq, dist_eq_norm, NNReal.coe_two, LinearEquiv.coe_symm_toEquiv,
      matherAdaptedLinearEquiv_symm_apply, matherAdaptedLinearEquiv_symm_apply]
    have hhalf := half_norm_le_matherAdaptedNorm hDich le_rfl (u.val - v.val)
    linarith

/-- Lift of `T : E ≃L[ℝ] E` to a continuous linear automorphism on `MatherAdaptedSpace hDich`. -/
noncomputable def matherAdaptedLiftCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) :
    MatherAdaptedSpace hDich ≃L[ℝ] MatherAdaptedSpace hDich where
  toFun v := ⟨T v.val⟩
  invFun v := ⟨T.symm v.val⟩
  left_inv v := MatherAdaptedSpace.ext (T.symm_apply_apply v.val)
  right_inv v := MatherAdaptedSpace.ext (T.apply_symm_apply v.val)
  map_add' u v := MatherAdaptedSpace.ext (by simp [T.map_add])
  map_smul' c v := MatherAdaptedSpace.ext (by simp [T.map_smul])
  continuous_toFun := by
    let fAdd : MatherAdaptedSpace hDich →+ MatherAdaptedSpace hDich :=
      { toFun := fun v ↦ ⟨T v.val⟩
        map_zero' := MatherAdaptedSpace.ext (by simp)
        map_add' := fun u v ↦ MatherAdaptedSpace.ext (by simp [T.map_add]) }
    refine AddMonoidHomClass.continuous_of_bound fAdd (2 * C * ‖(T : E →L[ℝ] E)‖) fun v ↦ ?_
    change ‖(⟨T v.val⟩ : MatherAdaptedSpace hDich)‖ ≤ 2 * C * ‖(T : E →L[ℝ] E)‖ * ‖v‖
    rw [matherAdaptedSpace_norm_eq, matherAdaptedSpace_norm_eq]
    have hC0 : 0 ≤ C := (lt_of_lt_of_le zero_lt_one hDich.one_le_const).le
    have hhalf : ‖v.val‖ ≤ 2 * matherAdaptedNorm T P lam v.val := by
      linarith [half_norm_le_matherAdaptedNorm hDich le_rfl v.val]
    calc matherAdaptedNorm T P lam (T v.val)
        ≤ C * ‖T v.val‖ := matherAdaptedNorm_le_mul_norm hDich le_rfl (T v.val)
      _ ≤ C * (‖(T : E →L[ℝ] E)‖ * ‖v.val‖) :=
          mul_le_mul_of_nonneg_left ((T : E →L[ℝ] E).le_opNorm v.val) hC0
      _ ≤ C * (‖(T : E →L[ℝ] E)‖ * (2 * matherAdaptedNorm T P lam v.val)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf (norm_nonneg _)) hC0
      _ = 2 * C * ‖(T : E →L[ℝ] E)‖ * matherAdaptedNorm T P lam v.val := by ring
  continuous_invFun := by
    let gAdd : MatherAdaptedSpace hDich →+ MatherAdaptedSpace hDich :=
      { toFun := fun v ↦ ⟨T.symm v.val⟩
        map_zero' := MatherAdaptedSpace.ext (by simp)
        map_add' := fun u v ↦ MatherAdaptedSpace.ext (by simp [T.symm.map_add]) }
    refine AddMonoidHomClass.continuous_of_bound gAdd
      (2 * C * ‖(T.symm : E →L[ℝ] E)‖) fun v ↦ ?_
    change ‖(⟨T.symm v.val⟩ : MatherAdaptedSpace hDich)‖ ≤ 2 * C * ‖(T.symm : E →L[ℝ] E)‖ * ‖v‖
    rw [matherAdaptedSpace_norm_eq, matherAdaptedSpace_norm_eq]
    have hC0 : 0 ≤ C := (lt_of_lt_of_le zero_lt_one hDich.one_le_const).le
    have hhalf : ‖v.val‖ ≤ 2 * matherAdaptedNorm T P lam v.val := by
      linarith [half_norm_le_matherAdaptedNorm hDich le_rfl v.val]
    calc matherAdaptedNorm T P lam (T.symm v.val)
        ≤ C * ‖T.symm v.val‖ := matherAdaptedNorm_le_mul_norm hDich le_rfl (T.symm v.val)
      _ ≤ C * (‖(T.symm : E →L[ℝ] E)‖ * ‖v.val‖) :=
          mul_le_mul_of_nonneg_left ((T.symm : E →L[ℝ] E).le_opNorm v.val) hC0
      _ ≤ C * (‖(T.symm : E →L[ℝ] E)‖ * (2 * matherAdaptedNorm T P lam v.val)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf (norm_nonneg _)) hC0
      _ = 2 * C * ‖(T.symm : E →L[ℝ] E)‖ * matherAdaptedNorm T P lam v.val := by ring

/-- Evaluation of `matherAdaptedLiftCLE` on the underlying vector. -/
@[simp, grind =]
theorem matherAdaptedLiftCLE_apply_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) (v : MatherAdaptedSpace hDich) :
    (matherAdaptedLiftCLE hDich v).val = T v.val := by
  rfl

/-- Evaluation of `(matherAdaptedLiftCLE hDich).symm` on the underlying vector. -/
@[simp, grind =]
theorem matherAdaptedLiftCLE_symm_apply_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) (v : MatherAdaptedSpace hDich) :
    ((matherAdaptedLiftCLE hDich).symm v).val = T.symm v.val := by
  rfl

/-- Conjugating `matherAdaptedLiftCLE hDich` by `matherAdaptedLinearEquiv hDich` recovers `T`. -/
theorem matherAdaptedLiftCLE_conj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam) :
    (((matherAdaptedLinearEquiv hDich).toEquiv.symm.symm.trans
        (matherAdaptedLiftCLE hDich).toEquiv).trans
      (matherAdaptedLinearEquiv hDich).toEquiv.symm) = T.toEquiv := by
  ext x
  change (matherAdaptedLinearEquiv hDich).symm
    (matherAdaptedLiftCLE hDich (matherAdaptedLinearEquiv hDich x)) = T x
  rw [matherAdaptedLinearEquiv_symm_apply, matherAdaptedLiftCLE_apply_val,
    matherAdaptedLinearEquiv_apply_val]

end MatherAdaptedSpace

/-! ### 2. Spectral dichotomy for hyperbolic operators -/

section HyperbolicObstruction

private lemma matherAdaptedNorm_add_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {ρ : ℝ} (hρ : 0 < ρ) {u w : E}
    (hu : P u = u) (hw : P w = 0) :
    matherAdaptedNorm T P ρ (u + w) =
      max (matherAdaptedNorm T P ρ u) (matherAdaptedNorm T P ρ w) := by
  have hPuw : P (u + w) = u := by rw [map_add, hu, hw, add_zero]
  have hsub_uw : (u + w) - P (u + w) = w := by rw [hPuw]; abel
  have hsub_u : u - P u = 0 := by rw [hu, sub_self]
  have hr0 : (Set.range fun _ : ℕ ↦ (0 : ℝ)) = {0} :=
    Set.ext fun x ↦ ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
  have hu_bwd : (sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T.symm ^ n) (u - P u)‖)) = 0 := by
    simp [hsub_u, hr0]
  have hw_fwd : (sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T ^ n) (P w)‖)) = 0 := by
    simp [hw, hr0]
  have hu_eq : matherAdaptedNorm T P ρ u =
      sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T ^ n) u‖) := by
    rw [matherAdaptedNorm_def, hu_bwd, hu, max_eq_left]
    exact Real.sSup_nonneg (Set.forall_mem_range.mpr fun n ↦
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) n) (norm_nonneg _))
  have hw_eq : matherAdaptedNorm T P ρ w =
      sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T.symm ^ n) w‖) := by
    have hnonneg : 0 ≤ sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T.symm ^ n) w‖) :=
      Real.sSup_nonneg (Set.forall_mem_range.mpr fun n ↦
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) n) (norm_nonneg ((T.symm ^ n) w)))
    rw [matherAdaptedNorm_def, hw_fwd, hw, sub_zero, max_eq_right hnonneg]
  rw [matherAdaptedNorm_def, hsub_uw, hPuw, hu_eq, hw_eq]

private lemma matherSpace_proj_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} (u : E) (hu : P u = u) (n : ℕ) :
    matherAdaptedNorm T P lam ((T ^ n) u) ≤ lam ^ n * matherAdaptedNorm T P lam u := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, cle_one_apply]
  | succ k ih =>
    have hPk : P ((T ^ k) u) = (T ^ k) u := by
      clear ih
      induction k with
      | zero => rw [pow_zero, cle_one_apply, hu]
      | succ j ihj =>
        rw [pow_succ', cle_mul_apply]
        have hc := DFunLike.congr_fun hDich.commute.eq ((T ^ j) u)
        simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
        rw [← hc, ihj]
    have hstep := matherAdaptedNorm_apply_proj_le hDich le_rfl ((T ^ k) u)
    rw [hPk, ← cle_mul_apply, ← pow_succ'] at hstep
    calc matherAdaptedNorm T P lam ((T ^ (k + 1)) u)
        ≤ lam * matherAdaptedNorm T P lam ((T ^ k) u) := hstep
      _ ≤ lam * (lam ^ k * matherAdaptedNorm T P lam u) :=
          mul_le_mul_of_nonneg_left ih hDich.rate_pos.le
      _ = lam ^ (k + 1) * matherAdaptedNorm T P lam u := by ring

private lemma matherSpace_ker_symm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {hDich : HasDiscreteDichotomyWith T P C lam} (w : E) (hw : P w = 0) (n : ℕ) :
    matherAdaptedNorm T P lam ((T.symm ^ n) w) ≤ lam ^ n * matherAdaptedNorm T P lam w := by
  have hsymm_norm : ∀ x : E, matherAdaptedNorm T.symm (1 - P) lam x =
      matherAdaptedNorm T P lam x := fun x ↦ by
    rw [matherAdaptedNorm_def, matherAdaptedNorm_def,
      show x - (1 - P) x = P x by rw [sub_apply, one_apply_eq_self, sub_sub_cancel],
      show (1 - P) x = x - P x by rw [sub_apply, one_apply_eq_self],
      show T.symm.symm = T from rfl]
    exact max_comm _ _
  have h1Pw : (1 - P) w = w := by
    rw [sub_apply, one_apply_eq_self, hw, sub_zero]
  simpa only [hsymm_norm] using matherSpace_proj_pow_le (hDich := hDich.symm) w h1Pw n

private lemma tendsto_const_pow_mul_half_rpow_zero {K b c : ℝ} (hb : 1 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ K ^ n * (1 / 2 : ℝ) ^ (b ^ n * c)) atTop (𝓝 0) := by
  let K₀ : ℝ := max |K| 1
  have hK₀_pos : 0 < K₀ := lt_max_of_lt_right zero_lt_one
  have hK_le : |K| ≤ K₀ := le_max_left _ _
  let r : ℝ := Real.sqrt b
  have hr_gt : 1 < r := (Real.lt_sqrt zero_le_one).mpr (by simpa using hb)
  have hr_sq : r * r = b := Real.mul_self_sqrt (zero_lt_one.trans hb).le
  let d : ℝ := r - 1
  have hd_pos : 0 < d := sub_pos.mpr hr_gt
  have hr_pow_ge : ∀ n : ℕ, (n : ℝ) * d ≤ r ^ n := fun n ↦ by
    have hbern : 1 + (n : ℝ) * d ≤ (1 + d) ^ n := one_add_mul_le_pow (by linarith) n
    have hr1 : 1 + d = r := by dsimp [d]; ring
    rw [hr1] at hbern
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.logb 2 (2 * K₀))
  have hhalf_M : K₀ * (1 / 2 : ℝ) ^ M ≤ 1 / 2 := by
    have h2M : 2 * K₀ < (2 : ℝ) ^ (M : ℝ) := by
      have h2K_pos : 0 < 2 * K₀ := by positivity
      exact (Real.logb_lt_iff_lt_rpow one_lt_two h2K_pos).mp hM
    rw [Real.rpow_natCast] at h2M
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h2M_pos zero_lt_two]
    linarith
  have htend_r : Tendsto (fun n : ℕ ↦ r ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr_gt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_r.eventually_ge_atTop ((M : ℝ) / (d * c)))
  have hbound : ∀ᶠ n : ℕ in atTop, ‖K ^ n * (1 / 2 : ℝ) ^ (b ^ n * c)‖ ≤ (1 / 2 : ℝ) ^ n := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbn_ge : ((M * n : ℕ) : ℝ) ≤ b ^ n * c := by
      have h1 : (M : ℝ) ≤ r ^ n * (d * c) := (div_le_iff₀ (mul_pos hd_pos hc)).mp (hN n hn)
      have h2 : (n : ℝ) * d ≤ r ^ n := hr_pow_ge n
      have hb_eq : b ^ n = r ^ n * r ^ n := by rw [← hr_sq, mul_pow]
      rw [Nat.cast_mul, hb_eq]
      calc (M : ℝ) * (n : ℝ)
          ≤ (r ^ n * (d * c)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
        _ = r ^ n * ((n : ℝ) * d) * c := by ring
        _ ≤ r ^ n * r ^ n * c := by gcongr
    have hrpow_le : (1 / 2 : ℝ) ^ (b ^ n * c) ≤ (1 / 2 : ℝ) ^ ((M * n : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hbn_ge
    rw [Real.rpow_natCast, pow_mul] at hrpow_le
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    calc |K| ^ n * (1 / 2 : ℝ) ^ (b ^ n * c)
        ≤ K₀ ^ n * ((1 / 2 : ℝ) ^ M) ^ n := by gcongr
      _ = (K₀ * (1 / 2 : ℝ) ^ M) ^ n := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hhalf_M n
  exact squeeze_zero_norm' hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private lemma not_hasTopologicalShadowing_of_splitDichotomy {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hDich : HasDiscreteDichotomyWith T P C lam)
    (hM_nt : ∃ u : E, u ≠ 0 ∧ P u = u) (hN_nt : ∃ w : E, w ≠ 0 ∧ P w = 0)
    (hs : HasTopologicalShadowing T.toEquiv) : False := by
  let H : E ≃ MatherAdaptedSpace hDich := (matherAdaptedLinearEquiv hDich).toEquiv
  have hH_lip : IsLipeomorphism H := isLipeomorphism_matherAdaptedEquiv hDich
  let Q : MatherAdaptedSpace hDich ≃L[ℝ] MatherAdaptedSpace hDich := matherAdaptedLiftCLE hDich
  have hQ_ts : HasTopologicalShadowing Q.toEquiv := by
    have hconj_eq : ((H.symm.trans T.toEquiv).trans H) = Q.toEquiv := by
      ext v
      change (matherAdaptedLinearEquiv hDich
        (T ((matherAdaptedLinearEquiv hDich).symm v))).val = (Q v).val
      rw [matherAdaptedLinearEquiv_apply_val, matherAdaptedLinearEquiv_symm_apply,
        matherAdaptedLiftCLE_apply_val]
    rw [← hconj_eq]
    exact hs.conj_of_isLipeomorphism hH_lip
  have hQ_zpow : ∀ (n : ℤ) (v : MatherAdaptedSpace hDich), ((Q ^ n) v).val = (T ^ n) v.val := by
    intro n v
    induction n using Int.induction_on generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [zpow_add, zpow_one, cle_mul_apply, zpow_add, zpow_one, cle_mul_apply]
      have hQv : (Q v).val = T v.val := matherAdaptedLiftCLE_apply_val hDich v
      rw [← hQv]
      exact ih (Q v)
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, cle_mul_apply, zpow_add, zpow_neg_one,
        cle_mul_apply]
      have hQinv : (Q⁻¹ v).val = T⁻¹ v.val := matherAdaptedLiftCLE_symm_apply_val hDich v
      rw [← hQinv]
      exact ih (Q⁻¹ v)
  let eps : PositiveContinuousMap (MatherAdaptedSpace hDich) :=
    { toContinuousMap :=
        { toFun := fun z ↦ (1 / 2 : ℝ) ^ ‖z‖
          continuous_toFun := continuous_const.rpow continuous_norm
            (fun _ ↦ Or.inl (by norm_num)) }
      pos' := fun z ↦ Real.rpow_pos_of_pos (by norm_num) ‖z‖ }
  obtain ⟨eps', heps'⟩ := exists_posContinuousMap_dist_lt eps
  obtain ⟨delta, hdelta⟩ := (hasTopologicalShadowing_iff.mp hQ_ts) eps'
  obtain ⟨delta', hdelta'⟩ := exists_posContinuousMap_dist_lt delta
  obtain ⟨u₀, hu₀_ne, hu₀_P⟩ := hM_nt
  obtain ⟨w₁, hw₁_ne, hw₁_P⟩ := hN_nt
  let yN : MatherAdaptedSpace hDich := ⟨w₁⟩
  have hyN_ne : yN ≠ 0 := fun h0 ↦ hw₁_ne (congrArg MatherAdaptedSpace.val h0)
  have hyN_pos : 0 < ‖yN‖ := norm_pos_iff.mpr hyN_ne
  let u₀M : MatherAdaptedSpace hDich := ⟨u₀⟩
  let scale : ℝ := delta' yN / (2 * ‖u₀M‖)
  have hu₀_M_ne : u₀M ≠ 0 := fun h0 ↦ hu₀_ne (congrArg MatherAdaptedSpace.val h0)
  have hu₀_M_pos : 0 < ‖u₀M‖ := norm_pos_iff.mpr hu₀_M_ne
  have hscale_pos : 0 < scale := div_pos (delta'.pos yN) (by positivity)
  let xM : MatherAdaptedSpace hDich := ⟨scale • u₀⟩
  have hxM_P : P xM.val = xM.val := by dsimp [xM]; rw [map_smul, hu₀_P]
  have hyN_P : P yN.val = 0 := hw₁_P
  have hxM_ne : xM ≠ 0 := by
    intro h0
    have h1 : scale • u₀ = 0 := congrArg MatherAdaptedSpace.val h0
    rcases smul_eq_zero.mp h1 with hsc | hu0
    · exact hscale_pos.ne' hsc
    · exact hu₀_ne hu0
  have hxM_pos : 0 < ‖xM‖ := norm_pos_iff.mpr hxM_ne
  have hxM_lt : ‖xM‖ < delta' yN := by
    have h1 : ‖xM‖ = scale * ‖u₀M‖ := by
      change ‖scale • u₀M‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
    rw [h1]
    dsimp [scale]
    have hne0 : ‖u₀M‖ ≠ 0 := hu₀_M_pos.ne'
    calc (delta' yN / (2 * ‖u₀M‖)) * ‖u₀M‖
        = delta' yN / 2 := by field_simp [hne0]
      _ < delta' yN := half_lt_self (delta'.pos yN)
  let z : ℤ → MatherAdaptedSpace hDich := fun n ↦
    if n < 0 then (Q ^ n) (xM + yN) else (Q ^ n) yN
  have hz_po : IsTopologicalPseudoOrbit Q.toEquiv delta z := by
    rw [isTopologicalPseudoOrbit_iff]
    intro n
    change dist (Q (z n)) (z (n + 1)) < delta (Q (z n))
    rcases lt_trichotomy (n + 1) 0 with hn1 | hn1 | hn1
    · have hn : n < 0 := by omega
      have hQzn : Q (z n) = (Q ^ (n + 1)) (xM + yN) := by
        simp only [z, hn, ite_true]
        rw [add_comm n 1, zpow_add, zpow_one, cle_mul_apply]
      have hzn1 : z (n + 1) = (Q ^ (n + 1)) (xM + yN) := by simp only [z, hn1, ite_true]
      rw [hQzn, hzn1, dist_self]
      exact delta.pos _
    · have hn : n < 0 := by omega
      have hnot : ¬ (n + 1 < 0) := by omega
      have hQzn : Q (z n) = (Q ^ (n + 1)) (xM + yN) := by
        simp only [z, hn, ite_true]
        rw [add_comm n 1, zpow_add, zpow_one, cle_mul_apply]
      have hzn1 : z (n + 1) = (Q ^ (n + 1)) yN := by simp only [z, hnot, ite_false]
      rw [hQzn, hzn1, hn1, zpow_zero, cle_one_apply, cle_one_apply, dist_comm]
      exact hdelta' yN (xM + yN) (by
        rw [dist_eq_norm, sub_add_cancel_right, norm_neg]
        exact hxM_lt)
    · have hn : ¬ (n < 0) := by omega
      have hnot : ¬ (n + 1 < 0) := by omega
      have hQzn : Q (z n) = (Q ^ (n + 1)) yN := by
        simp only [z, hn, ite_false]
        rw [add_comm n 1, zpow_add, zpow_one, cle_mul_apply]
      have hzn1 : z (n + 1) = (Q ^ (n + 1)) yN := by simp only [z, hnot, ite_false]
      rw [hQzn, hzn1, dist_self]
      exact delta.pos _
  obtain ⟨w, hw⟩ := hdelta z hz_po
  rw [topologicalShadows_iff] at hw
  have hw_eps : ∀ n : ℤ, dist ((Q ^ n) w) (z n) < eps (z n) := fun n ↦ by
    have hwn := hw n
    rw [coe_toEquiv_zpow_apply] at hwn
    exact heps' ((Q ^ n) w) (z n) hwn
  let wM : MatherAdaptedSpace hDich := ⟨P w.val⟩
  let wN : MatherAdaptedSpace hDich := ⟨w.val - P w.val⟩
  have hw_split : w = wM + wN :=
    MatherAdaptedSpace.ext (show w.val = P w.val + (w.val - P w.val) by abel)
  have hwM_P : P wM.val = wM.val := by
    dsimp [wM]
    exact DFunLike.congr_fun hDich.isIdempotentElem.eq w.val
  have hwN_P : P wN.val = 0 := by
    dsimp [wN]
    rw [map_sub]
    change P w.val - (P * P) w.val = 0
    rw [DFunLike.congr_fun hDich.isIdempotentElem.eq w.val, sub_self]
  have hQ_P : ∀ (n : ℤ) (v : MatherAdaptedSpace hDich),
      P v.val = v.val → P ((Q ^ n) v).val = ((Q ^ n) v).val := by
    intro n v hv
    rw [hQ_zpow]
    induction n using Int.induction_on generalizing v with
    | zero => rw [zpow_zero, cle_one_apply, hv]
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, cle_mul_apply]
      have hc := DFunLike.congr_fun hDich.commute.eq ((T ^ (k : ℤ)) v.val)
      simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
      change P (T ((T ^ (k : ℤ)) v.val)) = T ((T ^ (k : ℤ)) v.val)
      rw [← hc, ih v hv]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (- (k : ℤ)) (-1), zpow_add, zpow_neg_one, cle_mul_apply]
      have hc := DFunLike.congr_fun hDich.commute_symm.eq ((T ^ (- (k : ℤ))) v.val)
      simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
      change P (T.symm ((T ^ (- (k : ℤ))) v.val)) = T.symm ((T ^ (- (k : ℤ))) v.val)
      rw [← hc, ih v hv]
  have hQ_ker : ∀ (n : ℤ) (v : MatherAdaptedSpace hDich),
      P v.val = 0 → P ((Q ^ n) v).val = 0 := by
    intro n v hv
    rw [hQ_zpow]
    induction n using Int.induction_on generalizing v with
    | zero => rw [zpow_zero, cle_one_apply, hv]
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, cle_mul_apply]
      have hc := DFunLike.congr_fun hDich.commute.eq ((T ^ (k : ℤ)) v.val)
      simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
      change P (T ((T ^ (k : ℤ)) v.val)) = 0
      rw [← hc, ih v hv, map_zero]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (- (k : ℤ)) (-1), zpow_add, zpow_neg_one, cle_mul_apply]
      have hc := DFunLike.congr_fun hDich.commute_symm.eq ((T ^ (- (k : ℤ))) v.val)
      simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
      change P (T.symm ((T ^ (- (k : ℤ))) v.val)) = 0
      rw [← hc, ih v hv, map_zero]
  have hyN_growth : ∀ n : ℕ, (lam⁻¹) ^ n * ‖yN‖ ≤ ‖(Q ^ (n : ℤ)) yN‖ := by
    intro n
    have hback : (Q ^ (- (n : ℤ))) ((Q ^ (n : ℤ)) yN) = yN := by
      rw [← cle_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, cle_one_apply]
    have hker : P ((Q ^ (n : ℤ)) yN).val = 0 := hQ_ker n yN hyN_P
    have hle : matherAdaptedNorm T P lam ((T.symm ^ n) ((Q ^ (n : ℤ)) yN).val) ≤
        lam ^ n * matherAdaptedNorm T P lam ((Q ^ (n : ℤ)) yN).val :=
      matherSpace_ker_symm_pow_le (hDich := hDich) ((Q ^ (n : ℤ)) yN).val hker n
    have heq_back : (T.symm ^ n) ((Q ^ (n : ℤ)) yN).val = yN.val := by
      rw [← cle_zpow_symm_natCast, ← hQ_zpow, hback]
    rw [heq_back, ← matherAdaptedSpace_norm_eq, ← matherAdaptedSpace_norm_eq] at hle
    rw [inv_pow]
    exact (inv_mul_le_iff₀ (pow_pos hDich.rate_pos n)).mpr (by simpa [mul_comm] using hle)
  have hxM_growth : ∀ n : ℕ, (lam⁻¹) ^ n * ‖xM‖ ≤ ‖(Q ^ (- (n : ℤ))) xM‖ := by
    intro n
    have hfwd : (Q ^ (n : ℤ)) ((Q ^ (- (n : ℤ))) xM) = xM := by
      rw [← cle_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, cle_one_apply]
    have hproj : P ((Q ^ (- (n : ℤ))) xM).val = ((Q ^ (- (n : ℤ))) xM).val :=
      hQ_P (- (n : ℤ)) xM hxM_P
    have hle : matherAdaptedNorm T P lam ((T ^ n) ((Q ^ (- (n : ℤ))) xM).val) ≤
        lam ^ n * matherAdaptedNorm T P lam ((Q ^ (- (n : ℤ))) xM).val :=
      matherSpace_proj_pow_le (hDich := hDich) ((Q ^ (- (n : ℤ))) xM).val hproj n
    have heq_fwd : (T ^ n) ((Q ^ (- (n : ℤ))) xM).val = xM.val := by
      have h1 : (T ^ (n : ℤ)) ((Q ^ (- (n : ℤ))) xM).val = xM.val := by
        rw [← hQ_zpow, hfwd]
      simpa using h1
    rw [heq_fwd, ← matherAdaptedSpace_norm_eq, ← matherAdaptedSpace_norm_eq] at hle
    rw [inv_pow]
    exact (inv_mul_le_iff₀ (pow_pos hDich.rate_pos n)).mpr (by simpa [mul_comm] using hle)
  have hwN_eq : wN = yN := by
    by_contra hne
    have hdiff_ne : wN - yN ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_pos : 0 < ‖wN - yN‖ := norm_pos_iff.mpr hdiff_ne
    have hdiff_P : P (wN - yN).val = 0 := by
      change P (wN.val - yN.val) = 0
      rw [map_sub, hwN_P, hyN_P, sub_zero]
    have hdiff_growth : ∀ n : ℕ, (lam⁻¹) ^ n * ‖wN - yN‖ ≤ ‖(Q ^ (n : ℤ)) (wN - yN)‖ := by
      intro n
      have hback : (Q ^ (- (n : ℤ))) ((Q ^ (n : ℤ)) (wN - yN)) = wN - yN := by
        rw [← cle_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, cle_one_apply]
      have hker : P ((Q ^ (n : ℤ)) (wN - yN)).val = 0 := hQ_ker n (wN - yN) hdiff_P
      have hle := matherSpace_ker_symm_pow_le (hDich := hDich) ((Q ^ (n : ℤ)) (wN - yN)).val hker n
      have heq_back : (T.symm ^ n) ((Q ^ (n : ℤ)) (wN - yN)).val = (wN - yN).val := by
        rw [← cle_zpow_symm_natCast, ← hQ_zpow, hback]
      rw [heq_back, ← matherAdaptedSpace_norm_eq, ← matherAdaptedSpace_norm_eq] at hle
      rw [inv_pow]
      exact (inv_mul_le_iff₀ (pow_pos hDich.rate_pos n)).mpr (by simpa [mul_comm] using hle)
    have hbound : ∀ n : ℕ, ‖wN - yN‖ ≤ lam ^ n * (1 / 2 : ℝ) ^ ((lam⁻¹) ^ n * ‖yN‖) := by
      intro n
      have hn_not : ¬ ((n : ℤ) < 0) := by omega
      have hzn : z (n : ℤ) = (Q ^ (n : ℤ)) yN := by simp only [z, hn_not, ite_false]
      have hdist := hw_eps (n : ℤ)
      rw [hzn, dist_eq_norm, hw_split, map_add] at hdist
      have hsplit_norm : ‖(Q ^ (n : ℤ)) wM + ((Q ^ (n : ℤ)) wN - (Q ^ (n : ℤ)) yN)‖ =
          max ‖(Q ^ (n : ℤ)) wM‖ ‖(Q ^ (n : ℤ)) wN - (Q ^ (n : ℤ)) yN‖ := by
        rw [matherAdaptedSpace_norm_eq, matherAdaptedSpace_norm_eq, matherAdaptedSpace_norm_eq]
        refine matherAdaptedNorm_add_split hDich.rate_pos (hQ_P n wM hwM_P) ?_
        change P (((Q ^ (n : ℤ)) wN).val - ((Q ^ (n : ℤ)) yN).val) = 0
        rw [map_sub, hQ_ker n wN hwN_P, hQ_ker n yN hyN_P, sub_zero]
      have hadd_eq : (Q ^ (n : ℤ)) wM + (Q ^ (n : ℤ)) wN - (Q ^ (n : ℤ)) yN =
          (Q ^ (n : ℤ)) wM + ((Q ^ (n : ℤ)) wN - (Q ^ (n : ℤ)) yN) := by abel
      rw [hadd_eq, hsplit_norm] at hdist
      have h1 : (lam⁻¹) ^ n * ‖wN - yN‖ ≤ eps ((Q ^ (n : ℤ)) yN) := by
        have hsub_q : ‖(Q ^ (n : ℤ)) (wN - yN)‖ = ‖(Q ^ (n : ℤ)) wN - (Q ^ (n : ℤ)) yN‖ := by
          rw [map_sub]
        exact (hdiff_growth n).trans (hsub_q ▸ (le_max_right _ _).trans_lt hdist).le
      have h2 : eps ((Q ^ (n : ℤ)) yN) ≤ (1 / 2 : ℝ) ^ ((lam⁻¹) ^ n * ‖yN‖) := by
        dsimp [eps]
        rw [PositiveContinuousMap.coe_mk, ContinuousMap.coe_mk]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hyN_growth n)
      have h3 : (lam⁻¹) ^ n * ‖wN - yN‖ ≤ (1 / 2 : ℝ) ^ ((lam⁻¹) ^ n * ‖yN‖) := h1.trans h2
      rw [inv_pow] at h3
      exact (inv_mul_le_iff₀ (pow_pos hDich.rate_pos n)).mp (by simpa [mul_comm] using h3)
    have htend := tendsto_const_pow_mul_half_rpow_zero (K := lam)
      (one_lt_inv₀ hDich.rate_pos |>.mpr hDich.rate_lt_one) hyN_pos
    have hle0 : ‖wN - yN‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
    linarith
  have hwM_eq : wM = 0 := by
    by_contra hne
    have hwM_pos : 0 < ‖wM‖ := norm_pos_iff.mpr hne
    have hbound : ∀ n : ℕ, ‖wM‖ ≤
        ‖(Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich)‖ ^ n *
          (1 / 2 : ℝ) ^ ((lam⁻¹) ^ n * ‖yN‖) := by
      intro n
      have hn_not : ¬ ((n : ℤ) < 0) := by omega
      have hzn : z (n : ℤ) = (Q ^ (n : ℤ)) yN := by simp only [z, hn_not, ite_false]
      have hdist := hw_eps (n : ℤ)
      rw [hzn, dist_eq_norm, hw_split, hwN_eq, map_add, add_sub_cancel_right] at hdist
      have h1 : ‖wM‖ ≤
          ‖(Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich)‖ ^ n *
            ‖(Q ^ (n : ℤ)) wM‖ := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · rw [pow_zero, one_mul, Nat.cast_zero, zpow_zero, cle_one_apply]
        · have hback : (Q.symm ^ n) ((Q ^ (n : ℤ)) wM) = wM := by
            rw [← cle_zpow_symm_natCast, ← cle_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
              cle_one_apply]
          have hclm := cle_pow_toCLM Q.symm n
          have hle1 : ‖((Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich) ^ n)
              ((Q ^ (n : ℤ)) wM)‖ ≤
              ‖(Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich) ^ n‖ *
                ‖(Q ^ (n : ℤ)) wM‖ :=
            ContinuousLinearMap.le_opNorm _ _
          have hle2 : ‖(Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich) ^ n‖ *
              ‖(Q ^ (n : ℤ)) wM‖ ≤
              ‖(Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich)‖ ^ n *
                ‖(Q ^ (n : ℤ)) wM‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' _ hn_pos) (norm_nonneg _)
          have heq : ‖wM‖ =
              ‖((Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich) ^ n)
                ((Q ^ (n : ℤ)) wM)‖ := by
            conv_lhs => rw [← hback]
            rw [← hclm]
            rfl
          exact heq ▸ hle1.trans hle2
      have h2 : ‖(Q ^ (n : ℤ)) wM‖ ≤ (1 / 2 : ℝ) ^ ((lam⁻¹) ^ n * ‖yN‖) := by
        have hlt : ‖(Q ^ (n : ℤ)) wM‖ < (1 / 2 : ℝ) ^ ‖(Q ^ (n : ℤ)) yN‖ := by
          simpa only [eps, PositiveContinuousMap.coe_mk, ContinuousMap.coe_mk] using hdist
        exact hlt.le.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (hyN_growth n))
      calc ‖wM‖ ≤ ‖(Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich)‖ ^ n *
              ‖(Q ^ (n : ℤ)) wM‖ := h1
        _ ≤ ‖(Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich)‖ ^ n *
              (1 / 2 : ℝ) ^ ((lam⁻¹) ^ n * ‖yN‖) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg _) n)
    have htend := tendsto_const_pow_mul_half_rpow_zero
      (K := ‖(Q.symm : MatherAdaptedSpace hDich →L[ℝ] MatherAdaptedSpace hDich)‖)
      (one_lt_inv₀ hDich.rate_pos |>.mpr hDich.rate_lt_one) hyN_pos
    have hle0 : ‖wM‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
    linarith
  have hw_eq : w = yN := by rw [hw_split, hwM_eq, hwN_eq, zero_add]
  have hneg : ∀ k : ℕ, 1 ≤ k → (lam⁻¹) ^ k * ‖xM‖ < 1 := by
    intro k hk
    have hlt0 : (- (k : ℤ)) < 0 := by omega
    have hdist := hw_eps (- (k : ℤ))
    have hzn : z (- (k : ℤ)) = (Q ^ (- (k : ℤ))) (xM + yN) := by simp only [z, hlt0, ite_true]
    rw [hzn, hw_eq, dist_eq_norm, map_add] at hdist
    have hsub : (Q ^ (- (k : ℤ))) yN - ((Q ^ (- (k : ℤ))) xM + (Q ^ (- (k : ℤ))) yN) =
        - ((Q ^ (- (k : ℤ))) xM) := by abel
    rw [hsub, norm_neg] at hdist
    have heps_le : eps ((Q ^ (- (k : ℤ))) xM + (Q ^ (- (k : ℤ))) yN) ≤ 1 := by
      dsimp [eps]
      rw [PositiveContinuousMap.coe_mk, ContinuousMap.coe_mk]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (norm_nonneg _)
    exact (hxM_growth k).trans_lt (hdist.trans_le heps_le)
  have htend_inf : Tendsto (fun k : ℕ ↦ (lam⁻¹) ^ k * ‖xM‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt
      (one_lt_inv₀ hDich.rate_pos |>.mpr hDich.rate_lt_one)).atTop_mul_const hxM_pos
  obtain ⟨k, hk⟩ := (htend_inf.eventually_ge_atTop 1).exists
  have h1 : (lam⁻¹) ^ (k + 1) * ‖xM‖ < 1 := hneg (k + 1) (Nat.succ_pos k)
  have h2 : (lam⁻¹) ^ k * ‖xM‖ ≤ (lam⁻¹) ^ (k + 1) * ‖xM‖ := by
    have hinv1 : 1 ≤ lam⁻¹ := (one_lt_inv₀ hDich.rate_pos |>.mpr hDich.rate_lt_one).le
    calc (lam⁻¹) ^ k * ‖xM‖ = (lam⁻¹) ^ k * 1 * ‖xM‖ := by ring
      _ ≤ (lam⁻¹) ^ k * lam⁻¹ * ‖xM‖ := by gcongr
      _ = (lam⁻¹) ^ (k + 1) * ‖xM‖ := by rw [← pow_succ]
  linarith

/-- If a hyperbolic continuous linear automorphism `L : X ≃L[ℂ] X` on a complex Banach space has
the topological shadowing property, then its spectrum lies either inside `Metric.ball 0 1` or
inside `(Metric.closedBall 0 1)ᶜ`. -/
theorem spectrum_subset_ball_or_compl_closedBall_of_isHyperbolicCLM {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L : X ≃L[ℂ] X} (hhyp : IsHyperbolicCLM L)
    (hs : HasTopologicalShadowing L.toEquiv) :
    spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 ∨
      spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  by_contra! hnot
  rcases hnot with ⟨hnot_ball, hnot_compl⟩
  rw [Set.not_subset] at hnot_ball hnot_compl
  obtain ⟨z_out, hz_out_spec, hz_out_nball⟩ := hnot_ball
  obtain ⟨z_in, hz_in_spec, hz_in_ncompl⟩ := hnot_compl
  rw [mem_compl_iff, not_not] at hz_in_ncompl
  have hdisj : Disjoint (spectrum ℂ (L : X →L[ℂ] X)) (Metric.sphere (0 : ℂ) 1) :=
    isHyperbolicCLM_iff.mp hhyp
  have hz_in_ball : z_in ∈ Metric.ball (0 : ℂ) 1 := by
    have hle : ‖z_in‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_in_ncompl
    have hne : ‖z_in‖ ≠ 1 := fun h1 ↦
      Set.disjoint_left.mp hdisj hz_in_spec (mem_sphere_zero_iff_norm.mpr h1)
    exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hle hne)
  let A : X →ₗ.[ℂ] X := (L : X →L[ℂ] X).toLinearMap.toPMap ⊤
  have hA_spec : A.spectrum = spectrum ℂ (L : X →L[ℂ] X) :=
    ContinuousLinearMap.spectrum_toPMap_top (L : X →L[ℂ] X)
  have hA_res : A.resolventSet = resolventSet ℂ (L : X →L[ℂ] X) := by
    ext z
    exact ContinuousLinearMap.mem_resolventSet_toPMap_top_iff (L : X →L[ℂ] X) z
  let W : Set ℂ := spectrum ℂ (L : X →L[ℂ] X) ∩ Metric.ball (0 : ℂ) 1
  let Ccyc : Cycle := circleCycle (0 : ℂ) 1
  have hW_eq : W = spectrum ℂ (L : X →L[ℂ] X) ∩ Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [W, mem_inter_iff, mem_ball_zero_iff, mem_closedBall_zero_iff]
    refine ⟨fun ⟨hz, hlt⟩ ↦ ⟨hz, hlt.le⟩, fun ⟨hz, hle⟩ ↦ ⟨hz, ?_⟩⟩
    have hne : ‖z‖ ≠ 1 := fun h1 ↦
      Set.disjoint_left.mp hdisj hz (mem_sphere_zero_iff_norm.mpr h1)
    exact lt_of_le_of_ne hle hne
  have hC : A.IsSpectralCycle W Ccyc :=
    { isIn_resolventSet := by
        rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_one, hA_res]
        intro z hz
        have hnz : z ∉ spectrum ℂ (L : X →L[ℂ] X) := Set.disjoint_right.mp hdisj hz
        rw [spectrum.mem_iff, not_not] at hnz
        exact hnz
      subset_spectrum := by rw [hA_spec]; exact Set.inter_subset_left
      isCompact := by
        rw [hW_eq]
        exact isCompact_closedBall (0 : ℂ) 1 |>.of_isClosed_subset
          ((spectrum.isClosed (L : X →L[ℂ] X)).inter isClosed_closedBall) Set.inter_subset_right
      isClosed_sdiff := by
        have heq : A.spectrum \ W = spectrum ℂ (L : X →L[ℂ] X) ∩ (Metric.ball (0 : ℂ) 1)ᶜ := by
          rw [hA_spec]
          ext z
          simp only [W, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
          tauto
        rw [heq]
        exact (spectrum.isClosed (L : X →L[ℂ] X)).inter Metric.isOpen_ball.isClosed_compl
      windingNumber_eq_one := fun s hsW ↦
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hsW.2)
      windingNumber_eq_zero := fun s hsDiff ↦ by
        have hnb : s ∉ Metric.ball (0 : ℂ) 1 := fun hb ↦ hsDiff.2 ⟨hA_spec ▸ hsDiff.1, hb⟩
        rw [mem_ball_zero_iff, not_lt] at hnb
        have hne : ‖s‖ ≠ 1 := fun h1 ↦
          Set.disjoint_left.mp hdisj (hA_spec ▸ hsDiff.1) (mem_sphere_zero_iff_norm.mpr h1)
        exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one
          (by simpa using lt_of_le_of_ne hnb hne.symm) }
  let P : X →L[ℂ] X := A.rieszProjection Ccyc
  let M := LinearMap.range P.toLinearMap
  let N := LinearMap.ker P.toLinearMap
  have hM_cl : IsClosed (M : Set X) := LinearPMap.isClosed_range_rieszProjection hC
  have hN_cl : IsClosed (N : Set X) := LinearPMap.isClosed_ker_rieszProjection A Ccyc
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have : CompleteSpace N := hN_cl.completeSpace_coe
  have hP_comm_L : ∀ x : X, P (L x) = L (P x) := fun x ↦
    LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩
  have hP_comm_Lsymm : ∀ x : X, P (L.symm x) = L.symm (P x) := fun x ↦ by
    have h1 := hP_comm_L (L.symm x)
    rw [L.apply_symm_apply] at h1
    exact (L.symm_apply_eq.mpr h1).symm
  have hM_maps : ∀ y : M, L y ∈ M := fun y ↦ by
    obtain ⟨u, hu⟩ := y.2
    refine ⟨L u, ?_⟩
    change P (L u) = L y
    rw [hP_comm_L u]
    exact congrArg L hu
  have hM_symm_maps : ∀ y : M, L.symm y ∈ M := fun y ↦ by
    obtain ⟨u, hu⟩ := y.2
    refine ⟨L.symm u, ?_⟩
    change P (L.symm u) = L.symm y
    rw [hP_comm_Lsymm u]
    exact congrArg L.symm hu
  have hN_maps : ∀ y : N, L y ∈ N := fun y ↦ by
    change P (L y) = 0
    rw [hP_comm_L, show P y = 0 from y.2, map_zero]
  have hN_symm_maps : ∀ y : N, L.symm y ∈ N := fun y ↦ by
    change P (L.symm y) = 0
    rw [hP_comm_Lsymm, show P y = 0 from y.2, map_zero]
  let LM : M ≃L[ℂ] M :=
    { toFun := fun y ↦ ⟨L y, hM_maps y⟩
      invFun := fun y ↦ ⟨L.symm y, hM_symm_maps y⟩
      left_inv := fun y ↦ Subtype.ext (L.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (L.apply_symm_apply y.1)
      map_add' := fun u v ↦ Subtype.ext (L.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (L.map_smul c u.1)
      continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let LN : N ≃L[ℂ] N :=
    { toFun := fun y ↦ ⟨L y, hN_maps y⟩
      invFun := fun y ↦ ⟨L.symm y, hN_symm_maps y⟩
      left_inv := fun y ↦ Subtype.ext (L.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (L.apply_symm_apply y.1)
      map_add' := fun u v ↦ Subtype.ext (L.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (L.map_smul c u.1)
      continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hLM_eq : (LM : M →L[ℂ] M) = LinearPMap.spectralPartOnRange hC := by
    ext y
    change (L y : X) = (LinearPMap.spectralPartOnRange hC y : X)
    rw [LinearPMap.coe_spectralPartOnRange_apply]
    rfl
  have hLM_spec : spectrum ℂ (LM : M →L[ℂ] M) ⊆ Metric.ball (0 : ℂ) 1 := by
    rw [hLM_eq, LinearPMap.spectrum_spectralPartOnRange hC]
    exact Set.inter_subset_right
  have hLN_pmap_eq : ((LN : N →L[ℂ] N).toLinearMap.toPMap ⊤) =
      LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    refine LinearPMap.eq_of_le_of_domain_eq ⟨fun y _ ↦ ?_, fun x y hxy ↦ ?_⟩ ?_
    · exact (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).mpr Submodule.mem_top
    · refine Subtype.ext ?_
      rw [LinearPMap.coe_spectralPartOnKer_apply hC.isIn_resolventSet y]
      exact congrArg L (congrArg Subtype.val hxy)
    · ext y
      exact (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).symm
  have hLN_spec : spectrum ℂ (LN : N →L[ℂ] N) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rw [← ContinuousLinearMap.spectrum_toPMap_top, hLN_pmap_eq,
       LinearPMap.spectrum_spectralPartOnKer hC, hA_spec]
    intro z ⟨hz_spec, hzW⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have hnlt : ¬ (‖z‖ < 1) := fun h ↦ hzW ⟨hz_spec, mem_ball_zero_iff.mpr h⟩
    have hne : ‖z‖ ≠ 1 := fun h1 ↦
      Set.disjoint_left.mp hdisj hz_spec (mem_sphere_zero_iff_norm.mpr h1)
    exact lt_of_le_of_ne (not_lt.mp hnlt) hne.symm
  have hLNsymm_spec : spectrum ℂ (LN.symm : N →L[ℂ] N) ⊆ Metric.ball (0 : ℂ) 1 :=
    spectrum_symm_subset_ball_of_subset_compl_closedBall LN hLN_spec
  obtain ⟨C₁, lam₁, hC₁, hlam₁_pos, hlam₁_lt, hpow₁⟩ :=
    exists_norm_pow_le_of_spectrum_subset_ball (LM : M →L[ℂ] M) hLM_spec
  obtain ⟨C₂, lam₂, hC₂, hlam₂_pos, hlam₂_lt, hpow₂⟩ :=
    exists_norm_pow_le_of_spectrum_subset_ball (LN.symm : N →L[ℂ] N) hLNsymm_spec
  let lam : ℝ := max lam₁ lam₂
  have hlam_pos : 0 < lam := lt_max_of_lt_left hlam₁_pos
  have hlam_lt : lam < 1 := max_lt hlam₁_lt hlam₂_lt
  let C0 : ℝ := max C₁ C₂
  have hC0 : 1 ≤ C0 := le_max_of_le_left hC₁
  let Cdich : ℝ := max (max (C0 * ‖P‖) (C0 * ‖(1 : X →L[ℂ] X) - P‖)) 1
  have hCdich : 1 ≤ Cdich := le_max_right _ _
  have hP_idem : IsIdempotentElem (P.restrictScalars ℝ) := by
    rw [IsIdempotentElem]
    ext x
    exact LinearPMap.rieszProjection_apply_idem hC x
  have hP_comm : Commute ((L.restrictScalars ℝ : X →L[ℝ] X)) (P.restrictScalars ℝ) := by
    rw [Commute, SemiconjBy]
    ext x
    exact (hP_comm_L x).symm
  have hLM_pow : ∀ (n : ℕ) (y : M), ((L.restrictScalars ℝ ^ n) (y : X)) = ((LM ^ n) y : X) := by
    intro n y
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', cle_mul_apply, cle_mul_apply, ih]
      rfl
  have hLN_symm_pow : ∀ (n : ℕ) (y : N),
      (((L.restrictScalars ℝ).symm ^ n) (y : X)) = ((LN.symm ^ n) y : X) := by
    intro n y
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', cle_mul_apply, cle_mul_apply, ih]
      rfl
  have hfwd_bound : ∀ (n : ℕ) (v : X),
      ‖((L.restrictScalars ℝ) ^ n) ((P.restrictScalars ℝ) v)‖ ≤ Cdich * lam ^ n * ‖v‖ := by
    intro n v
    let y : M := ⟨P v, ⟨v, rfl⟩⟩
    have hy_eq : (P.restrictScalars ℝ) v = (y : X) := rfl
    rw [hy_eq, hLM_pow n y]
    have hpow_le : ‖(LM ^ n) y‖ ≤ (C₁ * lam₁ ^ n) * ‖P v‖ := by
      have hclm := cle_pow_toCLM LM n
      have hle1 : ‖((LM : M →L[ℂ] M) ^ n) y‖ ≤ ‖(LM : M →L[ℂ] M) ^ n‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hle2 : ‖(LM : M →L[ℂ] M) ^ n‖ * ‖y‖ ≤ (C₁ * lam₁ ^ n) * ‖P v‖ :=
        mul_le_mul_of_nonneg_right (hpow₁ n) (norm_nonneg y)
      have heq : ‖(LM ^ n) y‖ = ‖((LM : M →L[ℂ] M) ^ n) y‖ := by
        rw [← hclm]
        rfl
      exact heq ▸ hle1.trans hle2
    calc ‖((LM ^ n) y : X)‖ = ‖(LM ^ n) y‖ := rfl
      _ ≤ (C₁ * lam₁ ^ n) * ‖P v‖ := hpow_le
      _ ≤ (C0 * lam ^ n) * (‖P‖ * ‖v‖) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_left _ _
          · exact P.le_opNorm v
      _ = (C0 * ‖P‖) * lam ^ n * ‖v‖ := by ring
      _ ≤ Cdich * lam ^ n * ‖v‖ := by
          gcongr
          exact (le_max_left _ _).trans (le_max_left _ _)
  have hbwd_bound : ∀ (n : ℕ) (v : X),
      ‖((L.restrictScalars ℝ).symm ^ n) (v - (P.restrictScalars ℝ) v)‖ ≤
        Cdich * lam ^ n * ‖v‖ := by
    intro n v
    have hker_mem : v - P v ∈ N := by
      change P (v - P v) = 0
      rw [map_sub, LinearPMap.rieszProjection_apply_idem hC v, sub_self]
    let y : N := ⟨v - P v, hker_mem⟩
    have hy_eq : v - (P.restrictScalars ℝ) v = (y : X) := rfl
    rw [hy_eq, hLN_symm_pow n y]
    have hpow_le : ‖(LN.symm ^ n) y‖ ≤ (C₂ * lam₂ ^ n) * ‖v - P v‖ := by
      have hclm := cle_pow_toCLM LN.symm n
      have hle1 : ‖((LN.symm : N →L[ℂ] N) ^ n) y‖ ≤ ‖(LN.symm : N →L[ℂ] N) ^ n‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hle2 : ‖(LN.symm : N →L[ℂ] N) ^ n‖ * ‖y‖ ≤ (C₂ * lam₂ ^ n) * ‖v - P v‖ :=
        mul_le_mul_of_nonneg_right (hpow₂ n) (norm_nonneg y)
      have heq : ‖(LN.symm ^ n) y‖ = ‖((LN.symm : N →L[ℂ] N) ^ n) y‖ := by
        rw [← hclm]
        rfl
      exact heq ▸ hle1.trans hle2
    calc ‖((LN.symm ^ n) y : X)‖ = ‖(LN.symm ^ n) y‖ := rfl
      _ ≤ (C₂ * lam₂ ^ n) * ‖v - P v‖ := hpow_le
      _ ≤ (C0 * lam ^ n) * (‖(1 : X →L[ℂ] X) - P‖ * ‖v‖) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_right _ _
          · simpa using ((1 : X →L[ℂ] X) - P).le_opNorm v
      _ = (C0 * ‖(1 : X →L[ℂ] X) - P‖) * lam ^ n * ‖v‖ := by ring
      _ ≤ Cdich * lam ^ n * ‖v‖ := by
          gcongr
          exact (le_max_right _ _).trans (le_max_left _ _)
  have hDich : HasDiscreteDichotomyWith (L.restrictScalars ℝ) (P.restrictScalars ℝ) Cdich lam :=
    hasDiscreteDichotomyWith_iff.mpr ⟨hP_idem, hP_comm, hCdich, hlam_pos, hlam_lt,
      hfwd_bound, hbwd_bound⟩
  have hP_ne : P ≠ 0 :=
    LinearPMap.rieszProjection_ne_zero_of_nonempty hC ⟨z_in, hz_in_spec, hz_in_ball⟩
  have hM_nt : ∃ u : X, u ≠ 0 ∧ (P.restrictScalars ℝ) u = u := by
    have hex : ∃ v : X, P v ≠ 0 := by
      by_contra! h0
      exact hP_ne (ContinuousLinearMap.ext h0)
    obtain ⟨v, hv⟩ := hex
    exact ⟨P v, hv, LinearPMap.rieszProjection_apply_idem hC v⟩
  have hN_nt : ∃ w : X, w ≠ 0 ∧ (P.restrictScalars ℝ) w = 0 := by
    have hz_ker : z_out ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).spectrum := by
      rw [LinearPMap.spectrum_spectralPartOnKer hC, hA_spec]
      exact ⟨hz_out_spec, fun hW ↦ hz_out_nball hW.2⟩
    by_contra! h0
    have hsubN : Subsingleton N := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha : (a : X) = 0 := by
        by_contra hne
        exact h0 a.1 hne a.2
      have hb : (b : X) = 0 := by
        by_contra hne
        exact h0 b.1 hne b.2
      rw [ha, hb]
    have hunit : IsUnit (algebraMap ℂ (N →L[ℂ] N) z_out - (LN : N →L[ℂ] N)) :=
      spectrum.mem_resolventSet_of_left_right_inverse (b := 0) (c := 0)
        (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    have hz_res : z_out ∈ resolventSet ℂ (LN : N →L[ℂ] N) := hunit
    rw [← ContinuousLinearMap.mem_resolventSet_toPMap_top_iff, hLN_pmap_eq] at hz_res
    rw [LinearPMap.mem_spectrum_iff] at hz_ker
    exact hz_ker hz_res
  exact not_hasTopologicalShadowing_of_splitDichotomy hDich hM_nt hN_nt hs

end HyperbolicObstruction

end Papers.arxiv_2608_12862
