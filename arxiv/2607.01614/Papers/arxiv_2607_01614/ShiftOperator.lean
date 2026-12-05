module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Hu, Y. Q. Ji, D. H. Liang, "On the
   Power Set of Quasinilpotent Operators in Banach Spaces", arXiv:2607.01614v1,
   https://arxiv.org/abs/2607.01614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01614.Defs
public import Papers.arxiv_2607_01614.UnconditionalAndRightClosed
public import TauCeti.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Section 4 of arXiv:2607.01614: Weighted Shift Operator and Resolvent Estimates

Formalizes Section 4 of *On the Power Set of Quasinilpotent Operators in Banach Spaces*
(`arXiv:2607.01614`, Hu--Ji--Liang) under standard Lean axioms: constant-1 renorming
(`Section4Space`, `exists_section4_renorm`), `diagOpA0` / `weightedShiftOp`, quasinilpotency
(`\ref{T:quani}`), resolvent upper bound (`\ref{S4:lnorm}`), biorthogonal functionals
(`coordFunctional`, `lowerBoundFunctional`), `summable_factorial_ratio`, counterexample
(`lemma_normvector_counterexample`) and repaired bound (`\ref{T:normvector}`), positive-ray
bound (`\ref{T:normal}`), and complex-`\lambda` lower bound
(`norm_resolvent_weightedShiftOp_ge_complex`). -/

public section
noncomputable section
namespace Papers.arxiv_2607_01614
open Filter Set Topology
open scoped BigOperators ENNReal NNReal lp

section RangeZeroMaps
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Continuous linear projection `X →L[ℂ] ran(u_{0,0})` induced by `u.op 0 0`. -/
def projRange0 (u : MatrixUnitSystem X) : X →L[ℂ] LinearMap.range (u.op 0 0).toLinearMap :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨u.op 0 0 x, ⟨x, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    ‖u.op 0 0‖ (u.op 0 0).le_opNorm
@[simp] theorem projRange0_apply_coe (u : MatrixUnitSystem X) (x : X) :
    ((projRange0 u x : LinearMap.range (u.op 0 0).toLinearMap) : X) = u.op 0 0 x := (rfl)
theorem norm_projRange0_le_opNorm (u : MatrixUnitSystem X) :
    ‖projRange0 u‖ ≤ ‖u.op 0 0‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
theorem norm_projRange0_le (u : MatrixUnitSystem X) :
    ‖projRange0 u‖ ≤ u.bound := (norm_projRange0_le_opNorm u).trans (u.norm_op_le_bound 0 0)
/-- Canonical continuous inclusion `ran(u_{0,0}) →L[ℂ] X`. -/
def inclRange0 (u : MatrixUnitSystem X) :
    LinearMap.range (u.op 0 0).toLinearMap →L[ℂ] X := Submodule.subtypeL _
@[simp] theorem inclRange0_apply (u : MatrixUnitSystem X)
    (y : LinearMap.range (u.op 0 0).toLinearMap) : inclRange0 u y = y.1 := (rfl)
theorem norm_inclRange0_le (u : MatrixUnitSystem X) :
    ‖inclRange0 u‖ ≤ 1 := Submodule.norm_subtypeL_le _
theorem projRange0_inclRange0 (u : MatrixUnitSystem X)
    (y : LinearMap.range (u.op 0 0).toLinearMap) : projRange0 u (inclRange0 u y) = y := by
  ext; rcases y with ⟨_, ⟨_, rfl⟩⟩; simp
theorem inclRange0_projRange0 (u : MatrixUnitSystem X) (x : X) :
    inclRange0 u (projRange0 u x) = u.op 0 0 x := (rfl)
theorem projRange0_op_zero_op_zero (u : MatrixUnitSystem X) (m k : ℕ)
    (y : LinearMap.range (u.op 0 0).toLinearMap) :
    projRange0 u (u.op 0 m (u.op k 0 y.1)) = if m = k then y else 0 := by
  ext; rcases y with ⟨_, ⟨_, rfl⟩⟩; rw [projRange0_apply_coe]; split_ifs with h <;> simp [h]
theorem norm_projRange0_comp_op_le (u : MatrixUnitSystem X) (n : ℕ) :
    ‖(projRange0 u).comp (u.op 0 n)‖ ≤ u.bound := ContinuousLinearMap.opNorm_le_bound _
  u.bound_nonneg fun x ↦ by simpa [projRange0_apply_coe] using ((u.op 0 n).le_opNorm x).trans <|
    mul_le_mul_of_nonneg_right (u.norm_op_le_bound 0 n) (norm_nonneg x)
/-- Block-matrix lift `u_{m,0} ∘ incl ∘ A ∘ proj ∘ u_{0,n}` on `X`. -/
def blockRange0Op (u : MatrixUnitSystem X)
    (A : LinearMap.range (u.op 0 0).toLinearMap →L[ℂ] LinearMap.range (u.op 0 0).toLinearMap)
    (m n : ℕ) : X →L[ℂ] X :=
  (u.op m 0).comp ((inclRange0 u).comp (A.comp ((projRange0 u).comp (u.op 0 n))))
theorem blockRange0Op_def (u : MatrixUnitSystem X)
    (A : LinearMap.range (u.op 0 0).toLinearMap →L[ℂ] LinearMap.range (u.op 0 0).toLinearMap)
    (m n : ℕ) : blockRange0Op u A m n = (u.op m 0).comp ((inclRange0 u).comp
      (A.comp ((projRange0 u).comp (u.op 0 n)))) := (rfl)
@[simp] theorem blockRange0Op_apply (u : MatrixUnitSystem X)
    (A : LinearMap.range (u.op 0 0).toLinearMap →L[ℂ] LinearMap.range (u.op 0 0).toLinearMap)
    (m n : ℕ) (x : X) :
    blockRange0Op u A m n x = u.op m 0 (A (projRange0 u (u.op 0 n x))).1 := (rfl)
theorem blockRange0Op_comp (u : MatrixUnitSystem X)
    (A₁ A₂ : LinearMap.range (u.op 0 0).toLinearMap →L[ℂ] LinearMap.range (u.op 0 0).toLinearMap)
    (m₁ n₁ m₂ n₂ : ℕ) : (blockRange0Op u A₁ m₁ n₁).comp (blockRange0Op u A₂ m₂ n₂) =
      if n₁ = m₂ then blockRange0Op u (A₁.comp A₂) m₁ n₂ else 0 := by
  ext x; simp only [ContinuousLinearMap.comp_apply, blockRange0Op_apply]
  split_ifs with h <;> [subst h; simp [h]]; rw [projRange0_op_zero_op_zero]; simp
theorem norm_blockRange0Op_le (u : MatrixUnitSystem X)
    (A : LinearMap.range (u.op 0 0).toLinearMap →L[ℂ] LinearMap.range (u.op 0 0).toLinearMap)
    (m n : ℕ) : ‖blockRange0Op u A m n‖ ≤ u.bound ^ 2 * ‖A‖ :=
  ((u.op m 0).opNorm_comp_le _).trans <| (mul_le_mul (u.norm_op_le_bound m 0)
    (((inclRange0 u).opNorm_comp_le _).trans <| (mul_le_mul (norm_inclRange0_le u)
      ((A.opNorm_comp_le _).trans <| mul_le_mul_of_nonneg_left (norm_projRange0_comp_op_le u n)
        (norm_nonneg A)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    (norm_nonneg _) u.bound_nonneg).trans_eq (by ring)
end RangeZeroMaps

section Section4Renorm
section
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] (e : Z ≃ₗᵢ[ℂ] Y)
  {b : UnconditionalSchauderBasis ℕ ℂ Y}
private lemma map_symm_isNormalized (hb : b.IsNormalized) :
    (b.map e.symm.toContinuousLinearEquiv).IsNormalized := by
  rw [GeneralSchauderBasis.isNormalized_iff] at hb ⊢; intro n
  rw [GeneralSchauderBasis.map_apply]; change ‖e.symm (b n)‖ = 1; rw [e.symm.norm_map, hb n]
private lemma map_symm_norm_multiplier_le [CompleteSpace Y] [CompleteSpace Z]
    (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) (a : ℓ^∞(ℕ, ℂ)) :
    ‖UnconditionalSchauderBasis.multiplier (b.map e.symm.toContinuousLinearEquiv) a‖ ≤ ‖a‖ := by
  rw [show UnconditionalSchauderBasis.multiplier (b.map e.symm.toContinuousLinearEquiv) a =
      e.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((b.multiplier a).comp e.toLinearIsometry.toContinuousLinearMap) by
    rw [UnconditionalSchauderBasis.multiplier_eq_iff]; intro i
    simp [GeneralSchauderBasis.map_apply, UnconditionalSchauderBasis.multiplier_apply_basis]]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun y ↦ by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, e.symm.norm_map]
    exact ((b.multiplier a).le_opNorm (e y)).trans <| by
      rw [e.norm_map]; exact mul_le_mul_of_nonneg_right (hmul a) (norm_nonneg y)
private lemma map_symm_norm_proj_le (hproj : ∀ A : Finset ℕ, ‖b.proj A‖ ≤ 1) (A : Finset ℕ) :
    ‖(b.map e.symm.toContinuousLinearEquiv).proj A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul, GeneralSchauderBasis.map_proj_apply]
    change ‖e.symm (b.proj A (e y))‖ ≤ ‖y‖
    exact (e.symm.norm_map _).trans_le (((b.proj A).le_opNorm (e y)).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (hproj A)).trans_eq (e.norm_map y))
end
private lemma norm_op00_le_renorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (u : MatrixUnitSystem X)
    (b₀ : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)) (x : X) :
    ‖u.op 0 0 x‖ ≤ ‖UnconditionalRenorm.equiv b₀.normalize (projRange0 u x)‖ := by
  simpa [UnconditionalRenorm.equiv_apply] using
    UnconditionalRenorm.norm_le_norm_ofUncond b₀.normalize (projRange0 u x)
/-- Wrapper equipping `X` with `‖ofSection4 u b₀ x‖ =
‖UnconditionalRenorm.equiv b₀.normalize (projRange0 u x)‖ + ‖x - u_{0,0} x‖`, making
`ran(v_{0,0})` linearly isometric to `UnconditionalRenorm b₀.normalize`. -/
@[ext]
structure Section4Space {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (u : MatrixUnitSystem X)
    (b₀ : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)) where
  /-- Underlying vector in `X`. -/
  toVec : X
/-- Canonical coercion map from `X` into `Section4Space u b₀`. -/
def ofSection4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (u : MatrixUnitSystem X)
    (b₀ : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    (x : X) : Section4Space u b₀ := ⟨x⟩
namespace Section4Space
section Core
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (u : MatrixUnitSystem X)
  (b₀ : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
@[simp] theorem toVec_ofSection4 (x : X) : (ofSection4 u b₀ x).toVec = x := (rfl)
@[simp] theorem ofSection4_toVec (w : Section4Space u b₀) : ofSection4 u b₀ w.toVec = w := (rfl)
theorem toVec_injective :
    Function.Injective (toVec : Section4Space u b₀ → X) := fun _ _ h ↦ Section4Space.ext h
instance instZero : Zero (Section4Space u b₀) := ⟨⟨0⟩⟩
instance instAdd : Add (Section4Space u b₀) := ⟨fun w₁ w₂ ↦ ⟨w₁.toVec + w₂.toVec⟩⟩
instance instNeg : Neg (Section4Space u b₀) := ⟨fun w ↦ ⟨-w.toVec⟩⟩
instance instSub : Sub (Section4Space u b₀) := ⟨fun w₁ w₂ ↦ ⟨w₁.toVec - w₂.toVec⟩⟩
instance instNSMul : SMul ℕ (Section4Space u b₀) := ⟨fun n w ↦ ⟨n • w.toVec⟩⟩
instance instZSMul : SMul ℤ (Section4Space u b₀) := ⟨fun n w ↦ ⟨n • w.toVec⟩⟩
instance instSMulComplex : SMul ℂ (Section4Space u b₀) := ⟨fun c w ↦ ⟨c • w.toVec⟩⟩
@[simp] theorem toVec_zero : (0 : Section4Space u b₀).toVec = 0 := (rfl)
@[simp] theorem toVec_add (w₁ w₂ : Section4Space u b₀) :
    (w₁ + w₂).toVec = w₁.toVec + w₂.toVec := (rfl)
@[simp] theorem toVec_neg (w : Section4Space u b₀) : (-w).toVec = -w.toVec := (rfl)
@[simp] theorem toVec_sub (w₁ w₂ : Section4Space u b₀) :
    (w₁ - w₂).toVec = w₁.toVec - w₂.toVec := (rfl)
@[simp] theorem toVec_smul (c : ℂ) (w : Section4Space u b₀) : (c • w).toVec = c • w.toVec := (rfl)
@[simp] theorem toVec_nsmul (w : Section4Space u b₀) (n : ℕ) :
    (n • w).toVec = n • w.toVec := (rfl)
@[simp] theorem toVec_zsmul (w : Section4Space u b₀) (n : ℤ) :
    (n • w).toVec = n • w.toVec := (rfl)
instance instAddCommGroup : AddCommGroup (Section4Space u b₀) :=
  Function.Injective.addCommGroup toVec (toVec_injective u b₀) (toVec_zero u b₀) (toVec_add u b₀)
    (toVec_neg u b₀) (toVec_sub u b₀) (toVec_nsmul u b₀) (toVec_zsmul u b₀)
instance instModuleComplex : Module ℂ (Section4Space u b₀) :=
  Function.Injective.module ℂ
    ({ toFun := toVec, map_zero' := toVec_zero u b₀, map_add' := toVec_add u b₀ } :
      Section4Space u b₀ →+ X) (toVec_injective u b₀) (toVec_smul u b₀)
instance instNontrivial [Nontrivial X] : Nontrivial (Section4Space u b₀) :=
  let ⟨x, y, h⟩ := exists_pair_ne X
  ⟨⟨ofSection4 u b₀ x, ofSection4 u b₀ y, fun e ↦ h (congrArg toVec e)⟩⟩
instance instNormedAddCommGroup : NormedAddCommGroup (Section4Space u b₀) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun w ↦ ‖UnconditionalRenorm.equiv b₀.normalize (projRange0 u w.toVec)‖ +
        ‖w.toVec - u.op 0 0 w.toVec‖
      map_zero' := by simp only [toVec_zero, map_zero, norm_zero, sub_zero, add_zero]
      add_le' := fun w₁ w₂ ↦ by simp only [toVec_add, map_add, add_sub_add_comm]; exact
        (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq (by ring)
      neg' := fun w ↦ by simp only [toVec_neg, map_neg, norm_neg]; congr 1; rw [← neg_sub',
        norm_neg]
      eq_zero_of_map_eq_zero' := fun w hw ↦ Section4Space.ext <| norm_eq_zero.mp <| le_antisymm
        (by rw [show w.toVec = u.op 0 0 w.toVec + (w.toVec - u.op 0 0 w.toVec) by abel]; exact
          (norm_add_le _ _).trans ((add_le_add (norm_op00_le_renorm u b₀ _) le_rfl).trans_eq hw))
        (norm_nonneg _) }
theorem norm_def (w : Section4Space u b₀) : ‖w‖ =
    ‖UnconditionalRenorm.equiv b₀.normalize (projRange0 u w.toVec)‖ +
      ‖w.toVec - u.op 0 0 w.toVec‖ := (rfl)
theorem norm_ofSection4_def (x : X) : ‖ofSection4 u b₀ x‖ =
    ‖UnconditionalRenorm.equiv b₀.normalize (projRange0 u x)‖ + ‖x - u.op 0 0 x‖ := (rfl)
/-- Lower norm bound: `‖x‖ ≤ ‖ofSection4 u b₀ x‖`. -/
theorem norm_le_norm_ofSection4 (x : X) : ‖x‖ ≤ ‖ofSection4 u b₀ x‖ := by
  rw [norm_ofSection4_def]; conv_lhs => rw [show x = u.op 0 0 x + (x - u.op 0 0 x) by abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_op00_le_renorm u b₀ x) le_rfl)
omit [CompleteSpace X] in
/-- Constant dominating `‖ofSection4 u b₀ x‖ / ‖x‖`. -/
def equivUpperBound : ℝ :=
  4 * max 1 (UnconditionalSchauderBasis.nnNormProjBound b₀.normalize : ℝ) * u.bound +
    (1 + u.bound)
omit [CompleteSpace X] in
theorem equivUpperBound_def : equivUpperBound u b₀ =
    4 * max 1 (UnconditionalSchauderBasis.nnNormProjBound b₀.normalize : ℝ) * u.bound +
      (1 + u.bound) := (rfl)
omit [CompleteSpace X] in
theorem one_le_equivUpperBound : 1 ≤ equivUpperBound u b₀ := by
  have := u.bound_nonneg; rw [equivUpperBound_def]
  exact le_add_of_nonneg_of_le (by positivity) (by linarith)
/-- Upper norm bound: `‖ofSection4 u b₀ x‖ ≤ equivUpperBound u b₀ * ‖x‖`. -/
theorem norm_ofSection4_le (x : X) : ‖ofSection4 u b₀ x‖ ≤ equivUpperBound u b₀ * ‖x‖ := by
  rw [norm_ofSection4_def, equivUpperBound_def, UnconditionalRenorm.equiv_apply]
  have h1 := (UnconditionalRenorm.norm_ofUncond_le b₀.normalize (projRange0 u x)).trans <|
    mul_le_mul_of_nonneg_left (((projRange0 u).le_opNorm x).trans <|
      mul_le_mul_of_nonneg_right (norm_projRange0_le u) (norm_nonneg x)) (by positivity)
  have h2 := (norm_sub_le x (u.op 0 0 x)).trans <| add_le_add le_rfl (((u.op 0 0).le_opNorm
    x).trans <| mul_le_mul_of_nonneg_right (u.norm_op_le_bound 0 0) (norm_nonneg x))
  exact (add_le_add h1 h2).trans_eq (by ring)
theorem norm_smul_eq (c : ℂ) (w : Section4Space u b₀) : ‖c • w‖ = ‖c‖ * ‖w‖ := by
  simp only [norm_def, toVec_smul, map_smul, norm_smul]; rw [← smul_sub, norm_smul]; ring
instance instNormedSpaceComplex : NormedSpace ℂ (Section4Space u b₀) :=
  { toModule := inferInstance, norm_smul_le := fun c w ↦ (norm_smul_eq u b₀ c w).le }
/-- Topological linear equivalence identifying `X` with `Section4Space u b₀`. -/
def equiv : X ≃L[ℂ] Section4Space u b₀ :=
  ({ toFun := ofSection4 u b₀, invFun := toVec, left_inv := fun _ ↦ (rfl), right_inv :=
      fun _ ↦ (rfl), map_add' := fun _ _ ↦ (rfl), map_smul' := fun _ _ ↦ (rfl) } :
    X ≃ₗ[ℂ] Section4Space u b₀).toContinuousLinearEquivOfBounds (equivUpperBound u b₀) 1
    (norm_ofSection4_le u b₀) fun w ↦ (one_mul ‖w‖).symm ▸ norm_le_norm_ofSection4 u b₀ w.toVec
@[simp] theorem equiv_apply (x : X) : equiv u b₀ x = ofSection4 u b₀ x := (rfl)
@[simp] theorem equiv_symm_apply (w : Section4Space u b₀) : (equiv u b₀).symm w = w.toVec := (rfl)
instance instCompleteSpace : CompleteSpace (Section4Space u b₀) :=
  ({ (equiv u b₀).toEquiv with
     uniformContinuous_toFun := (equiv u b₀).toContinuousLinearMap.uniformContinuous
     uniformContinuous_invFun := (equiv u b₀).symm.toContinuousLinearMap.uniformContinuous } :
    X ≃ᵤ Section4Space u b₀).completeSpace_iff.mp inferInstance
/-- Matrix unit system `u` transported to `Section4Space u b₀`. -/
def matrixUnitSystem : MatrixUnitSystem (Section4Space u b₀) := u.congr (equiv u b₀)
theorem matrixUnitSystem_def : matrixUnitSystem u b₀ = u.congr (equiv u b₀) := (rfl)
@[simp] theorem matrixUnitSystem_op_apply (j k : ℕ) (w : Section4Space u b₀) :
    (matrixUnitSystem u b₀).op j k w = ofSection4 u b₀ (u.op j k w.toVec) := by
  rw [matrixUnitSystem_def, MatrixUnitSystem.congr_op_apply, equiv_symm_apply, equiv_apply]
/-- Exact linear isometry `ran(v_{0,0}) ≃ₗᵢ[ℂ] UnconditionalRenorm b₀.normalize`. -/
def rangeZeroIsoEquiv :
    LinearMap.range ((matrixUnitSystem u b₀).op 0 0).toLinearMap ≃ₗᵢ[ℂ]
      UnconditionalRenorm b₀.normalize :=
  { toFun := fun y ↦ UnconditionalRenorm.equiv b₀.normalize ⟨y.1.toVec, by
      rcases y with ⟨w, ⟨z, hz⟩⟩; exact ⟨z.toVec, by simpa using congrArg toVec hz⟩⟩
    invFun := fun z ↦ ⟨ofSection4 u b₀ z.toVec.1, by rcases z with ⟨⟨_, ⟨x, rfl⟩⟩⟩; exact
      ⟨ofSection4 u b₀ (u.op 0 0 x), Section4Space.ext (by simp)⟩⟩
    left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
    map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp
    norm_map' := fun ⟨w, ⟨z, hz⟩⟩ ↦ by
      have hzw : u.op 0 0 z.toVec = w.toVec := by simpa using congrArg toVec hz
      have hw0 : u.op 0 0 w.toVec = w.toVec := by rw [← hzw]; simp
      change ‖UnconditionalRenorm.equiv b₀.normalize ⟨w.toVec, ⟨z.toVec, hzw⟩⟩‖ = ‖w‖
      rw [norm_def, hw0, sub_self, norm_zero, add_zero, show (⟨w.toVec, ⟨z.toVec, hzw⟩⟩ :
        LinearMap.range (u.op 0 0).toLinearMap) = projRange0 u w.toVec by ext; simp [hw0]] }
@[simp] theorem rangeZeroIsoEquiv_apply
    (y : LinearMap.range ((matrixUnitSystem u b₀).op 0 0).toLinearMap) :
    (rangeZeroIsoEquiv u b₀ y).toVec.1 = y.1.toVec := by
  change (UnconditionalRenorm.equiv b₀.normalize ⟨y.1.toVec, _⟩).toVec.1 = y.1.toVec
  rw [UnconditionalRenorm.equiv_apply, UnconditionalRenorm.toVec_ofUncond]
@[simp] theorem rangeZeroIsoEquiv_symm_apply (z : UnconditionalRenorm b₀.normalize) :
    ((rangeZeroIsoEquiv u b₀).symm z).1 = ofSection4 u b₀ z.toVec.1 := (rfl)
/-- Transported normalized constant-1 unconditional basis on `ran(v_{0,0})`. -/
def basis : UnconditionalSchauderBasis ℕ ℂ
      (LinearMap.range ((matrixUnitSystem u b₀).op 0 0).toLinearMap) :=
  (UnconditionalRenorm.basis b₀.normalize).map
    (rangeZeroIsoEquiv u b₀).symm.toContinuousLinearEquiv
theorem basis_def : basis u b₀ = (UnconditionalRenorm.basis b₀.normalize).map
    (rangeZeroIsoEquiv u b₀).symm.toContinuousLinearEquiv := (rfl)
@[simp] theorem basis_apply (n : ℕ) :
    basis u b₀ n = (rangeZeroIsoEquiv u b₀).symm (UnconditionalRenorm.basis b₀.normalize n) := by
  rw [basis_def, GeneralSchauderBasis.map_apply]; rfl
@[simp] theorem basis_coord_apply (n : ℕ)
    (y : LinearMap.range ((matrixUnitSystem u b₀).op 0 0).toLinearMap) : (basis u b₀).coord n y =
      (UnconditionalRenorm.basis b₀.normalize).coord n (rangeZeroIsoEquiv u b₀ y) := by
  rw [basis_def, GeneralSchauderBasis.map_coord_apply]; rfl
theorem isNormalized_basis : (basis u b₀).IsNormalized := map_symm_isNormalized _
  (UnconditionalRenorm.isNormalized b₀.normalize (GeneralSchauderBasis.isNormalized_normalize b₀))
theorem norm_basis_multiplier_le (a : ℓ^∞(ℕ, ℂ)) : ‖(basis u b₀).multiplier a‖ ≤ ‖a‖ :=
  map_symm_norm_multiplier_le (rangeZeroIsoEquiv u b₀)
    (UnconditionalRenorm.norm_multiplier_le b₀.normalize) a
theorem norm_basis_proj_le (A : Finset ℕ) : ‖(basis u b₀).proj A‖ ≤ 1 :=
  map_symm_norm_proj_le (rangeZeroIsoEquiv u b₀) (UnconditionalRenorm.norm_proj_le b₀.normalize) A
theorem norm_basis_toSchauderBasis_proj_le (n : ℕ) :
    ‖(basis u b₀).toSchauderBasis.proj n‖ ≤ 1 := by
  rw [UnconditionalSchauderBasis.toSchauderBasis_proj]; exact norm_basis_proj_le u b₀ _
end Core
end Section4Space

universe u_univ
/-- **Equivalent constant-1 renorming on `X` (`L997`)**: existence of an equivalent Banach
space `Y` with transported matrix unit system `u.congr e` and normalized constant-1
unconditional basis `b'` on `ran((u.congr e).op 0 0)`. -/
theorem exists_section4_renorm {X : Type u_univ} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (u : MatrixUnitSystem X)
    (b₀ : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)) :
    ∃ (Y : Type u_univ) (_instN : NormedAddCommGroup Y) (_instS : NormedSpace ℂ Y)
      (_instC : CompleteSpace Y) (e : X ≃L[ℂ] Y)
      (b' : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range ((u.congr e).op 0 0).toLinearMap)),
      b'.IsNormalized ∧ (∀ a : ℓ^∞(ℕ, ℂ), ‖b'.multiplier a‖ ≤ ‖a‖) ∧
        (∀ A : Finset ℕ, ‖b'.proj A‖ ≤ 1) ∧ (∀ n : ℕ, ‖b'.toSchauderBasis.proj n‖ ≤ 1) :=
  ⟨Section4Space u b₀, inferInstance, inferInstance, inferInstance, Section4Space.equiv u b₀,
    Section4Space.basis u b₀, Section4Space.isNormalized_basis u b₀,
    Section4Space.norm_basis_multiplier_le u b₀, Section4Space.norm_basis_proj_le u b₀,
    Section4Space.norm_basis_toSchauderBasis_proj_le u b₀⟩
end Section4Renorm

section DiagAndShiftDef
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
/-- Bounded complex sequence `(r n : ℂ)` in `ℓ^∞(ℕ, ℂ)` for `r : ℕ → [0, 1]`. -/
def diagMultiplierSeq (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ (r n : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; obtain ⟨h0, h1⟩ := hr n
    simpa [Complex.norm_real, Real.norm_of_nonneg h0] using h1⟩⟩
@[simp] theorem diagMultiplierSeq_apply (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1)
    (n : ℕ) : diagMultiplierSeq r hr n = (r n : ℂ) := (rfl)
theorem norm_diagMultiplierSeq_le (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) :
    ‖diagMultiplierSeq r hr‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun n ↦ by
  obtain ⟨h0, h1⟩ := hr n; simpa [Complex.norm_real, Real.norm_of_nonneg h0] using h1
theorem norm_diagMultiplierSeq_eq_one (r : ℕ → ℝ) (hr0 : r 0 = 1)
    (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) : ‖diagMultiplierSeq r hr‖ = 1 :=
  le_antisymm (norm_diagMultiplierSeq_le r hr) <| (by simp [hr0] : (1 : ℝ) =
    ‖(diagMultiplierSeq r hr) 0‖).trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero _ 0)
section
variable {u : MatrixUnitSystem X}
  (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
  (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1)
/-- Diagonal multiplier operator $A_0 \in \mathcal{B}(X_0)$ mapping
$e_n^{(0)} \mapsto r_n e_n^{(0)}$. -/
def diagOpA0 :
    LinearMap.range (u.op 0 0).toLinearMap →L[ℂ] LinearMap.range (u.op 0 0).toLinearMap :=
  b.multiplier (diagMultiplierSeq r hr)
theorem diagOpA0_def : diagOpA0 b r hr = b.multiplier (diagMultiplierSeq r hr) := (rfl)
@[simp] theorem diagOpA0_apply_basis (j : ℕ) : diagOpA0 b r hr (b j) = (r j : ℂ) • b j := by
  rw [diagOpA0_def, UnconditionalSchauderBasis.multiplier_apply_basis, diagMultiplierSeq_apply]
@[simp] theorem diagOpA0_coord (j : ℕ) (y : LinearMap.range (u.op 0 0).toLinearMap) :
    b.coord j (diagOpA0 b r hr y) = (r j : ℂ) * b.coord j y := by
  rw [diagOpA0_def, UnconditionalSchauderBasis.coord_multiplier, diagMultiplierSeq_apply]
theorem diagOpA0_pow_eq (k : ℕ) :
    diagOpA0 b r hr ^ k = b.multiplier (diagMultiplierSeq r hr ^ k) := by induction k with
  | zero => rw [pow_zero, pow_zero, UnconditionalSchauderBasis.multiplier_one,
      ContinuousLinearMap.one_def]
  | succ k ih => rw [pow_succ, pow_succ, ih, diagOpA0_def]
                 exact (UnconditionalSchauderBasis.multiplier_mul b _ _).symm
@[simp] theorem diagOpA0_pow_apply_basis (k j : ℕ) :
    (diagOpA0 b r hr ^ k) (b j) = ((r j : ℂ) ^ k) • b j := by
  rw [diagOpA0_pow_eq, UnconditionalSchauderBasis.multiplier_apply_basis, lp.infty_coeFn_pow]
  simp
end
section
variable {u : MatrixUnitSystem X}
  {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
  (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1)
include hmul
theorem norm_diagOpA0_le : ‖diagOpA0 b r hr‖ ≤ 1 :=
  (hmul (diagMultiplierSeq r hr)).trans (norm_diagMultiplierSeq_le r hr)
theorem norm_diagOpA0_pow_le (k : ℕ) : ‖diagOpA0 b r hr ^ k‖ ≤ 1 := by
  induction k with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ k ih => rw [pow_succ, ContinuousLinearMap.mul_def]; exact
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul ih
        (norm_diagOpA0_le hmul r hr) (by positivity) zero_le_one).trans_eq (mul_one _)
end
end DiagAndShiftDef

section WeightedShift
private lemma norm_inv_two_mul_cast (n : ℕ) : ‖(((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹)‖ =
    ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹ := by
  rw [show ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹ = ((((2 * (n : ℝ) + 1) *
    (2 * (n : ℝ) + 2))⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
private lemma inv_two_mul_le_zeta (n : ℕ) :
    ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹ ≤ (2 : ℝ)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [one_div, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]; push_cast; nlinarith
private lemma hasSum_zeta_two_half_shift :
    HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) (Real.pi ^ 2 / 12) := by
  convert ((hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
    hasSum_zeta_two).mul_left (2 : ℝ)⁻¹ using 1; simp; ring
private lemma summable_inv_two_mul :
    Summable fun n : ℕ ↦ ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) inv_two_mul_le_zeta
    hasSum_zeta_two_half_shift.summable
private lemma tsum_inv_two_mul_le_pi :
    (∑' n : ℕ, ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹) ≤ Real.pi ^ 2 / 12 :=
  (summable_inv_two_mul.tsum_le_tsum inv_two_mul_le_zeta
    hasSum_zeta_two_half_shift.summable).trans_eq hasSum_zeta_two_half_shift.tsum_eq
private lemma hasSum_inv_succ_mul :
    HasSum (fun n : ℕ ↦ (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ by positivity]
  simp_rw [show ∀ i : ℕ, (((i : ℝ) + 1) * ((i : ℝ) + 2))⁻¹ = ((i : ℝ) + 1)⁻¹ -
    (((i + 1 : ℕ) : ℝ) + 1)⁻¹ from fun i ↦ by push_cast; field_simp; ring,
    Finset.sum_range_sub' (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹)]; norm_num
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
private lemma tsum_inv_two_mul_le_one :
    (∑' n : ℕ, ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹) ≤ 1 :=
  (summable_inv_two_mul.tsum_le_tsum (fun n ↦ by
    rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    hasSum_inv_succ_mul.summable).trans_eq hasSum_inv_succ_mul.tsum_eq
section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {u : MatrixUnitSystem X}
/-- Weighted shift operator (`\eqref{T:Reality}`, `L1000-1002`):
`T = ∑' n, ((2n + 1)(2n + 2))⁻¹ • blockRange0Op u (diagOpA0 b r hr) (n + 1) n`. -/
def weightedShiftOp (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) : X →L[ℂ] X :=
  ∑' n : ℕ, (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) •
    blockRange0Op u (diagOpA0 b r hr) (n + 1) n
theorem weightedShiftOp_def
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) :
    weightedShiftOp b r hr = ∑' n : ℕ, (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) •
      blockRange0Op u (diagOpA0 b r hr) (n + 1) n := (rfl)
section
variable {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
  (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1)
include hmul
private lemma norm_weightedShift_term_le (n : ℕ) :
    ‖(((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) •
      blockRange0Op u (diagOpA0 b r hr) (n + 1) n‖ ≤
      u.bound ^ 2 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹ := by
  rw [norm_smul, norm_inv_two_mul_cast, mul_comm]; exact mul_le_mul_of_nonneg_right
    ((norm_blockRange0Op_le u _ (n + 1) n).trans (mul_le_of_le_one_right (sq_nonneg _)
      (norm_diagOpA0_le hmul r hr))) (by positivity)
theorem summable_weightedShiftOp :
    Summable fun n : ℕ ↦ (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) •
      blockRange0Op u (diagOpA0 b r hr) (n + 1) n :=
  Summable.of_norm_bounded (summable_inv_two_mul.mul_left (u.bound ^ 2))
    (norm_weightedShift_term_le hmul r hr)
theorem hasSum_weightedShiftOp :
    HasSum (fun n : ℕ ↦ (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) •
      blockRange0Op u (diagOpA0 b r hr) (n + 1) n) (weightedShiftOp b r hr) :=
  (summable_weightedShiftOp hmul r hr).hasSum
theorem weightedShiftOp_apply (x : X) :
    weightedShiftOp b r hr x = ∑' n : ℕ, (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) •
      blockRange0Op u (diagOpA0 b r hr) (n + 1) n x :=
  (hasSum_apply (hasSum_weightedShiftOp hmul r hr) x).tsum_eq.symm
theorem norm_weightedShiftOp_le_pi :
    ‖weightedShiftOp b r hr‖ ≤ u.bound ^ 2 * (Real.pi ^ 2 / 12) :=
  (tsum_of_norm_bounded (summable_inv_two_mul.mul_left (u.bound ^ 2)).hasSum
    (norm_weightedShift_term_le hmul r hr)).trans <| by
    rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left tsum_inv_two_mul_le_pi (sq_nonneg _)
theorem norm_weightedShiftOp_le : ‖weightedShiftOp b r hr‖ ≤ u.bound ^ 2 :=
  (tsum_of_norm_bounded (summable_inv_two_mul.mul_left (u.bound ^ 2)).hasSum
    (norm_weightedShift_term_le hmul r hr)).trans <| by
    rw [tsum_mul_left]; exact mul_le_of_le_one_right (sq_nonneg _) tsum_inv_two_mul_le_one
end
end
end WeightedShift

section Quasinilpotency
private lemma factorial_two_mul_add_two (m : ℕ) :
    Nat.factorial (2 * m + 2) = Nat.factorial (2 * m) * ((2 * m + 1) * (2 * m + 2)) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]; ring
private lemma factorial_ratio_le_inv (n k : ℕ) (hk : 1 ≤ k) :
    (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * k) : ℝ) ≤
      ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹ := by
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (factorial_two_mul_add_two n).symm.le.trans (Nat.factorial_le (by omega))
theorem summable_factorial_ratio (k : ℕ) (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦ (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * k) : ℝ) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ factorial_ratio_le_inv n k hk)
    summable_inv_two_mul
/-- Majorant $\alpha_k = M^2 \sum_{n=0}^\infty \frac{(2n)!}{(2n+2k)!}$ (`L1025`). -/
def shiftAlpha (M : ℝ) (k : ℕ) : ℝ :=
  M ^ 2 * ∑' n : ℕ, (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * k) : ℝ)
theorem shiftAlpha_def (M : ℝ) (k : ℕ) : shiftAlpha M k =
    M ^ 2 * ∑' n : ℕ, (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * k) : ℝ) := (rfl)
theorem shiftAlpha_succ_le (M : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    shiftAlpha M (k + 1) ≤ shiftAlpha M k / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by
  rw [shiftAlpha_def, shiftAlpha_def, mul_div_assoc, ← tsum_div_const]
  refine mul_le_mul_of_nonneg_left ((summable_factorial_ratio (k + 1)
    (Nat.le_succ_of_le hk)).tsum_le_tsum (fun n ↦ ?_)
    ((summable_factorial_ratio k hk).div_const _)) (sq_nonneg M)
  rw [show (Nat.factorial (2 * n + 2 * (k + 1)) : ℝ) = (Nat.factorial (2 * n + 2 * k) : ℝ) *
    ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 2)) by exact_mod_cast
      (by simpa [mul_add, add_assoc] using factorial_two_mul_add_two (n + k)),
    div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) n]
theorem shiftAlpha_le (M : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    shiftAlpha M k ≤ 2 * shiftAlpha M 1 / (Nat.factorial (2 * k) : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.factorial]
  | succ k hk ih => exact (shiftAlpha_succ_le M hk).trans <| (div_le_div_of_nonneg_right ih
    (by positivity)).trans_eq (by rw [div_div]; congr 1; exact_mod_cast
      (factorial_two_mul_add_two k).symm)
section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {u : MatrixUnitSystem X}
  {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
  (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1)
include hmul
private lemma norm_weightedShift_pow_term_le {k : ℕ} (n : ℕ) :
    ‖((Nat.factorial (2 * n) : ℂ) / (Nat.factorial (2 * n + 2 * k) : ℂ)) •
      blockRange0Op u (diagOpA0 b r hr ^ k) (n + k) n‖ ≤
      u.bound ^ 2 * ((Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * k) : ℝ)) := by
  rw [norm_smul, norm_div, Complex.norm_natCast, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_blockRange0Op_le u _ (n + k) n).trans
    (mul_le_of_le_one_right (sq_nonneg _) (norm_diagOpA0_pow_le hmul r hr k))) (by positivity)
private lemma summable_weightedShift_pow_terms {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦ ((Nat.factorial (2 * n) : ℂ) / (Nat.factorial (2 * n + 2 * k) : ℂ)) •
      blockRange0Op u (diagOpA0 b r hr ^ k) (n + k) n :=
  Summable.of_norm_bounded ((summable_factorial_ratio k hk).mul_left (u.bound ^ 2))
    (norm_weightedShift_pow_term_le hmul r hr)
/-- Explicit series formula for powers $T^k$ ($k \ge 1$) of `weightedShiftOp` (`L1021`). -/
theorem weightedShiftOp_pow_eq {k : ℕ} (hk : 1 ≤ k) :
    weightedShiftOp b r hr ^ k = ∑' n : ℕ,
      ((Nat.factorial (2 * n) : ℂ) / (Nat.factorial (2 * n + 2 * k) : ℂ)) •
        blockRange0Op u (diagOpA0 b r hr ^ k) (n + k) n := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one, pow_one, weightedShiftOp_def]; refine tsum_congr fun n ↦ ?_; congr 1
    rw [show (Nat.factorial (2 * n + 2 * 1) : ℂ) = (Nat.factorial (2 * n) : ℂ) *
      ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2)) by exact_mod_cast factorial_two_mul_add_two n,
      div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  | succ k hk ih =>
    rw [pow_succ _ k, ← ((hasSum_weightedShiftOp hmul r hr).mul_left _).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [ih, ← ((summable_weightedShift_pow_terms hmul r hr hk).hasSum.mul_right _).tsum_eq,
      tsum_eq_single (n + 1) fun m hm ↦ by simp [ContinuousLinearMap.mul_def, blockRange0Op_comp,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm], smul_mul_smul_comm,
      ContinuousLinearMap.mul_def, blockRange0Op_comp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ← ContinuousLinearMap.mul_def, ← pow_succ, show n + 1 + k = n + (k + 1) by omega]
    congr 1; rw [show 2 * (n + 1) + 2 * k = 2 * n + 2 * (k + 1) by omega, show
      (Nat.factorial (2 * (n + 1)) : ℂ) = (Nat.factorial (2 * n) : ℂ) * ((2 * (n : ℂ) + 1) *
      (2 * (n : ℂ) + 2)) by exact_mod_cast (by simpa [mul_add] using factorial_two_mul_add_two n)]
    field_simp [(by exact_mod_cast Nat.succ_ne_zero (2 * n) : (2 * (n : ℂ) + 1) ≠ 0),
      (by exact_mod_cast Nat.succ_ne_zero (2 * n + 1) : (2 * (n : ℂ) + 2) ≠ 0)]
theorem norm_weightedShiftOp_pow_le_alpha {k : ℕ} (hk : 1 ≤ k) :
    ‖weightedShiftOp b r hr ^ k‖ ≤ shiftAlpha u.bound k := by
  rw [weightedShiftOp_pow_eq hmul r hr hk, shiftAlpha_def, ← tsum_mul_left]
  exact tsum_of_norm_bounded ((summable_factorial_ratio k hk).mul_left (u.bound ^ 2)).hasSum
    (norm_weightedShift_pow_term_le hmul r hr)
theorem norm_weightedShiftOp_pow_le_factorial {k : ℕ} (hk : 1 ≤ k) :
    ‖weightedShiftOp b r hr ^ k‖ ≤ 2 * u.bound ^ 2 / (Nat.factorial (2 * k) : ℝ) :=
  (norm_weightedShiftOp_pow_le_alpha hmul r hr hk).trans <| (shiftAlpha_le u.bound hk).trans <| by
    gcongr; rw [shiftAlpha_def]; exact (mul_le_mul_of_nonneg_left
      (((summable_factorial_ratio 1 le_rfl).tsum_le_tsum (fun n ↦ factorial_ratio_le_inv n 1
        le_rfl) summable_inv_two_mul).trans tsum_inv_two_mul_le_one)
      (sq_nonneg _)).trans_eq (mul_one _)
/-- **Lemma `\ref{T:quani}` (`L1004-1039`)**: `weightedShiftOp b r hr` is quasinilpotent. -/
theorem isQuasinilpotent_weightedShiftOp : IsQuasinilpotent (weightedShiftOp b r hr) := by
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow]; set C : ℝ := max 1 (2 * u.bound ^ 2)
  have hC1 : 1 ≤ C := le_max_left _ _; have hC0 : 0 < C := zero_lt_one.trans_le hC1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))) (Eventually.of_forall fun _ ↦ Real.rpow_nonneg
      (norm_nonneg _) _) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hkfac : ((k + 1 : ℕ) : ℝ) ^ k ≤ (Nat.factorial (2 * k) : ℝ) := by
    exact_mod_cast ((Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right ((k + 1) ^ k)
      (Nat.succ_le_of_lt (Nat.factorial_pos k)))).trans
      (by simpa [two_mul] using Nat.factorial_mul_pow_le_factorial (m := k) (n := k))
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) ((norm_weightedShiftOp_pow_le_factorial hmul r
    hr hk).trans <| (div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans <|
      div_le_div_of_nonneg_left hC0.le (by positivity) hkfac) (inv_nonneg.mpr (Nat.cast_nonneg k))
  rw [Real.div_rpow hC0.le (by positivity), Real.pow_rpow_inv_natCast (by positivity) (by omega),
    Nat.cast_add, Nat.cast_one] at hrpow
  exact hrpow.trans (div_le_div_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hC1
    (inv_le_one_of_one_le₀ (by exact_mod_cast hk))).trans_eq (Real.rpow_one C)) (by positivity))
theorem spectralRadius_weightedShiftOp_eq_zero :
    spectralRadius ℂ (weightedShiftOp b r hr) = 0 :=
  isQuasinilpotent_iff_spectralRadius_eq_zero.mp (isQuasinilpotent_weightedShiftOp hmul r hr)
theorem isQuasinilpotentOp_weightedShiftOp [Nontrivial X] :
    IsQuasinilpotentOp (weightedShiftOp b r hr) :=
  isQuasinilpotentOp_iff_isQuasinilpotent.mpr (isQuasinilpotent_weightedShiftOp hmul r hr)
private lemma summable_resolvent_weightedShift_shift {lam : ℂ} (hlam : lam ≠ 0) :
    Summable fun k : ℕ ↦ ‖(lam ^ (k + 2))⁻¹ • weightedShiftOp b r hr ^ (k + 1)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (((summable_nat_add_iff
    1).mpr (Real.summable_pow_div_factorial ‖lam‖⁻¹)).mul_left (‖lam‖⁻¹ * (2 * u.bound ^ 2)))
  rw [norm_smul, norm_inv, Complex.norm_pow, pow_succ', mul_inv, ← inv_pow, mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_weightedShiftOp_pow_le_factorial hmul r hr (Nat.le_add_left 1 k)).trans
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_le.mpr (Nat.factorial_le (by omega : k + 1 ≤ 2 * (k + 1))))))
    (by positivity)) (by positivity)).trans_eq (by ring)
theorem summable_resolvent_weightedShiftOp {lam : ℂ} (hlam : lam ≠ 0) :
    Summable fun k : ℕ ↦ (lam ^ (k + 1))⁻¹ • (weightedShiftOp b r hr) ^ k :=
  (summable_nat_add_iff 1).mp (summable_resolvent_weightedShift_shift hmul r hr hlam).of_norm
theorem hasSum_resolvent_weightedShiftOp {lam : ℂ} (hlam : lam ≠ 0) :
    HasSum (fun k : ℕ ↦ (lam ^ (k + 1))⁻¹ • (weightedShiftOp b r hr) ^ k)
      (resolvent (weightedShiftOp b r hr) lam) := by
  set T := weightedShiftOp b r hr; let A : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) lam - T
  have hs : Summable fun k : ℕ ↦ (lam ^ (k + 1))⁻¹ • T ^ k :=
    summable_resolvent_weightedShiftOp hmul r hr hlam
  have htend : Tendsto (fun N : ℕ ↦ (lam ^ N)⁻¹ • T ^ N) atTop (𝓝 0) := by
    simpa [smul_smul, pow_succ, mul_inv, mul_inv_cancel_left₀ hlam] using
      hs.tendsto_atTop_zero.const_smul lam
  have hAS : A * (∑' k : ℕ, (lam ^ (k + 1))⁻¹ • T ^ k) = 1 := tendsto_nhds_unique
    (hs.hasSum.mul_left A).tendsto_sum_nat <| by
      simp_rw [show ∀ k : ℕ, A * ((lam ^ (k + 1))⁻¹ • T ^ k) = (lam ^ k)⁻¹ • T ^ k -
        (lam ^ (k + 1))⁻¹ • T ^ (k + 1) from fun k ↦ by
        dsimp [A]; rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_smul_comm, one_mul,
          mul_smul_comm, ← pow_succ', pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hlam,
          one_mul], Finset.sum_range_sub' (fun k : ℕ ↦ (lam ^ k)⁻¹ • T ^ k), pow_zero, inv_one,
        one_smul]; simpa using tendsto_const_nhds.sub htend
  have hunit : IsUnit A := (isQuasinilpotent_weightedShiftOp hmul r hr).isUnit_smul_sub hlam
  exact (by rw [spectrum.resolvent_eq hunit, ← mul_one (↑hunit.unit⁻¹ : X →L[ℂ] X), ← hAS,
    ← mul_assoc]; simp : resolvent T lam = ∑' k : ℕ, (lam ^ (k + 1))⁻¹ • T ^ k) ▸ hs.hasSum
theorem resolvent_weightedShiftOp_eq_tsum {lam : ℂ} (hlam : lam ≠ 0) :
    resolvent (weightedShiftOp b r hr) lam =
      ∑' k : ℕ, (lam ^ (k + 1))⁻¹ • (weightedShiftOp b r hr) ^ k :=
  (hasSum_resolvent_weightedShiftOp hmul r hr hlam).tsum_eq.symm
end
end Quasinilpotency

section ResolventUpperBound
private lemma real_hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
    (Real.summable_pow_div_factorial x).hasSum
private lemma summable_pow_div_fac_odd (x : ℝ) :
    Summable fun k : ℕ ↦ x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) :=
  (real_hasSum_pow_div_factorial x).summable.comp_injective
    fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega
private lemma summable_pow_div_fac_even_succ (x : ℝ) :
    Summable fun k : ℕ ↦ x ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) := by
  simpa [mul_add] using (summable_nat_add_iff 1).mpr
    ((real_hasSum_pow_div_factorial x).summable.comp_injective (mul_right_injective₀ two_ne_zero))
private lemma two_mul_add_two_factorial_bound (A b : ℕ) : (A + 1) * (A + 2) * Nat.factorial A *
    Nat.factorial (b + 2) ≤ 2 * Nat.factorial (A + (b + 2)) := by induction b with
  | zero => rw [Nat.zero_add, Nat.factorial_two, show A + 2 = (A + 1) + 1 by rfl,
      Nat.factorial_succ, Nat.factorial_succ]; nlinarith
  | succ b ih =>
    rw [show b + 1 + 2 = (b + 2) + 1 by omega, show A + (b + 1 + 2) = (A + (b + 2)) + 1 by omega,
      Nat.factorial_succ (b + 2), Nat.factorial_succ (A + (b + 2))]
    nlinarith [show b + 3 ≤ A + b + 3 by omega]
private lemma tsum_factorial_tail_le (k : ℕ) :
    ∑' n : ℕ, (Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * (k + 1)) : ℝ) ≤
      2 / (Nat.factorial (2 * (k + 1)) : ℝ) := by
  rw [(summable_factorial_ratio (k + 1) (Nat.le_add_left 1 k)).tsum_eq_zero_add]
  simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, Nat.zero_add]
  have hterm : ∀ n : ℕ, (Nat.factorial (2 * (n + 1)) : ℝ) / (Nat.factorial (2 * (n + 1) +
      2 * (k + 1)) : ℝ) ≤ (2 * ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 * ((n + 1 : ℕ) : ℝ) +
      2))⁻¹) / (Nat.factorial (2 * (k + 1)) : ℝ) := fun n ↦ by
    rw [← div_eq_mul_inv 2, div_div, div_le_div_iff₀ (by positivity) (by positivity),
      show 2 * (n + 1) + 2 * (k + 1) = 2 * (n + 1) + (2 * k + 2) by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega]
    norm_cast; rw [← mul_assoc, mul_comm (Nat.factorial (2 * (n + 1)))]
    exact two_mul_add_two_factorial_bound (2 * (n + 1)) (2 * k)
  have hs1 := (summable_nat_add_iff 1).mpr summable_inv_two_mul
  have htail := (((summable_nat_add_iff 1).mpr (summable_factorial_ratio (k + 1)
    (Nat.le_add_left 1 k))).tsum_le_tsum hterm ((hs1.mul_left 2).div_const _)).trans_eq
    tsum_div_const |>.trans <| div_le_div_of_nonneg_right (((hs1.mul_left 2).tsum_le_tsum
      (fun n ↦ by rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      hasSum_inv_succ_mul.summable).trans_eq hasSum_inv_succ_mul.tsum_eq) (Nat.cast_nonneg _)
  refine (add_le_add le_rfl htail).trans_eq ?_; ring
private lemma exp_series_even_odd_bounds (x : ℝ) (hx : 0 ≤ x) :
    (∑' k : ℕ, x ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) ≤ Real.exp x) ∧
    (∑' k : ℕ, (x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) +
      x ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ)) ≤ Real.exp x) := by
  have he := (real_hasSum_pow_div_factorial x).summable.comp_injective
    (mul_right_injective₀ two_ne_zero)
  have ho := summable_pow_div_fac_odd x; have hes := summable_pow_div_fac_even_succ x
  have htot := (tsum_even_add_odd (f := fun m : ℕ ↦ x ^ m / (Nat.factorial m : ℝ)) he ho).trans
    (real_hasSum_pow_div_factorial x).tsum_eq
  have he_split : (∑' k : ℕ, x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) = 1 +
      ∑' k : ℕ, x ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) := by
    simpa [mul_add] using he.tsum_eq_zero_add
  have hodd : 0 ≤ ∑' k : ℕ, x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) :=
    tsum_nonneg fun _ ↦ by positivity
  rw [ho.tsum_add hes]; exact ⟨by linarith, by linarith⟩
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {u : MatrixUnitSystem X}
/-- **Lemma `\ref{S4:lnorm}` (`L1041-1123`)**: Resolvent upper bound for `weightedShiftOp` for
every nonzero $\lambda \in \mathbb{C}$. -/
theorem norm_resolvent_weightedShiftOp_le
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {lam : ℂ} (hlam : lam ≠ 0) :
    ‖resolvent (weightedShiftOp b r hr) lam‖ ≤
      ‖lam‖⁻¹ + u.bound ^ 2 * ‖lam‖⁻¹ * Real.exp (1 / Real.sqrt ‖lam‖) +
        u.bound ^ 2 / ((Real.sqrt ‖lam‖ + 1) * ‖lam‖) * Real.exp (1 / Real.sqrt ‖lam‖) := by
  set T := weightedShiftOp b r hr; have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  set x : ℝ := 1 / Real.sqrt ‖lam‖
  have hs_shift := summable_resolvent_weightedShift_shift hmul r hr hlam
  have hsplit : resolvent T lam = lam⁻¹ • (1 : X →L[ℂ] X) + ∑' k : ℕ, (lam ^ (k + 2))⁻¹ •
      T ^ (k + 1) := by
    simpa [T, pow_zero, pow_one, add_assoc] using (resolvent_weightedShiftOp_eq_tsum hmul r hr
      hlam).trans (summable_resolvent_weightedShiftOp hmul r hr hlam).tsum_eq_zero_add
  let a₀ : ℕ → ℝ := fun k ↦ u.bound ^ 2 * ‖lam‖⁻¹ * (x ^ (2 * (k + 1)) /
    (Nat.factorial (2 * (k + 1)) : ℝ))
  let a₁ : ℕ → ℝ := fun k ↦ (u.bound ^ 2 / ((Real.sqrt ‖lam‖ + 1) * ‖lam‖)) * (x ^ (2 * k + 1) /
    (Nat.factorial (2 * k + 1) : ℝ) + x ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ))
  have ha₀_sum : Summable a₀ := (summable_pow_div_fac_even_succ x).mul_left _
  have ha₁_sum : Summable a₁ :=
    ((summable_pow_div_fac_odd x).add (summable_pow_div_fac_even_succ x)).mul_left _
  have hterm_bd : ∀ k : ℕ, ‖(lam ^ (k + 2))⁻¹ • T ^ (k + 1)‖ ≤ a₀ k + a₁ k := fun k ↦ by
    have hx_pow : x ^ (2 * (k + 1)) = ‖lam‖⁻¹ ^ (k + 1) := by
      rw [pow_mul]; simp [x, Real.sq_sqrt hlam_pos.le]
    have hx_odd : x ^ (2 * k + 1) = Real.sqrt ‖lam‖ * ‖lam‖⁻¹ ^ (k + 1) := by
      have hx2 : x ^ (2 * k + 1) * x = ‖lam‖⁻¹ ^ (k + 1) := by rw [← hx_pow, ← pow_succ]; rfl
      rw [← hx2, mul_comm _ x, ← mul_assoc]; dsimp [x]
      rw [mul_one_div_cancel (Real.sqrt_pos.mpr hlam_pos).ne', one_mul]
    have ha₁_ge : u.bound ^ 2 * ‖lam‖⁻¹ ^ (k + 2) / (Nat.factorial (2 * (k + 1)) : ℝ) ≤ a₁ k :=
      (mul_le_mul_of_nonneg_left (by
        rw [add_mul, one_mul, hx_odd, hx_pow, mul_div_assoc]; gcongr; omega :
          (Real.sqrt ‖lam‖ + 1) * (‖lam‖⁻¹ ^ (k + 1) / (Nat.factorial (2 * (k + 1)) : ℝ)) ≤
          x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) + x ^ (2 * (k + 1)) /
          (Nat.factorial (2 * (k + 1)) : ℝ)) (by positivity)).trans_eq' <| by
        simp only [show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one, inv_pow]
        field_simp [(by positivity : Real.sqrt ‖lam‖ + 1 ≠ 0), hlam_pos.ne']
    have hpow_bd : ‖T ^ (k + 1)‖ ≤ u.bound ^ 2 * (2 / (Nat.factorial (2 * (k + 1)) : ℝ)) :=
      (norm_weightedShiftOp_pow_le_alpha hmul r hr (Nat.le_add_left 1 k)).trans <| by
        simpa [T, shiftAlpha_def, add_comm 1 k] using
          mul_le_mul_of_nonneg_left (tsum_factorial_tail_le k) (sq_nonneg _)
    rw [norm_smul, norm_inv, Complex.norm_pow, ← inv_pow]
    exact ((mul_le_mul_of_nonneg_left hpow_bd (by positivity)).trans_eq (by
      simp only [a₀, hx_pow, show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]; ring)).trans
      (add_le_add le_rfl ha₁_ge)
  have ⟨hb₀, hb₁⟩ := exp_series_even_odd_bounds x (by positivity)
  have hsum0 : ∑' k, a₀ k ≤ u.bound ^ 2 * ‖lam‖⁻¹ * Real.exp x := by
    dsimp [a₀]; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb₀ (by positivity)
  have hsum1 : ∑' k, a₁ k ≤ u.bound ^ 2 / ((Real.sqrt ‖lam‖ + 1) * ‖lam‖) * Real.exp x := by
    dsimp [a₁]; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb₁ (by positivity)
  have hle : ‖resolvent T lam‖ ≤ ‖lam‖⁻¹ + (∑' k, a₀ k + ∑' k, a₁ k) :=
    ((hsplit ▸ norm_add_le _ _).trans (add_le_add ((norm_smul_le lam⁻¹ (1 : X →L[ℂ] X)).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans_eq
        (norm_inv lam)) (norm_tsum_le_tsum_norm hs_shift))).trans <| add_le_add le_rfl
      ((hs_shift.tsum_le_tsum hterm_bd (ha₀_sum.add ha₁_sum)).trans_eq
        (ha₀_sum.tsum_add ha₁_sum))
  linarith
end ResolventUpperBound

section BiorthogonalAndVectorResolvent
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {u : MatrixUnitSystem X}
private lemma bound_pos_of_basis
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)) :
    0 < u.bound :=
  have : Nontrivial X :=
    let ⟨y, hy⟩ := @exists_ne _ b.nontrivial_of_nonempty 0; ⟨⟨y.1, 0, Subtype.coe_ne_coe.mpr hy⟩⟩
  zero_lt_one.trans_le u.one_le_bound
private lemma norm_coord_le_two
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hproj : ∀ m : ℕ, ‖b.toSchauderBasis.proj m‖ ≤ 1)
    (j : ℕ) (y : LinearMap.range (u.op 0 0).toLinearMap) : ‖b.coord j y‖ ≤ 2 * ‖y‖ := by
  have hp : ∀ k, ‖b.toSchauderBasis.proj k y‖ ≤ ‖y‖ := fun k ↦
    ((b.toSchauderBasis.proj k).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg y) (hproj k))
  rw [← one_mul ‖b.coord j y‖, ← (GeneralSchauderBasis.isNormalized_iff.mp hb) j, mul_comm,
    ← norm_smul, ← show b.toSchauderBasis.proj (j + 1) y - b.toSchauderBasis.proj j y =
      b.coord j y • b j by simp [Finset.sum_range_succ]]
  exact (norm_sub_le _ _).trans (by linarith [hp (j + 1), hp j])
section
variable (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
/-- Shifted basis vector $e_j^{(m)} = u_{m,0} e_j^{(0)} \in X$. -/
def basisVec (m j : ℕ) : X := u.op m 0 (b j).1
theorem basisVec_def (m j : ℕ) : basisVec b m j = u.op m 0 (b j).1 := (rfl)
@[simp] theorem basisVec_zero (j : ℕ) : basisVec b 0 j = (b j).1 := by
  rcases (b j).2 with ⟨z, hz⟩; change u.op 0 0 (b j).1 = (b j).1; rw [← hz]; simp
@[simp] theorem op_basisVec (k l m j : ℕ) :
    u.op k l (basisVec b m j) = if l = m then basisVec b k j else 0 := by
  rw [basisVec_def, u.op_op_apply]; rfl
theorem basisVec_ne_zero (m j : ℕ) : basisVec b m j ≠ 0 := fun h0 ↦ by
  have h : u.op 0 m (basisVec b m j) = (b j).1 := by simp
  rw [h0, map_zero] at h; exact b.ne_zero j (Subtype.ext h.symm)
end
section
variable {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
  (hb : b.IsNormalized)
include hb
theorem norm_basisVec_le (m j : ℕ) : ‖basisVec b m j‖ ≤ u.bound :=
  ((u.op m 0).le_opNorm _).trans <| (mul_le_mul (u.norm_op_le_bound m 0)
    ((GeneralSchauderBasis.isNormalized_iff.mp hb) j).le (norm_nonneg _)
    u.bound_nonneg).trans_eq (mul_one _)
theorem norm_basisVec_zero (j : ℕ) : ‖basisVec b 0 j‖ = 1 := by
  rw [basisVec_zero]; exact (GeneralSchauderBasis.isNormalized_iff.mp hb) j
theorem norm_basisVec_ge_inv_bound (m j : ℕ) : u.bound⁻¹ ≤ ‖basisVec b m j‖ := by
  rw [inv_le_iff_one_le_mul₀ (bound_pos_of_basis b),
    ← (GeneralSchauderBasis.isNormalized_iff.mp hb) j]
  exact (by change ‖(b j).1‖ ≤ ‖u.op 0 m (basisVec b m j)‖; simp : ‖b j‖ ≤
    ‖u.op 0 m (basisVec b m j)‖).trans <| ((u.op 0 m).le_opNorm _).trans <| by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (u.norm_op_le_bound 0 m) (norm_nonneg _)
end
section
variable (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
/-- Biorthogonal coordinate functional $f_j^{(n)}(x) = \phi_j(u_{0, n} x)$ (`L1138`). -/
def coordFunctional (j n : ℕ) : StrongDual ℂ X :=
  (b.coord j).comp ((projRange0 u).comp (u.op 0 n))
theorem coordFunctional_def (j n : ℕ) :
    coordFunctional b j n = (b.coord j).comp ((projRange0 u).comp (u.op 0 n)) := (rfl)
@[simp] theorem coordFunctional_apply (j n : ℕ) (x : X) :
    coordFunctional b j n x = b.coord j (projRange0 u (u.op 0 n x)) := (rfl)
theorem coordFunctional_basisVec (j n m i : ℕ) :
    coordFunctional b j n (basisVec b m i) = if n = m ∧ j = i then (1 : ℂ) else 0 := by
  rw [coordFunctional_apply, basisVec_def, projRange0_op_zero_op_zero]
  by_cases hnm : n = m <;> by_cases hji : j = i <;> simp [hnm, hji, b.ortho]
end
theorem norm_coordFunctional_le
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hproj : ∀ m : ℕ, ‖b.toSchauderBasis.proj m‖ ≤ 1)
    (j n : ℕ) : ‖coordFunctional b j n‖ ≤ 2 * u.bound :=
  ContinuousLinearMap.opNorm_le_bound _ (by have := u.bound_nonneg; positivity) fun x ↦ by
    have hp : ‖projRange0 u (u.op 0 n x)‖ = ‖u.op 0 n x‖ := by
      change ‖((projRange0 u (u.op 0 n x) : _) : X)‖ = _; simp
    exact (coordFunctional_apply b j n x ▸ hp ▸ norm_coord_le_two hb hproj j _).trans
      (by nlinarith [((u.op 0 n).le_opNorm x).trans <|
        mul_le_mul_of_nonneg_right (u.norm_op_le_bound 0 n) (norm_nonneg x)])
/-- Lower-bound functional $\varphi_j^{(m)} = \sum_{n=0}^\infty \frac{f_j^{(n+m)}}{(2n+1)(2n+2)}$
(`L1144`). -/
def lowerBoundFunctional
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
    (m j : ℕ) : StrongDual ℂ X :=
  ∑' n : ℕ, (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) • coordFunctional b j (n + m)
theorem lowerBoundFunctional_def
    (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)) (m j : ℕ) :
    lowerBoundFunctional b m j = ∑' n : ℕ, (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) •
      coordFunctional b j (n + m) := (rfl)
section
variable {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
  (hb : b.IsNormalized) (hproj : ∀ m : ℕ, ‖b.toSchauderBasis.proj m‖ ≤ 1)
include hb hproj
private lemma norm_lowerBound_term_le (m j n : ℕ) :
    ‖(((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) • coordFunctional b j (n + m)‖ ≤
      (2 * u.bound) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))⁻¹ := by
  rw [norm_smul, norm_inv_two_mul_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_coordFunctional_le hb hproj j (n + m)) (by positivity)
theorem summable_lowerBoundFunctional (m j : ℕ) : Summable fun n : ℕ ↦
    (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) • coordFunctional b j (n + m) :=
  Summable.of_norm_bounded (summable_inv_two_mul.mul_left (2 * u.bound))
    (norm_lowerBound_term_le hb hproj m j)
theorem hasSum_lowerBoundFunctional (m j : ℕ) : HasSum (fun n : ℕ ↦
    (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) • coordFunctional b j (n + m))
    (lowerBoundFunctional b m j) := (summable_lowerBoundFunctional hb hproj m j).hasSum
theorem lowerBoundFunctional_apply (m j : ℕ) (x : X) : lowerBoundFunctional b m j x =
    ∑' n : ℕ, (((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))⁻¹) * coordFunctional b j (n + m) x := by
  simpa [smul_eq_mul] using
    (hasSum_apply (hasSum_lowerBoundFunctional hb hproj m j) x).tsum_eq.symm
theorem norm_lowerBoundFunctional_le_pi (m j : ℕ) :
    ‖lowerBoundFunctional b m j‖ ≤ u.bound * (Real.pi ^ 2 / 6) :=
  (tsum_of_norm_bounded (summable_inv_two_mul.mul_left (2 * u.bound)).hasSum
    (norm_lowerBound_term_le hb hproj m j)).trans <| by
    rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left tsum_inv_two_mul_le_pi
      (mul_nonneg zero_le_two u.bound_nonneg)).trans_eq (by ring)
theorem norm_lowerBoundFunctional_le (m j : ℕ) : ‖lowerBoundFunctional b m j‖ ≤ 2 * u.bound :=
  (tsum_of_norm_bounded (summable_inv_two_mul.mul_left (2 * u.bound)).hasSum
    (norm_lowerBound_term_le hb hproj m j)).trans <| by
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (mul_nonneg zero_le_two u.bound_nonneg) tsum_inv_two_mul_le_one
theorem lowerBoundFunctional_basisVec_add (m j k : ℕ) :
    lowerBoundFunctional b m j (basisVec b (k + m) j) =
      (((2 * (k : ℂ) + 1) * (2 * (k : ℂ) + 2))⁻¹) := by
  rw [lowerBoundFunctional_apply hb hproj, tsum_eq_single k (fun n hn ↦ by
    rw [coordFunctional_basisVec]; split_ifs with h1 <;> [exact absurd (by omega) hn; simp]),
    coordFunctional_basisVec]; simp
theorem lowerBoundFunctional_basisVec_self (m j : ℕ) :
    lowerBoundFunctional b m j (basisVec b m j) = (2 : ℂ)⁻¹ := by
  simpa using lowerBoundFunctional_basisVec_add hb hproj m j 0
theorem lowerBoundFunctional_basisVec_self_eq_half (m j : ℕ) :
    lowerBoundFunctional b m j (basisVec b m j) = 1 / 2 := by
  rw [lowerBoundFunctional_basisVec_self hb hproj m j, one_div]
theorem lowerBoundFunctional_basisVec_ne {m j l i : ℕ} (hne : i ≠ j ∨ l < m) :
    lowerBoundFunctional b m j (basisVec b l i) = 0 := by
  rw [lowerBoundFunctional_apply hb hproj, tsum_congr fun n ↦ ?_, tsum_zero]
  rw [coordFunctional_basisVec]
  split_ifs with h1 <;> [exact absurd h1.2 (by rcases hne with h | h <;> omega); simp]
theorem lowerBoundFunctional_ne_zero (m j : ℕ) : lowerBoundFunctional b m j ≠ 0 := fun h0 ↦ by
  have := congrArg (fun f : StrongDual ℂ X ↦ f (basisVec b m j)) h0
  rw [lowerBoundFunctional_basisVec_self hb hproj] at this; norm_num at this
theorem norm_lowerBoundFunctional_pos (m j : ℕ) : 0 < ‖lowerBoundFunctional b m j‖ :=
  norm_pos_iff.mpr (lowerBoundFunctional_ne_zero hb hproj m j)
end
section
variable [CompleteSpace X]
  {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
  (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1)
include hmul
theorem weightedShiftOp_pow_basisVec (m j k : ℕ) :
    (weightedShiftOp b r hr ^ k) (basisVec b m j) =
      (((Nat.factorial (2 * m) : ℂ) * (r j : ℂ) ^ k /
        (Nat.factorial (2 * k + 2 * m) : ℂ)) • basisVec b (k + m) j) := by
  rcases k with _ | k; · simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  rw [weightedShiftOp_pow_eq hmul r hr (Nat.le_add_left 1 k), ← (hasSum_apply
    (summable_weightedShift_pow_terms hmul r hr (Nat.le_add_left 1 k)).hasSum _).tsum_eq,
    tsum_eq_single m fun n hn ↦ by simp [basisVec_def, u.op_op_apply, hn]]
  simp only [smul_apply, blockRange0Op_apply, basisVec_def,
    (by simpa using projRange0_op_zero_op_zero u m m (b j) : projRange0 u (u.op 0 m (u.op m 0
      (b j).1)) = b j), diagOpA0_pow_apply_basis, SetLike.val_smul, map_smul, smul_smul,
    show m + (k + 1) = k + 1 + m by omega,
    show 2 * m + 2 * (k + 1) = 2 * (k + 1) + 2 * m by omega]
  congr 1; ring
theorem hasSum_resolvent_basisVec {lam : ℂ} (hlam : lam ≠ 0) (m j : ℕ) :
    HasSum (fun k : ℕ ↦ ((Nat.factorial (2 * m) : ℂ) * (r j : ℂ) ^ k /
        ((Nat.factorial (2 * k + 2 * m) : ℂ) * lam ^ (k + 1))) • basisVec b (k + m) j)
      (resolvent (weightedShiftOp b r hr) lam (basisVec b m j)) :=
  (hasSum_apply (hasSum_resolvent_weightedShiftOp hmul r hr hlam) _).congr_fun fun k ↦ by
    rw [smul_apply, weightedShiftOp_pow_basisVec hmul r hr, smul_smul]; congr 1; ring
theorem resolvent_basisVec_eq_tsum {lam : ℂ} (hlam : lam ≠ 0) (m j : ℕ) :
    resolvent (weightedShiftOp b r hr) lam (basisVec b m j) =
      ∑' k : ℕ, ((Nat.factorial (2 * m) : ℂ) * (r j : ℂ) ^ k /
        ((Nat.factorial (2 * k + 2 * m) : ℂ) * lam ^ (k + 1))) • basisVec b (k + m) j :=
  (hasSum_resolvent_basisVec hmul r hr hlam m j).tsum_eq.symm
theorem resolvent_basisVec_eq_of_r_eq_zero {lam : ℂ} (hlam : lam ≠ 0) {m j : ℕ} (hrj : r j = 0) :
    resolvent (weightedShiftOp b r hr) lam (basisVec b m j) = lam⁻¹ • basisVec b m j := by
  rw [resolvent_basisVec_eq_tsum hmul r hr hlam m j, tsum_eq_single 0 fun k hk ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨s, rfl⟩; simp [hrj]]
  simp only [mul_zero, zero_add, pow_zero, mul_one, pow_one]; congr 1
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), hlam]
theorem coordFunctional_resolvent_basisVec {lam : ℂ} (hlam : lam ≠ 0) (m j k : ℕ) :
    coordFunctional b j (k + m) (resolvent (weightedShiftOp b r hr) lam (basisVec b m j)) =
      (Nat.factorial (2 * m) : ℂ) * (r j : ℂ) ^ k /
        ((Nat.factorial (2 * k + 2 * m) : ℂ) * lam ^ (k + 1)) := by
  rw [show coordFunctional b j (k + m) _ = ∑' s : ℕ, coordFunctional b j (k + m) _ from
    ((hasSum_resolvent_basisVec hmul r hr hlam m j).map (coordFunctional b j
      (k + m)).toAddMonoidHom (coordFunctional b j (k + m)).continuous).tsum_eq.symm,
    tsum_eq_single k (fun s hs ↦ by
      rw [map_smul, coordFunctional_basisVec]; split_ifs with h1 <;> [omega; simp]),
    map_smul, coordFunctional_basisVec]; simp
theorem coordFunctional_resolvent_basisVec_zero (hr0 : r 0 = 1) {lam : ℂ} (hlam : lam ≠ 0)
    (k : ℕ) : coordFunctional b 0 k (resolvent (weightedShiftOp b r hr) lam (basisVec b 0 0)) =
      ((Nat.factorial (2 * k) : ℂ) * lam ^ (k + 1))⁻¹ := by
  simpa [hr0, Nat.factorial_zero, one_div] using
    coordFunctional_resolvent_basisVec hmul r hr hlam 0 0 k
end
variable [CompleteSpace X]
theorem norm_resolvent_basisVec_ge_of_r_eq_zero
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {lam : ℂ} (hlam : lam ≠ 0)
    {m j : ℕ} (hrj : r j = 0) :
    (u.bound * ‖lam‖)⁻¹ ≤ ‖resolvent (weightedShiftOp b r hr) lam (basisVec b m j)‖ := by
  rw [resolvent_basisVec_eq_of_r_eq_zero hmul r hr hlam hrj, norm_smul, norm_inv, mul_inv,
    mul_comm u.bound⁻¹ _]
  exact mul_le_mul_of_nonneg_left (norm_basisVec_ge_inv_bound hb m j) (by positivity)
theorem hasSum_lowerBoundFunctional_resolvent_basisVec
    {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
    (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
    (hproj : ∀ m : ℕ, ‖b.toSchauderBasis.proj m‖ ≤ 1)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1) {lam : ℂ} (hlam : lam ≠ 0) (m j : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.factorial (2 * m) : ℂ) * (r j : ℂ) ^ k /
        ((Nat.factorial (2 * k + 2 * m) : ℂ) * ((2 * (k : ℂ) + 1) * (2 * (k : ℂ) + 2)) *
          lam ^ (k + 1)))
      (lowerBoundFunctional b m j (resolvent (weightedShiftOp b r hr) lam (basisVec b m j))) := by
  refine ((hasSum_resolvent_basisVec hmul r hr hlam m j).map (lowerBoundFunctional b m j
    ).toAddMonoidHom (lowerBoundFunctional b m j).continuous).congr_fun fun k ↦ ?_
  change _ = lowerBoundFunctional b m j _; rw [map_smul, lowerBoundFunctional_basisVec_add hb
    hproj m j k, smul_eq_mul]
  field_simp [(by exact_mod_cast Nat.succ_ne_zero (2 * k) : (2 * (k : ℂ) + 1) ≠ 0),
    (by exact_mod_cast Nat.succ_ne_zero (2 * k + 1) : (2 * (k : ℂ) + 2) ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), hlam]
end BiorthogonalAndVectorResolvent

section LowerBoundsAndErrata
private abbrev CounterSpace : Type := lp (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2
private lemma norm_lp2_uncond_multiplier_le (a : ℓ^∞(ℕ, ℂ)) :
    ‖(lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top).multiplier a‖ ≤
      ‖a‖ := by
  let b₂ := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ (lp.norm_mono
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (y := ‖a‖ • x) fun i ↦ ?_).trans_eq
    (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg a)])
  rw [show (b₂.multiplier a x) i = a i * x i by simpa [b₂] using b₂.coord_multiplier a i x,
    norm_mul, lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg a)]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a i) (norm_nonneg _)
private def counterMatrixUnits : MatrixUnitSystem CounterSpace where
  op i j := (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2 j)
  bdd' := ⟨1, by
    rintro _ ⟨⟨i, j⟩, rfl⟩; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
        using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x j⟩
  mul_eq' _ j k _ := by ext x s; by_cases hjk : j = k <;> simp [hjk, lp.single_apply]
  tendsto_sum_diag' x := (lp.hasSum_single ENNReal.ofNat_ne_top x).tendsto_sum_nat
private lemma counterSpace_not_finiteDimensional : ¬ FiniteDimensional ℂ CounterSpace := by
  intro _; set n := Module.finrank ℂ CounterSpace + 1
  let v : Fin n → CounterSpace := fun k ↦ lp.single 2 k.1 (lp.single 2 0 (1 : ℂ))
  let ev : Fin n → (CounterSpace →L[ℂ] ℂ) := fun i ↦ (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2 i.1)
  have hli : LinearIndependent ℂ v := linearIndependent_iff'.mpr fun s g hg i hi ↦ by
    have h0 := congrArg (ev i) hg; rw [map_sum, map_zero] at h0
    have hev : ∀ j : Fin n, ev i (v j) = if j = i then 1 else 0 := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji <;> simp [ev, v, lp.single_apply, Fin.val_ne_of_ne, *]
    simpa [hev, smul_eq_mul, hi] using h0
  have := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at this; omega
private def counterRangeZeroIso :
    LinearMap.range (counterMatrixUnits.op 0 0).toLinearMap ≃ₗᵢ[ℂ] ℓ^2(ℕ, ℂ) where
  toFun y := y.1 0
  invFun v := ⟨lp.single 2 0 v, ⟨lp.single 2 0 v, by
    change lp.single (E := fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2 0 ((lp.single 2 0 v : CounterSpace) 0) = _
    rw [lp.single_apply_self]⟩⟩
  left_inv := fun ⟨w, ⟨_, hz⟩⟩ ↦ Subtype.ext <| lp.ext <| funext fun k ↦ by
    by_cases hk : k = 0 <;> [simp [lp.single_apply, hk]; simpa [counterMatrixUnits,
      lp.single_apply, hk] using congrArg (fun u : CounterSpace ↦ u k) hz]
  right_inv _ := by ext k; simp [lp.single_apply]
  map_add' _ _ := (rfl); map_smul' _ _ := (rfl)
  norm_map' := fun ⟨w, ⟨_, hz⟩⟩ ↦ by change ‖w 0‖ = ‖w‖; rw [← hz]; simp
    [counterMatrixUnits, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
/-- **Counterexample to literal Lemma `\ref{T:normvector}` (`\eqref{T:ej}`, `L1125-1134`)**:
on `ℓ^2(ℕ, ℓ^2(ℕ, ℂ))` with `r j = 4⁻¹ ^ j > 0`, `σ = range (2⁻¹ ^ ·)`, `m = 0`, and `lam = 1`,
the literal `\eqref{T:ej}` right-hand side diverges as `j → ∞` while the left-hand side stays
bounded by `‖(1 - T)⁻¹‖`. -/
theorem lemma_normvector_counterexample :
    ∃ (X : Type) (_instN : NormedAddCommGroup X) (_instS : NormedSpace ℂ X)
      (_instC : CompleteSpace X) (u : MatrixUnitSystem X)
      (b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap))
      (σ : Set ℝ) (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1),
      ¬ FiniteDimensional ℂ X ∧ b.IsNormalized ∧ (∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖) ∧
      (∀ n : ℕ, ‖b.toSchauderBasis.proj n‖ ≤ 1) ∧
      σ ⊆ Set.Icc 0 1 ∧ IsRightClosed σ ∧ (1 : ℝ) ∈ σ ∧ r 0 = 1 ∧ (∀ n : ℕ, 0 < r n) ∧
      rightClosure (Set.range fun n : ℕ ↦ Real.sqrt (r n)) = σ ∧
      ∃ m : ℕ, ∀ c : ℝ, 0 < c → ∃ (j : ℕ) (lam : ℂ), lam ≠ 0 ∧
        ‖resolvent (weightedShiftOp b r hr) (‖lam‖ : ℂ) (basisVec b m j)‖ <
          (1 / c) * ((Nat.factorial (2 * m) : ℝ) * Real.sqrt ‖lam‖ * ‖lam‖ ^ m /
            (Real.sqrt (r j) * (r j ^ (m + 1) + r j ^ (m + 1) * Real.sqrt ‖lam‖))) *
            (Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam‖) - ∑ i ∈ Finset.range (2 * m + 2),
                Real.sqrt (r j) ^ i / ((Nat.factorial i : ℝ) * Real.sqrt ‖lam‖ ^ i)) := by
  classical
  let b₂ := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top
  let b := b₂.map counterRangeZeroIso.symm.toContinuousLinearEquiv
  let σ : Set ℝ := Set.range fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n; let r : ℕ → ℝ := fun n ↦ (4 : ℝ)⁻¹ ^ n
  have hr : ∀ n, r n ∈ Set.Icc 0 1 := fun _ ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hsqrt : ∀ n, Real.sqrt (r n) = (2 : ℝ)⁻¹ ^ n := fun n ↦
    (congrArg Real.sqrt (by dsimp [r]; rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num :
      r n = ((2 : ℝ)⁻¹ ^ n) ^ 2)).trans (Real.sqrt_sq (by positivity))
  have hσ_sub : σ ⊆ Set.Icc 0 1 := by
    rintro _ ⟨n, rfl⟩; exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hσ_rc : IsRightClosed σ := (isRightClosed_iff σ).mpr fun E ⟨_, hy⟩ _ hE ↦ by
    obtain ⟨m, rfl⟩ := hE hy; have hex : ∃ k, (2 : ℝ)⁻¹ ^ k ∈ E := ⟨m, hy⟩
    refine (le_antisymm (csSup_le ⟨_, hy⟩ fun _ hz ↦ by
      obtain ⟨_, rfl⟩ := hE hz
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.find_min' hex hz)) (le_csSup
      ⟨1, fun _ hz ↦ (hσ_sub (hE hz)).2⟩ (Nat.find_spec hex))) ▸ ⟨Nat.find hex, rfl⟩
  have hb_norm : b.IsNormalized := map_symm_isNormalized _ <| by
    rw [GeneralSchauderBasis.isNormalized_iff]; intro n; simp [b₂]
  refine ⟨CounterSpace, inferInstance, inferInstance, inferInstance, counterMatrixUnits, b,
    σ, r, hr, counterSpace_not_finiteDimensional, hb_norm, map_symm_norm_multiplier_le
    counterRangeZeroIso norm_lp2_uncond_multiplier_le, fun n ↦ by
      rw [UnconditionalSchauderBasis.toSchauderBasis_proj]
      exact map_symm_norm_proj_le counterRangeZeroIso (fun A ↦ lp.norm_unconditionalBasis_proj_le
        (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top A) _,
    hσ_sub, hσ_rc, ⟨0, by simp⟩, by simp [r], fun _ ↦ by dsimp [r]; positivity, by
      rw [show (Set.range fun n : ℕ ↦ Real.sqrt (r n)) = σ by ext x; simp [σ, hsqrt]]
      exact le_antisymm (rightClosure_subset_of_isRightClosed Subset.rfl hσ_rc)
        (subset_rightClosure σ), 0, fun c hc ↦ ?_⟩
  obtain ⟨j, hj⟩ :=
    pow_unbounded_of_one_lt (4 * c * ‖resolvent (weightedShiftOp b r hr) (1 : ℂ)‖) one_lt_two
  have hrj_pos : 0 < r j := by dsimp [r]; positivity
  have hrhs_ge : (2 : ℝ) ^ j / (4 * c) ≤ (1 / c) * (1 / (Real.sqrt (r j) * (r j + r j))) *
      (Real.exp (Real.sqrt (r j)) - (1 + Real.sqrt (r j))) :=
    (mul_le_mul_of_nonneg_left (by
      have hq := Real.quadratic_le_exp_of_nonneg (Real.sqrt_nonneg (r j))
      rw [Real.sq_sqrt hrj_pos.le] at hq; linarith only [hq] : r j / 2 ≤
        Real.exp (Real.sqrt (r j)) - (1 + Real.sqrt (r j))) (by positivity)).trans_eq' <| by
      rw [show Real.sqrt (r j) = ((2 : ℝ) ^ j)⁻¹ by rw [hsqrt j, inv_pow]]
      field_simp [hc.ne', hrj_pos.ne', Real.sqrt_ne_zero'.mpr hrj_pos]; ring
  exact ⟨j, 1, one_ne_zero, by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_zero, zero_add, pow_zero,
      pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, norm_one,
      Complex.ofReal_one, Real.sqrt_one, div_one] using
      (((resolvent (weightedShiftOp b r hr) (1 : ℂ)).le_opNorm (basisVec b 0 j)).trans_eq
        (by rw [norm_basisVec_zero hb_norm j, mul_one])).trans_lt
        (((lt_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_lt hj)).trans_le hrhs_ge)⟩
private lemma hasSum_exp_tail_even_odd (x : ℝ) (m : ℕ) :
    HasSum (fun k : ℕ ↦ x ^ (2 * k + 2 * m + 2) / (Nat.factorial (2 * k + 2 * m + 2) : ℝ) +
        x ^ (2 * k + 2 * m + 3) / (Nat.factorial (2 * k + 2 * m + 3) : ℝ))
      (Real.exp x - ∑ i ∈ Finset.range (2 * m + 2), x ^ i / (Nat.factorial i : ℝ)) := by
  let f : ℕ → ℝ := fun n ↦ x ^ (n + (2 * m + 2)) / (Nat.factorial (n + (2 * m + 2)) : ℝ)
  have ht : HasSum f (Real.exp x - ∑ i ∈ Finset.range (2 * m + 2), x ^ i / (Nat.factorial i : ℝ))
      := (hasSum_nat_add_iff (f := fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (2 * m + 2)).mpr
        (by simpa [sub_add_cancel] using real_hasSum_pow_div_factorial x)
  have he : Summable fun k ↦ f (2 * k) := ht.summable.comp_injective
    (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k ↦ f (2 * k + 1) := ht.summable.comp_injective
    fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega
  have hs := (he.add ho).hasSum
  rw [he.tsum_add ho, tsum_even_add_odd (f := f) he ho, ht.tsum_eq] at hs
  exact hs.congr_fun fun k ↦ by simp only [f, show 2 * k + (2 * m + 2) = 2 * k + 2 * m + 2 by
    omega, show 2 * k + 1 + (2 * m + 2) = 2 * k + 2 * m + 3 by omega]
private lemma fac_two_mul_add_two_ge (k m : ℕ) :
    (Nat.factorial (2 * k + 2 * m) : ℝ) * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) ≤
      (Nat.factorial (2 * k + 2 * m + 2) : ℝ) := by
  norm_cast; rw [show 2 * k + 2 * m + 2 = 2 * (k + m) + 2 by omega, factorial_two_mul_add_two,
    show 2 * k + 2 * m = 2 * (k + m) by omega]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {u : MatrixUnitSystem X}
  {b : UnconditionalSchauderBasis ℕ ℂ (LinearMap.range (u.op 0 0).toLinearMap)}
  (hb : b.IsNormalized) (hmul : ∀ a : ℓ^∞(ℕ, ℂ), ‖b.multiplier a‖ ≤ ‖a‖)
  (hproj : ∀ m : ℕ, ‖b.toSchauderBasis.proj m‖ ≤ 1) (r : ℕ → ℝ) (hr : ∀ n : ℕ, r n ∈ Set.Icc 0 1)
include hb hmul hproj
/-- Repaired lower bound on `Re(φ_j^{(m)}((‖lam‖ - T)⁻¹ e_j^{(m)}))` for `0 < r j`
(`L1158-1177` without the spurious `√(r j)` denominator factor). -/
theorem re_lowerBoundFunctional_resolvent_basisVec_ge {m j : ℕ} (hrj : 0 < r j)
    {lam : ℂ} (hlam : lam ≠ 0) : ((Nat.factorial (2 * m) : ℝ) * Real.sqrt ‖lam‖ * ‖lam‖ ^ m /
        (r j ^ (m + 1) * (1 + Real.sqrt ‖lam‖))) *
      (Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam‖) - ∑ i ∈ Finset.range (2 * m + 2),
          Real.sqrt (r j) ^ i / ((Nat.factorial i : ℝ) * Real.sqrt ‖lam‖ ^ i)) ≤
      (lowerBoundFunctional b m j
        (resolvent (weightedShiftOp b r hr) (‖lam‖ : ℂ) (basisVec b m j))).re := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hsq_l_pos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hlam_pos
  set x : ℝ := Real.sqrt (r j) / Real.sqrt ‖lam‖
  have hhas_real : HasSum (fun k : ℕ ↦ (Nat.factorial (2 * m) : ℝ) * r j ^ k /
      ((Nat.factorial (2 * k + 2 * m) : ℝ) * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
        ‖lam‖ ^ (k + 1))) (lowerBoundFunctional b m j
      (resolvent (weightedShiftOp b r hr) (‖lam‖ : ℂ) (basisVec b m j))).re := by
    refine ((hasSum_lowerBoundFunctional_resolvent_basisVec hb hmul hproj r hr
      (Complex.ofReal_ne_zero.mpr hlam_pos.ne') m j).map Complex.reCLM.toAddMonoidHom
      Complex.reCLM.continuous).congr_fun fun k ↦ ?_
    dsimp only [Function.comp_def]; change _ = Complex.reCLM _; rw [Complex.reCLM_apply]
    refine (Complex.ofReal_re _).symm.trans (congrArg Complex.re ?_); push_cast; rfl
  let pref : ℝ := (Nat.factorial (2 * m) : ℝ) * Real.sqrt ‖lam‖ * ‖lam‖ ^ m /
    (r j ^ (m + 1) * (1 + Real.sqrt ‖lam‖))
  have hhas_pref := (hasSum_exp_tail_even_odd x m).mul_left pref
  have hterm_le : ∀ k : ℕ, pref * (x ^ (2 * k + 2 * m + 2) / (Nat.factorial (2 * k + 2 * m + 2)
      : ℝ) + x ^ (2 * k + 2 * m + 3) / (Nat.factorial (2 * k + 2 * m + 3) : ℝ)) ≤
      (Nat.factorial (2 * m) : ℝ) * r j ^ k / ((Nat.factorial (2 * k + 2 * m) : ℝ) *
        ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) * ‖lam‖ ^ (k + 1)) := fun k ↦ by
    let A : ℝ := r j ^ (k + m + 1) / ‖lam‖ ^ (k + m + 1)
    have hx_even : x ^ (2 * k + 2 * m + 2) = A := by rw [show 2 * k + 2 * m + 2 =
      2 * (k + m + 1) by omega, div_pow, pow_mul, pow_mul, Real.sq_sqrt hrj.le,
      Real.sq_sqrt hlam_pos.le]
    have hx_odd : x ^ (2 * k + 2 * m + 3) ≤ (Real.sqrt ‖lam‖)⁻¹ * A := by
      rw [pow_succ, hx_even, mul_comm _ x]; dsimp [x]; rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr
        (hr j).2) (by positivity)) (by positivity)).trans_eq (by rw [one_mul])
    have hfac_le1 := fac_two_mul_add_two_ge k m
    have hcomb : pref * (A / (Nat.factorial (2 * k + 2 * m + 2) : ℝ) + ((Real.sqrt ‖lam‖)⁻¹ *
        A) / (Nat.factorial (2 * k + 2 * m + 2) : ℝ)) = (Nat.factorial (2 * m) : ℝ) * r j ^ k /
        ((Nat.factorial (2 * k + 2 * m + 2) : ℝ) * ‖lam‖ ^ (k + 1)) := by
      dsimp only [pref, A]
      rw [show r j ^ (k + m + 1) = r j ^ (m + 1) * r j ^ k by rw [← pow_add]; congr 1; omega,
        show ‖lam‖ ^ (k + m + 1) = ‖lam‖ ^ m * ‖lam‖ ^ (k + 1) by rw [← pow_add]; congr 1; omega]
      field_simp [hrj.ne', hlam_pos.ne', hsq_l_pos.ne']; ring
    exact ((mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hx_even.le
      (by positivity)) (div_le_div₀ (by positivity) hx_odd (by positivity)
      (by exact_mod_cast Nat.factorial_le (by omega)))) (by positivity)).trans_eq hcomb).trans
      (by gcongr)
  rw [show ∑ i ∈ Finset.range (2 * m + 2), Real.sqrt (r j) ^ i / ((Nat.factorial i : ℝ) *
      Real.sqrt ‖lam‖ ^ i) = ∑ i ∈ Finset.range (2 * m + 2), x ^ i / (Nat.factorial i : ℝ) from
    Finset.sum_congr rfl fun i _ ↦ by simp [x, div_pow, div_div, mul_comm],
    ← hhas_pref.tsum_eq, ← hhas_real.tsum_eq]
  exact hhas_pref.summable.tsum_le_tsum hterm_le hhas_real.summable
/-- **Repaired Lemma `\ref{T:normvector}` (`L1125-1134`)**: vector resolvent lower bound along
the positive real ray for `0 < r j` (removing the spurious $\sqrt{r_j}$ denominator factor). -/
theorem norm_resolvent_basisVec_ge {m j : ℕ} (hrj : 0 < r j) {lam : ℂ} (hlam : lam ≠ 0) :
    (1 / (u.bound * (Real.pi ^ 2 / 6))) *
      ((Nat.factorial (2 * m) : ℝ) * Real.sqrt ‖lam‖ * ‖lam‖ ^ m /
        (r j ^ (m + 1) * (1 + Real.sqrt ‖lam‖))) *
      (Real.exp (Real.sqrt (r j) / Real.sqrt ‖lam‖) - ∑ i ∈ Finset.range (2 * m + 2),
          Real.sqrt (r j) ^ i / ((Nat.factorial i : ℝ) * Real.sqrt ‖lam‖ ^ i)) ≤
      ‖resolvent (weightedShiftOp b r hr) (‖lam‖ : ℂ) (basisVec b m j)‖ := by
  have hub := bound_pos_of_basis b; rw [mul_assoc, one_div, inv_mul_le_iff₀ (by positivity)]
  exact (re_lowerBoundFunctional_resolvent_basisVec_ge hb hmul hproj r hr (m := m) hrj hlam).trans
    ((Complex.re_le_norm _).trans (((lowerBoundFunctional b m j).le_opNorm _).trans <|
      mul_le_mul_of_nonneg_right (norm_lowerBoundFunctional_le_pi hb hproj m j) (by positivity)))
/-- **Lemma `\ref{T:normal}` (`L1191-1220`)**: Resolvent operator norm lower bound along the
positive real ray via `basisVec b 0 0`. -/
theorem norm_resolvent_weightedShiftOp_ge (hr0 : r 0 = 1) {lam : ℂ} (hlam : lam ≠ 0) :
    (1 / (u.bound * (Real.pi ^ 2 / 6))) * (Real.sqrt ‖lam‖ / (1 + Real.sqrt ‖lam‖)) *
      (Real.exp (1 / Real.sqrt ‖lam‖) - 1 - 1 / Real.sqrt ‖lam‖) ≤
      ‖resolvent (weightedShiftOp b r hr) (‖lam‖ : ℂ)‖ := by
  have hop := ((resolvent (weightedShiftOp b r hr) (‖lam‖ : ℂ)).le_opNorm
    (basisVec b 0 0)).trans_eq (by rw [norm_basisVec_zero hb 0, mul_one])
  convert (norm_resolvent_basisVec_ge hb hmul hproj r hr (m := 0) (hr0 ▸ zero_lt_one)
    hlam).trans hop using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_zero, zero_add, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, Real.sqrt_one, div_one,
    hr0]; ring
/-- Complex-`\lambda` resolvent operator norm lower bound for `weightedShiftOp`, obtained by
pairing `resolvent (weightedShiftOp b r hr) lam (basisVec b 0 0)` with `coordFunctional b 0 k`
and bounding the exponential tail via `Complex.exp_bound'` at `n = 2 * Nat.ceil (1 / √‖lam‖)`. -/
theorem norm_resolvent_weightedShiftOp_ge_complex (hr0 : r 0 = 1) {lam : ℂ} (hlam : lam ≠ 0) :
    Real.exp (1 / Real.sqrt ‖lam‖) / (2 * u.bound * ((Real.sqrt ‖lam‖ + 1) ^ 2 + 2 * ‖lam‖)) ≤
      ‖resolvent (weightedShiftOp b r hr) lam‖ := by
  have hub := bound_pos_of_basis b; have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hsq_pos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hlam_pos
  set R := resolvent (weightedShiftOp b r hr) lam; set t : ℝ := 1 / Real.sqrt ‖lam‖
  have ht_pos : 0 < t := by positivity
  have heven_le : ∀ k : ℕ, t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) ≤
      2 * u.bound * ‖lam‖ * ‖R‖ := fun k ↦ by
    have hnorm := congrArg norm (coordFunctional_resolvent_basisVec_zero hmul r hr hr0 hlam k)
    rw [norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_pow] at hnorm
    have hbd := ((coordFunctional b 0 k).le_opNorm _).trans <| mul_le_mul (norm_coordFunctional_le
      hb hproj 0 k) ((R.le_opNorm _).trans_eq (by rw [norm_basisVec_zero hb 0, mul_one]))
      (norm_nonneg _) (by positivity)
    exact (show t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) = ‖lam‖ * ((Nat.factorial (2 * k) : ℝ)
      * ‖lam‖ ^ (k + 1))⁻¹ by rw [pow_mul, show t ^ 2 = ‖lam‖⁻¹ by simp [t, Real.sq_sqrt
      hlam_pos.le], pow_succ, mul_inv, mul_inv, inv_pow]; field_simp [hlam_pos.ne']).trans_le <|
      (mul_le_mul_of_nonneg_left (hnorm ▸ hbd) hlam_pos.le).trans_eq (by ring)
  let M : ℕ := Nat.ceil t
  have hexp_real : |Real.exp t - ∑ m ∈ Finset.range (2 * M), t ^ m / (Nat.factorial m : ℝ)| ≤
      t ^ (2 * M) / (Nat.factorial (2 * M) : ℝ) * 2 := by
    have hcb := Complex.exp_bound' (x := (t : ℂ)) (n := 2 * M) <| by
      rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le, Nat.cast_succ,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith [Nat.le_ceil t]
    rw [show Complex.exp (t : ℂ) - ∑ m ∈ Finset.range (2 * M), (t : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp t - ∑ m ∈ Finset.range (2 * M), t ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) by
      rw [← Complex.ofReal_exp]; push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at hcb; exact hcb
  have hsum_le : ∑ m ∈ Finset.range (2 * M), t ^ m / (Nat.factorial m : ℝ) ≤
      (M : ℝ) * (1 + t) * (2 * u.bound * ‖lam‖ * ‖R‖) := by
    have hpair : ∑ m ∈ Finset.range (2 * M), t ^ m / (Nat.factorial m : ℝ) = ∑ k ∈ Finset.range M,
        (t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) + t ^ (2 * k + 1) /
        (Nat.factorial (2 * k + 1) : ℝ)) := by
      clear hexp_real; induction M with
      | zero => simp
      | succ N ih => rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    rw [hpair]; refine (Finset.sum_le_sum (g := fun _ ↦ (1 + t) * (2 * u.bound * ‖lam‖ * ‖R‖))
      fun k _ ↦ ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    have hodd : t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) ≤ t * (t ^ (2 * k) /
        (Nat.factorial (2 * k) : ℝ)) := by
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, ← div_mul_div_comm]
      exact mul_le_mul_of_nonneg_right (div_le_self ht_pos.le
        (by exact_mod_cast Nat.succ_pos (2 * k))) (by positivity)
    linarith [heven_le k, mul_le_mul_of_nonneg_left (heven_le k) ht_pos.le]
  have hbound : Real.exp t ≤ ((t + 1) ^ 2 + 2) * (2 * u.bound * ‖lam‖ * ‖R‖) :=
    (by linarith [(abs_sub_le_iff.mp hexp_real).1, heven_le M, hsum_le] : Real.exp t ≤
      ((M : ℝ) * (1 + t) + 2) * (2 * u.bound * ‖lam‖ * ‖R‖)).trans <| mul_le_mul_of_nonneg_right
      (by nlinarith [Nat.ceil_lt_add_one ht_pos.le]) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact hbound.trans_eq (by
    rw [← (by dsimp [t]; field_simp [hsq_pos.ne']; ring : (t + 1) * Real.sqrt ‖lam‖ =
      Real.sqrt ‖lam‖ + 1), mul_pow, Real.sq_sqrt hlam_pos.le]; ring)
end
end LowerBoundsAndErrata
end Papers.arxiv_2607_01614
