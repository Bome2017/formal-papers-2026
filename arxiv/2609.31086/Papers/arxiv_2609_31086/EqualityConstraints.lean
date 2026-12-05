module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2609_31086.Framework
public import TauCeti.Analysis.Matrix.L2OpNorm
import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Block
/-!
# Equality-Constrained Saddle-Point PID Dynamics and Projected-Gradient Limit

Section 4.0 of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
`EqState`, `eqPack`, `eqPackCLM`, `eqPrimal`, `eqNu`, `eqSPPIDPrimalField`, `eqSPPIDField`,
`eq_sppid_implicit_iff_explicit`, `eqAugLagrangian`, `eqFeasibleManifold`, `eqLagrangian`,
`eqLagrangianHessian`, `IsEqKKT`, `HasEqLICQ`, `HasEqSOSC`, `unified_pid_framework_item1`,
`unified_pid_framework_item2`, `eqSPPIDField_arrowHurwiczUzawa`, `eqSPPIDField_sppi`,
`piCmoDiffeo`, `piCmoDiffeoInv`, `piCmoDiffeo_bijective`, `piCmoJacobianMatrix`,
`hasFDerivAt_piCmoDiffeo`, `hasDerivWithinAt_piCmo_iff_sppi`, `eqKerProjector`,
`eqProjectedGradField`, `kd_limit_item1`, `kd_limit_item2`, `eqProjectedMultiplier`,
`kd_limit_item3`, `equality_framework_witness_fin2_fin1`.
## Source correspondence
- `sections/eq_constraints.tex`: §4 equality-constrained NLP, equality-constrained SPPID,
  augmented Lagrangian, Corollary 4.1, Lemma 4.1 (global diffeomorphism), Lemma 4.2 (Woodbury
  error bound and projected-gradient limit), and Table 1.
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder RealInnerProductSpace
noncomputable section
/-! ### 1. Equality-Constrained State, Closed-Loop Dynamics, and KKT / LICQ / SOSC -/
section EqualitySetup
variable {n p : ℕ}
/-- Joint primal–dual state space `ℝ^{n + p}` for equality-constrained SPPID `(x, ν)`. -/
abbrev EqState (n p : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin p)
/-- Pack primal state `x` and equality integral state `ν` into `EqState n p`. -/
def eqPack (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p)) : EqState n p :=
  WithLp.toLp 2 (Sum.elim x.ofLp ν.ofLp)
/-- Continuous linear projection extracting the primal state `x` from `EqState n p`. -/
def eqPrimal : EqState n p →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inl i), map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, cont := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).continuous) }
/-- Continuous linear projection extracting the dual integral state `ν` from `EqState n p`. -/
def eqNu : EqState n p →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inr i), map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, cont := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)).continuous) }
section PackSimp
variable (x x₁ x₂ : EuclideanSpace ℝ (Fin n)) (ν ν₁ ν₂ : EuclideanSpace ℝ (Fin p)) (z : EqState n p)
theorem eqPack_def : eqPack x ν = WithLp.toLp 2 (Sum.elim x.ofLp ν.ofLp) := by rfl
@[simp, grind =] theorem eqPack_apply_inl (i : Fin n) : eqPack x ν (Sum.inl i) = x i := by rfl
@[simp, grind =] theorem eqPack_apply_inr (i : Fin p) : eqPack x ν (Sum.inr i) = ν i := by rfl
theorem eqPrimal_def : eqPrimal z = WithLp.toLp 2 fun i ↦ z (Sum.inl i) := by rfl
theorem eqNu_def : eqNu z = WithLp.toLp 2 fun i ↦ z (Sum.inr i) := by rfl
@[simp, grind =] theorem eqPrimal_apply (i : Fin n) : eqPrimal z i = z (Sum.inl i) := by rfl
@[simp, grind =] theorem eqNu_apply (i : Fin p) : eqNu z i = z (Sum.inr i) := by rfl
@[simp, grind =] theorem eqPrimal_eqPack : eqPrimal (eqPack x ν) = x := by ext i; rfl
@[simp, grind =] theorem eqNu_eqPack : eqNu (eqPack x ν) = ν := by ext i; rfl
@[simp, grind =] theorem eqPack_eta : eqPack (eqPrimal z) (eqNu z) = z := by ext (i | i) <;> rfl
@[simp, grind =] theorem eqPack_zero : eqPack (n := n) (p := p) 0 0 = 0 := by ext (i | i) <;> rfl
theorem eqPack_sub : eqPack (x₁ - x₂) (ν₁ - ν₂) = eqPack x₁ ν₁ - eqPack x₂ ν₂ := by
  ext (i | i) <;> rfl
theorem eqPack_eq_iff : eqPack x₁ ν₁ = eqPack x₂ ν₂ ↔ x₁ = x₂ ∧ ν₁ = ν₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg eqPrimal h, by simpa using congrArg eqNu h⟩,
    fun ⟨hx, hν⟩ ↦ by subst hx hν; rfl⟩
theorem eqPack_eq_zero_iff : eqPack x ν = 0 ↔ x = 0 ∧ ν = 0 := by
  simpa only [eqPack_zero] using eqPack_eq_iff x 0 ν 0
@[simp, grind =] theorem eqStateEquiv_eqPack : eqStateEquiv n p (eqPack x ν) = sppidPack x ν 0 :=
  eqStateEquiv_apply_sum x ν
@[simp, grind =] theorem sppidPrimal_eqStateEquiv_eq : sppidPrimal (eqStateEquiv n p z) = eqPrimal
    z := by ext i; exact sppidPrimal_eqStateEquiv z i
@[simp, grind =] theorem sppidNu_eqStateEquiv_eq : sppidNu (eqStateEquiv n p z) = eqNu z := by
  ext i; exact sppidNu_eqStateEquiv z i
end PackSimp
/-- Continuous linear map packaging `(x, ν) ↦ eqPack x ν`. -/
def eqPackCLM (n p : ℕ) : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) →L[ℝ] EqState n p :=
  { toFun := fun q ↦ eqPack q.1 q.2, map_add' := fun _ _ ↦ by ext (i | i) <;> rfl,
    map_smul' := fun _ _ ↦ by ext (i | i) <;> rfl, cont := (PiLp.continuous_toLp 2 _).comp <|
      continuous_pi fun i ↦ Sum.casesOn i
        (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst)
        (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd) }
theorem eqPackCLM_def (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    eqPackCLM n p q = eqPack q.1 q.2 := by rfl
@[simp, grind =] theorem eqPackCLM_apply (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    eqPackCLM n p q = eqPack q.1 q.2 := by rfl
theorem continuous_eqPack (n p : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦ eqPack q.1 q.2) :=
  (eqPackCLM n p).continuous
theorem hasDerivWithinAt_eqPack_iff {x : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℝ → EuclideanSpace ℝ
    (Fin p)} {x' : EuclideanSpace ℝ (Fin n)} {ν' : EuclideanSpace ℝ (Fin p)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ eqPack (x r) (ν r)) (eqPack x' ν') s t ↔
      HasDerivWithinAt x x' s t ∧ HasDerivWithinAt ν ν' s t :=
  ⟨fun h ↦ ⟨by simpa [Function.comp_def] using eqPrimal.hasFDerivAt.comp_hasDerivWithinAt t h,
    by simpa [Function.comp_def] using eqNu.hasFDerivAt.comp_hasDerivWithinAt t h⟩,
    fun ⟨hx, hν⟩ ↦ (eqPackCLM n p).hasFDerivAt.comp_hasDerivWithinAt t (hx.prodMk hν)⟩
theorem hasDerivWithinAt_eqState_iff {z : ℝ → EqState n p} {z' : EqState n p} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt z z' s t ↔ HasDerivWithinAt (fun r ↦ eqPrimal (z r)) (eqPrimal z') s t ∧
      HasDerivWithinAt (fun r ↦ eqNu (z r)) (eqNu z') s t := by
  conv_lhs => rw [show z = fun r ↦ eqPack (eqPrimal (z r)) (eqNu (z r)) from funext fun _ ↦
    (eqPack_eta _).symm, ← eqPack_eta z']
  exact hasDerivWithinAt_eqPack_iff
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
/-- Primal component `-M(x)⁻¹(∇f(x) + J_h(x)ᵀ(ν + k_p^eq h(x)))` of equality-constrained SPPID. -/
def eqSPPIDPrimalField (kPeq kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) :=
  -(sppidMetricMatrix h kDeq x)⁻¹.toEuclideanLin
    (gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x))
theorem eqSPPIDPrimalField_def (kPeq kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace
    ℝ (Fin p)) : eqSPPIDPrimalField f h kPeq kDeq x ν = -(sppidMetricMatrix h kDeq
    x)⁻¹.toEuclideanLin (gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x)) :=
    by rfl
@[simp, grind =] theorem sppidPrimalField_zero_ineq (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace
    ℝ (Fin 0)) (kPeq kDeq kPin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin 0)) : sppidPrimalField f h g kPeq kDeq kPin x ν ξ =
    eqSPPIDPrimalField f h kPeq kDeq x ν := by
  rw [sppidPrimalField_def, eqSPPIDPrimalField_def, show reluVec (ξ + kPin • g x) = 0 from
    Subsingleton.elim _ _, map_zero, add_zero]
/-- Closed-loop equality-constrained SPPID vector field on `EqState n p`. -/
def eqSPPIDField (kPeq kIeq kDeq : ℝ) (z : EqState n p) : EqState n p :=
  eqPack (eqSPPIDPrimalField f h kPeq kDeq (eqPrimal z) (eqNu z))
    (sppidEqDualField h kIeq (eqPrimal z))
theorem eqSPPIDField_def (kPeq kIeq kDeq : ℝ) (z : EqState n p) : eqSPPIDField f h kPeq kIeq kDeq
    z = eqPack (eqSPPIDPrimalField f h kPeq kDeq (eqPrimal z) (eqNu z)) (sppidEqDualField h kIeq
    (eqPrimal z)) := by rfl
theorem eqSPPIDField_eqPack (kPeq kIeq kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν :
    EuclideanSpace ℝ (Fin p)) : eqSPPIDField f h kPeq kIeq kDeq (eqPack x ν) = eqPack
    (eqSPPIDPrimalField f h kPeq kDeq x ν) (sppidEqDualField h kIeq x) := by rfl
@[simp, grind =] theorem eqPrimal_eqSPPIDField (kPeq kIeq kDeq : ℝ) (z : EqState n p) : eqPrimal
    (eqSPPIDField f h kPeq kIeq kDeq z) = eqSPPIDPrimalField f h kPeq kDeq (eqPrimal z) (eqNu z)
    := by rfl
@[simp, grind =] theorem eqNu_eqSPPIDField (kPeq kIeq kDeq : ℝ) (z : EqState n p) : eqNu
    (eqSPPIDField f h kPeq kIeq kDeq z) = sppidEqDualField h kIeq (eqPrimal z) := by rfl
theorem eqStateEquiv_eqSPPIDField (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0)) (kPeq
    kIeq kDeq kPin kIin : ℝ) (z : EqState n p) : eqStateEquiv n p (eqSPPIDField f h kPeq kIeq kDeq
    z) = sppidField f h g kPeq kIeq kDeq kPin kIin (eqStateEquiv n p z) := by
  rw [eqSPPIDField_def, eqStateEquiv_eqPack, sppidField_def]
  simp only [sppidPrimal_eqStateEquiv_eq, sppidNu_eqStateEquiv_eq, sppidXi_eqStateEquiv,
    sppidPrimalField_zero_ineq]
  exact congrArg _ (Subsingleton.elim _ _)
theorem continuous_eqSPPIDField {f h} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) (kPeq kIeq : ℝ)
    {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    Continuous (eqSPPIDField (n := n) (p := p) f h kPeq kIeq kDeq) := by
  rw [show eqSPPIDField f h kPeq kIeq kDeq = fun z ↦
    (eqStateEquiv n p).symm (sppidField f h 0 kPeq kIeq kDeq 1 1 (eqStateEquiv n p z)) by
      ext z i; rw [← eqStateEquiv_eqSPPIDField, LinearIsometryEquiv.symm_apply_apply]]
  exact (eqStateEquiv n p).symm.continuous.comp ((continuous_sppidField hf hh contDiff_const kPeq
    kIeq hkD 1 1).comp (eqStateEquiv n p).continuous)
/-- **Implicit-to-explicit primal velocity equivalence** (§4.0). -/
theorem eq_sppid_implicit_iff_explicit (kPeq : ℝ) {kDeq : ℝ} (hkDeq : 0 ≤ kDeq) (x xDot :
    EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p)) : xDot = -gradient f x -
    (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x + kDeq • (jacobianMatrix h
    x).toEuclideanLin xDot) ↔ xDot = eqSPPIDPrimalField f h kPeq kDeq x ν := by
  let M := sppidMetricMatrix h kDeq x
  let q := gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x)
  let d := kDeq • (jacobianMatrix h x)ᵀ.toEuclideanLin ((jacobianMatrix h x).toEuclideanLin xDot)
  have hMu := (Matrix.isUnit_iff_isUnit_det M).mp (sppidMetricMatrix_isUnit h hkDeq x)
  have hMx : M.toEuclideanLin xDot = xDot + d := by
    dsimp only [M, d]; rw [sppidMetricMatrix_def, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [show (xDot = -gradient f x - (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x + kDeq •
      (jacobianMatrix h x).toEuclideanLin xDot)) ↔ M.toEuclideanLin xDot = -q by
    rw [map_add, map_smul, hMx]; change xDot = -gradient f x -
      ((jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) + d) ↔ xDot + d = -q
    dsimp only [q]; exact ⟨fun heq ↦ by rw [heq]; abel, fun heq ↦ eq_of_sub_eq_zero (by
      calc xDot - (-gradient f x - ((jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x) + d))
          = (xDot + d) + (gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x)) :=
            by abel
        _ = 0 := by rw [heq]; abel)⟩, eqSPPIDPrimalField_def]
  change M.toEuclideanLin xDot = -q ↔ xDot = -M⁻¹.toEuclideanLin q
  refine ⟨fun hM ↦ ?_, fun hx ↦ ?_⟩
  · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one, ← Matrix.mul_toEuclideanLin_apply,
      Matrix.nonsing_inv_mul M hMu] using congrArg M⁻¹.toEuclideanLin hM
  · rw [hx, map_neg, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv M hMu]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
theorem hasDerivWithinAt_eq_sppid_implicit_iff_explicit (kPeq kIeq : ℝ) {kDeq : ℝ} (hkDeq : 0 ≤
    kDeq) {x : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℝ → EuclideanSpace ℝ (Fin p)} {xDot :
    EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} : (HasDerivWithinAt x xDot s t ∧ xDot =
    -gradient f (x t) - (jacobianMatrix h (x t))ᵀ.toEuclideanLin (ν t + kPeq • h (x t) + kDeq •
    (jacobianMatrix h (x t)).toEuclideanLin xDot) ∧ HasDerivWithinAt ν (kIeq • h (x t)) s t) ↔
    (xDot = eqSPPIDPrimalField f h kPeq kDeq (x t) (ν t) ∧ HasDerivWithinAt (fun r ↦ eqPack (x r)
    (ν r)) (eqSPPIDField f h kPeq kIeq kDeq (eqPack (x t) (ν t))) s t) := by
  rw [eq_sppid_implicit_iff_explicit f h kPeq hkDeq (x t) xDot (ν t), eqSPPIDField_eqPack,
    hasDerivWithinAt_eqPack_iff, sppidEqDualField_def]
  exact ⟨fun ⟨hx, heq, hν⟩ ↦ ⟨heq, heq ▸ hx, hν⟩, fun ⟨heq, hx, hν⟩ ↦ ⟨heq.symm ▸ hx, heq, hν⟩⟩
/-- Augmented Lagrangian `L_aug^eq(x, ν) = f(x) + ⟪ν, h(x)⟫ + (k_p^eq / 2) ‖h(x)‖²`. -/
def eqAugLagrangian (kPeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p)) : ℝ :=
  f x + ⟪ν, h x⟫ + (kPeq / 2) * ‖h x‖ ^ 2
theorem eqAugLagrangian_def (kPeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin
    p)) : eqAugLagrangian f h kPeq x ν = f x + ⟪ν, h x⟫ + (kPeq / 2) * ‖h x‖ ^ 2 := by rfl
@[simp, grind =] theorem augLagrangian_zero_ineq (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ
    (Fin 0)) (kPeq kPin : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p)) (ξ :
    EuclideanSpace ℝ (Fin 0)) : augLagrangian f h g kPeq kPin x ν ξ = eqAugLagrangian f h kPeq x
    ν := by rw [augLagrangian_def, eqAugLagrangian_def]; simp
/-- Equality-constraint feasible manifold `ℳ = {x ∈ ℝ^n | h x = 0}`. -/
def eqFeasibleManifold : Set (EuclideanSpace ℝ (Fin n)) := {x | h x = 0}
theorem eqFeasibleManifold_def : eqFeasibleManifold h = {x | h x = 0} := by rfl
section NLPZeroIneq
variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
variable (x : EuclideanSpace ℝ (Fin n)) (ν lam : EuclideanSpace ℝ (Fin p))
variable (mu : EuclideanSpace ℝ (Fin 0))
@[simp, grind =] theorem mem_eqFeasibleManifold_iff : x ∈ eqFeasibleManifold h ↔ h x = 0 := by rfl
@[simp, grind =] theorem feasibleSet_zero_ineq : feasibleSet h g = eqFeasibleManifold h := by
  ext y; rw [mem_feasibleSet_iff, mem_eqFeasibleManifold_iff]
  exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, fun j ↦ Fin.elim0 j⟩⟩
/-- Classical Lagrangian `L(x, ν) = f(x) + ⟪ν, h(x)⟫` for equality-constrained optimization. -/
def eqLagrangian : ℝ := f x + ⟪ν, h x⟫
theorem eqLagrangian_def : eqLagrangian f h x ν = f x + ⟪ν, h x⟫ := by rfl
@[simp, grind =] theorem lagrangian_zero_ineq : lagrangian f h g x ν mu = eqLagrangian f h x ν := by
  rw [lagrangian_def, eqLagrangian_def, show ⟪mu, g x⟫ = 0 by simp [Subsingleton.elim mu 0],
    add_zero]
/-- Primal Hessian matrix `∇²_x L(x, ν) = ∇²f(x) + ∑_i ν_i ∇²h_i(x)` of `eqLagrangian`. -/
def eqLagrangianHessian : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.hessianMatrix f x + ∑ i : Fin p, ν i • Optimization.hessianMatrix (fun y ↦ h y i) x
theorem eqLagrangianHessian_def : eqLagrangianHessian f h x ν = Optimization.hessianMatrix f x + ∑
    i : Fin p, ν i • Optimization.hessianMatrix (fun y ↦ h y i) x := by rfl
@[simp, grind =] theorem lagrangianHessian_zero_ineq : lagrangianHessian f h g x ν mu =
    eqLagrangianHessian f h x ν := by rw [lagrangianHessian_def, eqLagrangianHessian_def]; simp
/-- KKT optimality conditions `∇f(x) + J_h(x)ᵀ λ = 0 ∧ h(x) = 0` for equality-constrained NLP. -/
def IsEqKKT : Prop := gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin lam = 0 ∧ h x = 0
theorem isEqKKT_def : IsEqKKT f h x lam = (gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin lam
    = 0 ∧ h x = 0) := by rfl
@[simp, grind =] theorem isEqKKT_iff : IsEqKKT f h x lam ↔ gradient f x + (jacobianMatrix h
    x)ᵀ.toEuclideanLin lam = 0 ∧ h x = 0 := by rfl
theorem isKKT_zero_ineq_iff : IsKKT f h g x lam mu ↔ IsEqKKT f h x lam := by
  rw [isKKT_iff, isEqKKT_iff, show mu = 0 from Subsingleton.elim _ _, map_zero, add_zero]
  exact ⟨fun ⟨hs, hh, _, _, _⟩ ↦ ⟨hs, hh⟩,
    fun ⟨hs, hh⟩ ↦ ⟨hs, hh, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩⟩
/-- Equality-constraint LICQ: full row rank of `J_h(x)` (injectivity of `J_h(x)ᵀ.mulVec`). -/
def HasEqLICQ : Prop := Function.Injective (jacobianMatrix h x)ᵀ.mulVec
theorem hasEqLICQ_def : HasEqLICQ h x = Function.Injective (jacobianMatrix h x)ᵀ.mulVec := by rfl
@[simp, grind =] theorem hasEqLICQ_iff : HasEqLICQ h x ↔ Function.Injective (jacobianMatrix h
    x)ᵀ.mulVec := by rfl
theorem hasEqLICQ_iff_linearIndependent : HasEqLICQ h x ↔ LinearIndependent ℝ (fun i : Fin p ↦
    gradient (fun y ↦ h y i) x) := by
  rw [hasEqLICQ_iff, Fintype.linearIndependent_iff]
  have hmul : ∀ c : Fin p → ℝ,
      WithLp.toLp 2 ((jacobianMatrix h x)ᵀ *ᵥ c) = ∑ i : Fin p, c i • gradient (fun y ↦ h y i) x :=
    fun c ↦ jacobianMatrix_transpose_toEuclideanLin_eq_sum h x (WithLp.toLp 2 c)
  refine ⟨fun hinj c hc i ↦ ?_, fun hli c₁ c₂ heq ↦ sub_eq_zero.mp (funext (hli (c₁ - c₂) (by
      rw [← hmul (c₁ - c₂), Matrix.mulVec_sub, heq, sub_self]; rfl)))⟩
  have hc0 : c = 0 :=
    hinj (by rw [Matrix.mulVec_zero]; exact congrArg WithLp.ofLp ((hmul c).trans hc))
  exact congrFun hc0 i
theorem hasLICQ_zero_ineq_iff : HasLICQ h g x ↔ HasEqLICQ h x := by
  rw [hasLICQ_iff_forall_sum_eq_zero, hasEqLICQ_iff_linearIndependent,
    Fintype.linearIndependent_iff]
  exact ⟨fun hli c hc ↦ congrFun (hli c 0 (fun j _ ↦ Fin.elim0 j) (by simpa using hc)).1,
    fun hli c _ _ hsum ↦ ⟨funext (hli c (by simpa using hsum)), Subsingleton.elim _ _⟩⟩
theorem eqGram_isHermitian : (jacobianMatrix h x * (jacobianMatrix h x)ᵀ).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.isHermitian_conjTranspose_mul_self (jacobianMatrix h x)ᵀ
/-- Second-order sufficiency condition (SOSC) on `ker J_h(x)` for equality-constrained NLP. -/
def HasEqSOSC : Prop := ∀ v : EuclideanSpace ℝ (Fin n),
  (jacobianMatrix h x).toEuclideanLin v = 0 → v ≠ 0 →
    0 < ⟪v, (eqLagrangianHessian f h x ν).toEuclideanLin v⟫
theorem hasEqSOSC_def : HasEqSOSC f h x ν = (∀ v : EuclideanSpace ℝ (Fin n), (jacobianMatrix h
    x).toEuclideanLin v = 0 → v ≠ 0 → 0 < ⟪v, (eqLagrangianHessian f h x ν).toEuclideanLin v⟫) :=
    by rfl
@[simp, grind =] theorem hasEqSOSC_iff : HasEqSOSC f h x ν ↔ ∀ v : EuclideanSpace ℝ (Fin n),
    (jacobianMatrix h x).toEuclideanLin v = 0 → v ≠ 0 → 0 < ⟪v, (eqLagrangianHessian f h x
    ν).toEuclideanLin v⟫ := by rfl
theorem hasSOSC_zero_ineq_iff : HasSOSC f h g x ν mu ↔ HasEqSOSC f h x ν := by simp
end NLPZeroIneq
theorem IsEqKKT.unique_multiplier_of_hasEqLICQ {f h x lam₁ lam₂}
    (hk₁ : IsEqKKT (n := n) (p := p) f h x lam₁) (hk₂ : IsEqKKT f h x lam₂)
    (hlicq : HasEqLICQ h x) : lam₁ = lam₂ :=
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0) := 0
  (IsKKT.unique_multipliers_of_hasLICQ (g := g₀) (mu₁ := 0) (mu₂ := 0)
    ((isKKT_zero_ineq_iff f h g₀ x lam₁ 0).mpr hk₁)
    ((isKKT_zero_ineq_iff f h g₀ x lam₂ 0).mpr hk₂) ((hasLICQ_zero_ineq_iff h g₀ x).mpr hlicq)).1
theorem HasEqLICQ.posDef_mul_transpose {h x} (hlicq : HasEqLICQ (n := n) (p := p) h x) :
    (jacobianMatrix h x * (jacobianMatrix h x)ᵀ).PosDef :=
  Optimization.posDef_mul_transpose_of_injective hlicq
theorem HasEqLICQ.card_le {h x} (hlicq : HasEqLICQ (n := n) (p := p) h x) : p ≤ n := by
  simpa only [Module.finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (jacobianMatrix h x)ᵀ.mulVecLin from hlicq)
end EqualitySetup
/-! ### 2. Equilibria and Preconditioned Saddle-Flow (Corollary 4.1) -/
section UnifiedPIDFramework
variable {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
theorem eqSPPIDPack_eq_zero_iff_isEqKKT {kPeq kIeq kDeq : ℝ} (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq)
    (xStar : EuclideanSpace ℝ (Fin n)) (νStar : EuclideanSpace ℝ (Fin p)) : eqSPPIDField f h kPeq
    kIeq kDeq (eqPack xStar νStar) = 0 ↔ IsEqKKT f h xStar νStar := by
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0) := 0
  rw [← (eqStateEquiv n p).map_eq_zero_iff, eqStateEquiv_eqSPPIDField f h g₀ kPeq kIeq kDeq 1 1,
    eqStateEquiv_eqPack, sppidPack_eq_zero_iff_isKKT f h g₀ hkIeq hkDeq one_pos one_pos,
    isKKT_zero_ineq_iff]
/-- **Equilibria of equality-constrained SPPID** (Corollary 4.1(i)). -/
theorem unified_pid_framework_item1 {kPeq kIeq kDeq : ℝ} (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq)
    (xStar : EuclideanSpace ℝ (Fin n)) (νStar : EuclideanSpace ℝ (Fin p)) : eqSPPIDField f h kPeq
    kIeq kDeq (eqPack xStar νStar) = 0 ↔ ∃ lamStar : EuclideanSpace ℝ (Fin p), IsEqKKT f h xStar
    lamStar ∧ lamStar = νStar := by
  rw [eqSPPIDPack_eq_zero_iff_isEqKKT f h hkIeq hkDeq]
  exact ⟨fun hk ↦ ⟨νStar, hk, rfl⟩, fun ⟨_, hk, hlam⟩ ↦ hlam ▸ hk⟩
theorem hasGradientAt_eqAugLagrangian_x {f h} (kPeq : ℝ) {x : EuclideanSpace ℝ (Fin n)} (ν :
    EuclideanSpace ℝ (Fin p)) (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    HasGradientAt (fun y ↦ eqAugLagrangian f h kPeq y ν) (gradient f x + (jacobianMatrix h
    x)ᵀ.toEuclideanLin (ν + kPeq • h x)) x := by
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0) := 0
  have hgrad := hasGradientAt_augLagrangian_x (g := g₀) (kPeq := kPeq) one_ne_zero ν 0 hf hh
    (differentiableAt_const 0)
  rw [show reluVec ((0 : EuclideanSpace ℝ (Fin 0)) + (1 : ℝ) • g₀ x) = 0 from Subsingleton.elim _
    _, map_zero, add_zero] at hgrad
  exact hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_iff_hasFDerivAt.mp hgrad)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      (augLagrangian_zero_ineq f h g₀ kPeq 1 y ν 0).symm))
theorem hasGradientAt_eqAugLagrangian_nu (kPeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν :
    EuclideanSpace ℝ (Fin p)) : HasGradientAt (fun ν' ↦ eqAugLagrangian f h kPeq x ν') (h x) ν :=
  hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_augLagrangian_nu f h 0 kPeq 1 x ν 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun ν' ↦ (augLagrangian_zero_ineq f h 0 kPeq 1 x ν' 0).symm))
/-- **Preconditioned primal–dual gradient-flow structure of equality-constrained SPPID**
(Corollary 4.1(ii)). -/
theorem unified_pid_framework_item2 {f h} (kPeq kIeq kDeq : ℝ) {x : EuclideanSpace ℝ (Fin n)} (ν :
    EuclideanSpace ℝ (Fin p)) (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    eqSPPIDPrimalField f h kPeq kDeq x ν = -(sppidMetricMatrix h kDeq x)⁻¹.toEuclideanLin
    (gradient (fun y ↦ eqAugLagrangian f h kPeq y ν) x) ∧ sppidEqDualField h kIeq x = kIeq •
    gradient (fun ν' ↦ eqAugLagrangian f h kPeq x ν') ν := by
  rw [eqSPPIDPrimalField_def, (hasGradientAt_eqAugLagrangian_x kPeq ν hf hh).gradient,
    sppidEqDualField_def, (hasGradientAt_eqAugLagrangian_nu f h kPeq x ν).gradient]
  exact ⟨rfl, rfl⟩
theorem hasDerivWithinAt_eqSPPID_iff_eqAugLagrangian_flow {f h} (kPeq kIeq kDeq : ℝ) {x : ℝ →
    EuclideanSpace ℝ (Fin n)} {ν : ℝ → EuclideanSpace ℝ (Fin p)} {s : Set ℝ} {t : ℝ} (hf :
    DifferentiableAt ℝ f (x t)) (hh : DifferentiableAt ℝ h (x t)) : HasDerivWithinAt (fun r ↦
    eqPack (x r) (ν r)) (eqSPPIDField f h kPeq kIeq kDeq (eqPack (x t) (ν t))) s t ↔
    HasDerivWithinAt x (-(sppidMetricMatrix h kDeq (x t))⁻¹.toEuclideanLin (gradient (fun y ↦
    eqAugLagrangian f h kPeq y (ν t)) (x t))) s t ∧ HasDerivWithinAt ν (kIeq • gradient (fun ν' ↦
    eqAugLagrangian f h kPeq (x t) ν') (ν t)) s t := by
  obtain ⟨hp, hd⟩ := unified_pid_framework_item2 kPeq kIeq kDeq (ν t) hf hh
  rw [eqSPPIDField_eqPack, hasDerivWithinAt_eqPack_iff, hp, hd]
theorem eqSPPIDField_sppi (kPeq kIeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ
    (Fin p)) : eqSPPIDField f h kPeq kIeq 0 (eqPack x ν) = eqPack (-(gradient f x +
    (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x))) (kIeq • h x) := by
  rw [eqSPPIDField_eqPack, eqSPPIDPrimalField_def, sppidMetricMatrix_zero_gain, inv_one,
    sppidEqDualField_def]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
theorem eqSPPIDField_arrowHurwiczUzawa (kIeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν :
    EuclideanSpace ℝ (Fin p)) : eqSPPIDField f h 0 kIeq 0 (eqPack x ν) = eqPack (-(gradient f x +
    (jacobianMatrix h x)ᵀ.toEuclideanLin ν)) (kIeq • h x) := by
  simpa only [zero_smul, add_zero] using eqSPPIDField_sppi f h 0 kIeq x ν
end UnifiedPIDFramework
/-! ### 3. Global Diffeomorphism and PI-CMO Trajectory Conjugacy (Lemma 4.1) -/
section GlobalDiffeomorphism
variable {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
/-- Coordinate transformation `T(x, λ) = (x, λ - k_p^eq h(x))` mapping PI-CMO to SPPI. -/
def piCmoDiffeo (kPeq : ℝ) (z : EqState n p) : EqState n p :=
  eqPack (eqPrimal z) (eqNu z - kPeq • h (eqPrimal z))
/-- Explicit inverse coordinate transformation `T⁻¹(x, ν) = (x, ν + k_p^eq h(x))`. -/
def piCmoDiffeoInv (kPeq : ℝ) (z : EqState n p) : EqState n p :=
  eqPack (eqPrimal z) (eqNu z + kPeq • h (eqPrimal z))
section DiffeoSimp
variable (kPeq : ℝ) (z : EqState n p)
theorem piCmoDiffeo_def : piCmoDiffeo h kPeq z = eqPack (eqPrimal z) (eqNu z - kPeq • h (eqPrimal
    z)) := by rfl
@[simp, grind =] theorem piCmoDiffeo_eqPack (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ
    (Fin p)) : piCmoDiffeo h kPeq (eqPack x lam) = eqPack x (lam - kPeq • h x) := by rfl
@[simp, grind =] theorem eqPrimal_piCmoDiffeo : eqPrimal (piCmoDiffeo h kPeq z) = eqPrimal z := by
  rfl
@[simp, grind =] theorem eqNu_piCmoDiffeo : eqNu (piCmoDiffeo h kPeq z) = eqNu z - kPeq • h
    (eqPrimal z) := by rfl
theorem piCmoDiffeoInv_def : piCmoDiffeoInv h kPeq z = eqPack (eqPrimal z) (eqNu z + kPeq • h
    (eqPrimal z)) := by rfl
theorem piCmoDiffeoInv_eq_neg_gain : piCmoDiffeoInv h kPeq z = piCmoDiffeo h (-kPeq) z := by
  rw [piCmoDiffeoInv_def, piCmoDiffeo_def, neg_smul, sub_neg_eq_add]
@[simp, grind =] theorem piCmoDiffeo_leftInv : piCmoDiffeoInv h kPeq (piCmoDiffeo h kPeq z) = z :=
  by rw [piCmoDiffeoInv_def, eqPrimal_piCmoDiffeo, eqNu_piCmoDiffeo, sub_add_cancel, eqPack_eta]
@[simp, grind =] theorem piCmoDiffeo_rightInv : piCmoDiffeo h kPeq (piCmoDiffeoInv h kPeq z) = z :=
  by rw [piCmoDiffeo_def, piCmoDiffeoInv_def, eqPrimal_eqPack, eqNu_eqPack, add_sub_cancel_right,
       eqPack_eta]
end DiffeoSimp
/-- **Global diffeomorphism** (Lemma 4.1). -/
theorem piCmoDiffeo_bijective (kPeq : ℝ) : Function.Bijective (piCmoDiffeo h kPeq) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨piCmoDiffeoInv h kPeq, piCmoDiffeo_leftInv h kPeq, piCmoDiffeo_rightInv h kPeq⟩
theorem contDiff_piCmoDiffeo {r : ℕ∞ω} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hh : ContDiff ℝ r h) (kPeq : ℝ) : ContDiff ℝ r (piCmoDiffeo h kPeq) :=
  let hprim : ContDiff ℝ r (eqPrimal (n := n) (p := p)) := eqPrimal.contDiff
  (eqPackCLM n p).contDiff.comp (hprim.prodMk (eqNu.contDiff.sub ((hh.comp hprim).const_smul kPeq)))
theorem contDiff_piCmoDiffeoInv {r : ℕ∞ω} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin
    p)} (hh : ContDiff ℝ r h) (kPeq : ℝ) : ContDiff ℝ r (piCmoDiffeoInv h kPeq) := by
  rw [show piCmoDiffeoInv h kPeq = piCmoDiffeo h (-kPeq) from funext (piCmoDiffeoInv_eq_neg_gain h
    kPeq)]; exact contDiff_piCmoDiffeo hh (-kPeq)
/-- Block-lower-triangular Jacobian matrix `[[I_n, 0], [-k_p^eq J_h(x), I_p]]` of `piCmoDiffeo`. -/
def piCmoJacobianMatrix (kPeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ :=
  Matrix.fromBlocks 1 0 (-kPeq • jacobianMatrix h x) 1
theorem piCmoJacobianMatrix_def (kPeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) : piCmoJacobianMatrix h
    kPeq x = Matrix.fromBlocks 1 0 (-kPeq • jacobianMatrix h x) 1 := by rfl
private lemma piCmoJacobianMatrix_toEuclideanLin_eqPack (kPeq : ℝ) (x dx : EuclideanSpace ℝ (Fin
    n)) (dlam : EuclideanSpace ℝ (Fin p)) : (piCmoJacobianMatrix h kPeq x).toEuclideanLin (eqPack
    dx dlam) = eqPack dx (dlam - kPeq • (jacobianMatrix h x).toEuclideanLin dx) := by
  ext (i | i)
  · simp [piCmoJacobianMatrix_def, eqPack_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · change ((piCmoJacobianMatrix h kPeq x) *ᵥ (eqPack dx dlam).ofLp) (Sum.inr i) =
      dlam i - kPeq * (jacobianMatrix h x *ᵥ dx.ofLp) i
    simp only [piCmoJacobianMatrix_def, eqPack_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul,
      Finset.sum_neg_distrib, mul_assoc]; rw [← Finset.mul_sum]; ring
theorem hasFDerivAt_piCmoDiffeo {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (kPeq :
    ℝ) {z : EqState n p} (hh : DifferentiableAt ℝ h (eqPrimal z)) : HasFDerivAt (piCmoDiffeo h
    kPeq) (piCmoJacobianMatrix h kPeq (eqPrimal z)).toEuclideanLin.toContinuousLinearMap z := by
  have hdual := eqNu.hasFDerivAt.sub ((hh.hasFDerivAt.comp z eqPrimal.hasFDerivAt).const_smul kPeq)
  refine ((eqPackCLM n p).hasFDerivAt.comp z (eqPrimal.hasFDerivAt.prodMk hdual)).congr_fderiv ?_
  ext w k; conv_rhs => rw [← eqPack_eta w]
  change (eqPack (eqPrimal w) (eqNu w - kPeq • (fderiv ℝ h (eqPrimal z)) (eqPrimal w))) k =
    ((piCmoJacobianMatrix h kPeq (eqPrimal z)).toEuclideanLin (eqPack (eqPrimal w) (eqNu w))) k
  rw [piCmoJacobianMatrix_toEuclideanLin_eqPack, jacobianMatrix_toEuclideanLin_apply hh]
@[simp, grind =] theorem det_piCmoJacobianMatrix (kPeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (piCmoJacobianMatrix h kPeq x).det = 1 := by simp [piCmoJacobianMatrix_def]
theorem isUnit_piCmoJacobianMatrix (kPeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsUnit (piCmoJacobianMatrix h kPeq x) := (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)
/-- Primal vector field `-∇f(x) - J_h(x)ᵀ λ` of the PI-CMO system. -/
def piCmoPrimalField (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) := -gradient f x - (jacobianMatrix h x)ᵀ.toEuclideanLin lam
theorem piCmoPrimalField_def (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) :
    piCmoPrimalField f h x lam = -gradient f x - (jacobianMatrix h x)ᵀ.toEuclideanLin lam := by rfl
/-- Full PI-CMO vector field `(ẋ, λ̇) = (-∇f(x) - J_h(x)ᵀ λ, k_i^eq h(x) + k_p^eq J_h(x) ẋ)`. -/
def piCmoField (kPeq kIeq : ℝ) (w : EqState n p) : EqState n p :=
  let x := eqPrimal w; let xDot := piCmoPrimalField f h x (eqNu w)
  eqPack xDot (kIeq • h x + kPeq • (jacobianMatrix h x).toEuclideanLin xDot)
theorem piCmoField_def (kPeq kIeq : ℝ) (w : EqState n p) : piCmoField f h kPeq kIeq w = eqPack
    (piCmoPrimalField f h (eqPrimal w) (eqNu w)) (kIeq • h (eqPrimal w) + kPeq • (jacobianMatrix h
    (eqPrimal w)).toEuclideanLin (piCmoPrimalField f h (eqPrimal w) (eqNu w))) := by rfl
theorem piCmoJacobianMatrix_mul_piCmoField (kPeq kIeq : ℝ) (w : EqState n p) :
    (piCmoJacobianMatrix h kPeq (eqPrimal w)).toEuclideanLin (piCmoField f h kPeq kIeq w) =
    eqSPPIDField f h kPeq kIeq 0 (piCmoDiffeo h kPeq w) := by
  rw [piCmoField_def, piCmoJacobianMatrix_toEuclideanLin_eqPack, piCmoDiffeo_def,
    eqSPPIDField_sppi, piCmoPrimalField_def]
  congr 1 <;> [rw [sub_add_cancel, neg_add, sub_eq_add_neg]; abel]
/-- **Smooth trajectory conjugacy between PI-CMO and SPPI** (`eq_constraints.tex:92`). -/
theorem hasDerivWithinAt_piCmo_iff_sppi {f h} (kPeq kIeq : ℝ) {w : ℝ → EqState n p} {s : Set ℝ} {t
    : ℝ} (hh : DifferentiableAt ℝ h (eqPrimal (w t))) : HasDerivWithinAt w (piCmoField f h kPeq
    kIeq (w t)) s t ↔ HasDerivWithinAt (fun r ↦ piCmoDiffeo h kPeq (w r)) (eqSPPIDField f h kPeq
    kIeq 0 (piCmoDiffeo h kPeq (w t))) s t := by
  refine ⟨fun hw ↦ ?_, fun hz ↦ ?_⟩
  · simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
      piCmoJacobianMatrix_mul_piCmoField] using
      (hasFDerivAt_piCmoDiffeo kPeq hh).comp_hasDerivWithinAt t hw
  · have hinv_fd : HasFDerivAt (piCmoDiffeoInv h kPeq)
        (piCmoJacobianMatrix h (-kPeq) (eqPrimal (w t))).toEuclideanLin.toContinuousLinearMap
        (piCmoDiffeo h kPeq (w t)) := by
      rw [show piCmoDiffeoInv h kPeq = piCmoDiffeo h (-kPeq) from funext
        (piCmoDiffeoInv_eq_neg_gain h kPeq)]
      exact hasFDerivAt_piCmoDiffeo (-kPeq) (z := piCmoDiffeo h kPeq (w t))
        (by rwa [eqPrimal_piCmoDiffeo])
    refine ((hinv_fd.comp_hasDerivWithinAt t hz).congr
      (fun r _ ↦ (piCmoDiffeo_leftInv h kPeq (w r)).symm)
      (piCmoDiffeo_leftInv h kPeq (w t)).symm).congr_deriv ?_
    change (piCmoJacobianMatrix h (-kPeq) (eqPrimal (w t))).toEuclideanLin
        (eqSPPIDField f h kPeq kIeq 0 (piCmoDiffeo h kPeq (w t))) = piCmoField f h kPeq kIeq (w t)
    rw [piCmoDiffeo_def, eqSPPIDField_sppi, piCmoJacobianMatrix_toEuclideanLin_eqPack,
      piCmoField_def, piCmoPrimalField_def, sub_add_cancel]
    congr 1 <;> [rw [neg_add, sub_eq_add_neg]; rw [neg_smul, sub_neg_eq_add, neg_add,
      ← sub_eq_add_neg]]
end GlobalDiffeomorphism
/-! ### 4. Projected-Gradient Limit as `k_d^eq → ∞` (Lemma 4.2) -/
section ProjectedGradientLimit
variable {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
/-- Orthogonal projector formula `Π(x) = I_n - J_h(x)ᵀ (J_h(x) J_h(x)ᵀ)⁻¹ J_h(x)`. -/
def eqKerProjector (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (jacobianMatrix h x)ᵀ * (jacobianMatrix h x * (jacobianMatrix h x)ᵀ)⁻¹ * jacobianMatrix h x
theorem eqKerProjector_def (x : EuclideanSpace ℝ (Fin n)) : eqKerProjector h x = 1 -
    (jacobianMatrix h x)ᵀ * (jacobianMatrix h x * (jacobianMatrix h x)ᵀ)⁻¹ * jacobianMatrix h x :=
    by rfl
theorem eqKerProjector_eq_kerProjector {h x} (hlicq : HasEqLICQ (n := n) (p := p) h x) :
    eqKerProjector h x = Optimization.kerProjector (jacobianMatrix h x) := by
  rw [eqKerProjector_def, ← Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul hlicq]
theorem eqKerProjector_mul_transpose {h x} (hlicq : HasEqLICQ (n := n) (p := p) h x) :
    eqKerProjector h x * (jacobianMatrix h x)ᵀ = 0 := by
  rw [eqKerProjector_eq_kerProjector hlicq, Optimization.kerProjector_mul_transpose]
theorem jacobianMatrix_mul_eqKerProjector {h x} (hlicq : HasEqLICQ (n := n) (p := p) h x) :
    jacobianMatrix h x * eqKerProjector h x = 0 := by
  rw [eqKerProjector_eq_kerProjector hlicq, Optimization.mul_kerProjector]
/-- Limiting projected-gradient vector field `F_∞(x, ν) = (-Π(x) ∇f(x), k_i^eq h(x))`. -/
def eqProjectedGradField (kIeq : ℝ) (z : EqState n p) : EqState n p :=
  eqPack (-(eqKerProjector h (eqPrimal z)).toEuclideanLin (gradient f (eqPrimal z)))
    (kIeq • h (eqPrimal z))
theorem eqProjectedGradField_def (kIeq : ℝ) (z : EqState n p) : eqProjectedGradField f h kIeq z =
    eqPack (-(eqKerProjector h (eqPrimal z)).toEuclideanLin (gradient f (eqPrimal z))) (kIeq • h
    (eqPrimal z)) := by rfl
@[simp, grind =] theorem eqProjectedGradField_eqPack (kIeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν
    : EuclideanSpace ℝ (Fin p)) : eqProjectedGradField f h kIeq (eqPack x ν) = eqPack
    (-(eqKerProjector h x).toEuclideanLin (gradient f x)) (kIeq • h x) := by rfl
@[simp, grind =] theorem eqPrimal_eqProjectedGradField (kIeq : ℝ) (z : EqState n p) : eqPrimal
    (eqProjectedGradField f h kIeq z) = -(eqKerProjector h (eqPrimal z)).toEuclideanLin (gradient
    f (eqPrimal z)) := by rfl
@[simp, grind =] theorem eqNu_eqProjectedGradField (kIeq : ℝ) (z : EqState n p) : eqNu
    (eqProjectedGradField f h kIeq z) = kIeq • h (eqPrimal z) := by rfl
/-- Woodbury identity `M(x)⁻¹ = I_n - J_h(x)ᵀ ((k_d^eq)⁻¹ • I_p + J_h(x) J_h(x)ᵀ)⁻¹ J_h(x)`. -/
theorem sppidMetricMatrix_inv_eq_woodbury {kDeq : ℝ} (hkDeq : 0 < kDeq) (x : EuclideanSpace ℝ (Fin
    n)) : (sppidMetricMatrix h kDeq x)⁻¹ = 1 - (jacobianMatrix h x)ᵀ * (kDeq⁻¹ • (1 : Matrix (Fin
    p) (Fin p) ℝ) + jacobianMatrix h x * (jacobianMatrix h x)ᵀ)⁻¹ * jacobianMatrix h x := by
  have hunit := sppidMetricMatrix_isUnit h hkDeq.le x; rw [sppidMetricMatrix_def] at hunit ⊢
  have hw := Matrix.woodbury_inv_add_smul_mul_of_isUnit (A₁ := (1 : Matrix (Fin n) (Fin n) ℝ))
    (A₂ := (jacobianMatrix h x)ᵀ) (A₄ := jacobianMatrix h x) hkDeq.ne' isUnit_one hunit
  rwa [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at hw
theorem sppidMetricMatrix_inv_eq_eqKerProjector_zero (h₀ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin 0)) (kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) : (sppidMetricMatrix h₀
    kDeq x)⁻¹ = eqKerProjector h₀ x := by
  have hJtJ : (jacobianMatrix h₀ x)ᵀ * jacobianMatrix h₀ x = 0 := by ext i j; simp
  have hzero : (jacobianMatrix h₀ x)ᵀ * (jacobianMatrix h₀ x * (jacobianMatrix h₀ x)ᵀ)⁻¹ *
      jacobianMatrix h₀ x = 0 := by ext i j; simp
  rw [sppidMetricMatrix_def, hJtJ, smul_zero, add_zero, inv_one, eqKerProjector_def, hzero,
    sub_zero]
section WoodburyRateBound
open scoped Matrix.Norms.L2Operator
/-- **Quantitative `L²` operator-norm error bound (Lemma 4.2(i))**. -/
theorem l2_opNorm_sppidMetricMatrix_inv_sub_eqKerProjector_le [NeZero p] {h x}
    (hlicq : HasEqLICQ (n := n) (p := p) h x) {kDeq : ℝ} (hkDeq : 0 < kDeq) :
    ‖(sppidMetricMatrix h kDeq x)⁻¹ - eqKerProjector h x‖ ≤
      (eqGram_isHermitian h x).maxEigenvalue /
        (kDeq * (eqGram_isHermitian h x).minEigenvalue ^ 2) := by
  let J := jacobianMatrix h x; let G := J * Jᵀ
  have hG_pd := hlicq.posDef_mul_transpose; have hG_herm := eqGram_isHermitian h x
  let B : Matrix (Fin p) (Fin p) ℝ := kDeq⁻¹ • 1 + G
  have h1_pd := (Matrix.PosDef.one (n := Fin p) (R := ℝ)).smul (inv_pos.mpr hkDeq)
  have hB_pd : B.PosDef := h1_pd.add hG_pd
  have hid : (sppidMetricMatrix h kDeq x)⁻¹ - eqKerProjector h x =
      kDeq⁻¹ • (Jᵀ * G⁻¹ * B⁻¹ * J) := by
    rw [sppidMetricMatrix_inv_eq_woodbury h hkDeq x, eqKerProjector_def]
    change (1 - Jᵀ * B⁻¹ * J) - (1 - Jᵀ * G⁻¹ * J) = kDeq⁻¹ • (Jᵀ * G⁻¹ * B⁻¹ * J)
    rw [sub_sub_sub_cancel_left, ← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.inv_sub_inv_eq hB_pd.isUnit hG_pd.isUnit,
      show B - G = kDeq⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) from add_sub_cancel_right _ _,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc Jᵀ G⁻¹ B⁻¹]
  have hG_min_pos : 0 < hG_herm.minEigenvalue := hG_pd.minEigenvalue_pos
  have hBinv_norm : ‖B⁻¹‖ ≤ hG_herm.minEigenvalue⁻¹ := by
    rw [hB_pd.l2_opNorm_inv_eq_inv_minEigenvalue]; refine inv_anti₀ hG_min_pos ?_
    linarith [Matrix.IsHermitian.le_minEigenvalue_add h1_pd.isHermitian hG_herm,
      Matrix.IsHermitian.minEigenvalue_congr (rfl : kDeq⁻¹ • 1 + G = B)
        (h1_pd.isHermitian.add hG_herm) hB_pd.isHermitian, h1_pd.minEigenvalue_pos]
  have hJJ_norm : ‖Jᵀ‖ * ‖J‖ = hG_herm.maxEigenvalue := by
    rw [show ‖J‖ = ‖Jᵀ‖ by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose J).symm, ← show ‖G‖ = ‖Jᵀ‖ * ‖Jᵀ‖ by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
          Matrix.l2_opNorm_conjTranspose_mul_self Jᵀ, hG_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
  rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkDeq.le)]
  have hmax_nn : 0 ≤ hG_herm.maxEigenvalue := by rw [← hJJ_norm]; positivity
  have hprod : ‖Jᵀ * G⁻¹ * B⁻¹ * J‖ ≤ hG_herm.maxEigenvalue / hG_herm.minEigenvalue ^ 2 := by
    calc ‖Jᵀ * G⁻¹ * B⁻¹ * J‖ ≤ ((‖Jᵀ‖ * ‖G⁻¹‖) * ‖B⁻¹‖) * ‖J‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
      _ = (‖Jᵀ‖ * ‖J‖) * ‖G⁻¹‖ * ‖B⁻¹‖ := by ring
      _ ≤ hG_herm.maxEigenvalue * hG_herm.minEigenvalue⁻¹ * hG_herm.minEigenvalue⁻¹ := by
          rw [hJJ_norm, hG_pd.l2_opNorm_inv_eq_inv_minEigenvalue]; gcongr
      _ = hG_herm.maxEigenvalue / hG_herm.minEigenvalue ^ 2 := by
          rw [sq, div_eq_mul_inv, mul_inv, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hkDeq.le)).trans_eq (by ring)
theorem tendsto_sppidMetricMatrix_inv_atTop {h x} (hlicq : HasEqLICQ (n := n) (p := p) h x) :
    Tendsto (fun kDeq : ℝ ↦ (sppidMetricMatrix h kDeq x)⁻¹) atTop (𝓝 (eqKerProjector h x)) := by
  by_cases hp : p = 0
  · subst hp; simp_rw [sppidMetricMatrix_inv_eq_eqKerProjector_zero]; exact tendsto_const_nhds
  · have : NeZero p := ⟨hp⟩
    let C := (eqGram_isHermitian h x).maxEigenvalue / (eqGram_isHermitian h x).minEigenvalue ^ 2
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with kDeq hkDeq
    exact (l2_opNorm_sppidMetricMatrix_inv_sub_eqKerProjector_le hlicq hkDeq).trans_eq
      (by dsimp only [C]; ring)
theorem tendsto_eqSPPIDField_atTop {h} (kPeq kIeq : ℝ) {x : EuclideanSpace ℝ (Fin n)} (ν :
    EuclideanSpace ℝ (Fin p)) (hlicq : HasEqLICQ h x) : Tendsto (fun kDeq : ℝ ↦ eqSPPIDField f h
    kPeq kIeq kDeq (eqPack x ν)) atTop (𝓝 (eqProjectedGradField f h kIeq (eqPack x ν))) := by
  let v := gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin (ν + kPeq • h x)
  have hMinv := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_sppidMetricMatrix_inv_atTop hlicq)
  have hv_lim : Tendsto (fun kDeq : ℝ ↦ -((sppidMetricMatrix h kDeq x)⁻¹.toEuclideanLin v)) atTop
      (𝓝 (-(eqKerProjector h x).toEuclideanLin (gradient f x))) := by
    rw [← show (eqKerProjector h x).toEuclideanLin v =
        (eqKerProjector h x).toEuclideanLin (gradient f x) by
      dsimp only [v]; rw [map_add, ← Matrix.mul_toEuclideanLin_apply,
        eqKerProjector_mul_transpose hlicq, Matrix.toEuclideanLin.map_zero, LinearMap.zero_apply,
        add_zero]]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ ?_)
      (by simpa only [zero_mul] using hMinv.mul_const ‖v‖))
    rw [neg_sub_neg, ← LinearMap.sub_apply, ← map_sub]
    exact (Matrix.norm_toEuclideanLin_le _ v).trans_eq (congrArg (· * ‖v‖) (norm_sub_rev _ _))
  simpa only [Function.comp_def, eqSPPIDField_eqPack, eqSPPIDPrimalField_def,
    sppidEqDualField_def, eqProjectedGradField_eqPack] using
    ((continuous_eqPack n p).tendsto _).comp (hv_lim.prodMk_nhds tendsto_const_nhds)
/-- **Pointwise convergence and Woodbury rate bound** (Lemma 4.2(i)). -/
theorem kd_limit_item1 [NeZero p] {h} (kPeq kIeq : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (ν : EuclideanSpace ℝ (Fin p)) (hlicq : HasEqLICQ h x) :
    Tendsto (fun kDeq : ℝ ↦ eqSPPIDField f h kPeq kIeq kDeq (eqPack x ν)) atTop
        (𝓝 (eqProjectedGradField f h kIeq (eqPack x ν))) ∧ ∀ kDeq > 0,
        (sppidMetricMatrix h kDeq x)⁻¹ = 1 - (jacobianMatrix h x)ᵀ *
          (kDeq⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) + jacobianMatrix h x * (jacobianMatrix h x)ᵀ)⁻¹ *
          jacobianMatrix h x ∧ ‖(sppidMetricMatrix h kDeq x)⁻¹ - eqKerProjector h x‖ ≤
          (eqGram_isHermitian h x).maxEigenvalue /
            (kDeq * (eqGram_isHermitian h x).minEigenvalue ^ 2) :=
  ⟨tendsto_eqSPPIDField_atTop f kPeq kIeq ν hlicq, fun _ hkD ↦
    ⟨sppidMetricMatrix_inv_eq_woodbury h hkD x,
      l2_opNorm_sppidMetricMatrix_inv_sub_eqKerProjector_le hlicq hkD⟩⟩
end WoodburyRateBound
private lemma eq_of_hasDerivWithinAt_zero_Icc {a b : ℝ} (hab : a ≤ b) {φ : ℝ → EuclideanSpace ℝ
    (Fin p)} (hcont : ContinuousOn φ (Set.Icc a b)) (hderiv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt
    φ 0 (Set.Ici s) s) : φ b = φ a := by
  ext i; let φi : ℝ → ℝ := fun s ↦ φ s i
  have hcont_i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hcont
  have hder_i : ∀ s ∈ Set.Ico a b, HasDerivWithinAt φi 0 (Set.Ici s) s := fun s hs ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s
      (hderiv s hs)).congr_deriv (map_zero _)
  have h1 : φi b ≤ φi a := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hcont_i hder_i
      (fun s _ ↦ by simp : ∀ s ∈ Set.Ico a b, (0 : ℝ) ≤ -(0 : ℝ) * φi s) ⟨hab, le_rfl⟩
  have h2 : -φi b ≤ -φi a := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hcont_i.neg
      (fun s hs ↦ (hder_i s hs).neg.congr_deriv neg_zero)
      (fun s _ ↦ by simp : ∀ s ∈ Set.Ico a b, (0 : ℝ) ≤ -(0 : ℝ) * (-φi s)) ⟨hab, le_rfl⟩
  linarith
/-- **Forward invariance of `ℳ` under `F_∞`** (Lemma 4.2(ii)). -/
theorem kd_limit_item2 {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hh : ContDiff ℝ
    1 h) (kIeq : ℝ) {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hM_sub :
    eqFeasibleManifold h ⊆ U) (hU_licq : ∀ x ∈ U, HasEqLICQ h x) {z : ℝ → EqState n p} (hz : ∀ t ≥
    0, HasDerivWithinAt z (eqProjectedGradField f h kIeq (z t)) (Set.Ici 0) t) (hz0 : eqPrimal (z
    0) ∈ eqFeasibleManifold h) : (∀ t ≥ 0, eqPrimal (z t) ∈ eqFeasibleManifold h) ∧ (∀ t ≥ 0, eqNu
    (z t) = eqNu (z 0)) := by
  have hh_diff : Differentiable ℝ h := hh.differentiable one_ne_zero
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ eqPrimal (z t)
  have hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x
      (-(eqKerProjector h (x t)).toEuclideanLin (gradient f (x t))) (Set.Ici 0) t := fun t ht ↦ by
    simpa [Function.comp_def] using eqPrimal.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hnu_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun r ↦ eqNu (z r)) (kIeq • h (x t)) (Set.Ici 0) t :=
    fun t ht ↦ by simpa [Function.comp_def] using eqNu.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hhx_deriv_zero : ∀ s ≥ 0, x s ∈ U → HasDerivWithinAt (fun r ↦ h (x r)) 0 (Set.Ici s) s :=
    fun s hs hxU ↦ (((hh_diff (x s)).hasFDerivAt.comp_hasDerivWithinAt s (hx_deriv s hs)).mono
      (Set.Ici_subset_Ici.mpr hs)).congr_deriv <| by
        change (fderiv ℝ h (x s)) (-(eqKerProjector h (x s)).toEuclideanLin (gradient f (x s))) = 0
        rw [← jacobianMatrix_toEuclideanLin_apply (hh_diff (x s)), map_neg, ←
          Matrix.mul_toEuclideanLin_apply, jacobianMatrix_mul_eqKerProjector (hU_licq (x s) hxU),
          Matrix.toEuclideanLin.map_zero, LinearMap.zero_apply, neg_zero]
  let I := Set.Ici (0 : ℝ); let _ : ConnectedSpace I := Subtype.connectedSpace isConnected_Ici
  let S : Set I := (fun t : I ↦ h (x t.1)) ⁻¹' {0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hx_cont t₀.1 t₀.2).preimage_mem_nhdsWithin (hU_open.mem_nhds (hM_sub ht₀)))
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) fun t₁ ht₁ ↦ ?_
    obtain ⟨hd1, hd2⟩ := abs_lt.mp
      (by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp ht₁ : |t₁.1 - t₀.1| < δ)
    change h (x t₁.1) = 0; change h (x t₀.1) = 0 at ht₀
    have hxU : ∀ s, (t₀.1 ≤ s ∧ s ≤ t₁.1) ∨ (t₁.1 ≤ s ∧ s ≤ t₀.1) → x s ∈ U := by
      rintro s (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith,
          by linarith⟩, t₀.2.trans h1⟩
      · exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith,
          by linarith⟩, t₁.2.trans h1⟩
    rcases le_total t₀.1 t₁.1 with hle | hle
    · exact (eq_of_hasDerivWithinAt_zero_Icc hle (hh.continuous.comp_continuousOn
        (hx_cont.mono fun s hs ↦ t₀.2.trans hs.1)) fun s hs ↦ hhx_deriv_zero s (t₀.2.trans hs.1)
          (hxU s (Or.inl ⟨hs.1, hs.2.le⟩))).trans ht₀
    · exact (eq_of_hasDerivWithinAt_zero_Icc hle (hh.continuous.comp_continuousOn
        (hx_cont.mono fun s hs ↦ t₁.2.trans hs.1)) fun s hs ↦ hhx_deriv_zero s (t₁.2.trans hs.1)
          (hxU s (Or.inr ⟨hs.1, hs.2.le⟩))).symm.trans ht₀
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨isClosed_singleton.preimage
    (hh.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hx_cont)), hS_open⟩
    ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩, hz0⟩
  have hM_all : ∀ t ≥ 0, x t ∈ eqFeasibleManifold h := fun t ht ↦
    show (⟨t, ht⟩ : I) ∈ S from hS_univ ▸ Set.mem_univ _
  have hnu_cont : ContinuousOn (fun r ↦ eqNu (z r)) (Set.Ici 0) := fun r hr ↦
    (hnu_deriv r hr).continuousWithinAt
  refine ⟨hM_all, fun t ht ↦ eq_of_hasDerivWithinAt_zero_Icc ht
    (hnu_cont.mono Set.Icc_subset_Ici_self) fun s hs ↦ ?_⟩
  exact (show kIeq • h (x s) = 0 by
    rw [(mem_eqFeasibleManifold_iff h (x s)).mp (hM_all s hs.1), smul_zero]) ▸
    (hnu_deriv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
/-- Closed-form Lagrange multiplier `λ⋆ = -(J_h(x⋆) J_h(x⋆)ᵀ)⁻¹ J_h(x⋆) ∇f(x⋆)`. -/
def eqProjectedMultiplier (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  -((jacobianMatrix h x * (jacobianMatrix h x)ᵀ)⁻¹ * jacobianMatrix h x).toEuclideanLin
    (gradient f x)
theorem eqProjectedMultiplier_def (x : EuclideanSpace ℝ (Fin n)) : eqProjectedMultiplier f h x =
    -((jacobianMatrix h x * (jacobianMatrix h x)ᵀ)⁻¹ * jacobianMatrix h x).toEuclideanLin
    (gradient f x) := by rfl
/-- **Equilibria and Lagrange multiplier recovery for `F_∞`** (Lemma 4.2(iii)). -/
theorem kd_limit_item3 {h} (kIeq : ℝ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ eqFeasibleManifold h) (hlicq : HasEqLICQ (n := n) (p := p) h xStar)
    (νStar : EuclideanSpace ℝ (Fin p)) :
    (eqProjectedGradField f h kIeq (eqPack xStar νStar) = 0 ↔
        ∃ lamStar, IsEqKKT f h xStar lamStar) ∧ ∀ lamStar, IsEqKKT f h xStar lamStar ↔
        eqProjectedGradField f h kIeq (eqPack xStar νStar) = 0 ∧
          lamStar = eqProjectedMultiplier f h xStar := by
  let J := jacobianMatrix h xStar
  have hh0 : h xStar = 0 := (mem_eqFeasibleManifold_iff h xStar).mp hxStar
  have hGu :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Optimization.isUnit_mul_transpose_of_injective hlicq)
  have hF0_iff : eqProjectedGradField f h kIeq (eqPack xStar νStar) = 0 ↔
      (eqKerProjector h xStar).toEuclideanLin (gradient f xStar) = 0 := by
    rw [eqProjectedGradField_eqPack, hh0, smul_zero, eqPack_eq_zero_iff, neg_eq_zero, and_iff_left
      rfl]
  have hchar : ∀ lamStar, IsEqKKT f h xStar lamStar ↔
      eqProjectedGradField f h kIeq (eqPack xStar νStar) = 0 ∧
        lamStar = eqProjectedMultiplier f h xStar := fun lamStar ↦ by
    rw [isEqKKT_iff, hF0_iff]; refine ⟨fun ⟨hstat, _⟩ ↦ ?_, fun ⟨hproj0, hlam⟩ ↦ ?_⟩
    · have hgf : gradient f xStar = -Jᵀ.toEuclideanLin lamStar := eq_neg_of_add_eq_zero_left hstat
      refine ⟨by rw [hgf, map_neg, ← Matrix.mul_toEuclideanLin_apply,
          eqKerProjector_mul_transpose hlicq, Matrix.toEuclideanLin.map_zero, LinearMap.zero_apply,
          neg_zero], ?_⟩
      rw [eqProjectedMultiplier_def, hgf, map_neg, neg_neg, ← Matrix.mul_toEuclideanLin_apply,
        Matrix.mul_assoc (J * Jᵀ)⁻¹ J Jᵀ, Matrix.nonsing_inv_mul (J * Jᵀ) hGu]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    · subst hlam; refine ⟨?_, hh0⟩; rw [eqKerProjector_def, map_sub, LinearMap.sub_apply] at hproj0
      rw [eqProjectedMultiplier_def, map_neg, ← Matrix.mul_toEuclideanLin_apply, ←
        Matrix.mul_assoc Jᵀ (J * Jᵀ)⁻¹ J, ← sub_eq_add_neg]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using hproj0
  exact ⟨⟨fun hF0 ↦ ⟨eqProjectedMultiplier f h xStar, (hchar _).mpr ⟨hF0, rfl⟩⟩,
    fun ⟨lamStar, hk⟩ ↦ ((hchar lamStar).mp hk).1⟩, hchar⟩
end ProjectedGradientLimit
/-! ### 5. Concrete `Fin 2 × Fin 1` Verification -/
section ConcreteWitness
open scoped Matrix.Norms.L2Operator
/-- Concrete nontrivial `Fin 2 × Fin 1` equality-constrained witness `min (1/2)x₀² + (1/2)x₁²`
subject to `x₀ + x₁ - 2 = 0`. -/
theorem equality_framework_witness_fin2_fin1 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 / 2 * (y 0) ^ 2 + 1 / 2 * (y 1) ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun y ↦
      WithLp.toLp 2 (fun _ ↦ y 0 + y 1 - 2)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let νStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let xOff : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    HasEqLICQ h xStar ∧ IsEqKKT f h xStar νStar ∧ νStar 0 ≠ 0 ∧
      sppidMetricMatrix h 1 xStar 0 1 ≠ 0 ∧ eqSPPIDField f h 1 1 1 (eqPack xStar νStar) = 0 ∧
      Function.Bijective (piCmoDiffeo h 1) ∧ (piCmoJacobianMatrix h 1 xStar).det = 1 ∧
      ‖(sppidMetricMatrix h 1 xStar)⁻¹ - eqKerProjector h xStar‖ ≤
        (eqGram_isHermitian h xStar).maxEigenvalue /
          (1 * (eqGram_isHermitian h xStar).minEigenvalue ^ 2) ∧
      Tendsto (fun kDeq : ℝ ↦ eqSPPIDField f h 1 1 kDeq (eqPack xOff νStar)) atTop
        (𝓝 (eqProjectedGradField f h 1 (eqPack xOff νStar))) ∧
      eqProjectedGradField f h 1 (eqPack xStar 0) = 0 ∧
      eqProjectedMultiplier f h xStar = νStar := by
  intro f h xStar νStar xOff
  have hgradH : ∀ x, gradient (fun y ↦ h y 0) x = WithLp.toLp 2 ![1, 1] := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr <| (((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
      (x := x)).add ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := x)) |>.sub_const
      2).congr_fderiv <| by ext v; change v 0 + v 1 = ⟪WithLp.toLp 2 ![1, 1], v⟫; simp
        [PiLp.inner_apply, Fin.sum_univ_two]).gradient
  have hgradF : gradient f xStar = WithLp.toLp 2 ![xStar 0, xStar 1] :=
    (hasGradientAt_iff_hasFDerivAt.mpr <| ((((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
      (x := xStar)).pow 2).const_mul (1 / 2) |>.add ((((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
      (x := xStar)).pow 2).const_mul (1 / 2))).congr_fderiv <| by ext v; simp only [add_apply,
        smul_apply, PiLp.proj_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one,
        InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring).gradient
  have hlicq_all : ∀ x, HasEqLICQ h x := fun x ↦ by
    rw [hasEqLICQ_iff_linearIndependent, Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    simpa [hgradH x] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hc
  have hkkt : IsEqKKT f h xStar νStar := by
    rw [isEqKKT_iff]; refine ⟨?_, by ext i; fin_cases i; simp [h, xStar]; norm_num⟩
    ext i; rw [PiLp.add_apply, jacobianMatrix_transpose_toEuclideanLin_eq_sum, Fin.sum_univ_one,
      hgradF, hgradH xStar]; fin_cases i <;> simp [xStar, νStar]
  have hM_ne : sppidMetricMatrix h 1 xStar 0 1 ≠ 0 := by
    rw [show sppidMetricMatrix h 1 xStar 0 1 = 1 by simp [sppidMetricMatrix_def,
      jacobianMatrix_apply, hgradH xStar, Matrix.mul_apply]]; norm_num
  obtain ⟨hproj0, hmult⟩ := ((kd_limit_item3 f 1 ((mem_eqFeasibleManifold_iff h xStar).mpr hkkt.2)
    (hlicq_all xStar) 0).2 νStar).mp hkkt
  exact ⟨hlicq_all xStar, hkkt, by simp [νStar], hM_ne,
    (eqSPPIDPack_eq_zero_iff_isEqKKT f h one_pos zero_le_one xStar νStar).mpr hkkt,
    piCmoDiffeo_bijective h 1, det_piCmoJacobianMatrix h 1 xStar,
    l2_opNorm_sppidMetricMatrix_inv_sub_eqKerProjector_le (hlicq_all xStar) one_pos,
    tendsto_eqSPPIDField_atTop f 1 1 νStar (hlicq_all xOff), hproj0, hmult.symm⟩
end ConcreteWitness
end
end Papers.arxiv_2609_31086
