module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 D. Y. Zhong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Contact Path Measure, Two-Point Action, and Large-Deviation Structure

Formalization of Section 4 (Assumption 4.1 through Theorem 4.8) of `arXiv:2609.19679v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the exact finite-`t`
normalization offset in Eq. (4.29) and a genuine `StandingAssumptions (Fin 1)` fixed-`t`
counterexample.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped ENNReal NNReal Matrix

/-! ### Section 4.1: Characteristic Separation, Constraint Density, and Degeneracy Limit -/

section SpectralAndConstraint
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every positive-semidefinite matrix has strictly positive pseudo-determinant. -/
theorem posSemidefPseudoDet_pos {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 < posSemidefPseudoDet A := by
  rw [posSemidefPseudoDet_of_isHermitian hA.isHermitian]
  exact Finset.prod_pos fun i _ ↦ by
    by_cases hi : hA.isHermitian.eigenvalues i = 0 <;>
      simp [hi, fun h ↦ lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm h)]

/-- For a positive-definite matrix, `posSemidefPseudoDet A` coincides with `A.det`. -/
theorem posSemidefPseudoDet_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    posSemidefPseudoDet A = A.det := by
  rw [posSemidefPseudoDet_of_isHermitian hA.isHermitian, hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [(hA.eigenvalues_pos i).ne']

/-- `stepNormalization Δt A` is strictly positive whenever `Δt > 0` and `A.PosSemidef`. -/
theorem stepNormalization_pos {Δt : ℝ} (hΔt : 0 < Δt) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 < stepNormalization Δt A :=
  stepNormalization_def Δt A ▸ mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (posSemidefPseudoDet_pos hA) _)

/-- For positive-definite `A`, `stepNormalization Δt A = (2π Δt)^(-n/2) (det A)^(-1/2)`. -/
theorem stepNormalization_of_posDef {Δt : ℝ} (_hΔt : 0 < Δt) {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    stepNormalization Δt A =
      (2 * Real.pi * Δt) ^ (-(Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) := by
  rw [stepNormalization_def, posSemidefPseudoDet_of_posDef hA,
    hA.isHermitian.rank_eq_card_non_zero_eigs,
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun i ↦ (hA.eigenvalues_pos i).ne')]

/-- Quadratic form nonnegativity `0 ≤ ⟪x, A x⟫` for positive-semidefinite real matrices. -/
theorem posSemidef_toEuclideanLin_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [real_inner_comm]; simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    using hA.dotProduct_mulVec_nonneg x.ofLp

/-- The `φ`-gradient of `quadContactPotential H₀ v A` is `charVelocity` (Eq. (4.2)). -/
theorem hasGradientAt_quadContactPotential (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {t : ℝ} {y φ : EuclideanSpace ℝ ι} (hA : (A t y).IsSymm) :
    HasGradientAt (fun φ' ↦ quadContactPotential H₀ v A t y φ') (charVelocity v A t y φ) φ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)
  have hq : HasFDerivAt (fun φ' ↦ (1 / 2 : ℝ) * ⟪φ', L φ'⟫_ℝ) (innerSL ℝ (L φ)) φ :=
    (((hasFDerivAt_id φ).inner ℝ L.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext h; simp only [one_div, id_eq, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
            smul_eq_mul, coe_innerSL_apply, L, Matrix.toEuclideanCLM_apply]
          have := hs φ h; rw [real_inner_comm ((A t y).toEuclideanLin φ) h]; linarith)
  exact ((((innerSL ℝ (v t y)).hasFDerivAt.const_add (H₀ t y)).add hq).congr_of_eventuallyEq
    (.of_forall fun _ ↦ by simp [quadContactPotential_apply, L])).congr_fderiv
    (by ext h; simp [charVelocity_apply, L])

theorem gradient_quadContactPotential (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {t : ℝ} {y φ : EuclideanSpace ℝ ι} (hA : (A t y).IsSymm) :
    gradient (fun φ' ↦ quadContactPotential H₀ v A t y φ') φ = charVelocity v A t y φ :=
  (hasGradientAt_quadContactPotential H₀ v A hA).gradient

theorem constraintOp_quadContactPotential (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {t : ℝ} {y φ : EuclideanSpace ℝ ι} (hA : (A t y).IsSymm) :
    constraintOp (quadContactPotential H₀ v A) t y φ =
      (1 / 2 : ℝ) * ⟪φ, (A t y).toEuclideanLin φ⟫_ℝ - H₀ t y := by
  rw [constraintOp_def, gradient_quadContactPotential H₀ v A hA, charVelocity_apply,
    quadContactPotential_apply, inner_add_right, real_inner_comm φ (v t y)]; ring

/-- Velocity-form identification (Eq. (4.21)). -/
theorem constraintLagrangian_quadContactPotential_pseudoInverse (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {t : ℝ} {y yDot : EuclideanSpace ℝ ι} (_hA : (A t y).IsSymm) :
    let φ := (A t y).hermitianPseudoInverse.toEuclideanLin (yDot - v t y)
    constraintLagrangian (quadContactPotential H₀ v A) t y φ yDot =
      velocityConstraintDensity H₀ v A t y yDot := by
  intro φ; have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_hermitianPseudoInverse (A t y))
  have hq : ⟪φ, (A t y).toEuclideanLin φ⟫_ℝ = ⟪yDot - v t y, φ⟫_ℝ := by
    rw [hs _ ((A t y).toEuclideanLin φ), show (A t y).hermitianPseudoInverse.toEuclideanLin
      ((A t y).toEuclideanLin φ) = ((A t y).hermitianPseudoInverse * A t y *
        (A t y).hermitianPseudoInverse).toEuclideanLin (yDot - v t y) by
      simp [φ, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      Matrix.hermitianPseudoInverse_mul_self_mul]
  rw [constraintLagrangian_apply, quadContactPotential_apply, velocityConstraintDensity_apply,
    hq, real_inner_comm yDot φ, inner_sub_left]; ring

/-- Under `yDot - v ∈ im A`, `charVelocity` at `φ = A⁺ (yDot - v)` equals `yDot`. -/
theorem charVelocity_pseudoInverse_eq_of_mem_range (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) {t : ℝ} {y yDot : EuclideanSpace ℝ ι}
    (hA : (A t y).IsSymm) (hmem : yDot - v t y ∈ LinearMap.range (A t y).toEuclideanLin) :
    charVelocity v A t y ((A t y).hermitianPseudoInverse.toEuclideanLin (yDot - v t y)) =
      yDot := by
  have hp := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff
    (Matrix.isHermitian_iff_isSymm.mpr hA) (yDot - v t y)).mpr hmem
  rw [charVelocity_apply, show (A t y).toEuclideanLin
      ((A t y).hermitianPseudoInverse.toEuclideanLin (yDot - v t y)) =
      (A t y).hermitianRangeProj.toEuclideanLin (yDot - v t y) by
    simp [Matrix.hermitianRangeProj_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
    hp, add_sub_cancel]

private lemma gradient_uncurry_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E → ℝ} {q : ℝ × E} (hφ : DifferentiableAt ℝ (Function.uncurry φ) q) :
    gradient (φ q.1) q.2 = (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ (Function.uncurry φ) q).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
  have hp : HasFDerivAt (fun x : E ↦ (q.1, x)) (ContinuousLinearMap.inr ℝ ℝ E) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa [Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using HasFDerivAt.comp q.2 hφ.hasFDerivAt hp)).gradient

private lemma hasDerivAt_uncurry_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E → ℝ} {γ : ℝ → E} {s : ℝ} {γ' : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (s, γ s)) (hγ : HasDerivAt γ γ' s) :
    HasDerivAt (fun τ ↦ φ τ (γ τ))
      (deriv (fun τ ↦ φ τ (γ s)) s + ⟪gradient (φ s) (γ s), γ'⟫_ℝ) s := by
  have hd := hφ.differentiableAt one_ne_zero
  have ht := hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (γ s)))
  have hc := hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hγ)
  rwa [show fderiv ℝ (Function.uncurry φ) (s, γ s) (1, γ') =
      deriv (fun τ ↦ φ τ (γ s)) s + ⟪gradient (φ s) (γ s), γ'⟫_ℝ by
    rw [show (1, γ') = ((1 : ℝ), (0 : E)) + ((0 : ℝ), γ') by ext <;> simp, map_add,
      show deriv (fun τ ↦ φ τ (γ s)) s = fderiv ℝ (Function.uncurry φ) (s, γ s) (1, 0) from
        by simpa [Function.comp_def] using ht.deriv, gradient_uncurry_eq hd]
    simp [ContinuousLinearMap.comp_apply, toDual_symm_apply]] at hc

/-- Along a `C^1` solution `S` of contact HJ and characteristic `γ`, `S(s, γ(s))` accumulates the
on-shell constraint density (Eqs. (4.4), (4.6)). -/
theorem action_along_characteristic (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {S : ℝ → EuclideanSpace ℝ ι → ℝ} {γ : ℝ → EuclideanSpace ℝ ι} {t : ℝ} (ht : 0 ≤ t)
    (hS : ContDiff ℝ 1 (Function.uncurry S)) (hH₀ : Continuous (Function.uncurry H₀))
    (hA_cont : Continuous (Function.uncurry A))
    (hγ : ∀ s ∈ Icc 0 t, HasDerivAt γ (charVelocity v A s (γ s) (gradient (S s) (γ s))) s)
    (hHJ : ∀ s ∈ Icc 0 t, deriv (fun τ ↦ S τ (γ s)) s +
      quadContactPotential H₀ v A s (γ s) (gradient (S s) (γ s)) = 0) :
    S t (γ t) = S 0 (γ 0) + ∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * ⟪gradient (S s) (γ s),
      (A s (γ s)).toEuclideanLin (gradient (S s) (γ s))⟫_ℝ - H₀ s (γ s)) := by
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun τ ↦ S τ (γ τ)) ((1 / 2 : ℝ) * ⟪gradient (S s) (γ s),
      (A s (γ s)).toEuclideanLin (gradient (S s) (γ s))⟫_ℝ - H₀ s (γ s)) s := fun s hs ↦ by
    have h0 := hHJ s hs; rw [quadContactPotential_apply] at h0
    have hc := hasDerivAt_uncurry_comp hS.contDiffAt (hγ s hs)
    rwa [show deriv (fun τ ↦ S τ (γ s)) s + ⟪gradient (S s) (γ s), charVelocity v A s (γ s)
        (gradient (S s) (γ s))⟫_ℝ = (1 / 2 : ℝ) * ⟪gradient (S s) (γ s),
        (A s (γ s)).toEuclideanLin (gradient (S s) (γ s))⟫_ℝ - H₀ s (γ s) by
      rw [charVelocity_apply, inner_add_right,
        real_inner_comm (v s (γ s)) (gradient (S s) (γ s))]
      linarith] at hc
  have hγ_c : ContinuousOn γ (Icc 0 t) := fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun s ↦ gradient (S s) (γ s)) (Icc 0 t) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (ℝ × EuclideanSpace ℝ ι)
        ℝ).continuous₂.comp₂ (hS.continuous_fderiv one_ne_zero) continuous_const)).congr
        (fun _ ↦ (gradient_uncurry_eq (hS.contDiffAt.differentiableAt one_ne_zero)).symm)
      |>.comp_continuousOn (continuousOn_id.prodMk hγ_c)
  have hcont : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * ⟪gradient (S s) (γ s),
      (A s (γ s)).toEuclideanLin (gradient (S s) (γ s))⟫_ℝ - H₀ s (γ s)) (Icc 0 t) :=
    (continuousOn_const.mul (hg.inner ((Matrix.continuous_toEuclideanCLM.continuousOn.comp
      (hA_cont.comp_continuousOn (continuousOn_id.prodMk hγ_c))
      (mapsTo_univ _ _)).clm_apply hg))).sub (hH₀.comp_continuousOn (continuousOn_id.prodMk hγ_c))
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hd s (by simpa [uIcc_of_le ht] using hs)) (hcont.intervalIntegrable_of_Icc ht)]

theorem charVelocity_zero_A (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (y φ : EuclideanSpace ℝ ι) : charVelocity v (fun _ _ ↦ 0) t y φ = v t y := by
  simp [charVelocity_apply]

@[simp] theorem rotationalCompensator_zero_A (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    rotationalCompensator H₀ v (fun _ _ ↦ 0) t y = 0 := by simp [rotationalCompensator_def]

theorem rotationalCompensator_smul_A (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (c t : ℝ) (y : EuclideanSpace ℝ ι) :
    rotationalCompensator H₀ v (fun s z ↦ c • A s z) t y =
      c • rotationalCompensator H₀ v A t y := by
  simp only [rotationalCompensator_def, Matrix.mul_smul, smul_mul_assoc, smul_add]

theorem tendsto_charVelocity_zero (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (y φ : EuclideanSpace ℝ ι) :
    Tendsto (fun M : Matrix ι ι ℝ ↦ charVelocity v (fun _ _ ↦ M) t y φ) (𝓝 0) (𝓝 (v t y)) := by
  have hc : Continuous (fun M : Matrix ι ι ℝ ↦ v t y + (Matrix.toEuclideanCLM (𝕜 := ℝ) M) φ) :=
    continuous_const.add (Matrix.continuous_toEuclideanCLM.clm_apply continuous_const)
  simpa [charVelocity_apply] using hc.tendsto 0

theorem tendsto_rotationalCompensator_zero (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    Tendsto (fun M : Matrix ι ι ℝ ↦ rotationalCompensator H₀ v (fun _ _ ↦ M) t y) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun M : Matrix ι ι ℝ ↦ (1 - levelSetProjector H₀ t y) *
      driftJacobian v t y * M + M * (driftJacobian v t y)ᵀ * (1 - levelSetProjector H₀ t y)) := by
    fun_prop
  simpa [rotationalCompensator_def] using hc.tendsto 0

theorem velocityConstraintDensity_zero_A (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (t : ℝ) (y yDot : EuclideanSpace ℝ ι) :
    velocityConstraintDensity H₀ v (fun _ _ ↦ 0) t y yDot = -H₀ t y := by
  simp [velocityConstraintDensity_apply]

/-- For `A = 0` and `0 ≤ t`, any `C^1` admissible path on `[0, t]` ending at `yEnd` coincides
with the deterministic backward flow `σ ↦ st.flow σ t yEnd`. -/
theorem eqOn_flow_of_isAdmissiblePathOn_zero_A (st : StandingAssumptions ι) {t : ℝ} (ht : 0 ≤ t)
    {y₀ yEnd : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : IsAdmissiblePathOn st.v (fun _ _ ↦ 0) 0 t y₀ yEnd γ) :
    EqOn γ (fun σ ↦ st.flow σ t yEnd) (Icc 0 t) := by
  rw [isAdmissiblePathOn_iff] at hγ; rcases hγ with ⟨hcd, _, hyEnd, hcon⟩
  let F : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦ st.flow t p.1 p.2
  have hF : Differentiable ℝ F :=
    (st.hflow_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hcont : ContinuousOn (fun s ↦ F (s, γ s)) (Icc 0 t) := hF.continuous.comp_continuousOn
    (continuousOn_id.prodMk (by simpa [uIcc_of_le ht] using hcd.continuousOn))
  have hd0 : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s ↦ F (s, γ s)) 0 s := fun s hs ↦ by
    have hfz : fderiv ℝ F (s, γ s) (1, st.v s (γ s)) = 0 := by
      have hc : HasDerivAt (fun r ↦ F (r, st.flow r s (γ s))) 0 s := by
        simpa [F, st.hflow_comp] using hasDerivAt_const s (st.flow t s (γ s))
      have hp := (hF (s, st.flow s s (γ s))).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (st.hflow_ode s s (γ s)))
      simp only [st.hflow_id] at hp; exact hp.unique hc
    have hd := (hcd.contDiffAt (by
      rw [uIcc_of_le ht]; exact Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero
    have hc := (hF (s, γ s)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk
      ((by simpa [sub_eq_zero] using hcon s (Ioo_subset_Icc_self hs) : deriv γ s = st.v s (γ s)) ▸
        hd.hasDerivAt))
    rwa [hfz] at hc
  intro s hs
  have hs_eq : F (s, γ s) = F (t, γ t) := by
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · rfl
    · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le
        (hcont.mono (Icc_subset_Icc hs.1 le_rfl))
        (fun r hr ↦ hd0 r ⟨lt_of_le_of_lt hs.1 hr.1, hr.2⟩) intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hint; exact (sub_eq_zero.mp hint.symm).symm
  dsimp only [F] at hs_eq; rw [hyEnd, st.hflow_id t yEnd] at hs_eq
  calc γ s = st.flow s s (γ s) := (st.hflow_id s (γ s)).symm
    _ = st.flow s t (st.flow t s (γ s)) := (st.hflow_comp s t s (γ s)).symm
    _ = st.flow s t yEnd := by rw [hs_eq]

private lemma flow_isAdmissiblePathOn_zero_A (st : StandingAssumptions ι) (t : ℝ)
    (yEnd : EuclideanSpace ℝ ι) : IsAdmissiblePathOn st.v (fun _ _ ↦ 0) 0 t (st.flow 0 t yEnd) yEnd
      (fun σ ↦ st.flow σ t yEnd) :=
  isAdmissiblePathOn_iff.mpr ⟨(st.hflow_smooth.comp (contDiff_id.prodMk (contDiff_const.prodMk
    contDiff_const))).contDiffOn.of_le (by simp), rfl, st.hflow_id t yEnd, fun s _ ↦ by
    simp [(st.hflow_ode s t yEnd).deriv]⟩

private lemma pathAction_zero_A_eq (st : StandingAssumptions ι) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) {y₀ yEnd : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : IsAdmissiblePathOn st.v (fun _ _ ↦ 0) 0 t y₀ yEnd γ) :
    pathAction H₀ st.v (fun _ _ ↦ 0) 0 t γ = - ∫ σ in (0 : ℝ)..t, H₀ σ (st.flow σ t yEnd) := by
  rw [pathAction_def]; simp_rw [velocityConstraintDensity_zero_A, intervalIntegral.integral_neg]
  exact congrArg Neg.neg (intervalIntegral.integral_congr fun σ hσ ↦ congrArg (H₀ σ)
    (eqOn_flow_of_isAdmissiblePathOn_zero_A st ht hγ (by simpa [uIcc_of_le ht] using hσ)))

/-- Degeneracy consistency (Proposition 4.3, Eq. (4.7)). -/
theorem twoPointAction_zero_A (st : StandingAssumptions ι)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) {t : ℝ} (ht : 0 ≤ t) (yEnd : EuclideanSpace ℝ ι) :
    twoPointAction H₀ st.v (fun _ _ ↦ 0) t (st.flow 0 t yEnd) yEnd =
      ((- ∫ σ in (0 : ℝ)..t, H₀ σ (st.flow σ t yEnd) : ℝ) : EReal) := by
  rw [twoPointAction_def, intervalTwoPointAction_def]
  exact le_antisymm (sInf_le ⟨_, flow_isAdmissiblePathOn_zero_A st t yEnd, by
      dsimp only; rw [pathAction_zero_A_eq st H₀ ht (flow_isAdmissiblePathOn_zero_A st t yEnd)]⟩)
    (le_sInf fun _ ⟨γ, hγ, h⟩ ↦ h ▸ by dsimp only; rw [pathAction_zero_A_eq st H₀ ht hγ])

/-- Control-value form of Proposition 4.3 (Eq. (4.7)). -/
theorem controlValueFunction_zero_A (st : StandingAssumptions ι)
    (S₀ : EuclideanSpace ℝ ι → ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (yEnd : EuclideanSpace ℝ ι) :
    controlValueFunction S₀ H₀ st.v (fun _ _ ↦ 0) t yEnd =
      S₀ (st.flow 0 t yEnd) - ∫ σ in (0 : ℝ)..t, H₀ σ (st.flow σ t yEnd) := by
  have hγ₀ := flow_isAdmissiblePathOn_zero_A st t yEnd
  have hval : ∀ {γ}, IsAdmissiblePathOn st.v (fun _ _ ↦ 0) 0 t (γ 0) yEnd γ →
      S₀ (γ 0) + pathAction H₀ st.v (fun _ _ ↦ 0) 0 t γ =
        S₀ (st.flow 0 t yEnd) - ∫ σ in (0 : ℝ)..t, H₀ σ (st.flow σ t yEnd) := fun hγ ↦ by
    rw [eqOn_flow_of_isAdmissiblePathOn_zero_A st ht hγ ⟨le_rfl, ht⟩,
      pathAction_zero_A_eq st H₀ ht hγ, sub_eq_add_neg]
  rw [controlValueFunction_def, show ((fun γ ↦ S₀ (γ 0) + pathAction H₀ st.v (fun _ _ ↦ 0) 0 t γ)
      '' {γ | ContDiffOn ℝ 1 γ (uIcc 0 t) ∧ γ t = yEnd ∧ ∀ s ∈ Icc 0 t,
        deriv γ s - st.v s (γ s) ∈ LinearMap.range (0 : Matrix ι ι ℝ).toEuclideanLin}) =
      {S₀ (st.flow 0 t yEnd) - ∫ σ in (0 : ℝ)..t, H₀ σ (st.flow σ t yEnd)} from
    Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨_, ⟨_, ⟨(isAdmissiblePathOn_iff.mp hγ₀).1, (isAdmissiblePathOn_iff.mp hγ₀).2.2.1,
        (isAdmissiblePathOn_iff.mp hγ₀).2.2.2⟩, rfl⟩⟩, fun r ⟨γ, ⟨h1, h2, h3⟩, hr⟩ ↦
        hr ▸ hval (isAdmissiblePathOn_iff.mpr ⟨h1, rfl, h2, h3⟩)⟩, csInf_singleton]

end SpectralAndConstraint

/-! ### Section 4.2: Exact Gaussian Fibre Integration, Semigroup Property, and Path Measure -/

section GaussianAndSemigroup
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = (hA.eigenvalues i) • hA.eigenvectorBasis i := by
  ext j; simpa [Matrix.toLpLin_apply] using congrFun (hA.mulVec_eigenvectorBasis i) j

private lemma inner_eigenbasis_of_smul {A : Matrix ι ι ℝ}
    {b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)} {c : ι → ℝ}
    (h : ∀ i, A.toEuclideanLin (b i) = c i • b i) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = ∑ i : ι, c i * ⟪b i, x⟫_ℝ ^ 2 := by
  conv_lhs => rhs; rw [← b.sum_repr' x, map_sum]
  simp_rw [map_smul, h, inner_sum, inner_smul_right, real_inner_comm x (b _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_eigenbasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = ∑ i : ι, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, x⟫_ℝ ^ 2 :=
  inner_eigenbasis_of_smul (toEuclideanLin_eigenvectorBasis hA) x

private lemma inner_hermitianPseudoInverse_eigenbasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, A.hermitianPseudoInverse.toEuclideanLin x⟫_ℝ =
      ∑ i : ι, (hA.eigenvalues i)⁻¹ * ⟪hA.eigenvectorBasis i, x⟫_ℝ ^ 2 :=
  inner_eigenbasis_of_smul (fun i ↦ Matrix.hermitianPseudoInverse_def A ▸
    hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (toEuclideanLin_eigenvectorBasis hA i)) x

private lemma prod_rpow_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hf a (by simp))
      (Finset.prod_nonneg fun i hi ↦ hf i (by simp [hi])), ih fun i hi ↦ hf i (by simp [hi])]

private lemma integral_fintype_cexp_quad {K : Type*} [Fintype K]
    {a : K → ℝ} (ha : ∀ i, 0 < a i) (b : K → ℝ) :
    (∫ c : K → ℝ, Complex.exp (-∑ i, ((a i / 2 : ℝ) : ℂ) * (c i : ℂ) ^ 2 +
        Complex.I * ∑ i, (b i : ℂ) * (c i : ℂ)) =
      (((∏ i : K, (2 * Real.pi) ^ (1 / 2 : ℝ) * (a i) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-∑ i, (((a i)⁻¹ / 2 : ℝ) : ℂ) * (b i : ℂ) ^ 2)) ∧
      Integrable (fun c : K → ℝ ↦ Complex.exp (-∑ i, ((a i / 2 : ℝ) : ℂ) * (c i : ℂ) ^ 2 +
        Complex.I * ∑ i, (b i : ℂ) * (c i : ℂ))) := by
  let g : K → ℝ → ℂ := fun i x ↦
    Complex.exp (-((a i / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 + (Complex.I * b i) * (x : ℂ))
  have hrew : (fun c : K → ℝ ↦ Complex.exp (-∑ i, ((a i / 2 : ℝ) : ℂ) * (c i : ℂ) ^ 2 +
      Complex.I * ∑ i, (b i : ℂ) * (c i : ℂ))) = fun c ↦ ∏ i : K, g i (c i) := by
    ext1 c; rw [← Complex.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hint : Integrable (fun c : K → ℝ ↦ ∏ i : K, g i (c i)) := Integrable.fintype_prod fun i ↦ by
    simpa only [g, add_zero] using integrable_cexp_quadratic (b := ((a i / 2 : ℝ) : ℂ))
      (by simpa using half_pos (ha i)) (Complex.I * b i) 0
  refine ⟨?_, hrew ▸ hint⟩
  rw [hrew, integral_fintype_prod_volume_eq_prod]
  have h1d : ∀ i, ∫ x : ℝ, g i x = (((2 * Real.pi) ^ (1 / 2 : ℝ) *
      (a i) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(((a i)⁻¹ / 2 : ℝ) : ℂ) * (b i : ℂ) ^ 2) := fun i ↦ by
    have hq := integral_cexp_quadratic (b := -((a i / 2 : ℝ) : ℂ)) (c := Complex.I * b i) (d := 0)
      (by simpa using half_pos (ha i))
    simp only [zero_sub, neg_neg, add_zero] at hq; rw [hq]; congr 1
    · rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (div_pos Real.pi_pos (half_pos (ha i))).le,
        show Real.pi / (a i / 2) = 2 * Real.pi * (a i)⁻¹ by field_simp,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr (ha i).le), Real.inv_rpow (ha i).le,
        ← Real.rpow_neg (ha i).le]
    · have hne : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i).ne'
      congr 1; push_cast; rw [mul_pow, Complex.I_sq]; field_simp [hne]; ring
  simp_rw [h1d, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum, neg_mul,
    Finset.sum_neg_distrib]
  congr 1; simp only [← Finset.prod_mul_distrib]

/-- Exact oscillatory Gaussian fibre integral on `im A` (Eq. (4.17)). -/
theorem exact_gaussian_fibre_integral {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {Δt : ℝ} (hΔt : 0 < Δt) (u : EuclideanSpace ℝ ι) :
    ∫ c : {i : ι // hA.isHermitian.eigenvalues i ≠ 0} → ℝ,
      Complex.exp (-(Δt / 2 : ℂ) * ∑ i, (hA.isHermitian.eigenvalues i.1 : ℂ) * (c i : ℂ) ^ 2 +
        Complex.I * Δt * ∑ i, (c i : ℂ) * ⟪hA.isHermitian.eigenvectorBasis i.1, u⟫_ℝ) =
      (((2 * Real.pi / Δt) ^ ((A.rank : ℝ) / 2) *
          (posSemidefPseudoDet A) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(Δt / 2 : ℂ) * ⟪u, A.hermitianPseudoInverse.toEuclideanLin u⟫_ℝ) := by
  let Iplus := {i : ι // hA.isHermitian.eigenvalues i ≠ 0}
  let eigs := hA.isHermitian.eigenvalues; let b := hA.isHermitian.eigenvectorBasis
  have heig_pos : ∀ i : Iplus, 0 < eigs i.1 := fun i ↦
    lt_of_le_of_ne (hA.eigenvalues_nonneg i.1) (Ne.symm i.2)
  have hpdet : posSemidefPseudoDet A = ∏ i : Iplus, eigs i.1 := by
    rw [posSemidefPseudoDet_of_isHermitian hA.isHermitian,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ eigs i ≠ 0)
        (fun i ↦ if eigs i = 0 then (1 : ℝ) else eigs i),
      Finset.prod_congr rfl fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (i.2 h).elim,
      Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (not_not.mp i.2)).elim, mul_one]
  have hlhs : (fun c : Iplus → ℝ ↦ Complex.exp (-(Δt / 2 : ℂ) * ∑ i, (eigs i.1 : ℂ) *
        (c i : ℂ) ^ 2 + Complex.I * Δt * ∑ i, (c i : ℂ) * ⟪b i.1, u⟫_ℝ)) =
      fun c : Iplus → ℝ ↦ Complex.exp (-∑ i, ((Δt * eigs i.1 / 2 : ℝ) : ℂ) * (c i : ℂ) ^ 2 +
        Complex.I * ∑ i, ((Δt * ⟪b i.1, u⟫_ℝ : ℝ) : ℂ) * (c i : ℂ)) := by
    ext1 c; congr 1; push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, (integral_fintype_cexp_quad (fun i : Iplus ↦ mul_pos hΔt (heig_pos i))
    (fun i : Iplus ↦ Δt * ⟪b i.1, u⟫_ℝ)).1]; congr 1
  · norm_cast; simp_rw [Real.mul_rpow hΔt.le (heig_pos _).le]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hΔt.le, ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi),
      ← hA.isHermitian.rank_eq_card_non_zero_eigs, ← prod_rpow_of_nonneg Finset.univ
        (fun i _ ↦ (heig_pos i).le), ← hpdet, Real.div_rpow (by positivity) hΔt.le,
      show (1 / 2 : ℝ) * (A.rank : ℝ) = (A.rank : ℝ) / 2 by ring,
      show -(1 / 2 : ℝ) * (A.rank : ℝ) = -((A.rank : ℝ) / 2) by ring, Real.rpow_neg hΔt.le,
      div_eq_mul_inv]; ring_nf
  · have hsum : (∑ i : Iplus, (eigs i.1)⁻¹ * ⟪b i.1, u⟫_ℝ ^ 2 : ℝ) =
        ⟪u, A.hermitianPseudoInverse.toEuclideanLin u⟫_ℝ := by
      rw [inner_hermitianPseudoInverse_eigenbasis hA.isHermitian u]
      have hz : (∑ i : {i : ι // ¬ eigs i ≠ 0}, (eigs i.1)⁻¹ * ⟪b i.1, u⟫_ℝ ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [not_not.mp i.2]
      linarith [Fintype.sum_subtype_add_sum_subtype (fun i ↦ eigs i ≠ 0)
        (fun i ↦ (eigs i)⁻¹ * ⟪b i, u⟫_ℝ ^ 2)]
    congr 1; rw [← hsum]; push_cast; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have h1 : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt.ne'
      have h2 : (eigs i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (heig_pos i).ne'
      field_simp [h1, h2]

private def gaussianDensity (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫_ℝ)

private lemma continuous_gaussianDensity (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Continuous (gaussianDensity μ S) := by
  have h : gaussianDensity μ S = fun y ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      S.det ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) *
        ⟪y - μ, (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) (y - μ)⟫_ℝ) := rfl
  rw [h]; fun_prop

private lemma continuous_gaussianDensity_pair (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      gaussianDensity (p.1 + v) S p.2) := by
  have h : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ gaussianDensity (p.1 + v) S p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ⟪p.2 - (p.1 + v),
          (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) (p.2 - (p.1 + v))⟫_ℝ) := rfl
  rw [h]; fun_prop

private lemma gaussianDensity_nonneg {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (y : EuclideanSpace ℝ ι) : 0 ≤ gaussianDensity μ S y := by
  have := hS.det_pos; rw [gaussianDensity]; positivity

private lemma integral_cexp_gaussianDensity (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (θ : EuclideanSpace ℝ ι) :
    (∫ y : EuclideanSpace ℝ ι, Complex.exp (⟪y, θ⟫_ℝ * Complex.I) * (gaussianDensity μ S y : ℂ)) =
      Complex.exp (⟪θ, μ⟫_ℝ * Complex.I - ((θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp : ℝ) : ℂ) / 2) ∧
      Integrable (fun y ↦ Complex.exp (⟪y, θ⟫_ℝ * Complex.I) * (gaussianDensity μ S y : ℂ)) := by
  let b := hS.isHermitian.eigenvectorBasis; let eigs := hS.isHermitian.eigenvalues
  have heig_pos : ∀ i, 0 < eigs i := hS.eigenvalues_pos
  let e_me : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    ((MeasurableEquiv.toLp 2 (ι → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv).trans
      (Homeomorph.addLeft μ).toMeasurableEquiv
  have he : MeasurePreserving e_me volume volume :=
    ((measurePreserving_add_left volume μ).comp b.measurePreserving_repr_symm).comp
      (PiLp.volume_preserving_toLp ι)
  have hcoord : ∀ c i, ⟪b i, e_me c - μ⟫_ℝ = c i := fun c i ↦ by
    rw [← b.repr_apply_apply]; simp [e_me]
  have hdiff : ∀ c, ⟪e_me c - μ, S⁻¹.toEuclideanLin (e_me c - μ)⟫_ℝ =
      ∑ i : ι, (eigs i)⁻¹ * (c i) ^ 2 := fun c ↦ by
    rw [← Matrix.hermitianPseudoInverse_of_posDef hS,
      inner_hermitianPseudoInverse_eigenbasis hS.isHermitian]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord c i]
  have hθ : ∀ c, ⟪e_me c, θ⟫_ℝ = ⟪θ, μ⟫_ℝ + ∑ i, c i * ⟪b i, θ⟫_ℝ := fun c ↦ by
    have hs : e_me c - μ = ∑ i : ι, c i • b i := by
      simpa only [hcoord c] using (b.sum_repr' (e_me c - μ)).symm
    rw [show e_me c = μ + (e_me c - μ) by abel, inner_add_left, hs, sum_inner, real_inner_comm μ]
    simp_rw [real_inner_smul_left]
  let C0 : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hcomp : (fun c : ι → ℝ ↦
      Complex.exp (⟪e_me c, θ⟫_ℝ * Complex.I) * (gaussianDensity μ S (e_me c) : ℂ)) =
      fun c ↦ ((C0 : ℂ) * Complex.exp (⟪θ, μ⟫_ℝ * Complex.I)) *
        Complex.exp (-∑ i, (((eigs i)⁻¹ / 2 : ℝ) : ℂ) * (c i : ℂ) ^ 2 +
          Complex.I * ∑ i, (⟪b i, θ⟫_ℝ : ℂ) * (c i : ℂ)) := funext fun c ↦ by
    rw [show Complex.exp (⟪e_me c, θ⟫_ℝ * Complex.I) * (gaussianDensity μ S (e_me c) : ℂ) =
        (C0 : ℂ) * Complex.exp (⟪e_me c, θ⟫_ℝ * Complex.I +
          ((-(1 / 2 : ℝ) * ⟪e_me c - μ, S⁻¹.toEuclideanLin (e_me c - μ)⟫_ℝ : ℝ) : ℂ))
      by dsimp only [gaussianDensity, C0]; push_cast; rw [Complex.exp_add]; ring,
      mul_assoc, ← Complex.exp_add, hθ c, hdiff c]; congr 2; push_cast; rw [add_mul, add_assoc]
    congr 1; rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, add_comm (∑ x, -((eigs x : ℂ)⁻¹ / 2 * (c x : ℂ) ^ 2)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq := integral_fintype_cexp_quad (fun i ↦ inv_pos.mpr (heig_pos i)) (fun i ↦ ⟪b i, θ⟫_ℝ)
  have hint : Integrable (fun y ↦ Complex.exp (⟪y, θ⟫_ℝ * Complex.I) *
      (gaussianDensity μ S y : ℂ)) := (he.integrable_comp_emb e_me.measurableEmbedding).mp
    (by change Integrable (fun c ↦ Complex.exp (⟪e_me c, θ⟫_ℝ * Complex.I) *
          (gaussianDensity μ S (e_me c) : ℂ)) volume; rw [hcomp]; exact hq.2.const_mul _)
  refine ⟨?_, hint⟩
  rw [← he.integral_comp', hcomp, integral_const_mul, hq.1]
  have hC0 : C0 * ∏ i : ι, (2 * Real.pi) ^ (1 / 2 : ℝ) * (eigs i)⁻¹ ^ (-(1 / 2 : ℝ)) = 1 := by
    simp only [C0, eigs, hS.isHermitian.det_eq_prod_eigenvalues, RCLike.ofReal_real_eq_id, id_eq]
    rw [prod_rpow_of_nonneg Finset.univ (fun i _ ↦ (hS.eigenvalues_pos i).le),
      show (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) =
        ∏ _ : ι, (2 * Real.pi) ^ (-(1 : ℝ) / 2) by
      rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      ring_nf, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [Real.inv_rpow (heig_pos i).le, Real.rpow_neg (heig_pos i).le, inv_inv,
        show ∀ a b c d : ℝ, a * (b * (c * d)) = (a * c) * (b * d) by intros; ring,
        ← Real.rpow_add (by positivity), ← Real.rpow_add (heig_pos i)]; norm_num
  have hquad_c : (∑ i : ι, (((eigs i)⁻¹⁻¹ / 2 : ℝ) : ℂ) * (⟪b i, θ⟫_ℝ : ℂ) ^ 2) =
      ((θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp : ℝ) : ℂ) / 2 := by
    have hdot : ⟪θ, S.toEuclideanLin θ⟫_ℝ = θ.ofLp ⬝ᵥ S *ᵥ θ.ofLp := by
      rw [real_inner_comm]; simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    rw [← hdot, inner_toEuclideanLin_eigenbasis hS.isHermitian θ]; push_cast
    simp only [eigs, b, inv_inv, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [mul_mul_mul_comm, show ((C0 : ℂ) * (((∏ i : ι, (2 * Real.pi) ^ (1 / 2 : ℝ) *
    (eigs i)⁻¹ ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)) = 1 from by exact_mod_cast hC0,
    one_mul, ← Complex.exp_add, hquad_c]; ring_nf

private lemma integral_gaussianDensity_eq_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : ∫ y, gaussianDensity μ S y = 1 := by
  have hint0 := integral_cexp_gaussianDensity μ hS 0
  have hre := congrArg Complex.reCLM hint0.1
  rw [← Complex.reCLM.integral_comp_comm hint0.2] at hre; simpa using hre

private lemma multivariateGaussian_eq_withDensity (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : ProbabilityTheory.multivariateGaussian μ S =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianDensity μ S y)) := by
  have hm := (continuous_gaussianDensity μ S).measurable.ennreal_ofReal
  have hint_real : Integrable (gaussianDensity μ S) := by
    simpa using Complex.reCLM.integrable_comp (integral_cexp_gaussianDensity μ hS 0).2
  have : IsFiniteMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianDensity μ S y))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hint_real (ae_of_all _ (gaussianDensity_nonneg hS)),
          integral_gaussianDensity_eq_one μ hS, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  rw [ProbabilityTheory.charFun_multivariateGaussian hS.posSemidef θ, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gaussianDensity_nonneg hS _), Complex.real_smul,
    mul_comm ((gaussianDensity μ S _ : ℝ) : ℂ)]
  exact (integral_cexp_gaussianDensity μ hS θ).1.symm

/-- `stepKernel` is everywhere nonnegative for positive-semidefinite `A s x`. -/
theorem stepKernel_nonneg {Δt : ℝ} (hΔt : 0 < Δt) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {s : ℝ} {x y : EuclideanSpace ℝ ι} (hA : (A s x).PosSemidef) :
    0 ≤ stepKernel Δt H₀ v A s x y :=
  stepKernel_def Δt H₀ v A s x y ▸ Set.indicator_nonneg
    (fun _ _ ↦ mul_nonneg (stepNormalization_pos hΔt hA).le (Real.exp_pos _).le) _

private lemma stepKernel_eq_exp_mul_gaussianDensity {Δt : ℝ} (hΔt : 0 < Δt)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) {s : ℝ} {x y : EuclideanSpace ℝ ι}
    (hA : (A s x).PosDef) :
    stepKernel Δt H₀ v A s x y =
      Real.exp (Δt * H₀ s x) * gaussianDensity (x + Δt • v s x) (Δt • A s x) y := by
  have hrange : Δt⁻¹ • (y - x) - v s x ∈ LinearMap.range (A s x).toEuclideanLin :=
    ⟨(A s x)⁻¹.toEuclideanLin (Δt⁻¹ • (y - x) - v s x), by
      simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit]⟩
  have hinv : (Δt • A s x)⁻¹ = Δt⁻¹ • (A s x)⁻¹ :=
    Matrix.inv_smul' (A := A s x) (Units.mk0 Δt hΔt.ne') hA.det_pos.ne'.isUnit
  have hw : y - (x + Δt • v s x) = Δt • (Δt⁻¹ • (y - x) - v s x) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hΔt.ne', one_smul]; abel
  have hq : -(1 / 2 : ℝ) * ⟪y - (x + Δt • v s x),
      (Δt • A s x)⁻¹.toEuclideanLin (y - (x + Δt • v s x))⟫_ℝ =
      -Δt * ((1 / 2 : ℝ) * ⟪Δt⁻¹ • (y - x) - v s x,
        (A s x)⁻¹.toEuclideanLin (Δt⁻¹ • (y - x) - v s x)⟫_ℝ) := by
    rw [hinv, hw, show ∀ (c : ℝ) (M : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι),
        (c • M).toEuclideanLin z = c • M.toEuclideanLin z from fun c M z ↦ by
      ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply], map_smul, inner_smul_left,
      inner_smul_right, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]; have hne := hΔt.ne'; field_simp [hne]
  rw [stepKernel_def, Set.indicator_of_mem hrange, stepNormalization_of_posDef hΔt hA,
    Matrix.hermitianPseudoInverse_of_posDef hA, gaussianDensity, Matrix.det_smul,
    Real.mul_rpow (pow_nonneg hΔt.le _) hA.det_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hΔt.le,
    Real.mul_rpow (by positivity) hΔt.le, hq, show -Δt * ((1 / 2 : ℝ) * ⟪Δt⁻¹ • (y - x) - v s x,
      (A s x)⁻¹.toEuclideanLin (Δt⁻¹ • (y - x) - v s x)⟫_ℝ - H₀ s x) =
      -Δt * ((1 / 2 : ℝ) * ⟪Δt⁻¹ • (y - x) - v s x,
        (A s x)⁻¹.toEuclideanLin (Δt⁻¹ • (y - x) - v s x)⟫_ℝ) + Δt * H₀ s x by ring,
    Real.exp_add]
  ring_nf

/-- When `(A s x).PosDef` and `0 < Δt`, `stepMeasure` has density `stepKernel`. -/
theorem stepMeasure_eq_withDensity_stepKernel {Δt : ℝ} (hΔt : 0 < Δt)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) {s : ℝ} {x : EuclideanSpace ℝ ι}
    (hA : (A s x).PosDef) :
    stepMeasure Δt H₀ v A s x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (stepKernel Δt H₀ v A s x y)) := by
  have hm := (continuous_gaussianDensity (x + Δt • v s x) (Δt • A s x)).measurable.ennreal_ofReal
  rw [stepMeasure_def, multivariateGaussian_eq_withDensity _ (hA.smul hΔt), ← withDensity_smul _ hm]
  exact withDensity_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      stepKernel_eq_exp_mul_gaussianDensity hΔt H₀ v A hA])

/-- Integrability of `stepKernel` when `A s x` is positive definite. -/
theorem integrable_stepKernel {Δt : ℝ} (hΔt : 0 < Δt) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {s : ℝ} {x : EuclideanSpace ℝ ι} (hA : (A s x).PosDef) :
    Integrable (stepKernel Δt H₀ v A s x) := by
  rw [show stepKernel Δt H₀ v A s x = fun y ↦ Real.exp (Δt * H₀ s x) *
    gaussianDensity (x + Δt • v s x) (Δt • A s x) y from
    funext fun y ↦ stepKernel_eq_exp_mul_gaussianDensity hΔt H₀ v A hA]
  have hg : Integrable (gaussianDensity (x + Δt • v s x) (Δt • A s x)) := by
    simpa using Complex.reCLM.integrable_comp
      (integral_cexp_gaussianDensity (x + Δt • v s x) (hA.smul hΔt) 0).2
  exact hg.const_mul _

/-- Normalization: `∫ y, stepKernel Δt H₀ v A s x y = exp (Δt * H₀ s x)` when `(A s x).PosDef`. -/
theorem integral_stepKernel_eq_exp {Δt : ℝ} (hΔt : 0 < Δt) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {s : ℝ} {x : EuclideanSpace ℝ ι} (hA : (A s x).PosDef) :
    ∫ y, stepKernel Δt H₀ v A s x y = Real.exp (Δt * H₀ s x) := by
  simp_rw [stepKernel_eq_exp_mul_gaussianDensity hΔt H₀ v A hA, integral_const_mul]
  rw [integral_gaussianDensity_eq_one _ (hA.smul hΔt), mul_one]

theorem stepMeasure_univ (Δt : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ ι) :
    stepMeasure Δt H₀ v A s x Set.univ = ENNReal.ofReal (Real.exp (Δt * H₀ s x)) := by
  simp [stepMeasure_def]

/-- Characteristic function of `stepMeasure` (Eq. (4.17)) for arbitrary rank. -/
theorem charFun_stepMeasure {Δt : ℝ} (hΔt : 0 ≤ Δt) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {s : ℝ} {x : EuclideanSpace ℝ ι} (hA : (A s x).PosSemidef) (θ : EuclideanSpace ℝ ι) :
    charFun (stepMeasure Δt H₀ v A s x) θ =
      (Real.exp (Δt * H₀ s x) : ℂ) * Complex.exp (⟪θ, x + Δt • v s x⟫_ℝ * Complex.I -
        ((θ.ofLp ⬝ᵥ (Δt • A s x) *ᵥ θ.ofLp : ℝ) : ℂ) / 2) := by
  rw [stepMeasure_def, charFun_apply, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, ← charFun_apply,
    ProbabilityTheory.charFun_multivariateGaussian (hA.smul hΔt) θ]

/-- Gaussian convolution semigroup under `Measure.bind` for arbitrary-rank PSD covariances. -/
theorem multivariateGaussian_bind_multivariateGaussian (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (ProbabilityTheory.multivariateGaussian μ₁ S₁).bind
        (fun z ↦ ProbabilityTheory.multivariateGaussian (z + μ₂) S₂) =
      ProbabilityTheory.multivariateGaussian (μ₁ + μ₂) (S₁ + S₂) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦
      ProbabilityTheory.multivariateGaussian (z + μ₂) S₂) :=
    ProbabilityTheory.measurable_multivariateGaussian.comp
      ((measurable_id.add_const _).prodMk measurable_const)
  have hbind : (ProbabilityTheory.multivariateGaussian μ₁ S₁).bind
        (fun z ↦ ProbabilityTheory.multivariateGaussian (z + μ₂) S₂) =
      (ProbabilityTheory.multivariateGaussian μ₁ S₁) ∗
        (ProbabilityTheory.multivariateGaussian μ₂ S₂) := by
    ext s hs; rw [Measure.bind_apply hs hm.aemeasurable, Measure.conv,
      Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop))]
    refine lintegral_congr fun z ↦ ?_
    have hmap : ProbabilityTheory.multivariateGaussian (z + μ₂) S₂ =
        (ProbabilityTheory.multivariateGaussian μ₂ S₂).map (z + ·) := by
      simp only [ProbabilityTheory.multivariateGaussian]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_congr (.of_forall fun w ↦ by dsimp; abel)
    rw [hmap, Measure.map_apply (by fun_prop) hs]; rfl
  rw [hbind]; refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  rw [charFun_conv, ProbabilityTheory.charFun_multivariateGaussian hS₁ θ,
    ProbabilityTheory.charFun_multivariateGaussian hS₂ θ,
    ProbabilityTheory.charFun_multivariateGaussian (hS₁.add hS₂) θ, ← Complex.exp_add]
  congr 1; simp only [inner_add_right, Matrix.add_mulVec, dotProduct_add]; push_cast; ring

/-- Exact semigroup property (Lemma 4.6) for `stepMeasure` with constant
`(h₀, v₀, A₀)` and arbitrary rank `0 ≤ r ≤ n`. -/
theorem stepMeasure_bind_stepMeasure {Δt₁ Δt₂ : ℝ} (h₁ : 0 ≤ Δt₁) (h₂ : 0 ≤ Δt₂)
    (h₀ : ℝ) (v₀ : EuclideanSpace ℝ ι) {A₀ : Matrix ι ι ℝ} (hA : A₀.PosSemidef)
    (s : ℝ) (x : EuclideanSpace ℝ ι) :
    (stepMeasure Δt₁ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) s x).bind
        (fun z ↦ stepMeasure Δt₂ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) (s + Δt₁) z) =
      stepMeasure (Δt₁ + Δt₂) (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) s x := by
  have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦
      ProbabilityTheory.multivariateGaussian (z + Δt₂ • v₀) (Δt₂ • A₀)) :=
    ProbabilityTheory.measurable_multivariateGaussian.comp
      ((measurable_id.add_const _).prodMk measurable_const)
  have hm' : Measurable (fun z : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (Real.exp (Δt₂ * h₀)) •
      ProbabilityTheory.multivariateGaussian (z + Δt₂ • v₀) (Δt₂ • A₀)) :=
    (Measure.measurable_of_measurable_coe _ fun _ hB ↦ by
      simpa [smul_apply, smul_eq_mul] using (Measure.measurable_coe hB).const_mul _).comp hm
  have hbind : (ProbabilityTheory.multivariateGaussian (x + Δt₁ • v₀) (Δt₁ • A₀)).bind
      (fun z ↦ ENNReal.ofReal (Real.exp (Δt₂ * h₀)) •
        ProbabilityTheory.multivariateGaussian (z + Δt₂ • v₀) (Δt₂ • A₀)) =
      ENNReal.ofReal (Real.exp (Δt₂ * h₀)) •
        (ProbabilityTheory.multivariateGaussian (x + Δt₁ • v₀) (Δt₁ • A₀)).bind
          (fun z ↦ ProbabilityTheory.multivariateGaussian (z + Δt₂ • v₀) (Δt₂ • A₀)) := by
    ext B hB; rw [smul_apply, Measure.bind_apply hB hm'.aemeasurable,
      Measure.bind_apply hB hm.aemeasurable, smul_eq_mul]
    simp_rw [smul_apply, smul_eq_mul]
    exact lintegral_const_mul _ ((Measure.measurable_coe hB).comp hm)
  simp only [stepMeasure_def]
  rw [Measure.bind_smul, hbind, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, multivariateGaussian_bind_multivariateGaussian _ _ (hA.smul h₁) (hA.smul h₂),
    add_assoc, ← add_smul, ← add_smul, add_mul]
  exact hm'.aemeasurable

/-- Exact Chapman–Kolmogorov semigroup identity (Lemma 4.6) for `stepKernel`
when `A₀.PosDef` and `v₀, h₀` are constant. -/
theorem stepKernel_chapmanKolmogorov {Δt₁ Δt₂ : ℝ} (h₁ : 0 < Δt₁) (h₂ : 0 < Δt₂)
    (h₀ : ℝ) (v₀ : EuclideanSpace ℝ ι) {A₀ : Matrix ι ι ℝ} (hA : A₀.PosDef)
    (s : ℝ) (x y : EuclideanSpace ℝ ι) :
    ∫ z, stepKernel Δt₁ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) s x z *
        stepKernel Δt₂ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) (s + Δt₁) z y =
      stepKernel (Δt₁ + Δt₂) (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) s x y := by
  let T := Δt₁ + Δt₂; have hT : 0 < T := add_pos h₁ h₂
  let σ := Δt₁ * Δt₂ / T; have hσ : 0 < σ := by positivity
  let w := y - (x + T • v₀); let z₀ := x + Δt₁ • v₀ + (Δt₁ / T) • w
  have hinv : ∀ {c : ℝ}, c ≠ 0 → (c • A₀)⁻¹ = c⁻¹ • A₀⁻¹ := fun {c} hc ↦
    Matrix.inv_smul' (A := A₀) (Units.mk0 c hc) hA.det_pos.ne'.isUnit
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian
  have hdet : ∀ c : ℝ, 0 < c → (c • A₀).det ^ (-(1 : ℝ) / 2) =
      c ^ (-(Fintype.card ι : ℝ) / 2) * A₀.det ^ (-(1 : ℝ) / 2) := fun c hc ↦ by
    rw [Matrix.det_smul, Real.mul_rpow (pow_nonneg hc.le _) hA.det_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; ring_nf
  have hdet_mul : (Δt₁ • A₀).det ^ (-(1 : ℝ) / 2) * (Δt₂ • A₀).det ^ (-(1 : ℝ) / 2) =
      (T • A₀).det ^ (-(1 : ℝ) / 2) * (σ • A₀).det ^ (-(1 : ℝ) / 2) := by
    rw [hdet Δt₁ h₁, hdet Δt₂ h₂, hdet T hT, hdet σ hσ]
    have hm : Δt₁ ^ (-(Fintype.card ι : ℝ) / 2) * Δt₂ ^ (-(Fintype.card ι : ℝ) / 2) =
        T ^ (-(Fintype.card ι : ℝ) / 2) * σ ^ (-(Fintype.card ι : ℝ) / 2) := by
      rw [← Real.mul_rpow h₁.le h₂.le, ← Real.mul_rpow hT.le hσ.le]
      congr 1; dsimp only [σ]; field_simp [hT.ne']
    linear_combination (A₀.det ^ (-(1 : ℝ) / 2) * A₀.det ^ (-(1 : ℝ) / 2)) * hm
  have hfac : ∀ z, stepKernel Δt₁ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) s x z *
        stepKernel Δt₂ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) (s + Δt₁) z y =
      stepKernel T (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) s x y *
        gaussianDensity z₀ (σ • A₀) z := fun z ↦ by
    let δ := z - z₀
    have hu₁ : z - (x + Δt₁ • v₀) = (Δt₁ / T) • w + δ := by dsimp [δ, z₀]; abel
    have hu₂ : y - (z + Δt₂ • v₀) = (Δt₂ / T) • w + -δ := by
      have hy : y - (x + Δt₁ • v₀ + Δt₂ • v₀) = (Δt₁ / T) • w + (Δt₂ / T) • w := by
        dsimp [w]; rw [← add_smul, ← add_div, div_self hT.ne', one_smul, add_smul]; abel
      rw [show y - (z + Δt₂ • v₀) = (y - (x + Δt₁ • v₀ + Δt₂ • v₀)) - ((Δt₁ / T) • w + δ) by
        rw [← hu₁]; abel, hy]; abel
    have hq : ∀ a b : EuclideanSpace ℝ ι, ⟪a + b, A₀⁻¹.toEuclideanLin (a + b)⟫_ℝ =
        ⟪a, A₀⁻¹.toEuclideanLin a⟫_ℝ + 2 * ⟪a, A₀⁻¹.toEuclideanLin b⟫_ℝ +
          ⟪b, A₀⁻¹.toEuclideanLin b⟫_ℝ := fun a b ↦ by
      simp only [map_add, inner_add_left, inner_add_right]
      rw [show ⟪b, A₀⁻¹.toEuclideanLin a⟫_ℝ = ⟪a, A₀⁻¹.toEuclideanLin b⟫_ℝ from by
        rw [real_inner_comm, hsymm a b]]; ring
    have hexp : -(1 / 2 : ℝ) * ⟪z - (x + Δt₁ • v₀),
          (Δt₁ • A₀)⁻¹.toEuclideanLin (z - (x + Δt₁ • v₀))⟫_ℝ +
        -(1 / 2 : ℝ) * ⟪y - (z + Δt₂ • v₀),
          (Δt₂ • A₀)⁻¹.toEuclideanLin (y - (z + Δt₂ • v₀))⟫_ℝ =
        -(1 / 2 : ℝ) * ⟪w, (T • A₀)⁻¹.toEuclideanLin w⟫_ℝ +
        -(1 / 2 : ℝ) * ⟪δ, (σ • A₀)⁻¹.toEuclideanLin δ⟫_ℝ := by
      rw [hinv h₁.ne', hinv h₂.ne', hinv hT.ne', hinv hσ.ne', hu₁, hu₂]
      simp only [map_smul, LinearMap.smul_apply, hq, inner_smul_left, inner_smul_right,
        map_neg, inner_neg_left, inner_neg_right, neg_neg, starRingEnd_apply, star_trivial]
      have ha : Δt₁⁻¹ * ((Δt₁ / T) * ((Δt₁ / T) * ⟪w, A₀⁻¹.toEuclideanLin w⟫_ℝ)) +
          Δt₂⁻¹ * ((Δt₂ / T) * ((Δt₂ / T) * ⟪w, A₀⁻¹.toEuclideanLin w⟫_ℝ)) =
          T⁻¹ * ⟪w, A₀⁻¹.toEuclideanLin w⟫_ℝ := by
        dsimp only [T]; field_simp [h₁.ne', h₂.ne', hT.ne']
      have hb : Δt₁⁻¹ * (2 * ((Δt₁ / T) * ⟪w, A₀⁻¹.toEuclideanLin δ⟫_ℝ)) +
          Δt₂⁻¹ * (2 * ((Δt₂ / T) * -⟪w, A₀⁻¹.toEuclideanLin δ⟫_ℝ)) = 0 := by
        field_simp [h₁.ne', h₂.ne', hT.ne']; ring
      have h3 : (Δt₁⁻¹ + Δt₂⁻¹) * ⟪δ, A₀⁻¹.toEuclideanLin δ⟫_ℝ =
          σ⁻¹ * ⟪δ, A₀⁻¹.toEuclideanLin δ⟫_ℝ := by
        dsimp only [σ, T]; field_simp [h₁.ne', h₂.ne', hT.ne', hσ.ne']; ring
      linarith
    simp only [stepKernel_eq_exp_mul_gaussianDensity h₁ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀)
        (fun _ _ ↦ A₀) hA,
      stepKernel_eq_exp_mul_gaussianDensity h₂ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) hA,
      stepKernel_eq_exp_mul_gaussianDensity hT (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) hA,
      gaussianDensity]
    rw [show ∀ a b c d e f g : ℝ,
        (a * (c * d * e)) * (b * (c * f * g)) = (a * b) * (c * c) * (d * f) * (e * g) by
      intros; ring, ← Real.exp_add, ← add_mul, ← Real.exp_add, hdet_mul, hexp, Real.exp_add]
    dsimp only [w, δ]; ring
  simp_rw [hfac, integral_const_mul, integral_gaussianDensity_eq_one z₀ (hA.smul hσ), mul_one]; rfl

/-- When `A s x` is singular (`range A ≠ ⊤`), `stepKernel` vanishes `a.e.` under Lebesgue
measure. -/
theorem stepKernel_singular_ae_zero {Δt : ℝ} (hΔt : Δt ≠ 0)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) {s : ℝ} {x : EuclideanSpace ℝ ι}
    (hrange : LinearMap.range (A s x).toEuclideanLin ≠ ⊤) :
    (fun y ↦ stepKernel Δt H₀ v A s x y) =ᵐ[volume] 0 := by
  let S := AffineSubspace.mk' (x + Δt • v s x) (LinearMap.range (A s x).toEuclideanLin)
  have hS_ne : S ≠ ⊤ := fun h ↦ hrange (by simpa [S] using congrArg AffineSubspace.direction h)
  filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_affineSubspace volume S hS_ne)] with y hy
  have hnot : Δt⁻¹ • (y - x) - v s x ∉ LinearMap.range (A s x).toEuclideanLin := fun hm ↦ by
    apply hy; rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    have hsm := (LinearMap.range (A s x).toEuclideanLin).smul_mem Δt hm
    rwa [show Δt • (Δt⁻¹ • (y - x) - v s x) = y -ᵥ (x + Δt • v s x) by
      rw [vsub_eq_sub, smul_sub, smul_smul, mul_inv_cancel₀ hΔt, one_smul]; abel] at hsm
  simp [stepKernel_def, Set.indicator_of_notMem hnot]

/-- Nonnegativity of `discretePathWeight` for positive-semidefinite tensors `A`. -/
theorem discretePathWeight_nonneg (N : ℕ) {t : ℝ} (ht : 0 < t)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (hA : ∀ s x, (A s x).PosSemidef) (y : Fin (N + 1) → EuclideanSpace ℝ ι) :
    0 ≤ discretePathWeight N t H₀ v A y := by
  cases N with
  | zero => simp [discretePathWeight_def]
  | succ m =>
    rw [discretePathWeight_def]
    exact Finset.prod_nonneg fun k _ ↦ stepKernel_nonneg
      (div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))) H₀ v A (hA _ _)

/-- When `0 < discreteTransitionWeight (m + 1) t H₀ v A y₀ y`, `contactPathMeasure` is a
probability measure (Definition 4.4). -/
theorem isProbabilityMeasure_contactPathMeasure (m : ℕ) {t : ℝ} (ht : 0 < t)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) (hA : ∀ s x, (A s x).PosSemidef)
    {y₀ y : EuclideanSpace ℝ ι}
    (hw : 0 < discreteTransitionWeight (m + 1) t H₀ v A y₀ y) :
    IsProbabilityMeasure (contactPathMeasure m t H₀ v A y₀ y) := by
  let f := fun z ↦ discretePathWeight (m + 1) t H₀ v A (Fin.cons y₀ (Fin.snoc z y))
  have hf_int : Integrable f := by
    by_contra hnot
    have h0 : discreteTransitionWeight (m + 1) t H₀ v A y₀ y = 0 := by
      rw [discreteTransitionWeight_succ]; exact integral_undef hnot
    linarith
  have hd_eq : contactPathDensity m t H₀ v A y₀ y =
      fun z ↦ f z * (discreteTransitionWeight (m + 1) t H₀ v A y₀ y)⁻¹ := funext fun z ↦ by
    rw [contactPathDensity_def, div_eq_mul_inv]
  have hd_one : ∫ z, contactPathDensity m t H₀ v A y₀ y z = 1 := by
    rw [hd_eq, integral_mul_const, ← discreteTransitionWeight_succ, mul_inv_cancel₀ hw.ne']
  refine ⟨?_⟩
  rw [contactPathMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hd_eq ▸ hf_int.mul_const _) (.of_forall fun z ↦ by
      rw [contactPathDensity_def]
      exact div_nonneg (discretePathWeight_nonneg (m + 1) ht H₀ v A hA _) hw.le),
    hd_one, ENNReal.ofReal_one]

private def constChainWeight (h₀ : ℝ) (v₀ : EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) (δ : ℝ) :
    (n : ℕ) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → (Fin n → EuclideanSpace ℝ ι) → ℝ
  | 0, a, b, _ => stepKernel δ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) 0 a b
  | n + 1, a, b, z =>
    stepKernel δ (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) 0 a (z 0) *
      constChainWeight h₀ v₀ A₀ δ n (z 0) b (Fin.tail z)

/-- Exact projective consistency (Theorem 4.8(ii)): for constant `(h₀, v₀, A₀)` with
`A₀.PosDef` and `0 < t`, `discreteTransitionWeight (m + 1) t ... y₀ y = stepKernel t ... 0 y₀ y`. -/
theorem discreteTransitionWeight_const_eq_stepKernel (m : ℕ) {t : ℝ} (ht : 0 < t)
    (h₀ : ℝ) (v₀ : EuclideanSpace ℝ ι) {A₀ : Matrix ι ι ℝ} (hA : A₀.PosDef)
    (y₀ y : EuclideanSpace ℝ ι) :
    discreteTransitionWeight (m + 1) t (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) y₀ y =
      stepKernel t (fun _ _ ↦ h₀) (fun _ _ ↦ v₀) (fun _ _ ↦ A₀) 0 y₀ y := by
  let Hc : ℝ → EuclideanSpace ℝ ι → ℝ := fun _ _ ↦ h₀
  let vc : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ _ ↦ v₀
  let Ac : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun _ _ ↦ A₀
  let K (δ : ℝ) (a b : EuclideanSpace ℝ ι) : ℝ := stepKernel δ Hc vc Ac 0 a b
  have hK_nn : ∀ {δ}, 0 < δ → ∀ a b, 0 ≤ K δ a b := fun hδ a b ↦
    stepKernel_nonneg hδ Hc vc Ac hA.posSemidef
  have hK_c : ∀ δ > 0, Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ K δ p.1 p.2) :=
    fun δ hδ ↦ by
    rw [show (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ K δ p.1 p.2) = fun p ↦
        Real.exp (δ * h₀) * gaussianDensity (p.1 + δ • v₀) (δ • A₀) p.2 from
      funext fun _ ↦ stepKernel_eq_exp_mul_gaussianDensity hδ Hc vc Ac hA]
    exact continuous_const.mul (continuous_gaussianDensity_pair (δ • A₀) (δ • v₀))
  have hm_W : ∀ n {δ : ℝ}, 0 < δ → ∀ b,
      Measurable (fun q : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) ↦
        constChainWeight h₀ v₀ A₀ δ n q.1 b q.2) := fun n δ hδ b ↦ by
    induction n with
    | zero => exact (hK_c δ hδ).measurable.comp (measurable_fst.prodMk measurable_const)
    | succ n ih =>
      simp only [constChainWeight]
      exact ((hK_c δ hδ).measurable.comp (measurable_fst.prodMk
        ((measurable_pi_apply 0).comp measurable_snd))).mul
        (ih.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk
          (measurable_pi_iff.mpr fun j : Fin n ↦ (measurable_pi_apply j.succ).comp measurable_snd)))
  have hind : ∀ n : ℕ, ∀ {δ : ℝ}, 0 < δ → ∀ a b,
      ∫⁻ z : Fin n → EuclideanSpace ℝ ι, ENNReal.ofReal (constChainWeight h₀ v₀ A₀ δ n a b z) =
        ENNReal.ofReal (K ((n + 1 : ℕ) * δ) a b) := by
    intro n; induction n with
    | zero =>
      intro δ _ a b; simp only [constChainWeight]
      rw [lintegral_const, show volume (Set.univ : Set (Fin 0 → EuclideanSpace ℝ ι)) = 1 by
        simp [volume_pi], mul_one, Nat.cast_one, one_mul]
    | succ n ih =>
      intro δ hδ a b
      let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ ι) 0).symm
      rw [← (MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ ι) 0).symm.lintegral_comp_emb
          eqv.measurableEmbedding]
      have hrew : (fun p : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) ↦
          ENNReal.ofReal (constChainWeight h₀ v₀ A₀ δ (n + 1) a b (eqv p))) = fun p ↦
          ENNReal.ofReal (K δ a p.1) * ENNReal.ofReal (constChainWeight h₀ v₀ A₀ δ n p.1 b p.2) :=
        funext fun p ↦ by
          simp only [constChainWeight, eqv, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.insertNth_zero', Fin.cons_zero, Fin.tail_cons]
          exact ENNReal.ofReal_mul (hK_nn hδ a p.1)
      have hmeas : Measurable (fun p : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι) ↦
          ENNReal.ofReal (K δ a p.1) * ENNReal.ofReal (constChainWeight h₀ v₀ A₀ δ n p.1 b p.2)) :=
        ((hK_c δ hδ).measurable.comp (measurable_const.prodMk measurable_fst)).ennreal_ofReal.mul
          (hm_W n hδ b).ennreal_ofReal
      rw [hrew, Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
      simp_rw [show ∀ x, ∫⁻ y : Fin n → EuclideanSpace ℝ ι,
          ENNReal.ofReal (K δ a x) * ENNReal.ofReal (constChainWeight h₀ v₀ A₀ δ n x b y) =
          ENNReal.ofReal (K δ a x) * ENNReal.ofReal (K ((n + 1 : ℕ) * δ) x b) from fun x ↦ by
        have hm_x : Measurable (fun y ↦ ENNReal.ofReal (constChainWeight h₀ v₀ A₀ δ n x b y)) :=
          ((hm_W n hδ b).comp ((measurable_const (a := x)).prodMk measurable_id)).ennreal_ofReal
        rw [lintegral_const_mul _ hm_x, ih hδ x b]]
      have hδ' : 0 < ((n + 1 : ℕ) : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ
      have hck : ∫ x, K δ a x * K ((n + 1 : ℕ) * δ) x b = K (δ + (n + 1 : ℕ) * δ) a b := by
        dsimp only [K]; simp_rw [show ∀ z, stepKernel ((n + 1 : ℕ) * δ) Hc vc Ac 0 z b =
          stepKernel ((n + 1 : ℕ) * δ) Hc vc Ac (0 + δ) z b from fun _ ↦ by simp [stepKernel_def,
          Hc, vc, Ac]]
        exact stepKernel_chapmanKolmogorov hδ hδ' h₀ v₀ hA 0 a b
      have hprod_int : Integrable (fun x ↦ K δ a x * K ((n + 1 : ℕ) * δ) x b) := by
        by_contra hnot
        have hpos : 0 < K (δ + (n + 1 : ℕ) * δ) a b := by
          dsimp only [K]; rw [stepKernel_eq_exp_mul_gaussianDensity (add_pos hδ hδ') Hc vc Ac hA,
            gaussianDensity]; have := (hA.smul (add_pos hδ hδ')).det_pos; positivity
        linarith [hck.symm.trans (integral_undef hnot)]
      simp_rw [← ENNReal.ofReal_mul (hK_nn hδ a _)]
      rw [← ofReal_integral_eq_lintegral_ofReal hprod_int (.of_forall fun x ↦
        mul_nonneg (hK_nn hδ a x) (hK_nn hδ' x b)), hck]
      congr 2; push_cast; ring
  let δ := t / ((m + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hl := hind m hδ y₀ y
  rw [mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))] at hl
  have hchain : ∀ (n : ℕ) (a b : EuclideanSpace ℝ ι) (z : Fin n → EuclideanSpace ℝ ι),
      ∏ k : Fin (n + 1), K δ
          (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ ι) a (Fin.snoc z b) k.castSucc)
          (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ ι) a (Fin.snoc z b) k.succ) =
        constChainWeight h₀ v₀ A₀ δ n a b z := by
    intro n; induction n with
    | zero => intro a b z; rw [Fin.prod_univ_one]; rfl
    | succ n ih =>
      intro a b z; rw [Fin.prod_univ_succ, constChainWeight]; congr 1
      have htail : ∀ i : Fin (n + 2), Fin.cons (α := fun _ ↦ EuclideanSpace ℝ ι) a
          (Fin.snoc z b) i.succ = Fin.cons (α := fun _ ↦ EuclideanSpace ℝ ι) (z 0)
            (Fin.snoc (Fin.tail z) b) i := fun i ↦ by
        rw [Fin.cons_succ]; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
        rw [Fin.snoc_castSucc]
        cases j using Fin.cases with | zero => simp | succ r => simp [Fin.tail]
      exact (Finset.prod_congr rfl fun k _ ↦ by rw [Fin.castSucc_succ, htail, htail]).trans
        (ih (z 0) b (Fin.tail z))
  have hF_eq : (fun z ↦ discretePathWeight (m + 1) t Hc vc Ac (Fin.cons y₀ (Fin.snoc z y))) =
      constChainWeight h₀ v₀ A₀ δ m y₀ y := funext fun z ↦ by
    rw [discretePathWeight_def, ← hchain m y₀ y z]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [K, Hc, vc, Ac, δ, stepKernel_def, Nat.cast_add]
  have hF_nn : ∀ z, 0 ≤ constChainWeight h₀ v₀ A₀ δ m y₀ y z := fun z ↦
    hF_eq ▸ discretePathWeight_nonneg (m + 1) ht Hc vc Ac (fun _ _ ↦ hA.posSemidef) _
  have hF_int : Integrable (constChainWeight h₀ v₀ A₀ δ m y₀ y) :=
    ⟨((hm_W m hδ y).comp ((measurable_const (a := y₀)).prodMk measurable_id)).aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_eNorm, show (fun z ↦ ‖constChainWeight h₀ v₀ A₀ δ m y₀ y z‖ₑ) =
          fun z ↦ ENNReal.ofReal (constChainWeight h₀ v₀ A₀ δ m y₀ y z) from funext fun z ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn z)], hl]
         exact ENNReal.ofReal_lt_top⟩
  rw [discreteTransitionWeight_succ, hF_eq]
  have hofReal := ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)
  rw [hl] at hofReal; dsimp only [K] at hofReal
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF_nn)
    (stepKernel_nonneg ht Hc vc Ac hA.posSemidef)).mp hofReal

end GaussianAndSemigroup
end Papers.arxiv_2609_19679
end
