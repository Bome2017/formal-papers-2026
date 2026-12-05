module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2606_09302.Identifiability

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Normed

/-!
# Two-Dimensional Joint Non-Vacuity Witness and Definition 5 Sharpness Counterexample

Constructs an explicit two-dimensional (`n = 2`, `k = 2`, `T = 1`) LQG mean-field game instance
inspired by Section 5 (`\label{section:numerical}`) of Grégoire Lambrecht and Mathieu Laurière,
*Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories*
(`arXiv:2606.09302v2`, `body.tex`), proving that the hypotheses of `hatGamma1 1 I`, `hatGamma2 1`,
`LinearIndependent ℝ (fun i ↦ (I i).1)`, and all main identifiability and SDP recovery theorems
are jointly satisfied on a genuine non-degenerate system. Also provides the sharpness
counterexample showing that the control reconstruction map `F` in Definition 5 must receive the
query initial condition `(x̄₀, Σ₀)`.

## Main declarations

* `Papers.arxiv_2606_09302.example2DDynamics`, `example2DCost`, `example2DParams`,
  `example2DInit`: two-dimensional admissible LQG MFG parameter tuple and initializations.
* `Papers.arxiv_2606_09302.example2DParams_mem_hatGamma2`,
  `Papers.arxiv_2606_09302.example2DParams_mem_hatGamma1`: explicit verification that
  `example2DParams ∈ hatGamma1 1 example2DInit ∩ hatGamma2 1`.
* `Papers.arxiv_2606_09302.example2DParams_joint_identifiable`: joint instantiation of
  Theorems 5–6, Lemmas 3–5, and Corollary 1 on `example2DParams`.
* `Papers.arxiv_2606_09302.controlMap_depends_on_query_initialCondition`: proof that
  `φ_γ(x̄₀¹, Σ₀¹) ≠ φ_γ(x̄₀², Σ₀²)` when `Q̄_T = I₂`, justifying the explicit query argument in
  `LocallyIdentifiableControl` and `GloballyIdentifiableControl`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_09302

open Matrix Set
open scoped ContDiff Kronecker Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Two-dimensional LQG MFG instance (`n = 2`, `k = 2`, `T = 1`) -/

/-- Two-dimensional dynamics `A = diag(1, 2)`, `B = I₂`, `σ = (1/5) I₂`. -/
def example2DDynamics : LQGDynamics 2 where
  A := !![(1 : ℝ), 0; 0, 2]
  B := 1
  σ := (1 / 5 : ℝ) • 1

/-- Two-dimensional running/terminal costs `R = I₂`, `Q = I₂`, `Q_T = Q̄ = Q̄_T = 0`. -/
def example2DCost : LQGCost 2 where
  R := 1
  Q := 1
  QT := 0
  QBar := 0
  QTBar := 0

/-- Combined two-dimensional LQG MFG parameter tuple. -/
def example2DParams : LQGCoefficients 2 :=
  ⟨example2DDynamics, example2DCost⟩

/-- Two initial distributions `(e₁, I₂)` and `(e₂, [[1, 1/2], [1/2, 1]])`. -/
def example2DInit : Fin 2 → (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (Pi.single 0 1, 1)
  | 1 => (Pi.single 1 1, !![(1 : ℝ), 1 / 2; 1 / 2, 1])

/-- `example2DParams` belongs to `admissibleParamSet 2`. -/
theorem example2DParams_mem_admissibleParamSet :
    example2DParams ∈ admissibleParamSet 2 :=
  ⟨mem_admissibleDynamicsSet_iff.mpr (by simp [example2DParams, example2DDynamics]),
    Matrix.PosDef.one, Matrix.PosSemidef.one, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero,
    Matrix.PosSemidef.zero⟩

/-- The initial mean states `(e₁, e₂)` in `example2DInit` are linearly independent in `ℝ²`. -/
theorem example2DInit_linearIndependent :
    LinearIndependent ℝ (fun i : Fin 2 ↦ (example2DInit i).1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congr_fun hg i
  fin_cases i <;> simpa [Fin.sum_univ_two, example2DInit] using hi

/-- Both initial covariance matrices in `example2DInit` are symmetric. -/
theorem example2DInit_isSymm (i : Fin 2) : (example2DInit i).2.IsSymm := by
  fin_cases i
  · exact Matrix.isSymm_one
  · ext r c
    fin_cases r <;> fin_cases c <;> norm_num [example2DInit]

/-- Both initial covariance matrices in `example2DInit` are positive definite. -/
theorem example2DInit_posDef (i : Fin 2) : (example2DInit i).2.PosDef := by
  fin_cases i
  · exact Matrix.PosDef.one
  · change (example2DInit 1).2.PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]
      exact example2DInit_isSymm 1
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun j ↦ by fin_cases j <;> simp [h])
      have hquad : star x ⬝ᵥ ((example2DInit 1).2 *ᵥ x) =
          (3 / 4 : ℝ) * (x 0) ^ 2 + (x 1 + (1 / 2 : ℝ) * x 0) ^ 2 := by
        simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, example2DInit]
        norm_num
        ring
      rw [hquad]
      rcases hne with h0 | h1
      · positivity
      · by_cases hlin : x 1 + (1 / 2 : ℝ) * x 0 = 0
        · have hx0 : x 0 ≠ 0 := fun h0 ↦ h1 (by linarith)
          rw [hlin]
          norm_num
          positivity
        · positivity

/-! ### 2. Excitation membership `example2DParams ∈ hatGamma1 1 example2DInit ∩ hatGamma2 1` -/

/-- `example2DParams ∈ hatGamma2 1` because `P̃'(1) = -I₂` is invertible (Remark 4). -/
theorem example2DParams_mem_hatGamma2 : example2DParams ∈ hatGamma2 1 := by
  have hγ := example2DParams_mem_admissibleParamSet
  have hP1 : riccatiP 1 example2DParams 1 = 0 := (isRiccatiPSol_riccatiP zero_le_one hγ).2
  have hderiv : tildePDerivAlg 1 example2DParams 1 = -1 := by
    rw [tildePDerivAlg_def, hP1]
    simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, LQGCoefficients.tildeQ_def,
      LQGCoefficients.tildeOp_def, example2DParams, example2DDynamics, example2DCost, inv_one,
      transpose_one, Matrix.one_mul]
  refine mem_hatGamma2_of_isUnit_tildePDerivAlg hγ ⟨zero_le_one, le_rfl⟩ ?_
  rw [hderiv]
  exact isUnit_one.neg

private def diagReflection2D : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, -1]

private lemma diagReflection2D_mul_self :
    diagReflection2D * diagReflection2D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagReflection2D, Matrix.mul_apply, Fin.sum_univ_two]

private lemma riccatiP_example2DParams_offDiag_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    riccatiP 1 example2DParams t 0 1 = 0 ∧ riccatiP 1 example2DParams t 1 0 = 0 := by
  have hγ := example2DParams_mem_admissibleParamSet
  let J := diagReflection2D
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.mulLeft ℝ J).comp (LinearMap.mulRight ℝ J))
  have hJP_sol :
      IsRiccatiPSol 1 example2DParams (fun s ↦ J * riccatiP 1 example2DParams s * J) := by
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · have hcomp :=
        L.hasFDerivAt.comp_hasDerivWithinAt s ((isRiccatiPSol_riccatiP zero_le_one hγ).1 s hs)
      change HasDerivWithinAt (fun s ↦ J * (riccatiP 1 example2DParams s * J))
        (J * (-(riccatiP 1 example2DParams s * example2DParams.dyn.A +
          example2DParams.dyn.Aᵀ * riccatiP 1 example2DParams s -
          riccatiP 1 example2DParams s * example2DParams.dyn.B * example2DParams.cost.R⁻¹ *
            example2DParams.dyn.Bᵀ * riccatiP 1 example2DParams s +
          example2DParams.cost.Q) * J)) (Icc 0 1) s at hcomp
      simp only [← Matrix.mul_assoc] at hcomp
      refine hcomp.congr_deriv ?_
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [J, diagReflection2D, example2DParams, example2DDynamics, example2DCost,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, inv_one, Fin.sum_univ_two]
        norm_num
      · simp only [J, diagReflection2D, example2DParams, example2DDynamics, example2DCost,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, inv_one, Fin.sum_univ_two]
        norm_num
        ring
      · simp only [J, diagReflection2D, example2DParams, example2DDynamics, example2DCost,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, inv_one, Fin.sum_univ_two]
        norm_num
        ring
      · simp only [J, diagReflection2D, example2DParams, example2DDynamics, example2DCost,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, inv_one, Fin.sum_univ_two]
        norm_num
    · dsimp only
      rw [(isRiccatiPSol_riccatiP zero_le_one hγ).2]
      simp [example2DParams, example2DCost]
  have heq := eqOn_Icc_riccatiP_of_isRiccatiPSol zero_le_one hγ hJP_sol ht
  have h01 := congr_fun (congr_fun heq 0) 1
  have h10 := congr_fun (congr_fun heq 1) 0
  simp only [J, diagReflection2D, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  norm_num at h01 h10
  exact ⟨by linarith, by linarith⟩

private lemma sigmaTraj_example2D_one_offDiag_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sigmaTraj 1 example2DParams 1 t 0 1 = 0 ∧ sigmaTraj 1 example2DParams 1 t 1 0 = 0 := by
  have hγ := example2DParams_mem_admissibleParamSet
  let J := diagReflection2D
  have hJJ := diagReflection2D_mul_self
  have hJM : ∀ s ∈ Icc (0 : ℝ) 1,
      J * closedLoopDrift 1 example2DParams s * J = closedLoopDrift 1 example2DParams s := by
    intro s hs
    obtain ⟨h01, h10⟩ := riccatiP_example2DParams_offDiag_zero hs
    simp only [example2DParams, example2DDynamics, example2DCost] at h01 h10
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [J, diagReflection2D, closedLoopDrift_def, example2DParams, example2DDynamics,
        example2DCost, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, inv_one, Fin.sum_univ_two]
      norm_num
    · simp only [J, diagReflection2D, closedLoopDrift_def, example2DParams, example2DDynamics,
        example2DCost, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, inv_one, Fin.sum_univ_two]
      norm_num
      rw [h01, neg_zero]
    · simp only [J, diagReflection2D, closedLoopDrift_def, example2DParams, example2DDynamics,
        example2DCost, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, inv_one, Fin.sum_univ_two]
      norm_num
      rw [h10, neg_zero]
    · simp only [J, diagReflection2D, closedLoopDrift_def, example2DParams, example2DDynamics,
        example2DCost, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, inv_one, Fin.sum_univ_two]
      norm_num
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.mulLeft ℝ J).comp (LinearMap.mulRight ℝ J))
  have hJSig : IsSigmaLyapunovSol 1 example2DParams (riccatiP 1 example2DParams) 1
      (fun s ↦ J * sigmaTraj 1 example2DParams 1 s * J) := by
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · have hcomp := L.hasFDerivAt.comp_hasDerivWithinAt s
        ((isSigmaLyapunovSol_sigmaTraj zero_le_one hγ 1).1 s hs)
      change HasDerivWithinAt (fun s ↦ J * (sigmaTraj 1 example2DParams 1 s * J))
        (J * ((closedLoopDrift 1 example2DParams s * sigmaTraj 1 example2DParams 1 s +
          sigmaTraj 1 example2DParams 1 s * (closedLoopDrift 1 example2DParams s)ᵀ +
          (2 : ℝ) • example2DDynamics.noiseDiff) * J)) (Icc 0 1) s at hcomp
      simp only [← Matrix.mul_assoc] at hcomp
      refine hcomp.congr_deriv ?_
      change J * (closedLoopDrift 1 example2DParams s * sigmaTraj 1 example2DParams 1 s +
        sigmaTraj 1 example2DParams 1 s * (closedLoopDrift 1 example2DParams s)ᵀ +
        (2 : ℝ) • example2DDynamics.noiseDiff) * J =
        closedLoopDrift 1 example2DParams s * (J * sigmaTraj 1 example2DParams 1 s * J) +
        (J * sigmaTraj 1 example2DParams 1 s * J) * (closedLoopDrift 1 example2DParams s)ᵀ +
        (2 : ℝ) • example2DDynamics.noiseDiff
      rw [← hJM s hs]
      obtain ⟨hp01, hp10⟩ := riccatiP_example2DParams_offDiag_zero hs
      simp only [example2DParams, example2DDynamics, example2DCost] at hp01 hp10
      ext i j
      fin_cases i <;> fin_cases j <;>
        · simp only [J, diagReflection2D, closedLoopDrift_def, LQGDynamics.noiseDiff_def,
            example2DParams, example2DDynamics, example2DCost, Matrix.add_apply, Matrix.sub_apply,
            Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply,
            inv_one, smul_eq_mul, Fin.sum_univ_two]
          norm_num
          try rw [hp01]
          try rw [hp10]
          ring
    · dsimp only
      rw [(isSigmaLyapunovSol_sigmaTraj zero_le_one hγ 1).2]
      simpa [J] using hJJ
  have heq := (existsUnique_sigmaTraj zero_le_one hγ 1).choose_spec.2.2 _ hJSig
  have huniq1 := (existsUnique_sigmaTraj zero_le_one hγ 1).choose_spec.2.2 _
    (isSigmaLyapunovSol_sigmaTraj zero_le_one hγ 1)
  have h10 := congr_fun (congr_fun ((heq ht).trans (huniq1 ht).symm) 0) 1
  have h01 := congr_fun (congr_fun ((heq ht).trans (huniq1 ht).symm) 1) 0
  simp only [J, diagReflection2D, Matrix.mul_apply, Fin.sum_univ_two] at h10 h01
  norm_num at h10 h01
  exact ⟨by linarith, by linarith⟩

private lemma sigmaTraj_example2D_two_offDiag_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sigmaTraj 1 example2DParams (example2DInit 1).2 t 0 1 ≠ 0 := by
  have hγ := example2DParams_mem_admissibleParamSet
  let Sig2 := sigmaTraj 1 example2DParams (example2DInit 1).2
  let c : ℝ → (Fin 1 → ℝ) := fun s _ ↦ Sig2 s 0 1
  let A_c : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦
    Matrix.of fun _ _ ↦ closedLoopDrift 1 example2DParams s 0 0 +
      closedLoopDrift 1 example2DParams s 1 1
  have hA_cont : ContinuousOn A_c (Icc (0 : ℝ) 1) := by
    have hM := (contDiffOn_closedLoopDrift zero_le_one hγ).continuousOn
    refine continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ ?_
    exact ((continuous_apply 0).comp_continuousOn ((continuous_apply 0).comp_continuousOn hM)).add
      ((continuous_apply 1).comp_continuousOn ((continuous_apply 1).comp_continuousOn hM))
  have hc_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt c (A_c s *ᵥ c s + 0) (Icc (0 : ℝ) 1) s := by
    intro s hs
    have hSig_d := (isSigmaLyapunovSol_sigmaTraj zero_le_one hγ (example2DInit 1).2).1 s hs
    let hproj : (Matrix (Fin 2) (Fin 2) ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M _ ↦ M 0 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hcomp := hproj.hasFDerivAt.comp_hasDerivWithinAt s hSig_d
    change HasDerivWithinAt c (fun _ ↦
      (closedLoopDrift 1 example2DParams s * sigmaTraj 1 example2DParams (example2DInit 1).2 s +
        sigmaTraj 1 example2DParams (example2DInit 1).2 s * (closedLoopDrift 1 example2DParams s)ᵀ +
        (2 : ℝ) • example2DDynamics.noiseDiff) 0 1) (Icc 0 1) s at hcomp
    refine hcomp.congr_deriv ?_
    obtain ⟨hp01, hp10⟩ := riccatiP_example2DParams_offDiag_zero hs
    have hSig_symm : (Sig2 s).IsSymm :=
      isSymm_of_lyapunov_ode (contDiffOn_closedLoopDrift zero_le_one hγ).continuousOn
        (fun _ _ ↦ isHermitian_iff_isSymm.mp
          example2DDynamics.posSemidef_two_smul_noiseDiff.isHermitian)
        (example2DInit_isSymm 1)
        (isSigmaLyapunovSol_sigmaTraj zero_le_one hγ (example2DInit 1).2).2
        (isSigmaLyapunovSol_sigmaTraj zero_le_one hγ (example2DInit 1).2).1 s hs
    ext _
    dsimp [hproj, A_c, c, mulVec, dotProduct]
    have hM01 : closedLoopDrift 1 example2DParams s 0 1 = 0 := by
      simp [closedLoopDrift_def, example2DParams, example2DDynamics, example2DCost]
      simpa [example2DParams, example2DDynamics, example2DCost] using hp01
    have hM10 : closedLoopDrift 1 example2DParams s 1 0 = 0 := by
      simp [closedLoopDrift_def, example2DParams, example2DDynamics, example2DCost]
      simpa [example2DParams, example2DDynamics, example2DCost] using hp10
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM01, hM10, LQGDynamics.noiseDiff_def,
      example2DDynamics]
    ring
  intro hzero
  have hc_t : c t = 0 := funext fun _ ↦ hzero
  have hzero_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun _ : ℝ ↦ (0 : Fin 1 → ℝ)) (A_c s *ᵥ 0 + 0) (Icc (0 : ℝ) 1) s := by
    intro s _
    simpa using hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (0 : Fin 1 → ℝ)
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have heq0 := eqOn_Icc_of_vec_linear_ode_terminal (hA_cont.mono hsub)
    (fun s hs ↦ (hc_ode s (hsub hs)).mono hsub)
    (fun s hs ↦ (hzero_ode s (hsub hs)).mono hsub) hc_t
  have hc0 : c 0 0 = 1 / 2 := by
    dsimp [c, Sig2]
    rw [(isSigmaLyapunovSol_sigmaTraj zero_le_one hγ (example2DInit 1).2).2]
    norm_num [example2DInit]
  have h0_eq := congr_fun (heq0 ⟨le_rfl, ht.1⟩) 0
  rw [hc0] at h0_eq
  norm_num at h0_eq

/-- `example2DParams ∈ hatGamma1 1 example2DInit`: the stacked Lyapunov-Kronecker matrix has
full rank `4 = 2²` at every `t ∈ [0, 1]`. -/
theorem example2DParams_mem_hatGamma1 :
    example2DParams ∈ hatGamma1 1 example2DInit := by
  refine ⟨example2DParams_mem_admissibleParamSet, fun t ht ↦ ?_⟩
  suffices hinj : Function.Injective (obsCovMatrix 1 example2DParams example2DInit t).mulVecLin by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin]
    norm_num
  rw [injective_iff_map_eq_zero]
  intro w hw
  let H : Matrix (Fin 2) (Fin 2) ℝ := (vecLinearEquiv ℝ (Fin 2) (Fin 2)).symm w
  have hwH : H.vec = w := by ext ⟨j, i⟩; simp [H]
  have hSig_symm : ∀ i : Fin 2, ((obsOperator 1 example2DParams example2DInit i).2 t).IsSymm :=
    fun i ↦ by
      have hsol := isSigmaLyapunovSol_sigmaTraj zero_le_one
        example2DParams_mem_admissibleParamSet (example2DInit i).2
      exact isSymm_of_lyapunov_ode
        (contDiffOn_closedLoopDrift zero_le_one example2DParams_mem_admissibleParamSet).continuousOn
        (fun _ _ ↦ isHermitian_iff_isSymm.mp
          example2DDynamics.posSemidef_two_smul_noiseDiff.isHermitian)
        (example2DInit_isSymm i) hsol.2 hsol.1 t ht
  rw [mulVecLin_apply, ← hwH] at hw
  change stackedLyapunovKron (fun i ↦ (obsOperator 1 example2DParams example2DInit i).2 t) *ᵥ
    H.vec = 0 at hw
  rw [stackedLyapunovKron_mulVec_vec hSig_symm] at hw
  let Sig1 := sigmaTraj 1 example2DParams 1 t
  let Sig2 := sigmaTraj 1 example2DParams (example2DInit 1).2 t
  have hSig1_pd : Sig1.PosDef :=
    posDef_sigmaTraj zero_le_one example2DParams_mem_admissibleParamSet (example2DInit_posDef 0) ht
  obtain ⟨hSig1_01, hSig1_10⟩ := sigmaTraj_example2D_one_offDiag_zero ht
  have hc_ne : Sig2 0 1 ≠ 0 := sigmaTraj_example2D_two_offDiag_ne_zero ht
  have hSig2_symm : Sig2 1 0 = Sig2 0 1 := by
    have h2s : Sig2ᵀ = Sig2 := (hSig_symm 1).eq
    exact (congr_fun (congr_fun h2s 1) 0).symm
  have heq1 : H * Sig1 + Sig1 * Hᵀ = 0 := by
    ext r c
    exact congr_fun hw (0, (c, r))
  have heq2 : H * Sig2 + Sig2 * Hᵀ = 0 := by
    ext r c
    exact congr_fun hw (1, (c, r))
  have h1_00 := congr_fun (congr_fun heq1 0) 0
  have h1_11 := congr_fun (congr_fun heq1 1) 1
  have h2_00 := congr_fun (congr_fun heq2 0) 0
  have h2_11 := congr_fun (congr_fun heq2 1) 1
  simp only [Sig1, Sig2, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, transpose_apply,
    Fin.sum_univ_two] at h1_00 h1_11 h2_00 h2_11
  dsimp only [Sig2] at hSig2_symm
  rw [hSig1_01, hSig1_10] at h1_00 h1_11
  rw [hSig2_symm] at h2_00 h2_11
  have hs0 : 0 < Sig1 0 0 := hSig1_pd.diag_pos
  have hs1 : 0 < Sig1 1 1 := hSig1_pd.diag_pos
  have hH00 : H 0 0 = 0 := by
    have : 2 * Sig1 0 0 * H 0 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hH11 : H 1 1 = 0 := by
    have : 2 * Sig1 1 1 * H 1 1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  rw [hH00] at h2_00
  rw [hH11] at h2_11
  have hH01 : H 0 1 = 0 := by
    have : 2 * Sig2 0 1 * H 0 1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hc_ne)
  have hH10 : H 1 0 = 0 := by
    have : 2 * Sig2 0 1 * H 1 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hc_ne)
  have hH_zero : H = 0 := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [hH00, hH01, hH10, hH11]
  rw [← hwH, hH_zero, vec_zero]

/-- Joint non-vacuity corollary: `example2DParams` lies in `hatGamma1 1 example2DInit ∩ hatGamma2 1`
with linearly independent initial means, so local control identifiability (Theorem 5), full
operator identifiability (Lemmas 3–5), SDP consistent cost recovery (Theorem 6), and global
control identifiability (Corollary 1) simultaneously apply. -/
theorem example2DParams_joint_identifiable :
    example2DParams ∈ hatGamma1 1 example2DInit ∩ hatGamma2 1 ∧
    LocallyIdentifiableControl 1 (hatGamma1 1 example2DInit) example2DInit ∧
    GloballyIdentifiableControl 1 (hatGamma1 1 example2DInit ∩ hatGamma2 1) example2DInit :=
  ⟨⟨example2DParams_mem_hatGamma1, example2DParams_mem_hatGamma2⟩,
   locallyIdentifiableControl_of_mem_hatGamma1 zero_lt_one (by norm_num) example2DInit_isSymm,
   globallyIdentifiableControl_of_mem_hatGamma1_inter_hatGamma2 zero_lt_one
     example2DInit_linearIndependent example2DInit_isSymm⟩

/-! ### 3. Sharpness counterexample for Definition 5 query initialization argument -/

/-- Parameter tuple with nonzero terminal mean-field coupling `Q̄_T = I₂`, used to show that
`controlMap` depends on the query initialization `(x̄₀, Σ₀)`. -/
def example2DQuerySensitivityParams : LQGCoefficients 2 :=
  ⟨example2DDynamics, ⟨1, 0, 0, 0, 1⟩⟩

/-- In `arXiv:2606.09302v2` (`body.tex`), Definition 5 writes `F(γ₁, ψ_γ(ℐ))` without passing
`(x̄₀, Σ₀)`. For `example2DQuerySensitivityParams` (`Q̄_T = I₂`), the optimal controls along the
two trajectories in `example2DInit` differ at `t = 1`, proving that `F` must depend on the query
initialization. -/
theorem controlMap_depends_on_query_initialCondition :
    (controlMap 1 example2DQuerySensitivityParams (example2DInit 0)).1 1 ≠
      (controlMap 1 example2DQuerySensitivityParams (example2DInit 1)).1 1 := by
  have hγ : example2DQuerySensitivityParams ∈ admissibleParamSet 2 :=
    ⟨mem_admissibleDynamicsSet_iff.mpr
        (by simp [example2DQuerySensitivityParams, example2DDynamics]),
      Matrix.PosDef.one, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero,
      Matrix.PosSemidef.one⟩
  have hctrl : ∀ i : Fin 2,
      (controlMap 1 example2DQuerySensitivityParams (example2DInit i)).1 1 =
        (1 / 2 : ℝ) • terminalMeanLinEquiv zero_le_one hγ (example2DInit i).1 := fun i ↦ by
    have hbvp : costateTraj 1 example2DQuerySensitivityParams (example2DInit i).1 1 =
        (1 / 2 : ℝ) • meanTraj 1 example2DQuerySensitivityParams (example2DInit i).1 1 := by
      simpa [example2DQuerySensitivityParams, example2DCost] using
        (isMeanCostateBVPSol_meanTraj_costateTraj zero_le_one hγ (example2DInit i).1).2.2.2
    rw [controlMap_def]
    dsimp only
    rw [hbvp]
    simp only [LQGCoefficients.tildeOp_def, example2DQuerySensitivityParams, example2DDynamics,
      inv_one, transpose_one, Matrix.one_mul, mulVec_smul, one_mulVec, terminalMeanLinEquiv_apply]
  rw [hctrl 0, hctrl 1]
  intro heq
  have hmean_eq : (example2DInit 0).1 = (example2DInit 1).1 :=
    (terminalMeanLinEquiv zero_le_one hγ).injective (smul_right_injective _ (by norm_num) heq)
  have h00 := congr_fun hmean_eq 0
  norm_num [example2DInit] at h00

end Papers.arxiv_2606_09302
