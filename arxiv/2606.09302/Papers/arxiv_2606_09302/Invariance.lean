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
public import Papers.arxiv_2606_09302.Equilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Normed

/-!
# Non-Injectivity of the Trajectory Mapping and Parameter Equivalence Classes

Formalizes Section 3.2 (`\label{section:canonical_class}`, Theorems 3–4, Lemma 2, and Remark 1)
of Grégoire Lambrecht and Mathieu Laurière, *Inverse Problems for Costs and Controls in LQG MFGs
via Mean Field Trajectories* (`arXiv:2606.09302v2`, `body.tex`).

## Main declarations

* `Papers.arxiv_2606_09302.actuationNormalizedParams`,
  `actuationNormalizedParams_mem_admissibleParamSet`,
  `trajectoryMap_actuationNormalizedParams_eqOn`: exact trajectory invariance under normalizing
  `(B, R)` to `(I_n, (Bᵀ)⁻¹ * R * B⁻¹)` (Theorem 3).
* `Papers.arxiv_2606_09302.consistentCost_of_controlMap_eqOn`: equal transformed controls
  `(R⁻¹ Bᵀ r, R⁻¹ Bᵀ P)` imply cost consistency `ConsistentCost T γ₁ γ₂ γ₂'` (Lemma 2).
* `Papers.arxiv_2606_09302.tildeRiccati_hasDerivWithinAt`,
  `controlMap_eqOn_of_tilde_and_conjDrift_eq`,
  `consistentCost_of_tilde_and_conjDrift_eq`: invariance of both the control mapping `φ_γ` and
  the trajectory mapping `ψ_γ` whenever `(Q̃, Q̃_T, Q̃̄, Q̃̄_T, 𝒜)` agree (Theorem 4).
* `Papers.arxiv_2606_09302.consistentCost_of_pos_smul`: positive scalar invariance
  `γ₂' = c • γ₂` (`0 < c`) (Remark 1).

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Section 3.2.1, Theorem 3: `actuationNormalizedParams`,
  `actuationNormalizedParams_mem_admissibleParamSet`,
  `trajectoryMap_actuationNormalizedParams_eqOn`.
* Section 3.2.2, Lemma 2 (`\label{lem:control-eq}`):
  `consistentCost_of_controlMap_eqOn`.
* Section 3.2.2, Theorem 4 (`\label{theorem:tildeQ=tildeQ'_cA=cA'_psi=psi'}`):
  `tildeRiccati_hasDerivWithinAt`,
  `controlMap_eqOn_of_tilde_and_conjDrift_eq`, `consistentCost_of_tilde_and_conjDrift_eq`.
* Section 3.2.2, Remark 1: `consistentCost_of_pos_smul`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_09302

open Matrix Set
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Actuation normalization invariance (Section 3.2.1, Theorem 3) -/

/-- Normalized parameter tuple `(A, I_n, σ, (Bᵀ)⁻¹ * R * B⁻¹, Q, Q_T, Q̄, Q̄_T)` replacing
invertible actuation `B` by `1` (Theorem 3). -/
def actuationNormalizedParams {n : ℕ} (γ : LQGCoefficients n) : LQGCoefficients n :=
  ⟨⟨γ.dyn.A, 1, γ.dyn.σ⟩,
   ⟨(γ.dyn.Bᵀ)⁻¹ * γ.cost.R * γ.dyn.B⁻¹, γ.cost.Q, γ.cost.QT, γ.cost.QBar, γ.cost.QTBar⟩⟩

/-- Definitional expansion of `actuationNormalizedParams`. -/
theorem actuationNormalizedParams_def {n : ℕ} (γ : LQGCoefficients n) :
    actuationNormalizedParams γ =
      ⟨⟨γ.dyn.A, 1, γ.dyn.σ⟩,
       ⟨(γ.dyn.Bᵀ)⁻¹ * γ.cost.R * γ.dyn.B⁻¹, γ.cost.Q, γ.cost.QT, γ.cost.QBar, γ.cost.QTBar⟩⟩ :=
  rfl

/-- If `γ ∈ admissibleParamSet n`, then `actuationNormalizedParams γ ∈ admissibleParamSet n`. -/
theorem actuationNormalizedParams_mem_admissibleParamSet {n : ℕ} {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) :
    actuationNormalizedParams γ ∈ admissibleParamSet n := by
  refine ⟨mem_admissibleDynamicsSet_iff.mpr (by simp [actuationNormalizedParams]), ?_, hγ.2.2⟩
  have hB_det : IsUnit γ.dyn.B.det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B hγ.1)
  have hBt_det : IsUnit γ.dyn.Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B_transpose hγ.1)
  have hR_symm : γ.cost.R.IsSymm := isHermitian_iff_isSymm.mp hγ.2.1.isHermitian
  have hR'_symm : ((γ.dyn.Bᵀ)⁻¹ * γ.cost.R * γ.dyn.B⁻¹).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hR_symm.eq, Matrix.transpose_nonsing_inv,
      Matrix.transpose_nonsing_inv, transpose_transpose, Matrix.mul_assoc]
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  refine ⟨hR'_symm, fun x hx ↦ ?_⟩
  have hBx_ne : γ.dyn.B⁻¹ *ᵥ x ≠ 0 := fun hz ↦ hx <| by
    calc x = (γ.dyn.B * γ.dyn.B⁻¹) *ᵥ x := by
          rw [Matrix.mul_nonsing_inv _ hB_det, one_mulVec]
      _ = γ.dyn.B *ᵥ (γ.dyn.B⁻¹ *ᵥ x) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hz, mulVec_zero]
  have hquad : star x ⬝ᵥ (((γ.dyn.Bᵀ)⁻¹ * γ.cost.R * γ.dyn.B⁻¹) *ᵥ x) =
      star (γ.dyn.B⁻¹ *ᵥ x) ⬝ᵥ (γ.cost.R *ᵥ (γ.dyn.B⁻¹ *ᵥ x)) := by
    simp only [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, Matrix.transpose_nonsing_inv, transpose_transpose]
  change 0 < star x ⬝ᵥ (((γ.dyn.Bᵀ)⁻¹ * γ.cost.R * γ.dyn.B⁻¹) *ᵥ x)
  rw [hquad]
  exact hγ.2.1.dotProduct_mulVec_pos hBx_ne

private lemma actuationNormalized_controlGram_eq {n : ℕ} {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) *
      ((γ.dyn.Bᵀ)⁻¹ * γ.cost.R * γ.dyn.B⁻¹)⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := by
  have hB_det : IsUnit γ.dyn.B.det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B hγ.1)
  have hBt_det : IsUnit γ.dyn.Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B_transpose hγ.1)
  have hR_det : IsUnit γ.cost.R.det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.cost.isUnit_R hγ.2)
  have hinv : ((γ.dyn.Bᵀ)⁻¹ * γ.cost.R * γ.dyn.B⁻¹)⁻¹ = γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      ((γ.dyn.Bᵀ)⁻¹ * γ.cost.R * γ.dyn.B⁻¹) * (γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ)
        = (γ.dyn.Bᵀ)⁻¹ * γ.cost.R * (γ.dyn.B⁻¹ * γ.dyn.B) * γ.cost.R⁻¹ * γ.dyn.Bᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (γ.dyn.Bᵀ)⁻¹ * (γ.cost.R * γ.cost.R⁻¹) * γ.dyn.Bᵀ := by
            rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.mul_one,
              ← Matrix.mul_assoc (γ.dyn.Bᵀ)⁻¹]
      _ = (γ.dyn.Bᵀ)⁻¹ * γ.dyn.Bᵀ := by rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hBt_det
  rw [Matrix.one_mul, transpose_one, Matrix.mul_one, hinv]

/-- **Theorem 3**: for `0 ≤ T`, `γ ∈ admissibleParamSet n`, and any initial condition
`(x̄₀, Σ₀)`, the trajectory mapping `ψ_γ(x̄₀, Σ₀)` coincides on `[0, T]` with
`ψ_{actuationNormalizedParams γ}(x̄₀, Σ₀)`. -/
theorem trajectoryMap_actuationNormalizedParams_eqOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ : LQGCoefficients n} (hγ : γ ∈ admissibleParamSet n)
    (x₀ : Fin n → ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    EqOn (trajectoryMap T γ (x₀, Sig₀)).1
        (trajectoryMap T (actuationNormalizedParams γ) (x₀, Sig₀)).1 (Icc 0 T) ∧
      EqOn (trajectoryMap T γ (x₀, Sig₀)).2
        (trajectoryMap T (actuationNormalizedParams γ) (x₀, Sig₀)).2 (Icc 0 T) := by
  let γ' := actuationNormalizedParams γ
  have hγ' : γ' ∈ admissibleParamSet n := actuationNormalizedParams_mem_admissibleParamSet hγ
  have hgram := actuationNormalized_controlGram_eq hγ
  have hP'_as_γ : IsRiccatiPSol T γ (riccatiP T γ') := by
    have hP' := isRiccatiPSol_riccatiP hT hγ'
    have hB' : γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ = γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := hgram
    have hA' : γ'.dyn.A = γ.dyn.A := rfl
    have hQ' : γ'.cost.Q = γ.cost.Q := rfl
    have hQT' : γ'.cost.QT = γ.cost.QT := rfl
    refine ⟨fun t ht ↦ (hP'.1 t ht).congr_deriv ?_, hP'.2.trans hQT'⟩
    rw [Matrix.mul_assoc (riccatiP T γ' t), Matrix.mul_assoc (riccatiP T γ' t),
      hA', hB', hQ']
    simp only [Matrix.mul_assoc]
  have hP_eq : EqOn (riccatiP T γ') (riccatiP T γ) (Icc 0 T) :=
    eqOn_Icc_riccatiP_of_isRiccatiPSol hT hγ hP'_as_γ
  have hSig'_as_γ : IsSigmaLyapunovSol T γ (riccatiP T γ') Sig₀ (sigmaTraj T γ' Sig₀) := by
    have hSig' := isSigmaLyapunovSol_sigmaTraj hT hγ' Sig₀
    refine ⟨fun t ht ↦ (hSig'.1 t ht).congr_deriv ?_, hSig'.2⟩
    have hdrift : γ'.dyn.A - γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ * riccatiP T γ' t =
        γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * riccatiP T γ' t := by
      have hB' : γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ = γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := hgram
      have hA' : γ'.dyn.A = γ.dyn.A := rfl
      rw [hA', hB']
    rw [hdrift]
    rfl
  have hbx'_as_γ : IsMeanCostateBVPSol T γ (riccatiP T γ') x₀
      (meanTraj T γ' x₀) (costateTraj T γ' x₀) := by
    have hbx' := isMeanCostateBVPSol_meanTraj_costateTraj hT hγ' x₀
    have hB' : γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ = γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := hgram
    have hA' : γ'.dyn.A = γ.dyn.A := rfl
    have hQ' : γ'.cost.QBar = γ.cost.QBar := rfl
    refine ⟨fun t ht ↦ (hbx'.1 t ht).congr_deriv ?_,
      fun t ht ↦ (hbx'.2.1 t ht).congr_deriv ?_, hbx'.2.2.1, hbx'.2.2.2⟩
    · rw [hA', hB']
    · change -((γ'.dyn.Aᵀ - riccatiP T γ' t * γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ) *ᵥ
        costateTraj T γ' x₀ t + (1 / 2 : ℝ) • (γ'.cost.QBar *ᵥ meanTraj T γ' x₀ t)) = _
      have hmul : riccatiP T γ' t * γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ =
          riccatiP T γ' t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := by
        calc
          riccatiP T γ' t * γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ
            = riccatiP T γ' t * (γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ) := by
                simp only [Matrix.mul_assoc]
          _ = riccatiP T γ' t * (γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) := by rw [hB']
          _ = riccatiP T γ' t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := by
                simp only [Matrix.mul_assoc]
      rw [hA', hQ', hmul]
  obtain ⟨_, _, _, _, _, huniq⟩ := existsUnique_nashEquilibrium hT hγ x₀ Sig₀
  have h1 := huniq (riccatiP T γ') (sigmaTraj T γ' Sig₀) (meanTraj T γ' x₀) (costateTraj T γ' x₀)
    ⟨hP'_as_γ, hSig'_as_γ, hbx'_as_γ⟩
  have h2 := huniq (riccatiP T γ) (sigmaTraj T γ Sig₀) (meanTraj T γ x₀) (costateTraj T γ x₀)
    ⟨isRiccatiPSol_riccatiP hT hγ, isSigmaLyapunovSol_sigmaTraj hT hγ Sig₀,
      isMeanCostateBVPSol_meanTraj_costateTraj hT hγ x₀⟩
  exact ⟨fun t ht ↦ (h2.2.2.1 ht).trans (h1.2.2.1 ht).symm,
    fun t ht ↦ (h2.2.1 ht).trans (h1.2.1 ht).symm⟩

/-! ### 2. Cost consistency from transformed controls and operators (Lemma 2 & Theorem 4) -/

/-- **Lemma 2** (`\label{lem:control-eq}`): for fixed `γ₁ ∈ admissibleDynamicsSet n` and
`γ₂, γ₂' ∈ admissibleCostSet n`, if the transformed controls `φ_{(γ₁, γ₂)}(x̄₀, Σ₀)` and
`φ_{(γ₁, γ₂')}(x̄₀, Σ₀)` agree on `[0, T]` for every `(x̄₀, Σ₀)` with `Σ₀ ∈ 𝕊^n_{++}`, then
`γ₂` and `γ₂'` are consistent with respect to `γ₁`. -/
theorem consistentCost_of_controlMap_eqOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ₁ : LQGDynamics n} (hγ₁ : γ₁ ∈ admissibleDynamicsSet n)
    {γ₂ γ₂' : LQGCost n} (hγ₂ : γ₂ ∈ admissibleCostSet n) (hγ₂' : γ₂' ∈ admissibleCostSet n)
    (hctrl : ∀ (x₀ : Fin n → ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ), Sig₀.PosDef →
      EqOn (controlMap T ⟨γ₁, γ₂⟩ (x₀, Sig₀)).1
        (controlMap T ⟨γ₁, γ₂'⟩ (x₀, Sig₀)).1 (Icc 0 T) ∧
      EqOn (controlMap T ⟨γ₁, γ₂⟩ (x₀, Sig₀)).2
        (controlMap T ⟨γ₁, γ₂'⟩ (x₀, Sig₀)).2 (Icc 0 T)) :
    ConsistentCost T γ₁ γ₂ γ₂' := by
  let γ : LQGCoefficients n := ⟨γ₁, γ₂⟩
  let γ' : LQGCoefficients n := ⟨γ₁, γ₂'⟩
  have hγ : γ ∈ admissibleParamSet n := ⟨hγ₁, hγ₂⟩
  have hγ' : γ' ∈ admissibleParamSet n := ⟨hγ₁, hγ₂'⟩
  intro x₀ Sig₀ hSig₀
  obtain ⟨hr_eq, hP_eq⟩ := hctrl x₀ Sig₀ hSig₀
  have hM_eq : ∀ t ∈ Icc 0 T, closedLoopDrift T γ t = closedLoopDrift T γ' t := fun t ht ↦ by
    have htP := hP_eq ht
    simp only [controlMap_def, LQGCoefficients.tildeOp_def] at htP
    simp only [closedLoopDrift_def, γ, γ', Matrix.mul_assoc] at htP ⊢
    rw [htP]
  have hM_cont : ContinuousOn (closedLoopDrift T γ) (Icc 0 T) :=
    (contDiffOn_closedLoopDrift hT hγ).continuousOn
  have hbx_ode := isMeanCostateBVPSol_meanTraj_costateTraj hT hγ x₀
  have hbx'_ode := isMeanCostateBVPSol_meanTraj_costateTraj hT hγ' x₀
  have hbx_eq : EqOn (meanTraj T γ x₀) (meanTraj T γ' x₀) (Icc 0 T) := by
    refine eqOn_Icc_of_vec_linear_ode hM_cont
      (f := fun t ↦ -(γ.dyn.B *ᵥ (γ.tildeOp *ᵥ costateTraj T γ x₀ t)))
      (fun t ht ↦ (hbx_ode.1 t ht).congr_deriv (by
        simp only [closedLoopDrift_def, LQGCoefficients.tildeOp_def, sub_eq_add_neg,
          mulVec_mulVec, Matrix.mul_assoc]))
      (fun t ht ↦ (hbx'_ode.1 t ht).congr_deriv (by
        have htr := hr_eq ht
        simp only [controlMap_def] at htr
        have h1 : (γ'.dyn.A - γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ * riccatiP T γ' t) *ᵥ
            meanTraj T γ' x₀ t = closedLoopDrift T γ t *ᵥ meanTraj T γ' x₀ t := by
          congr 1; exact (hM_eq t ht).symm
        have h2 : (γ'.dyn.B * γ'.cost.R⁻¹ * γ'.dyn.Bᵀ) *ᵥ costateTraj T γ' x₀ t =
            γ.dyn.B *ᵥ (γ.tildeOp *ᵥ costateTraj T γ x₀ t) := by
          dsimp only [γ, γ'] at htr ⊢
          simp only [LQGCoefficients.tildeOp_def] at htr ⊢
          rw [Matrix.mul_assoc γ₁.B, ← mulVec_mulVec, ← htr, mulVec_mulVec, ← Matrix.mul_assoc γ₁.B]
        rw [h1, h2, sub_eq_add_neg]))
      (hbx_ode.2.2.1.trans hbx'_ode.2.2.1.symm)
  have hSig_ode := isSigmaLyapunovSol_sigmaTraj hT hγ Sig₀
  have hSig'_ode := isSigmaLyapunovSol_sigmaTraj hT hγ' Sig₀
  have hSig_eq : EqOn (sigmaTraj T γ Sig₀) (sigmaTraj T γ' Sig₀) (Icc 0 T) :=
    eqOn_Icc_of_lyapunov_ode hM_cont hSig_ode.1
      (fun t ht ↦ (hSig'_ode.1 t ht).congr_deriv (by
        change closedLoopDrift T γ' t * sigmaTraj T γ' Sig₀ t +
          sigmaTraj T γ' Sig₀ t * (closedLoopDrift T γ' t)ᵀ + (2 : ℝ) • γ'.dyn.noiseDiff = _
        rw [hM_eq t ht]))
      (hSig_ode.2.trans hSig'_ode.2.symm)
  exact ⟨hbx_eq, hSig_eq⟩

/-- Transformed Riccati differential equation satisfied by `P̃(t) = R⁻¹ Bᵀ P(t)` on `[0, T]`
(Section 4.1 of `arXiv:2606.09302v2`). -/
theorem tildeRiccati_hasDerivWithinAt {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ γ.tildeOp * riccatiP T γ s)
      (-(γ.tildeOp * riccatiP T γ t) * γ.dyn.A - γ.conjDrift * (γ.tildeOp * riccatiP T γ t) +
        (γ.tildeOp * riccatiP T γ t) * γ.dyn.B * (γ.tildeOp * riccatiP T γ t) - γ.tildeQ)
      (Icc 0 T) t := by
  have hB_det : IsUnit γ.dyn.Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B_transpose hγ.1)
  have hR_det : IsUnit γ.cost.R.det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.cost.isUnit_R hγ.2)
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ γ.tildeOp)
  have hcomp := L.hasFDerivAt.comp_hasDerivWithinAt t ((isRiccatiPSol_riccatiP hT hγ).1 t ht)
  refine hcomp.congr_deriv ?_
  change γ.tildeOp * (-(riccatiP T γ t * γ.dyn.A + γ.dyn.Aᵀ * riccatiP T γ t -
    riccatiP T γ t * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * riccatiP T γ t + γ.cost.Q)) = _
  have hconj_mul : γ.tildeOp * (γ.dyn.Aᵀ * riccatiP T γ t) =
      γ.conjDrift * (γ.tildeOp * riccatiP T γ t) := by
    rw [LQGCoefficients.conjDrift_def, LQGCoefficients.tildeOp_def]
    calc
      γ.cost.R⁻¹ * γ.dyn.Bᵀ * (γ.dyn.Aᵀ * riccatiP T γ t)
        = γ.cost.R⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * ((γ.dyn.Bᵀ)⁻¹ * γ.dyn.Bᵀ) * riccatiP T γ t := by
            rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = γ.cost.R⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * (γ.cost.R * γ.cost.R⁻¹) *
            γ.dyn.Bᵀ * riccatiP T γ t := by
            rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (γ.cost.R⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * γ.cost.R) *
            (γ.cost.R⁻¹ * γ.dyn.Bᵀ * riccatiP T γ t) := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, hconj_mul,
    ← LQGCoefficients.tildeQ_def]
  simp only [LQGCoefficients.tildeOp_def, Matrix.mul_assoc, Matrix.neg_mul]
  abel

/-- Equality of transformed controls `(R⁻¹ Bᵀ r, R⁻¹ Bᵀ P)` on `[0, T]` whenever
`(Q̃, Q̃_T, Q̃̄, Q̃̄_T, 𝒜)` coincide for two admissible cost tuples. -/
theorem controlMap_eqOn_of_tilde_and_conjDrift_eq {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ₁ : LQGDynamics n} (hγ₁ : γ₁ ∈ admissibleDynamicsSet n)
    {γ₂ γ₂' : LQGCost n} (hγ₂ : γ₂ ∈ admissibleCostSet n) (hγ₂' : γ₂' ∈ admissibleCostSet n)
    (htQ : (⟨γ₁, γ₂⟩ : LQGCoefficients n).tildeQ = (⟨γ₁, γ₂'⟩ : LQGCoefficients n).tildeQ)
    (htQT : (⟨γ₁, γ₂⟩ : LQGCoefficients n).tildeQT = (⟨γ₁, γ₂'⟩ : LQGCoefficients n).tildeQT)
    (htQBar : (⟨γ₁, γ₂⟩ : LQGCoefficients n).tildeQBar =
      (⟨γ₁, γ₂'⟩ : LQGCoefficients n).tildeQBar)
    (htQTBar : (⟨γ₁, γ₂⟩ : LQGCoefficients n).tildeQTBar =
      (⟨γ₁, γ₂'⟩ : LQGCoefficients n).tildeQTBar)
    (hcA : (⟨γ₁, γ₂⟩ : LQGCoefficients n).conjDrift =
      (⟨γ₁, γ₂'⟩ : LQGCoefficients n).conjDrift)
    (x₀ : Fin n → ℝ) (Sig₀ : Matrix (Fin n) (Fin n) ℝ) :
    EqOn (controlMap T ⟨γ₁, γ₂⟩ (x₀, Sig₀)).1
        (controlMap T ⟨γ₁, γ₂'⟩ (x₀, Sig₀)).1 (Icc 0 T) ∧
      EqOn (controlMap T ⟨γ₁, γ₂⟩ (x₀, Sig₀)).2
        (controlMap T ⟨γ₁, γ₂'⟩ (x₀, Sig₀)).2 (Icc 0 T) := by
  let γ : LQGCoefficients n := ⟨γ₁, γ₂⟩
  let γ' : LQGCoefficients n := ⟨γ₁, γ₂'⟩
  have hγ : γ ∈ admissibleParamSet n := ⟨hγ₁, hγ₂⟩
  have hγ' : γ' ∈ admissibleParamSet n := ⟨hγ₁, hγ₂'⟩
  have htP_eq : EqOn (fun t ↦ γ.tildeOp * riccatiP T γ t)
      (fun t ↦ γ'.tildeOp * riccatiP T γ' t) (Icc 0 T) :=
    eqOn_Icc_of_generalRiccati_terminal
      (A_L := fun _ ↦ -γ.conjDrift) (A_R := fun _ ↦ -γ₁.A)
      (B_quad := fun _ ↦ γ₁.B) (C_const := fun _ ↦ -γ.tildeQ)
      continuousOn_const continuousOn_const continuousOn_const
      (fun t ht ↦ (tildeRiccati_hasDerivWithinAt hT hγ ht).congr_deriv (by
        simp only [Matrix.neg_mul, Matrix.mul_neg]; abel))
      (fun t ht ↦ (tildeRiccati_hasDerivWithinAt hT hγ' ht).congr_deriv (by
        rw [← hcA, ← htQ]; simp only [Matrix.neg_mul, Matrix.mul_neg]; abel))
      (by
        rw [(isRiccatiPSol_riccatiP hT hγ).2, (isRiccatiPSol_riccatiP hT hγ').2,
          ← LQGCoefficients.tildeQT_def, ← LQGCoefficients.tildeQT_def, htQT])
  obtain ⟨Z, hZ0, hZ_sol, hZ_neg_psd⟩ := exists_forwardDecouplingZ hT hγ
  have hBt_det : IsUnit γ₁.Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (γ₁.isUnit_B_transpose hγ₁)
  have hR_det : IsUnit γ₂.R.det := (Matrix.isUnit_iff_isUnit_det _).mp (γ₂.isUnit_R hγ₂)
  let S : Matrix (Fin n) (Fin n) ℝ := (γ₁.Bᵀ)⁻¹ * γ₂.R
  have hS_det : IsUnit S.det := by
    dsimp only [S]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hBt_det.inv.mul hR_det
  let tZ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Z t * S
  have htZ0 : tZ 0 = 0 := by simp [tZ, hZ0]
  have htZ_sol : IsForwardRiccatiSolOn
      (fun t ↦ γ₁.A - γ₁.B * (γ.tildeOp * riccatiP T γ t))
      (fun _ ↦ -γ₁.B)
      (fun _ ↦ -((1 / 2 : ℝ) • γ.tildeQBar))
      (fun t ↦ -(γ.conjDrift - (γ.tildeOp * riccatiP T γ t) * γ₁.B))
      tZ (Icc 0 T) := by
    intro t ht
    let Rmul : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ S)
    refine (Rmul.hasFDerivAt.comp_hasDerivWithinAt t (hZ_sol t ht)).congr_deriv ?_
    change (LinearMap.mulRight ℝ S) _ = _
    rw [LinearMap.mulRight_apply]
    have h1 : -(γ₁.B * (γ₂.R⁻¹ * γ₁.Bᵀ)) * S = -γ₁.B := by
      simp only [S, Matrix.neg_mul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (γ₁.B * γ₂.R⁻¹), Matrix.mul_nonsing_inv _ hBt_det, Matrix.mul_one,
        Matrix.mul_assoc γ₁.B, Matrix.nonsing_inv_mul _ hR_det, Matrix.mul_one]
    have h2 : -(γ₁.Aᵀ - riccatiP T γ t * (γ₁.B * (γ₂.R⁻¹ * γ₁.Bᵀ))) * S =
        S * -(γ.conjDrift - (γ.tildeOp * riccatiP T γ t) * γ₁.B) := by
      simp only [γ, S, LQGCoefficients.conjDrift_def, LQGCoefficients.tildeOp_def, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub]
      congr 2
      · simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc γ₁.Bᵀ⁻¹, Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hBt_det, Matrix.one_mul]
      · simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (riccatiP T γ t * γ₁.B * γ₂.R⁻¹), Matrix.mul_nonsing_inv _ hBt_det,
          Matrix.mul_one, Matrix.mul_assoc (riccatiP T γ t * γ₁.B),
          Matrix.nonsing_inv_mul _ hR_det, Matrix.mul_one,
          Matrix.mul_assoc γ₁.Bᵀ⁻¹, Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hBt_det, Matrix.one_mul]
    have h3 : Z t * (-((1 / 2 : ℝ) • γ₂.QBar) * (Z t * S)) =
        tZ t * (-((1 / 2 : ℝ) • γ.tildeQBar)) * tZ t := by
      simp only [γ, tZ, S, LQGCoefficients.tildeQBar_def, LQGCoefficients.tildeOp_def,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc γ₂.R, Matrix.mul_nonsing_inv _ hR_det, Matrix.one_mul,
        ← Matrix.mul_assoc γ₁.Bᵀ⁻¹, Matrix.nonsing_inv_mul _ hBt_det, Matrix.one_mul]
    simp only [γ, tZ, closedLoopDrift_def, LQGCoefficients.tildeOp_def, Matrix.sub_mul,
      Matrix.add_mul, Matrix.mul_assoc] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hKT_psd : ((1 / 2 : ℝ) • γ₂.QTBar).PosSemidef := hγ₂.2.2.2.2.smul (by norm_num)
  have hdet0 : (((1 / 2 : ℝ) • γ₂.QTBar) * Z T - 1).det ≠ 0 :=
    (isUnit_one_sub_mul_of_neg_posSemidef_of_posSemidef
      (hZ_neg_psd T ⟨hT, le_rfl⟩) hKT_psd).2.2.2
  have hdet_tilde : (((1 / 2 : ℝ) • γ.tildeQTBar) * tZ T - 1).det ≠ 0 := by
    have hconj_mat : ((1 / 2 : ℝ) • γ.tildeQTBar) * tZ T - 1 =
        S⁻¹ * (((1 / 2 : ℝ) • γ₂.QTBar) * Z T - 1) * S := by
      have hSinv : S⁻¹ = γ₂.R⁻¹ * γ₁.Bᵀ := by
        refine Matrix.inv_eq_right_inv ?_
        calc
          S * (γ₂.R⁻¹ * γ₁.Bᵀ) = (γ₁.Bᵀ)⁻¹ * (γ₂.R * γ₂.R⁻¹) * γ₁.Bᵀ := by
                simp only [S, Matrix.mul_assoc]
          _ = (γ₁.Bᵀ)⁻¹ * γ₁.Bᵀ := by rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one]
          _ = 1 := Matrix.nonsing_inv_mul _ hBt_det
      simp only [γ, S, tZ, LQGCoefficients.tildeQTBar_def, LQGCoefficients.tildeOp_def,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSinv,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc γ₁.Bᵀ (γ₁.Bᵀ)⁻¹ γ₂.R, Matrix.mul_nonsing_inv _ hBt_det, Matrix.one_mul,
        Matrix.nonsing_inv_mul _ hR_det]
    rw [hconj_mat, Matrix.det_mul, Matrix.det_mul, mul_comm (S⁻¹.det), mul_assoc,
      ← Matrix.det_mul, Matrix.nonsing_inv_mul _ hS_det, det_one, mul_one]
    exact hdet0
  have hbvp_sol (δ : LQGCoefficients n) (hδ : δ ∈ admissibleParamSet n) (hδ_dyn : δ.dyn = γ₁)
      (hPδ : EqOn (fun t ↦ δ.tildeOp * riccatiP T δ t)
        (fun t ↦ γ.tildeOp * riccatiP T γ t) (Icc 0 T))
      (hQBarδ : δ.tildeQBar = γ.tildeQBar) (hQTBarδ : δ.tildeQTBar = γ.tildeQTBar)
      (hcAδ : δ.conjDrift = γ.conjDrift) :
      IsLinearBVPSolOn T
        (fun t ↦ γ₁.A - γ₁.B * (γ.tildeOp * riccatiP T γ t))
        (fun _ ↦ -γ₁.B)
        (fun _ ↦ -((1 / 2 : ℝ) • γ.tildeQBar))
        (fun t ↦ -(γ.conjDrift - (γ.tildeOp * riccatiP T γ t) * γ₁.B))
        ((1 / 2 : ℝ) • γ.tildeQTBar) x₀
        (meanTraj T δ x₀) (fun t ↦ δ.tildeOp *ᵥ costateTraj T δ x₀ t) := by
    have hraw := isMeanCostateBVPSol_meanTraj_costateTraj hT hδ x₀
    let tL : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin δ.tildeOp)
    have hBδ_det : IsUnit δ.dyn.Bᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (δ.dyn.isUnit_B_transpose hδ.1)
    have hRδ_det : IsUnit δ.cost.R.det := (Matrix.isUnit_iff_isUnit_det _).mp (δ.cost.isUnit_R hδ.2)
    refine ⟨fun t ht ↦ (hraw.1 t ht).congr_deriv ?_,
      fun t ht ↦ (tL.hasFDerivAt.comp_hasDerivWithinAt t (hraw.2.1 t ht)).congr_deriv ?_,
      hraw.2.2.1, ?_⟩
    · have hPδt : δ.tildeOp * riccatiP T δ t = γ.tildeOp * riccatiP T γ t := hPδ ht
      dsimp only
      rw [← hPδt]
      simp only [LQGCoefficients.tildeOp_def, sub_eq_add_neg, mulVec_mulVec,
        Matrix.mul_assoc]
      rw [hδ_dyn, Matrix.neg_mul, neg_mulVec]
    · have hPδt : δ.tildeOp * riccatiP T δ t = γ.tildeOp * riccatiP T γ t := hPδ ht
      dsimp only
      change δ.tildeOp *ᵥ (-((δ.dyn.Aᵀ - riccatiP T δ t * δ.dyn.B * δ.cost.R⁻¹ * δ.dyn.Bᵀ) *ᵥ
        costateTraj T δ x₀ t + (1 / 2 : ℝ) • (δ.cost.QBar *ᵥ meanTraj T δ x₀ t))) = _
      rw [← hQBarδ, ← hcAδ, ← hPδt]
      simp only [LQGCoefficients.tildeOp_def, LQGCoefficients.conjDrift_def,
        LQGCoefficients.tildeQBar_def, mulVec_neg, mulVec_add, mulVec_sub, mulVec_smul,
        mulVec_mulVec, sub_mulVec, neg_mulVec]
      have h1 : (δ.cost.R⁻¹ * δ.dyn.Bᵀ * δ.dyn.Aᵀ) *ᵥ costateTraj T δ x₀ t =
          ((δ.cost.R⁻¹ * δ.dyn.Bᵀ * δ.dyn.Aᵀ * (δ.dyn.Bᵀ)⁻¹ * δ.cost.R) *
            (δ.cost.R⁻¹ * δ.dyn.Bᵀ)) *ᵥ costateTraj T δ x₀ t := by
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc δ.cost.R, Matrix.mul_nonsing_inv _ hRδ_det, Matrix.one_mul,
          ← Matrix.mul_assoc δ.dyn.Bᵀ, Matrix.nonsing_inv_mul _ hBδ_det, Matrix.mul_one]
      have h2 : (δ.cost.R⁻¹ * δ.dyn.Bᵀ * (riccatiP T δ t * δ.dyn.B * δ.cost.R⁻¹ * δ.dyn.Bᵀ)) *ᵥ
          costateTraj T δ x₀ t =
          ((δ.cost.R⁻¹ * δ.dyn.Bᵀ * riccatiP T δ t * δ.dyn.B) * (δ.cost.R⁻¹ * δ.dyn.Bᵀ)) *ᵥ
            costateTraj T δ x₀ t := by
        simp only [Matrix.mul_assoc]
      rw [h1, h2, hδ_dyn]
      simp only [neg_add, Matrix.neg_mul, neg_mulVec, Matrix.sub_mul, sub_mulVec, add_comm,
        smul_mulVec]
    · dsimp only
      rw [hraw.2.2.2, ← hQTBarδ, LQGCoefficients.tildeQTBar_def, mulVec_smul, mulVec_mulVec,
        smul_mulVec]
  have hbvp_uniq := eqOn_linearBVP_of_forwardRiccati hT
    (continuousOn_const.sub (continuousOn_const.mul
      ((continuousOn_const.mul (contDiffOn_riccatiP hT hγ).continuousOn))))
    continuousOn_const
    (continuousOn_const.sub (((continuousOn_const.mul
      (contDiffOn_riccatiP hT hγ).continuousOn)).mul continuousOn_const)).neg
    htZ_sol htZ0 hdet_tilde
    (hbvp_sol γ hγ rfl (eqOn_refl _ _) rfl rfl rfl)
    (hbvp_sol γ' hγ' rfl htP_eq.symm htQBar.symm htQTBar.symm hcA.symm)
  exact ⟨hbvp_uniq.2, htP_eq⟩

/-- **Theorem 4** (`\label{theorem:tildeQ=tildeQ'_cA=cA'_psi=psi'}`): for `0 ≤ T`,
`γ₁ ∈ admissibleDynamicsSet n`, and `γ₂, γ₂' ∈ admissibleCostSet n`, if `(Q̃, Q̃_T, Q̃̄, Q̃̄_T)` and
`𝒜` agree for `(γ₁, γ₂)` and `(γ₁, γ₂')`, then `γ₂` and `γ₂'` are consistent with respect to
`γ₁`. -/
theorem consistentCost_of_tilde_and_conjDrift_eq {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ₁ : LQGDynamics n} (hγ₁ : γ₁ ∈ admissibleDynamicsSet n)
    {γ₂ γ₂' : LQGCost n} (hγ₂ : γ₂ ∈ admissibleCostSet n) (hγ₂' : γ₂' ∈ admissibleCostSet n)
    (htQ : (⟨γ₁, γ₂⟩ : LQGCoefficients n).tildeQ = (⟨γ₁, γ₂'⟩ : LQGCoefficients n).tildeQ)
    (htQT : (⟨γ₁, γ₂⟩ : LQGCoefficients n).tildeQT = (⟨γ₁, γ₂'⟩ : LQGCoefficients n).tildeQT)
    (htQBar : (⟨γ₁, γ₂⟩ : LQGCoefficients n).tildeQBar =
      (⟨γ₁, γ₂'⟩ : LQGCoefficients n).tildeQBar)
    (htQTBar : (⟨γ₁, γ₂⟩ : LQGCoefficients n).tildeQTBar =
      (⟨γ₁, γ₂'⟩ : LQGCoefficients n).tildeQTBar)
    (hcA : (⟨γ₁, γ₂⟩ : LQGCoefficients n).conjDrift =
      (⟨γ₁, γ₂'⟩ : LQGCoefficients n).conjDrift) :
    ConsistentCost T γ₁ γ₂ γ₂' :=
  consistentCost_of_controlMap_eqOn hT hγ₁ hγ₂ hγ₂'
    (fun x₀ Sig₀ _ ↦ controlMap_eqOn_of_tilde_and_conjDrift_eq hT hγ₁ hγ₂ hγ₂'
      htQ htQT htQBar htQTBar hcA x₀ Sig₀)

/-- **Remark 1 (positive scaling invariance)**: for any `γ₁ ∈ admissibleDynamicsSet n`,
`γ₂ ∈ admissibleCostSet n`, and `0 < c`, `c • γ₂` is consistent with `γ₂` with respect to `γ₁`.
-/
theorem consistentCost_of_pos_smul {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ₁ : LQGDynamics n} (hγ₁ : γ₁ ∈ admissibleDynamicsSet n)
    {γ₂ : LQGCost n} (hγ₂ : γ₂ ∈ admissibleCostSet n) {c : ℝ} (hc : 0 < c) :
    ConsistentCost T γ₁ γ₂ (c • γ₂) :=
  consistentCost_of_tilde_and_conjDrift_eq hT hγ₁ hγ₂ (smul_mem_admissibleCostSet hγ₂ hc)
    (LQGCoefficients.tildeQ_smul_cost ⟨γ₁, γ₂⟩ hc.ne').symm
    (LQGCoefficients.tildeQT_smul_cost ⟨γ₁, γ₂⟩ hc.ne').symm
    (LQGCoefficients.tildeQBar_smul_cost ⟨γ₁, γ₂⟩ hc.ne').symm
    (LQGCoefficients.tildeQTBar_smul_cost ⟨γ₁, γ₂⟩ hc.ne').symm
    (LQGCoefficients.conjDrift_smul_cost ⟨γ₁, γ₂⟩ hc.ne').symm

end Papers.arxiv_2606_09302
