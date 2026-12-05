module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import Papers.arxiv_2609_10072.StatesAndLoss
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Unitary Covariance, Haar Prior, and Pure-State Fidelity Geometry

Formalizes the transitive unitary group action on projective pure states, the `U(ι)`-invariant Haar
prior probability measure `ν`, unitary invariance of relative-entropy loss, and pure-state fidelity
and Fubini–Study geometry for `arXiv:2609.10072v1` (Subsection 2.4 and Subsection 3.1), under
standard Lean axioms.

## Main declarations

- `unitaryRaySmul`, `unitaryDensitySmul`: unitary group actions on `ℙ ℂ (ι → ℂ)` and
  `DensityState ι`, transitivity `exists_unitaryRaySmul_eq`, and unitary invariance
  `relativeEntropy_unitary_conj` / `reLoss_unitaryRaySmul`.
- `haarPureStateMeasure`: normalized `U(ι)`-invariant Haar prior `ν` on `ℙ ℂ (ι → ℂ)` and its
  orbit-independence and left invariance `map_unitaryRaySmul_haarPureStateMeasure`.
- `pureFidelity`, `buresInfidelitySq`, `fubiniStudyDist`, `ofComplexProjectiveSpace`: pure-state
  fidelity `f(φ, ψ) = Tr[ρ_φ ρ_ψ] = |⟨φ | ψ⟩|²`, squared infidelity `d_b²`, Fubini–Study distance
  `d_FS`, trigonometric relations, and bridge to `TauCeti.ComplexProjectiveSpace.fubiniStudyDist`.

## Source correspondence

- `main.tex`: Subsection `subsec:pure_state_fidelity_geometry`
  (L548-589) and Subsection `subsec:haar_covariance` (L634-654).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

/-! ### 1. Unitary covariance and Haar prior on pure states -/

section HaarPrior

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Action of the unitary group `U(ι)` on projective rays `ℙ ℂ (ι → ℂ)`. -/
def unitaryRaySmul (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) : ℙ ℂ (ι → ℂ) :=
  (Unitary.toUnits g : GL ι ℂ) • φ

theorem unitaryRaySmul_def (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    unitaryRaySmul g φ = (Unitary.toUnits g : GL ι ℂ) • φ := by rfl

@[simp]
theorem unitaryRaySmul_one (φ : ℙ ℂ (ι → ℂ)) : unitaryRaySmul 1 φ = φ := by
  simp [unitaryRaySmul_def]

@[simp]
theorem unitaryRaySmul_mul (g h : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    unitaryRaySmul (g * h) φ = unitaryRaySmul g (unitaryRaySmul h φ) := by
  rw [unitaryRaySmul_def, map_mul, mul_smul]
  rfl

@[simp]
theorem unitaryRaySmul_inv_self (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    unitaryRaySmul g⁻¹ (unitaryRaySmul g φ) = φ := by
  rw [← unitaryRaySmul_mul, inv_mul_cancel, unitaryRaySmul_one]

@[simp]
theorem unitaryRaySmul_self_inv (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    unitaryRaySmul g (unitaryRaySmul g⁻¹ φ) = φ := by
  rw [← unitaryRaySmul_mul, mul_inv_cancel, unitaryRaySmul_one]

theorem pureState_unitaryRaySmul (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    pureState (unitaryRaySmul g φ) =
      (g : Matrix ι ι ℂ) * pureState φ * (g : Matrix ι ι ℂ)ᴴ := by
  rw [pureState_def, unitaryRaySmul_def, Projectivization.hermitianProjector_unitary_smul,
    ← pureState_def, Matrix.star_eq_conjTranspose]

theorem nCopyPureState_unitaryRaySmul (n : ℕ) (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    nCopyPureState n (unitaryRaySmul g φ) =
      Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) * nCopyPureState n φ *
        (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ := by
  simp only [nCopyPureState_def, pureState_unitaryRaySmul, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul]

theorem continuous_unitaryRaySmul :
    Continuous (fun p : Matrix.unitaryGroup ι ℂ × ℙ ℂ (ι → ℂ) ↦ unitaryRaySmul p.1 p.2) := by
  rw [isClosedEmbedding_pureState.continuous_iff]
  have heq : pureState ∘ (fun p : Matrix.unitaryGroup ι ℂ × ℙ ℂ (ι → ℂ) ↦ unitaryRaySmul p.1 p.2) =
      fun p ↦ (p.1 : Matrix ι ι ℂ) * pureState p.2 * (p.1 : Matrix ι ι ℂ)ᴴ :=
    funext fun p ↦ pureState_unitaryRaySmul p.1 p.2
  rw [heq]
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_pureState.comp continuous_snd)).mul
    (Continuous.matrix_conjTranspose (continuous_subtype_val.comp continuous_fst))

theorem measurable_unitaryRaySmul :
    Measurable (fun p : Matrix.unitaryGroup ι ℂ × ℙ ℂ (ι → ℂ) ↦ unitaryRaySmul p.1 p.2) :=
  continuous_unitaryRaySmul.measurable

theorem measurable_unitaryRaySmul_const (g : Matrix.unitaryGroup ι ℂ) :
    Measurable (unitaryRaySmul g) :=
  (continuous_unitaryRaySmul.comp (continuous_const.prodMk continuous_id)).measurable

/-- Transitivity of the unitary group action on projective rays `ℙ ℂ (ι → ℂ)`. -/
theorem exists_unitaryRaySmul_eq (φ ψ : ℙ ℂ (ι → ℂ)) :
    ∃ g : Matrix.unitaryGroup ι ℂ, unitaryRaySmul g φ = ψ := by
  have hex_eig_one : ∀ θ : ℙ ℂ (ι → ℂ),
      ∃ i : ι, (pureState_isHermitian θ).eigenvalues i = 1 ∧
        ∀ j ≠ i, (pureState_isHermitian θ).eigenvalues j = 0 := by
    intro θ
    have hH := pureState_isHermitian θ
    have hsum : ∑ j : ι, hH.eigenvalues j = 1 := by
      have htr := congrArg RCLike.re hH.trace_eq_sum_eigenvalues
      simp only [pureState_trace, RCLike.one_re, map_sum, RCLike.ofReal_re] at htr
      exact htr.symm
    obtain ⟨i, _, hi_ne⟩ : ∃ i ∈ Finset.univ, hH.eigenvalues i ≠ 0 := by
      by_contra hall
      push Not at hall
      have : (0 : ℝ) = 1 := by simpa [Finset.sum_eq_zero hall] using hsum.symm
      norm_num at this
    have hi1 : hH.eigenvalues i = 1 := (pureState_eigenvalue_zero_or_one θ i).resolve_left hi_ne
    refine ⟨i, hi1, fun j hj ↦ ?_⟩
    by_contra hj0
    have hj1 : hH.eigenvalues j = 1 := (pureState_eigenvalue_zero_or_one θ j).resolve_left hj0
    have hle : hH.eigenvalues i + hH.eigenvalues j ≤ ∑ k : ι, hH.eigenvalues k := by
      have hpair : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      simpa [Finset.sum_pair hj.symm] using
        Finset.sum_le_sum_of_subset_of_nonneg hpair
          fun k _ _ ↦ (pureState_posSemidef θ).eigenvalues_nonneg k
    linarith
  obtain ⟨iφ, hiφ, h0φ⟩ := hex_eig_one φ
  obtain ⟨iψ, hiψ, h0ψ⟩ := hex_eig_one ψ
  let Uφ := (pureState_isHermitian φ).eigenvectorUnitary
  let Uψ := (pureState_isHermitian ψ).eigenvectorUnitary
  let P : Matrix ι ι ℂ := (1 : Matrix ι ι ℂ).submatrix (Equiv.swap iφ iψ) id
  have hP_mem : P ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply,
      Matrix.one_apply, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (Equiv.swap iφ iψ a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : Equiv.swap iφ iψ a ≠ Equiv.swap iφ iψ b :=
          (Equiv.swap iφ iψ).injective.ne hab
        simp [hab, hne.symm]
    · intro x _ hx; simp [hx.symm]
    · simp
  let gP : Matrix.unitaryGroup ι ℂ := ⟨P, hP_mem⟩
  refine ⟨Uψ * gP * Uφ⁻¹, pureState_injective ?_⟩
  rw [pureState_unitaryRaySmul]
  have hstφ : pureState φ =
      (Uφ : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ (pureState_isHermitian φ).eigenvalues) *
        (Uφ : Matrix ι ι ℂ)ᴴ := by
    simpa [Uφ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      (pureState_isHermitian φ).spectral_theorem
  have hstψ : pureState ψ =
      (Uψ : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ (pureState_isHermitian ψ).eigenvalues) *
        (Uψ : Matrix ι ι ℂ)ᴴ := by
    simpa [Uψ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      (pureState_isHermitian ψ).spectral_theorem
  have hUφ_star : (Uφ : Matrix ι ι ℂ)ᴴ * (Uφ : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self Uφ
  have hdiagφ : (Uφ : Matrix ι ι ℂ)ᴴ * pureState φ * (Uφ : Matrix ι ι ℂ) =
      diagonal fun k ↦ if k = iφ then 1 else 0 := by
    have hmul : (Uφ : Matrix ι ι ℂ)ᴴ * pureState φ * (Uφ : Matrix ι ι ℂ) =
        diagonal (RCLike.ofReal ∘ (pureState_isHermitian φ).eigenvalues) := by
      conv_lhs =>
        arg 1
        arg 2
        rw [hstφ]
      calc
        (Uφ : Matrix ι ι ℂ)ᴴ * ((Uφ : Matrix ι ι ℂ) *
            diagonal (RCLike.ofReal ∘ (pureState_isHermitian φ).eigenvalues) *
            (Uφ : Matrix ι ι ℂ)ᴴ) * (Uφ : Matrix ι ι ℂ)
          = ((Uφ : Matrix ι ι ℂ)ᴴ * (Uφ : Matrix ι ι ℂ)) *
              diagonal (RCLike.ofReal ∘ (pureState_isHermitian φ).eigenvalues) *
              ((Uφ : Matrix ι ι ℂ)ᴴ * (Uφ : Matrix ι ι ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (RCLike.ofReal ∘ (pureState_isHermitian φ).eigenvalues) := by
            rw [hUφ_star, one_mul, mul_one]
    rw [hmul]
    refine congrArg diagonal (funext fun k ↦ ?_)
    by_cases hk : k = iφ
    · subst hk; simp [hiφ]
    · simp [hk, h0φ k hk]
  have hP_diag : P * (diagonal fun k : ι ↦ if k = iφ then (1 : ℂ) else 0) * Pᴴ =
      diagonal fun k ↦ if k = iψ then 1 else 0 := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply,
      Matrix.one_apply, apply_ite star, star_one, star_zero, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = iψ
      · subst ha
        rw [Finset.sum_eq_single iφ]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      · refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (by simp [ha])
        rw [Finset.sum_eq_single (Equiv.swap iφ iψ a)]
        · have hne : Equiv.swap iφ iψ a ≠ iφ := by
            intro heq
            apply ha
            simpa using congrArg (Equiv.swap iφ iψ) heq
          simp [hne]
        · intro y _ hy; simp [Ne.symm hy]
        · simp
    · refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (by simp [hab])
      by_cases hx : Equiv.swap iφ iψ b = x
      · subst hx
        rw [Finset.sum_eq_single (Equiv.swap iφ iψ b)]
        · have hne : Equiv.swap iφ iψ a ≠ Equiv.swap iφ iψ b :=
            (Equiv.swap iφ iψ).injective.ne hab
          simp [hne]
        · intro y _ hy; simp [hy]
        · simp
      · simp [hx]
  have hspecψ : pureState ψ =
      (Uψ : Matrix ι ι ℂ) * (diagonal fun k ↦ if k = iψ then 1 else 0) *
        (Uψ : Matrix ι ι ℂ)ᴴ := by
    rw [hstψ]
    have hd : diagonal (RCLike.ofReal ∘ (pureState_isHermitian ψ).eigenvalues : ι → ℂ) =
        diagonal fun k ↦ if k = iψ then (1 : ℂ) else 0 := by
      refine congrArg diagonal (funext fun k ↦ ?_)
      by_cases hk : k = iψ
      · subst hk; simp [hiψ]
      · simp [hk, h0ψ k hk]
    rw [hd]
  have hcoe : ((Uψ * gP * Uφ⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
      (Uψ : Matrix ι ι ℂ) * P * (Uφ : Matrix ι ι ℂ)ᴴ := by rfl
  rw [hcoe]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  have hassoc :
      (Uψ : Matrix ι ι ℂ) * P * (Uφ : Matrix ι ι ℂ)ᴴ * pureState φ *
        ((Uφ : Matrix ι ι ℂ) * (Pᴴ * (Uψ : Matrix ι ι ℂ)ᴴ)) =
      (Uψ : Matrix ι ι ℂ) * (P * ((Uφ : Matrix ι ι ℂ)ᴴ * pureState φ * (Uφ : Matrix ι ι ℂ)) *
        Pᴴ) * (Uψ : Matrix ι ι ℂ)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hdiagφ, hP_diag, ← hspecψ]

/-- Unitary conjugation invariance of `Matrix.relativeEntropy`. -/
theorem relativeEntropy_unitary_conj (g : Matrix.unitaryGroup ι ℂ) (ρ σ : Matrix ι ι ℂ) :
    Matrix.relativeEntropy ((g : Matrix ι ι ℂ) * ρ * (g : Matrix ι ι ℂ)ᴴ)
      ((g : Matrix ι ι ℂ) * σ * (g : Matrix ι ι ℂ)ᴴ) =
    Matrix.relativeEntropy ρ σ := by
  let U : Matrix ι ι ℂ := g
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self g
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self g
  have hker_iff : LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    constructor
    · intro hle v hv
      rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      have hv' : U *ᵥ v ∈ LinearMap.ker (U * σ * Uᴴ).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU_star,
          mul_one, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have hρv' := LinearMap.mem_ker.mp (hle hv')
      rw [mulVecLin_apply] at hρv'
      calc
        ρ *ᵥ v = (Uᴴ * (U * ρ * Uᴴ) * U) *ᵥ v := by
          have : Uᴴ * (U * ρ * Uᴴ) * U = ρ := by
            calc
              Uᴴ * (U * ρ * Uᴴ) * U = (Uᴴ * U) * ρ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
              _ = ρ := by rw [hU_star, one_mul, mul_one]
          rw [this]
        _ = Uᴴ *ᵥ ((U * ρ * Uᴴ) *ᵥ (U *ᵥ v)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hρv', Matrix.mulVec_zero]
    · intro hle w hw
      rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
      have hw' : Uᴴ *ᵥ w ∈ LinearMap.ker σ.mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        calc
          σ *ᵥ (Uᴴ *ᵥ w) = (Uᴴ * (U * σ * Uᴴ)) *ᵥ w := by
            have : Uᴴ * (U * σ * Uᴴ) = σ * Uᴴ := by
              calc
                Uᴴ * (U * σ * Uᴴ) = (Uᴴ * U) * σ * Uᴴ := by simp only [Matrix.mul_assoc]
                _ = σ * Uᴴ := by rw [hU_star, one_mul]
            rw [this, ← Matrix.mulVec_mulVec]
          _ = Uᴴ *ᵥ ((U * σ * Uᴴ) *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hw, Matrix.mulVec_zero]
      have hρw := LinearMap.mem_ker.mp (hle hw')
      rw [mulVecLin_apply] at hρw
      calc
        (U * ρ * Uᴴ) *ᵥ w = U *ᵥ (ρ *ᵥ (Uᴴ *ᵥ w)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hρw, Matrix.mulVec_zero]
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerU : LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin :=
      hker_iff.mpr hker
    rw [Matrix.relativeEntropy_of_ker_le hkerU, Matrix.relativeEntropy_of_ker_le hker]
    congr 2
    have hcfc_conj : ∀ A : Matrix ι ι ℂ, cfc Real.log (U * A * Uᴴ) = U * cfc Real.log A * Uᴴ := by
      intro A
      by_cases hA : A.IsHermitian
      · have hUA : (U * A * Uᴴ).IsHermitian := by
          rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
            conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
        have hint : (U * A * Uᴴ) * U = U * A := by
          rw [Matrix.mul_assoc, hU_star, mul_one]
        have hcfc_int := hUA.cfc_mul_eq_mul_cfc hA hint Real.log
        calc
          cfc Real.log (U * A * Uᴴ) = cfc Real.log (U * A * Uᴴ) * (U * Uᴴ) := by
            rw [hU_mul, mul_one]
          _ = (cfc Real.log (U * A * Uᴴ) * U) * Uᴴ := by
            rw [← Matrix.mul_assoc (cfc Real.log (U * A * Uᴴ)) U Uᴴ]
          _ = U * cfc Real.log A * Uᴴ := by rw [hcfc_int]
      · have hUA : ¬(U * A * Uᴴ).IsHermitian := by
          intro hUA
          apply hA
          have hrecover : Uᴴ * (U * A * Uᴴ) * U = A := by
            calc
              Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
              _ = A := by rw [hU_star, one_mul, mul_one]
          rw [← hrecover, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, hUA.eq,
            conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
        have hA' : ¬IsSelfAdjoint A := by rwa [← Matrix.isHermitian_iff_isSelfAdjoint]
        have hUA' : ¬IsSelfAdjoint (U * A * Uᴴ) := by rwa [← Matrix.isHermitian_iff_isSelfAdjoint]
        rw [cfc_apply_of_not_predicate A hA', cfc_apply_of_not_predicate _ hUA', mul_zero,
          zero_mul]
    rw [hcfc_conj ρ, hcfc_conj σ]
    have hsub : U * cfc Real.log ρ * Uᴴ - U * cfc Real.log σ * Uᴴ =
        U * (cfc Real.log ρ - cfc Real.log σ) * Uᴴ := by
      rw [mul_sub, sub_mul]
    rw [hsub]
    calc
      (U * ρ * Uᴴ * (U * (cfc Real.log ρ - cfc Real.log σ) * Uᴴ)).trace
        = (U * (ρ * (Uᴴ * U) * (cfc Real.log ρ - cfc Real.log σ)) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Uᴴ).trace := by
          rw [hU_star, mul_one]
      _ = (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace :=
          Matrix.trace_conj_of_conjTranspose_mul_self hU_star _
  · rw [Matrix.relativeEntropy_of_not_ker_le (mt hker_iff.mp hker),
      Matrix.relativeEntropy_of_not_ker_le hker]

/-- Unitary action on single-copy density states `DensityState ι`. -/
def unitaryDensitySmul (g : Matrix.unitaryGroup ι ℂ) (σ : DensityState ι) : DensityState ι :=
  ⟨(g : Matrix ι ι ℂ) * (σ : Matrix ι ι ℂ) * (g : Matrix ι ι ℂ)ᴴ,
    σ.2.conj_of_conjTranspose_mul_self (Unitary.coe_star_mul_self g)⟩

theorem unitaryDensitySmul_def (g : Matrix.unitaryGroup ι ℂ) (σ : DensityState ι) :
    unitaryDensitySmul g σ =
      ⟨(g : Matrix ι ι ℂ) * (σ : Matrix ι ι ℂ) * (g : Matrix ι ι ℂ)ᴴ,
        σ.2.conj_of_conjTranspose_mul_self (Unitary.coe_star_mul_self g)⟩ := by rfl

@[simp]
theorem coe_unitaryDensitySmul (g : Matrix.unitaryGroup ι ℂ) (σ : DensityState ι) :
    (unitaryDensitySmul g σ : Matrix ι ι ℂ) =
      (g : Matrix ι ι ℂ) * (σ : Matrix ι ι ℂ) * (g : Matrix ι ι ℂ)ᴴ := by rfl

@[simp]
theorem unitaryDensitySmul_one (σ : DensityState ι) : unitaryDensitySmul 1 σ = σ := by
  ext1; simp

@[simp]
theorem unitaryDensitySmul_mul (g h : Matrix.unitaryGroup ι ℂ) (σ : DensityState ι) :
    unitaryDensitySmul (g * h) σ = unitaryDensitySmul g (unitaryDensitySmul h σ) := by
  ext1; simp [Matrix.mul_assoc]

@[simp]
theorem unitaryDensitySmul_inv_self (g : Matrix.unitaryGroup ι ℂ) (σ : DensityState ι) :
    unitaryDensitySmul g⁻¹ (unitaryDensitySmul g σ) = σ := by
  rw [← unitaryDensitySmul_mul, inv_mul_cancel, unitaryDensitySmul_one]

@[simp]
theorem unitaryDensitySmul_self_inv (g : Matrix.unitaryGroup ι ℂ) (σ : DensityState ι) :
    unitaryDensitySmul g (unitaryDensitySmul g⁻¹ σ) = σ := by
  rw [← unitaryDensitySmul_mul, mul_inv_cancel, unitaryDensitySmul_one]

theorem continuous_unitaryDensitySmul :
    Continuous (fun p : Matrix.unitaryGroup ι ℂ × DensityState ι ↦
      unitaryDensitySmul p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).mul
    (Continuous.matrix_conjTranspose (continuous_subtype_val.comp continuous_fst))

theorem measurable_unitaryDensitySmul :
    Measurable (fun p : Matrix.unitaryGroup ι ℂ × DensityState ι ↦
      unitaryDensitySmul p.1 p.2) :=
  continuous_unitaryDensitySmul.measurable

theorem measurable_unitaryDensitySmul_const (g : Matrix.unitaryGroup ι ℂ) :
    Measurable (unitaryDensitySmul g) :=
  (continuous_unitaryDensitySmul.comp (continuous_const.prodMk continuous_id)).measurable

theorem reLoss_unitaryRaySmul (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ))
    (σ : DensityState ι) :
    reLoss (unitaryRaySmul g φ) (unitaryDensitySmul g σ) = reLoss φ σ := by
  simp only [reLoss_def, matrixReLoss_def, pureState_unitaryRaySmul, coe_unitaryDensitySmul,
    relativeEntropy_unitary_conj]

/-- Normalized `U(ι)`-invariant Haar prior probability measure `ν` on `ℙ ℂ (ι → ℂ)`. -/
def haarPureStateMeasure [Nonempty ι] : Measure (ℙ ℂ (ι → ℂ)) :=
  (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)).map
    (fun g ↦ unitaryRaySmul g (Classical.arbitrary (ℙ ℂ (ι → ℂ))))

theorem haarPureStateMeasure_def [Nonempty ι] :
    haarPureStateMeasure (ι := ι) =
      (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)).map
        (fun g ↦ unitaryRaySmul g (Classical.arbitrary (ℙ ℂ (ι → ℂ)))) := by rfl

/-- The Haar prior `ν` is realized by pushing forward normalized Haar measure on `U(ι)` through
the orbit map of *any* reference ray `φ₀`. -/
theorem haarPureStateMeasure_eq_map [Nonempty ι] (φ₀ : ℙ ℂ (ι → ℂ)) :
    haarPureStateMeasure (ι := ι) =
      (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)).map (fun g ↦ unitaryRaySmul g φ₀) := by
  rw [haarPureStateMeasure_def]
  obtain ⟨h, rfl⟩ := exists_unitaryRaySmul_eq (Classical.arbitrary (ℙ ℂ (ι → ℂ))) φ₀
  have hmeas_orb : ∀ θ : ℙ ℂ (ι → ℂ),
      Measurable (fun g : Matrix.unitaryGroup ι ℂ ↦ unitaryRaySmul g θ) :=
    fun θ ↦ (continuous_unitaryRaySmul.comp (continuous_id.prodMk continuous_const)).measurable
  have hcomp : (fun g : Matrix.unitaryGroup ι ℂ ↦ unitaryRaySmul g (unitaryRaySmul h
      (Classical.arbitrary (ℙ ℂ (ι → ℂ))))) =
      (fun g ↦ unitaryRaySmul g (Classical.arbitrary (ℙ ℂ (ι → ℂ)))) ∘ (· * h) := by
    ext g; simp
  rw [hcomp, ← Measure.map_map (hmeas_orb _) (measurable_mul_const h), map_mul_right_eq_self]

scoped instance isProbabilityMeasure_haarPureStateMeasure [Nonempty ι] :
    IsProbabilityMeasure (haarPureStateMeasure (ι := ι)) := by
  rw [haarPureStateMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_unitaryRaySmul.comp
      (continuous_id.prodMk continuous_const)).measurable.aemeasurable).mpr inferInstance

/-- Left invariance of `haarPureStateMeasure` under `unitaryRaySmul`. -/
theorem map_unitaryRaySmul_haarPureStateMeasure [Nonempty ι] (g : Matrix.unitaryGroup ι ℂ) :
    (haarPureStateMeasure (ι := ι)).map (unitaryRaySmul g) = haarPureStateMeasure (ι := ι) := by
  let φ₀ : ℙ ℂ (ι → ℂ) := Classical.arbitrary _
  let orb : Matrix.unitaryGroup ι ℂ → ℙ ℂ (ι → ℂ) := fun u ↦ unitaryRaySmul u φ₀
  have horb : Measurable orb :=
    (continuous_unitaryRaySmul.comp (continuous_id.prodMk continuous_const)).measurable
  change (haarPureStateMeasure (ι := ι)).map (unitaryRaySmul g) = haarPureStateMeasure (ι := ι)
  rw [haarPureStateMeasure_eq_map φ₀]
  change ((TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)).map orb).map (unitaryRaySmul g) =
    (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)).map orb
  rw [Measure.map_map (measurable_unitaryRaySmul_const g) horb]
  have hcomp : unitaryRaySmul g ∘ orb = orb ∘ (g * ·) := by
    ext u; simp [orb]
  rw [hcomp, ← Measure.map_map horb (measurable_const_mul g), map_mul_left_eq_self]

end HaarPrior

/-! ### 2. Pure-state fidelity, squared infidelity, and Fubini–Study geometry (Subsection 2.4) -/

section PureStateGeometry

variable {ι : Type*} [Fintype ι]

/-- Trace of a rank-one pure state against an arbitrary matrix `A`. -/
theorem trace_pureState_mk_mul (x : ι → ℂ) (hx : x ≠ 0) (A : Matrix ι ι ℂ) :
    (pureState (Projectivization.mk ℂ x hx) * A).trace =
      (star x ⬝ᵥ A *ᵥ x) / (star x ⬝ᵥ x) := by
  rw [pureState_mk]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    TauCeti.rankOneHermitianProjector_apply, div_eq_mul_inv, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply]
  ring

/-- Pure-state fidelity `f(φ, ψ) = Tr[ρ_φ ρ_ψ]` (`main.tex` eq. `eq:pure_state_fidelity_definition`,
L553). -/
def pureFidelity (φ ψ : ℙ ℂ (ι → ℂ)) : ℝ :=
  RCLike.re (pureState φ * pureState ψ).trace

theorem pureFidelity_def (φ ψ : ℙ ℂ (ι → ℂ)) :
    pureFidelity φ ψ = RCLike.re (pureState φ * pureState ψ).trace := by rfl

@[simp]
theorem pureFidelity_self (φ : ℙ ℂ (ι → ℂ)) : pureFidelity φ φ = 1 := by
  simp [pureFidelity_def, pureState_mul_self, pureState_trace]

theorem pureFidelity_comm (φ ψ : ℙ ℂ (ι → ℂ)) : pureFidelity φ ψ = pureFidelity ψ φ := by
  rw [pureFidelity_def, pureFidelity_def, Matrix.trace_mul_comm]

theorem pureFidelity_nonneg (φ ψ : ℙ ℂ (ι → ℂ)) : 0 ≤ pureFidelity φ ψ :=
  re_trace_mul_posSemidef_nonneg (pureState_posSemidef φ) (pureState_posSemidef ψ)

theorem pureFidelity_le_one (φ ψ : ℙ ℂ (ι → ℂ)) : pureFidelity φ ψ ≤ 1 := by
  classical
  let Q : Matrix ι ι ℂ := 1 - pureState ψ
  have hQ_herm : Qᴴ = Q := by
    simp [Q, (pureState_isHermitian ψ).eq]
  have hQ_idem : Q * Q = Q := by
    simp [Q, mul_sub, sub_mul, pureState_mul_self]
  have hQ_psd : Q.PosSemidef := by
    have : Qᴴ * Q = Q := by rw [hQ_herm, hQ_idem]
    rw [← this]
    exact Matrix.posSemidef_conjTranspose_mul_self Q
  have hnn := re_trace_mul_posSemidef_nonneg (pureState_posSemidef φ) hQ_psd
  have htr : RCLike.re (pureState φ * Q).trace = 1 - pureFidelity φ ψ := by
    simp [Q, mul_sub, Matrix.trace_sub, pureFidelity_def, pureState_trace]
  linarith

theorem continuous_pureFidelity :
    Continuous (fun p : ℙ ℂ (ι → ℂ) × ℙ ℂ (ι → ℂ) ↦ pureFidelity p.1 p.2) := by
  have heq : (fun p : ℙ ℂ (ι → ℂ) × ℙ ℂ (ι → ℂ) ↦ pureFidelity p.1 p.2) =
      fun p ↦ RCLike.re (pureState p.1 * pureState p.2).trace :=
    funext fun p ↦ pureFidelity_def p.1 p.2
  rw [heq]
  exact Complex.continuous_re.comp (Continuous.matrix_trace
    ((continuous_pureState.comp continuous_fst).mul (continuous_pureState.comp continuous_snd)))

theorem measurable_pureFidelity :
    Measurable (fun p : ℙ ℂ (ι → ℂ) × ℙ ℂ (ι → ℂ) ↦ pureFidelity p.1 p.2) :=
  continuous_pureFidelity.measurable

theorem pureFidelity_unitaryRaySmul [DecidableEq ι] (g : Matrix.unitaryGroup ι ℂ)
    (φ ψ : ℙ ℂ (ι → ℂ)) :
    pureFidelity (unitaryRaySmul g φ) (unitaryRaySmul g ψ) = pureFidelity φ ψ := by
  let U : Matrix ι ι ℂ := g
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self g
  rw [pureFidelity_def, pureFidelity_def, pureState_unitaryRaySmul, pureState_unitaryRaySmul]
  congr 1
  calc
    (U * pureState φ * Uᴴ * (U * pureState ψ * Uᴴ)).trace
      = (U * (pureState φ * (Uᴴ * U) * pureState ψ) * Uᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (U * (pureState φ * pureState ψ) * Uᴴ).trace := by
        rw [hU_star, mul_one]
    _ = (pureState φ * pureState ψ).trace :=
        Matrix.trace_conj_of_conjTranspose_mul_self hU_star _

/-- Inner-product formula `f([u], [v]) = ‖⟪u, v⟫_ℂ‖² / (‖u‖² ‖v‖²)` on `EuclideanSpace ℂ ι`
(`main.tex` eq. `eq:pure_state_fidelity_definition`, L553). -/
theorem pureFidelity_mk_euclidean (u v : EuclideanSpace ℂ ι) (hu : (u : ι → ℂ) ≠ 0)
    (hv : (v : ι → ℂ) ≠ 0) :
    pureFidelity (Projectivization.mk ℂ (u : ι → ℂ) hu)
      (Projectivization.mk ℂ (v : ι → ℂ) hv) =
      ‖⟪u, v⟫_ℂ‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  have hdot_inner : ∀ a b : EuclideanSpace ℂ ι, star (a : ι → ℂ) ⬝ᵥ (b : ι → ℂ) = ⟪a, b⟫_ℂ := by
    intro a b
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hdot_norm : ∀ a : EuclideanSpace ℂ ι,
      star (a : ι → ℂ) ⬝ᵥ (a : ι → ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [hdot_inner, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [pureFidelity_def, trace_pureState_mk_mul, pureState_mk,
    TauCeti.rankOneHermitianProjector_mulVec, dotProduct_smul, smul_eq_mul,
    hdot_inner u v, hdot_inner v u, hdot_norm u, hdot_norm v]
  have hconj : ⟪v, u⟫_ℂ * ⟪u, v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm u v]
    simpa [Complex.normSq_eq_norm_sq, mul_comm] using Complex.mul_conj ⟪u, v⟫_ℂ
  have hdiv : ((⟪v, u⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) * ⟪u, v⟫_ℂ) / ((‖u‖ ^ 2 : ℝ) : ℂ) =
      (((‖⟪u, v⟫_ℂ‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) : ℝ) : ℂ)) := by
    calc
      ((⟪v, u⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) * ⟪u, v⟫_ℂ) / ((‖u‖ ^ 2 : ℝ) : ℂ)
        = (⟪v, u⟫_ℂ * ⟪u, v⟫_ℂ) / (((‖u‖ ^ 2 : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by ring
      _ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / (((‖u‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ)) := by
        rw [hconj]; push_cast; rfl
      _ = (((‖⟪u, v⟫_ℂ‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hdiv]
  rfl

/-- Unit-vector inner-product formula `f([u], [v]) = ‖⟪u, v⟫_ℂ‖²` (`main.tex` L556). -/
theorem pureFidelity_mk_unit (u v : EuclideanSpace ℂ ι) (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1)
    (hu : (u : ι → ℂ) ≠ 0) (hv : (v : ι → ℂ) ≠ 0) :
    pureFidelity (Projectivization.mk ℂ (u : ι → ℂ) hu)
      (Projectivization.mk ℂ (v : ι → ℂ) hv) = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  rw [pureFidelity_mk_euclidean, hu1, hv1]
  ring

/-- Squared pure-state Bures infidelity `d_b²(ρ_φ, ρ_ψ) = 1 - f(φ, ψ)`
(`main.tex` eq. `eq:db_squared_pure_state_infidelity`, L562). -/
def buresInfidelitySq (φ ψ : ℙ ℂ (ι → ℂ)) : ℝ :=
  1 - pureFidelity φ ψ

theorem buresInfidelitySq_def (φ ψ : ℙ ℂ (ι → ℂ)) :
    buresInfidelitySq φ ψ = 1 - pureFidelity φ ψ := by rfl

@[simp]
theorem buresInfidelitySq_self (φ : ℙ ℂ (ι → ℂ)) : buresInfidelitySq φ φ = 0 := by
  simp [buresInfidelitySq_def]

theorem buresInfidelitySq_nonneg (φ ψ : ℙ ℂ (ι → ℂ)) :
    0 ≤ buresInfidelitySq φ ψ := by
  rw [buresInfidelitySq_def]
  linarith [pureFidelity_le_one φ ψ]

/-- Fubini–Study distance `d_FS([φ], [ψ]) = arccos √f(φ, ψ) = arccos |⟨φ | ψ⟩|` on `ℙ ℂ (ι → ℂ)`
(`main.tex` eq. `eq:FS_distance_definition_global`, L571). -/
def fubiniStudyDist (φ ψ : ℙ ℂ (ι → ℂ)) : ℝ :=
  Real.arccos (Real.sqrt (pureFidelity φ ψ))

theorem fubiniStudyDist_def (φ ψ : ℙ ℂ (ι → ℂ)) :
    fubiniStudyDist φ ψ = Real.arccos (Real.sqrt (pureFidelity φ ψ)) := by rfl

theorem fubiniStudyDist_mk_unit (u v : EuclideanSpace ℂ ι) (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1)
    (hu : (u : ι → ℂ) ≠ 0) (hv : (v : ι → ℂ) ≠ 0) :
    fubiniStudyDist (Projectivization.mk ℂ (u : ι → ℂ) hu)
      (Projectivization.mk ℂ (v : ι → ℂ) hv) = Real.arccos ‖⟪u, v⟫_ℂ‖ := by
  rw [fubiniStudyDist_def, pureFidelity_mk_unit u v hu1 hv1 hu hv,
    Real.sqrt_sq (norm_nonneg _)]

/-- Trigonometric relation `f(φ, ψ) = cos² d_FS(φ, ψ)`
(`main.tex` eq. `eq:infidelity_FS_relation_global`, L578). -/
theorem pureFidelity_eq_cos_sq_fubiniStudyDist (φ ψ : ℙ ℂ (ι → ℂ)) :
    pureFidelity φ ψ = Real.cos (fubiniStudyDist φ ψ) ^ 2 := by
  have h0 : 0 ≤ pureFidelity φ ψ := pureFidelity_nonneg φ ψ
  have h1 : pureFidelity φ ψ ≤ 1 := pureFidelity_le_one φ ψ
  have hsqrt_le : Real.sqrt (pureFidelity φ ψ) ≤ 1 := Real.sqrt_le_one.mpr h1
  have hsqrt_ge : -1 ≤ Real.sqrt (pureFidelity φ ψ) := by
    linarith [Real.sqrt_nonneg (pureFidelity φ ψ)]
  rw [fubiniStudyDist_def, Real.cos_arccos hsqrt_ge hsqrt_le, Real.sq_sqrt h0]

/-- Trigonometric relation `d_b²(ρ_φ, ρ_ψ) = sin² d_FS(φ, ψ)`
(`main.tex` eq. `eq:infidelity_FS_relation_global`, L582). -/
theorem buresInfidelitySq_eq_sin_sq_fubiniStudyDist (φ ψ : ℙ ℂ (ι → ℂ)) :
    buresInfidelitySq φ ψ = Real.sin (fubiniStudyDist φ ψ) ^ 2 := by
  rw [buresInfidelitySq_def, pureFidelity_eq_cos_sq_fubiniStudyDist]
  linarith [Real.sin_sq_add_cos_sq (fubiniStudyDist φ ψ)]

private lemma sphere_coe_ne_zero (d : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) :
    ((v : EuclideanSpace ℂ (Fin (d + 1))) : Fin (d + 1) → ℂ) ≠ 0 := by
  intro h0
  have hv : (v : EuclideanSpace ℂ (Fin (d + 1))) = 0 := by ext i; exact congrFun h0 i
  have hnorm : ‖(v : EuclideanSpace ℂ (Fin (d + 1)))‖ = 1 := by simp
  simp [hv] at hnorm

/-- Canonical map from `TauCeti.ComplexProjectiveSpace d` into `ℙ ℂ (Fin (d + 1) → ℂ)`. -/
def ofComplexProjectiveSpace (d : ℕ) :
    TauCeti.ComplexProjectiveSpace d → ℙ ℂ (Fin (d + 1) → ℂ) :=
  TauCeti.ComplexProjectiveSpace.lift d
    (fun v ↦ Projectivization.mk ℂ ((v : EuclideanSpace ℂ (Fin (d + 1))) : Fin (d + 1) → ℂ)
      (sphere_coe_ne_zero d v))
    (fun c v ↦ by
      have hc_norm : ‖(c : ℂ)‖ = 1 := by simp
      have hc_ne : (c : ℂ) ≠ 0 := by
        intro hc0
        simp [hc0] at hc_norm
      have hcv : (((c • v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) :
            EuclideanSpace ℂ (Fin (d + 1))) : Fin (d + 1) → ℂ) =
          (c : ℂ) • ((v : EuclideanSpace ℂ (Fin (d + 1))) : Fin (d + 1) → ℂ) := by
        ext i; rfl
      apply pureState_injective
      rw [pureState_mk, pureState_mk, hcv, TauCeti.rankOneHermitianProjector_smul hc_ne])

private lemma ofComplexProjectiveSpace_mk (d : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) :
    ofComplexProjectiveSpace d (TauCeti.ComplexProjectiveSpace.mk d v) =
      Projectivization.mk ℂ ((v : EuclideanSpace ℂ (Fin (d + 1))) : Fin (d + 1) → ℂ)
        (sphere_coe_ne_zero d v) :=
  TauCeti.ComplexProjectiveSpace.lift_mk d _ _ v

/-- Exact compatibility of `fubiniStudyDist` with `TauCeti.ComplexProjectiveSpace.fubiniStudyDist`.
-/
theorem fubiniStudyDist_ofComplexProjectiveSpace (d : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace d) :
    fubiniStudyDist (ofComplexProjectiveSpace d p) (ofComplexProjectiveSpace d q) =
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w =>
  have hv1 : ‖(v : EuclideanSpace ℂ (Fin (d + 1)))‖ = 1 := by simp
  have hw1 : ‖(w : EuclideanSpace ℂ (Fin (d + 1)))‖ = 1 := by simp
  rw [ofComplexProjectiveSpace_mk, ofComplexProjectiveSpace_mk,
    fubiniStudyDist_mk_unit (v : EuclideanSpace ℂ (Fin (d + 1)))
      (w : EuclideanSpace ℂ (Fin (d + 1))) hv1 hw1,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def,
    TauCeti.ComplexProjectiveSpace.innerNorm_mk]

end PureStateGeometry

end Papers.arxiv_2609_10072
