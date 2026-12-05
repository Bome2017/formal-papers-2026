/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.Defs

import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Three-Dimensional Spinorial Trial Function and Aubin--Talenti Disproof

This module develops the Clifford-algebraic norm and distributional Dirac integration-by-parts
bridges, and formalizes Section 3 of `arXiv:2610.15787` (`Frank_Loss_conjectures17.tex`):
the constant-direction spinorial reduction in `ℝ^3`, the explicit Aubin--Talenti radial
competitor `u(x) = (1 + |x|^3)^{-1}`, exact `L^3` and `L^{3/2}` norm evaluations, and the
strict upper bound `C_s ≤ (18π)^{1/3} < C_s^{LY}` disproving optimality of `ψ_{LY}`.

## Main declarations

* `Papers.«arxiv-2610.15787».pauliGamma3`: standard Hermitian Pauli Clifford triple on `ℝ^3`.
* `Papers.«arxiv-2610.15787».norm_cliffordVec`: `‖(γ · v) η‖ = ‖v‖ * ‖η‖` for Hermitian Clifford
  generators.
* `Papers.«arxiv-2610.15787».hasWeakCliffordDirac_const_dir`,
  `Papers.«arxiv-2610.15787».hasWeakCliffordDirac_of_hasFDerivAt`: weak Dirac derivative bridges
  for constant-direction spinors and globally differentiable spinors.
* `Papers.«arxiv-2610.15787».spinor_const_dir_3D`: 3D constant-direction spinorial reduction.
* `Papers.«arxiv-2610.15787».talentiScalar3D`: scalar Aubin--Talenti trial function
  `u(x) = (1 + |x|^3)^{-1}` with exact `L^3` and `L^{3/2}` norms and `C_s ≤ (18π)^{1/3} < C_s^{LY}`.

## Source correspondence

* `Frank_Loss_conjectures17.tex`:
  - Section 1 (`\label{eq:main-Cs}` spinorial part)
  - Section 3 (`\label{eq:Talenti}` and unlabelled lemma/computations, lines 555--617)
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Module ProbabilityTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### 1. Hermitian Clifford identities and weak Dirac derivative bridges -/

section CliffordAndWeakDirac

private lemma norm_sq_euclideanSpace {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, x j ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private def cliffordMatrix {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin d, (x j : ℂ) • γ j

private lemma isHermitian_cliffordMatrix {d N : ℕ}
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ)
    (x : EuclideanSpace ℝ (Fin d)) : (cliffordMatrix γ x).IsHermitian := by
  have h1 := (isHermitianClifford_def γ ▸ hγ).1
  change (∑ j : Fin d, (x j : ℂ) • γ j)ᴴ = ∑ j : Fin d, (x j : ℂ) • γ j
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (h1 j).eq]

private lemma cliffordMatrix_mul_self {d N : ℕ}
    {γ : Fin d → Matrix (Fin N) (Fin N) ℂ} (hγ : IsHermitianClifford γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cliffordMatrix γ x * cliffordMatrix γ x =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have h2 := (isHermitianClifford_def γ ▸ hγ).2
  refine smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) ?_
  dsimp only
  rw [two_smul, cliffordMatrix]
  have hexp : (∑ j : Fin d, (x j : ℂ) • γ j) * (∑ k : Fin d, (x k : ℂ) • γ k) +
      (∑ k : Fin d, (x k : ℂ) • γ k) * (∑ j : Fin d, (x j : ℂ) • γ j) =
      ∑ j : Fin d, ∑ k : Fin d, ((x j : ℂ) * (x k : ℂ)) • (γ j * γ k + γ k * γ j) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (x k : ℂ)]
  have hdiag (j : Fin d) : ∑ k : Fin d, ((x j : ℂ) * (x k : ℂ)) • (γ j * γ k + γ k * γ j) =
      (2 : ℂ) • (((x j ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [h2 j k, hkj.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), h2 j j]
    simp [sq, smul_smul, mul_comm (2 : ℂ)]
  rw [hexp]; simp_rw [hdiag, ← Finset.smul_sum, ← Finset.sum_smul]
  congr 2; rw [← norm_sq_euclideanSpace x]; push_cast; rfl

private lemma inner_euclideanSpace_eq_dotProduct {N : ℕ}
    (v w : EuclideanSpace ℂ (Fin N)) :
    ⟪v, w⟫_ℂ = star v.ofLp ⬝ᵥ w.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Norm identity `‖cliffordVec γ x η‖ = ‖x‖ * ‖η‖` for Hermitian Clifford generators `γ`. -/
theorem norm_cliffordVec {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℂ}
    (hγ : IsHermitianClifford γ) (x : EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℂ (Fin N)) :
    ‖cliffordVec γ x η‖ = ‖x‖ * ‖η‖ := by
  have hinner : ⟪cliffordVec γ x η, cliffordVec γ x η⟫_ℂ =
      ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪η, η⟫_ℂ := by
    rw [inner_euclideanSpace_eq_dotProduct, cliffordVec_apply]
    change star (cliffordMatrix γ x *ᵥ η.ofLp) ⬝ᵥ (cliffordMatrix γ x *ᵥ η.ofLp) = _
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      (isHermitian_cliffordMatrix hγ x).eq, cliffordMatrix_mul_self hγ x,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← inner_euclideanSpace_eq_dotProduct]
  have hre : ‖cliffordVec γ x η‖ ^ 2 = ‖x‖ ^ 2 * ‖η‖ ^ 2 := by
    have hr := congrArg Complex.re hinner
    rw [Complex.re_ofReal_mul] at hr
    simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq] using hr
  have hsq : ‖cliffordVec γ x η‖ ^ 2 = (‖x‖ * ‖η‖) ^ 2 := by
    rw [hre, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Hermiticity symmetry `⟪cliffordVec γ x φ₀, φ₁⟫_ℂ = ⟪φ₀, cliffordVec γ x φ₁⟫_ℂ`
for Hermitian Clifford generators `γ`. -/
theorem inner_cliffordVec_left {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℂ}
    (hγ : IsHermitianClifford γ) (x : EuclideanSpace ℝ (Fin d))
    (φ₀ φ₁ : EuclideanSpace ℂ (Fin N)) :
    ⟪cliffordVec γ x φ₀, φ₁⟫_ℂ = ⟪φ₀, cliffordVec γ x φ₁⟫_ℂ := by
  rw [inner_euclideanSpace_eq_dotProduct, inner_euclideanSpace_eq_dotProduct,
    cliffordVec_apply, cliffordVec_apply]
  change star (cliffordMatrix γ x *ᵥ φ₀.ofLp) ⬝ᵥ φ₁.ofLp =
    star φ₀.ofLp ⬝ᵥ (cliffordMatrix γ x *ᵥ φ₁.ofLp)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, (isHermitian_cliffordMatrix hγ x).eq]

private def cliffordMulCLM {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ) (j : Fin d) :
    EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
  ({ toFun := fun w ↦ WithLp.toLp 2 (γ j *ᵥ w.ofLp)
     map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
     map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] } :
    EuclideanSpace ℂ (Fin N) →ₗ[ℝ] _).toContinuousLinearMap

private lemma cliffordMulCLM_apply {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (j : Fin d) (w : EuclideanSpace ℂ (Fin N)) :
    cliffordMulCLM γ j w = WithLp.toLp 2 (γ j *ᵥ w.ofLp) := rfl

private lemma cliffordVec_eq_sum_cliffordMulCLM {d N : ℕ}
    (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℂ (Fin N)) :
    cliffordVec γ v w = ∑ j : Fin d, (v j) • cliffordMulCLM γ j w := by
  ext i
  rw [cliffordVec_apply]
  change ((∑ j : Fin d, (v j : ℂ) • γ j) *ᵥ w.ofLp) i =
    (∑ j : Fin d, (v j) • cliffordMulCLM γ j w).ofLp i
  rw [Matrix.sum_mulVec, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mulVec]
  simp [cliffordMulCLM_apply, Complex.real_smul]

private lemma inner_single_one_right {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = v j := by
  rw [EuclideanSpace.inner_single_right]; simp

private lemma gradient_testFunction_coord {d : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) j =
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) := by
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  rw [hdiff.lineDeriv_eq_fderiv, hdiff.hasGradientAt.fderiv_apply, inner_single_one_right]

private lemma integrable_finset_sum' {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    exact ha.add (ih ht)

private lemma integral_finset_sum' {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add ha (integrable_finset_sum' t ht), ih ht]

/-- Weak Clifford--Dirac derivative for a constant-direction spinor `ψ(x) = u(x) η`
when `u` has weak gradient `g`. -/
theorem hasWeakCliffordDirac_const_dir {d N : ℕ}
    (γ : Fin d → Matrix (Fin N) (Fin N) ℂ) (η : EuclideanSpace ℂ (Fin N))
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) u
      (fun x ↦ innerSL ℝ (g x))) :
    HasWeakCliffordDirac γ (fun x ↦ (u x : ℂ) • η)
      (fun x ↦ (-Complex.I) • cliffordVec γ (g x) η) := by
  have hg_loc : LocallyIntegrable g volume :=
    locallyIntegrableOn_univ.mp hu.locallyIntegrableOn_gradient
  let L0 : ℝ →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    ({ toFun := fun t ↦ (t : ℝ) • η
       map_add' := fun a b ↦ add_smul a b η
       map_smul' := fun c a ↦ mul_smul c a η } : ℝ →ₗ[ℝ] _).toContinuousLinearMap
  let L1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    ({ toFun := fun v ↦ (-Complex.I) • cliffordVec γ v η
       map_add' := fun v w ↦ by
         simp only [cliffordVec_eq_sum_cliffordMulCLM, PiLp.add_apply, add_smul,
           Finset.sum_add_distrib, smul_add]
       map_smul' := fun c v ↦ by
         simp only [cliffordVec_eq_sum_cliffordMulCLM, PiLp.smul_apply, smul_eq_mul]
         simp_rw [mul_smul, ← Finset.smul_sum, smul_comm (-Complex.I) c]
         rfl } :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).toContinuousLinearMap
  have hψ_loc : LocallyIntegrable (fun x ↦ (u x : ℂ) • η) volume := by
    rw [← locallyIntegrableOn_univ]
    have hcomp := L0.locallyIntegrableOn_comp hu.locallyIntegrableOn
    simpa [L0, Function.comp_def, algebraMap_smul] using hcomp
  have hD_loc : LocallyIntegrable (fun x ↦ (-Complex.I) • cliffordVec γ (g x) η) volume := by
    rw [← locallyIntegrableOn_univ]
    exact L1.locallyIntegrableOn_comp hu.locallyIntegrableOn_gradient
  refine (hasWeakCliffordDirac_def γ _ _).mpr ⟨hψ_loc, hD_loc, fun φ ↦ ?_⟩
  have hL_eq : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
      ((-Complex.I) • cliffordVec γ (g x) η)) =
      fun x ↦ ∑ j : Fin d, (-Complex.I) •
        (((φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪g x, EuclideanSpace.single j 1⟫_ℝ) • cliffordMulCLM γ j η) := by
    ext1 x
    rw [cliffordVec_eq_sum_cliffordMulCLM, smul_comm, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_smul, inner_single_one_right]
  have hR_eq : (fun x ↦ cliffordVec γ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)
      ((u x : ℂ) • η)) =
      fun x ↦ ∑ j : Fin d,
        (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) * u x) •
          cliffordMulCLM γ j η := by
    ext1 x
    rw [cliffordVec_eq_sum_cliffordMulCLM]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gradient_testFunction_coord,
      show (u x : ℂ) • η = u x • η from algebraMap_smul ℂ (u x) η,
      map_smul (cliffordMulCLM γ j), smul_smul, mul_comm]
  have hiL (j : Fin d) : Integrable (fun x ↦
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪g x, EuclideanSpace.single j 1⟫_ℝ) volume := by
    have hcomp : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • g x) volume :=
      hg_loc.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    refine ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).integrable_comp hcomp).congr
      (ae_of_all _ fun x ↦ ?_)
    simp [real_inner_comm, smul_eq_mul]
  have hiR (j : Fin d) : Integrable (fun x ↦
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) * u x)
      volume := by
    simpa [smul_eq_mul] using
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        hu.locallyIntegrableOn φ (EuclideanSpace.single j 1)
  let M : Fin d → ℝ →L[ℝ] EuclideanSpace ℂ (Fin N) := fun j ↦
    ({ toFun := fun t ↦ t • cliffordMulCLM γ j η
       map_add' := fun a b ↦ add_smul a b _
       map_smul' := fun c a ↦ mul_smul c a _ } : ℝ →ₗ[ℝ] _).toContinuousLinearMap
  have hiL_vec (j : Fin d) : Integrable (fun x ↦
      (-Complex.I) • (((φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        ⟪g x, EuclideanSpace.single j 1⟫_ℝ) • cliffordMulCLM γ j η)) volume :=
    ((M j).integrable_comp (hiL j)).smul (-Complex.I)
  have hiR_vec (j : Fin d) : Integrable (fun x ↦
      (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) * u x) •
        cliffordMulCLM γ j η) volume :=
    (M j).integrable_comp (hiR j)
  rw [hL_eq, hR_eq, integral_finset_sum' _ fun j _ ↦ hiL_vec j,
    integral_finset_sum' _ fun j _ ↦ hiR_vec j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul, integral_smul_const, integral_smul_const]
  have hibp :=
    (hu.hasWeakLineDerivOn (EuclideanSpace.single j 1)).integral_lineDeriv_smul_eq_neg_integral_smul
      φ
  simp only [innerSL_apply_apply, smul_eq_mul] at hibp
  rw [hibp, neg_smul, neg_smul, smul_neg, smul_comm]

/-- Weak Clifford--Dirac derivative for a globally differentiable spinor `ψ` whose partial
derivatives are locally integrable. -/
theorem hasWeakCliffordDirac_of_hasFDerivAt {d N : ℕ}
    (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {T : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin N))}
    (hψ_loc : LocallyIntegrable ψ volume)
    (hT_loc : ∀ j : Fin d,
      LocallyIntegrable (fun x ↦ T x (EuclideanSpace.single j 1)) volume)
    (hderiv : ∀ x, HasFDerivAt ψ (T x) x) :
    HasWeakCliffordDirac γ ψ (fun x ↦ (-Complex.I) •
      ∑ j : Fin d, WithLp.toLp 2 (γ j *ᵥ (T x (EuclideanSpace.single j 1)).ofLp)) := by
  have hD_loc : LocallyIntegrable (fun x ↦ (-Complex.I) •
      ∑ j : Fin d, WithLp.toLp 2 (γ j *ᵥ (T x (EuclideanSpace.single j 1)).ofLp)) volume := by
    have hsum : LocallyIntegrable (fun x ↦
        ∑ j : Fin d, cliffordMulCLM γ j (T x (EuclideanSpace.single j 1))) volume := by
      refine locallyIntegrable_finsetSum Finset.univ fun j _ ↦ ?_
      rw [← locallyIntegrableOn_univ]
      exact (cliffordMulCLM γ j).locallyIntegrableOn_comp ((hT_loc j).locallyIntegrableOn _)
    exact hsum.smul (-Complex.I)
  refine (hasWeakCliffordDirac_def γ _ _).mpr ⟨hψ_loc, hD_loc, fun φ ↦ ?_⟩
  have hw (j : Fin d) :
      HasWeakLineDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ψ
        (fun x ↦ T x (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1) :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (hψ_loc.locallyIntegrableOn _)
      ((hT_loc j).locallyIntegrableOn _) fun x _ ↦
        (hderiv x).hasLineDerivAt (EuclideanSpace.single j 1)
  have hL_eq : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • ((-Complex.I) •
      ∑ j : Fin d, WithLp.toLp 2 (γ j *ᵥ (T x (EuclideanSpace.single j 1)).ofLp))) =
      fun x ↦ ∑ j : Fin d, (-Complex.I) •
        cliffordMulCLM γ j
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x • T x (EuclideanSpace.single j 1)) := by
    ext1 x
    rw [smul_comm, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul (cliffordMulCLM γ j)]
    rfl
  have hR_eq : (fun x ↦ cliffordVec γ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) (ψ x)) =
      fun x ↦ ∑ j : Fin d, cliffordMulCLM γ j
        (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) • ψ x) := by
    ext1 x
    rw [cliffordVec_eq_sum_cliffordMulCLM]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gradient_testFunction_coord, map_smul (cliffordMulCLM γ j)]
  have hiL (j : Fin d) : Integrable (fun x ↦
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • T x (EuclideanSpace.single j 1)) volume :=
    (hT_loc j).integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hiR (j : Fin d) : Integrable (fun x ↦
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) • ψ x)
      volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hψ_loc.locallyIntegrableOn _) φ (EuclideanSpace.single j 1)
  rw [hL_eq, hR_eq,
    integral_finset_sum' Finset.univ
      (f := fun j x ↦ (-Complex.I) •
        cliffordMulCLM γ j ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x • T x (EuclideanSpace.single j 1)))
      (fun j _ ↦ ((cliffordMulCLM γ j).integrable_comp (hiL j)).smul (-Complex.I)),
    integral_finset_sum' Finset.univ
      (f := fun j x ↦ cliffordMulCLM γ j
        (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) • ψ x))
      (fun j _ ↦ (cliffordMulCLM γ j).integrable_comp (hiR j)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul, (cliffordMulCLM γ j).integral_comp_comm (hiL j),
    (cliffordMulCLM γ j).integral_comp_comm (hiR j),
    (hw j).integral_lineDeriv_smul_eq_neg_integral_smul φ, map_neg, smul_neg, ← neg_smul]

end CliffordAndWeakDirac

/-! ### 2. Dimension-three Pauli Clifford generators and Section 3 reduction -/

section Section3

/-- The three `2 × 2` Hermitian Pauli matrices as a Clifford triple `(σ_1, σ_2, σ_3)`. -/
def pauliGamma3 (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single j 1)

/-- Evaluation lemma for `pauliGamma3`. -/
@[simp] theorem pauliGamma3_apply (j : Fin 3) :
    pauliGamma3 j = TauCeti.pauli (Pi.single j 1) := by
  rw [pauliGamma3]

/-- The Pauli triple `pauliGamma3` satisfies `IsHermitianClifford`. -/
theorem isHermitianClifford_pauliGamma3 : IsHermitianClifford pauliGamma3 := by
  refine (isHermitianClifford_def pauliGamma3).mpr ⟨fun j ↦ ?_, fun j k ↦ ?_⟩
  · rw [pauliGamma3_apply]; exact TauCeti.isHermitian_pauli _
  · rw [pauliGamma3_apply, pauliGamma3_apply, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli]
    have hanti : (Pi.single j (1 : ℝ)) ⨯₃ (Pi.single k 1) +
        (Pi.single k (1 : ℝ)) ⨯₃ (Pi.single j 1) = 0 := by
      ext i; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [crossProduct]
    have hdot1 : ((Pi.single j (1 : ℝ) ⬝ᵥ Pi.single k (1 : ℝ) : ℝ) : ℂ) =
        if j = k then 1 else 0 := by
      by_cases hjk : j = k <;> simp [dotProduct_single, hjk]
    have hdot2 : ((Pi.single k (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) : ℝ) : ℂ) =
        if j = k then 1 else 0 := by rw [dotProduct_comm, hdot1]
    have hadd : (Complex.I • TauCeti.pauli (Pi.single j 1 ⨯₃ Pi.single k 1)) +
        (Complex.I • TauCeti.pauli (Pi.single k 1 ⨯₃ Pi.single j 1)) = 0 := by
      rw [← smul_add, ← map_add, hanti, map_zero, smul_zero]
    rw [add_add_add_comm, hadd, add_zero, ← add_smul, hdot1, hdot2]
    by_cases hjk : j = k <;> simp [hjk]; norm_num

/-- Identification of `pauliVec` with `cliffordVec pauliGamma3`. -/
theorem pauliVec_eq_cliffordVec (v : EuclideanSpace ℝ (Fin 3))
    (η : EuclideanSpace ℂ (Fin 2)) :
    pauliVec v η = cliffordVec pauliGamma3 v η := by
  rw [pauliVec_apply, cliffordVec_apply]
  congr 2
  have hv : v.ofLp = ∑ j : Fin 3, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, pauliGamma3_apply]
  ext a b; simp [Complex.real_smul]

/-- Equivalence between `HasWeakDiracDeriv3D` and `HasWeakCliffordDirac pauliGamma3`. -/
theorem hasWeakDiracDeriv3D_iff_hasWeakCliffordDirac
    (ψ Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)) :
    HasWeakDiracDeriv3D ψ Dψ ↔ HasWeakCliffordDirac pauliGamma3 ψ Dψ := by
  rw [hasWeakDiracDeriv3D_iff, hasWeakCliffordDirac_def]
  simp_rw [pauliVec_eq_cliffordVec]

/-- Norm identity `‖pauliVec v η‖ = ‖v‖ * ‖η‖`. -/
theorem norm_pauliVec (v : EuclideanSpace ℝ (Fin 3)) (η : EuclideanSpace ℂ (Fin 2)) :
    ‖pauliVec v η‖ = ‖v‖ * ‖η‖ := by
  rw [pauliVec_eq_cliffordVec]
  exact norm_cliffordVec isHermitianClifford_pauliGamma3 v η

/-- Norm identity `‖spinorVector η‖ = ‖η‖ ^ 2` for `w = ⟨η, σ η⟩`
(`Frank_Loss_conjectures17.tex:329`). -/
theorem norm_spinorVector (η : EuclideanSpace ℂ (Fin 2)) :
    ‖spinorVector η‖ = ‖η‖ ^ 2 := by
  have hsq : ‖spinorVector η‖ ^ 2 = (‖η‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, spinorVector_apply, pauliVec_apply, PiLp.inner_apply,
      TauCeti.pauli_apply, dotProduct, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).1 hsq

/-- Section 3 constant-direction spinorial reduction: for a unit spinor `η ∈ ℂ^2` (`‖η‖ = 1`)
and a weakly differentiable scalar function `0 ≠ u ∈ L^3(ℝ^3; ℝ)` with `∇u ∈ L^{3/2}(ℝ^3; ℝ^3)`,
`ψ(x) = u(x) η` lies in `MemDiracDomain3D`, has weak Dirac derivative `(-i)(σ · ∇u) η` with
pointwise norm `‖∇u‖`, and satisfies `diracQuotient3D ψ Dψ = ‖∇u‖_{3/2} / ‖u‖_3`. -/
theorem spinor_const_dir_3D {η : EuclideanSpace ℂ (Fin 2)} (hη : ‖η‖ = 1)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) u
      (fun x ↦ innerSL ℝ (g x)))
    (hu3 : MemLp u 3 volume)
    (hg32 : MemLp g (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2) := fun x ↦ (u x : ℂ) • η
    let Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ (-Complex.I) • pauliVec (g x) η
    HasWeakDiracDeriv3D ψ Dψ ∧
      (∀ x, ‖Dψ x‖ = ‖g x‖) ∧
      MemLp ψ 3 volume ∧
      MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧
      MemDiracDomain3D ψ ∧
      diracQuotient3D ψ Dψ = lpNorm (3 / 2) g / lpNorm 3 u := by
  intro ψ Dψ
  have hweak : HasWeakDiracDeriv3D ψ Dψ := by
    rw [hasWeakDiracDeriv3D_iff_hasWeakCliffordDirac]
    simpa only [ψ, Dψ, pauliVec_eq_cliffordVec] using
      hasWeakCliffordDirac_const_dir pauliGamma3 η hu
  have hnorm_Dψ (x) : ‖Dψ x‖ = ‖g x‖ := by
    simp only [Dψ, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_pauliVec, hη, mul_one]
  have hnorm_ψ (x) : ‖ψ x‖ = ‖u x‖ := by
    simp only [ψ, norm_smul, Complex.norm_real, hη, mul_one]
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    (Complex.continuous_ofReal.smul continuous_const).comp_aestronglyMeasurable
      hu3.aestronglyMeasurable
  have hD_meas : AEStronglyMeasurable Dψ volume := by
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
      { toFun := fun v ↦ (-Complex.I) • pauliVec v η
        map_add' := fun v w ↦ by rw [pauliVec_add_left, smul_add]
        map_smul' := fun c v ↦ by rw [pauliVec_smul_left, smul_comm (-Complex.I) c]; rfl }
    exact L.continuous_of_finiteDimensional.comp_aestronglyMeasurable hg32.aestronglyMeasurable
  have hψ3 : MemLp ψ 3 volume :=
    hu3.norm.mono' hψ_meas (ae_of_all _ fun x ↦ by simp [hnorm_ψ x])
  have hD32 : MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    hg32.norm.mono' hD_meas (ae_of_all _ fun x ↦ by simp [hnorm_Dψ x])
  have hψ_ne : ¬ (ψ =ᵐ[volume] 0) := fun hz ↦ hne <| by
    filter_upwards [hz] with x hx
    exact norm_eq_zero.mp (by rw [← hnorm_ψ x, hx, Pi.zero_apply, norm_zero])
  have hlp3 : lpNorm 3 ψ = lpNorm 3 u := by
    simp only [lpNorm_def]; congr 1
    exact eLpNorm_congr_norm_ae hψ_meas hu3.aestronglyMeasurable (ae_of_all _ hnorm_ψ)
  have hlp32 : lpNorm (3 / 2) Dψ = lpNorm (3 / 2) g := by
    simp only [lpNorm_def]; congr 1
    exact eLpNorm_congr_norm_ae hD_meas hg32.aestronglyMeasurable (ae_of_all _ hnorm_Dψ)
  exact ⟨hweak, hnorm_Dψ, hψ3, hD32, hψ_ne, (memDiracDomain3D_def ψ).mpr ⟨hψ3, Dψ, hweak, hD32⟩,
    by rw [diracQuotient3D_def, hlp32, hlp3]⟩

/-- The scalar Aubin--Talenti trial function `u(x) = (1 + |x|^3)^{-1}` on `ℝ^3`. -/
def talentiScalar3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + ‖x‖ ^ 3)⁻¹

/-- Evaluation lemma for `talentiScalar3D`. -/
@[simp] theorem talentiScalar3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    talentiScalar3D x = (1 + ‖x‖ ^ 3)⁻¹ := by
  rw [talentiScalar3D]

private def talentiScalar3DGrad (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-3 * ‖x‖ / (1 + ‖x‖ ^ 3) ^ 2) • x

private lemma hasFDerivAt_talentiScalar3D (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt talentiScalar3D (innerSL ℝ (talentiScalar3DGrad x)) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖y‖ ^ 3)
      ((3 * ‖x‖) • innerSL ℝ x) x := by
    have hr := hasFDerivAt_norm_rpow x (by norm_num : (1 : ℝ) < 3)
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖y‖ ^ (3 : ℝ)) =
        fun y ↦ 1 + ‖y‖ ^ 3 := by
      ext y; norm_cast
    rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at hr
    rw [← heq]
    exact hr.const_add 1
  have hinv := (hasDerivAt_inv (by positivity : 1 + ‖x‖ ^ 3 ≠ 0)).comp_hasFDerivAt x hnorm
  refine hinv.congr_fderiv ?_
  ext v
  simp [talentiScalar3DGrad]
  ring

private lemma gradient_talentiScalar3D (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ talentiScalar3D x = talentiScalar3DGrad x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_talentiScalar3D x).fderiv, innerSL_apply_apply]

private lemma norm_talentiScalar3DGrad (x : EuclideanSpace ℝ (Fin 3)) :
    ‖talentiScalar3DGrad x‖ = 3 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 3) ^ 2 := by
  rw [talentiScalar3DGrad, norm_smul, Real.norm_eq_abs, abs_div,
    show (-3 : ℝ) * ‖x‖ = -(3 * ‖x‖) by ring, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 3 * ‖x‖),
    abs_of_nonneg (by positivity : 0 ≤ (1 + ‖x‖ ^ 3) ^ 2)]
  ring

private lemma roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 2]
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [hsq.ne']
  ring

private lemma roundSphereVolume_three : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 3]
  have h2 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  rw [h2, Real.Gamma_two, div_one]
  norm_cast

private lemma continuous_talentiScalar3D : Continuous talentiScalar3D := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖x‖ ^ 3)⁻¹)
  refine Continuous.inv₀ (continuous_const.add (continuous_norm.pow 3)) fun x ↦ by positivity

private lemma continuous_talentiScalar3DGrad : Continuous talentiScalar3DGrad :=
  (((continuous_const.mul continuous_norm).div
    ((continuous_const.add (continuous_norm.pow 3)).pow 2) fun x ↦ by
      change (1 + ‖x‖ ^ 3) ^ 2 ≠ 0; positivity)).smul
    continuous_id

/-- `talentiScalar3D` has weak gradient `∇ talentiScalar3D` on `ℝ^3`. -/
theorem hasWeakFDerivOn_talentiScalar3D :
    HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) talentiScalar3D
      (fun x ↦ innerSL ℝ (∇ talentiScalar3D x)) := by
  have hloc : LocallyIntegrableOn (fderiv ℝ talentiScalar3D)
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) volume := by
    have heq : fderiv ℝ talentiScalar3D = fun x ↦ innerSL ℝ (talentiScalar3DGrad x) :=
      funext fun x ↦ (hasFDerivAt_talentiScalar3D x).fderiv
    rw [heq]
    have hcont : Continuous (fun x ↦ innerSL ℝ (talentiScalar3DGrad x)) :=
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous.comp continuous_talentiScalar3DGrad
    exact hcont.locallyIntegrable.locallyIntegrableOn _
  refine (TauCeti.hasWeakFDerivOn_of_differentiableOn hloc fun x _ ↦
    (hasFDerivAt_talentiScalar3D x).differentiableAt).congr_ae_deriv ?_
  exact ae_of_all _ fun x ↦ by
    dsimp only
    rw [(hasFDerivAt_talentiScalar3D x).fderiv, gradient_talentiScalar3D x]

private lemma talentiScalar3D_rpow_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖talentiScalar3D x‖ ^ (3 : ℝ) = ‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ (3 : ℝ)) ^ (-3 : ℝ) := by
  have hpos : 0 < 1 + ‖x‖ ^ 3 := by positivity
  have hx3 : ‖x‖ ^ (3 : ℝ) = ‖x‖ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [talentiScalar3D_apply, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    Real.rpow_zero, one_mul, hx3, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]

/-- Exact `L^3` norm cubed of `talentiScalar3D`: `‖u‖_3^3 = 2π / 3`. -/
theorem lpNorm_talentiScalar3D_cubed :
    lpNorm 3 talentiScalar3D ^ 3 = 2 * Real.pi / 3 := by
  have hval : ∫ x : EuclideanSpace ℝ (Fin 3), ‖talentiScalar3D x‖ ^ (3 : ℝ) =
      2 * Real.pi / 3 := by
    simp_rw [talentiScalar3D_rpow_three]
    rw [TauCeti.integral_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 0) (q := 3) (τ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      roundSphereVolume_two]
    norm_num [ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [← Real.rpow_natCast (lpNorm 3 talentiScalar3D) 3, Nat.cast_ofNat,
    lpNorm_rpow_eq_integral (by norm_num : (0 : ℝ) < 3)
      continuous_talentiScalar3D.aestronglyMeasurable,
    hval]

/-- Membership `talentiScalar3D ∈ L^3(ℝ^3)`. -/
theorem memLp_talentiScalar3D : MemLp talentiScalar3D 3 volume := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖talentiScalar3D x‖ ^ ((3 : ℝ≥0∞)).toReal) volume := by
    simpa only [ENNReal.toReal_ofNat, talentiScalar3D_rpow_three] using
      TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 0) (q := 3) (τ := 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (integrable_norm_rpow_iff continuous_talentiScalar3D.aestronglyMeasurable
    (by norm_num) (by simp)).mp hint

private lemma norm_grad_talentiScalar3D_rpow (x : EuclideanSpace ℝ (Fin 3)) :
    ‖∇ talentiScalar3D x‖ ^ (3 / 2 : ℝ) =
      (3 : ℝ) ^ (3 / 2 : ℝ) * (‖x‖ ^ (3 : ℝ) * (1 + ‖x‖ ^ (3 : ℝ)) ^ (-3 : ℝ)) := by
  rw [gradient_talentiScalar3D x, norm_talentiScalar3DGrad x, div_eq_mul_inv,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity : 0 ≤ (1 + ‖x‖ ^ 3) ^ 2),
    ← Real.rpow_natCast (1 + ‖x‖ ^ 3) 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast ‖x‖ 3]
  norm_num [Nat.cast_ofNat]
  ring

/-- Exact `L^{3/2}` gradient norm of `talentiScalar3D`: `‖∇u‖_{3/2}^{3/2} = 2π √3`. -/
theorem lpNorm_gradient_talentiScalar3D_rpow :
    lpNorm (3 / 2) (∇ talentiScalar3D) ^ (3 / 2 : ℝ) = 2 * Real.pi * √3 := by
  have hgrad_meas : AEStronglyMeasurable (∇ talentiScalar3D) volume := by
    simpa only [funext gradient_talentiScalar3D] using
      continuous_talentiScalar3DGrad.aestronglyMeasurable
  have hval : ∫ x : EuclideanSpace ℝ (Fin 3), ‖∇ talentiScalar3D x‖ ^ (3 / 2 : ℝ) =
      2 * Real.pi * √3 := by
    simp_rw [norm_grad_talentiScalar3D_rpow, integral_const_mul]
    rw [TauCeti.integral_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 3) (q := 3) (τ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      roundSphereVolume_two]
    have hbeta : ProbabilityTheory.beta ((((3 : ℕ) : ℝ) + 3) / 3)
        (3 - (((3 : ℕ) : ℝ) + 3) / 3) = 1 / 2 := by
      simp only [Nat.cast_ofNat]
      norm_num [ProbabilityTheory.beta_one_right (by norm_num : (0 : ℝ) < 2)]
    rw [hbeta]
    have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * √3 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h3]
    ring
  rw [lpNorm_rpow_eq_integral (by norm_num : (0 : ℝ) < 3 / 2) hgrad_meas, hval]

/-- Membership `∇ talentiScalar3D ∈ L^{3/2}(ℝ^3; ℝ^3)`. -/
theorem memLp_gradient_talentiScalar3D :
    MemLp (∇ talentiScalar3D) (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
  have hgrad_meas : AEStronglyMeasurable (∇ talentiScalar3D) volume := by
    simpa only [funext gradient_talentiScalar3D] using
      continuous_talentiScalar3DGrad.aestronglyMeasurable
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖∇ talentiScalar3D x‖ ^ (ENNReal.ofReal (3 / 2 : ℝ)).toReal) volume := by
    rw [ENNReal.toReal_ofReal (by norm_num)]
    simp_rw [norm_grad_talentiScalar3D_rpow]
    exact (TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 3) (q := 3) (τ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).const_mul _
  exact (integrable_norm_rpow_iff hgrad_meas (by simp) (by simp)).mp hint

private lemma talentiScalar3D_not_ae_zero : ¬ (talentiScalar3D =ᵐ[volume] 0) := by
  intro h0
  have hlp : lpNorm 3 talentiScalar3D = 0 := by
    rw [lpNorm_congr_ae h0, lpNorm_zero]
  have hc := lpNorm_talentiScalar3D_cubed
  rw [hlp] at hc
  linarith [Real.pi_pos]

/-- Exact Rayleigh quotient `(18π)^{1/3}` for the 3D constant-direction Aubin--Talenti spinor. -/
theorem diracQuotient3D_talentiScalar3D {η : EuclideanSpace ℂ (Fin 2)} (hη : ‖η‖ = 1) :
    let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ (talentiScalar3D x : ℂ) • η
    let Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ (-Complex.I) • pauliVec (∇ talentiScalar3D x) η
    HasWeakDiracDeriv3D ψ Dψ ∧
      MemLp ψ 3 volume ∧
      MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧
      MemDiracDomain3D ψ ∧
      diracQuotient3D ψ Dψ = (18 * Real.pi) ^ (1 / 3 : ℝ) := by
  intro ψ Dψ
  have hred := spinor_const_dir_3D hη hasWeakFDerivOn_talentiScalar3D
    memLp_talentiScalar3D memLp_gradient_talentiScalar3D talentiScalar3D_not_ae_zero
  rcases hred with ⟨hweak, _, hψ3, hD32, hψne, hdom, hquot⟩
  have h3_eq : lpNorm 3 talentiScalar3D = (2 * Real.pi / 3) ^ (1 / 3 : ℝ) := by
    have hp : (lpNorm 3 talentiScalar3D ^ 3) ^ (1 / 3 : ℝ) =
        (2 * Real.pi / 3) ^ (1 / 3 : ℝ) := by
      rw [lpNorm_talentiScalar3D_cubed]
    rw [← Real.rpow_natCast (lpNorm 3 talentiScalar3D) 3, Nat.cast_ofNat,
      ← Real.rpow_mul (lpNorm_nonneg _ _)] at hp
    simpa using hp
  have h32_eq : lpNorm (3 / 2) (∇ talentiScalar3D) = (2 * Real.pi * √3) ^ (2 / 3 : ℝ) := by
    have hp : (lpNorm (3 / 2) (∇ talentiScalar3D) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) =
        (2 * Real.pi * √3) ^ (2 / 3 : ℝ) := by rw [lpNorm_gradient_talentiScalar3D_rpow]
    rw [← Real.rpow_mul (lpNorm_nonneg _ _)] at hp; simpa using hp
  have hnum_eq : lpNorm (3 / 2) (∇ talentiScalar3D) / lpNorm 3 talentiScalar3D =
      (18 * Real.pi) ^ (1 / 3 : ℝ) := by
    rw [h32_eq, h3_eq,
      show (2 * Real.pi * √3) ^ (2 / 3 : ℝ) = ((2 * Real.pi * √3) ^ 2) ^ (1 / 3 : ℝ) by
        rw [← Real.rpow_natCast (2 * Real.pi * √3) 2, ← Real.rpow_mul (by positivity)]
        norm_num,
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp; ring
  exact ⟨hweak, hψ3, hD32, hψne, hdom, hquot.trans hnum_eq⟩

/-- Explicit upper bound `C_s ≤ (18π)^{1/3}` on the sharp 3D spinorial Sobolev constant. -/
theorem sharpDiracConst3D_le_eighteen_pi :
    sharpDiracConst3D ≤ (18 * Real.pi) ^ (1 / 3 : ℝ) := by
  let η : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  rcases diracQuotient3D_talentiScalar3D (by simp [η] : ‖η‖ = 1) with
    ⟨hweak, hψ3, hD32, hψne, _, hquot⟩
  exact hquot ▸ sharpDiracConst3D_le hweak hψ3 hD32 hψne

/-- Exact ratio `(18π)^{1/3} = (8 / (3π))^{1/3} * C_s^{LY}`. -/
theorem eighteen_pi_eq_sharpDiracConstLY :
    (18 * Real.pi) ^ (1 / 3 : ℝ) = (8 / (3 * Real.pi)) ^ (1 / 3 : ℝ) * sharpDiracConstLY := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [sharpDiracConstLY_def, roundSphereVolume_three]
  have h32 : (3 / 2 : ℝ) = (27 / 8 : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : ((3 / 2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = (3 / 2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h1]; norm_num [Real.rpow_natCast]
  rw [h32, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1; field_simp; ring

/-- Strict inequality `(18π)^{1/3} < C_s^{LY}` (`18π < (27/4)π^2`). -/
theorem eighteen_pi_lt_sharpDiracConstLY :
    (18 * Real.pi) ^ (1 / 3 : ℝ) < sharpDiracConstLY := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrpow : (8 / (3 * Real.pi)) ^ (1 / 3 : ℝ) < 1 :=
    Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)) (by norm_num)
  have hly_pos : 0 < sharpDiracConstLY := by
    rw [sharpDiracConstLY_def, roundSphereVolume_three]; positivity
  rw [eighteen_pi_eq_sharpDiracConstLY]
  exact mul_lt_of_lt_one_left hly_pos hrpow

/-- Strict upper bound `C_s ≤ (18π)^{1/3} < C_s^{LY}` from the main theorem (`eq:main-Cs`). -/
theorem sharpDiracConst3D_lt_sharpDiracConstLY :
    sharpDiracConst3D ≤ (18 * Real.pi) ^ (1 / 3 : ℝ) ∧
      (18 * Real.pi) ^ (1 / 3 : ℝ) < sharpDiracConstLY ∧
      sharpDiracConst3D < sharpDiracConstLY :=
  ⟨sharpDiracConst3D_le_eighteen_pi, eighteen_pi_lt_sharpDiracConstLY,
    sharpDiracConst3D_le_eighteen_pi.trans_lt eighteen_pi_lt_sharpDiracConstLY⟩

end Section3

end Papers.arxiv_2610_15787
