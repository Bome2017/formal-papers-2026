module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanru Bai, Yuanchao Xu, Fengyi Li, "Koopman
   Observers for Diffusion Acceleration: Correcting Feature Forecasts with Shallow
   Measurements", arXiv:2610.10366 (v1), https://arxiv.org/abs/2610.10366. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2610_10366.ErrorPropagation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Step Ridge Variance Reduction, OLS Optimality, and Schur Complement Identity

Formalizes Proposition 1 (`\label{prop:onestep}`) and its proof in Appendix A
(`\label{app:proof}`) of `arXiv:2610.10366v1`, together with the linearly predictable residual
fraction bound and an intended-domain non-vacuity check on a two-state residual distribution
with correlated deep and shallow components.

## Main declarations

- `Papers.«arxiv-2610.10366».SecondMomentIntegrable` /
  `Papers.«arxiv-2610.10366».secondMomentCross` /
  `Papers.«arxiv-2610.10366».secondMoment` /
  `Papers.«arxiv-2610.10366».expectedSqNorm`: finite second-moment integrability predicate,
  cross-covariance / second-moment matrices, and expected squared Euclidean norm.
- `Papers.«arxiv-2610.10366».prop_onestep_ridge_reduction_eq` /
  `Papers.«arxiv-2610.10366».prop_onestep_ridge_reduction_nonneg`: Proposition 1 ridge MSE
  reduction identity `𝔼‖ε^u‖² - 𝔼‖ε^u - L ε^y‖² = tr(Σ_uy M (Σ_yy + 2γ I) M Σ_yu) ≥ 0`.
- `Papers.«arxiv-2610.10366».prop_onestep_ols_excess_risk` /
  `Papers.«arxiv-2610.10366».prop_onestep_ols_le` /
  `Papers.«arxiv-2610.10366».prop_onestep_schur_complement`: Proposition 1 (`γ = 0`) global
  MSE optimality over all matrices `L'` and Schur complement second-moment identity
  `𝔼[(ε^u - L ε^y)(ε^u - L ε^y)ᵀ] = Σ_uu - Σ_uy Σ_yy⁻¹ Σ_yu`.
- `Papers.«arxiv-2610.10366».schur_complement_posSemidef_and_predictable_fraction` /
  `Papers.«arxiv-2610.10366».predictable_fraction_mem_Icc`: positive semidefiniteness of the
  Schur complement and `[0, 1]` bounds on the observability ratio
  `tr(Σ_uy Σ_yy⁻¹ Σ_yu) / tr(Σ_uu)`.
- `Papers.«arxiv-2610.10366».intended_domain_nonvacuity_example`: joint satisfiability witness
  for Proposition 1 with strictly positive MSE reduction.

## Source correspondence

- `arXiv:2610.10366v1`, Section 4.5 (`\label{sec:method_error}`), Proposition 1
  (`\label{prop:onestep}`), observability ratio (lines 664–668), and Appendix A
  (`\label{app:proof}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10366

open Matrix MeasureTheory

private lemma integrable_finset_sum' {Ω α : Type*} [MeasureSpace Ω] {μ : Measure Ω}
    {s : Finset α} {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private lemma integral_finset_sum' {Ω α : Type*} [MeasureSpace Ω] {μ : Measure Ω}
    {s : Finset α} {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [hsum, integral_add h1 (integrable_finset_sum' h2), Finset.sum_insert ha, ih h2]

section SecondMoments

variable {Ω ι ι₁ ι₂ : Type*} [MeasureSpace Ω]

/-- Entrywise integrability of pairwise products of two random vectors `εU : Ω → ι₁ → ℝ`
and `εY : Ω → ι₂ → ℝ` with respect to `μ`. -/
structure SecondMomentIntegrable (μ : Measure Ω)
    (εU : Ω → ι₁ → ℝ) (εY : Ω → ι₂ → ℝ) : Prop where
  /-- Pairwise product integrability for `εU` (`Σ_uu` finite). -/
  uu : ∀ i j, Integrable (fun ω ↦ εU ω i * εU ω j) μ
  /-- Pairwise cross-product integrability for `εU` and `εY` (`Σ_uy` finite). -/
  uy : ∀ i j, Integrable (fun ω ↦ εU ω i * εY ω j) μ
  /-- Pairwise product integrability for `εY` (`Σ_yy` finite). -/
  yy : ∀ i j, Integrable (fun ω ↦ εY ω i * εY ω j) μ

/-- Cross second-moment matrix `𝔼[X Yᵀ]` with entries `∫ ω, X ω i * Y ω j ∂μ`. -/
noncomputable def secondMomentCross (μ : Measure Ω)
    (X : Ω → ι₁ → ℝ) (Y : Ω → ι₂ → ℝ) : Matrix ι₁ ι₂ ℝ :=
  Matrix.of fun i j ↦ ∫ ω, X ω i * Y ω j ∂μ

/-- Second-moment matrix `𝔼[X Xᵀ]` of a random vector `X : Ω → ι → ℝ`. -/
noncomputable def secondMoment (μ : Measure Ω) (X : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  secondMomentCross μ X X

/-- Expected squared Euclidean norm `𝔼‖X‖₂² = ∫ ω, ∑ i, (X ω i)² ∂μ`. -/
noncomputable def expectedSqNorm [Fintype ι] (μ : Measure Ω) (X : Ω → ι → ℝ) : ℝ :=
  ∫ ω, ∑ i : ι, (X ω i) ^ 2 ∂μ

/-- Transposing `secondMomentCross μ X Y` swaps `X` and `Y`. -/
theorem secondMomentCross_transpose (μ : Measure Ω)
    (X : Ω → ι₁ → ℝ) (Y : Ω → ι₂ → ℝ) :
    (secondMomentCross μ X Y)ᵀ = secondMomentCross μ Y X := by
  ext i j
  simp [secondMomentCross, mul_comm]

/-- `secondMoment μ X` is symmetric. -/
theorem secondMoment_isSymm (μ : Measure Ω) (X : Ω → ι → ℝ) :
    (secondMoment μ X).IsSymm :=
  secondMomentCross_transpose μ X X

/-- Joint second-moment matrix of `Sum.elim εU εY` decomposes into the 2×2 block matrix
`fromBlocks Σ_uu Σ_uy Σ_yu Σ_yy`. -/
theorem secondMoment_sumElim_eq_fromBlocks (μ : Measure Ω)
    (εU : Ω → ι₁ → ℝ) (εY : Ω → ι₂ → ℝ) :
    secondMoment μ (fun ω ↦ Sum.elim (εU ω) (εY ω)) =
      fromBlocks (secondMoment μ εU) (secondMomentCross μ εU εY)
        (secondMomentCross μ εY εU) (secondMoment μ εY) := by
  ext (i | i) (j | j) <;> rfl

/-- `secondMoment μ X` is positive semidefinite whenever its entries are integrable. -/
theorem secondMoment_posSemidef [Finite ι] {μ : Measure Ω} {X : Ω → ι → ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i * X ω j) μ) :
    (secondMoment μ X).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg (secondMoment_isSymm μ X) fun v ↦ ?_
  have hterm : ∀ i j : ι, Integrable (fun ω ↦ v i * (X ω i * X ω j) * v j) μ :=
    fun i j ↦ ((hX i j).const_mul (v i * v j)).congr
      (Filter.Eventually.of_forall fun ω ↦ by ring)
  have hint : ∀ i : ι, Integrable (fun ω ↦ ∑ j : ι, v i * (X ω i * X ω j) * v j) μ :=
    fun i ↦ integrable_finset_sum' fun j _ ↦ hterm i j
  have hquad :
      (star v ⬝ᵥ (secondMoment μ X *ᵥ v)) =
        ∫ ω, (∑ i : ι, v i * X ω i) ^ 2 ∂μ := by
    simp only [star_trivial, dotProduct, mulVec, secondMoment, secondMomentCross,
      Matrix.of_apply, Finset.mul_sum]
    have h1 :
        ∑ i : ι, ∑ j : ι, v i * ((∫ ω, X ω i * X ω j ∂μ) * v j) =
          ∑ i : ι, ∫ ω, ∑ j : ι, v i * (X ω i * X ω j) * v j ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum' fun j _ ↦ hterm i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_right_comm,
        ← integral_const_mul (v i * v j) (fun ω ↦ X ω i * X ω j)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      ring
    rw [h1, ← integral_finset_sum' fun i _ ↦ hint i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact integral_nonneg fun ω ↦ sq_nonneg _

private lemma expanded_residual_integrable [Fintype ι₂] {μ : Measure Ω}
    {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (L' : Matrix ι₁ ι₂ ℝ) (i j : ι₁) :
    Integrable (fun ω ↦
      εU ω i * εU ω j -
        (∑ k : ι₂, L' i k * εY ω k * εU ω j) -
        (∑ l : ι₂, L' j l * (εU ω i * εY ω l)) +
        (∑ l : ι₂, ∑ k : ι₂, (L' i k * L' j l) * (εY ω k * εY ω l))) μ := by
  have h1 : Integrable (fun ω ↦ εU ω i * εU ω j) μ := hInt.uu i j
  have h2 : Integrable (fun ω ↦ ∑ k : ι₂, L' i k * εY ω k * εU ω j) μ :=
    integrable_finset_sum' fun k _ ↦ ((hInt.uy j k).const_mul (L' i k)).congr
      (Filter.Eventually.of_forall fun ω ↦ by ring)
  have h3 : Integrable (fun ω ↦ ∑ l : ι₂, L' j l * (εU ω i * εY ω l)) μ :=
    integrable_finset_sum' fun l _ ↦ (hInt.uy i l).const_mul (L' j l)
  have h4 : Integrable
      (fun ω ↦ ∑ l : ι₂, ∑ k : ι₂, (L' i k * L' j l) * (εY ω k * εY ω l)) μ :=
    integrable_finset_sum' fun l _ ↦
      integrable_finset_sum' fun k _ ↦ (hInt.yy k l).const_mul (L' i k * L' j l)
  exact (h1.sub h2).sub h3 |>.add h4

private lemma residual_product_eq_expanded [Fintype ι₂]
    (εU : ι₁ → ℝ) (εY : ι₂ → ℝ) (L' : Matrix ι₁ ι₂ ℝ) (i j : ι₁) :
    (εU i - (L' *ᵥ εY) i) * (εU j - (L' *ᵥ εY) j) =
      εU i * εU j -
        (∑ k : ι₂, L' i k * εY k * εU j) -
        (∑ l : ι₂, L' j l * (εU i * εY l)) +
        (∑ l : ι₂, ∑ k : ι₂, (L' i k * L' j l) * (εY k * εY l)) := by
  simp only [mulVec, dotProduct]
  rw [sub_mul, mul_sub, mul_sub, Finset.sum_mul, Finset.mul_sum]
  have hsum :
      (∑ k : ι₂, L' i k * εY k) * ∑ l : ι₂, L' j l * εY l =
        ∑ l : ι₂, ∑ k : ι₂, (L' i k * L' j l) * (εY k * εY l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  have h3 : ∑ l : ι₂, εU i * (L' j l * εY l) = ∑ l : ι₂, L' j l * (εU i * εY l) :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h3]
  ring

/-- Pairwise product integrability for the residual `ε^u - L' ε^y`. -/
theorem SecondMomentIntegrable.sub_mulVec [Fintype ι₂] {μ : Measure Ω}
    {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (L' : Matrix ι₁ ι₂ ℝ) (i j : ι₁) :
    Integrable (fun ω ↦ (εU ω i - (L' *ᵥ εY ω) i) * (εU ω j - (L' *ᵥ εY ω) j)) μ :=
  (expanded_residual_integrable hInt L' i j).congr
    (Filter.Eventually.of_forall fun ω ↦ (residual_product_eq_expanded (εU ω) (εY ω) L' i j).symm)

/-- Second-moment expansion of the corrected residual `ε^u - L' ε^y`:
`𝔼[(ε^u - L' ε^y)(ε^u - L' ε^y)ᵀ] = Σ_uu - L' Σ_yu - Σ_uy L'ᵀ + L' Σ_yy L'ᵀ`. -/
theorem secondMoment_sub_mulVec [Fintype ι₂] {μ : Measure Ω}
    {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (L' : Matrix ι₁ ι₂ ℝ) :
    secondMoment μ (fun ω ↦ εU ω - L' *ᵥ εY ω) =
      secondMoment μ εU - L' * secondMomentCross μ εY εU -
        secondMomentCross μ εU εY * L'ᵀ + L' * secondMoment μ εY * L'ᵀ := by
  ext i j
  have h1 : Integrable (fun ω ↦ εU ω i * εU ω j) μ := hInt.uu i j
  have h2 : Integrable (fun ω ↦ ∑ k : ι₂, L' i k * εY ω k * εU ω j) μ :=
    integrable_finset_sum' fun k _ ↦ ((hInt.uy j k).const_mul (L' i k)).congr
      (Filter.Eventually.of_forall fun ω ↦ by ring)
  have h3 : Integrable (fun ω ↦ ∑ l : ι₂, L' j l * (εU ω i * εY ω l)) μ :=
    integrable_finset_sum' fun l _ ↦ (hInt.uy i l).const_mul (L' j l)
  have h4 : Integrable
      (fun ω ↦ ∑ l : ι₂, ∑ k : ι₂, (L' i k * L' j l) * (εY ω k * εY ω l)) μ :=
    integrable_finset_sum' fun l _ ↦
      integrable_finset_sum' fun k _ ↦ (hInt.yy k l).const_mul (L' i k * L' j l)
  have hA := integral_add ((h1.sub h2).sub h3) h4
  have hB := integral_sub (h1.sub h2) h3
  have hC := integral_sub h1 h2
  dsimp only [Pi.add_apply, Pi.sub_apply] at hA hB hC
  change ∫ ω, (εU ω i - (L' *ᵥ εY ω) i) * (εU ω j - (L' *ᵥ εY ω) j) ∂μ = _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        residual_product_eq_expanded (εU ω) (εY ω) L' i j),
    hA, hB, hC,
    integral_finset_sum' fun k _ ↦ ((hInt.uy j k).const_mul (L' i k)).congr
      (Filter.Eventually.of_forall fun ω ↦ by ring),
    integral_finset_sum' fun l _ ↦ (hInt.uy i l).const_mul (L' j l),
    integral_finset_sum' fun l _ ↦
      integrable_finset_sum' fun k _ ↦ (hInt.yy k l).const_mul (L' i k * L' j l)]
  simp only [secondMoment, secondMomentCross, Matrix.of_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc : (fun ω ↦ L' i k * εY ω k * εU ω j) = fun ω ↦ L' i k * (εY ω k * εU ω j) :=
        funext fun ω ↦ by ring
      rw [hc, integral_const_mul]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, mul_comm]
  · simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finset_sum' fun k _ ↦ (hInt.yy k l).const_mul (L' i k * L' j l)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    ring

/-- Expected squared norm equals the trace of the second-moment matrix: `𝔼‖X‖₂² = tr(𝔼[X Xᵀ])`. -/
theorem expectedSqNorm_eq_trace_secondMoment [Fintype ι] {μ : Measure Ω} {X : Ω → ι → ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i * X ω j) μ) :
    expectedSqNorm μ X = (secondMoment μ X).trace := by
  simp only [expectedSqNorm, Matrix.trace, Matrix.diag, secondMoment, secondMomentCross,
    Matrix.of_apply, sq]
  exact integral_finset_sum' fun i _ ↦ hX i i

/-- Expected squared norm of `ε^u - L' ε^y` expanded as a matrix trace:
`𝔼‖ε^u - L' ε^y‖₂² = tr(Σ_uu - L' Σ_yu - Σ_uy L'ᵀ + L' Σ_yy L'ᵀ)`. -/
theorem expectedSqNorm_sub_mulVec_eq_trace [Fintype ι₁] [Fintype ι₂] {μ : Measure Ω}
    {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (L' : Matrix ι₁ ι₂ ℝ) :
    expectedSqNorm μ (fun ω ↦ εU ω - L' *ᵥ εY ω) =
      (secondMoment μ εU - L' * secondMomentCross μ εY εU -
        secondMomentCross μ εU εY * L'ᵀ + L' * secondMoment μ εY * L'ᵀ).trace :=
  (expectedSqNorm_eq_trace_secondMoment (hInt.sub_mulVec L')).trans
    (congrArg Matrix.trace (secondMoment_sub_mulVec hInt L'))

end SecondMoments

section PropositionOne

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Key Appendix A matrix identity: when `M = (Σ_yy + γ I)⁻¹` is invertible,
`2 M - M Σ_yy M = M (Σ_yy + 2γ I) M`. -/
theorem two_mul_inv_sub_inv_mul_inv
    (S_yy : Matrix ι₂ ι₂ ℝ) (gamma : ℝ)
    (hInv : IsUnit (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ))) :
    let M := (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ))⁻¹
    (2 : ℝ) • M - M * S_yy * M = M * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * M := by
  intro M
  let _ : Invertible (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ)) := hInv.invertible
  have hM_mul : M * (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ)) = 1 :=
    Matrix.inv_mul_of_invertible _
  have hM_yy : M * S_yy = 1 - gamma • M := by
    have h := hM_mul
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h
    exact eq_sub_of_add_eq h
  rw [Matrix.mul_add, Matrix.add_mul, hM_yy, sub_mul, one_mul, smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Matrix trace identity for the ridge gain `L = Σ_uy (Σ_yy + γ I)⁻¹`:
`tr(Σ_uu) - tr(Σ_uu - L Σ_yu - Σ_uy Lᵀ + L Σ_yy Lᵀ) = tr(Σ_uy M (Σ_yy + 2γ I) M Σ_yu)`. -/
theorem ridge_gain_trace_identity
    (S_uu : Matrix ι₁ ι₁ ℝ) (S_uy : Matrix ι₁ ι₂ ℝ)
    (S_yu : Matrix ι₂ ι₁ ℝ) (S_yy : Matrix ι₂ ι₂ ℝ)
    (hyySymm : S_yy.IsSymm) (huy : S_uy = S_yuᵀ)
    (gamma : ℝ) (hInv : IsUnit (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ))) :
    let M := (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ))⁻¹
    let L := S_uy * M
    S_uu.trace - (S_uu - L * S_yu - S_uy * Lᵀ + L * S_yy * Lᵀ).trace =
      (S_uy * M * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * M * S_yu).trace := by
  intro M L
  have hSymmS : (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ)).IsSymm :=
    hyySymm.add (isSymm_one.smul gamma)
  have hMSymm : M.IsSymm := by
    change Mᵀ = M
    rw [Matrix.transpose_nonsing_inv, hSymmS.eq]
  have hLT : Lᵀ = M * S_yu := by
    simp only [L, transpose_mul, hMSymm.eq, huy, transpose_transpose]
  have h1 : L * S_yu = S_uy * M * S_yu := rfl
  have h2 : S_uy * Lᵀ = S_uy * M * S_yu := by
    rw [hLT, Matrix.mul_assoc]
  have h3 : L * S_yy * Lᵀ = S_uy * (M * S_yy * M) * S_yu := by
    rw [hLT]
    simp only [L, Matrix.mul_assoc]
  have htwoM := two_mul_inv_sub_inv_mul_inv S_yy gamma hInv
  have hcomb :
      S_uy * M * S_yu + S_uy * M * S_yu - S_uy * (M * S_yy * M) * S_yu =
        S_uy * M * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * M * S_yu := by
    calc
      S_uy * M * S_yu + S_uy * M * S_yu - S_uy * (M * S_yy * M) * S_yu
          = S_uy * ((2 : ℝ) • M - M * S_yy * M) * S_yu := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = S_uy * (M * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * M) * S_yu := by
            rw [htwoM]
      _ = S_uy * M * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * M * S_yu := by
            simp only [Matrix.mul_assoc]
  rw [trace_add, trace_sub, trace_sub, h1, h2, h3]
  have htr :
      (S_uy * M * S_yu).trace + (S_uy * M * S_yu).trace - (S_uy * (M * S_yy * M) * S_yu).trace =
        (S_uy * M * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * M * S_yu).trace := by
    rw [← trace_add, ← trace_sub, hcomb]
  linarith

/-- Nonnegativity of `tr(Σ_uy M (Σ_yy + 2γ I) M Σ_yu)` whenever `Σ_yy` is positive semidefinite
and `0 ≤ γ`. -/
theorem ridge_gain_trace_nonneg
    (S_uy : Matrix ι₁ ι₂ ℝ) (S_yu : Matrix ι₂ ι₁ ℝ) (S_yy : Matrix ι₂ ι₂ ℝ)
    (hyyPsd : S_yy.PosSemidef) (huy : S_uy = S_yuᵀ)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    let M := (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ))⁻¹
    0 ≤ (S_uy * M * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * M * S_yu).trace := by
  intro M
  have hSymmS : (S_yy + gamma • (1 : Matrix ι₂ ι₂ ℝ)).IsSymm :=
    hyyPsd.isHermitian.add (isSymm_one.smul gamma)
  have hMSymm : M.IsSymm := by
    change Mᵀ = M
    rw [Matrix.transpose_nonsing_inv, hSymmS.eq]
  have hfac :
      S_uy * M * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * M * S_yu =
        (M * S_yu)ᵀ * (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) * (M * S_yu) := by
    rw [transpose_mul, hMSymm.eq, ← huy]
    simp only [Matrix.mul_assoc]
  have hpsd2 : (S_yy + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)).PosSemidef :=
    hyyPsd.add (PosSemidef.one.smul (by linarith))
  rw [hfac]
  exact (hpsd2.conjTranspose_mul_mul_same (M * S_yu)).trace_nonneg

/-- **Proposition 1 (`\label{prop:onestep}`, part 1, equality)**: for any random vector
`ε = (ε^u, ε^y)` with finite second moments and ridge parameter `γ ≥ 0` such that
`Σ_yy + γ I` is invertible, the gain `L = Σ_uy (Σ_yy + γ I)⁻¹` satisfies
`𝔼‖ε^u‖₂² - 𝔼‖ε^u - L ε^y‖₂² = tr(Σ_uy M (Σ_yy + 2γ I) M Σ_yu)`. -/
theorem prop_onestep_ridge_reduction_eq {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (gamma : ℝ) (hInv : IsUnit (secondMoment μ εY + gamma • (1 : Matrix ι₂ ι₂ ℝ))) :
    let M := (secondMoment μ εY + gamma • (1 : Matrix ι₂ ι₂ ℝ))⁻¹
    let L := secondMomentCross μ εU εY * M
    expectedSqNorm μ εU - expectedSqNorm μ (fun ω ↦ εU ω - L *ᵥ εY ω) =
      (secondMomentCross μ εU εY * M *
        (secondMoment μ εY + (2 * gamma) • (1 : Matrix ι₂ ι₂ ℝ)) *
        M * secondMomentCross μ εY εU).trace := by
  intro M L
  rw [expectedSqNorm_eq_trace_secondMoment hInt.uu, expectedSqNorm_sub_mulVec_eq_trace hInt L]
  exact ridge_gain_trace_identity (secondMoment μ εU) (secondMomentCross μ εU εY)
    (secondMomentCross μ εY εU) (secondMoment μ εY) (secondMoment_isSymm μ εY)
    (secondMomentCross_transpose μ εY εU).symm gamma hInv

/-- **Proposition 1 (`\label{prop:onestep}`, part 1, nonnegativity)**: under the hypotheses
of Proposition 1 with `γ ≥ 0`, observation correction does not increase mean squared error:
`𝔼‖ε^u - L ε^y‖₂² ≤ 𝔼‖ε^u‖₂²`. -/
theorem prop_onestep_ridge_reduction_nonneg {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (hInv : IsUnit (secondMoment μ εY + gamma • (1 : Matrix ι₂ ι₂ ℝ))) :
    let M := (secondMoment μ εY + gamma • (1 : Matrix ι₂ ι₂ ℝ))⁻¹
    let L := secondMomentCross μ εU εY * M
    expectedSqNorm μ (fun ω ↦ εU ω - L *ᵥ εY ω) ≤ expectedSqNorm μ εU := by
  intro M L
  have heq := prop_onestep_ridge_reduction_eq hInt gamma hInv
  have hnonneg := ridge_gain_trace_nonneg (secondMomentCross μ εU εY)
    (secondMomentCross μ εY εU) (secondMoment μ εY)
    (secondMoment_posSemidef hInt.yy) (secondMomentCross_transpose μ εY εU).symm hgamma
  dsimp only at heq hnonneg
  linarith

/-- **Proposition 1 (`\label{prop:onestep}`, part 2, excess risk for `γ = 0`)**: when `γ = 0`
and `Σ_yy` is invertible, for any matrix `L'` and `L = Σ_uy Σ_yy⁻¹`,
`𝔼‖ε^u - L' ε^y‖₂² - 𝔼‖ε^u - L ε^y‖₂² = tr((L' - L) Σ_yy (L' - L)ᵀ)`. -/
theorem prop_onestep_ols_excess_risk {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (hInv : IsUnit (secondMoment μ εY))
    (L' : Matrix ι₁ ι₂ ℝ) :
    let L := secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹
    expectedSqNorm μ (fun ω ↦ εU ω - L' *ᵥ εY ω) -
        expectedSqNorm μ (fun ω ↦ εU ω - L *ᵥ εY ω) =
      ((L' - L) * secondMoment μ εY * (L' - L)ᵀ).trace := by
  intro L
  set S_uu := secondMoment μ εU
  set S_uy := secondMomentCross μ εU εY
  set S_yu := secondMomentCross μ εY εU
  set S_yy := secondMoment μ εY
  let _ : Invertible S_yy := hInv.invertible
  have hyySymm : S_yy.IsSymm := secondMoment_isSymm μ εY
  have huy : S_uy = S_yuᵀ := (secondMomentCross_transpose μ εY εU).symm
  have hL_yy : L * S_yy = S_uy := by
    change S_uy * S_yy⁻¹ * S_yy = S_uy
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hLT_yy : S_yy * Lᵀ = S_yu := by
    have hT := congrArg Matrix.transpose hL_yy
    simpa [transpose_mul, hyySymm.eq, huy] using hT
  have hcross_symm : (L * S_yy * L'ᵀ).trace = (L' * S_yy * Lᵀ).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hyySymm.eq,
      Matrix.mul_assoc]
  have hL'_tr : (L' * S_yy * Lᵀ).trace = (L' * S_yu).trace := by
    rw [Matrix.mul_assoc, hLT_yy]
  have hL_tr : (L * S_yy * Lᵀ).trace = (L * S_yu).trace := by
    rw [Matrix.mul_assoc, hLT_yy]
  have hsymm_pair : ∀ K : Matrix ι₁ ι₂ ℝ, (S_uy * Kᵀ).trace = (K * S_yu).trace := by
    intro K
    rw [← trace_transpose, transpose_mul, transpose_transpose, huy, transpose_transpose]
  have hR1 :
      ((L' - L) * S_yy * (L' - L)ᵀ).trace =
        (L' * S_yy * L'ᵀ).trace - (L * S_yy * L'ᵀ).trace -
          ((L' * S_yy * Lᵀ).trace - (L * S_yy * Lᵀ).trace) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.trace_sub]
  rw [expectedSqNorm_sub_mulVec_eq_trace hInt L', expectedSqNorm_sub_mulVec_eq_trace hInt L]
  change (S_uu - L' * S_yu - S_uy * L'ᵀ + L' * S_yy * L'ᵀ).trace -
      (S_uu - L * S_yu - S_uy * Lᵀ + L * S_yy * Lᵀ).trace =
    ((L' - L) * S_yy * (L' - L)ᵀ).trace
  rw [trace_add, trace_sub, trace_sub, trace_add, trace_sub, trace_sub,
    hsymm_pair L', hsymm_pair L, hR1, hcross_symm, hL'_tr, hL_tr]
  linarith

/-- **Proposition 1 (`\label{prop:onestep}`, part 2, global optimality for `γ = 0`)**:
`L = Σ_uy Σ_yy⁻¹` minimizes `𝔼‖ε^u - L' ε^y‖₂²` over all matrices `L'`. -/
theorem prop_onestep_ols_le {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (hInv : IsUnit (secondMoment μ εY))
    (L' : Matrix ι₁ ι₂ ℝ) :
    let L := secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹
    expectedSqNorm μ (fun ω ↦ εU ω - L *ᵥ εY ω) ≤
      expectedSqNorm μ (fun ω ↦ εU ω - L' *ᵥ εY ω) := by
  intro L
  have heq := prop_onestep_ols_excess_risk hInt hInv L'
  have hpsd := (secondMoment_posSemidef hInt.yy).mul_mul_conjTranspose_same (L' - L)
  have htr : 0 ≤ ((L' - L) * secondMoment μ εY * (L' - L)ᵀ).trace := hpsd.trace_nonneg
  dsimp only at heq htr
  linarith

/-- **Proposition 1 (`\label{prop:onestep}`, part 2, Schur complement)**: when `γ = 0` and
`Σ_yy` is invertible, the second moment of `ε^u - L ε^y` equals the Schur complement
`Σ_uu - Σ_uy Σ_yy⁻¹ Σ_yu`, and `𝔼‖ε^u - L ε^y‖₂² = tr(Σ_uu - Σ_uy Σ_yy⁻¹ Σ_yu)`. -/
theorem prop_onestep_schur_complement {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (hInv : IsUnit (secondMoment μ εY)) :
    let L := secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹
    secondMoment μ (fun ω ↦ εU ω - L *ᵥ εY ω) =
      secondMoment μ εU -
        secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ * secondMomentCross μ εY εU ∧
    expectedSqNorm μ (fun ω ↦ εU ω - L *ᵥ εY ω) =
      (secondMoment μ εU -
        secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ * secondMomentCross μ εY εU).trace := by
  intro L
  set S_uu := secondMoment μ εU
  set S_uy := secondMomentCross μ εU εY
  set S_yu := secondMomentCross μ εY εU
  set S_yy := secondMoment μ εY
  let _ : Invertible S_yy := hInv.invertible
  have hyySymm : S_yy.IsSymm := secondMoment_isSymm μ εY
  have huy : S_uy = S_yuᵀ := (secondMomentCross_transpose μ εY εU).symm
  have hL_yy : L * S_yy = S_uy := by
    change S_uy * S_yy⁻¹ * S_yy = S_uy
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hLT_yy : S_yy * Lᵀ = S_yu := by
    have hT := congrArg Matrix.transpose hL_yy
    simpa [transpose_mul, hyySymm.eq, huy] using hT
  have hmom : secondMoment μ (fun ω ↦ εU ω - L *ᵥ εY ω) = S_uu - S_uy * S_yy⁻¹ * S_yu := by
    rw [secondMoment_sub_mulVec hInt L]
    change S_uu - L * S_yu - S_uy * Lᵀ + L * S_yy * Lᵀ = S_uu - S_uy * S_yy⁻¹ * S_yu
    have h3 : L * S_yy * Lᵀ = S_uy * Lᵀ := by rw [hL_yy]
    rw [h3]
    simp only [L]
    abel
  refine ⟨hmom, ?_⟩
  exact (expectedSqNorm_eq_trace_secondMoment (hInt.sub_mulVec L)).trans
    (congrArg Matrix.trace hmom)

/-- Positive semidefiniteness of the Schur complement `Σ_uu - Σ_uy Σ_yy⁻¹ Σ_yu` and `[0, 1]`
bounds on the linearly predictable residual fraction `tr(Σ_uy Σ_yy⁻¹ Σ_yu) / tr(Σ_uu)`. -/
theorem schur_complement_posSemidef_and_predictable_fraction {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (hInv : IsUnit (secondMoment μ εY)) :
    (secondMoment μ εU -
      secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ * secondMomentCross μ εY εU).PosSemidef ∧
    0 ≤ (secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ * secondMomentCross μ εY εU).trace ∧
    (secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ * secondMomentCross μ εY εU).trace ≤
      (secondMoment μ εU).trace := by
  have hyyPd : (secondMoment μ εY).PosDef :=
    ((secondMoment_posSemidef hInt.yy).posDef_iff_isUnit).mpr hInv
  let _ : Invertible (secondMoment μ εY) := hInv.invertible
  have hjointInt :
      ∀ a b : ι₁ ⊕ ι₂,
        Integrable (fun ω ↦ Sum.elim (εU ω) (εY ω) a * Sum.elim (εU ω) (εY ω) b) μ := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · exact hInt.uu a b
    · exact hInt.uy a b
    · simpa [mul_comm] using hInt.uy b a
    · exact hInt.yy a b
  have hjointPsd := secondMoment_posSemidef hjointInt
  rw [secondMoment_sumElim_eq_fromBlocks] at hjointPsd
  have hblock :
      fromBlocks (secondMoment μ εU) (secondMomentCross μ εU εY)
        (secondMomentCross μ εU εY)ᴴ (secondMoment μ εY) =
      fromBlocks (secondMoment μ εU) (secondMomentCross μ εU εY)
        (secondMomentCross μ εY εU) (secondMoment μ εY) := by
    simp [conjTranspose_eq_transpose_of_trivial, secondMomentCross_transpose]
  rw [← hblock] at hjointPsd
  have hschur :
      (secondMoment μ εU -
        secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ *
          (secondMomentCross μ εU εY)ᴴ).PosSemidef :=
    (PosDef.fromBlocks₂₂ (secondMoment μ εU) (secondMomentCross μ εU εY) hyyPd).mp hjointPsd
  simp only [conjTranspose_eq_transpose_of_trivial, secondMomentCross_transpose] at hschur
  have hschur_tr :
      0 ≤ (secondMoment μ εU -
        secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ *
          secondMomentCross μ εY εU).trace :=
    hschur.trace_nonneg
  rw [trace_sub] at hschur_tr
  have hnum_nonneg :
      0 ≤ (secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ *
        secondMomentCross μ εY εU).trace := by
    have h2 := ridge_gain_trace_nonneg (secondMomentCross μ εU εY)
      (secondMomentCross μ εY εU) (secondMoment μ εY)
      (secondMoment_posSemidef hInt.yy) (secondMomentCross_transpose μ εY εU).symm le_rfl
    dsimp only at h2
    simpa [Matrix.mul_assoc] using h2
  exact ⟨hschur, hnum_nonneg, by linarith⟩

/-- When `0 < tr(Σ_uu)` and `Σ_yy` is invertible, the linearly predictable residual fraction
`tr(Σ_uy Σ_yy⁻¹ Σ_yu) / tr(Σ_uu)` lies in `[0, 1]`. -/
theorem predictable_fraction_mem_Icc {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {εU : Ω → ι₁ → ℝ} {εY : Ω → ι₂ → ℝ}
    (hInt : SecondMomentIntegrable μ εU εY)
    (hInv : IsUnit (secondMoment μ εY))
    (huuPos : 0 < (secondMoment μ εU).trace) :
    let ratio :=
      (secondMomentCross μ εU εY * (secondMoment μ εY)⁻¹ * secondMomentCross μ εY εU).trace /
        (secondMoment μ εU).trace
    0 ≤ ratio ∧ ratio ≤ 1 := by
  intro ratio
  obtain ⟨_, hnum, hle⟩ := schur_complement_posSemidef_and_predictable_fraction hInt hInv
  refine ⟨div_nonneg hnum huuPos.le, (div_le_one huuPos).mpr hle⟩

end PropositionOne

section IntendedDomainNonVacuity

private def witnessDeepResidual (b : Bool) : Fin 1 → ℝ :=
  fun _ ↦ if b then 2 else -2

private def witnessShallowResidual (b : Bool) : Fin 1 → ℝ :=
  fun _ ↦ if b then 1 else -1

/-- Concrete intended-domain non-vacuity sanity check: on a two-point probability space
with correlated deep and shallow residuals (`Σ_uu = [4]`, `Σ_uy = [2]`, `Σ_yy = [1]`), ridge
parameter `γ = 1` gives invertible `Σ_yy + γ I = [2]`, gain `L = [1]`, and strict MSE reduction
`𝔼‖ε^u‖₂² = 4 > 1 = 𝔼‖ε^u - L ε^y‖₂²`. -/
theorem intended_domain_nonvacuity_example :
    ∃ (instMS : MeasureSpace Bool) (μ : @Measure Bool instMS.toMeasurableSpace)
      (εU εY : Bool → Fin 1 → ℝ) (gamma : ℝ),
      @IsProbabilityMeasure Bool instMS.toMeasurableSpace μ ∧
      @SecondMomentIntegrable Bool (Fin 1) (Fin 1) instMS μ εU εY ∧
      0 ≤ gamma ∧
      IsUnit (@secondMoment Bool (Fin 1) instMS μ εY +
        gamma • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      @expectedSqNorm Bool (Fin 1) instMS _ μ
        (fun b ↦ εU b -
          (@secondMomentCross Bool (Fin 1) (Fin 1) instMS μ εU εY *
            (@secondMoment Bool (Fin 1) instMS μ εY +
              gamma • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) *ᵥ εY b) <
        @expectedSqNorm Bool (Fin 1) instMS _ μ εU := by
  let instMS : MeasureSpace Bool := { toMeasurableSpace := ⊤, volume := Measure.dirac true }
  let _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  let μ : @Measure Bool instMS.toMeasurableSpace := Measure.dirac true
  have hprob : @IsProbabilityMeasure Bool instMS.toMeasurableSpace μ :=
    Measure.dirac.isProbabilityMeasure
  have hInt : @SecondMomentIntegrable Bool (Fin 1) (Fin 1) instMS μ
      witnessDeepResidual witnessShallowResidual :=
    { uu := fun _ _ ↦ integrable_dirac (by norm_num [witnessDeepResidual])
      uy := fun _ _ ↦ integrable_dirac (by norm_num [witnessDeepResidual, witnessShallowResidual])
      yy := fun _ _ ↦ integrable_dirac (by norm_num [witnessShallowResidual]) }
  have hyy : @secondMoment Bool (Fin 1) instMS μ witnessShallowResidual = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [secondMoment, secondMomentCross, witnessShallowResidual, μ]
  have h2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1) = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hInv : IsUnit
      (@secondMoment Bool (Fin 1) instMS μ witnessShallowResidual +
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hyy, one_smul, h2]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)
  refine ⟨instMS, μ, witnessDeepResidual, witnessShallowResidual, 1,
    hprob, hInt, zero_le_one, hInv, ?_⟩
  have hred := @prop_onestep_ridge_reduction_eq (Fin 1) (Fin 1) _ _ _ Bool instMS μ
    witnessDeepResidual witnessShallowResidual hInt 1 hInv
  dsimp only at hred
  have huy : @secondMomentCross Bool (Fin 1) (Fin 1) instMS μ
      witnessDeepResidual witnessShallowResidual =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [secondMomentCross, witnessDeepResidual, witnessShallowResidual, μ]
  have hyu : @secondMomentCross Bool (Fin 1) (Fin 1) instMS μ
      witnessShallowResidual witnessDeepResidual =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [← @secondMomentCross_transpose Bool (Fin 1) (Fin 1) instMS μ, huy,
      transpose_smul, transpose_one]
  have hM : (@secondMoment Bool (Fin 1) instMS μ witnessShallowResidual +
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hyy, one_smul, h2]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp
  have hpos :
      0 < (@secondMomentCross Bool (Fin 1) (Fin 1) instMS μ
          witnessDeepResidual witnessShallowResidual *
        (@secondMoment Bool (Fin 1) instMS μ witnessShallowResidual +
          (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *
        (@secondMoment Bool (Fin 1) instMS μ witnessShallowResidual +
          (2 * 1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (@secondMoment Bool (Fin 1) instMS μ witnessShallowResidual +
          (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *
        @secondMomentCross Bool (Fin 1) (Fin 1) instMS μ
          witnessShallowResidual witnessDeepResidual).trace := by
    rw [huy, hyu, hM, hyy]
    simp [Matrix.trace, Matrix.diag]
    norm_num
  linarith

end IntendedDomainNonVacuity

end Papers.arxiv_2610_10366
