module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Vladimirov, "Discover the GLM and
   pseudo-Lagrangian equations of fluid dynamics on four pages", arXiv:2601.13237 (v1),
   https://arxiv.org/abs/2601.13237. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_13237/README.md.
-/

public import Papers.arxiv_2601_13237.EnsembleAverage
public import Papers.arxiv_2601_13237.SemiLagrangian

/-!
# General Lagrangian Mean (GLM) Governing Equations

Formalizes the GLM mean-motion identities, pseudomomentum decomposition, and exact averaged
governing equations of Section 4 of V. A. Vladimirov, *"Discover the GLM and pseudo-Lagrangian
equations of fluid dynamics on four pages"* (`arXiv:2601.13237v1`):
- Equality of Lagrangian and mean-coordinate ensemble averages (`ensembleAvg_lagrangian_eq_ref`,
  `\eqref{average}`), zero-mean displacement split (`ensembleAvgVec_actualFromDisp_eq_self`,
  `\eqref{split-alpha}`), and mean velocity consistency (`ensembleAvg_uPull_eq_uBar`,
  `\eqref{assign}`).
- Pseudomomentum decomposition `Π̄_i = -⟨ξ̃_{k,i} D̄ ξ̃_k⟩ = Ū_i + Ā_{ik} ū_k`
  (`glmPseudomomentum_eq_barU_add_barA`, `\eqref{Euler=GLM}`).
- Exact GLM momentum equation (`GLMMomentumEqs`, `glmMomentumEqs_of_repairedSemiLagrangian`,
  `\eqref{Euler=GLM}`) — holding unmodified because `⟨ū_k D̄ ξ̃_k⟩ = ū_k D̄ ⟨ξ̃_k⟩ = 0` — and exact
  GLM continuity equations in both `η_{ki}^ξ` and `ξ̃_{k,m} (I + ∇ξ̃)^{-1}_{mi}` forms
  (`GLMContinuityEqs`, `GLMContinuityInvEqs`, `glmContinuityEqs_of_semiLagrangian`,
  `glmContinuityEqs_iff_inv`, `\eqref{cont-av}`).

## Main declarations

* `ensembleAvg_lagrangian_eq_ref`, `ensembleAvgVec_actualFromDisp_eq_self`,
  `ensembleAvg_uPull_eq_uBar`: coordinate-invariance of the mean position (`\eqref{average}`) and
  mean velocity (`\eqref{assign}`).
* `glmPseudomomentum`, `glmBarU`, `glmBarA`, `glmPseudomomentum_eq_barU_add_barA`: GLM
  pseudomomentum vector and its decomposition (`\eqref{Euler=GLM}`).
* `GLMMomentumEqs`, `glmMomentumEqs_of_repairedSemiLagrangian`: exact GLM momentum equations
  (`\eqref{Euler=GLM}`).
* `GLMContinuityEqs`, `GLMContinuityInvEqs`, `glmContinuityEqs_of_semiLagrangian`,
  `glmContinuityEqs_iff_inv`: exact GLM continuity equations (`\eqref{cont-av}`).

## Source correspondence

* `main.tex` (`arXiv:2601.13237v1`), Section 4:
  - `\label{assign}`, `\label{split-alpha}`: mean motion and zero-mean
    Lagrangian displacements.
  - `\label{Euler=GLM}`: `glmPseudomomentum_eq_barU_add_barA`, `GLMMomentumEqs`,
    `glmMomentumEqs_of_repairedSemiLagrangian`.
  - `\label{cont-av}`: `GLMContinuityEqs`, `GLMContinuityInvEqs`,
    `glmContinuityEqs_of_semiLagrangian`, `glmContinuityEqs_iff_inv`.

## Formalization Notes

None for Section 4: the missing term `(uHat_k D_hat ξ_k)_{,i}` in Section 3's `\eqref{Euler-full}`
averages identically to zero under `uHat = ū` (independent of `α`) and `⟨ξ̃⟩ = 0`, so
`\eqref{Euler=GLM}` holds unmodified (see `README.md#formalization-notes`).
-/

public section

open PaperLib
open MeasureTheory Filter
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2601_13237

/-! ### Mean motion identities (`\eqref{assign}`, `\eqref{average}`, `\eqref{split-alpha}`) -/

/-- Equality of the Lagrangian ensemble average `∫ x(X, t, α) dμ(α)` and the mean-coordinate
ensemble average `∫ x(x̄, t, α) dμ(α)` (`\eqref{average}`), since `x̄(X, t)` and `X(x̄, t)` do not
depend on the ensemble parameter `α`. -/
theorem ensembleAvg_lagrangian_eq_ref {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {xAct : Ω → VectorField} {xBar xBarInv : VectorField}
    (hRef_left : ∀ X s, xBarInv (xBar X s) s = X) (X : Coord3) (t : ℝ) :
    ensembleAvgVec μ xAct X t =
      ensembleAvgVec μ (fun ω ↦ inducedActualToRef (xAct ω) xBarInv) (xBar X t) t := by
  ext i
  simp only [ensembleAvgVec_apply, inducedActualToRef_apply, hRef_left X t]

/-- Under the zero-mean displacement split `x(x̄, t, α) = x̄ + ξ̃(x̄, t, α)` with `⟨ξ̃⟩ = 0`
(`\eqref{split-alpha}`), the ensemble average of the actual position equals `x̄`
(`\eqref{average}`). -/
theorem ensembleAvgVec_actualFromDisp_eq_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {xi : Ω → VectorField} {xbar : Coord3} {t : ℝ}
    (hxi_int : ∀ i : Fin 3, Integrable (fun ω ↦ xi ω xbar t i) μ)
    (hxi_zero : ensembleAvgVec μ xi xbar t = 0) :
    ensembleAvgVec μ (fun ω ↦ actualFromDisp (xi ω)) xbar t = xbar := by
  ext i
  have hzero_i : ∫ ω, xi ω xbar t i ∂μ = 0 := by
    simpa [ensembleAvgVec_apply] using congrArg (fun v : Coord3 ↦ v i) hxi_zero
  simp only [ensembleAvgVec_apply, actualFromDisp_apply, PiLp.add_apply]
  rw [integral_add (integrable_const (xbar i)) (hxi_int i), integral_const, probReal_univ,
    one_smul, hzero_i, add_zero]

/-- Under `u_i^ξ = ū_i + D̄ ξ̃_i` (`\eqref{mat-der1}`) and `⟨ξ̃⟩ = 0` (`\eqref{split-alpha}`), the
ensemble average of the pulled-back fluid velocity `⟨u^ξ⟩` equals the mean velocity `ū`
(`\eqref{assign}`). -/
theorem ensembleAvg_uPull_eq_uBar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {uBar : VectorField} {uPull xi : Ω → VectorField}
    {xbar : Coord3} {t : ℝ}
    (huPull_eq : ∀ i : Fin 3, ∀ ω,
      uPull ω xbar t i = uBar xbar t i + materialDeriv uBar (fun y s ↦ xi ω y s i) xbar t)
    (hT_int : ∀ i : Fin 3, Integrable (fun ω ↦ partialT (fun y s ↦ xi ω y s i) xbar t) μ)
    (hX_int : ∀ i k : Fin 3, Integrable (fun ω ↦ partialX k (fun y s ↦ xi ω y s i) xbar t) μ)
    (hT_comm : ∀ i : Fin 3,
      partialT (ensembleAvg μ (fun ω y s ↦ xi ω y s i)) xbar t =
        ensembleAvg μ (fun ω ↦ partialT (fun y s ↦ xi ω y s i)) xbar t)
    (hX_comm : ∀ i k : Fin 3,
      partialX k (ensembleAvg μ (fun ω y s ↦ xi ω y s i)) xbar t =
        ensembleAvg μ (fun ω ↦ partialX k (fun y s ↦ xi ω y s i)) xbar t)
    (hxi_zero : ∀ y s, ensembleAvgVec μ xi y s = 0) :
    ensembleAvgVec μ uPull xbar t = uBar xbar t := by
  ext i
  have hmean_zero : ensembleAvg μ (fun ω y s ↦ xi ω y s i) = fun _ _ ↦ 0 := by
    funext y s
    simpa [ensembleAvg_apply, ensembleAvgVec_apply] using
      congrArg (fun v : Coord3 ↦ v i) (hxi_zero y s)
  have hD_avg : ensembleAvg μ (fun ω ↦ materialDeriv uBar (fun y s ↦ xi ω y s i)) xbar t = 0 := by
    rw [← materialDeriv_ensembleAvg (hT_int i) (hX_int i) (hT_comm i) (hX_comm i), hmean_zero]
    simp [materialDeriv_def]
  have hD_int : Integrable (fun ω ↦ materialDeriv uBar (fun y s ↦ xi ω y s i) xbar t) μ := by
    have hfn : (fun ω ↦ materialDeriv uBar (fun y s ↦ xi ω y s i) xbar t) =
        fun ω ↦ partialT (fun y s ↦ xi ω y s i) xbar t +
          ∑ k : Fin 3, uBar xbar t k * partialX k (fun y s ↦ xi ω y s i) xbar t := by
      funext ω
      rw [materialDeriv_def]
    rw [hfn]
    exact (hT_int i).add
      (integrable_finsetSum Finset.univ fun k _ ↦ (hX_int i k).const_mul (uBar xbar t k))
  rw [ensembleAvgVec_apply]
  have hcongr : (fun ω ↦ uPull ω xbar t i) =
      fun ω ↦ uBar xbar t i + materialDeriv uBar (fun y s ↦ xi ω y s i) xbar t :=
    funext (huPull_eq i)
  rw [hcongr, integral_add (integrable_const (uBar xbar t i)) hD_int, integral_const,
    probReal_univ, one_smul]
  rw [← ensembleAvg_apply μ (fun ω ↦ materialDeriv uBar (fun y s ↦ xi ω y s i)) xbar t,
    hD_avg, add_zero]

/-! ### GLM pseudomomentum and its decomposition (`\eqref{Euler=GLM}`) -/

/-- GLM pseudomomentum vector `Π̄_i = -⟨ξ̃_{k,i} D̄ ξ̃_k⟩ = ⟨Π_i⟩` (`\eqref{Euler=GLM}`). -/
noncomputable def glmPseudomomentum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) : Coord3 :=
  ensembleAvgVec μ (fun ω ↦ pseudomomentum uBar (xi ω)) xbar t

@[simp]
theorem glmPseudomomentum_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) (i : Fin 3) :
    glmPseudomomentum μ uBar xi xbar t i =
      ∫ ω, -∑ k : Fin 3, partialX i (fun y s ↦ xi ω y s k) xbar t *
        materialDeriv uBar (fun y s ↦ xi ω y s k) xbar t ∂μ := by
  simp only [glmPseudomomentum, ensembleAvgVec_apply, pseudomomentum_apply]

theorem glmPseudomomentum_eq_ensembleAvg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) (i : Fin 3) :
    glmPseudomomentum μ uBar xi xbar t i =
      ensembleAvg μ (fun ω y s ↦ pseudomomentum uBar (xi ω) y s i) xbar t := by
  rw [glmPseudomomentum, ensembleAvgVec_apply, ensembleAvg_apply]

/-- Intrinsic wave vector `Ū_i = -⟨∑_m ξ̃_{m,i} ξ̃_{m,t}⟩` (`\eqref{Euler=GLM}`). -/
noncomputable def glmBarU {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) : Coord3 :=
  WithLp.toLp 2 fun i ↦
    -ensembleAvg μ
      (fun ω y s ↦ ∑ m : Fin 3,
        partialX i (fun z r ↦ xi ω z r m) y s * partialT (fun z r ↦ xi ω z r m) y s) xbar t

@[simp]
theorem glmBarU_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) (i : Fin 3) :
    glmBarU μ xi xbar t i =
      -ensembleAvg μ
        (fun ω y s ↦ ∑ m : Fin 3,
          partialX i (fun z r ↦ xi ω z r m) y s * partialT (fun z r ↦ xi ω z r m) y s)
        xbar t := (rfl)

/-- Wave distortion tensor `Ā_{ik} = -⟨∑_m ξ̃_{m,i} ξ̃_{m,k}⟩` (`\eqref{Euler=GLM}`). -/
noncomputable def glmBarA {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k ↦
    -ensembleAvg μ
      (fun ω y s ↦ ∑ m : Fin 3,
        partialX i (fun z r ↦ xi ω z r m) y s * partialX k (fun z r ↦ xi ω z r m) y s) xbar t

@[simp]
theorem glmBarA_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) (i k : Fin 3) :
    glmBarA μ xi xbar t i k =
      -ensembleAvg μ
        (fun ω y s ↦ ∑ m : Fin 3,
          partialX i (fun z r ↦ xi ω z r m) y s * partialX k (fun z r ↦ xi ω z r m) y s)
        xbar t := (rfl)

/-- Decomposition of the GLM pseudomomentum vector (`\eqref{Euler=GLM}`):
`Π̄_i = -⟨ξ̃_{m,i} D̄ ξ̃_m⟩ = Ū_i + ∑_k Ā_{ik} ū_k`. -/
theorem glmPseudomomentum_eq_barU_add_barA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {uBar : VectorField} {xi : Ω → VectorField} {xbar : Coord3} {t : ℝ} (i : Fin 3)
    (hUT_int : ∀ m : Fin 3, Integrable
      (fun ω ↦ partialX i (fun z r ↦ xi ω z r m) xbar t *
        partialT (fun z r ↦ xi ω z r m) xbar t) μ)
    (hXX_int : ∀ m k : Fin 3, Integrable
      (fun ω ↦ partialX i (fun z r ↦ xi ω z r m) xbar t *
        partialX k (fun z r ↦ xi ω z r m) xbar t) μ) :
    glmPseudomomentum μ uBar xi xbar t i =
      glmBarU μ xi xbar t i + ∑ k : Fin 3, glmBarA μ xi xbar t i k * uBar xbar t k := by
  have hsum_UT : Integrable (fun ω ↦ ∑ m : Fin 3,
      partialX i (fun z r ↦ xi ω z r m) xbar t * partialT (fun z r ↦ xi ω z r m) xbar t) μ :=
    integrable_finsetSum Finset.univ fun m _ ↦ hUT_int m
  have hsum_XX : ∀ k : Fin 3, Integrable (fun ω ↦ ∑ m : Fin 3,
      partialX i (fun z r ↦ xi ω z r m) xbar t * partialX k (fun z r ↦ xi ω z r m) xbar t) μ :=
    fun k ↦ integrable_finsetSum Finset.univ fun m _ ↦ hXX_int m k
  have hexpand : ∀ ω,
      (-∑ m : Fin 3, partialX i (fun y s ↦ xi ω y s m) xbar t *
          materialDeriv uBar (fun y s ↦ xi ω y s m) xbar t) =
        -(∑ m : Fin 3, partialX i (fun z r ↦ xi ω z r m) xbar t *
            partialT (fun z r ↦ xi ω z r m) xbar t) +
          ∑ k : Fin 3, (-(∑ m : Fin 3, partialX i (fun z r ↦ xi ω z r m) xbar t *
            partialX k (fun z r ↦ xi ω z r m) xbar t)) * uBar xbar t k := by
    intro ω
    simp_rw [materialDeriv_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hmul : (∑ x : Fin 3, ∑ y : Fin 3,
        partialX i (fun z r ↦ xi ω z r y) xbar t *
          (uBar xbar t x * partialX x (fun z r ↦ xi ω z r y) xbar t)) =
        ∑ k : Fin 3, (∑ m : Fin 3, partialX i (fun z r ↦ xi ω z r m) xbar t *
          partialX k (fun z r ↦ xi ω z r m) xbar t) * uBar xbar t k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hmul]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  rw [glmPseudomomentum_apply]
  simp_rw [hexpand]
  have hneg_UT : Integrable (fun ω ↦ -∑ m : Fin 3,
      partialX i (fun z r ↦ xi ω z r m) xbar t * partialT (fun z r ↦ xi ω z r m) xbar t) μ :=
    hsum_UT.neg
  have hneg_XX : ∀ k : Fin 3, Integrable (fun ω ↦ (-∑ m : Fin 3,
      partialX i (fun z r ↦ xi ω z r m) xbar t * partialX k (fun z r ↦ xi ω z r m) xbar t) *
        uBar xbar t k) μ :=
    fun k ↦ (hsum_XX k).neg.mul_const (uBar xbar t k)
  rw [integral_add hneg_UT (integrable_finsetSum Finset.univ fun k _ ↦ hneg_XX k),
    integral_neg, integral_finsetSum Finset.univ (fun k _ ↦ hneg_XX k)]
  simp only [glmBarU_apply, glmBarA_apply, ensembleAvg_apply, integral_mul_const, integral_neg]

/-! ### Exact GLM momentum equations (`\eqref{Euler=GLM}`) -/

/-- Exact GLM momentum equations (`\eqref{Euler=GLM}`):
`D̄ (ū_i - Π̄_i) + ū_{k,i} (ū_k - Π̄_k) = -⟨p^*_{,i}⟩`. -/
def GLMMomentumEqs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (pStar : Ω → ScalarField)
    (xbar : Coord3) (t : ℝ) : Prop :=
  ∀ i : Fin 3,
    materialDeriv uBar (fun y s ↦ uBar y s i - glmPseudomomentum μ uBar xi y s i) xbar t +
      (∑ k : Fin 3, partialX i (fun y s ↦ uBar y s k) xbar t *
        (uBar xbar t k - glmPseudomomentum μ uBar xi xbar t k)) =
      -ensembleAvg μ (fun ω ↦ partialX i (pStar ω)) xbar t

theorem glmMomentumEqs_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (pStar : Ω → ScalarField)
    (xbar : Coord3) (t : ℝ) :
    GLMMomentumEqs μ uBar xi pStar xbar t ↔
      ∀ i : Fin 3,
        materialDeriv uBar (fun y s ↦ uBar y s i - glmPseudomomentum μ uBar xi y s i) xbar t +
          (∑ k : Fin 3, partialX i (fun y s ↦ uBar y s k) xbar t *
            (uBar xbar t k - glmPseudomomentum μ uBar xi xbar t k)) =
          -ensembleAvg μ (fun ω ↦ partialX i (pStar ω)) xbar t :=
  Iff.rfl

/-- Ensemble averaging `RepairedSemiLagrangianMomentumEqs` with `uHat = ū` and zero-mean
displacements `⟨ξ̃⟩ = 0` (`\eqref{split-alpha}`) eliminates all terms linear in `ξ̃` — including the
missing Section 3 gradient `⟨(ū_k D̄ ξ̃_k)_{,i}⟩ = (ū_k D̄ ⟨ξ̃_k⟩)_{,i} = 0` — and yields the exact
GLM momentum equations `GLMMomentumEqs` (`\eqref{Euler=GLM}`). -/
theorem glmMomentumEqs_of_repairedSemiLagrangian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {uBar : VectorField} {xi : Ω → VectorField} {pStar : Ω → ScalarField}
    {xbar : Coord3} {t : ℝ}
    (hRep : ∀ᵐ ω ∂μ, RepairedSemiLagrangianMomentumEqs uBar (xi ω) (pStar ω) xbar t)
    (hxi_zero : ∀ y s, ensembleAvgVec μ xi y s = 0)
    (hDxi_int : ∀ k : Fin 3, ∀ᶠ q in 𝓝 (xbar, t),
      Integrable (fun ω ↦ materialDeriv uBar (fun z r ↦ xi ω z r k) q.1 q.2) μ)
    (hDxi_comm : ∀ k : Fin 3, ∀ᶠ q in 𝓝 (xbar, t),
      ensembleAvg μ (fun ω ↦ materialDeriv uBar (fun z r ↦ xi ω z r k)) q.1 q.2 =
        materialDeriv uBar (ensembleAvg μ (fun ω z r ↦ xi ω z r k)) q.1 q.2)
    (hD2xi_int : ∀ i : Fin 3, Integrable
      (fun ω ↦ materialDeriv uBar (fun y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s)
        xbar t) μ)
    (hD2xi_comm : ∀ i : Fin 3,
      ensembleAvg μ
        (fun ω ↦ materialDeriv uBar (fun y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s))
        xbar t =
        materialDeriv uBar
          (ensembleAvg μ (fun ω y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s)) xbar t)
    (hxiX_int : ∀ k i : Fin 3, Integrable
      (fun ω ↦ partialX i (fun y s ↦ xi ω y s k) xbar t) μ)
    (hxiX_comm : ∀ k i : Fin 3,
      ensembleAvg μ (fun ω ↦ partialX i (fun y s ↦ xi ω y s k)) xbar t =
        partialX i (ensembleAvg μ (fun ω y s ↦ xi ω y s k)) xbar t)
    (hPi_int : ∀ k : Fin 3, ∀ᶠ q in 𝓝 (xbar, t),
      Integrable (fun ω ↦ pseudomomentum uBar (xi ω) q.1 q.2 k) μ)
    (hDPi_int : ∀ i : Fin 3, Integrable
      (fun ω ↦ materialDeriv uBar (fun y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i)
        xbar t) μ)
    (hDPi_comm : ∀ i : Fin 3,
      ensembleAvg μ
        (fun ω ↦ materialDeriv uBar (fun y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i))
        xbar t =
        materialDeriv uBar
          (ensembleAvg μ (fun ω y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i)) xbar t)
    (hGrad_int : ∀ i : Fin 3, Integrable
      (fun ω ↦ partialX i (fun y s ↦ ∑ k : Fin 3, uBar y s k *
        materialDeriv uBar (fun z r ↦ xi ω z r k) y s) xbar t) μ)
    (hGrad_comm : ∀ i : Fin 3,
      ensembleAvg μ
        (fun ω ↦ partialX i (fun y s ↦ ∑ k : Fin 3, uBar y s k *
          materialDeriv uBar (fun z r ↦ xi ω z r k) y s)) xbar t =
        partialX i
          (ensembleAvg μ (fun ω y s ↦ ∑ k : Fin 3, uBar y s k *
            materialDeriv uBar (fun z r ↦ xi ω z r k) y s)) xbar t) :
    GLMMomentumEqs μ uBar xi pStar xbar t := by
  rw [glmMomentumEqs_iff]
  intro i
  have ht_cont : ContinuousAt (fun s : ℝ ↦ (xbar, s)) t :=
    continuousAt_const.prodMk continuousAt_id
  have hx_cont : ContinuousAt (fun y : Coord3 ↦ (y, t)) xbar :=
    continuousAt_id.prodMk continuousAt_const
  have hmean_zero : ∀ k : Fin 3, ensembleAvg μ (fun ω y s ↦ xi ω y s k) = fun _ _ ↦ 0 := by
    intro k
    funext y s
    simpa [ensembleAvg_apply, ensembleAvgVec_apply] using
      congrArg (fun v : Coord3 ↦ v k) (hxi_zero y s)
  have hDxi_zero_ev : ∀ k : Fin 3, ∀ᶠ q in 𝓝 (xbar, t),
      ensembleAvg μ (fun ω ↦ materialDeriv uBar (fun z r ↦ xi ω z r k)) q.1 q.2 = 0 := by
    intro k
    filter_upwards [hDxi_comm k] with q hq
    rw [hq, hmean_zero k]
    simp [materialDeriv_def]
  have f1_int : Integrable
      (fun ω ↦ materialDeriv uBar (fun y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s)
        xbar t) μ := hD2xi_int i
  have hterm1 : ∫ ω,
      materialDeriv uBar (fun y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s) xbar t ∂μ =
      0 := by
    rw [← ensembleAvg_apply μ
      (fun ω ↦ materialDeriv uBar (fun y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s))
      xbar t, hD2xi_comm i, materialDeriv_def]
    have ht0 : partialT
        (ensembleAvg μ (fun ω y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s)) xbar t = 0 := by
      rw [partialT_def]
      have hev : (fun s ↦ ensembleAvg μ
          (fun ω y r ↦ materialDeriv uBar (fun z τ ↦ xi ω z τ i) y r) xbar s) =ᶠ[𝓝 t]
          fun _ ↦ 0 := ht_cont.eventually (hDxi_zero_ev i)
      rw [hev.deriv_eq, deriv_const]
    have hx0 : ∀ m : Fin 3, partialX m
        (ensembleAvg μ (fun ω y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s)) xbar t = 0 := by
      intro m
      rw [partialX_def]
      have hev : (fun y ↦ ensembleAvg μ
          (fun ω z r ↦ materialDeriv uBar (fun w τ ↦ xi ω w τ i) z r) y t) =ᶠ[𝓝 xbar]
          fun _ ↦ 0 := hx_cont.eventually (hDxi_zero_ev i)
      rw [Curvilinear.partialDeriv_congr_eventuallyEq hev m, Curvilinear.partialDeriv_const]
    rw [ht0]
    simp_rw [hx0, mul_zero, Finset.sum_const_zero, add_zero]
  have f2_int : Integrable (fun ω ↦ ∑ k : Fin 3,
      partialX i (fun y s ↦ xi ω y s k) xbar t *
        materialDeriv uBar (fun y s ↦ uBar y s k) xbar t) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (hxiX_int k i).mul_const (materialDeriv uBar (fun y s ↦ uBar y s k) xbar t)
  have hterm2 : ∫ ω, (∑ k : Fin 3,
      partialX i (fun y s ↦ xi ω y s k) xbar t *
        materialDeriv uBar (fun y s ↦ uBar y s k) xbar t) ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (hxiX_int k i).mul_const (materialDeriv uBar (fun y s ↦ uBar y s k) xbar t)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_mul_const]
    have hx0 : ∫ ω, partialX i (fun y s ↦ xi ω y s k) xbar t ∂μ = 0 := by
      rw [← ensembleAvg_apply μ (fun ω ↦ partialX i (fun y s ↦ xi ω y s k)) xbar t,
        hxiX_comm k i, hmean_zero k]
      simp
    rw [hx0, zero_mul]
  have huPi_ev : ∀ᶠ q in 𝓝 (xbar, t),
      ensembleAvg μ (fun ω y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i) q.1 q.2 =
        uBar q.1 q.2 i - glmPseudomomentum μ uBar xi q.1 q.2 i := by
    filter_upwards [hPi_int i] with q hq
    rw [ensembleAvg_sub (integrable_const (uBar q.1 q.2 i)) hq, ensembleAvg_const,
      ← glmPseudomomentum_eq_ensembleAvg]
  have f3_int : Integrable
      (fun ω ↦ materialDeriv uBar (fun y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i)
        xbar t) μ := hDPi_int i
  have hterm3 : ∫ ω,
      materialDeriv uBar (fun y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i) xbar t ∂μ =
      materialDeriv uBar (fun y s ↦ uBar y s i - glmPseudomomentum μ uBar xi y s i) xbar t := by
    rw [← ensembleAvg_apply μ
      (fun ω ↦ materialDeriv uBar (fun y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i))
      xbar t, hDPi_comm i, materialDeriv_def, materialDeriv_def]
    have hT_eq : partialT
        (ensembleAvg μ (fun ω y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i)) xbar t =
        partialT (fun y s ↦ uBar y s i - glmPseudomomentum μ uBar xi y s i) xbar t := by
      rw [partialT_def, partialT_def]
      have hev_t : (fun s ↦ ensembleAvg μ
          (fun ω y r ↦ uBar y r i - pseudomomentum uBar (xi ω) y r i) xbar s) =ᶠ[𝓝 t]
          fun s ↦ uBar xbar s i - glmPseudomomentum μ uBar xi xbar s i :=
        ht_cont.eventually huPi_ev
      exact hev_t.deriv_eq
    have hX_eq : ∀ m : Fin 3, partialX m
        (ensembleAvg μ (fun ω y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i)) xbar t =
        partialX m (fun y s ↦ uBar y s i - glmPseudomomentum μ uBar xi y s i) xbar t := by
      intro m
      rw [partialX_def, partialX_def]
      have hev_x : (fun y ↦ ensembleAvg μ
          (fun ω z s ↦ uBar z s i - pseudomomentum uBar (xi ω) z s i) y t) =ᶠ[𝓝 xbar]
          fun y ↦ uBar y t i - glmPseudomomentum μ uBar xi y t i :=
        hx_cont.eventually huPi_ev
      exact Curvilinear.partialDeriv_congr_eventuallyEq hev_x m
    rw [hT_eq]
    simp_rw [hX_eq]
  have hPi_int_at : ∀ k : Fin 3, Integrable (fun ω ↦ pseudomomentum uBar (xi ω) xbar t k) μ :=
    fun k ↦ (hPi_int k).self_of_nhds
  have f4_term_int : ∀ k : Fin 3, Integrable (fun ω ↦
      partialX i (fun y s ↦ uBar y s k) xbar t *
        (uBar xbar t k - pseudomomentum uBar (xi ω) xbar t k)) μ := fun k ↦ by
    have hsub : Integrable (fun ω ↦ uBar xbar t k - pseudomomentum uBar (xi ω) xbar t k) μ := by
      simpa only [sub_eq_add_neg] using
        (integrable_const (uBar xbar t k)).fun_add (hPi_int_at k).fun_neg
    exact hsub.const_mul (partialX i (fun y s ↦ uBar y s k) xbar t)
  have f4_int : Integrable (fun ω ↦ ∑ k : Fin 3,
      partialX i (fun y s ↦ uBar y s k) xbar t *
        (uBar xbar t k - pseudomomentum uBar (xi ω) xbar t k)) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ f4_term_int k
  have hterm4 : ∫ ω, (∑ k : Fin 3,
      partialX i (fun y s ↦ uBar y s k) xbar t *
        (uBar xbar t k - pseudomomentum uBar (xi ω) xbar t k)) ∂μ =
      ∑ k : Fin 3, partialX i (fun y s ↦ uBar y s k) xbar t *
        (uBar xbar t k - glmPseudomomentum μ uBar xi xbar t k) := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ f4_term_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul,
      integral_sub (integrable_const (uBar xbar t k)) (hPi_int_at k),
      integral_const, probReal_univ, one_smul,
      ← ensembleAvg_apply μ (fun ω y s ↦ pseudomomentum uBar (xi ω) y s k) xbar t,
      ← glmPseudomomentum_eq_ensembleAvg]
  have f5_int : Integrable
      (fun ω ↦ partialX i (fun y s ↦ ∑ k : Fin 3, uBar y s k *
        materialDeriv uBar (fun z r ↦ xi ω z r k) y s) xbar t) μ := hGrad_int i
  have hterm5 : ∫ ω, partialX i (fun y s ↦ ∑ k : Fin 3, uBar y s k *
      materialDeriv uBar (fun z r ↦ xi ω z r k) y s) xbar t ∂μ = 0 := by
    rw [← ensembleAvg_apply μ
      (fun ω ↦ partialX i (fun y s ↦ ∑ k : Fin 3, uBar y s k *
        materialDeriv uBar (fun z r ↦ xi ω z r k) y s)) xbar t, hGrad_comm i, partialX_def]
    have hall_int : ∀ᶠ y in 𝓝 xbar, ∀ k : Fin 3,
        Integrable (fun ω ↦ materialDeriv uBar (fun z r ↦ xi ω z r k) y t) μ :=
      eventually_all.mpr fun k ↦ hx_cont.eventually (hDxi_int k)
    have hall_zero : ∀ᶠ y in 𝓝 xbar, ∀ k : Fin 3,
        ensembleAvg μ (fun ω ↦ materialDeriv uBar (fun z r ↦ xi ω z r k)) y t = 0 :=
      eventually_all.mpr fun k ↦ hx_cont.eventually (hDxi_zero_ev k)
    have hev : (fun y ↦ ensembleAvg μ (fun ω z s ↦ ∑ k : Fin 3, uBar z s k *
        materialDeriv uBar (fun w r ↦ xi ω w r k) z s) y t) =ᶠ[𝓝 xbar] fun _ ↦ 0 := by
      filter_upwards [hall_int, hall_zero] with y hy_int hy_zero
      rw [ensembleAvg_finset_sum Finset.univ (fun k _ ↦ (hy_int k).const_mul (uBar y t k))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ensembleAvg_const_mul μ (fun z s ↦ uBar z s k)
        (fun ω ↦ materialDeriv uBar (fun w r ↦ xi ω w r k)) y t, hy_zero k, mul_zero]
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hev i, Curvilinear.partialDeriv_const]
  have hae : (fun ω ↦ -partialX i (pStar ω) xbar t) =ᵐ[μ] fun ω ↦
      materialDeriv uBar (fun y s ↦ materialDeriv uBar (fun z r ↦ xi ω z r i) y s) xbar t +
        (∑ k : Fin 3, partialX i (fun y s ↦ xi ω y s k) xbar t *
          materialDeriv uBar (fun y s ↦ uBar y s k) xbar t) +
        materialDeriv uBar (fun y s ↦ uBar y s i - pseudomomentum uBar (xi ω) y s i) xbar t +
        (∑ k : Fin 3, partialX i (fun y s ↦ uBar y s k) xbar t *
          (uBar xbar t k - pseudomomentum uBar (xi ω) xbar t k)) +
        partialX i (fun y s ↦ ∑ k : Fin 3, uBar y s k *
          materialDeriv uBar (fun z r ↦ xi ω z r k) y s) xbar t := by
    filter_upwards [hRep] with ω hω
    exact ((repairedSemiLagrangianMomentumEqs_iff uBar (xi ω) (pStar ω) xbar t).mp hω i).symm
  have hrhs : -ensembleAvg μ (fun ω ↦ partialX i (pStar ω)) xbar t =
      ∫ ω, -partialX i (pStar ω) xbar t ∂μ := by
    rw [ensembleAvg_apply, integral_neg]
  have f12_int := f1_int.fun_add f2_int
  have f123_int := f12_int.fun_add f3_int
  have f1234_int := f123_int.fun_add f4_int
  rw [hrhs, integral_congr_ae hae, integral_add f1234_int f5_int,
    integral_add f123_int f4_int, integral_add f12_int f3_int,
    integral_add f1_int f2_int, hterm1, hterm2, hterm3, hterm4, hterm5]
  ring

/-! ### Exact GLM continuity equations (`\eqref{cont-av}`) -/

/-- Exact GLM continuity equation in backward-displacement form (`\eqref{cont-av}`, first equality):
`ū_{i,i} = -⟨(D̄ ξ̃_{i,k}) η_{ki}^ξ⟩`. -/
def GLMContinuityEqs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi eta : Ω → VectorField) (xbar : Coord3) (t : ℝ) : Prop :=
  ∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t =
    -ensembleAvg μ (fun ω y s ↦
      ∑ k : Fin 3, ∑ i : Fin 3,
        materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) y s *
          xiPullback (xi ω) (etaMatrixEntry (eta ω) k i) y s) xbar t

theorem glmContinuityEqs_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi eta : Ω → VectorField) (xbar : Coord3) (t : ℝ) :
    GLMContinuityEqs μ uBar xi eta xbar t ↔
      ∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t =
        -ensembleAvg μ (fun ω y s ↦
          ∑ k : Fin 3, ∑ i : Fin 3,
            materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) y s *
              xiPullback (xi ω) (etaMatrixEntry (eta ω) k i) y s) xbar t :=
  Iff.rfl

/-- Exact GLM continuity equation in inverse-Jacobian form (`\eqref{cont-av}`, second equality):
`ū_{i,i} = ⟨(D̄ ξ̃_{i,k}) ξ̃_{k,m} {δ_{mi} + ξ̃_{m,i}}^{-1}⟩`. -/
def GLMContinuityInvEqs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) : Prop :=
  ∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t =
    ensembleAvg μ (fun ω y s ↦
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
        materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) y s *
          partialX m (fun z r ↦ xi ω z r k) y s *
          (spatialJacobian (actualFromDisp (xi ω)) y s)⁻¹ m i) xbar t

theorem glmContinuityInvEqs_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (uBar : VectorField) (xi : Ω → VectorField) (xbar : Coord3) (t : ℝ) :
    GLMContinuityInvEqs μ uBar xi xbar t ↔
      ∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t =
        ensembleAvg μ (fun ω y s ↦
          ∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
            materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) y s *
              partialX m (fun z r ↦ xi ω z r k) y s *
              (spatialJacobian (actualFromDisp (xi ω)) y s)⁻¹ m i) xbar t :=
  Iff.rfl

/-- Ensemble averaging `SemiLagrangianContinuityEqs` under `uHat = ū` and `⟨ξ̃⟩ = 0`
(`\eqref{split-alpha}`) eliminates `-⟨D̄ ξ̃_{i,i}⟩ = -D̄ ⟨ξ̃_{i,i}⟩ = 0` and yields
`GLMContinuityEqs` (`\eqref{cont-av}`). -/
theorem glmContinuityEqs_of_semiLagrangian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {uBar : VectorField} {xi eta : Ω → VectorField} {xbar : Coord3} {t : ℝ}
    (hCont : ∀ᵐ ω ∂μ, SemiLagrangianContinuityEqs uBar (xi ω) (eta ω) xbar t)
    (hxi_zero : ∀ y s, ensembleAvgVec μ xi y s = 0)
    (hDdiv_int : ∀ i : Fin 3, Integrable
      (fun ω ↦ materialDeriv uBar (fun z r ↦ partialX i (fun w τ ↦ xi ω w τ i) z r) xbar t) μ)
    (hDdiv_comm : ∀ i : Fin 3,
      ensembleAvg μ
        (fun ω ↦ materialDeriv uBar (fun z r ↦ partialX i (fun w τ ↦ xi ω w τ i) z r)) xbar t =
        materialDeriv uBar
          (ensembleAvg μ (fun ω z r ↦ partialX i (fun w τ ↦ xi ω w τ i) z r)) xbar t)
    (hxiX_comm : ∀ i : Fin 3, ∀ y s,
      ensembleAvg μ (fun ω z r ↦ partialX i (fun w τ ↦ xi ω w τ i) z r) y s =
        partialX i (ensembleAvg μ (fun ω w τ ↦ xi ω w τ i)) y s)
    (hQuad_int : Integrable (fun ω ↦ ∑ k : Fin 3, ∑ i : Fin 3,
      xiPullback (xi ω) (etaMatrixEntry (eta ω) k i) xbar t *
        materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) xbar t) μ) :
    GLMContinuityEqs μ uBar xi eta xbar t := by
  rw [GLMContinuityEqs]
  have hlin_int : Integrable (fun ω ↦ ∑ i : Fin 3,
      materialDeriv uBar (fun z r ↦ partialX i (fun w τ ↦ xi ω w τ i) z r) xbar t) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hDdiv_int i
  have hlin_zero : ∫ ω, (∑ i : Fin 3,
      materialDeriv uBar (fun z r ↦ partialX i (fun w τ ↦ xi ω w τ i) z r) xbar t) ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hDdiv_int i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← ensembleAvg_apply μ
      (fun ω ↦ materialDeriv uBar (fun z r ↦ partialX i (fun w τ ↦ xi ω w τ i) z r)) xbar t,
      hDdiv_comm i]
    have hmean_i : ensembleAvg μ (fun ω w τ ↦ xi ω w τ i) = fun _ _ ↦ 0 := by
      funext w τ
      simpa [ensembleAvg_apply, ensembleAvgVec_apply] using
        congrArg (fun v : Coord3 ↦ v i) (hxi_zero w τ)
    have hdx_zero : ensembleAvg μ (fun ω z r ↦ partialX i (fun w τ ↦ xi ω w τ i) z r) =
        fun _ _ ↦ 0 := by
      funext y s
      rw [hxiX_comm i y s, hmean_i]
      simp
    rw [hdx_zero]
    simp [materialDeriv_def]
  have hae : (fun _ : Ω ↦ ∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t) =ᵐ[μ]
      fun ω ↦ (-∑ i : Fin 3,
          materialDeriv uBar (fun y s ↦ partialX i (fun z r ↦ xi ω z r i) y s) xbar t) -
        ∑ k : Fin 3, ∑ i : Fin 3,
          xiPullback (xi ω) (etaMatrixEntry (eta ω) k i) xbar t *
            materialDeriv uBar (fun y s ↦ partialX k (fun z r ↦ xi ω z r i) y s) xbar t := by
    filter_upwards [hCont] with ω hω
    exact (semiLagrangianContinuityEqs_iff uBar (xi ω) (eta ω) xbar t).mp hω
  have hconst : ∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t =
      ∫ _ : Ω, (∑ i : Fin 3, partialX i (fun y s ↦ uBar y s i) xbar t) ∂μ := by
    rw [integral_const, probReal_univ, one_smul]
  have hneg_lin_int : Integrable (fun ω ↦ -∑ i : Fin 3,
      materialDeriv uBar (fun y s ↦ partialX i (fun z r ↦ xi ω z r i) y s) xbar t) μ :=
    hlin_int.neg
  rw [hconst, integral_congr_ae hae, integral_sub hneg_lin_int hQuad_int, integral_neg,
    hlin_zero, neg_zero, zero_sub, ensembleAvg_apply]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Equivalence of the two forms of the exact GLM continuity equation (`\eqref{cont-av}`):
`GLMContinuityEqs` (`-⟨(D̄ ξ̃_{i,k}) η_{ki}^ξ⟩`) and `GLMContinuityInvEqs`
(`⟨(D̄ ξ̃_{i,k}) ξ̃_{k,m} (I + ∇ξ̃)^{-1}_{mi}⟩`). -/
theorem glmContinuityEqs_iff_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {uBar : VectorField} {xi eta : Ω → VectorField} {xbar : Coord3} {t : ℝ}
    (hxi : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun y ↦ xi ω y t) xbar)
    (heta : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun y ↦ eta ω y t) (xbar + xi ω xbar t))
    (hLeft : ∀ᵐ ω ∂μ, ∀ᶠ y in 𝓝 xbar, refFromDisp (eta ω) (actualFromDisp (xi ω) y t) t = y) :
    GLMContinuityEqs μ uBar xi eta xbar t ↔ GLMContinuityInvEqs μ uBar xi xbar t := by
  rw [GLMContinuityEqs, GLMContinuityInvEqs, ensembleAvg_apply, ensembleAvg_apply, ← integral_neg]
  have hae : (fun ω ↦ -(∑ k : Fin 3, ∑ i : Fin 3,
        materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) xbar t *
          xiPullback (xi ω) (etaMatrixEntry (eta ω) k i) xbar t)) =ᵐ[μ]
      fun ω ↦ ∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
        materialDeriv uBar (fun z r ↦ partialX k (fun w τ ↦ xi ω w τ i) z r) xbar t *
          partialX m (fun z r ↦ xi ω z r k) xbar t *
          (spatialJacobian (actualFromDisp (xi ω)) xbar t)⁻¹ m i := by
    filter_upwards [hxi, heta, hLeft] with ω hxi_ω heta_ω hL_ω
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [etaMatrixEntry_pullback_eq hxi_ω heta_ω hL_ω k i, mul_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [integral_congr_ae hae]

end Papers.arxiv_2601_13237
