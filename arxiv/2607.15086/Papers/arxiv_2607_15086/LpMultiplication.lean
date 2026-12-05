module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_15086.BasisSumCost

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# $L^2$ Pointwise Multiplication Realization and Parametrize-Then Gradient Counterexample

Formalization of the pointwise multiplication operator and its domain submodule on
`MeasureTheory.Lp ℂ 2 μ`, a concrete Gaussian counterexample on `Lp ℂ 2 (volume : Measure ℝ)`
showing that omitting the `Q₁` right-slot derivative terms in the parametrize-then basis-sum
cost gradient yields an incorrect Wirtinger derivative whenever $\zeta > 0$, and an unbounded
quadratic-multiplier Gaussian mixture realization on `Lp ℂ 2 (volume : Measure ℝ)`.

## Main declarations

* **$L^2$ multiplication operator and domain submodule**:
  `Papers.arxiv_2607_15086.lpMulOp`,
  `Papers.arxiv_2607_15086.lpMulDomain`,
  `Papers.arxiv_2607_15086.lpMulOp_one`,
  `Papers.arxiv_2607_15086.lpMulOp_add`,
  `Papers.arxiv_2607_15086.lpMulOp_smul`,
  `Papers.arxiv_2607_15086.lpMulOp_const`.
* **Parametrize-then gradient counterexample and Gaussian mixture realization**:
  `Papers.arxiv_2607_15086.paramThen_basisSumCost_grad_mismatch_of_pos`,
  `Papers.arxiv_2607_15086.exists_paramThen_basisSumCost_grad_mismatch`,
  `Papers.arxiv_2607_15086.nonVacuous_lp_residuals`.

## Source correspondence

Corresponds to Section 3.3 of `main.tex`
(`arXiv:2607.15086v1`), under standard Lean axioms.

## Formalization Notes

In `main.tex` (`arXiv:2607.15086v1`), the unified component
Wirtinger gradient display in `\label{sec:sum}` omits the derivatives where
$Q_1(\theta_k^r, \theta^r, \cdot) b(\theta_k^r, \cdot)$ appears in the second argument of the
inner product. For the parametrize-then formulation with $\zeta > 0$, $Q_1$ depends affinely on
$\theta^r$ and produces a nonzero gradient contribution, established on `Lp ℂ 2 volume` by
`paramThen_basisSumCost_grad_mismatch_of_pos` and `exists_paramThen_basisSumCost_grad_mismatch`.
-/

public section

namespace Papers.arxiv_2607_15086

open Complex MeasureTheory
open scoped InnerProductSpace

/-! ### `Lp ℂ 2 volume` Realization and Parametrize-Then Gradient Counterexample -/

section LpRealization

/-- Pointwise multiplication operator on `MeasureTheory.Lp ℂ 2 μ`, returning `0` when the product
does not lie in `L²(μ)`. -/
noncomputable def lpMulOp {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (g : α → ℂ) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  @dite _ (MemLp (fun x ↦ g x * u x) 2 μ) (Classical.propDecidable _)
    (fun h ↦ h.toLp (fun x ↦ g x * u x)) (fun _ ↦ 0)

lemma lpMulOp_def {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (g : α → ℂ) (u : Lp ℂ 2 μ) :
    lpMulOp μ g u =
      @dite _ (MemLp (fun x ↦ g x * u x) 2 μ) (Classical.propDecidable _)
        (fun h ↦ h.toLp (fun x ↦ g x * u x)) (fun _ ↦ 0) := by rfl

lemma lpMulOp_of_memLp {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    {g : α → ℂ} {u : Lp ℂ 2 μ} (h : MemLp (fun x ↦ g x * u x) 2 μ) :
    lpMulOp μ g u = h.toLp (fun x ↦ g x * u x) := by
  classical
  rw [lpMulOp_def]
  convert dite_eq_left h

/-- Submodule of complex-valued multipliers keeping a fixed `u : Lp ℂ 2 μ` in `L²(μ)`. -/
noncomputable def lpMulDomain {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (u : Lp ℂ 2 μ) : Submodule ℂ (α → ℂ) where
  carrier := {g : α → ℂ | MemLp (fun x ↦ g x * u x) 2 μ}
  zero_mem' := (MemLp.zero (p := 2) (μ := μ)).ae_eq (ae_of_all μ fun x ↦ by simp)
  add_mem' {g₁ g₂} h₁ h₂ := (h₁.add h₂).ae_eq (ae_of_all μ fun x ↦ (add_mul _ _ _).symm)
  smul_mem' c {g} hg := (hg.const_mul c).ae_eq (ae_of_all μ fun x ↦ (mul_assoc _ _ _).symm)

lemma lpMulDomain_def {α : Type*} {m : MeasurableSpace α} (μ : Measure α) (u : Lp ℂ 2 μ) :
    (lpMulDomain μ u : Set (α → ℂ)) = {g : α → ℂ | MemLp (fun x ↦ g x * u x) 2 μ} := by rfl

@[simp, grind =] lemma mem_lpMulDomain_iff {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (u : Lp ℂ 2 μ) (g : α → ℂ) :
    g ∈ lpMulDomain μ u ↔ MemLp (fun x ↦ g x * u x) 2 μ := by rfl

lemma one_mem_lpMulDomain {α : Type*} {m : MeasurableSpace α} (μ : Measure α) (u : Lp ℂ 2 μ) :
    (1 : α → ℂ) ∈ lpMulDomain μ u := by
  rw [mem_lpMulDomain_iff]; simpa using Lp.memLp u

@[simp, grind =] lemma lpMulOp_one {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (u : Lp ℂ 2 μ) : lpMulOp μ (1 : α → ℂ) u = u := by
  have hu : MemLp (fun x ↦ (1 : α → ℂ) x * u x) 2 μ := by simpa using Lp.memLp u
  rw [lpMulOp_of_memLp μ hu]; ext1
  exact hu.coeFn_toLp.trans (ae_of_all μ fun x ↦ by simp)

lemma lpMulOp_add {α : Type*} {m : MeasurableSpace α} (μ : Measure α) (u : Lp ℂ 2 μ)
    {g₁ g₂ : α → ℂ} (h₁ : g₁ ∈ lpMulDomain μ u) (h₂ : g₂ ∈ lpMulDomain μ u) :
    lpMulOp μ (g₁ + g₂) u = lpMulOp μ g₁ u + lpMulOp μ g₂ u := by
  have h₁' : MemLp (fun x ↦ g₁ x * u x) 2 μ := (mem_lpMulDomain_iff μ u g₁).mp h₁
  have h₂' : MemLp (fun x ↦ g₂ x * u x) 2 μ := (mem_lpMulDomain_iff μ u g₂).mp h₂
  have h12 : MemLp (fun x ↦ (g₁ + g₂) x * u x) 2 μ :=
    (mem_lpMulDomain_iff μ u (g₁ + g₂)).mp ((lpMulDomain μ u).add_mem h₁ h₂)
  have heq : (fun x ↦ (g₁ + g₂) x * u x) = fun x ↦ g₁ x * u x + g₂ x * u x :=
    funext fun x ↦ add_mul _ _ _
  rw [lpMulOp_of_memLp μ h12, lpMulOp_of_memLp μ h₁', lpMulOp_of_memLp μ h₂', Lp.ext_iff]
  refine h12.coeFn_toLp.trans ?_
  rw [heq]
  exact (h₁'.coeFn_toLp.add h₂'.coeFn_toLp).symm.trans (Lp.coeFn_add (h₁'.toLp _) (h₂'.toLp _)).symm

lemma lpMulOp_smul {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (u : Lp ℂ 2 μ) (c : ℂ) {g : α → ℂ} (hg : g ∈ lpMulDomain μ u) :
    lpMulOp μ (c • g) u = c • lpMulOp μ g u := by
  have hg' : MemLp (fun x ↦ g x * u x) 2 μ := (mem_lpMulDomain_iff μ u g).mp hg
  have hcg : MemLp (fun x ↦ (c • g) x * u x) 2 μ :=
    (mem_lpMulDomain_iff μ u (c • g)).mp ((lpMulDomain μ u).smul_mem c hg)
  have heq : (fun x ↦ (c • g) x * u x) = fun x ↦ c * (g x * u x) :=
    funext fun x ↦ mul_assoc _ _ _
  rw [lpMulOp_of_memLp μ hcg, lpMulOp_of_memLp μ hg', Lp.ext_iff]
  refine hcg.coeFn_toLp.trans ?_
  rw [heq]
  exact (hg'.coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul c (hg'.toLp _)).symm

lemma lpMulOp_const {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    (c : ℂ) (u : Lp ℂ 2 μ) : lpMulOp μ (fun _ ↦ c) u = c • u := by
  have heq : (fun _ : α ↦ c) = c • (1 : α → ℂ) := by ext; simp
  rw [heq, lpMulOp_smul μ u c (one_mem_lpMulDomain μ u), lpMulOp_one]

private lemma memLp_gaussian :
    MemLp (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2))) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  have hfn : (fun x : ℝ ↦ ‖Complex.exp (-((x : ℂ) ^ 2))‖ ^ 2) =
      fun x : ℝ ↦ Real.exp (-2 * x ^ 2) := by
    ext x
    have hre : (-((x : ℂ) ^ 2)).re = -(x ^ 2) := by
      have hcast : -((x : ℂ) ^ 2) = ((-x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [Complex.norm_exp, hre, ← Real.exp_nat_mul, show (2 : ℕ) * -(x ^ 2) = -2 * x ^ 2 by ring]
  rw [hfn]
  simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)

private noncomputable def lpGaussian : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_gaussian.toLp (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2)))

private lemma coeFn_lpGaussian :
    (lpGaussian : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2)) :=
  memLp_gaussian.coeFn_toLp

private lemma lpGaussian_ne_zero : lpGaussian ≠ 0 := by
  intro hzero
  have hae : (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2))) =ᵐ[volume] fun _ ↦ (0 : ℂ) :=
    coeFn_lpGaussian.symm.trans (by rw [hzero]; exact Lp.coeFn_zero ℂ 2 volume)
  have huniv : {x : ℝ | Complex.exp (-((x : ℂ) ^ 2)) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Complex.exp_ne_zero _
  have hnull := ae_iff.mp hae
  rw [huniv, Real.volume_univ] at hnull
  exact ENNReal.top_ne_zero hnull

private lemma neg_sq_mem_lpMulDomain_lpGaussian :
    (fun x : ℝ ↦ -((x : ℂ) ^ 2)) ∈ lpMulDomain volume lpGaussian := by
  rw [mem_lpMulDomain_iff, memLp_two_iff_integrable_sq_norm]
  · have hbound : ∀ᵐ x : ℝ ∂volume,
        ‖-((x : ℂ) ^ 2) * (lpGaussian : ℝ → ℂ) x‖ ^ 2 ≤ 2 * Real.exp (-x ^ 2) := by
      filter_upwards [coeFn_lpGaussian] with x hx
      rw [hx, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have hre : (-((x : ℂ) ^ 2)).re = -(x ^ 2) := by
        have hcast : -((x : ℂ) ^ 2) = ((-x ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.ofReal_re]
      rw [Complex.norm_exp, hre, ← Real.exp_nat_mul]
      have hs := Real.sum_le_exp_of_nonneg (sq_nonneg x) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one] at hs
      have hpoly : (x ^ 2) ^ 2 / 2 ≤ Real.exp (x ^ 2) := by linarith [sq_nonneg x]
      have hexp : Real.exp (x ^ 2) * Real.exp (-(2 * x ^ 2)) = Real.exp (-x ^ 2) := by
        rw [← Real.exp_add, show x ^ 2 + -(2 * x ^ 2) = -x ^ 2 by ring]
      calc (x ^ 2) ^ 2 * Real.exp ((2 : ℕ) * -(x ^ 2))
          = (x ^ 2) ^ 2 * Real.exp (-(2 * x ^ 2)) := by
            rw [show ((2 : ℕ) : ℝ) * -(x ^ 2) = -(2 * x ^ 2) by norm_num]
        _ ≤ (2 * Real.exp (x ^ 2)) * Real.exp (-(2 * x ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
        _ = 2 * Real.exp (-x ^ 2) := by rw [mul_assoc, hexp]
    refine Integrable.mono'
      (by simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul 2)
      ((((continuous_ofReal.pow 2).neg.aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable lpGaussian)).norm.pow 2) ?_
    · filter_upwards [hbound] with x hx
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
  · exact ((continuous_ofReal.pow 2).neg.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable lpGaussian)

private noncomputable def lpExpBasis (ϑ : EuclideanSpace ℂ (Fin 1)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.exp (ϑ 0) • lpGaussian

private lemma hasFDerivAt_lpExpBasis (ϑ : EuclideanSpace ℂ (Fin 1)) :
    HasFDerivAt lpExpBasis
      ((Complex.exp (ϑ 0) • (PiLp.proj 2 (fun _ : Fin 1 ↦ ℂ) 0 :
        EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ)).smulRight lpGaussian) ϑ :=
  (HasFDerivAt.cexp (PiLp.proj 2 (fun _ : Fin 1 ↦ ℂ) 0 :
    EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ).hasFDerivAt).smul_const lpGaussian

private lemma fderiv_lpExpBasis (ϑ Δ : EuclideanSpace ℂ (Fin 1)) :
    fderiv ℂ lpExpBasis ϑ Δ = ∑ j : Fin 1, Δ j • lpMulOp volume (fun _ ↦ 1) (lpExpBasis ϑ) := by
  rw [(hasFDerivAt_lpExpBasis ϑ).fderiv]
  simp only [Fin.sum_univ_one, ContinuousLinearMap.smulRight_apply,
    smul_apply, PiLp.proj_apply, smul_eq_mul, lpMulOp_const, one_smul, lpExpBasis]
  rw [mul_comm (Complex.exp (ϑ 0)) (Δ 0), mul_smul]

/-- For every `ζ > 0`, there exists a single-summand (`L = 1`) Gaussian parametrization on
`Lp ℂ 2 (volume : Measure ℝ)` satisfying the parametrize-then basis-sum hypotheses for which the
right-slot `Q₂`-only sum differs from the Wirtinger derivative of the squared residual cost. -/
theorem paramThen_basisSumCost_grad_mismatch_of_pos {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (b : EuclideanSpace ℂ (Fin 1) → Lp ℂ 2 (volume : Measure ℝ))
      (f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (v : Fin 1 → ℝ → ℂ) (φ : EuclideanSpace ℂ (Fin 1) → ℝ → ℝ → ℂ)
      (θ_k θ : Fin 1 → EuclideanSpace ℂ (Fin 1)) (δ : EuclideanSpace ℂ (Fin 1)),
      (∀ ϑ, DifferentiableAt ℂ b ϑ) ∧
      (∀ ϑ Δ, fderiv ℂ b ϑ Δ = ∑ j : Fin 1, Δ j • lpMulOp volume (v j) (b ϑ)) ∧
      (∀ t θ', f t (basisSumAnsatz b θ') =
        ∑ l : Fin 1, lpMulOp volume (φ (θ' l) t) (b (θ' l))) ∧
      (∀ ϑ, optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz b) f ζ 1 0 θ_k (Function.update θ 0 ϑ) =
        ∑ l : Fin 1,
          (lpMulOp volume (optDiscrSumFactor₁ v φ ζ 1 0 (θ_k l) (Function.update θ 0 ϑ l))
            (b (θ_k l)) +
           lpMulOp volume (optDiscrSumFactor₂ v φ ζ 1 0 (θ_k l) (Function.update θ 0 ϑ l))
            (b (Function.update θ 0 ϑ l)))) ∧
      TauCeti.wirtingerDeriv
        (fun ϑ ↦
          (residualCost (optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz b) f ζ 1 0 θ_k)
            (Function.update θ 0 ϑ) : ℂ))
        (θ 0) δ ≠
        ∑ l' : Fin 1,
          (TauCeti.wirtingerDeriv
            (fun ϑ ↦
              ⟪lpMulOp volume (optDiscrSumFactor₁ v φ ζ 1 0 (θ_k l') (Function.update θ 0 ϑ l'))
                  (b (θ_k l')),
                lpMulOp volume (optDiscrSumFactor₂ v φ ζ 1 0 (θ_k 0) ϑ) (b ϑ)⟫_ℂ)
            (θ 0) δ +
           TauCeti.wirtingerDeriv
            (fun ϑ ↦
              ⟪lpMulOp volume (optDiscrSumFactor₂ v φ ζ 1 0 (θ_k l') (Function.update θ 0 ϑ l'))
                  (b (Function.update θ 0 ϑ l')),
                lpMulOp volume (optDiscrSumFactor₂ v φ ζ 1 0 (θ_k 0) ϑ) (b ϑ)⟫_ℂ)
            (θ 0) δ) := by
  let f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun _ u ↦ u
  let v : Fin 1 → ℝ → ℂ := fun _ _ ↦ 1
  let φ : EuclideanSpace ℂ (Fin 1) → ℝ → ℝ → ℂ := fun _ _ _ ↦ 1
  let θ_k : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
  let θ : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
  let δ : EuclideanSpace ℂ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℂ)
  let proj0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℂ) 0
  have hb_diff : ∀ ϑ, DifferentiableAt ℂ lpExpBasis ϑ :=
    fun ϑ ↦ (hasFDerivAt_lpExpBasis ϑ).differentiableAt
  have hf_cond : ∀ t θ', f t (basisSumAnsatz lpExpBasis θ') =
      ∑ l : Fin 1, lpMulOp volume (φ (θ' l) t) (lpExpBasis (θ' l)) := fun t θ' ↦ by
    simp [f, φ, basisSumAnsatz_apply, lpMulOp_const]
  let Q₁ := optDiscrSumFactor₁ v φ ζ 1 0
  let Q₂ := optDiscrSumFactor₂ v φ ζ 1 0
  have hres : ∀ ϑ,
      optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz lpExpBasis) f ζ 1 0 θ_k (Function.update θ 0 ϑ) =
        ∑ l : Fin 1,
          (lpMulOp volume (Q₁ (θ_k l) (Function.update θ 0 ϑ l)) (lpExpBasis (θ_k l)) +
           lpMulOp volume (Q₂ (θ_k l) (Function.update θ 0 ϑ l))
             (lpExpBasis (Function.update θ 0 ϑ l))) :=
    fun ϑ ↦ optDiscrResidual_basisSum_eq (lpMulDomain volume)
      (fun ϑ g₁ g₂ h₁ h₂ ↦ lpMulOp_add volume (lpExpBasis ϑ) h₁ h₂)
      (fun ϑ c g hg ↦ lpMulOp_smul volume (lpExpBasis ϑ) c hg)
      ζ 1 0 θ_k (Function.update θ 0 ϑ) (fun _ ↦ hb_diff _) (fun _ ↦ hb_diff _)
      fderiv_lpExpBasis (fun _ _ ↦ one_mem_lpMulDomain volume _)
      (fun _ _ ↦ one_mem_lpMulDomain volume _) (fun _ ↦ one_mem_lpMulDomain volume _)
      (fun _ ↦ one_mem_lpMulDomain volume _) (hf_cond 0 θ_k) (hf_cond 1 (Function.update θ 0 ϑ))
  have hQ₁_fun : ∀ ϑ, lpMulOp volume (Q₁ (θ_k 0) ϑ) (lpExpBasis (θ_k 0)) =
      ((ζ : ℂ) * (ϑ 0 - 1)) • lpGaussian := fun ϑ ↦ by
    have hb0 : lpExpBasis (θ_k 0) = lpGaussian := by simp [lpExpBasis, θ_k]
    have hq : Q₁ (θ_k 0) ϑ = fun _ ↦ (ζ : ℂ) * (ϑ 0 - 1) := by
      ext x; simp [Q₁, optDiscrSumFactor₁_def, θ_k, v, φ]
    rw [hb0, hq, lpMulOp_const]
  have hQ₂_fun : ∀ ϑ, lpMulOp volume (Q₂ (θ_k 0) ϑ) (lpExpBasis ϑ) =
      (((1 - ζ : ℝ) : ℂ) * (ϑ 0 - 1) * Complex.exp (ϑ 0)) • lpGaussian := fun ϑ ↦ by
    have hq : Q₂ (θ_k 0) ϑ = fun _ ↦ ((1 - ζ : ℝ) : ℂ) * (ϑ 0 - 1) := by
      ext x; simp [Q₂, optDiscrSumFactor₂_def, θ_k, v, φ]
    rw [hq, lpMulOp_const]
    simp only [lpExpBasis, smul_smul, mul_assoc]
  have h₁_has : HasFDerivAt (fun ϑ ↦ lpMulOp volume (Q₁ (θ_k 0) ϑ) (lpExpBasis (θ_k 0)))
      (((ζ : ℂ) • proj0).smulRight lpGaussian) (θ 0) := by
    rw [show (fun ϑ ↦ lpMulOp volume (Q₁ (θ_k 0) ϑ) (lpExpBasis (θ_k 0))) =
        fun ϑ ↦ ((ζ : ℂ) * (ϑ 0 - 1)) • lpGaussian from funext hQ₁_fun]
    exact ((proj0.hasFDerivAt.sub_const 1).const_mul (ζ : ℂ)).smul_const lpGaussian
  have h₂_has : HasFDerivAt (fun ϑ ↦ lpMulOp volume (Q₂ (θ_k 0) ϑ) (lpExpBasis ϑ))
      (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) (θ 0) := by
    rw [show (fun ϑ ↦ lpMulOp volume (Q₂ (θ_k 0) ϑ) (lpExpBasis ϑ)) =
        fun ϑ ↦ (((1 - ζ : ℝ) : ℂ) * ((ϑ 0 - 1) * Complex.exp (ϑ 0))) • lpGaussian from
      funext fun ϑ ↦ by rw [hQ₂_fun ϑ, mul_assoc]]
    have hprod : HasFDerivAt (fun ϑ : EuclideanSpace ℂ (Fin 1) ↦
        (ϑ 0 - 1) * Complex.exp (ϑ 0)) (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ) (θ 0) := by
      refine ((proj0.hasFDerivAt.sub_const 1).mul (HasFDerivAt.cexp proj0.hasFDerivAt)).congr_fderiv
        ?_
      have hp0 : proj0 (θ 0) = 0 := rfl
      ext x; simp [hp0]
    simpa using (hprod.const_mul ((1 - ζ : ℝ) : ℂ)).smul_const lpGaussian
  refine ⟨lpExpBasis, f, v, φ, θ_k, θ, δ, hb_diff, fderiv_lpExpBasis, hf_cond, hres, ?_⟩
  have htrue := wirtingerDeriv_basisSumCost_component_eq_inner (0 : Fin 1) hres
    h₁_has.differentiableAt h₂_has.differentiableAt δ
  have hδ0 : δ 0 = 1 := PiLp.single_eq_same (p := 2) (β := fun _ : Fin 1 ↦ ℂ) 0 1
  have hleft_val :
      TauCeti.wirtingerDeriv
        (fun ϑ ↦ (residualCost (optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz lpExpBasis) f ζ 1 0 θ_k)
          (Function.update θ 0 ϑ) : ℂ)) (θ 0) δ = -(ζ : ℂ) * (‖lpGaussian‖ ^ 2 : ℂ) := by
    rw [htrue, Fin.sum_univ_one, Fin.sum_univ_two, h₁_has.fderiv, h₂_has.fderiv]
    simp only [basisSumTerm_zero, basisSumTerm_one, zero_apply, inner_zero_right, add_zero,
      ContinuousLinearMap.smulRight_apply, smul_apply, proj0, PiLp.proj_apply, hδ0, smul_eq_mul,
      mul_one]
    rw [hQ₁_fun (θ 0), hQ₂_fun (θ 0), ← inner_add_left, ← add_smul]
    have hcoeff : (ζ : ℂ) * ((θ 0) 0 - 1) +
        ((1 - ζ : ℝ) : ℂ) * ((θ 0) 0 - 1) * Complex.exp ((θ 0) 0) = -1 := by
      have hθ0 : (θ 0) 0 = 0 := rfl
      rw [hθ0]
      simp only [zero_sub, mul_neg, mul_one, Complex.exp_zero, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    rw [hcoeff, neg_one_smul, inner_neg_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), neg_mul]
    rfl
  have hwrong_val :
      ∑ l' : Fin 1,
        (TauCeti.wirtingerDeriv
          (fun ϑ ↦
            ⟪lpMulOp volume (Q₁ (θ_k l') (Function.update θ 0 ϑ l')) (lpExpBasis (θ_k l')),
              lpMulOp volume (Q₂ (θ_k 0) ϑ) (lpExpBasis ϑ)⟫_ℂ)
          (θ 0) δ +
         TauCeti.wirtingerDeriv
          (fun ϑ ↦
            ⟪lpMulOp volume (Q₂ (θ_k l') (Function.update θ 0 ϑ l'))
                (lpExpBasis (Function.update θ 0 ϑ l')),
              lpMulOp volume (Q₂ (θ_k 0) ϑ) (lpExpBasis ϑ)⟫_ℂ)
          (θ 0) δ) = 0 := by
    rw [Fin.sum_univ_one]
    simp_rw [Function.update_self]
    rw [wirtingerDeriv_inner_of_differentiableAt h₁_has.differentiableAt h₂_has.differentiableAt δ,
      wirtingerDeriv_inner_of_differentiableAt h₂_has.differentiableAt h₂_has.differentiableAt δ,
      h₂_has.fderiv]
    simp only [zero_apply, inner_zero_right, add_zero]
  rw [hleft_val, hwrong_val]
  have hnorm_ne : (‖lpGaussian‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr lpGaussian_ne_zero)
  exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hζ.ne')) hnorm_ne

/-- Concrete `L = 1, ζ = 1` counterexample on `Lp ℂ 2 (volume : Measure ℝ)` showing that
omitting the `Q₁` gradient terms in the parametrize-then formulation disagrees with the
Wirtinger derivative of the squared residual cost. -/
theorem exists_paramThen_basisSumCost_grad_mismatch :
    ∃ (b : EuclideanSpace ℂ (Fin 1) → Lp ℂ 2 (volume : Measure ℝ))
      (f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (v : Fin 1 → ℝ → ℂ) (φ : EuclideanSpace ℂ (Fin 1) → ℝ → ℝ → ℂ)
      (θ_k θ : Fin 1 → EuclideanSpace ℂ (Fin 1)) (δ : EuclideanSpace ℂ (Fin 1)),
      (∀ ϑ, DifferentiableAt ℂ b ϑ) ∧
      (∀ ϑ Δ, fderiv ℂ b ϑ Δ = ∑ j : Fin 1, Δ j • lpMulOp volume (v j) (b ϑ)) ∧
      (∀ t θ', f t (basisSumAnsatz b θ') =
        ∑ l : Fin 1, lpMulOp volume (φ (θ' l) t) (b (θ' l))) ∧
      (∀ ϑ, optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz b) f 1 1 0 θ_k (Function.update θ 0 ϑ) =
        ∑ l : Fin 1,
          (lpMulOp volume (optDiscrSumFactor₁ v φ 1 1 0 (θ_k l) (Function.update θ 0 ϑ l))
            (b (θ_k l)) +
           lpMulOp volume (optDiscrSumFactor₂ v φ 1 1 0 (θ_k l) (Function.update θ 0 ϑ l))
            (b (Function.update θ 0 ϑ l)))) ∧
      TauCeti.wirtingerDeriv
        (fun ϑ ↦
          (residualCost (optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz b) f 1 1 0 θ_k)
            (Function.update θ 0 ϑ) : ℂ))
        (θ 0) δ ≠
        ∑ l' : Fin 1,
          (TauCeti.wirtingerDeriv
            (fun ϑ ↦
              ⟪lpMulOp volume (optDiscrSumFactor₁ v φ 1 1 0 (θ_k l') (Function.update θ 0 ϑ l'))
                  (b (θ_k l')),
                lpMulOp volume (optDiscrSumFactor₂ v φ 1 1 0 (θ_k 0) ϑ) (b ϑ)⟫_ℂ)
            (θ 0) δ +
           TauCeti.wirtingerDeriv
            (fun ϑ ↦
              ⟪lpMulOp volume (optDiscrSumFactor₂ v φ 1 1 0 (θ_k l') (Function.update θ 0 ϑ l'))
                  (b (Function.update θ 0 ϑ l')),
                lpMulOp volume (optDiscrSumFactor₂ v φ 1 1 0 (θ_k 0) ϑ) (b ϑ)⟫_ℂ)
            (θ 0) δ) :=
  paramThen_basisSumCost_grad_mismatch_of_pos one_pos

/-- Existence of a nonzero Gaussian state on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` with
unbounded quadratic multiplier `x ↦ -x ^ 2` and a two-term Gaussian mixture ansatz satisfying
the discretize-then and parametrize-then basis-sum decompositions and initialization
stationarity. -/
theorem nonVacuous_lp_residuals :
    ∃ (ψ₀ : Lp ℂ 2 (volume : Measure ℝ))
      (b : EuclideanSpace ℂ (Fin 1) → Lp ℂ 2 (volume : Measure ℝ))
      (f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (v : Fin 1 → ℝ → ℂ) (φ : EuclideanSpace ℂ (Fin 1) → ℝ → ℝ → ℂ)
      (θ_k : Fin 2 → EuclideanSpace ℂ (Fin 1)) (δ : EuclideanSpace ℂ (Fin 1)),
      ψ₀ ≠ 0 ∧ b 0 = ψ₀ ∧
      IsResidualMinStep (fun ϑ ↦ discrOptResidual (basisSumAnsatz b) f (1 / 2) 0 0 θ_k ϑ)
        Set.univ θ_k ∧
      (∀ ϑ, discrOptResidual (basisSumAnsatz b) f (1 / 2) 1 0 θ_k ϑ =
        ∑ l : Fin 2,
          (lpMulOp volume (discrOptSumFactor₁ φ (1 / 2) 1 0 (θ_k l) (ϑ l)) (b (θ_k l)) +
           lpMulOp volume (discrOptSumFactor₂ φ (1 / 2) 1 0 (θ_k l) (ϑ l)) (b (ϑ l)))) ∧
      (∀ ϑ, optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz b) f (1 / 2) 1 0 θ_k ϑ =
        ∑ l : Fin 2,
          (lpMulOp volume (optDiscrSumFactor₁ v φ (1 / 2) 1 0 (θ_k l) (ϑ l)) (b (θ_k l)) +
           lpMulOp volume (optDiscrSumFactor₂ v φ (1 / 2) 1 0 (θ_k l) (ϑ l)) (b (ϑ l)))) ∧
      TauCeti.wirtingerDeriv (fun ϑ ↦ (initCost ψ₀ b ϑ : ℂ)) 0 δ = 0 := by
  let negXSq : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ 2)
  let φ : EuclideanSpace ℂ (Fin 1) → ℝ → ℝ → ℂ := fun _ _ ↦ negXSq
  let f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun _ u ↦ lpMulOp volume negXSq u
  let v : Fin 1 → ℝ → ℂ := fun _ _ ↦ 1
  let θ_k : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
  let δ : EuclideanSpace ℂ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℂ)
  have hb_diff : ∀ ϑ, DifferentiableAt ℂ lpExpBasis ϑ :=
    fun ϑ ↦ (hasFDerivAt_lpExpBasis ϑ).differentiableAt
  have hmem_negXSq : ∀ ϑ, negXSq ∈ lpMulDomain volume (lpExpBasis ϑ) := fun ϑ ↦ by
    rw [mem_lpMulDomain_iff, memLp_two_iff_integrable_sq_norm]
    · have hmem : MemLp (fun x : ℝ ↦ -((x : ℂ) ^ 2) * (lpGaussian : ℝ → ℂ) x) 2 volume :=
        (mem_lpMulDomain_iff volume lpGaussian _).mp neg_sq_mem_lpMulDomain_lpGaussian
      have hmul := hmem.const_mul (Complex.exp (ϑ 0))
      refine ((memLp_two_iff_integrable_sq_norm hmul.aestronglyMeasurable).mp hmul).congr ?_
      filter_upwards [Lp.coeFn_smul (Complex.exp (ϑ 0)) lpGaussian] with x hx
      simp only [lpExpBasis, hx, Pi.smul_apply, smul_eq_mul, negXSq]
      rw [mul_left_comm]
    · exact ((continuous_ofReal.pow 2).neg.aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (lpExpBasis ϑ))
  have hf_cond : ∀ t (θ' : Fin 2 → EuclideanSpace ℂ (Fin 1)),
      f t (basisSumAnsatz lpExpBasis θ') =
        ∑ l : Fin 2, lpMulOp volume (φ (θ' l) t) (lpExpBasis (θ' l)) := fun t θ' ↦ by
    have h0 : MemLp (fun x : ℝ ↦ negXSq x * (lpExpBasis (θ' 0) : ℝ → ℂ) x) 2 volume :=
      (mem_lpMulDomain_iff volume _ _).mp (hmem_negXSq (θ' 0))
    have h1 : MemLp (fun x : ℝ ↦ negXSq x * (lpExpBasis (θ' 1) : ℝ → ℂ) x) 2 volume :=
      (mem_lpMulDomain_iff volume _ _).mp (hmem_negXSq (θ' 1))
    have hbas : basisSumAnsatz lpExpBasis θ' = lpExpBasis (θ' 0) + lpExpBasis (θ' 1) := by
      simp [basisSumAnsatz_apply, Fin.sum_univ_two]
    have hsum : MemLp (fun x : ℝ ↦ negXSq x * ((basisSumAnsatz lpExpBasis θ' :
        Lp ℂ 2 volume) : ℝ → ℂ) x) 2 volume := by
      have heq : (fun x : ℝ ↦ negXSq x * ((basisSumAnsatz lpExpBasis θ' :
          Lp ℂ 2 volume) : ℝ → ℂ) x) =ᵐ[volume]
          fun x ↦ negXSq x * (lpExpBasis (θ' 0) : ℝ → ℂ) x +
            negXSq x * (lpExpBasis (θ' 1) : ℝ → ℂ) x := by
        filter_upwards [Lp.coeFn_add (lpExpBasis (θ' 0)) (lpExpBasis (θ' 1))] with x hx
        rw [hbas, hx, Pi.add_apply, mul_add]
      exact (h0.add h1).ae_eq heq.symm
    dsimp only [f, φ]
    rw [lpMulOp_of_memLp volume hsum, Fin.sum_univ_two,
      lpMulOp_of_memLp volume h0, lpMulOp_of_memLp volume h1, Lp.ext_iff]
    refine (hsum.coeFn_toLp.trans ?_).trans (Lp.coeFn_add (h0.toLp _) (h1.toLp _)).symm
    filter_upwards [Lp.coeFn_add (lpExpBasis (θ' 0)) (lpExpBasis (θ' 1)),
      h0.coeFn_toLp, h1.coeFn_toLp] with x hxb hx0 hx1
    rw [hbas, hxb, Pi.add_apply, mul_add, ← hx0, ← hx1]
    rfl
  refine ⟨lpGaussian, lpExpBasis, f, v, φ, θ_k, δ, lpGaussian_ne_zero,
    by simp [lpExpBasis], ?_, ?_, ?_, ?_⟩
  · refine isResidualMinStep_of_eq_zero (Set.mem_univ θ_k) ?_
    rw [discrOptResidual_zero_step, sub_self]
  · intro ϑ
    exact discrOptResidual_basisSum_eq (lpMulDomain volume)
      (fun ϑ ↦ ⟨one_mem_lpMulDomain volume _, lpMulOp_one volume _⟩)
      (fun ϑ g₁ g₂ h₁ h₂ ↦ lpMulOp_add volume (lpExpBasis ϑ) h₁ h₂)
      (fun ϑ c g hg ↦ lpMulOp_smul volume (lpExpBasis ϑ) c hg)
      (1 / 2) 1 0 θ_k ϑ (fun _ ↦ hmem_negXSq _) (fun _ ↦ hmem_negXSq _)
      (hf_cond 0 θ_k) (hf_cond 1 ϑ)
  · intro ϑ
    exact optDiscrResidual_basisSum_eq (lpMulDomain volume)
      (fun ϑ g₁ g₂ h₁ h₂ ↦ lpMulOp_add volume (lpExpBasis ϑ) h₁ h₂)
      (fun ϑ c g hg ↦ lpMulOp_smul volume (lpExpBasis ϑ) c hg)
      (1 / 2) 1 0 θ_k ϑ (fun _ ↦ hb_diff _) (fun _ ↦ hb_diff _) fderiv_lpExpBasis
      (fun _ _ ↦ one_mem_lpMulDomain volume _) (fun _ _ ↦ one_mem_lpMulDomain volume _)
      (fun _ ↦ hmem_negXSq _) (fun _ ↦ hmem_negXSq _) (hf_cond 0 θ_k) (hf_cond 1 ϑ)
  · rw [wirtingerDeriv_initCost lpGaussian (hb_diff 0) δ]; simp [lpExpBasis]

end LpRealization

end Papers.arxiv_2607_15086
