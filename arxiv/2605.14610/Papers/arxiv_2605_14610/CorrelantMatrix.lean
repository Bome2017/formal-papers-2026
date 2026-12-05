module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Zabolotnii, "Parametrically Adaptive
   Transition Polynomial: a Signed-Parity Continuous-alpha Extension of Kunchenko Stochastic
   Polynomials", arXiv:2605.14610 (v5), https://arxiv.org/abs/2605.14610v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2605_14610.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Centered Correlant Matrix, Exponent Separation, and Positive Definiteness

Formalization of Kunchenko's generalized stochastic polynomial, the matrix of centered correlants
$\mathbf{F}_S$, the polynomial body $\Delta_S = \det \mathbf{F}_S$, optimal normal-equation
weights $\vec h^* = \mathbf{F}_S^{-1}\vec b$, and the structural non-degeneracy theorems of
`arXiv:2605.14610v5` (§2.2, §3.4–3.5):

- Generalized stochastic polynomial `stochasticPolynomial` ($\eta_S(\xi)$), basis expectations
  `basisExpectation` ($\Psi_i$), cross-expectations `basisCrossExpectation` ($\Psi_{ij}$),
  centered correlant matrix `correlantMatrix` ($\mathbf{F}_S$), symmetry, variance quadratic
  form `variance_stochasticPolynomial`, and Cramér–Rao / Cauchy–Schwarz optimality of
  $\vec h^* = \mathbf{F}_S^{-1}\vec b$ (`varianceReductionCoeff_pos_and_le_one`).
- Theorem 3.2 (`patpExponent_sub_factor`, `patpExponent_eq_iff`, `patpExponent_ne_of_mem_Icc`):
  exact quadratic factorization of $p_i(\alpha) - p_j(\alpha)$, proving $\alpha = 1/2$ is the
  unique exponent-collision point in $[0, 1]$.
- Proposition 3.1 (`linearIndependent_rpow_on_Ioo`, `patpBasis_linearIndependent_on_Ioo`,
  `patpBasis_ae_linearIndependent_iff`, `patpBasis_affine_linearIndependent_on_Ioo`):
  almost-everywhere linear independence of the Form-B PATP basis on distributions whose support
  contains a neighborhood of $0$ holds if and only if the exponents
  $\{p_1(\alpha), p_2(\alpha), \dots, p_S(\alpha)\}$ are pairwise distinct (for all real
  exponents, without any positivity restriction).
- Theorem 3.3 (`patpBasis_linearIndependent_L2`, `patpCorrelantMatrix_posDef`,
  `patpBasis_linearIndependent_L2_and_posDef`, `patpBody_pos`): $L_2(\mu)$ linear independence of
  the Form-B PATP basis and positive definiteness of $\mathbf{F}_S(\alpha)$ ($\Delta_S(\alpha) > 0$)
  for $\alpha \in [0, 1] \setminus \{1/2\}$ on centered laws ($\mathbb{E}[\xi] = 0$, §3.1) whose
  support contains a nonempty open interval, contrasted with rank-1 collapse $\Delta_S(1/2) = 0$
  for $S \ge 2$ (`patpBody_half_eq_zero`) and the uncentered $S = 6, \alpha = 1/5$ counterexample
  on $\mathrm{Uniform}(1, 2)$ (`uniformOneTwoMeasure_counterexample`,
  `not_uncentered_patpCorrelantMatrix_posDef`).

## Main declarations

- `Papers.arxiv_2605_14610.correlantMatrix`, `Papers.arxiv_2605_14610.polynomialBody`,
  `Papers.arxiv_2605_14610.variance_stochasticPolynomial`,
  `Papers.arxiv_2605_14610.varianceReductionCoeff`,
  `Papers.arxiv_2605_14610.pmmAsymptoticVariance_div_olsVariance`,
  `Papers.arxiv_2605_14610.varianceReductionCoeff_pos_and_le_one`.
- `Papers.arxiv_2605_14610.patpExponent_sub_factor`,
  `Papers.arxiv_2605_14610.patpExponent_eq_iff`,
  `Papers.arxiv_2605_14610.patpExponent_ne_of_mem_Icc`.
- `Papers.arxiv_2605_14610.linearIndependent_rpow_on_Ioo`,
  `Papers.arxiv_2605_14610.patpBasis_linearIndependent_on_Ioo`,
  `Papers.arxiv_2605_14610.patpBasis_ae_linearIndependent_iff`,
  `Papers.arxiv_2605_14610.patpBasis_affine_linearIndependent_on_Ioo`.
- `Papers.arxiv_2605_14610.memLp_patpBasis_of_integrable_rpow_add`,
  `Papers.arxiv_2605_14610.patpBasis_linearIndependent_L2`,
  `Papers.arxiv_2605_14610.patpCorrelantMatrix_posDef`,
  `Papers.arxiv_2605_14610.patpBasis_linearIndependent_L2_and_posDef`,
  `Papers.arxiv_2605_14610.patpBody_pos`,
  `Papers.arxiv_2605_14610.patpBody_half_eq_zero`,
  `Papers.arxiv_2605_14610.uniformOneTwoMeasure_support_superset`,
  `Papers.arxiv_2605_14610.uniformOneTwoMeasure_integrable_rpow_abs`,
  `Papers.arxiv_2605_14610.uniformOneTwoMeasure_counterexample`,
  `Papers.arxiv_2605_14610.not_uncentered_patpCorrelantMatrix_posDef`.

## Source correspondence

- `sec2_background.tex`:
  - `\label{eq:psi-def}`, `\label{eq:F-matrix}`: `basisExpectation`,
    `basisCrossExpectation`, `stochasticPolynomial`, `correlantMatrix`, `polynomialBody`.
  - `\label{eq:var-eta}`: `variance_stochasticPolynomial`.
  - `\label{eq:normal-eq}`, `\label{eq:gS-def}`:
    `optimalWeights`, `pmmAsymptoticVariance`, `varianceReductionCoeff`,
    `pmmAsymptoticVariance_div_olsVariance`, `varianceReductionCoeff_pos_and_le_one`.
- `sec3_patp_definition.tex`:
  - `\label{prop:linindep}`: `linearIndependent_rpow_on_Ioo`,
    `patpBasis_linearIndependent_on_Ioo`, `patpBasis_ae_linearIndependent_iff`,
    `patpBasis_affine_linearIndependent_on_Ioo`.
  - `\label{thm:exponent-separation}`: `patpExponent_sub_eq`, `patpExponent_sub_factor`,
    `patpExponent_eq_iff`, `patpExponent_ne_of_mem_Icc`.
  - `\label{thm:positive-definite}`: `memLp_patpBasis_of_integrable_rpow_add`,
    `patpBasis_linearIndependent_L2`, `patpCorrelantMatrix_posDef`,
    `patpBasis_linearIndependent_L2_and_posDef`, `patpBody_pos`, `patpBody_half_eq_zero`.

## Formalization notes

- In `sec3_patp_definition.tex` (§3.4, lines 294–304), the boxed statement of Theorem 3.3 omits
  the §3.1 standing centering condition
  $\mathbb{E}[\xi] = 0$. Without centering, at $S = 6$ and $\alpha = 1/5 \in [0, 1] \setminus
  \{1/2\}$ on $\xi \sim \mathrm{Uniform}(1, 2)$ (`TauCeti.Probability.uniformMeasure 1 2`),
  $p_6(1/5) = 0$, all moments $\mathbb{E}[|\xi|^{p_i + p_j}]$ are finite, and
  $\{\varphi_1, \dots, \varphi_6\}$ are linearly independent in $L_2(P)$, yet
  $\varphi_6(\xi; 1/5) = 1$ on $(1, 2]$ has zero variance so $\det \mathbf{F}_6(1/5) = 0$
  (`uniformOneTwoMeasure_counterexample`, `not_uncentered_patpCorrelantMatrix_posDef`). Under
  $\mathbb{E}[\xi] = 0$, Theorem 3.3 holds for all $S$ without any positivity condition on
  $p_i(\alpha)$ (`patpCorrelantMatrix_posDef`, `patpBasis_linearIndependent_L2_and_posDef`). See
  `Papers/arxiv_2605_14610/README.md` (## Formalization Notes).
-/

@[expose] public section

namespace Papers.arxiv_2605_14610

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

/-! ### Generalized Kunchenko stochastic polynomial and centered correlant matrix -/

section GeneralizedPolynomial

variable {Ω : Type*} [MeasurableSpace Ω]

/-- First-order basis expectation $\Psi_i(\mu) = \mathbb{E}[\varphi_i(\xi)]$. -/
noncomputable def basisExpectation {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) (i : Fin S) : ℝ :=
  ∫ ω, φ i (X ω) ∂μ

/-- Definitional unfolding of `basisExpectation`. -/
theorem basisExpectation_def {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) (i : Fin S) :
    basisExpectation φ X μ i = ∫ ω, φ i (X ω) ∂μ := rfl

/-- Second-order basis cross-expectation
$\Psi_{ij}(\mu) = \mathbb{E}[\varphi_i(\xi)\varphi_j(\xi)]$. -/
noncomputable def basisCrossExpectation {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) (i j : Fin S) : ℝ :=
  ∫ ω, φ i (X ω) * φ j (X ω) ∂μ

/-- Definitional unfolding of `basisCrossExpectation`. -/
theorem basisCrossExpectation_def {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) (i j : Fin S) :
    basisCrossExpectation φ X μ i j = ∫ ω, φ i (X ω) * φ j (X ω) ∂μ := rfl

/-- Matrix of centered correlants $F_{ij} = \Psi_{ij} - \Psi_i \Psi_j$. -/
noncomputable def correlantMatrix {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun i j ↦
    basisCrossExpectation φ X μ i j - basisExpectation φ X μ i * basisExpectation φ X μ j

/-- Definitional entry of `correlantMatrix`. -/
theorem correlantMatrix_apply {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω)
    (i j : Fin S) :
    correlantMatrix φ X μ i j =
      (∫ ω, φ i (X ω) * φ j (X ω) ∂μ) - (∫ ω, φ i (X ω) ∂μ) * (∫ ω, φ j (X ω) ∂μ) := rfl

/-- Symmetry of the matrix of centered correlants: $\mathbf{F}_S^\top = \mathbf{F}_S$. -/
theorem correlantMatrix_transpose {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    (correlantMatrix φ X μ)ᵀ = correlantMatrix φ X μ := by
  ext i j
  simp only [Matrix.transpose_apply, correlantMatrix_apply, mul_comm]

/-- Generalized Kunchenko stochastic polynomial
$\eta_S(\xi) = h_0 + \sum_{i=1}^S h_i \varphi_i(\xi)$. -/
def stochasticPolynomial {S : ℕ} (φ : Fin S → ℝ → ℝ) (h₀ : ℝ) (h : Fin S → ℝ) (x : ℝ) : ℝ :=
  h₀ + ∑ i : Fin S, h i * φ i x

/-- Definitional unfolding of `stochasticPolynomial`. -/
theorem stochasticPolynomial_def {S : ℕ} (φ : Fin S → ℝ → ℝ) (h₀ : ℝ) (h : Fin S → ℝ) (x : ℝ) :
    stochasticPolynomial φ h₀ h x = h₀ + ∑ i : Fin S, h i * φ i x := rfl

/-- Polynomial body $\Delta_S = \det \mathbf{F}_S$. -/
noncomputable def polynomialBody {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (correlantMatrix φ X μ).det

/-- Definitional unfolding of `polynomialBody`. -/
theorem polynomialBody_def {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    polynomialBody φ X μ = (correlantMatrix φ X μ).det := rfl

/-- Centered-correlant entry as the expectation of centered basis products:
$F_{ij} = \mathbb{E}[(\varphi_i(\xi) - \Psi_i)(\varphi_j(\xi) - \Psi_j)]$. -/
theorem correlantMatrix_apply_eq_integral_centered {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmem : ∀ i : Fin S, MemLp (fun ω ↦ φ i (X ω)) 2 μ) (i j : Fin S) :
    correlantMatrix φ X μ i j =
      ∫ ω, (φ i (X ω) - basisExpectation φ X μ i) *
        (φ j (X ω) - basisExpectation φ X μ j) ∂μ := by
  have hi1 : Integrable (fun ω ↦ φ i (X ω)) μ := (hmem i).integrable one_le_two
  have hj1 : Integrable (fun ω ↦ φ j (X ω)) μ := (hmem j).integrable one_le_two
  let f12 : Ω → ℝ := fun ω ↦ φ i (X ω) * φ j (X ω)
  let f1 : Ω → ℝ := fun ω ↦ φ i (X ω) * basisExpectation φ X μ j
  let f2 : Ω → ℝ := fun ω ↦ basisExpectation φ X μ i * φ j (X ω)
  let f3 : Ω → ℝ := fun _ ↦ basisExpectation φ X μ i * basisExpectation φ X μ j
  have hij : Integrable f12 μ := (hmem i).integrable_mul (hmem j)
  have h1 : Integrable f1 μ := hi1.mul_const _
  have h2 : Integrable f2 μ := hj1.const_mul _
  have h3 : Integrable f3 μ := integrable_const _
  have hsplit : (∫ ω, (φ i (X ω) - basisExpectation φ X μ i) *
      (φ j (X ω) - basisExpectation φ X μ j) ∂μ) =
      ∫ ω, (f12 - f1 - f2) ω + f3 ω ∂μ := by
    congr 1 with ω
    simp only [Pi.sub_apply, f12, f1, f2, f3]
    ring
  have hsub1 : (∫ a : Ω, (f12 - f1 - f2) a ∂μ) =
      (∫ a, f12 a ∂μ) - (∫ a, f1 a ∂μ) - (∫ a, f2 a ∂μ) :=
    (integral_sub (hij.sub h1) h2).trans (congrArg (· - ∫ a, f2 a ∂μ) (integral_sub hij h1))
  rw [hsplit, integral_add ((hij.sub h1).sub h2) h3, hsub1]
  dsimp only [f12, f1, f2, f3]
  rw [integral_mul_const, integral_const_mul, integral_const,
    probReal_univ, one_smul, correlantMatrix_apply]
  dsimp only [basisExpectation]
  ring

private lemma memLp_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {μ : Measure Ω}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {μ : Measure Ω}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {μ : Measure Ω}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∑ i ∈ s, ∫ ω, f i ω ∂μ) = ∫ ω, ∑ i ∈ s, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (mem_insert_of_mem hi)]
    have hcongr : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hcongr, integral_add (hf a (mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (mem_insert_of_mem hi))]

/-- Quadratic form of the centered correlant matrix as the second moment of the centered linear
combination $\sum_i h_i (\varphi_i(\xi) - \Psi_i)$. -/
theorem dotProduct_correlantMatrix_mulVec {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmem : ∀ i : Fin S, MemLp (fun ω ↦ φ i (X ω)) 2 μ) (h : Fin S → ℝ) :
    h ⬝ᵥ (correlantMatrix φ X μ *ᵥ h) =
      ∫ ω, (∑ i : Fin S, h i * (φ i (X ω) - basisExpectation φ X μ i)) ^ 2 ∂μ := by
  have hint_prod : ∀ i j : Fin S,
      Integrable (fun ω ↦ h i * (φ i (X ω) - basisExpectation φ X μ i) *
        (h j * (φ j (X ω) - basisExpectation φ X μ j))) μ := by
    intro i j
    have hi : MemLp (fun ω ↦ h i * (φ i (X ω) - basisExpectation φ X μ i)) 2 μ :=
      ((hmem i).sub (memLp_const _)).const_mul _
    have hj : MemLp (fun ω ↦ h j * (φ j (X ω) - basisExpectation φ X μ j)) 2 μ :=
      ((hmem j).sub (memLp_const _)).const_mul _
    exact hi.integrable_mul hj
  calc
    h ⬝ᵥ (correlantMatrix φ X μ *ᵥ h)
        = ∑ i : Fin S, ∑ j : Fin S, h i * (correlantMatrix φ X μ i j * h j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ i : Fin S, ∑ j : Fin S,
          ∫ ω, h i * (φ i (X ω) - basisExpectation φ X μ i) *
            (h j * (φ j (X ω) - basisExpectation φ X μ j)) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [correlantMatrix_apply_eq_integral_centered φ X hmem i j,
            ← mul_assoc, ← integral_const_mul, ← integral_mul_const]
          congr 1 with ω
          ring
    _ = ∑ i : Fin S, ∫ ω, ∑ j : Fin S,
          h i * (φ i (X ω) - basisExpectation φ X μ i) *
            (h j * (φ j (X ω) - basisExpectation φ X μ j)) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_finset_sum_aux Finset.univ fun j _ ↦ hint_prod i j
    _ = ∫ ω, ∑ i : Fin S, ∑ j : Fin S,
          h i * (φ i (X ω) - basisExpectation φ X μ i) *
            (h j * (φ j (X ω) - basisExpectation φ X μ j)) ∂μ :=
          integral_finset_sum_aux Finset.univ fun i _ ↦
            integrable_finset_sum_aux Finset.univ fun j _ ↦ hint_prod i j
    _ = ∫ ω, (∑ i : Fin S, h i * (φ i (X ω) - basisExpectation φ X μ i)) ^ 2 ∂μ := by
          congr 1 with ω
          rw [sq, Finset.sum_mul_sum]

/-- **Variance of a generalized stochastic polynomial**:
$\mathrm{Var}[\eta_S(\xi)] = \sum_{i,j=1}^S h_i h_j F_{ij} = \vec h^\top \mathbf{F}_S \vec h$. -/
theorem variance_stochasticPolynomial {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmem : ∀ i : Fin S, MemLp (fun ω ↦ φ i (X ω)) 2 μ) (h₀ : ℝ) (h : Fin S → ℝ) :
    variance (fun ω ↦ stochasticPolynomial φ h₀ h (X ω)) μ =
      h ⬝ᵥ (correlantMatrix φ X μ *ᵥ h) := by
  have hlin : MemLp (fun ω ↦ stochasticPolynomial φ h₀ h (X ω)) 2 μ := by
    unfold stochasticPolynomial
    refine (memLp_const h₀).add ?_
    exact memLp_finset_sum_aux Finset.univ fun i _ ↦ (hmem i).const_mul (h i)
  have hmean : ∫ ω, stochasticPolynomial φ h₀ h (X ω) ∂μ =
      h₀ + ∑ i : Fin S, h i * basisExpectation φ X μ i := by
    unfold stochasticPolynomial basisExpectation
    rw [integral_add (integrable_const h₀)
      (integrable_finset_sum_aux Finset.univ fun i _ ↦
        ((hmem i).integrable one_le_two).const_mul (h i)),
      integral_const, probReal_univ, one_smul]
    congr 1
    rw [← integral_finset_sum_aux Finset.univ fun i _ ↦
      ((hmem i).integrable one_le_two).const_mul (h i)]
    refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul (h i) _
  rw [variance_eq_integral hlin.aemeasurable, hmean, dotProduct_correlantMatrix_mulVec φ X hmem h]
  congr 1 with ω
  unfold stochasticPolynomial
  have hdiff : h₀ + (∑ i : Fin S, h i * φ i (X ω)) -
      (h₀ + ∑ i : Fin S, h i * basisExpectation φ X μ i) =
      ∑ i : Fin S, h i * (φ i (X ω) - basisExpectation φ X μ i) := by
    have hsub : (∑ i : Fin S, h i * φ i (X ω)) - (∑ i : Fin S, h i * basisExpectation φ X μ i) =
        ∑ i : Fin S, (h i * φ i (X ω) - h i * basisExpectation φ X μ i) :=
      (Finset.sum_sub_distrib (f := fun i : Fin S ↦ h i * φ i (X ω))
        (g := fun i : Fin S ↦ h i * basisExpectation φ X μ i)).symm
    have hterm : ∀ i : Fin S, h i * φ i (X ω) - h i * basisExpectation φ X μ i =
        h i * (φ i (X ω) - basisExpectation φ X μ i) := fun i ↦ by ring
    simp_rw [hterm] at hsub
    linarith
  rw [hdiff]

/-- Positive semidefiniteness of the matrix of centered correlants:
$\vec h^\top \mathbf{F}_S \vec h \ge 0$ for all $\vec h \in \mathbb{R}^S$. -/
theorem zero_le_dotProduct_correlantMatrix_mulVec {S : ℕ} (φ : Fin S → ℝ → ℝ) (X : Ω → ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmem : ∀ i : Fin S, MemLp (fun ω ↦ φ i (X ω)) 2 μ) (h : Fin S → ℝ) :
    0 ≤ h ⬝ᵥ (correlantMatrix φ X μ *ᵥ h) := by
  rw [dotProduct_correlantMatrix_mulVec φ X hmem h]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end GeneralizedPolynomial

/-! ### Optimal normal-equation weights and variance reduction coefficient -/

/-- Optimal normal-equation weight vector $\vec h^* = \mathbf{F}_S^{-1} \vec b$. -/
noncomputable def optimalWeights {S : ℕ} (F : Matrix (Fin S) (Fin S) ℝ) (b : Fin S → ℝ) :
    Fin S → ℝ :=
  F⁻¹ *ᵥ b

/-- Definitional unfolding of `optimalWeights`. -/
theorem optimalWeights_def {S : ℕ} (F : Matrix (Fin S) (Fin S) ℝ) (b : Fin S → ℝ) :
    optimalWeights F b = F⁻¹ *ᵥ b := rfl

/-- Canonical asymptotic variance of the degree-$S$ PMM/PATP estimator
$\mathrm{Var}[\hat\theta_{\mathrm{PMM},S}] =
\bigl(N \cdot \vec b^\top \mathbf{F}_S^{-1} \vec b\bigr)^{-1}$. -/
noncomputable def pmmAsymptoticVariance {S : ℕ} (F : Matrix (Fin S) (Fin S) ℝ) (b : Fin S → ℝ)
    (N : ℕ) : ℝ :=
  ((N : ℝ) * (b ⬝ᵥ (F⁻¹ *ᵥ b)))⁻¹

/-- Definitional unfolding of `pmmAsymptoticVariance`. -/
theorem pmmAsymptoticVariance_def {S : ℕ} (F : Matrix (Fin S) (Fin S) ℝ) (b : Fin S → ℝ)
    (N : ℕ) :
    pmmAsymptoticVariance F b N = ((N : ℝ) * (b ⬝ᵥ (F⁻¹ *ᵥ b)))⁻¹ := rfl

/-- Variance reduction coefficient
$g_S = \bigl(c_2 \cdot \vec b^\top \mathbf{F}_S^{-1} \vec b\bigr)^{-1}$. -/
noncomputable def varianceReductionCoeff {S : ℕ} (c₂ : ℝ) (F : Matrix (Fin S) (Fin S) ℝ)
    (b : Fin S → ℝ) : ℝ :=
  (c₂ * (b ⬝ᵥ (F⁻¹ *ᵥ b)))⁻¹

/-- Definitional unfolding of `varianceReductionCoeff`. -/
theorem varianceReductionCoeff_def {S : ℕ} (c₂ : ℝ) (F : Matrix (Fin S) (Fin S) ℝ)
    (b : Fin S → ℝ) :
    varianceReductionCoeff c₂ F b = (c₂ * (b ⬝ᵥ (F⁻¹ *ᵥ b)))⁻¹ := rfl

/-- Exact identification of the variance ratio
$\mathrm{Var}[\hat\theta_{\mathrm{PMM},S}] / (c_2 / N)$ (`eq:gS-def`) with
`varianceReductionCoeff c₂ F b` for nonzero sample size $N \neq 0$ and $c_2 \neq 0$. -/
theorem pmmAsymptoticVariance_div_olsVariance {S : ℕ} (F : Matrix (Fin S) (Fin S) ℝ)
    (b : Fin S → ℝ) {c₂ : ℝ} {N : ℕ} (hN : N ≠ 0) (hc₂ : c₂ ≠ 0) :
    pmmAsymptoticVariance F b N / (c₂ / (N : ℝ)) = varianceReductionCoeff c₂ F b := by
  rw [pmmAsymptoticVariance_def, varianceReductionCoeff_def]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  by_cases hq : b ⬝ᵥ (F⁻¹ *ᵥ b) = 0
  · simp [hq]
  · field_simp [hN', hc₂, hq]

/-- `optimalWeights F b` solves the normal equation $\mathbf{F}_S \vec h^* = \vec b$ whenever
$\det \mathbf{F}_S$ is a unit. -/
theorem mulVec_optimalWeights {S : ℕ} {F : Matrix (Fin S) (Fin S) ℝ} (hF : IsUnit F.det)
    (b : Fin S → ℝ) :
    F *ᵥ optimalWeights F b = b := by
  rw [optimalWeights_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]

/-- **Cauchy–Schwarz / Cramér–Rao optimality of $\vec h^* = \mathbf{F}_S^{-1} \vec b$**: for any
symmetric positive-definite matrix $\mathbf{F}_S$, nonzero
score-derivative vector $\vec b$, and weight vector $\vec h$ with $\vec h^\top \vec b \neq 0$,
$$\frac{1}{\vec b^\top \mathbf{F}_S^{-1} \vec b} \le
  \frac{\vec h^\top \mathbf{F}_S \vec h}{(\vec h^\top \vec b)^2}.$$ -/
theorem inv_quadForm_inv_le {S : ℕ} {F : Matrix (Fin S) (Fin S) ℝ} (hF : F.PosDef)
    {b : Fin S → ℝ} (hb : b ≠ 0) {h : Fin S → ℝ} (hhb : h ⬝ᵥ b ≠ 0) :
    (b ⬝ᵥ (F⁻¹ *ᵥ b))⁻¹ ≤ (h ⬝ᵥ (F *ᵥ h)) / (h ⬝ᵥ b) ^ 2 := by
  have hdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit
  set hstar : Fin S → ℝ := F⁻¹ *ᵥ b
  have hFhstar : F *ᵥ hstar = b := mulVec_optimalWeights hdet b
  have hstar_ne : hstar ≠ 0 := by
    intro h0
    apply hb
    rw [← hFhstar, h0, Matrix.mulVec_zero]
  have hquad_pos : 0 < b ⬝ᵥ hstar := by
    have hpos := hF.dotProduct_mulVec_pos hstar_ne
    have heq : star hstar ⬝ᵥ (F *ᵥ hstar) = b ⬝ᵥ hstar := by
      simp only [star_trivial, hFhstar, dotProduct_comm]
    rwa [heq] at hpos
  let t : ℝ := (h ⬝ᵥ b) / (b ⬝ᵥ hstar)
  have hnonneg : 0 ≤ (h - t • hstar) ⬝ᵥ (F *ᵥ (h - t • hstar)) := by
    by_cases hd : h - t • hstar = 0
    · simp [hd]
    · have hp := hF.dotProduct_mulVec_pos hd
      simp only [star_trivial] at hp
      exact hp.le
  have hsym : Fᵀ = F := hF.isHermitian.eq
  have hcross1 : (t • hstar) ⬝ᵥ (F *ᵥ h) = t * (h ⬝ᵥ b) := by
    rw [smul_dotProduct, smul_eq_mul]
    congr 1
    have hswap : hstar ⬝ᵥ (F *ᵥ h) = h ⬝ᵥ (Fᵀ *ᵥ hstar) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hswap, hsym, hFhstar]
  have hcross2 : h ⬝ᵥ (F *ᵥ (t • hstar)) = t * (h ⬝ᵥ b) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hFhstar]
  have hdiag : (t • hstar) ⬝ᵥ (F *ᵥ (t • hstar)) = t ^ 2 * (b ⬝ᵥ hstar) := by
    rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hFhstar, dotProduct_comm hstar b]
    ring
  have hexp : (h - t • hstar) ⬝ᵥ (F *ᵥ (h - t • hstar)) =
      h ⬝ᵥ (F *ᵥ h) - (h ⬝ᵥ b) ^ 2 / (b ⬝ᵥ hstar) := by
    simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, add_dotProduct,
      dotProduct_add, neg_dotProduct, dotProduct_neg, hcross1, hcross2, hdiag]
    dsimp only [t]
    field_simp [hquad_pos.ne']
    ring
  rw [hexp] at hnonneg
  have hle : (h ⬝ᵥ b) ^ 2 / (b ⬝ᵥ hstar) ≤ h ⬝ᵥ (F *ᵥ h) := sub_nonneg.mp hnonneg
  rw [← one_div, div_le_div_iff₀ hquad_pos (sq_pos_of_ne_zero hhb)]
  calc
    1 * (h ⬝ᵥ b) ^ 2 = (h ⬝ᵥ b) ^ 2 / (b ⬝ᵥ hstar) * (b ⬝ᵥ hstar) := by
      field_simp [hquad_pos.ne']
    _ ≤ (h ⬝ᵥ (F *ᵥ h)) * (b ⬝ᵥ hstar) :=
      mul_le_mul_of_nonneg_right hle hquad_pos.le

/-- Bounds $0 < g_S \le 1$ when $\mathbf{F}_S$ is positive definite, $F_{00} = c_2 > 0$,
and $b_0 = 1$. -/
theorem varianceReductionCoeff_pos_and_le_one {S : ℕ} [NeZero S]
    {F : Matrix (Fin S) (Fin S) ℝ} (hF : F.PosDef) {b : Fin S → ℝ}
    (hb0 : b 0 = 1) (hc₂ : 0 < F 0 0) :
    0 < varianceReductionCoeff (F 0 0) F b ∧ varianceReductionCoeff (F 0 0) F b ≤ 1 := by
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb0
  let e₀ : Fin S → ℝ := Pi.single 0 1
  have he₀b : e₀ ⬝ᵥ b = 1 := by simp [e₀, hb0]
  have he₀Fe₀ : e₀ ⬝ᵥ (F *ᵥ e₀) = F 0 0 := by
    simp [e₀, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hle := inv_quadForm_inv_le hF hb_ne (by rw [he₀b]; exact one_ne_zero)
  rw [he₀Fe₀, he₀b, one_pow, div_one] at hle
  have hdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit
  have hFhstar : F *ᵥ (F⁻¹ *ᵥ b) = b := mulVec_optimalWeights hdet b
  have hstar_ne : F⁻¹ *ᵥ b ≠ 0 := fun h0 ↦ hb_ne (by rw [← hFhstar, h0, Matrix.mulVec_zero])
  have hquad_pos : 0 < b ⬝ᵥ (F⁻¹ *ᵥ b) := by
    have hpos := hF.dotProduct_mulVec_pos hstar_ne
    simp only [star_trivial, hFhstar, dotProduct_comm] at hpos
    exact hpos
  unfold varianceReductionCoeff
  refine ⟨inv_pos.mpr (mul_pos hc₂ hquad_pos), ?_⟩
  rw [inv_le_one_iff₀]
  right
  calc
    1 = (F 0 0)⁻¹ * F 0 0 := (inv_mul_cancel₀ hc₂.ne').symm
    _ ≤ (b ⬝ᵥ (F⁻¹ *ᵥ b)) * F 0 0 := by
      have hinv : (F 0 0)⁻¹ ≤ b ⬝ᵥ (F⁻¹ *ᵥ b) := by
        rw [inv_le_comm₀ hc₂ hquad_pos]
        exact hle
      exact mul_le_mul_of_nonneg_right hinv hc₂.le
    _ = F 0 0 * (b ⬝ᵥ (F⁻¹ *ᵥ b)) := mul_comm _ _

/-! ### Exponent separation -/

/-- Algebraic expansion of $p_i(\alpha) - p_j(\alpha)$. -/
theorem patpExponent_sub_eq {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (α : ℝ) :
    patpExponent i α - patpExponent j α =
      ((j : ℝ) - (i : ℝ)) / ((i : ℝ) * (j : ℝ)) *
        (1 + ((i : ℝ) * (j : ℝ) - 3) * α - (2 * (i : ℝ) * (j : ℝ) - 2) * α ^ 2) := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  rw [patpExponent_def, patpExponent_def]
  field_simp
  ring

/-- Exact factored difference of distinct PATP exponents for $1 \le i \neq j$:
$$p_i(\alpha) - p_j(\alpha) = -\frac{(j - i)(2 i j - 2)}{i j}
  \left(\alpha - \frac{1}{2}\right)\left(\alpha + \frac{1}{i j - 1}\right).$$ -/
theorem patpExponent_sub_factor {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (α : ℝ) :
    patpExponent i α - patpExponent j α =
      -(((j : ℝ) - (i : ℝ)) * (2 * (i : ℝ) * (j : ℝ) - 2)) / ((i : ℝ) * (j : ℝ)) *
        (α - 1 / 2) * (α + 1 / ((i : ℝ) * (j : ℝ) - 1)) := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hij_ge : 2 ≤ i * j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> nlinarith
  have hij_sub : (i : ℝ) * (j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (i : ℝ) * (j : ℝ) := by exact_mod_cast hij_ge
    linarith
  have hij_sub' : -1 + (j : ℝ) * (i : ℝ) ≠ 0 := by
    rw [mul_comm (j : ℝ) (i : ℝ)]
    intro h
    exact hij_sub (by linarith)
  rw [patpExponent_sub_eq (by omega) (by omega) α,
    show (i : ℝ) * (j : ℝ) - 1 = -1 + (j : ℝ) * (i : ℝ) by ring]
  field_simp [hi', hj', hij_sub']
  ring

/-- Exact root characterization for $p_i(\alpha) = p_j(\alpha)$ when $1 \le i, j$ and $i \neq
j$: the roots are $\alpha = 1/2$ and $\alpha = -1/(ij - 1)$. -/
theorem patpExponent_eq_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (α : ℝ) :
    patpExponent i α = patpExponent j α ↔
      α = 1 / 2 ∨ α = -1 / ((i : ℝ) * (j : ℝ) - 1) := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hij_ne : (j : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij.symm)
  have hij_ge : 2 ≤ i * j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> nlinarith
  have h2ij : 2 * (i : ℝ) * (j : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (i : ℝ) * (j : ℝ) := by exact_mod_cast hij_ge
    linarith
  rw [← sub_eq_zero, patpExponent_sub_factor hi hj hij α]
  simp only [mul_eq_zero, div_eq_zero_iff, neg_eq_zero, hij_ne, h2ij, hi', hj',
    false_or, or_false]
  constructor
  · rintro (h | h)
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      rw [neg_div]
      linarith
  · rintro (h | h)
    · exact Or.inl (sub_eq_zero.mpr h)
    · right
      rw [neg_div] at h
      linarith

/-- On the admissible interval $[0, 1]$, the only collision point of distinct PATP exponents is
$\alpha = 1/2$: for $\alpha \in [0, 1] \setminus \{1/2\}$, $p_i(\alpha) \neq p_j(\alpha)$ for all
$1 \le i \neq j$. -/
theorem patpExponent_ne_of_mem_Icc {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    {α : ℝ} (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2) :
    patpExponent i α ≠ patpExponent j α := by
  intro heq
  rcases (patpExponent_eq_iff hi hj hij α).mp heq with rfl | hneg_root
  · exact hαhalf rfl
  · have hij_ge : 2 ≤ i * j := by
      rcases lt_or_gt_of_ne hij with hlt | hgt <;> nlinarith
    have hden : (0 : ℝ) < (i : ℝ) * (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (i : ℝ) * (j : ℝ) := by exact_mod_cast hij_ge
      linarith
    have hneg : -1 / ((i : ℝ) * (j : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hden
    linarith

/-! ### Proposition 3.1 & Theorem 3.3: Linear independence and positive definiteness -/

/-- Linear independence of real power functions $x \mapsto x^{q_k}$ with pairwise distinct
exponents on any nonempty open interval $(a, b) \subseteq (0, \infty)$. -/
theorem linearIndependent_rpow_on_Ioo :
    ∀ {n : ℕ} {a b : ℝ} (_ha : 0 ≤ a) (_hab : a < b) {q : Fin n → ℝ}
      (_hq : Function.Injective q) {c : Fin n → ℝ}
      (_hsum : ∀ x ∈ Ioo a b, ∑ k : Fin n, c k * x ^ q k = 0) (k : Fin n),
      c k = 0
  | 0, _, _, _, _, _, _, _, _, k => Fin.elim0 k
  | n + 1, a, b, ha, hab, q, hq, c, hsum, k => by
    have hrest : ∀ j : Fin n, c j.succ * (q j.succ - q 0) = 0 := by
      refine linearIndependent_rpow_on_Ioo ha hab
        (q := fun j : Fin n ↦ (q j.succ - q 0) - 1) ?_ ?_
      · intro i j hij
        have heq : q i.succ = q j.succ := by linarith
        exact Fin.succ_inj.mp (hq heq)
      · intro x hx
        have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
        let F : ℝ → ℝ := fun t ↦ c 0 + ∑ j : Fin n, c j.succ * t ^ (q j.succ - q 0)
        have hF_zero : ∀ t ∈ Ioo a b, F t = 0 := by
          intro t ht
          have htpos : 0 < t := lt_of_le_of_lt ha ht.1
          have h0 := hsum t ht
          have hmul : (∑ m : Fin (n + 1), c m * t ^ q m) * t ^ (-q 0) = 0 := by
            rw [h0, zero_mul]
          rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul] at hmul
          have hfirst : c 0 * t ^ q 0 * t ^ (-q 0) = c 0 := by
            rw [mul_assoc, ← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, mul_one]
          have htail : ∀ j : Fin n,
              c j.succ * t ^ q j.succ * t ^ (-q 0) = c j.succ * t ^ (q j.succ - q 0) := by
            intro j
            rw [mul_assoc, ← Real.rpow_add htpos, ← sub_eq_add_neg]
          simp_rw [hfirst, htail] at hmul
          exact hmul
        have hderiv : HasDerivAt F
            (∑ j : Fin n, (c j.succ * (q j.succ - q 0)) * x ^ ((q j.succ - q 0) - 1)) x := by
          have h0 : HasDerivAt (fun _ : ℝ ↦ c 0) 0 x := hasDerivAt_const x (c 0)
          have hterms : ∀ j ∈ (Finset.univ : Finset (Fin n)),
              HasDerivAt (fun t : ℝ ↦ c j.succ * t ^ (q j.succ - q 0))
                ((c j.succ * (q j.succ - q 0)) * x ^ ((q j.succ - q 0) - 1)) x := by
            intro j _
            have hd := (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
              (p := q j.succ - q 0)).const_mul (c j.succ)
            refine hd.congr_deriv ?_
            ring
          have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin n, c j.succ * t ^ (q j.succ - q 0))
              (∑ j : Fin n, (c j.succ * (q j.succ - q 0)) * x ^ ((q j.succ - q 0) - 1)) x := by
            convert HasDerivAt.sum hterms using 1
            ext t
            simp
          exact (h0.add hsum_d).congr_deriv (zero_add _)
        have hev : F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
          exact hF_zero t ht
        have hzero_deriv : HasDerivAt F 0 x :=
          (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
        exact hderiv.unique hzero_deriv
    have hc_succ : ∀ j : Fin n, c j.succ = 0 := by
      intro j
      have hne : q j.succ - q 0 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero j (hq h)
      exact (mul_eq_zero.mp (hrest j)).resolve_right hne
    refine Fin.cases ?_ hc_succ k
    obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr hab
    have h0 := hsum x hx
    rw [Fin.sum_univ_succ] at h0
    simp only [hc_succ, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
    exact (mul_eq_zero.mp h0).resolve_right (Real.rpow_pos_of_pos hxpos (q 0)).ne'

/-- Linear independence of the Form-B PATP basis $\{\varphi_1(\cdot; \alpha), \dots,
\varphi_S(\cdot; \alpha)\}$ on any nonempty open interval $(a, b)$ disjoint from $0$ whenever the
exponents $\{p_1(\alpha), \dots, p_S(\alpha)\}$ are pairwise distinct.
Requires no positivity or non-vanishing assumption on $p_i(\alpha)$. -/
theorem patpBasis_linearIndependent_on_Ioo {S : ℕ} {a b α : ℝ}
    (hab : a < b) (hdisj : 0 ≤ a ∨ b ≤ 0)
    (hq : Function.Injective (fun i : Fin S ↦ patpExponent (i.1 + 1) α))
    {c : Fin S → ℝ}
    (hsum : ∀ x ∈ Ioo a b, ∑ i : Fin S, c i * patpBasis (i.1 + 1) α x = 0) :
    ∀ i : Fin S, c i = 0 := by
  rcases hdisj with ha | hb
  · have hpow : ∀ x ∈ Ioo a b, ∑ i : Fin S, c i * x ^ patpExponent (i.1 + 1) α = 0 := by
      intro x hx
      have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
      have hterm : ∀ i : Fin S,
          c i * x ^ patpExponent (i.1 + 1) α = c i * patpBasis (i.1 + 1) α x := by
        intro i
        rw [patpBasis_eq_fracPowerOdd (by omega), fracPowerOdd_def,
          Real.sign_of_pos hxpos, abs_of_pos hxpos, one_mul]
      simp_rw [hterm]
      exact hsum x hx
    exact linearIndependent_rpow_on_Ioo ha hab hq hpow
  · have hpow : ∀ y ∈ Ioo (-b) (-a),
        ∑ i : Fin S, (-c i) * y ^ patpExponent (i.1 + 1) α = 0 := by
      intro y hy
      have hypos : 0 < y := lt_of_le_of_lt (neg_nonneg.mpr hb) hy.1
      have hneg_mem : -y ∈ Ioo a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hterm : ∀ i : Fin S,
          (-c i) * y ^ patpExponent (i.1 + 1) α = c i * patpBasis (i.1 + 1) α (-y) := by
        intro i
        rw [patpBasis_neg, patpBasis_eq_fracPowerOdd (by omega), fracPowerOdd_def,
          Real.sign_of_pos hypos, abs_of_pos hypos, one_mul]
        ring
      simp_rw [hterm]
      exact hsum (-y) hneg_mem
    have hall := linearIndependent_rpow_on_Ioo (neg_nonneg.mpr hb) (neg_lt_neg hab) hq hpow
    intro i
    linarith [hall i]

private lemma continuousAt_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y : ℝ ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have hcongr : (fun y : ℝ ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma eq_zero_on_Ioo_of_ae_eq_zero {ν : Measure ℝ} {a b : ℝ}
    (hdisj : 0 ≤ a ∨ b ≤ 0) (hsupp : Ioo a b ⊆ ν.support)
    {g : ℝ → ℝ} (hcont : ∀ x : ℝ, x ≠ 0 → ContinuousAt g x)
    (hae : ∀ᵐ x ∂ν, g x = 0) :
    ∀ x ∈ Ioo a b, g x = 0 := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rcases hdisj with ha | hb
    · linarith [hx.1]
    · linarith [hx.2]
  by_contra hne
  have hev : {y : ℝ | g y ≠ 0} ∈ 𝓝 x := (hcont x hx0).eventually_ne hne
  have hpos_m : 0 < ν {y : ℝ | g y ≠ 0} :=
    ((Measure.mem_support_iff_forall x).mp (hsupp hx)) _ hev
  have hzero_m : ν {y : ℝ | g y ≠ 0} = 0 := ae_iff.mp hae
  exact hpos_m.ne' hzero_m

/-- **Proposition 3.1**: if the support of the distribution of $X$
contains a neighborhood of $0$ (`(μ.map X).support ∈ 𝓝 0`), then the Form-B PATP basis functions
$\{\varphi_i(\cdot; \alpha)\}_{i=1}^S$ are almost everywhere linearly independent under
$\mu \circ X^{-1}$ if and only if all exponents $\{p_1(\alpha), p_2(\alpha), \dots, p_S(\alpha)\}$
are pairwise distinct. Holds for all $S \ge 0$ and all real $\alpha$ without any positivity
assumption on $p_i(\alpha)$. -/
theorem patpBasis_ae_linearIndependent_iff {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} {X : Ω → ℝ} {μ : Measure Ω}
    (hsupp0 : (μ.map X).support ∈ 𝓝 (0 : ℝ)) (α : ℝ) :
    (∀ c : Fin S → ℝ,
      (∀ᵐ x ∂(μ.map X), ∑ i : Fin S, c i * patpBasis (i.1 + 1) α x = 0) →
        ∀ i : Fin S, c i = 0) ↔
      Function.Injective (fun i : Fin S ↦ patpExponent (i.1 + 1) α) := by
  refine ⟨fun hlin i j hij ↦ ?_, fun hq c hae ↦ ?_⟩
  · by_contra hne
    dsimp only at hij
    let c : Fin S → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have hall_zero : ∀ x : ℝ, ∑ k : Fin S, c k * patpBasis (k.1 + 1) α x = 0 := by
      intro x
      simp only [c, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [patpBasis_eq_fracPowerOdd (by omega), patpBasis_eq_fracPowerOdd (by omega), hij, sub_self]
    have hci : c i = 0 := hlin c (ae_of_all _ hall_zero) i
    simp only [c, ↓reduceIte, hne, sub_zero] at hci
    exact one_ne_zero hci
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsupp0
    have hIoo : Ioo (0 : ℝ) ε ⊆ (μ.map X).support := by
      intro x hx
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2
    have hcont : ∀ x : ℝ, x ≠ 0 →
        ContinuousAt (fun y : ℝ ↦ ∑ i : Fin S, c i * patpBasis (i.1 + 1) α y) x := by
      intro x hx0
      exact continuousAt_finset_sum_aux Finset.univ fun i _ ↦
        continuousAt_const.mul (continuousAt_patpBasis (i.1 + 1) α hx0)
    have hzero_Ioo : ∀ x ∈ Ioo (0 : ℝ) ε, ∑ i : Fin S, c i * patpBasis (i.1 + 1) α x = 0 :=
      eq_zero_on_Ioo_of_ae_eq_zero (Or.inl le_rfl) hIoo hcont hae
    exact patpBasis_linearIndependent_on_Ioo hε (Or.inl le_rfl) hq hzero_Ioo

/-- Affine-augmented linear independence of $\{1, \varphi_1(\cdot; \alpha), \dots,
\varphi_S(\cdot; \alpha)\}$ on any nonempty open interval $(a, b)$ disjoint from $0$ when
$\alpha \ge 0$, $\alpha \neq 1/2$, and $p_i(\alpha) \neq 0$ for all $1 \le i \le S$. -/
theorem patpBasis_affine_linearIndependent_on_Ioo {S : ℕ} {a b α : ℝ}
    (hab : a < b) (hdisj : 0 ≤ a ∨ b ≤ 0)
    (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2)
    (hp0 : ∀ i : Fin S, patpExponent (i.1 + 1) α ≠ 0)
    {c₀ : ℝ} {c : Fin S → ℝ}
    (hsum : ∀ x ∈ Ioo a b, c₀ + ∑ i : Fin S, c i * patpBasis (i.1 + 1) α x = 0) :
    c₀ = 0 ∧ ∀ i : Fin S, c i = 0 := by
  let q : Fin (S + 1) → ℝ := Fin.cases 0 (fun i : Fin S ↦ patpExponent (i.1 + 1) α)
  have hq_inj : Function.Injective q := by
    intro u v huv
    cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => rfl
      | succ j =>
        exfalso
        simp only [q, Fin.cases_zero, Fin.cases_succ] at huv
        exact hp0 j huv.symm
    | succ i =>
      cases v using Fin.cases with
      | zero =>
        exfalso
        simp only [q, Fin.cases_zero, Fin.cases_succ] at huv
        exact hp0 i huv
      | succ j =>
        simp only [q, Fin.cases_succ] at huv
        congr 1
        ext
        by_contra hij
        have hne := patpExponent_ne_of_mem_Icc (i := i.1 + 1) (j := j.1 + 1)
          (by omega) (by omega) (by omega) hα0 hαhalf
        exact hne huv
  rcases hdisj with ha | hb
  · let coeff : Fin (S + 1) → ℝ := Fin.cases c₀ c
    have hpow : ∀ x ∈ Ioo a b, ∑ m : Fin (S + 1), coeff m * x ^ q m = 0 := by
      intro x hx
      have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
      rw [Fin.sum_univ_succ]
      dsimp only [coeff, q, Fin.cases_zero, Fin.cases_succ]
      rw [Real.rpow_zero, mul_one]
      have hterm : ∀ i : Fin S,
          c i * x ^ patpExponent (i.1 + 1) α = c i * patpBasis (i.1 + 1) α x := by
        intro i
        congr 1
        rw [patpBasis_eq_fracPowerOdd (by omega), fracPowerOdd_def,
          Real.sign_of_pos hxpos, abs_of_pos hxpos, one_mul]
      simp_rw [hterm]
      exact hsum x hx
    have hall := linearIndependent_rpow_on_Ioo ha hab hq_inj hpow
    exact ⟨hall 0, fun i ↦ hall i.succ⟩
  · let coeff : Fin (S + 1) → ℝ := Fin.cases c₀ (fun i ↦ -c i)
    have hpow : ∀ y ∈ Ioo (-b) (-a), ∑ m : Fin (S + 1), coeff m * y ^ q m = 0 := by
      intro y hy
      have hypos : 0 < y := lt_of_le_of_lt (neg_nonneg.mpr hb) hy.1
      have hneg_mem : -y ∈ Ioo a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [Fin.sum_univ_succ]
      dsimp only [coeff, q, Fin.cases_zero, Fin.cases_succ]
      rw [Real.rpow_zero, mul_one]
      have hterm : ∀ i : Fin S,
          -c i * y ^ patpExponent (i.1 + 1) α = c i * patpBasis (i.1 + 1) α (-y) := by
        intro i
        rw [patpBasis_neg, patpBasis_eq_fracPowerOdd (by omega), fracPowerOdd_def,
          Real.sign_of_pos hypos, abs_of_pos hypos, one_mul]
        ring
      simp_rw [hterm]
      exact hsum (-y) hneg_mem
    have hall := linearIndependent_rpow_on_Ioo (neg_nonneg.mpr hb) (neg_lt_neg hab) hq_inj hpow
    refine ⟨hall 0, fun i ↦ ?_⟩
    have hi := hall i.succ
    dsimp only [coeff, Fin.cases_succ] at hi
    linarith

private lemma toLp_finset_sum_ae {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (c : ι → ℝ) :
    (↑↑(∑ i ∈ s, c i • (hf i).toLp (f i)) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ s, c i * f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [Lp.coeFn_smul (c a) ((hf a).toLp (f a)), (hf a).coeFn_toLp, ih]
      with ω hsmul hto hrest
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsmul ⊢
    rw [Finset.sum_insert ha, hsmul, hto, hrest]

/-- Moment-condition bridge for Theorem 3.3: finiteness of the
pairwise fractional moments $\mathbb{E}[|\xi|^{p_i(\alpha) + p_j(\alpha)}] < \infty$ implies that
every Form-B PATP basis function $\varphi_i(\xi; \alpha)$ belongs to $L_2(\mu)$. -/
theorem memLp_patpBasis_of_integrable_rpow_add {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) {α : ℝ}
    (hmom : ∀ i j : Fin S,
      Integrable (fun ω ↦ |X ω| ^ (patpExponent (i.1 + 1) α + patpExponent (j.1 + 1) α)) μ)
    (i : Fin S) :
    MemLp (fun ω ↦ patpBasis (i.1 + 1) α (X ω)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ patpBasis (i.1 + 1) α (X ω)) μ :=
    ((measurable_patpBasis (i.1 + 1) α).comp_aemeasurable hX).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq haesm]
  refine (hmom i i).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), patpBasis_eq_fracPowerOdd (by omega), fracPowerOdd_def]
  set p := patpExponent (i.1 + 1) α
  rcases eq_or_ne (X ω) 0 with h0 | hne
  · rw [h0, Real.sign_zero, zero_mul, zero_pow two_ne_zero]
    exact Real.rpow_nonneg (abs_nonneg 0) (p + p)
  · have hpos : 0 < |X ω| := abs_pos.mpr hne
    have hsign_sq : (Real.sign (X ω)) ^ 2 = 1 := by
      rcases hne.lt_or_gt with hlt | hgt
      · simp [Real.sign_of_neg hlt]
      · simp [Real.sign_of_pos hgt]
    exact le_of_eq <| calc
      (Real.sign (X ω) * |X ω| ^ p) ^ 2
          = (Real.sign (X ω)) ^ 2 * (|X ω| ^ p * |X ω| ^ p) := by ring
      _ = |X ω| ^ (p + p) := by rw [hsign_sq, one_mul, ← Real.rpow_add hpos]

/-- **Theorem 3.3, $L_2(\mu)$ linear independence**: if the
support of the distribution of $X$ contains a nonempty open interval $(u, v)$, $\alpha \ge 0$ with
$\alpha \neq 1/2$, and each $\varphi_i(X; \alpha) \in L_2(\mu)$, then the Form-B PATP basis
functions $\{\varphi_i(X; \alpha)\}_{i=1}^S$ are linearly independent in $L_2(\mu)$. -/
theorem patpBasis_linearIndependent_L2 {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEMeasurable X μ)
    {u v : ℝ} (huv : u < v) (hsupp : Ioo u v ⊆ (μ.map X).support)
    {α : ℝ} (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2)
    (hmem : ∀ i : Fin S, MemLp (fun ω ↦ patpBasis (i.1 + 1) α (X ω)) 2 μ) :
    LinearIndependent ℝ
      (fun i : Fin S ↦ (hmem i).toLp (fun ω ↦ patpBasis (i.1 + 1) α (X ω))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hae_ω : ∀ᵐ ω ∂μ, ∑ i : Fin S, c i * patpBasis (i.1 + 1) α (X ω) = 0 := by
    have hsum_ae := toLp_finset_sum_ae Finset.univ hmem c
    rw [hc] at hsum_ae
    filter_upwards [hsum_ae.symm, Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
    exact h1.trans h2
  have hmeas : MeasurableSet {x : ℝ | ∑ i : Fin S, c i * patpBasis (i.1 + 1) α x = 0} :=
    measurableSet_eq_fun
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_patpBasis (i.1 + 1) α))
      measurable_const
  have hae_x : ∀ᵐ x ∂(μ.map X), ∑ i : Fin S, c i * patpBasis (i.1 + 1) α x = 0 :=
    (ae_map_iff hX hmeas).mpr hae_ω
  obtain ⟨a, b, hab, hsub_uv, hdisj⟩ :
      ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo u v ∧ (0 ≤ a ∨ b ≤ 0) := by
    rcases lt_or_ge u 0 with hu0 | hu0
    · rcases le_or_gt v 0 with hv0 | hv0
      · exact ⟨u, v, huv, Subset.rfl, Or.inr hv0⟩
      · exact ⟨u, 0, hu0, fun x hx ↦ ⟨hx.1, lt_trans hx.2 hv0⟩, Or.inr le_rfl⟩
    · exact ⟨u, v, huv, Subset.rfl, Or.inl hu0⟩
  have hcont : ∀ x : ℝ, x ≠ 0 →
      ContinuousAt (fun y : ℝ ↦ ∑ i : Fin S, c i * patpBasis (i.1 + 1) α y) x := by
    intro x hx0
    exact continuousAt_finset_sum_aux Finset.univ fun i _ ↦
      continuousAt_const.mul (continuousAt_patpBasis (i.1 + 1) α hx0)
  have hzero_ab : ∀ x ∈ Ioo a b, ∑ i : Fin S, c i * patpBasis (i.1 + 1) α x = 0 :=
    eq_zero_on_Ioo_of_ae_eq_zero hdisj (hsub_uv.trans hsupp) hcont hae_x
  have hq_inj : Function.Injective (fun i : Fin S ↦ patpExponent (i.1 + 1) α) := by
    intro i j hij
    ext
    by_contra hne
    exact patpExponent_ne_of_mem_Icc (i := i.1 + 1) (j := j.1 + 1)
      (by omega) (by omega) (by omega) hα0 hαhalf hij
  exact patpBasis_linearIndependent_on_Ioo hab hdisj hq_inj hzero_ab

/-- **Theorem 3.3, positive definiteness**: for a centered random
variable ($\mathbb{E}[X] = 0$, the standing assumption of §3.1) whose distribution support contains
a nonempty open interval $(u, v)$, if every basis function $\varphi_i(X; \alpha)$ ($1 \le i \le S$)
belongs to $L_2(\mu)$ and $\alpha \ge 0$ with $\alpha \neq 1/2$, then the centered correlant matrix
$\mathbf{F}_S(\alpha)$ is positive definite (without any positivity assumption on
$p_i(\alpha)$). -/
theorem patpCorrelantMatrix_posDef {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hcenter : ∫ ω, X ω ∂μ = 0)
    {u v : ℝ} (huv : u < v) (hsupp : Ioo u v ⊆ (μ.map X).support)
    {α : ℝ} (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2)
    (hmem : ∀ i : Fin S, MemLp (fun ω ↦ patpBasis (i.1 + 1) α (X ω)) 2 μ) :
    (correlantMatrix (fun i : Fin S ↦ patpBasis (i.1 + 1) α) X μ).PosDef := by
  let φ : Fin S → ℝ → ℝ := fun i ↦ patpBasis (i.1 + 1) α
  have hmeas_comb : ∀ h : Fin S → ℝ, Measurable (fun x : ℝ ↦
      ∑ i : Fin S, h i * (φ i x - basisExpectation φ X μ i)) := by
    intro h
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact measurable_const.mul ((measurable_patpBasis (i.1 + 1) α).sub measurable_const)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (correlantMatrix_transpose φ X μ) fun h hh ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_correlantMatrix_mulVec φ X hmem h]
  have hsq_int : Integrable (fun ω ↦
      (∑ i : Fin S, h i * (φ i (X ω) - basisExpectation φ X μ i)) ^ 2) μ := by
    have hlin : MemLp (fun ω ↦ ∑ i : Fin S, h i * (φ i (X ω) - basisExpectation φ X μ i)) 2 μ :=
      memLp_finset_sum_aux Finset.univ fun i _ ↦ ((hmem i).sub (memLp_const _)).const_mul _
    exact hlin.integrable_sq
  rcases (integral_nonneg (f := fun ω : Ω ↦
      (∑ i : Fin S, h i * (φ i (X ω) - basisExpectation φ X μ i)) ^ 2)
      fun _ ↦ sq_nonneg _).eq_or_lt with hzero | hpos
  · exfalso
    have hae_ω : ∀ᵐ ω ∂μ, ∑ i : Fin S, h i * (φ i (X ω) - basisExpectation φ X μ i) = 0 := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int).mp hzero.symm
      exact hae_sq.mono fun _ hsq ↦ sq_eq_zero_iff.mp hsq
    have hmeas_zero : MeasurableSet
        {x : ℝ | ∑ i : Fin S, h i * (φ i x - basisExpectation φ X μ i) = 0} :=
      measurableSet_eq_fun (hmeas_comb h) measurable_const
    have hae_x : ∀ᵐ x ∂(μ.map X), ∑ i : Fin S, h i * (φ i x - basisExpectation φ X μ i) = 0 :=
      (ae_map_iff hX hmeas_zero).mpr hae_ω
    obtain ⟨a, b, hab, hsub_uv, hdisj⟩ :
        ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo u v ∧ (0 ≤ a ∨ b ≤ 0) := by
      rcases lt_or_ge u 0 with hu0 | hu0
      · rcases le_or_gt v 0 with hv0 | hv0
        · exact ⟨u, v, huv, Subset.rfl, Or.inr hv0⟩
        · exact ⟨u, 0, hu0, fun x hx ↦ ⟨hx.1, lt_trans hx.2 hv0⟩, Or.inr le_rfl⟩
      · exact ⟨u, v, huv, Subset.rfl, Or.inl hu0⟩
    have hcont_comb : ∀ x : ℝ, x ≠ 0 →
        ContinuousAt (fun y : ℝ ↦ ∑ i : Fin S, h i * (φ i y - basisExpectation φ X μ i)) x := by
      intro x hx0
      exact continuousAt_finset_sum_aux Finset.univ fun i _ ↦
        continuousAt_const.mul ((continuousAt_patpBasis (i.1 + 1) α hx0).sub continuousAt_const)
    have hzero_ab : ∀ x ∈ Ioo a b,
        ∑ i : Fin S, h i * (φ i x - basisExpectation φ X μ i) = 0 :=
      eq_zero_on_Ioo_of_ae_eq_zero hdisj (hsub_uv.trans hsupp) hcont_comb hae_x
    set c₀ : ℝ := -∑ i : Fin S, h i * basisExpectation φ X μ i
    have hrew : ∀ x : ℝ,
        ∑ i : Fin S, h i * (φ i x - basisExpectation φ X μ i) =
          c₀ + ∑ i : Fin S, h i * φ i x := by
      intro x
      have hsub : (∑ i : Fin S, h i * φ i x) - (∑ i : Fin S, h i * basisExpectation φ X μ i) =
          ∑ i : Fin S, (h i * φ i x - h i * basisExpectation φ X μ i) :=
        (Finset.sum_sub_distrib (f := fun i : Fin S ↦ h i * φ i x)
          (g := fun i : Fin S ↦ h i * basisExpectation φ X μ i)).symm
      have ht : ∀ i : Fin S, h i * φ i x - h i * basisExpectation φ X μ i =
          h i * (φ i x - basisExpectation φ X μ i) := fun _ ↦ by ring
      simp_rw [ht] at hsub
      dsimp only [c₀]
      linarith
    have hlin_comb : ∀ x ∈ Ioo a b, c₀ + ∑ i : Fin S, h i * φ i x = 0 := by
      intro x hx
      rw [← hrew x]
      exact hzero_ab x hx
    by_cases hex0 : ∀ i : Fin S, patpExponent (i.1 + 1) α ≠ 0
    · have hall_zero :=
        (patpBasis_affine_linearIndependent_on_Ioo hab hdisj hα0 hαhalf hex0 hlin_comb).2
      exact hh (funext hall_zero)
    · push Not at hex0
      obtain ⟨k₀, hk₀⟩ := hex0
      let i₀ : Fin S := ⟨0, Nat.zero_lt_of_lt k₀.2⟩
      have hX_int : Integrable X μ := by
        simpa [φ, i₀] using (hmem i₀).integrable one_le_two
      have hφk₀ : ∀ x : ℝ, φ k₀ x = Real.sign x := by
        intro x
        dsimp only [φ]
        rw [patpBasis_eq_fracPowerOdd (by omega), fracPowerOdd_def, hk₀, Real.rpow_zero, mul_one]
      have hq_inj : Function.Injective (fun i : Fin S ↦ patpExponent (i.1 + 1) α) := by
        intro i j hij
        ext
        by_contra hne
        exact patpExponent_ne_of_mem_Icc (i := i.1 + 1) (j := j.1 + 1)
          (by omega) (by omega) (by omega) hα0 hαhalf hij
      rcases hdisj with ha | hb
      · let coeff : Fin S → ℝ := Function.update h k₀ (c₀ + h k₀)
        have hpow : ∀ x ∈ Ioo a b,
            ∑ i : Fin S, coeff i * x ^ patpExponent (i.1 + 1) α = 0 := by
          intro x hx
          have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
          simp only [coeff, Function.update_self, hk₀, Real.rpow_zero, mul_one]
          have htail : ∑ i ∈ Finset.univ.erase k₀,
              Function.update h k₀ (c₀ + h k₀) i * x ^ patpExponent (i.1 + 1) α =
                ∑ i ∈ Finset.univ.erase k₀, h i * φ i x := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            dsimp only [φ]
            rw [patpBasis_eq_fracPowerOdd (by omega), fracPowerOdd_def,
              Real.sign_of_pos hxpos, abs_of_pos hxpos, one_mul]
          rw [htail]
          have hcomb := hlin_comb x hx
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hφk₀ x,
            Real.sign_of_pos hxpos, mul_one] at hcomb
          linarith
        have hall := linearIndependent_rpow_on_Ioo ha hab hq_inj hpow
        have h_other : ∀ i : Fin S, i ≠ k₀ → h i = 0 := by
          intro i hi
          have h0 := hall i
          dsimp only [coeff] at h0
          rwa [Function.update_of_ne hi] at h0
        have hc₀_eq : c₀ = -h k₀ := by
          have h0 := hall k₀
          dsimp only [coeff] at h0
          rw [Function.update_self] at h0
          linarith
        have hk₀_ne : h k₀ ≠ 0 := by
          intro hk0
          apply hh
          ext i
          by_cases hi : i = k₀
          · subst hi; exact hk0
          · exact h_other i hi
        have hae_pos : ∀ᵐ ω ∂μ, 0 < X ω := by
          filter_upwards [hae_ω] with ω hω
          rw [hrew (X ω), Finset.sum_eq_single k₀ (fun i _ hi ↦ by simp [h_other i hi])
            (fun hk ↦ absurd (Finset.mem_univ k₀) hk), hc₀_eq, hφk₀ (X ω)] at hω
          have hsign1 : Real.sign (X ω) = 1 := by
            have hmul0 : h k₀ * (Real.sign (X ω) - 1) = 0 := by linarith
            rcases mul_eq_zero.mp hmul0 with h0 | h0
            · exact absurd h0 hk₀_ne
            · linarith
          rcases lt_trichotomy (X ω) 0 with hlt | heq | hgt
          · rw [Real.sign_of_neg hlt] at hsign1; norm_num at hsign1
          · rw [heq, Real.sign_zero] at hsign1; norm_num at hsign1
          · exact hgt
        have hae_zero : X =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (hae_pos.mono fun _ hp ↦ hp.le) hX_int).mp hcenter
        have hfalse : ∀ᵐ ω ∂μ, False := by
          filter_upwards [hae_pos, hae_zero] with ω hp hz
          dsimp only [Pi.zero_apply] at hz
          linarith
        have hemp : μ univ = 0 := by simpa using ae_iff.mp hfalse
        rw [IsProbabilityMeasure.measure_univ] at hemp
        exact one_ne_zero hemp
      · let coeff : Fin S → ℝ := Function.update (fun i ↦ -h i) k₀ (c₀ - h k₀)
        have hpow : ∀ y ∈ Ioo (-b) (-a),
            ∑ i : Fin S, coeff i * y ^ patpExponent (i.1 + 1) α = 0 := by
          intro y hy
          have hypos : 0 < y := lt_of_le_of_lt (neg_nonneg.mpr hb) hy.1
          have hneg_mem : -y ∈ Ioo a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
          simp only [coeff, Function.update_self, hk₀, Real.rpow_zero, mul_one]
          have htail : ∑ i ∈ Finset.univ.erase k₀,
              Function.update (fun j ↦ -h j) k₀ (c₀ - h k₀) i *
                y ^ patpExponent (i.1 + 1) α =
                  ∑ i ∈ Finset.univ.erase k₀, h i * φ i (-y) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            dsimp only [φ]
            rw [patpBasis_neg, patpBasis_eq_fracPowerOdd (by omega), fracPowerOdd_def,
              Real.sign_of_pos hypos, abs_of_pos hypos, one_mul]
            ring
          rw [htail]
          have hcomb := hlin_comb (-y) hneg_mem
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hφk₀ (-y),
            Real.sign_neg, Real.sign_of_pos hypos] at hcomb
          linarith
        have hall := linearIndependent_rpow_on_Ioo (neg_nonneg.mpr hb) (neg_lt_neg hab) hq_inj hpow
        have h_other : ∀ i : Fin S, i ≠ k₀ → h i = 0 := by
          intro i hi
          have h0 := hall i
          dsimp only [coeff] at h0
          rw [Function.update_of_ne hi] at h0
          linarith
        have hc₀_eq : c₀ = h k₀ := by
          have h0 := hall k₀
          dsimp only [coeff] at h0
          rw [Function.update_self] at h0
          linarith
        have hk₀_ne : h k₀ ≠ 0 := by
          intro hk0
          apply hh
          ext i
          by_cases hi : i = k₀
          · subst hi; exact hk0
          · exact h_other i hi
        have hae_neg : ∀ᵐ ω ∂μ, X ω < 0 := by
          filter_upwards [hae_ω] with ω hω
          rw [hrew (X ω), Finset.sum_eq_single k₀ (fun i _ hi ↦ by simp [h_other i hi])
            (fun hk ↦ absurd (Finset.mem_univ k₀) hk), hc₀_eq, hφk₀ (X ω)] at hω
          have hsign_neg1 : Real.sign (X ω) = -1 := by
            have hmul0 : h k₀ * (Real.sign (X ω) + 1) = 0 := by linarith
            rcases mul_eq_zero.mp hmul0 with h0 | h0
            · exact absurd h0 hk₀_ne
            · linarith
          rcases lt_trichotomy (X ω) 0 with hlt | heq | hgt
          · exact hlt
          · rw [heq, Real.sign_zero] at hsign_neg1; norm_num at hsign_neg1
          · rw [Real.sign_of_pos hgt] at hsign_neg1; norm_num at hsign_neg1
        have hcenter_neg : ∫ ω, -X ω ∂μ = 0 := by rw [integral_neg, hcenter, neg_zero]
        have hae_zero : (-X) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (hae_neg.mono fun _ hn ↦ neg_nonneg.mpr hn.le) hX_int.neg).mp hcenter_neg
        have hfalse : ∀ᵐ ω ∂μ, False := by
          filter_upwards [hae_neg, hae_zero] with ω hn hz
          dsimp only [Pi.neg_apply, Pi.zero_apply] at hz
          linarith
        have hemp : μ univ = 0 := by simpa using ae_iff.mp hfalse
        rw [IsProbabilityMeasure.measure_univ] at hemp
        exact one_ne_zero hemp
  · exact hpos

/-- **Headline Theorem 3.3**: for a centered random variable $X$
($\mathbb{E}[X] = 0$, §3.1) whose distribution support contains a nonempty open interval $(u, v)$
and satisfies $\mathbb{E}[|X|^{p_i(\alpha) + p_j(\alpha)}] < \infty$ for all $1 \le i, j \le S$,
every $\alpha \in [0, 1] \setminus \{1/2\}$ yields both linear independence of the Form-B PATP
basis in $L_2(\mu)$ and positive definiteness of $\mathbf{F}_S(\alpha)$. -/
theorem patpBasis_linearIndependent_L2_and_posDef {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hcenter : ∫ ω, X ω ∂μ = 0)
    {u v : ℝ} (huv : u < v) (hsupp : Ioo u v ⊆ (μ.map X).support)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1 \ {1 / 2})
    (hmom : ∀ i j : Fin S,
      Integrable (fun ω ↦ |X ω| ^ (patpExponent (i.1 + 1) α + patpExponent (j.1 + 1) α)) μ) :
    LinearIndependent ℝ
        (fun i : Fin S ↦ (memLp_patpBasis_of_integrable_rpow_add hX hmom i).toLp
          (fun ω ↦ patpBasis (i.1 + 1) α (X ω))) ∧
      (correlantMatrix (fun i : Fin S ↦ patpBasis (i.1 + 1) α) X μ).PosDef := by
  have hmem := memLp_patpBasis_of_integrable_rpow_add hX hmom
  have hα0 : 0 ≤ α := hα.1.1
  have hαhalf : α ≠ 1 / 2 := hα.2
  exact ⟨patpBasis_linearIndependent_L2 hX huv hsupp hα0 hαhalf hmem,
    patpCorrelantMatrix_posDef hX hcenter huv hsupp hα0 hαhalf hmem⟩

/-- Positivity of the PATP polynomial body $\Delta_S(\alpha) = \det \mathbf{F}_S(\alpha) > 0$
for a centered random variable under support, moment, and $\alpha \neq 1/2$ hypotheses. -/
theorem patpBody_pos {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hcenter : ∫ ω, X ω ∂μ = 0)
    {u v : ℝ} (huv : u < v) (hsupp : Ioo u v ⊆ (μ.map X).support)
    {α : ℝ} (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2)
    (hmem : ∀ i : Fin S, MemLp (fun ω ↦ patpBasis (i.1 + 1) α (X ω)) 2 μ) :
    0 < polynomialBody (fun i : Fin S ↦ patpBasis (i.1 + 1) α) X μ :=
  (patpCorrelantMatrix_posDef hX hcenter huv hsupp hα0 hαhalf hmem).det_pos

/-- Degeneracy at $\alpha = 1/2$: for every degree $S \ge 2$, all basis functions coincide at
$\alpha = 1/2$, so $\Delta_S(1/2) = \det \mathbf{F}_S(1/2) = 0$. -/
theorem patpBody_half_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ} (hS : 2 ≤ S) (X : Ω → ℝ) (μ : Measure Ω) :
    polynomialBody (fun i : Fin S ↦ patpBasis (i.1 + 1) (1 / 2)) X μ = 0 := by
  let i₀ : Fin S := ⟨0, by omega⟩
  let i₁ : Fin S := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hcol : (correlantMatrix (fun i : Fin S ↦ patpBasis (i.1 + 1) (1 / 2)) X μ)ᵀ i₀ =
      (correlantMatrix (fun i : Fin S ↦ patpBasis (i.1 + 1) (1 / 2)) X μ)ᵀ i₁ := by
    ext j
    simp only [Matrix.transpose_apply, correlantMatrix_apply, patpBasis_half]
  rw [polynomialBody_def, ← Matrix.det_transpose]
  exact Matrix.det_zero_of_row_eq hne hcol

/-! ### Uncentered counterexample to boxed Theorem 3.3 at $S = 6, \alpha = 1/5$ -/

/-- The support of `TauCeti.Probability.uniformMeasure 1 2` contains the open interval $(1, 2)$. -/
theorem uniformOneTwoMeasure_support_superset :
    Ioo (1 : ℝ) 2 ⊆ ((TauCeti.Probability.uniformMeasure 1 2).map id).support := by
  intro x hx
  rw [Measure.map_id, Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
  have hopen : IsOpen (V ∩ Ioo (1 : ℝ) 2) := hV_open.inter isOpen_Ioo
  have hvol : 0 < volume (V ∩ Ioo (1 : ℝ) 2) := hopen.measure_pos volume ⟨x, hxV, hx⟩
  have hsub : V ∩ Ioo (1 : ℝ) 2 ⊆ U ∩ Ioc (1 : ℝ) 2 :=
    fun y hy ↦ ⟨hVU hy.1, Ioo_subset_Ioc_self hy.2⟩
  have hmeas_pos : 0 < volume (U ∩ Ioc (1 : ℝ) 2) := lt_of_lt_of_le hvol (measure_mono hsub)
  rw [TauCeti.Probability.uniformMeasure_apply]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp)) hmeas_pos.ne'

/-- Every real power $|x|^q$ ($q \in \mathbb{R}$) is integrable against
`TauCeti.Probability.uniformMeasure 1 2`. -/
theorem uniformOneTwoMeasure_integrable_rpow_abs (q : ℝ) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (TauCeti.Probability.uniformMeasure 1 2) := by
  refine (integrable_const (max (2 ^ q) 1)).mono'
    (measurable_fracPowerEven q).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q),
    abs_of_pos (lt_trans zero_lt_one hx.1)]
  rcases le_or_gt 0 q with hq | hq
  · exact le_trans (Real.rpow_le_rpow (by linarith [hx.1]) hx.2 hq) (le_max_left _ _)
  · exact le_trans (by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hx.1.le hq.le)
      (le_max_right _ _)

/-- **Uncentered counterexample to boxed Theorem 3.3**:
at $S = 6$ and $\alpha = 1/5 \in [0, 1] \setminus \{1/2\}$ on $\xi \sim \mathrm{Uniform}(1, 2)$
(`TauCeti.Probability.uniformMeasure 1 2`), all moments $\mathbb{E}[|\xi|^{p_i(1/5) + p_j(1/5)}]$
are finite and $\{\varphi_1, \dots, \varphi_6\}$ are linearly independent in
$L_2(\mathrm{Uniform}(1, 2))$, yet $p_6(1/5) = 0$ makes $\varphi_6(\xi; 1/5) = 1$ on $(1, 2]$, so
row $6$ of $\mathbf{F}_6(1/5)$ vanishes identically, $\Delta_6(1/5) = \det \mathbf{F}_6(1/5) = 0$,
and $\mathbf{F}_6(1/5)$ is not positive definite. -/
theorem uniformOneTwoMeasure_counterexample :
    (1 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 \ {1 / 2} ∧
      (∀ i j : Fin 6,
        Integrable (fun x : ℝ ↦
          |x| ^ (patpExponent (i.1 + 1) (1 / 5) + patpExponent (j.1 + 1) (1 / 5)))
          (TauCeti.Probability.uniformMeasure 1 2)) ∧
      LinearIndependent ℝ (fun i : Fin 6 ↦
        (memLp_patpBasis_of_integrable_rpow_add (S := 6) (X := id) (α := 1 / 5)
          aemeasurable_id
          (fun _ _ ↦ uniformOneTwoMeasure_integrable_rpow_abs _) i).toLp
          (fun x ↦ patpBasis (i.1 + 1) (1 / 5) x)) ∧
      polynomialBody (fun i : Fin 6 ↦ patpBasis (i.1 + 1) (1 / 5)) id
        (TauCeti.Probability.uniformMeasure 1 2) = 0 ∧
      ¬ (correlantMatrix (fun i : Fin 6 ↦ patpBasis (i.1 + 1) (1 / 5))
          id (TauCeti.Probability.uniformMeasure 1 2)).PosDef := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 : ℝ) < 2)
  have hα : (1 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 \ {1 / 2} := by
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    norm_num
  have hmom : ∀ i j : Fin 6,
      Integrable (fun x : ℝ ↦
        |x| ^ (patpExponent (i.1 + 1) (1 / 5) + patpExponent (j.1 + 1) (1 / 5)))
        (TauCeti.Probability.uniformMeasure 1 2) :=
    fun _ _ ↦ uniformOneTwoMeasure_integrable_rpow_abs _
  have hlin : LinearIndependent ℝ (fun i : Fin 6 ↦
      (memLp_patpBasis_of_integrable_rpow_add (S := 6) (X := id) (α := 1 / 5)
        aemeasurable_id hmom i).toLp (fun x ↦ patpBasis (i.1 + 1) (1 / 5) x)) :=
    patpBasis_linearIndependent_L2 aemeasurable_id (by norm_num : (1 : ℝ) < 2)
      uniformOneTwoMeasure_support_superset (by norm_num) (by norm_num)
      (memLp_patpBasis_of_integrable_rpow_add aemeasurable_id hmom)
  let φ : Fin 6 → ℝ → ℝ := fun i ↦ patpBasis (i.1 + 1) (1 / 5)
  let i₅ : Fin 6 := ⟨5, by omega⟩
  have hp6 : patpExponent 6 (1 / 5) = 0 := patpExponent_six_special_values.2.1
  have hae_one :
      (fun x : ℝ ↦ φ i₅ x) =ᵐ[TauCeti.Probability.uniformMeasure 1 2] fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    dsimp only [φ, i₅]
    rw [show (5 : ℕ) + 1 = 6 by norm_num, patpBasis_eq_fracPowerOdd (by omega),
      fracPowerOdd_def, hp6, Real.rpow_zero, mul_one,
      Real.sign_of_pos (lt_trans zero_lt_one hx.1)]
  have hrow : ∀ j : Fin 6,
      correlantMatrix φ id (TauCeti.Probability.uniformMeasure 1 2) i₅ j = 0 := by
    intro j
    rw [correlantMatrix_apply]
    simp only [id_eq]
    have hmean : ∫ x, φ i₅ x ∂TauCeti.Probability.uniformMeasure 1 2 = 1 := by
      rw [integral_congr_ae hae_one, integral_const, probReal_univ, one_smul]
    have hcross : ∫ x, φ i₅ x * φ j x ∂TauCeti.Probability.uniformMeasure 1 2 =
        ∫ x, φ j x ∂TauCeti.Probability.uniformMeasure 1 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hae_one] with x hx
      rw [hx, one_mul]
    rw [hmean, hcross, one_mul, sub_self]
  have hdet : polynomialBody φ id (TauCeti.Probability.uniformMeasure 1 2) = 0 := by
    rw [polynomialBody_def]
    exact Matrix.det_eq_zero_of_row_eq_zero i₅ hrow
  have hnot_pos : ¬ (correlantMatrix φ id (TauCeti.Probability.uniformMeasure 1 2)).PosDef := by
    intro hpd
    have hpos := hpd.det_pos
    rw [← polynomialBody_def, hdet] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hα, hmom, hlin, hdet, hnot_pos⟩

/-- Explicit formal negation of the uncentered boxed statement of Theorem 3.3
(`sec3_patp_definition.tex`, lines 294–304). -/
theorem not_uncentered_patpCorrelantMatrix_posDef :
    ¬ ∀ (S : ℕ) (X : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        AEMeasurable X μ →
        (∃ u v : ℝ, u < v ∧ Ioo u v ⊆ (μ.map X).support) →
        ∀ α ∈ Icc (0 : ℝ) 1 \ {1 / 2},
          (∀ i j : Fin S,
            Integrable
              (fun ω ↦ |X ω| ^ (patpExponent (i.1 + 1) α + patpExponent (j.1 + 1) α)) μ) →
          (correlantMatrix (fun i : Fin S ↦ patpBasis (i.1 + 1) α) X μ).PosDef := by
  intro hall
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hα, hmom, _, _, hnot_pos⟩ := uniformOneTwoMeasure_counterexample
  exact hnot_pos (hall 6 id (TauCeti.Probability.uniformMeasure 1 2) aemeasurable_id
    ⟨1, 2, by norm_num, uniformOneTwoMeasure_support_superset⟩ (1 / 5) hα hmom)

end Papers.arxiv_2605_14610
