module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruicheng Ao, Hongyu Chen, Haoyang Liu,
   David Simchi-Levi, Will Wei Sun, "PPI-SVRG: Unifying Prediction-Powered Inference and
   Variance Reduction for Semi-Supervised Optimization", arXiv:2601.21470 (v1),
   https://arxiv.org/abs/2601.21470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulation and Control-Variate Update Dynamics

Formalizes the semi-supervised stochastic optimization formulation, the population expected loss
and gradient, the coupled sample-level Prediction-Powered Inference (PPI) augmented empirical
objective and its unbiasedness, the SVRG and PPI-SVRG control-variate update rules, their
structural equivalence when predictions match labels, and multi-step inner-loop trajectories from
Sections 3 and 4.1 of `arXiv:2601.21470v1`.

## Main declarations

* `Papers.arxiv_2601_21470.populationLoss`, `Papers.arxiv_2601_21470.populationGrad`:
  population expected loss $L_\theta = \mathbb{E}[\ell_\theta(X, Y)]$ and
  expected gradient $\mathbb{E}[\nabla_\theta \ell_\theta(X, Y)]$.
* `Papers.arxiv_2601_21470.sampleLoss`, `Papers.arxiv_2601_21470.empiricalLoss`,
  `Papers.arxiv_2601_21470.empiricalGrad`,
  `Papers.arxiv_2601_21470.hasFDerivAt_empiricalLoss`,
  `Papers.arxiv_2601_21470.hasLipschitzGrad_empiricalLoss`,
  `Papers.arxiv_2601_21470.convexOn_empiricalLoss`: empirical loss $L_\theta^n$ and gradient
  $\nabla_\theta L_\theta^n$, preserving `TauCeti.HasLipschitzGrad` smoothness and convexity.
* `Papers.arxiv_2601_21470.ppiObjective`, `Papers.arxiv_2601_21470.ppiObjectiveSample`,
  `Papers.arxiv_2601_21470.ppiGrad`, `Papers.arxiv_2601_21470.hasFDerivAt_ppiObjective`,
  `Papers.arxiv_2601_21470.integral_empiricalLoss_eq_populationLoss`,
  `Papers.arxiv_2601_21470.integral_ppiObjective_eq_populationLoss`,
  `Papers.arxiv_2601_21470.integral_ppiObjectiveSample_eq_populationLoss`: PPI-augmented
  empirical objective $L_\theta^{\mathrm{PPI}}$ in both indexed and
  coupled `(X, Y, F)` data-model form, its gradient decomposition, and unbiasedness of $L_\theta^n$
  and $L_\theta^{\mathrm{PPI}}$.
* `Papers.arxiv_2601_21470.svrgDir`, `Papers.arxiv_2601_21470.svrgStep`,
  `Papers.arxiv_2601_21470.ppiSnapGrad`, `Papers.arxiv_2601_21470.ppiSvrgResidual`,
  `Papers.arxiv_2601_21470.ppiSvrgDir`, `Papers.arxiv_2601_21470.ppiSvrgStep`,
  `Papers.arxiv_2601_21470.ppiSvrgPath`: SVRG and PPI-SVRG update directions, residual-plus-anchor
  decomposition, conditional unbiasedness, exact reduction of PPI-SVRG to SVRG when $g = \ell$ and
  $F = Y$, and inner-loop sample trajectories.

## Source correspondence

From `arXiv:2601.21470`, Section 3 and Section 4.1:

* `\label{eq:objective}`: `Papers.arxiv_2601_21470.populationLoss`,
  `Papers.arxiv_2601_21470.populationGrad`.
* `\label{eq:objective_empirical}`: `Papers.arxiv_2601_21470.sampleLoss`,
  `Papers.arxiv_2601_21470.empiricalLoss`, `Papers.arxiv_2601_21470.empiricalGrad`,
  `Papers.arxiv_2601_21470.hasFDerivAt_empiricalLoss`,
  `Papers.arxiv_2601_21470.integral_empiricalLoss_eq_populationLoss`.
* `\label{eq:objective_ppi}`: `Papers.arxiv_2601_21470.ppiObjective`,
  `Papers.arxiv_2601_21470.ppiObjectiveSample`,
  `Papers.arxiv_2601_21470.ppiObjectiveSample_eq_ppiObjective`,
  `Papers.arxiv_2601_21470.ppiGrad`, `Papers.arxiv_2601_21470.hasFDerivAt_ppiObjective`,
  `Papers.arxiv_2601_21470.integral_ppiObjective_eq_populationLoss`,
  `Papers.arxiv_2601_21470.integral_ppiObjectiveSample_eq_populationLoss`.
* `\label{eq:update_svrg}`: `Papers.arxiv_2601_21470.svrgDir`,
  `Papers.arxiv_2601_21470.svrgStep`.
* `\label{eq:assump_svrg_smooth}`, `\label{eq:assump_svrg_convex}`:
  `Papers.arxiv_2601_21470.hasLipschitzGrad_empiricalLoss`,
  `Papers.arxiv_2601_21470.convexOn_empiricalLoss`.
* `\label{eq:augmented_gradient_ppi}`, `\label{alg:ppi_svrg}`:
  `Papers.arxiv_2601_21470.ppiSnapGrad`, `Papers.arxiv_2601_21470.ppiSvrgResidual`,
  `Papers.arxiv_2601_21470.ppiSvrgDir`, `Papers.arxiv_2601_21470.ppiSvrgStep`,
  `Papers.arxiv_2601_21470.ppiSvrgDir_eq_svrgDir`,
  `Papers.arxiv_2601_21470.ppiSvrgStep_eq_svrgStep`,
  `Papers.arxiv_2601_21470.ppiSvrgPath`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_21470

/-! ### Population, empirical, and PPI-augmented objectives -/

section ObjectiveDefs

variable {E : Type*}

/-- Population expected loss $L_\theta = \mathbb{E}[\ell_\theta(X, Y)]$.
-/
def populationLoss {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ell : Ω → E → ℝ) (θ : E) : ℝ :=
  ∫ ω, ell ω θ ∂μ

/-- Defining formula for `populationLoss`. -/
theorem populationLoss_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ell : Ω → E → ℝ) (θ : E) :
    populationLoss μ ell θ = ∫ ω, ell ω θ ∂μ := by rfl

/-- Per-sample loss $\ell_\theta(X^i, Y^i)$ evaluated at sample `i` of a dataset `(X, Y)`. -/
def sampleLoss {𝓧 𝓨 : Type*} {m : ℕ} (X : Fin m → 𝓧) (Y : Fin m → 𝓨)
    (ell : 𝓧 → 𝓨 → E → ℝ) (i : Fin m) (θ : E) : ℝ :=
  ell (X i) (Y i) θ

/-- Defining formula for `sampleLoss`. -/
@[simp, grind =]
theorem sampleLoss_def {𝓧 𝓨 : Type*} {m : ℕ} (X : Fin m → 𝓧) (Y : Fin m → 𝓨)
    (ell : 𝓧 → 𝓨 → E → ℝ) (i : Fin m) (θ : E) :
    sampleLoss X Y ell i θ = ell (X i) (Y i) θ := by rfl

/-- Empirical loss $L_\theta^n = \frac{1}{n}\sum_{i=1}^n \ell_i(\theta)$ over $n$ labeled
samples. -/
def empiricalLoss (n : ℕ) (ell : Fin n → E → ℝ) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ell i θ

/-- Defining formula for `empiricalLoss`. -/
theorem empiricalLoss_def (n : ℕ) (ell : Fin n → E → ℝ) (θ : E) :
    empiricalLoss n ell θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ell i θ := by rfl

/-- Prediction-Powered Inference (PPI) augmented empirical objective
$L_\theta^{\mathrm{PPI}} = \frac{1}{n}\sum_{i=1}^n \ell_i(\theta) +
(\frac{1}{N+n}\sum_{j=1}^{N+n} g^{\mathrm{all}}_j(\theta) -
\frac{1}{n}\sum_{i=1}^n g^{\mathrm{lab}}_i(\theta))$. -/
def ppiObjective (n N : ℕ) (ell : Fin n → E → ℝ) (gAll : Fin (N + n) → E → ℝ)
    (gLab : Fin n → E → ℝ) (θ : E) : ℝ :=
  empiricalLoss n ell θ + (empiricalLoss (N + n) gAll θ - empiricalLoss n gLab θ)

/-- Defining formula for `ppiObjective`. -/
theorem ppiObjective_def (n N : ℕ) (ell : Fin n → E → ℝ) (gAll : Fin (N + n) → E → ℝ)
    (gLab : Fin n → E → ℝ) (θ : E) :
    ppiObjective n N ell gAll gLab θ =
      empiricalLoss n ell θ + (empiricalLoss (N + n) gAll θ - empiricalLoss n gLab θ) := by rfl

/-- When the pooled and labeled auxiliary empirical losses coincide, the control-variate correction
vanishes and `ppiObjective` equals `empiricalLoss`. -/
@[simp, grind =]
theorem ppiObjective_eq_empiricalLoss_of_eq {n N : ℕ} {ell : Fin n → E → ℝ}
    {gAll : Fin (N + n) → E → ℝ} {gLab : Fin n → E → ℝ} {θ : E}
    (h : empiricalLoss (N + n) gAll θ = empiricalLoss n gLab θ) :
    ppiObjective n N ell gAll gLab θ = empiricalLoss n ell θ := by
  simp [ppiObjective, h]

/-- Coupled `(X, Y, F)` sample-level PPI augmented empirical objective,
where the labeled auxiliary terms `(X ∘ Fin.castAdd N, F ∘ Fin.castAdd N)` are explicitly coupled
as the first `n` items of the `n + N` pooled samples `(X, F)`. -/
def ppiObjectiveSample {𝓧 𝓨 𝓕 : Type*} (n N : ℕ) (X : Fin (n + N) → 𝓧) (Y : Fin n → 𝓨)
    (F : Fin (n + N) → 𝓕) (ell : 𝓧 → 𝓨 → E → ℝ) (g : 𝓧 → 𝓕 → E → ℝ) (θ : E) : ℝ :=
  empiricalLoss n (sampleLoss (X ∘ Fin.castAdd N) Y ell) θ +
    (empiricalLoss (n + N) (sampleLoss X F g) θ -
      empiricalLoss n (sampleLoss (X ∘ Fin.castAdd N) (F ∘ Fin.castAdd N) g) θ)

/-- Defining formula for `ppiObjectiveSample`. -/
theorem ppiObjectiveSample_def {𝓧 𝓨 𝓕 : Type*} (n N : ℕ) (X : Fin (n + N) → 𝓧) (Y : Fin n → 𝓨)
    (F : Fin (n + N) → 𝓕) (ell : 𝓧 → 𝓨 → E → ℝ) (g : 𝓧 → 𝓕 → E → ℝ) (θ : E) :
    ppiObjectiveSample n N X Y F ell g θ =
      empiricalLoss n (sampleLoss (X ∘ Fin.castAdd N) Y ell) θ +
        (empiricalLoss (n + N) (sampleLoss X F g) θ -
          empiricalLoss n (sampleLoss (X ∘ Fin.castAdd N) (F ∘ Fin.castAdd N) g) θ) := by rfl

/-- The coupled sample-level PPI objective `ppiObjectiveSample` equals `ppiObjective` with the
corresponding labeled and reindexed pooled per-sample loss families. -/
theorem ppiObjectiveSample_eq_ppiObjective {𝓧 𝓨 𝓕 : Type*} (n N : ℕ) (X : Fin (n + N) → 𝓧)
    (Y : Fin n → 𝓨) (F : Fin (n + N) → 𝓕) (ell : 𝓧 → 𝓨 → E → ℝ) (g : 𝓧 → 𝓕 → E → ℝ)
    (θ : E) :
    ppiObjectiveSample n N X Y F ell g θ =
      ppiObjective n N (sampleLoss (X ∘ Fin.castAdd N) Y ell)
        (sampleLoss (X ∘ Fin.cast (Nat.add_comm N n)) (F ∘ Fin.cast (Nat.add_comm N n)) g)
        (sampleLoss (X ∘ Fin.castAdd N) (F ∘ Fin.castAdd N) g) θ := by
  simp only [ppiObjectiveSample_def, ppiObjective_def]
  have hpool :
      empiricalLoss (n + N) (sampleLoss X F g) θ =
        empiricalLoss (N + n)
          (sampleLoss (X ∘ Fin.cast (Nat.add_comm N n))
            (F ∘ Fin.cast (Nat.add_comm N n)) g) θ := by
    rw [empiricalLoss_def, empiricalLoss_def]
    have hcard : ((n + N : ℕ) : ℝ)⁻¹ = ((N + n : ℕ) : ℝ)⁻¹ := by rw [Nat.add_comm]
    rw [hcard]
    congr 1
    simp only [sampleLoss_def, Function.comp_apply]
    simpa only [finCongr_apply] using
      (Equiv.sum_comp (finCongr (Nat.add_comm N n))
        (fun j : Fin (n + N) ↦ g (X j) (F j) θ)).symm
  rw [hpool]

private lemma integral_empiricalLoss_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {n : ℕ} (hn : 0 < n) {f : Fin n → Ω → E → ℝ} {θ : E} {c : ℝ}
    (hInt : ∀ i : Fin n, Integrable (fun ω ↦ f i ω θ) P)
    (hExp : ∀ i : Fin n, ∫ ω, f i ω θ ∂P = c) :
    ∫ ω, empiricalLoss n (fun i ↦ f i ω) θ ∂P = c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [empiricalLoss_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hInt i]
  simp only [hExp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn0, one_mul]

private lemma integrable_empiricalLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {n : ℕ} {f : Fin n → Ω → E → ℝ} {θ : E}
    (hInt : ∀ i : Fin n, Integrable (fun ω ↦ f i ω θ) P) :
    Integrable (fun ω ↦ empiricalLoss n (fun i ↦ f i ω) θ) P := by
  simp only [empiricalLoss_def]
  exact (integrable_finsetSum _ fun i _ ↦ hInt i).const_mul (n : ℝ)⁻¹

/-- Unbiasedness of the empirical loss $L_\theta^n$: when `0 < n` and each integrable sample loss
has expectation equal to `populationLoss P ellPop θ`, the expected empirical loss equals
`populationLoss P ellPop θ`. -/
theorem integral_empiricalLoss_eq_populationLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {n : ℕ} (hn : 0 < n) {ell : Fin n → Ω → E → ℝ}
    {ellPop : Ω → E → ℝ} {θ : E}
    (hInt : ∀ i : Fin n, Integrable (fun ω ↦ ell i ω θ) P)
    (hExp : ∀ i : Fin n, ∫ ω, ell i ω θ ∂P = populationLoss P ellPop θ) :
    ∫ ω, empiricalLoss n (fun i ↦ ell i ω) θ ∂P = populationLoss P ellPop θ :=
  integral_empiricalLoss_eq hn hInt hExp

/-- Unbiasedness of the PPI-augmented objective $L_\theta^{\mathrm{PPI}}$: when `0 < n`, every
labeled loss has expectation `populationLoss P ellPop θ`, and every pooled and labeled auxiliary
term shares a common expectation `μg`, the control-variate correction has zero expectation and
$\mathbb{E}[L_\theta^{\mathrm{PPI}}] = L_\theta$. -/
theorem integral_ppiObjective_eq_populationLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {n N : ℕ} (hn : 0 < n) {ell : Fin n → Ω → E → ℝ}
    {gAll : Fin (N + n) → Ω → E → ℝ} {gLab : Fin n → Ω → E → ℝ} {ellPop : Ω → E → ℝ}
    {μg : ℝ} {θ : E}
    (hIntEll : ∀ i : Fin n, Integrable (fun ω ↦ ell i ω θ) P)
    (hIntGAll : ∀ j : Fin (N + n), Integrable (fun ω ↦ gAll j ω θ) P)
    (hIntGLab : ∀ i : Fin n, Integrable (fun ω ↦ gLab i ω θ) P)
    (hEll : ∀ i : Fin n, ∫ ω, ell i ω θ ∂P = populationLoss P ellPop θ)
    (hGAll : ∀ j : Fin (N + n), ∫ ω, gAll j ω θ ∂P = μg)
    (hGLab : ∀ i : Fin n, ∫ ω, gLab i ω θ ∂P = μg) :
    ∫ ω, ppiObjective n N (fun i ↦ ell i ω) (fun j ↦ gAll j ω) (fun i ↦ gLab i ω) θ ∂P =
      populationLoss P ellPop θ := by
  have h1 := integrable_empiricalLoss hIntEll
  have h2 := integrable_empiricalLoss hIntGAll
  have h3 := integrable_empiricalLoss hIntGLab
  have hNn : 0 < N + n := Nat.add_pos_right N hn
  simp only [ppiObjective_def]
  rw [integral_add h1 (h2.sub' h3), integral_sub h2 h3,
    integral_empiricalLoss_eq hn hIntEll hEll,
    integral_empiricalLoss_eq hNn hIntGAll hGAll,
    integral_empiricalLoss_eq hn hIntGLab hGLab, sub_self, add_zero]

/-- Unbiasedness of the coupled `(X, Y, F)` PPI objective `ppiObjectiveSample`: on any measure
space `(Ω, P)` with `0 < n`, if each labeled pair `(X^i, Y^i)` has expected loss
`populationLoss P (fun ω ↦ ell (X0 ω) (Y0 ω)) θ` and all `n + N` pairs `(X^j, F^j)` share a common
auxiliary expectation `μg`, then
$\mathbb{E}[L_\theta^{\mathrm{PPI}}] = L_\theta$. -/
theorem integral_ppiObjectiveSample_eq_populationLoss {Ω 𝓧 𝓨 𝓕 : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {n N : ℕ} (hn : 0 < n)
    {X : Fin (n + N) → Ω → 𝓧} {Y : Fin n → Ω → 𝓨} {F : Fin (n + N) → Ω → 𝓕}
    {ell : 𝓧 → 𝓨 → E → ℝ} {g : 𝓧 → 𝓕 → E → ℝ}
    {X0 : Ω → 𝓧} {Y0 : Ω → 𝓨} {μg : ℝ} {θ : E}
    (hIntEll : ∀ i : Fin n, Integrable (fun ω ↦ ell (X (Fin.castAdd N i) ω) (Y i ω) θ) P)
    (hIntG : ∀ j : Fin (n + N), Integrable (fun ω ↦ g (X j ω) (F j ω) θ) P)
    (hEll : ∀ i : Fin n,
      ∫ ω, ell (X (Fin.castAdd N i) ω) (Y i ω) θ ∂P =
        populationLoss P (fun ω ↦ ell (X0 ω) (Y0 ω)) θ)
    (hG : ∀ j : Fin (n + N), ∫ ω, g (X j ω) (F j ω) θ ∂P = μg) :
    ∫ ω, ppiObjectiveSample n N (fun j ↦ X j ω) (fun i ↦ Y i ω) (fun j ↦ F j ω) ell g θ ∂P =
      populationLoss P (fun ω ↦ ell (X0 ω) (Y0 ω)) θ := by
  have hEq :
      (fun ω ↦ ppiObjectiveSample n N (fun j ↦ X j ω) (fun i ↦ Y i ω) (fun j ↦ F j ω) ell g θ) =
        (fun ω ↦ ppiObjective n N
          (fun i θ' ↦ ell (X (Fin.castAdd N i) ω) (Y i ω) θ')
          (fun j θ' ↦ g (X (Fin.cast (Nat.add_comm N n) j) ω)
            (F (Fin.cast (Nat.add_comm N n) j) ω) θ')
          (fun i θ' ↦ g (X (Fin.castAdd N i) ω) (F (Fin.castAdd N i) ω) θ') θ) := by
    ext ω
    exact ppiObjectiveSample_eq_ppiObjective n N (fun j ↦ X j ω) (fun i ↦ Y i ω)
      (fun j ↦ F j ω) ell g θ
  rw [hEq]
  exact integral_ppiObjective_eq_populationLoss hn hIntEll
    (fun j ↦ hIntG (Fin.cast (Nat.add_comm N n) j))
    (fun i ↦ hIntG (Fin.castAdd N i))
    hEll
    (fun j ↦ hG (Fin.cast (Nat.add_comm N n) j))
    (fun i ↦ hG (Fin.castAdd N i))

end ObjectiveDefs

section GradDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Empirical gradient
$\nabla_\theta L_\theta^n = \frac{1}{n}\sum_{i=1}^n \nabla_\theta \ell_i(\theta)$ over $n$
samples. -/
def empiricalGrad (n : ℕ) (gradEll : Fin n → E → E) (θ : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gradEll i θ

/-- Defining formula for `empiricalGrad`. -/
theorem empiricalGrad_def (n : ℕ) (gradEll : Fin n → E → E) (θ : E) :
    empiricalGrad n gradEll θ = (n : ℝ)⁻¹ • ∑ i : Fin n, gradEll i θ := by rfl

/-- Gradient of the PPI-augmented objective $L_\theta^{\mathrm{PPI}}$, decomposing into the
empirical supervised gradient and the control-variate difference between the pooled and labeled
auxiliary gradients. -/
def ppiGrad (n N : ℕ) (gradEll : Fin n → E → E) (gradGAll : Fin (N + n) → E → E)
    (gradGLab : Fin n → E → E) (θ : E) : E :=
  empiricalGrad n gradEll θ + (empiricalGrad (N + n) gradGAll θ - empiricalGrad n gradGLab θ)

/-- Defining formula for `ppiGrad`. -/
theorem ppiGrad_def (n N : ℕ) (gradEll : Fin n → E → E) (gradGAll : Fin (N + n) → E → E)
    (gradGLab : Fin n → E → E) (θ : E) :
    ppiGrad n N gradEll gradGAll gradGLab θ =
      empiricalGrad n gradEll θ +
        (empiricalGrad (N + n) gradGAll θ - empiricalGrad n gradGLab θ) := by rfl

/-- When the pooled and labeled auxiliary empirical gradients coincide, `ppiGrad` equals
`empiricalGrad`. -/
@[simp, grind =]
theorem ppiGrad_eq_empiricalGrad_of_eq {n N : ℕ} {gradEll : Fin n → E → E}
    {gradGAll : Fin (N + n) → E → E} {gradGLab : Fin n → E → E} {θ : E}
    (h : empiricalGrad (N + n) gradGAll θ = empiricalGrad n gradGLab θ) :
    ppiGrad n N gradEll gradGAll gradGLab θ = empiricalGrad n gradEll θ := by
  simp [ppiGrad, h]

end GradDefs

section PopulationGradDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Population expected gradient $\mathbb{E}[\nabla_\theta \ell_\theta(X, Y)]$. -/
def populationGrad {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (gradEll : Ω → E → E) (θ : E) : E :=
  ∫ ω, gradEll ω θ ∂μ

/-- Defining formula for `populationGrad`. -/
theorem populationGrad_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (gradEll : Ω → E → E) (θ : E) :
    populationGrad μ gradEll θ = ∫ ω, gradEll ω θ ∂μ := by rfl

end PopulationGradDefs

section ObjectiveSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If every component loss `ell i` is convex on `univ`, then `empiricalLoss n ell` is convex on
`univ`. -/
theorem convexOn_empiricalLoss {n : ℕ} {ell : Fin n → E → ℝ}
    (hc : ∀ i : Fin n, ConvexOn ℝ univ (ell i)) :
    ConvexOn ℝ univ (empiricalLoss n ell) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [empiricalLoss_def, smul_eq_mul]
  have hsum : ∑ i : Fin n, ell i (a • x + b • y) ≤
      ∑ i : Fin n, (a * ell i x + b * ell i y) :=
    sum_le_sum fun i _ ↦ (hc i).2 trivial trivial ha hb hab
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, ell i (a • x + b • y)
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (a * ell i x + b * ell i y) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, ell i x) +
        b * ((n : ℝ)⁻¹ * ∑ i : Fin n, ell i y) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        ring

/-- The Fréchet derivative of `empiricalLoss n ell` at `θ` is given by inner product with
`empiricalGrad n gradEll θ`. -/
theorem hasFDerivAt_empiricalLoss {n : ℕ} {ell : Fin n → E → ℝ} {gradEll : Fin n → E → E}
    {θ : E} (hd : ∀ i : Fin n, HasFDerivAt (ell i) (innerSL ℝ (gradEll i θ)) θ) :
    HasFDerivAt (empiricalLoss n ell) (innerSL ℝ (empiricalGrad n gradEll θ)) θ := by
  have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin n, ell i x)
      (∑ i : Fin n, innerSL ℝ (gradEll i θ)) θ :=
    HasFDerivAt.fun_sum fun i _ ↦ hd i
  have hmul : HasFDerivAt (empiricalLoss n ell)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradEll i θ)) θ :=
    hsum.const_mul (n : ℝ)⁻¹
  have hlin : (n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradEll i θ) =
      innerSL ℝ (empiricalGrad n gradEll θ) := by
    rw [empiricalGrad_def, map_smul, map_sum]
  exact hlin ▸ hmul

/-- At any global minimizer `θStar` of a differentiable `empiricalLoss n ell`, the empirical
gradient vanishes: `empiricalGrad n gradEll θStar = 0`. -/
theorem empiricalGrad_eq_zero_of_isMin {n : ℕ} {lam : ℝ} {ell : Fin n → E → ℝ}
    {gradEll : Fin n → E → E} {θStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad lam (empiricalLoss n ell) (empiricalGrad n gradEll))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) :
    empiricalGrad n gradEll θStar = 0 :=
  hsmooth.grad_eq_zero_of_isMin hmin

/-- If every component loss `ell i` is `λ`-smooth with gradient `gradEll i`, then the empirical
loss `empiricalLoss n ell` is `λ`-smooth with gradient `empiricalGrad n gradEll`. -/
theorem hasLipschitzGrad_empiricalLoss {n : ℕ} {lam : ℝ} {ell : Fin n → E → ℝ}
    {gradEll : Fin n → E → E} (hlam : 0 ≤ lam)
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i)) :
    TauCeti.HasLipschitzGrad lam (empiricalLoss n ell) (empiricalGrad n gradEll) := by
  refine ⟨hlam, fun θ ↦ hasFDerivAt_empiricalLoss fun i ↦ (hs i).hasFDerivAt θ, fun x y ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [empiricalGrad_def, Nat.cast_zero, inv_zero, zero_smul, sub_self, norm_zero]
    exact mul_nonneg hlam (norm_nonneg _)
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hsub : empiricalGrad n gradEll x - empiricalGrad n gradEll y =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (gradEll i x - gradEll i y) := by
      simp only [empiricalGrad_def, ← smul_sub, sum_sub_distrib]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
    calc
      (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradEll i x - gradEll i y)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradEll i x - gradEll i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (lam * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hs i).lipschitz x y)
            (inv_nonneg.2 (Nat.cast_nonneg n))
      _ = lam * ‖x - y‖ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn0, one_mul]

/-- The Fréchet derivative of `ppiObjective` at `θ` is given by inner product with
`ppiGrad n N gradEll gradGAll gradGLab θ`. -/
theorem hasFDerivAt_ppiObjective {n N : ℕ} {ell : Fin n → E → ℝ}
    {gAll : Fin (N + n) → E → ℝ} {gLab : Fin n → E → ℝ} {gradEll : Fin n → E → E}
    {gradGAll : Fin (N + n) → E → E} {gradGLab : Fin n → E → E} {θ : E}
    (hEll : ∀ i : Fin n, HasFDerivAt (ell i) (innerSL ℝ (gradEll i θ)) θ)
    (hGAll : ∀ j : Fin (N + n), HasFDerivAt (gAll j) (innerSL ℝ (gradGAll j θ)) θ)
    (hGLab : ∀ i : Fin n, HasFDerivAt (gLab i) (innerSL ℝ (gradGLab i θ)) θ) :
    HasFDerivAt (ppiObjective n N ell gAll gLab)
      (innerSL ℝ (ppiGrad n N gradEll gradGAll gradGLab θ)) θ := by
  have h1 := hasFDerivAt_empiricalLoss hEll
  have h2 := hasFDerivAt_empiricalLoss hGAll
  have h3 := hasFDerivAt_empiricalLoss hGLab
  have hcomb : HasFDerivAt (ppiObjective n N ell gAll gLab)
      (innerSL ℝ (empiricalGrad n gradEll θ) +
        (innerSL ℝ (empiricalGrad (N + n) gradGAll θ) -
          innerSL ℝ (empiricalGrad n gradGLab θ))) θ :=
    h1.add (h2.sub h3)
  have hlin : innerSL ℝ (empiricalGrad n gradEll θ) +
      (innerSL ℝ (empiricalGrad (N + n) gradGAll θ) -
        innerSL ℝ (empiricalGrad n gradGLab θ)) =
      innerSL ℝ (ppiGrad n N gradEll gradGAll gradGLab θ) := by
    rw [ppiGrad, map_add, map_sub]
  exact hlin ▸ hcomb

end ObjectiveSmoothness

/-! ### SVRG and PPI-SVRG control-variate updates and inner-loop trajectories -/

section UpdateDirs

variable {E : Type*} [AddCommGroup E]

/-- Residual term $\nabla_\theta \ell_\theta(X^i, Y^i) - \nabla_\theta g_{\tilde\theta_s}(X^i, F^i)$
of the PPI-SVRG update direction. -/
def ppiSvrgResidual (n : ℕ) (gradEll gradG : Fin n → E → E) (θ θSnap : E) (i : Fin n) : E :=
  gradEll i θ - gradG i θSnap

/-- Defining formula for `ppiSvrgResidual`. -/
theorem ppiSvrgResidual_def (n : ℕ) (gradEll gradG : Fin n → E → E) (θ θSnap : E) (i : Fin n) :
    ppiSvrgResidual n gradEll gradG θ θSnap i = gradEll i θ - gradG i θSnap := by rfl

/-- PPI-SVRG variance-reduced update direction
$v_t = \nabla_\theta \ell_\theta(X^i, Y^i) -
\nabla_\theta g_{\tilde\theta_s}(X^i, F^i) + \tilde\mu_s$. -/
def ppiSvrgDir (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (θ θSnap : E)
    (i : Fin n) : E :=
  gradEll i θ - gradG i θSnap + μSnap

/-- Defining formula for `ppiSvrgDir`. -/
theorem ppiSvrgDir_def (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (θ θSnap : E)
    (i : Fin n) :
    ppiSvrgDir n gradEll gradG μSnap θ θSnap i = gradEll i θ - gradG i θSnap + μSnap := by rfl

/-- Decomposition of the PPI-SVRG update direction into the control-variate residual plus the
snapshot anchor gradient $\tilde\mu_s$. -/
theorem ppiSvrgDir_eq_residual_add_anchor (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E)
    (θ θSnap : E) (i : Fin n) :
    ppiSvrgDir n gradEll gradG μSnap θ θSnap i =
      ppiSvrgResidual n gradEll gradG θ θSnap i + μSnap := by rfl

end UpdateDirs

section Updates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Standard SVRG variance-reduced update direction at sample `i`, current iterate `θ`, and
snapshot parameter `θSnap`. -/
def svrgDir (n : ℕ) (gradEll : Fin n → E → E) (θ θSnap : E) (i : Fin n) : E :=
  gradEll i θ - gradEll i θSnap + empiricalGrad n gradEll θSnap

/-- Defining formula for `svrgDir`. -/
theorem svrgDir_def (n : ℕ) (gradEll : Fin n → E → E) (θ θSnap : E) (i : Fin n) :
    svrgDir n gradEll θ θSnap i =
      gradEll i θ - gradEll i θSnap + empiricalGrad n gradEll θSnap := by rfl

/-- Standard SVRG parameter update step with step size `η`. -/
def svrgStep (n : ℕ) (gradEll : Fin n → E → E) (η : ℝ) (θ θSnap : E) (i : Fin n) : E :=
  θ - η • svrgDir n gradEll θ θSnap i

/-- Defining formula for `svrgStep`. -/
theorem svrgStep_def (n : ℕ) (gradEll : Fin n → E → E) (η : ℝ) (θ θSnap : E) (i : Fin n) :
    svrgStep n gradEll η θ θSnap i = θ - η • svrgDir n gradEll θ θSnap i := by rfl

/-- PPI-SVRG snapshot anchor gradient
$\tilde\mu_s = \frac{1}{M}\sum_{j=1}^M \nabla_\theta g_{\tilde\theta_s}(X^j, F^j)$ computed over
all $M = N + n$ samples with predictions. -/
def ppiSnapGrad (M : ℕ) (gradGAll : Fin M → E → E) (θSnap : E) : E :=
  empiricalGrad M gradGAll θSnap

/-- Defining formula for `ppiSnapGrad`. -/
theorem ppiSnapGrad_def (M : ℕ) (gradGAll : Fin M → E → E) (θSnap : E) :
    ppiSnapGrad M gradGAll θSnap = empiricalGrad M gradGAll θSnap := by rfl

/-- PPI-SVRG inner-loop update step $\theta_t = \theta_{t-1} - \eta v_t$. -/
def ppiSvrgStep (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) (θ θSnap : E)
    (i : Fin n) : E :=
  θ - η • ppiSvrgDir n gradEll gradG μSnap θ θSnap i

/-- Defining formula for `ppiSvrgStep`. -/
theorem ppiSvrgStep_def (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θ θSnap : E) (i : Fin n) :
    ppiSvrgStep n gradEll gradG μSnap η θ θSnap i =
      θ - η • ppiSvrgDir n gradEll gradG μSnap θ θSnap i := by rfl

/-- Exact structural reduction of PPI-SVRG to standard SVRG: when the auxiliary gradient equals the
supervised gradient ($g = \ell$ and $F = Y$) and the snapshot anchor is the empirical gradient,
`ppiSvrgDir` coincides with `svrgDir`. -/
@[simp, grind =]
theorem ppiSvrgDir_eq_svrgDir (n : ℕ) (gradEll : Fin n → E → E) (θ θSnap : E) (i : Fin n) :
    ppiSvrgDir n gradEll gradEll (empiricalGrad n gradEll θSnap) θ θSnap i =
      svrgDir n gradEll θ θSnap i := by
  rw [ppiSvrgDir_def, svrgDir_def]

/-- Exact structural reduction of the PPI-SVRG update step to the standard SVRG update step when
$g = \ell$ and $F = Y$. -/
@[simp, grind =]
theorem ppiSvrgStep_eq_svrgStep (n : ℕ) (gradEll : Fin n → E → E) (η : ℝ) (θ θSnap : E)
    (i : Fin n) :
    ppiSvrgStep n gradEll gradEll (empiricalGrad n gradEll θSnap) η θ θSnap i =
      svrgStep n gradEll η θ θSnap i := by
  rw [ppiSvrgStep_def, svrgStep_def, ppiSvrgDir_eq_svrgDir]

/-- Expected PPI-SVRG update direction under uniform sampling of `i : Fin n`:
$\mathbb{E}_i[v_t] = \nabla_\theta L_\theta^n +
(\tilde\mu_s - \nabla_\theta L_{\tilde\theta_s}^{n, g})$. -/
theorem avg_ppiSvrgDir_eq {n : ℕ} (hn : 0 < n) (gradEll gradG : Fin n → E → E) (μSnap : E)
    (θ θSnap : E) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, ppiSvrgDir n gradEll gradG μSnap θ θSnap i =
      empiricalGrad n gradEll θ + (μSnap - empiricalGrad n gradG θSnap) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [ppiSvrgDir, empiricalGrad_def, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, smul_add, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn0, one_smul]
  abel

/-- Conditional unbiasedness of the PPI-SVRG update direction when the snapshot anchor equals the
labeled expectation of the auxiliary gradient:
$\mathbb{E}_i[v_t] = \nabla_\theta L_\theta^n$. -/
@[simp, grind =]
theorem avg_ppiSvrgDir_eq_empiricalGrad {n : ℕ} (hn : 0 < n) (gradEll gradG : Fin n → E → E)
    (θ θSnap : E) :
    (n : ℝ)⁻¹ • ∑ i : Fin n,
        ppiSvrgDir n gradEll gradG (empiricalGrad n gradG θSnap) θ θSnap i =
      empiricalGrad n gradEll θ := by
  rw [avg_ppiSvrgDir_eq hn, sub_self, add_zero]

/-- Conditional unbiasedness of the standard SVRG update direction:
$\mathbb{E}_i[v_t^{\mathrm{SVRG}}] = \nabla_\theta L_\theta^n$. -/
@[simp, grind =]
theorem avg_svrgDir_eq_empiricalGrad {n : ℕ} (hn : 0 < n) (gradEll : Fin n → E → E)
    (θ θSnap : E) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, svrgDir n gradEll θ θSnap i = empiricalGrad n gradEll θ := by
  simpa only [← ppiSvrgDir_eq_svrgDir] using
    avg_ppiSvrgDir_eq_empiricalGrad hn gradEll gradEll θ θSnap

/-- Full inner-loop iterate trajectory
$(\theta_0, \theta_1, \dots, \theta_m) : \mathrm{Fin}\,(m+1) \to E$ of PPI-SVRG starting from
$\theta_0 = \theta_{\mathrm{init}}$ with snapshot $\theta_{\mathrm{snap}}$, anchor
$\mu_{\mathrm{snap}}$, step size $\eta$, and sample sequence
$\omega : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$. -/
def ppiSvrgPath (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) : ∀ {m : ℕ}, (Fin m → Fin n) → Fin (m + 1) → E
  | 0, _ => fun _ ↦ θInit
  | m + 1, ω =>
    Fin.snoc (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap (ω ∘ Fin.castSucc))
      (ppiSvrgStep n gradEll gradG μSnap η
        (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap (ω ∘ Fin.castSucc) (Fin.last m))
        θSnap (ω (Fin.last m)))

/-- For `m = 0`, `ppiSvrgPath` is identically the initial point `θInit`. -/
@[simp, grind =]
theorem ppiSvrgPath_zero (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (ω : Fin 0 → Fin n) (k : Fin 1) :
    ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω k = θInit := by rfl

/-- On earlier indices `Fin.castSucc k`, `ppiSvrgPath` over `m + 1` steps depends only on
the prefix `ω ∘ Fin.castSucc`. -/
@[simp, grind =]
theorem ppiSvrgPath_castSucc {n m : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (ω : Fin (m + 1) → Fin n) (k : Fin (m + 1)) :
    ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc k) =
      ppiSvrgPath n gradEll gradG μSnap η θInit θSnap (ω ∘ Fin.castSucc) k := by
  simp [ppiSvrgPath]

/-- At the terminal index `Fin.last (m + 1)`, `ppiSvrgPath` performs one `ppiSvrgStep` from the
previous terminal iterate using the sample `ω (Fin.last m)`. -/
@[simp, grind =]
theorem ppiSvrgPath_last_succ {n m : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (ω : Fin (m + 1) → Fin n) :
    ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.last (m + 1)) =
      ppiSvrgStep n gradEll gradG μSnap η
        (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap (ω ∘ Fin.castSucc) (Fin.last m))
        θSnap (ω (Fin.last m)) := by
  simp [ppiSvrgPath]

/-- The initial iterate `(0 : Fin (m + 1))` of `ppiSvrgPath` is always `θInit`. -/
@[simp, grind =]
theorem ppiSvrgPath_zero_idx {n m : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (ω : Fin m → Fin n) :
    ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω 0 = θInit := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Fin.castSucc_zero, ppiSvrgPath_castSucc, ih]

/-- Averaging any function of an earlier iterate `ppiSvrgPath ... ω (Fin.castSucc k)` over all
sample sequences `ω : Fin (m + 1) → Fin n` reduces to averaging over the prefix
`ω₀ : Fin m → Fin n`. -/
theorem sum_ppiSvrgPath_castSucc {n m : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (k : Fin (m + 1)) (F : E → ℝ) :
    ∑ ω : Fin (m + 1) → Fin n,
        F (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc k)) =
      (n : ℝ) * ∑ ω₀ : Fin m → Fin n,
        F (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ k) := by
  have heq := (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin n))
    (fun ω : Fin (m + 1) → Fin n ↦
      F (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc k)))).symm
  rw [heq, Fintype.sum_prod_type]
  simp [Fin.snocEquiv, ppiSvrgPath_castSucc, sum_const, nsmul_eq_mul]

/-- Averaging any function of the terminal iterate `ppiSvrgPath ... ω (Fin.last (m + 1))` over all
`ω : Fin (m + 1) → Fin n` decomposes into an outer sum over prefixes `ω₀ : Fin m → Fin n` and an
inner sum over the last sample `i : Fin n`. -/
theorem sum_ppiSvrgPath_last_succ {n m : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (F : E → ℝ) :
    ∑ ω : Fin (m + 1) → Fin n,
        F (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.last (m + 1))) =
      ∑ ω₀ : Fin m → Fin n, ∑ i : Fin n,
        F (ppiSvrgStep n gradEll gradG μSnap η
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last m)) θSnap i) := by
  have heq := (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin n))
    (fun ω : Fin (m + 1) → Fin n ↦
      F (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.last (m + 1))))).symm
  rw [heq, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun ω₀ _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp [Fin.snocEquiv, ppiSvrgPath_last_succ]

end Updates

end Papers.arxiv_2601_21470
