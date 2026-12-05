module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinya Shen, Zheng Chu, David Chieng, Chiew
   Foong Kwong, Qihao Peng, Pei Xiao, Theodoros Tsiftsis, Jianyue Zhu, "Rydberg Atomic Quantum
   Receiver Empowered Hybrid Non-orthogonal Multiple Access", arXiv:2610.38451 (v1),
   https://arxiv.org/abs/2610.38451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_38451.SystemModel
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMises.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Inner-Layer Phase Alignment and EM-GS Channel Estimation

Formalizes the inner-layer EM-GS phase-retrieval and gradient-descent phase-alignment framework
of Shen et al. for Rydberg Atomic Quantum Receiver (RAQR) Hybrid NOMA:

1. Compact phase-retrieval observation model ($\mathbf{z}_t = |\mathbf{A}_t \mathbf{s}'_t +
   \mathbf{b} + \mathbf{n}_t|$).
2. E-step Rician observation density, von Mises latent phase posterior (bridged to
   `TauCeti.Probability.vonMisesPDFReal` and `TauCeti.Probability.vonMisesMeasure`), and exact
   first circular moment $\mathbb{E}[e^{j\theta}] = e^{j\vartheta} I_1(\kappa) / I_0(\kappa)$.
3. Bessel filter ratio $R(x) = I_1(x) / I_0(x)$ (via `Real.besselIRatio 0`) and exact Hermitian
   complex normal equations for the M-step update, together with counterexamples demonstrating
   why the paper's unconjugated transpose $(\mathbf{A}_t^T \mathbf{A}_t)^{-1} \mathbf{A}_t^T$
   in Eq. (10) fails for general complex channels.
4. Phase-alignment cost $J(\boldsymbol{\psi})$, exact analytical gradient
   $\nabla J(\boldsymbol{\psi})$, global Lipschitz smoothness of $\nabla J$, monotone cost
   convergence, asymptotic stationarity ($\nabla J(\boldsymbol{\psi}^{(n)}) \to 0$) of gradient
   descent, and an $M = 2$ complex-channel convergence witness.

## Main declarations

- `Papers.«arxiv-2610.38451».aggregatedChannelMatrix`, `phaseShiftedSymbolVec`, `noiselessSignal`:
  compact complex phase-retrieval model and `compact_observation_eq_rx`.
- `Papers.«arxiv-2610.38451».ricianPDF`, `concentrationParam`, `vonMisesPosteriorPDF`:
  Rician observation density and von Mises latent-phase posterior with
  `vonMisesPosterior_eq_tauCeti` and `vonMises_firstCircularMoment`.
- `Papers.«arxiv-2610.38451».besselFilterRatio`, `mstepTargetVec`, `emgsMstepUpdate`:
  SNR-dependent Bessel filter ratio and Hermitian complex least-squares M-step optimality
  (`emgsMstepUpdate_minimizes_leastSquares`), plus Eq. (10) transpose counterexamples
  (`transpose_gram_singular_counterexample`, `transpose_normalEq_nonoptimal_counterexample`).
- `Papers.«arxiv-2610.38451».phaseAlignCost`, `phaseAlignGrad`, `phaseAlignLipschitz`,
  `phaseAlignStep`, `phaseAlignIter`: analytical gradient (`hasGradientAt_phaseAlignCost`),
  Lipschitz smoothness (`hasLipschitzGrad_phaseAlignCost`), monotone descent
  (`phaseAlignIter_cost_converges`), stationarity (`phaseAlignIter_grad_tendsto_zero`), and
  `exists_nontrivial_m2_phaseAlignment_convergence`.

## Source correspondence

- `Paper_draft.tex`, Section III-A (`\label{eq:Equivalent
  observation model}`--`\label{eq:gradient_update}`) and Section IV-B
  (`\label{subsec:convergence}`), `arXiv:2610.38451v1`.

## Formalization notes

See `README.md#formalization-notes` regarding the unconjugated transpose $\mathbf{A}_t^T$
written in Eq. (10) (`\label{eq:The closed-form solution}`) instead of the Hermitian conjugate
transpose $\mathbf{A}_t^H$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped BigOperators ComplexOrder Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2610_38451

/-! ### 1. Compact Phase-Retrieval Observation Model (Eq. 7) -/

/-- Aggregated complex channel matrix $\mathbf{A}_t = [\mathbf{h}_{1,t}, \mathbf{h}_{2,t}] \in
\mathbb{C}^{M \times 2}$. -/
def aggregatedChannelMatrix {M : ℕ} (h₁ h₂ : Fin M → ℂ) : Matrix (Fin M) (Fin 2) ℂ :=
  Matrix.of fun m k => if k = 0 then h₁ m else h₂ m

theorem aggregatedChannelMatrix_def {M : ℕ} (h₁ h₂ : Fin M → ℂ) :
    aggregatedChannelMatrix h₁ h₂ = Matrix.of fun m k => if k = 0 then h₁ m else h₂ m := by
  unfold aggregatedChannelMatrix; rfl

@[simp]
theorem aggregatedChannelMatrix_apply_zero {M : ℕ} (h₁ h₂ : Fin M → ℂ) (m : Fin M) :
    aggregatedChannelMatrix h₁ h₂ m 0 = h₁ m := by
  rw [aggregatedChannelMatrix_def]; simp

@[simp]
theorem aggregatedChannelMatrix_apply_one {M : ℕ} (h₁ h₂ : Fin M → ℂ) (m : Fin M) :
    aggregatedChannelMatrix h₁ h₂ m 1 = h₂ m := by
  rw [aggregatedChannelMatrix_def]; simp

/-- Equivalent phase-shifted two-user transmit symbol vector
$\mathbf{s}'_t = [s_1 e^{j\psi_1}, s_2 e^{j\psi_2}]^T \in \mathbb{C}^2$. -/
def phaseShiftedSymbolVec (s₁ s₂ ψ₁ ψ₂ : ℝ) : Fin 2 → ℂ :=
  fun k => if k = 0 then txSignal s₁ ψ₁ else txSignal s₂ ψ₂

theorem phaseShiftedSymbolVec_def (s₁ s₂ ψ₁ ψ₂ : ℝ) :
    phaseShiftedSymbolVec s₁ s₂ ψ₁ ψ₂ =
      fun k => if k = 0 then txSignal s₁ ψ₁ else txSignal s₂ ψ₂ := by
  unfold phaseShiftedSymbolVec; rfl

@[simp]
theorem phaseShiftedSymbolVec_zero (s₁ s₂ ψ₁ ψ₂ : ℝ) :
    phaseShiftedSymbolVec s₁ s₂ ψ₁ ψ₂ 0 = txSignal s₁ ψ₁ := by
  rw [phaseShiftedSymbolVec_def]; simp

@[simp]
theorem phaseShiftedSymbolVec_one (s₁ s₂ ψ₁ ψ₂ : ℝ) :
    phaseShiftedSymbolVec s₁ s₂ ψ₁ ψ₂ 1 = txSignal s₂ ψ₂ := by
  rw [phaseShiftedSymbolVec_def]; simp

/-- Estimated noiseless received complex vector $\boldsymbol{\lambda}_t = \mathbf{A}_t \mathbf{s}'_t
+ \mathbf{b} \in \mathbb{C}^M$. -/
def noiselessSignal {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℂ) (b : Fin M → ℂ)
    (s' : Fin 2 → ℂ) : Fin M → ℂ :=
  A *ᵥ s' + b

theorem noiselessSignal_def {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℂ) (b : Fin M → ℂ)
    (s' : Fin 2 → ℂ) :
    noiselessSignal A b s' = A *ᵥ s' + b := by
  unfold noiselessSignal; rfl

@[simp]
theorem noiselessSignal_apply {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℂ) (b : Fin M → ℂ)
    (s' : Fin 2 → ℂ) (m : Fin M) :
    noiselessSignal A b s' m = (A *ᵥ s') m + b m := by
  rw [noiselessSignal_def]; rfl

/-- Exact equivalence between the compact phase-retrieval vector observation
$\mathbf{A}_t \mathbf{s}'_t + \mathbf{b} + \mathbf{n}_t$ and the baseband signal model
`rxComplexSignal`. -/
theorem compact_observation_eq_rx {M : ℕ} (h₁ h₂ b n : Fin M → ℂ) (s₁ s₂ ψ₁ ψ₂ : ℝ) :
    (aggregatedChannelMatrix h₁ h₂) *ᵥ (phaseShiftedSymbolVec s₁ s₂ ψ₁ ψ₂) + b + n =
      rxComplexSignal h₁ h₂ b n (txSignal s₁ ψ₁) (txSignal s₂ ψ₂) := by
  ext m
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    aggregatedChannelMatrix_apply_zero, aggregatedChannelMatrix_apply_one,
    phaseShiftedSymbolVec_zero, phaseShiftedSymbolVec_one, rxComplexSignal_apply]

/-- Eq. (7) amplitude observation identity:
$\mathbf{z}_t = |\mathbf{A}_t \mathbf{s}'_t + \mathbf{b} + \mathbf{n}_t|$. -/
theorem compact_amplitude_observation_eq {M : ℕ} (h₁ h₂ b n : Fin M → ℂ) (s₁ s₂ ψ₁ ψ₂ : ℝ) :
    raqrAmplitudeObservation
      ((aggregatedChannelMatrix h₁ h₂) *ᵥ (phaseShiftedSymbolVec s₁ s₂ ψ₁ ψ₂) + b + n) =
      raqrAmplitudeObservation (rxComplexSignal h₁ h₂ b n (txSignal s₁ ψ₁) (txSignal s₂ ψ₂)) := by
  rw [compact_observation_eq_rx]

/-! ### 2. E-Step: Rician PDF, von Mises Posterior, and Circular First Moment (Eqs. 8--9) -/

/-- Rician probability density function (Eq. (8)) for amplitude $z \ge 0$ given noise variance
$\sigma^2 > 0$ and noiseless signal magnitude $|\lambda|$:
$p(z \mid \mathbf{s}') = \frac{2z}{\sigma^2} \exp\bigl(-(z^2 + |\lambda|^2)/\sigma^2\bigr)
I_0(2z|\lambda|/\sigma^2)$ for $z \ge 0$, and $0$ for $z < 0$. -/
def ricianPDF (σSq lamAbs z : ℝ) : ℝ :=
  if 0 ≤ z then
    (2 * z / σSq) * Real.exp (-(z ^ 2 + lamAbs ^ 2) / σSq) *
      Real.besselI 0 (2 * z * lamAbs / σSq)
  else 0

theorem ricianPDF_def (σSq lamAbs z : ℝ) :
    ricianPDF σSq lamAbs z =
      if 0 ≤ z then
        (2 * z / σSq) * Real.exp (-(z ^ 2 + lamAbs ^ 2) / σSq) *
          Real.besselI 0 (2 * z * lamAbs / σSq)
      else 0 := by
  unfold ricianPDF; rfl

theorem ricianPDF_of_nonneg (σSq lamAbs : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ricianPDF σSq lamAbs z =
      (2 * z / σSq) * Real.exp (-(z ^ 2 + lamAbs ^ 2) / σSq) *
        Real.besselI 0 (2 * z * lamAbs / σSq) := by
  rw [ricianPDF_def, ite_eq_left_iff.mpr fun h => absurd hz h]

@[simp]
theorem ricianPDF_of_neg (σSq lamAbs : ℝ) {z : ℝ} (hz : z < 0) :
    ricianPDF σSq lamAbs z = 0 := by
  rw [ricianPDF_def, ite_eq_right_iff.mpr fun h => absurd h hz.not_ge]

@[simp]
theorem ricianPDF_zero (σSq lamAbs : ℝ) : ricianPDF σSq lamAbs 0 = 0 := by
  rw [ricianPDF_of_nonneg _ _ le_rfl]
  simp

theorem ricianPDF_nonneg {σSq : ℝ} (hσ : 0 < σSq) (lamAbs z : ℝ) :
    0 ≤ ricianPDF σSq lamAbs z := by
  by_cases hz : 0 ≤ z
  · rw [ricianPDF_of_nonneg _ _ hz]
    have hI := (Real.besselI_zero_left_pos (2 * z * lamAbs / σSq)).le
    positivity
  · rw [ricianPDF_of_neg _ _ (not_le.mp hz)]

theorem ricianPDF_pos {σSq : ℝ} (hσ : 0 < σSq) (lamAbs : ℝ) {z : ℝ} (hz : 0 < z) :
    0 < ricianPDF σSq lamAbs z := by
  rw [ricianPDF_of_nonneg _ _ hz.le]
  have hI := Real.besselI_zero_left_pos (2 * z * lamAbs / σSq)
  positivity

/-- Concentration parameter $\kappa_{m,t} = \frac{2 z_{m,t} |\lambda_{m,t}|}{\sigma^2}$ in the
von Mises phase posterior (Eq. (9)). -/
def concentrationParam (σSq z : ℝ) (lam : ℂ) : ℝ :=
  2 * z * ‖lam‖ / σSq

theorem concentrationParam_def (σSq z : ℝ) (lam : ℂ) :
    concentrationParam σSq z lam = 2 * z * ‖lam‖ / σSq := by
  unfold concentrationParam; rfl

theorem concentrationParam_nonneg {σSq z : ℝ} (hσ : 0 ≤ σSq) (hz : 0 ≤ z) (lam : ℂ) :
    0 ≤ concentrationParam σSq z lam := by
  rw [concentrationParam_def]
  positivity

@[simp]
theorem concentrationParam_zero_lam (σSq z : ℝ) :
    concentrationParam σSq z 0 = 0 := by
  rw [concentrationParam_def]; simp

/-- Lebesgue-normalized von Mises phase posterior density on $[-\pi, \pi)$ from Eq. (9):
$p(\theta \mid z, \mathbf{s}') = \frac{\exp(\kappa \cos(\theta - \vartheta))}{2\pi I_0(\kappa)}$.
-/
def vonMisesPosteriorPDF (ϑ κ θ : ℝ) : ℝ :=
  Real.exp (κ * Real.cos (θ - ϑ)) / (2 * Real.pi * Real.besselI 0 κ)

theorem vonMisesPosteriorPDF_def (ϑ κ θ : ℝ) :
    vonMisesPosteriorPDF ϑ κ θ =
      Real.exp (κ * Real.cos (θ - ϑ)) / (2 * Real.pi * Real.besselI 0 κ) := by
  unfold vonMisesPosteriorPDF; rfl

theorem vonMisesPosteriorPDF_pos (ϑ κ θ : ℝ) : 0 < vonMisesPosteriorPDF ϑ κ θ := by
  rw [vonMisesPosteriorPDF_def]
  have hI := Real.besselI_zero_left_pos κ
  positivity

/-- Exact bridge between Eq. (9)'s $d\theta$-normalized von Mises PDF and TauCeti's Haar-normalized
`TauCeti.Probability.vonMisesPDFReal` on `AddCircle (2 * π)`. -/
theorem vonMisesPosterior_eq_tauCeti (ϑ κ θ : ℝ) :
    vonMisesPosteriorPDF ϑ κ θ =
      TauCeti.Probability.vonMisesPDFReal (ϑ : AddCircle (2 * Real.pi)) κ
        (θ : AddCircle (2 * Real.pi)) / (2 * Real.pi) := by
  rw [vonMisesPosteriorPDF_def, TauCeti.Probability.vonMisesPDFReal_coe_coe, div_div,
    mul_comm (Real.besselI 0 κ) (2 * Real.pi)]

private lemma besselI_one_div_zero_eq_besselIRatio {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.besselI 1 κ / Real.besselI 0 κ = Real.besselIRatio 0 κ := by
  rcases hκ.eq_or_lt with rfl | hpos
  · simp [Real.besselI_zero]
  · rw [Real.besselIRatio_eq_div 0 hpos, zero_add]

/-- First circular moment of the von Mises law on `AddCircle (2 * π)`:
$\mathbb{E}[e^{j\theta}] = \mathrm{toCircle}(m) \cdot A_0(\kappa)$. -/
theorem vonMises_firstCircularMoment_addCircle (m : AddCircle (2 * Real.pi)) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    ∫ θ : AddCircle (2 * Real.pi),
        (AddCircle.toCircle θ : ℂ) ∂TauCeti.Probability.vonMisesMeasure m κ =
      (AddCircle.toCircle m : ℂ) * (Real.besselIRatio 0 κ : ℂ) := by
  have hfour := TauCeti.Probability.integral_fourier_vonMisesMeasure m hκ 1
  simp only [fourier_one, Int.natAbs_one, Nat.cast_one] at hfour
  rw [hfour, besselI_one_div_zero_eq_besselIRatio hκ]

/-- Exact first circular moment for real mean direction $\vartheta \in \mathbb{R}$:
$\int e^{j\theta}\,d\,\mathrm{vonMisesMeasure}(\vartheta, \kappa)(\theta) =
e^{j\vartheta} \cdot A_0(\kappa)$. -/
theorem vonMises_firstCircularMoment (ϑ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ θ : AddCircle (2 * Real.pi),
        (AddCircle.toCircle θ : ℂ) ∂TauCeti.Probability.vonMisesMeasure
          (ϑ : AddCircle (2 * Real.pi)) κ =
      Complex.exp (Complex.I * (ϑ : ℂ)) * (Real.besselIRatio 0 κ : ℂ) := by
  have h := vonMises_firstCircularMoment_addCircle (ϑ : AddCircle (2 * Real.pi)) hκ
  have hpi : ((2 : ℝ) * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  have hcoe : (AddCircle.toCircle (ϑ : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.exp (Complex.I * (ϑ : ℂ)) := by
    have hf := fourier_coe_apply (T := 2 * Real.pi) (n := (1 : ℤ)) (x := ϑ)
    rw [fourier_one] at hf
    rw [hf]
    congr 1
    push_cast
    field_simp [hpi]
  rw [h, hcoe]

/-! ### 3. Bessel Filter Ratio & M-Step Complex Least-Squares Update (Eq. 10) -/

/-- SNR-dependent high-pass Bessel filter ratio $R(x) = I_1(x) / I_0(x)$ appearing in Eq. (10),
using the globally real-analytic extension `Real.besselIRatio 0`. -/
def besselFilterRatio (x : ℝ) : ℝ :=
  Real.besselIRatio 0 x

theorem besselFilterRatio_def (x : ℝ) : besselFilterRatio x = Real.besselIRatio 0 x := by
  unfold besselFilterRatio; rfl

@[simp]
theorem besselFilterRatio_zero : besselFilterRatio 0 = 0 := by
  rw [besselFilterRatio_def, Real.besselIRatio_zero]

theorem besselFilterRatio_eq_div {x : ℝ} (hx : 0 < x) :
    besselFilterRatio x = Real.besselI 1 x / Real.besselI 0 x := by
  rw [besselFilterRatio_def, Real.besselIRatio_eq_div 0 hx, zero_add]

theorem besselFilterRatio_eq_div_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    besselFilterRatio x = Real.besselI 1 x / Real.besselI 0 x := by
  rw [besselFilterRatio_def, ← besselI_one_div_zero_eq_besselIRatio hx]

theorem besselFilterRatio_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselFilterRatio x := by
  rw [besselFilterRatio_def]
  exact Real.besselIRatio_nonneg (by norm_num) hx

theorem besselFilterRatio_pos {x : ℝ} (hx : 0 < x) : 0 < besselFilterRatio x := by
  rw [besselFilterRatio_def]
  exact Real.besselIRatio_pos (by norm_num) hx

theorem besselFilterRatio_lt_one (x : ℝ) : besselFilterRatio x < 1 := by
  rw [besselFilterRatio_def]
  exact Real.besselIRatio_lt_one (by norm_num) x

theorem strictMono_besselFilterRatio : StrictMono besselFilterRatio := by
  have heq : besselFilterRatio = Real.besselIRatio 0 := funext besselFilterRatio_def
  rw [heq]
  exact Real.strictMono_besselIRatio (ν := 0) (by norm_num)

theorem tendsto_besselFilterRatio_atTop :
    Filter.Tendsto besselFilterRatio Filter.atTop (𝓝 1) := by
  have heq : besselFilterRatio = Real.besselIRatio 0 := funext besselFilterRatio_def
  rw [heq]
  exact Real.tendsto_besselIRatio_atTop 0

/-- Low-SNR asymptotic behavior $R(x) = x / 2 + \mathcal{O}(x^3)$ near $x = 0$. -/
theorem besselFilterRatio_sub_linear_isBigO :
    (fun x : ℝ => besselFilterRatio x - x / 2) =O[𝓝 0] (fun x : ℝ => x ^ 3) := by
  have heq : besselFilterRatio = Real.besselIRatio 0 := funext besselFilterRatio_def
  simp_rw [heq]
  simpa using Real.besselIRatio_sub_linear_isBigO (ν := 0) (by norm_num)

/-- M-step least-squares target vector
$\mathbf{z}_t \circ e^{j\boldsymbol{\vartheta}_t^{(i)}} \circ R(\boldsymbol{\kappa}_t^{(i)}) -
\mathbf{b}$ from Eq. (10). -/
def mstepTargetVec {M : ℕ} (σSq : ℝ) (z : Fin M → ℝ) (lam b : Fin M → ℂ) : Fin M → ℂ :=
  fun m =>
    (z m : ℂ) * Complex.exp (Complex.I * (Complex.arg (lam m) : ℂ)) *
      (besselFilterRatio (concentrationParam σSq (z m) (lam m)) : ℂ) - b m

theorem mstepTargetVec_def {M : ℕ} (σSq : ℝ) (z : Fin M → ℝ) (lam b : Fin M → ℂ) :
    mstepTargetVec σSq z lam b = fun m =>
      (z m : ℂ) * Complex.exp (Complex.I * (Complex.arg (lam m) : ℂ)) *
        (besselFilterRatio (concentrationParam σSq (z m) (lam m)) : ℂ) - b m := by
  unfold mstepTargetVec; rfl

@[simp]
theorem mstepTargetVec_apply {M : ℕ} (σSq : ℝ) (z : Fin M → ℝ) (lam b : Fin M → ℂ) (m : Fin M) :
    mstepTargetVec σSq z lam b m =
      (z m : ℂ) * Complex.exp (Complex.I * (Complex.arg (lam m) : ℂ)) *
        (besselFilterRatio (concentrationParam σSq (z m) (lam m)) : ℂ) - b m := by
  unfold mstepTargetVec; rfl

/-- Totalization guard: when $\lambda_m = 0$, the concentration parameter is $0$ and $R(0) = 0$,
so the target entry reduces cleanly to $-b_m$ regardless of the branch cut `Complex.arg 0 = 0`. -/
theorem mstepTargetVec_of_lam_eq_zero {M : ℕ} (σSq : ℝ) (z : Fin M → ℝ) (lam b : Fin M → ℂ)
    {m : Fin M} (hlam : lam m = 0) :
    mstepTargetVec σSq z lam b m = -b m := by
  simp [mstepTargetVec_apply, hlam]

/-- E-step to M-step bridge: each entry of `mstepTargetVec` equals the conditional posterior
expectation $z_m \mathbb{E}[e^{j\theta_m} \mid z_m, \lambda_m] - b_m$ under the von Mises
posterior of Eq. (9). -/
theorem mstepTargetVec_eq_expected_vonMises {M : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    {z : Fin M → ℝ} (hz : ∀ m, 0 ≤ z m) (lam b : Fin M → ℂ) (m : Fin M) :
    mstepTargetVec σSq z lam b m =
      (z m : ℂ) * (∫ θ : AddCircle (2 * Real.pi),
        (AddCircle.toCircle θ : ℂ) ∂TauCeti.Probability.vonMisesMeasure
          (Complex.arg (lam m) : AddCircle (2 * Real.pi))
          (concentrationParam σSq (z m) (lam m))) - b m := by
  have hκ : 0 ≤ concentrationParam σSq (z m) (lam m) :=
    concentrationParam_nonneg hσ (hz m) (lam m)
  rw [vonMises_firstCircularMoment (Complex.arg (lam m)) hκ, mstepTargetVec_apply,
    besselFilterRatio_def, mul_assoc]

/-- Mathematically exact Hermitian complex least-squares M-step update for Eq. (10):
$\mathbf{s}'^{(i+1)} = (\mathbf{A}_t^H \mathbf{A}_t)^{-1} \mathbf{A}_t^H
\bigl(\mathbf{z}_t \circ e^{j\boldsymbol{\vartheta}_t^{(i)}} \circ R(\boldsymbol{\kappa}_t^{(i)})
- \mathbf{b}\bigr)$. (See `README.md#formalization-notes` regarding the paper's unconjugated
  transpose
$\mathbf{A}_t^T$.) -/
def emgsMstepUpdate {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℂ) (rhs : Fin M → ℂ) : Fin 2 → ℂ :=
  (Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ rhs)

theorem emgsMstepUpdate_def {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℂ) (rhs : Fin M → ℂ) :
    emgsMstepUpdate A rhs = (Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ rhs) := by
  unfold emgsMstepUpdate; rfl

/-- Exact complex Pythagorean decomposition for solutions of the Hermitian normal equations
$\mathbf{A}^H \mathbf{A} \mathbf{s}_0 = \mathbf{A}^H \mathbf{y}$: for any $\mathbf{s}$,
$\|\mathbf{A} \mathbf{s} - \mathbf{y}\|_2^2 = \|\mathbf{A} \mathbf{s}_0 - \mathbf{y}\|_2^2 +
\|\mathbf{A}(\mathbf{s} - \mathbf{s}_0)\|_2^2$. -/
theorem complexLeastSquares_pythagorean {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (rhs : m → ℂ) {s₀ : n → ℂ}
    (hnorm : (Aᴴ * A) *ᵥ s₀ = Aᴴ *ᵥ rhs) (s : n → ℂ) :
    ∑ i : m, ‖(A *ᵥ s) i - rhs i‖ ^ 2 =
      ∑ i : m, ‖(A *ᵥ s₀) i - rhs i‖ ^ 2 + ∑ i : m, ‖(A *ᵥ (s - s₀)) i‖ ^ 2 := by
  let u : m → ℂ := A *ᵥ (s - s₀)
  let r : m → ℂ := A *ᵥ s₀ - rhs
  have hcross : ∑ i : m, (star (u i) * r i).re = 0 := by
    have hdot : star (A *ᵥ (s - s₀)) ⬝ᵥ r = 0 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      have hAr : Aᴴ *ᵥ r = 0 := by
        dsimp only [r]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
      rw [hAr, dotProduct_zero]
    have hre : (∑ i : m, star (u i) * r i).re = 0 := by
      have heq : (∑ i : m, star (u i) * r i) = star (A *ᵥ (s - s₀)) ⬝ᵥ r := rfl
      rw [heq, hdot, Complex.zero_re]
    rw [← Complex.re_sum]
    exact hre
  have hsum : ∀ i : m, ‖(A *ᵥ s) i - rhs i‖ ^ 2 =
      ‖r i‖ ^ 2 + ‖u i‖ ^ 2 + 2 * (star (u i) * r i).re := by
    intro i
    have hdecomp : (A *ᵥ s) i - rhs i = u i + r i := by
      dsimp only [u, r]
      rw [Matrix.mulVec_sub]
      simp [sub_eq_add_neg, add_assoc]
    rw [hdecomp, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have hconj : (u i * starRingEnd ℂ (r i)).re = (star (u i) * r i).re := by
      rw [Complex.star_def, ← Complex.conj_re (u i * starRingEnd ℂ (r i)), map_mul,
        Complex.conj_conj]
    rw [hconj]
    ring
  simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  rfl

/-- Optimality and equality characterization of the Hermitian complex normal equations: any
solution $\mathbf{s}_0$ of $(\mathbf{A}^H \mathbf{A}) \mathbf{s}_0 = \mathbf{A}^H \mathbf{y}$
globally minimizes $\|\mathbf{A} \mathbf{s} - \mathbf{y}\|_2^2$, with equality if and only if
$\mathbf{A} \mathbf{s} = \mathbf{A} \mathbf{s}_0$. -/
theorem complexNormalEq_isMin {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (rhs : m → ℂ) {s₀ : n → ℂ}
    (hnorm : (Aᴴ * A) *ᵥ s₀ = Aᴴ *ᵥ rhs) (s : n → ℂ) :
    ∑ i : m, ‖(A *ᵥ s₀) i - rhs i‖ ^ 2 ≤ ∑ i : m, ‖(A *ᵥ s) i - rhs i‖ ^ 2 ∧
      (∑ i : m, ‖(A *ᵥ s) i - rhs i‖ ^ 2 = ∑ i : m, ‖(A *ᵥ s₀) i - rhs i‖ ^ 2 ↔
        A *ᵥ s = A *ᵥ s₀) := by
  have hpyth := complexLeastSquares_pythagorean A rhs hnorm s
  have hnn : 0 ≤ ∑ i : m, ‖(A *ᵥ (s - s₀)) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hzero : ∑ i : m, ‖(A *ᵥ (s - s₀)) i‖ ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hzero
    have hsub : A *ᵥ (s - s₀) = 0 := by
      ext i
      have hi := hzero i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    rw [Matrix.mulVec_sub, sub_eq_zero] at hsub
    exact hsub
  · intro heq
    have hsub : A *ᵥ (s - s₀) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    simp [hpyth, hsub]

-- When A has full column rank, the Hermitian Gram matrix Aᴴ * A is positive definite.
private lemma gramMatrix_posDef {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (hA : Function.Injective A.mulVec) :
    (Aᴴ * A).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self A hA

/-- When $\mathbf{A}_t$ has full column rank, `emgsMstepUpdate A rhs` satisfies the Hermitian
normal equations $(\mathbf{A}_t^H \mathbf{A}_t) \mathbf{s}' = \mathbf{A}_t^H \mathbf{rhs}$. -/
theorem emgsMstepUpdate_satisfies_normalEq {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℂ)
    (hA : Function.Injective A.mulVec) (rhs : Fin M → ℂ) :
    (Aᴴ * A) *ᵥ emgsMstepUpdate A rhs = Aᴴ *ᵥ rhs := by
  have hpd : (Aᴴ * A).PosDef := gramMatrix_posDef A hA
  have hunit : IsUnit (Aᴴ * A) := hpd.isUnit
  rw [emgsMstepUpdate_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (Aᴴ * A) ((Matrix.isUnit_iff_isUnit_det (Aᴴ * A)).mp hunit),
    Matrix.one_mulVec]

/-- Global complex least-squares optimality and uniqueness of `emgsMstepUpdate` for full
column-rank $\mathbf{A}_t \in \mathbb{C}^{M \times 2}$. -/
theorem emgsMstepUpdate_minimizes_leastSquares {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℂ)
    (hA : Function.Injective A.mulVec) (rhs : Fin M → ℂ) (s : Fin 2 → ℂ) :
    ∑ m : Fin M, ‖(A *ᵥ emgsMstepUpdate A rhs) m - rhs m‖ ^ 2 ≤
        ∑ m : Fin M, ‖(A *ᵥ s) m - rhs m‖ ^ 2 ∧
      (∑ m : Fin M, ‖(A *ᵥ s) m - rhs m‖ ^ 2 =
          ∑ m : Fin M, ‖(A *ᵥ emgsMstepUpdate A rhs) m - rhs m‖ ^ 2 ↔
        s = emgsMstepUpdate A rhs) := by
  have hnorm := emgsMstepUpdate_satisfies_normalEq A hA rhs
  obtain ⟨hle, heq⟩ := complexNormalEq_isMin A rhs hnorm s
  exact ⟨hle, heq.trans ⟨fun h => hA h, fun h => by rw [h]⟩⟩

/-- When $\mathbf{A}_t$ is purely real, $\mathbf{A}_t^H = \mathbf{A}_t^T$ and the Hermitian
update coincides with the transpose formula written in Eq. (10). -/
theorem emgsMstepUpdate_eq_transpose_of_real {M : ℕ} (H : Matrix (Fin M) (Fin 2) ℝ)
    (rhs : Fin M → ℂ) :
    let A : Matrix (Fin M) (Fin 2) ℂ := Matrix.of fun m k => (H m k : ℂ)
    emgsMstepUpdate A rhs = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ rhs) := by
  intro A
  have hconj : Aᴴ = Aᵀ := by
    ext k m
    simp [A, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [emgsMstepUpdate_def, hconj]

/-- **Eq. (10) erratum witness (singularity of $\mathbf{A}_t^T \mathbf{A}_t$ for $M = 4, N = 2$)**:
For the full-column-rank complex channel $\mathbf{A} = [\mathbf{h}_1, \mathbf{h}_2] \in
\mathbb{C}^{4 \times 2}$ with $\mathbf{h}_1 = [1, j, 0, 0]^T$ and $\mathbf{h}_2 = [0, 0, 1, j]^T$,
the Hermitian Gram matrix $\mathbf{A}^H \mathbf{A}$ is positive definite, yet the unconjugated
transpose Gram matrix $\mathbf{A}^T \mathbf{A}$ vanishes identically and is singular. -/
theorem transpose_gram_singular_counterexample :
    let h₁ : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
    let h₂ : Fin 4 → ℂ := ![0, 0, 1, Complex.I]
    let A : Matrix (Fin 4) (Fin 2) ℂ := aggregatedChannelMatrix h₁ h₂
    Function.Injective A.mulVec ∧ (Aᴴ * A).PosDef ∧ Aᵀ * A = 0 ∧ ¬ IsUnit (Aᵀ * A) := by
  intro h₁ h₂ A
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 := congr_fun hxy 0
    have h2 := congr_fun hxy 2
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, aggregatedChannelMatrix_apply_zero,
      aggregatedChannelMatrix_apply_one, h₁, h₂, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    have hx0 : x 0 = y 0 := by simpa using h0
    have hx1 : x 1 = y 1 := by simpa using h2
    ext k
    fin_cases k <;> assumption
  have hpd : (Aᴴ * A).PosDef := gramMatrix_posDef A hinj
  have hzero : Aᵀ * A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, h₁, h₂, Matrix.mul_apply, Fin.sum_univ_four]
  have hnunit : ¬ IsUnit (Aᵀ * A) := by
    rw [hzero]
    exact not_isUnit_zero
  exact ⟨hinj, hpd, hzero, hnunit⟩

/-- **Eq. (10) erratum witness (single-column complex vector, $M = 2, N = 1$)**:
The isotropic vector $\mathbf{A} = [1, j]^T \in \mathbb{C}^{2 \times 1}$ has full column rank
and positive-definite $\mathbf{A}^H \mathbf{A}$, yet $\mathbf{A}^T \mathbf{A} = 0$ is singular.
-/
theorem transpose_gram_singular_fin2_fin1_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ => if i = 0 then 1 else Complex.I
    Function.Injective A.mulVec ∧ (Aᴴ * A).PosDef ∧ Aᵀ * A = 0 ∧ ¬ IsUnit (Aᵀ * A) := by
  intro A
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 := congr_fun hxy 0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      ↓reduceIte, one_mul] at h0
    ext k
    fin_cases k
    exact h0
  have hpd : (Aᴴ * A).PosDef := gramMatrix_posDef A hinj
  have hzero : Aᵀ * A = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hnunit : ¬ IsUnit (Aᵀ * A) := by
    rw [hzero]
    exact not_isUnit_zero
  exact ⟨hinj, hpd, hzero, hnunit⟩

/-- **Eq. (10) erratum witness (suboptimality even when $\mathbf{A}_t^T \mathbf{A}_t$ is invertible,
$M = 3, N = 2$)**: For $\mathbf{h}_1 = [2, j, 0]^T$, $\mathbf{h}_2 = [0, 0, 1]^T$, and
$\mathbf{w} = [0, 1, 0]^T$, $\mathbf{A}^T \mathbf{A} = \mathrm{diag}(3, 1)$ is invertible, yet
$(\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T \mathbf{w}$ achieves strictly larger squared residual
$20/9$ (even worse than $\mathbf{s} = 0$) compared to the true complex least-squares optimum
`emgsMstepUpdate A rhs` which achieves $4/5$. -/
theorem transpose_normalEq_nonoptimal_counterexample :
    let h₁ : Fin 3 → ℂ := ![2, Complex.I, 0]
    let h₂ : Fin 3 → ℂ := ![0, 0, 1]
    let A : Matrix (Fin 3) (Fin 2) ℂ := aggregatedChannelMatrix h₁ h₂
    let rhs : Fin 3 → ℂ := ![0, 1, 0]
    let sT : Fin 2 → ℂ := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ rhs)
    let sH : Fin 2 → ℂ := emgsMstepUpdate A rhs
    Function.Injective A.mulVec ∧ IsUnit (Aᵀ * A) ∧
      ∑ m : Fin 3, ‖(A *ᵥ sH) m - rhs m‖ ^ 2 <
        ∑ m : Fin 3, ‖(A *ᵥ sT) m - rhs m‖ ^ 2 := by
  intro h₁ h₂ A rhs sT sH
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 := congr_fun hxy 0
    have h2 := congr_fun hxy 2
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, aggregatedChannelMatrix_apply_zero,
      aggregatedChannelMatrix_apply_one, h₁, h₂, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    have hx0 : x 0 = y 0 := by
      have : (2 : ℂ) * x 0 = 2 * y 0 := by simpa using h0
      exact mul_left_cancel₀ (by norm_num) this
    have hx1 : x 1 = y 1 := by simpa using h2
    ext k
    fin_cases k <;> assumption
  have hAtA : Aᵀ * A = Matrix.diagonal ![3, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, h₁, h₂, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hunitT : IsUnit (Aᵀ * A) := by
    rw [hAtA, Matrix.isUnit_iff_isUnit_det]
    simp
  have hsT_eq : sT = ![Complex.I / 3, 0] := by
    dsimp only [sT]
    have hmul : (Aᵀ * A) *ᵥ ![Complex.I / 3, 0] = Aᵀ *ᵥ rhs := by
      ext i
      fin_cases i <;>
        simp [hAtA, A, h₁, h₂, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_three]; ring
    rw [← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (Aᵀ * A) ((Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp hunitT),
      Matrix.one_mulVec]
  have hsH_eq : sH = ![-Complex.I / 5, 0] := by
    have hpd : (Aᴴ * A).PosDef := gramMatrix_posDef A hinj
    have hAha : Aᴴ * A = Matrix.diagonal ![5, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, h₁, h₂, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofNat]; norm_num
    have hnorm : (Aᴴ * A) *ᵥ ![-Complex.I / 5, 0] = Aᴴ *ᵥ rhs := by
      ext i
      fin_cases i <;>
        simp [hAha, A, h₁, h₂, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_three]; ring
    have hsol := emgsMstepUpdate_satisfies_normalEq A hinj rhs
    change (Aᴴ * A) *ᵥ sH = Aᴴ *ᵥ rhs at hsol
    exact hpd.mulVec_injective (hsol.trans hnorm.symm)
  have herrH : ∑ m : Fin 3, ‖(A *ᵥ sH) m - rhs m‖ ^ 2 = 4 / 5 := by
    rw [hsH_eq, Fin.sum_univ_three]
    have hm0 : ‖(A *ᵥ ![-Complex.I / 5, 0]) 0 - rhs 0‖ ^ 2 = 4 / 25 := by
      simp [A, h₁, h₂, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hm1 : ‖(A *ᵥ ![-Complex.I / 5, 0]) 1 - rhs 1‖ ^ 2 = 16 / 25 := by
      have hval : (A *ᵥ ![-Complex.I / 5, 0]) 1 - rhs 1 = ((-4 / 5 : ℝ) : ℂ) := by
        suffices Complex.I * (-Complex.I / 5) - 1 = -4 / 5 by
          simpa [A, h₁, h₂, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [show Complex.I * (-Complex.I / 5) = -(Complex.I ^ 2) / 5 by ring, Complex.I_sq]
        norm_num
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hm2 : ‖(A *ᵥ ![-Complex.I / 5, 0]) 2 - rhs 2‖ ^ 2 = 0 := by
      simp [A, h₁, h₂, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm0, hm1, hm2]
    norm_num
  have herrT : ∑ m : Fin 3, ‖(A *ᵥ sT) m - rhs m‖ ^ 2 = 20 / 9 := by
    rw [hsT_eq, Fin.sum_univ_three]
    have hm0 : ‖(A *ᵥ ![Complex.I / 3, 0]) 0 - rhs 0‖ ^ 2 = 4 / 9 := by
      simp [A, h₁, h₂, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hm1 : ‖(A *ᵥ ![Complex.I / 3, 0]) 1 - rhs 1‖ ^ 2 = 16 / 9 := by
      have hval : (A *ᵥ ![Complex.I / 3, 0]) 1 - rhs 1 = ((-4 / 3 : ℝ) : ℂ) := by
        suffices Complex.I * (Complex.I / 3) - 1 = -4 / 3 by
          simpa [A, h₁, h₂, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [show Complex.I * (Complex.I / 3) = Complex.I ^ 2 / 3 by ring, Complex.I_sq]
        norm_num
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hm2 : ‖(A *ᵥ ![Complex.I / 3, 0]) 2 - rhs 2‖ ^ 2 = 0 := by
      simp [A, h₁, h₂, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm0, hm1, hm2]
    norm_num
  refine ⟨hinj, hunitT, ?_⟩
  rw [herrH, herrT]
  norm_num

/-! ### 4. Phase Alignment Cost, Exact Gradient, and Convergence (Eqs. 11--16, Sec. IV-B) -/

/-- Explicit real part $R_{m,k}(\psi) = a_{m,k}\cos\psi - b_{m,k}\sin\psi$ (Eq. (12)) of
the phase-compensated channel $h_{m,k} e^{j\psi}$. -/
def channelRealPart {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) : ℝ :=
  (h m).re * Real.cos ψ - (h m).im * Real.sin ψ

theorem channelRealPart_def {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    channelRealPart h ψ m = (h m).re * Real.cos ψ - (h m).im * Real.sin ψ := by
  unfold channelRealPart; rfl

theorem channelRealPart_eq_equivRealChannel {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    channelRealPart h ψ m = equivRealChannel h ψ m := by
  rw [channelRealPart_def, equivRealChannel_apply, mul_comm Complex.I (ψ : ℂ), Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Explicit imaginary part $I_{m,k}(\psi) = a_{m,k}\sin\psi + b_{m,k}\cos\psi$ (Eq. (13)) of
the phase-compensated channel $h_{m,k} e^{j\psi}$. -/
def channelImagPart {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) : ℝ :=
  (h m).re * Real.sin ψ + (h m).im * Real.cos ψ

theorem channelImagPart_def {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    channelImagPart h ψ m = (h m).re * Real.sin ψ + (h m).im * Real.cos ψ := by
  unfold channelImagPart; rfl

theorem channelImagPart_eq_equivImagChannel {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    channelImagPart h ψ m = equivImagChannel h ψ m := by
  rw [channelImagPart_def, equivImagChannel_apply, mul_comm Complex.I (ψ : ℂ), Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem channelRealPart_sq_add_imagPart_sq {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    (channelRealPart h ψ m) ^ 2 + (channelImagPart h ψ m) ^ 2 = Complex.normSq (h m) := by
  rw [channelRealPart_def, channelImagPart_def, Complex.normSq_apply]
  have hsc := Real.sin_sq_add_cos_sq ψ
  nlinarith [sq (Real.sin ψ), sq (Real.cos ψ)]

/-- Phase alignment cost function (Eq. (11)):
$J(\boldsymbol{\psi}) = \sum_{m=1}^M \sum_{k=1}^2 |\mathfrak{I}\{h_{m,k} e^{j\psi_k}\}|^2$. -/
def phaseAlignCost {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) : ℝ :=
  ∑ m : Fin M, ((equivImagChannel h₁ (ψ 0) m) ^ 2 + (equivImagChannel h₂ (ψ 1) m) ^ 2)

theorem phaseAlignCost_def {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    phaseAlignCost h₁ h₂ ψ =
      ∑ m : Fin M, ((equivImagChannel h₁ (ψ 0) m) ^ 2 + (equivImagChannel h₂ (ψ 1) m) ^ 2) := by
  unfold phaseAlignCost; rfl

theorem phaseAlignCost_eq_residualImagEnergy {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    phaseAlignCost h₁ h₂ ψ = residualImagEnergy h₁ h₂ ψ := by
  rw [phaseAlignCost_def, residualImagEnergy_def]
  simp [equivImagChannel_apply]

theorem phaseAlignCost_nonneg {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    0 ≤ phaseAlignCost h₁ h₂ ψ := by
  rw [phaseAlignCost_eq_residualImagEnergy]
  exact residualImagEnergy_nonneg h₁ h₂ ψ

theorem phaseAlignCost_eq_sum_channelImagPart {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    phaseAlignCost h₁ h₂ ψ =
      (∑ m : Fin M, (channelImagPart h₁ (ψ 0) m) ^ 2) +
        (∑ m : Fin M, (channelImagPart h₂ (ψ 1) m) ^ 2) := by
  rw [phaseAlignCost_def, Finset.sum_add_distrib]
  simp [channelImagPart_eq_equivImagChannel]

/-- Partial derivative $\frac{\partial J}{\partial \psi_k} = 2 \sum_{m=1}^M I_{m,k} R_{m,k}$
with respect to a single user's phase $\psi_k$. -/
def phaseCostPartial {M : ℕ} (h : Fin M → ℂ) (t : ℝ) : ℝ :=
  2 * ∑ m : Fin M, channelImagPart h t m * channelRealPart h t m

theorem phaseCostPartial_def {M : ℕ} (h : Fin M → ℂ) (t : ℝ) :
    phaseCostPartial h t = 2 * ∑ m : Fin M, channelImagPart h t m * channelRealPart h t m := by
  unfold phaseCostPartial; rfl

/-- Analytical gradient vector $\nabla J(\boldsymbol{\psi})$ from Eq. (15) in
`EuclideanSpace ℝ (Fin 2)`. -/
def phaseAlignGrad {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 => if k = 0 then phaseCostPartial h₁ (ψ 0)
    else phaseCostPartial h₂ (ψ 1))

theorem phaseAlignGrad_def {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : EuclideanSpace ℝ (Fin 2)) :
    phaseAlignGrad h₁ h₂ ψ =
      WithLp.toLp 2 (fun k : Fin 2 => if k = 0 then phaseCostPartial h₁ (ψ 0)
        else phaseCostPartial h₂ (ψ 1)) := by
  unfold phaseAlignGrad; rfl

@[simp]
theorem phaseAlignGrad_apply_zero {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : EuclideanSpace ℝ (Fin 2)) :
    phaseAlignGrad h₁ h₂ ψ 0 = phaseCostPartial h₁ (ψ 0) := by
  rw [phaseAlignGrad_def]; simp

@[simp]
theorem phaseAlignGrad_apply_one {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : EuclideanSpace ℝ (Fin 2)) :
    phaseAlignGrad h₁ h₂ ψ 1 = phaseCostPartial h₂ (ψ 1) := by
  rw [phaseAlignGrad_def]; simp

/-- Sharp global gradient Lipschitz constant $L = 2 \max\bigl(\sum_m |h_{m,1}|^2,
\sum_m |h_{m,2}|^2\bigr)$ of the phase alignment cost $J(\boldsymbol{\psi})$. -/
def phaseAlignLipschitz {M : ℕ} (h₁ h₂ : Fin M → ℂ) : ℝ :=
  2 * max (∑ m : Fin M, Complex.normSq (h₁ m)) (∑ m : Fin M, Complex.normSq (h₂ m))

theorem phaseAlignLipschitz_def {M : ℕ} (h₁ h₂ : Fin M → ℂ) :
    phaseAlignLipschitz h₁ h₂ =
      2 * max (∑ m : Fin M, Complex.normSq (h₁ m)) (∑ m : Fin M, Complex.normSq (h₂ m)) := by
  unfold phaseAlignLipschitz; rfl

theorem phaseAlignLipschitz_nonneg {M : ℕ} (h₁ h₂ : Fin M → ℂ) :
    0 ≤ phaseAlignLipschitz h₁ h₂ := by
  rw [phaseAlignLipschitz_def]
  have h1 : 0 ≤ ∑ m : Fin M, Complex.normSq (h₁ m) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact mul_nonneg (by norm_num) (le_trans h1 (le_max_left _ _))

/-- Eq. (14): $\frac{\partial I_{m,k}}{\partial \psi_k} = R_{m,k}$. -/
theorem hasDerivAt_channelImagPart {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    HasDerivAt (fun t : ℝ => channelImagPart h t m) (channelRealPart h ψ m) ψ := by
  have hd : HasDerivAt (fun t : ℝ => (h m).re * Real.sin t + (h m).im * Real.cos t)
      ((h m).re * Real.cos ψ + (h m).im * (-Real.sin ψ)) ψ :=
    ((Real.hasDerivAt_sin ψ).const_mul (h m).re).add
      ((Real.hasDerivAt_cos ψ).const_mul (h m).im)
  have heq : (fun t : ℝ => channelImagPart h t m) =
      fun t : ℝ => (h m).re * Real.sin t + (h m).im * Real.cos t :=
    funext fun t => channelImagPart_def h t m
  rw [heq]
  refine hd.congr_deriv ?_
  rw [channelRealPart_def]
  ring

/-- Derivative of the real component: $\frac{\partial R_{m,k}}{\partial \psi_k} = -I_{m,k}$. -/
theorem hasDerivAt_channelRealPart {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    HasDerivAt (fun t : ℝ => channelRealPart h t m) (-channelImagPart h ψ m) ψ := by
  have hd : HasDerivAt (fun t : ℝ => (h m).re * Real.cos t - (h m).im * Real.sin t)
      ((h m).re * (-Real.sin ψ) - (h m).im * Real.cos ψ) ψ :=
    ((Real.hasDerivAt_cos ψ).const_mul (h m).re).sub
      ((Real.hasDerivAt_sin ψ).const_mul (h m).im)
  have heq : (fun t : ℝ => channelRealPart h t m) =
      fun t : ℝ => (h m).re * Real.cos t - (h m).im * Real.sin t :=
    funext fun t => channelRealPart_def h t m
  rw [heq]
  refine hd.congr_deriv ?_
  rw [channelImagPart_def]
  ring

/-- Coordinate quadratic derivative: $\frac{\partial (I_{m,k}^2)}{\partial \psi_k} =
2 I_{m,k} R_{m,k}$. -/
theorem hasDerivAt_channelImagPart_sq {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    HasDerivAt (fun t : ℝ => (channelImagPart h t m) ^ 2)
      (2 * channelImagPart h ψ m * channelRealPart h ψ m) ψ := by
  have hd := (hasDerivAt_channelImagPart h ψ m).pow 2
  refine hd.congr_deriv ?_
  simp [mul_assoc]

/-- Coordinate derivative of the user-$k$ phase-alignment energy:
$\frac{d}{dt}\sum_{m=1}^M I_{m,k}(t)^2 = 2\sum_{m=1}^M I_{m,k}(t) R_{m,k}(t)$. -/
theorem hasDerivAt_phaseCost_coord {M : ℕ} (h : Fin M → ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∑ m : Fin M, (channelImagPart h u m) ^ 2)
      (phaseCostPartial h t) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
    hasDerivAt_channelImagPart_sq h t m
  refine hsum.congr_deriv ?_
  rw [phaseCostPartial_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Exact analytical gradient (Eq. (15)) of $J(\boldsymbol{\psi})$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_phaseAlignCost {M : ℕ} (h₁ h₂ : Fin M → ℂ)
    (ψ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun φ : EuclideanSpace ℝ (Fin 2) => phaseAlignCost h₁ h₂ φ)
      (phaseAlignGrad h₁ h₂ ψ) ψ := by
  have hp0 : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) ψ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) ψ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hc0 : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) =>
        ∑ m : Fin M, (channelImagPart h₁ (φ 0) m) ^ 2)
      (phaseCostPartial h₁ (ψ 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) ψ := by
    have hcomp := (hasDerivAt_phaseCost_coord h₁ (ψ 0)).comp_hasFDerivAt ψ hp0
    simpa [Function.comp_def, EuclideanSpace.coe_proj] using hcomp
  have hc1 : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) =>
        ∑ m : Fin M, (channelImagPart h₂ (φ 1) m) ^ 2)
      (phaseCostPartial h₂ (ψ 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) ψ := by
    have hcomp := (hasDerivAt_phaseCost_coord h₂ (ψ 1)).comp_hasFDerivAt ψ hp1
    simpa [Function.comp_def, EuclideanSpace.coe_proj] using hcomp
  have hadd := hc0.add hc1
  have heq : (fun φ : EuclideanSpace ℝ (Fin 2) => phaseAlignCost h₁ h₂ (φ : Fin 2 → ℝ)) =
      fun φ : EuclideanSpace ℝ (Fin 2) =>
        (∑ m : Fin M, (channelImagPart h₁ (φ 0) m) ^ 2) +
          (∑ m : Fin M, (channelImagPart h₂ (φ 1) m) ^ 2) :=
    funext fun φ => phaseAlignCost_eq_sum_channelImagPart h₁ h₂ φ
  rw [heq]
  refine hadd.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Single-coordinate Lipschitz bound:
$|g_k(t_1) - g_k(t_2)| \le \bigl(2 \sum_{m=1}^M |h_{m,k}|^2\bigr) |t_1 - t_2|$. -/
theorem phaseCostPartial_lipschitz {M : ℕ} (h : Fin M → ℂ) (t₁ t₂ : ℝ) :
    |phaseCostPartial h t₁ - phaseCostPartial h t₂| ≤
      (2 * ∑ m : Fin M, Complex.normSq (h m)) * |t₁ - t₂| := by
  let g' : ℝ → ℝ := fun t =>
    2 * ∑ m : Fin M, ((channelRealPart h t m) ^ 2 - (channelImagPart h t m) ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivWithinAt (phaseCostPartial h) (g' t) Set.univ t := by
    intro t
    have hterm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        HasDerivAt (fun u : ℝ => channelImagPart h u m * channelRealPart h u m)
          (channelRealPart h t m * channelRealPart h t m +
            channelImagPart h t m * (-channelImagPart h t m)) t := fun m _ =>
      (hasDerivAt_channelImagPart h t m).mul (hasDerivAt_channelRealPart h t m)
    have hd : HasDerivWithinAt
        (fun u : ℝ => 2 * ∑ m : Fin M, channelImagPart h u m * channelRealPart h u m)
        (2 * ∑ m : Fin M, (channelRealPart h t m * channelRealPart h t m +
          channelImagPart h t m * (-channelImagPart h t m)))
        Set.univ t :=
      ((HasDerivAt.fun_sum hterm).const_mul 2).hasDerivWithinAt
    have heq : (fun u : ℝ => 2 * ∑ m : Fin M, channelImagPart h u m * channelRealPart h u m) =
        phaseCostPartial h :=
      funext fun u => (phaseCostPartial_def h u).symm
    rw [heq] at hd
    refine hd.congr_deriv ?_
    dsimp only [g']
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖g' t‖ ≤ 2 * ∑ m : Fin M, Complex.normSq (h m) := by
    intro t _
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |∑ m : Fin M, ((channelRealPart h t m) ^ 2 - (channelImagPart h t m) ^ 2)|
        ≤ ∑ m : Fin M, |(channelRealPart h t m) ^ 2 - (channelImagPart h t m) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin M, Complex.normSq (h m) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← channelRealPart_sq_add_imagPart_sq h t m, abs_sub_le_iff]
          constructor <;> linarith [sq_nonneg (channelRealPart h t m),
            sq_nonneg (channelImagPart h t m)]
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => hderiv t) hbound
      (Set.mem_univ t₂) (Set.mem_univ t₁)

/-- Global $L$-Lipschitz bound on $\nabla J$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem phaseAlignGrad_lipschitz {M : ℕ} (h₁ h₂ : Fin M → ℂ)
    (ψ φ : EuclideanSpace ℝ (Fin 2)) :
    ‖phaseAlignGrad h₁ h₂ ψ - phaseAlignGrad h₁ h₂ φ‖ ≤
      phaseAlignLipschitz h₁ h₂ * ‖ψ - φ‖ := by
  set L := phaseAlignLipschitz h₁ h₂
  have hL : 0 ≤ L := phaseAlignLipschitz_nonneg h₁ h₂
  have h0 : |phaseCostPartial h₁ (ψ 0) - phaseCostPartial h₁ (φ 0)| ≤ L * |ψ 0 - φ 0| := by
    have hlip := phaseCostPartial_lipschitz h₁ (ψ 0) (φ 0)
    have hle : 2 * ∑ m : Fin M, Complex.normSq (h₁ m) ≤ L := by
      rw [show L = phaseAlignLipschitz h₁ h₂ from rfl, phaseAlignLipschitz_def]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    exact hlip.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  have h1 : |phaseCostPartial h₂ (ψ 1) - phaseCostPartial h₂ (φ 1)| ≤ L * |ψ 1 - φ 1| := by
    have hlip := phaseCostPartial_lipschitz h₂ (ψ 1) (φ 1)
    have hle : 2 * ∑ m : Fin M, Complex.normSq (h₂ m) ≤ L := by
      rw [show L = phaseAlignLipschitz h₁ h₂ from rfl, phaseAlignLipschitz_def]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    exact hlip.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  have hsq : ‖phaseAlignGrad h₁ h₂ ψ - phaseAlignGrad h₁ h₂ φ‖ ^ 2 ≤ (L * ‖ψ - φ‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, phaseAlignGrad_apply_zero, phaseAlignGrad_apply_one]
    have hs0 : (phaseCostPartial h₁ (ψ 0) - phaseCostPartial h₁ (φ 0)) ^ 2 ≤
        L ^ 2 * (ψ 0 - φ 0) ^ 2 := by
      rw [← sq_abs (phaseCostPartial h₁ (ψ 0) - phaseCostPartial h₁ (φ 0)),
        ← sq_abs (ψ 0 - φ 0), ← mul_pow]
      exact sq_le_sq' (by linarith [abs_nonneg (phaseCostPartial h₁ (ψ 0) -
        phaseCostPartial h₁ (φ 0)), mul_nonneg hL (abs_nonneg (ψ 0 - φ 0))]) h0
    have hs1 : (phaseCostPartial h₂ (ψ 1) - phaseCostPartial h₂ (φ 1)) ^ 2 ≤
        L ^ 2 * (ψ 1 - φ 1) ^ 2 := by
      rw [← sq_abs (phaseCostPartial h₂ (ψ 1) - phaseCostPartial h₂ (φ 1)),
        ← sq_abs (ψ 1 - φ 1), ← mul_pow]
      exact sq_le_sq' (by linarith [abs_nonneg (phaseCostPartial h₂ (ψ 1) -
        phaseCostPartial h₂ (φ 1)), mul_nonneg hL (abs_nonneg (ψ 1 - φ 1))]) h1
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg hL (norm_nonneg _))

/-- Global `TauCeti.HasLipschitzGrad` certificate for the phase-alignment objective
$J(\boldsymbol{\psi})$ with smoothness parameter $L = \text{phaseAlignLipschitz}\ h_1\ h_2$. -/
theorem hasLipschitzGrad_phaseAlignCost {M : ℕ} (h₁ h₂ : Fin M → ℂ) :
    TauCeti.HasLipschitzGrad (phaseAlignLipschitz h₁ h₂)
      (fun ψ : EuclideanSpace ℝ (Fin 2) => phaseAlignCost h₁ h₂ ψ) (phaseAlignGrad h₁ h₂) := by
  refine ⟨phaseAlignLipschitz_nonneg h₁ h₂, fun ψ => ?_, phaseAlignGrad_lipschitz h₁ h₂⟩
  exact (hasGradientAt_phaseAlignCost h₁ h₂ ψ).hasFDerivAt

/-- Gradient descent update step for phase alignment (Eq. (16)):
$\boldsymbol{\psi} \mapsto \boldsymbol{\psi} - \mu \nabla J(\boldsymbol{\psi})$. -/
def phaseAlignStep {M : ℕ} (h₁ h₂ : Fin M → ℂ) (μ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ψ - μ • phaseAlignGrad h₁ h₂ ψ

theorem phaseAlignStep_def {M : ℕ} (h₁ h₂ : Fin M → ℂ) (μ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2)) :
    phaseAlignStep h₁ h₂ μ ψ = ψ - μ • phaseAlignGrad h₁ h₂ ψ := by
  unfold phaseAlignStep; rfl

/-- Gradient descent iterate sequence $\boldsymbol{\psi}^{(n)}$ from initial phase vector
$\boldsymbol{\psi}^{(0)}$ with constant step size $\mu$. -/
def phaseAlignIter {M : ℕ} (h₁ h₂ : Fin M → ℂ) (μ : ℝ) (ψ₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => ψ₀
  | n + 1 => phaseAlignStep h₁ h₂ μ (phaseAlignIter h₁ h₂ μ ψ₀ n)

@[simp]
theorem phaseAlignIter_zero {M : ℕ} (h₁ h₂ : Fin M → ℂ) (μ : ℝ)
    (ψ₀ : EuclideanSpace ℝ (Fin 2)) :
    phaseAlignIter h₁ h₂ μ ψ₀ 0 = ψ₀ := by
  unfold phaseAlignIter; rfl

@[simp]
theorem phaseAlignIter_succ {M : ℕ} (h₁ h₂ : Fin M → ℂ) (μ : ℝ)
    (ψ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    phaseAlignIter h₁ h₂ μ ψ₀ (n + 1) =
      phaseAlignStep h₁ h₂ μ (phaseAlignIter h₁ h₂ μ ψ₀ n) := by
  rw [phaseAlignIter]

/-- One-step sufficient decrease inequality for phase-alignment gradient descent:
$J(\boldsymbol{\psi}^{(n+1)}) \le J(\boldsymbol{\psi}^{(n)}) -
\bigl(\mu - \frac{L\mu^2}{2}\bigr) \|\nabla J(\boldsymbol{\psi}^{(n)})\|^2$. -/
theorem phaseAlignIter_sufficient_decrease {M : ℕ} (h₁ h₂ : Fin M → ℂ) (μ : ℝ)
    (ψ₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ (n + 1)) ≤
      phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n) -
        (μ - phaseAlignLipschitz h₁ h₂ * μ ^ 2 / 2) *
          ‖phaseAlignGrad h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)‖ ^ 2 := by
  set x := phaseAlignIter h₁ h₂ μ ψ₀ n
  set g := phaseAlignGrad h₁ h₂ x
  set L := phaseAlignLipschitz h₁ h₂
  have hdesc := (hasLipschitzGrad_phaseAlignCost h₁ h₂).apply_le_add_inner_add_div_norm_sq x
    (phaseAlignStep h₁ h₂ μ x)
  have hdiff : phaseAlignStep h₁ h₂ μ x - x = (-μ) • g := by
    rw [phaseAlignStep_def]
    simp [g, sub_eq_add_neg, neg_smul, add_comm]
  rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hdesc
  rw [phaseAlignIter_succ]
  linarith

/-- Monotone non-increasing cost values whenever $0 \le \mu$ and $L \mu \le 2$. -/
theorem phaseAlignIter_antitone {M : ℕ} (h₁ h₂ : Fin M → ℂ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hstep : phaseAlignLipschitz h₁ h₂ * μ ≤ 2) (ψ₀ : EuclideanSpace ℝ (Fin 2)) :
    Antitone (fun n : ℕ => phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hdec := phaseAlignIter_sufficient_decrease h₁ h₂ μ ψ₀ n
  have hc : 0 ≤ μ - phaseAlignLipschitz h₁ h₂ * μ ^ 2 / 2 := by
    have h2 : 0 ≤ 2 - phaseAlignLipschitz h₁ h₂ * μ := by linarith
    have hmul : 0 ≤ μ * (2 - phaseAlignLipschitz h₁ h₂ * μ) / 2 := by positivity
    linarith
  nlinarith [sq_nonneg ‖phaseAlignGrad h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)‖]

/-- **Inner-layer monotone convergence (Section IV-B)**: for $0 \le \mu$ and $L\mu \le 2$, the
non-increasing bounded-below phase-alignment cost sequence converges to its infimum. -/
theorem phaseAlignIter_cost_converges {M : ℕ} (h₁ h₂ : Fin M → ℂ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hstep : phaseAlignLipschitz h₁ h₂ * μ ≤ 2) (ψ₀ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (⨅ n : ℕ, phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)) ∧
      Filter.Tendsto (fun n : ℕ => phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n))
        Filter.atTop (𝓝 (⨅ n : ℕ, phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n))) := by
  have hanti := phaseAlignIter_antitone h₁ h₂ hμ hstep ψ₀
  have hbdd : BddBelow (Set.range fun n : ℕ =>
      phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact phaseAlignCost_nonneg h₁ h₂ _
  exact ⟨le_ciInf fun n => phaseAlignCost_nonneg h₁ h₂ _, tendsto_atTop_ciInf hanti hbdd⟩

/-- Summability of squared gradient norms under $0 < \mu$ and $L\mu < 2$. -/
theorem phaseAlignIter_summable_grad_sq {M : ℕ} (h₁ h₂ : Fin M → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (hstep : phaseAlignLipschitz h₁ h₂ * μ < 2) (ψ₀ : EuclideanSpace ℝ (Fin 2)) :
    Summable (fun n : ℕ => ‖phaseAlignGrad h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)‖ ^ 2) := by
  set c := μ - phaseAlignLipschitz h₁ h₂ * μ ^ 2 / 2
  have hc : 0 < c := by
    have h2 : 0 < 2 - phaseAlignLipschitz h₁ h₂ * μ := by linarith
    have hmul : 0 < μ * (2 - phaseAlignLipschitz h₁ h₂ * μ) / 2 := by positivity
    dsimp only [c]; linarith
  have hsum_le : ∀ N : ℕ,
      c * ∑ n ∈ Finset.range N, ‖phaseAlignGrad h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)‖ ^ 2 ≤
        phaseAlignCost h₁ h₂ ψ₀ - phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hdec := phaseAlignIter_sufficient_decrease h₁ h₂ μ ψ₀ N
      dsimp only [c] at ih ⊢
      linarith
  refine summable_of_sum_range_le (c := phaseAlignCost h₁ h₂ ψ₀ / c)
    (fun _ => sq_nonneg _) (fun N => ?_)
  have hnn : 0 ≤ phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ N) := phaseAlignCost_nonneg _ _ _
  have hle := hsum_le N
  rw [le_div_iff₀' hc]
  linarith

/-- **Asymptotic stationarity (Section IV-B)**: for $0 < \mu$ and $L\mu < 2$, the phase-alignment
gradient vanishes along the iterate sequence, $\nabla J(\boldsymbol{\psi}^{(n)}) \to 0$. -/
theorem phaseAlignIter_grad_tendsto_zero {M : ℕ} (h₁ h₂ : Fin M → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (hstep : phaseAlignLipschitz h₁ h₂ * μ < 2) (ψ₀ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun n : ℕ => phaseAlignGrad h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n))
      Filter.atTop (𝓝 0) := by
  have hsq : Filter.Tendsto
      (fun n : ℕ => ‖phaseAlignGrad h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)‖ ^ 2)
      Filter.atTop (𝓝 0) :=
    (phaseAlignIter_summable_grad_sq h₁ h₂ hμ hstep ψ₀).tendsto_atTop_zero
  have hnorm : Filter.Tendsto
      (fun n : ℕ => ‖phaseAlignGrad h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)‖)
      Filter.atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    exact Real.sqrt_sq
      (norm_nonneg (phaseAlignGrad h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n)))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-! ### 5. Nontrivial M = 2 Non-Vacuity Convergence Witness -/

private lemma half_le_sin_of_nonneg_of_le_pi_div_two {x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x ≤ Real.pi / 2) : x / 2 ≤ Real.sin x := by
  rcases hx0.eq_or_lt with rfl | hpos
  · simp
  · have hcube := Real.sin_gt_sub_cube hpos
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hx2 : x ^ 2 ≤ (3.15 / 2 : ℝ) ^ 2 := by
      have : x ≤ 3.15 / 2 := by linarith
      nlinarith
    have hcubebound : x ^ 3 / 6 ≤ x / 2 := by
      have h1 : x ^ 2 / 6 ≤ 1 / 2 := by nlinarith
      nlinarith
    linarith

/-- **Nontrivial $M = 2$ phase-alignment convergence witness**: for the complex array
$\mathbf{h}_1 = [1 + j, 1 + j]^T$, $\mathbf{h}_2 = [1 - j, 1 - j]^T$ starting at
$\boldsymbol{\psi}^{(0)} = [0, 0]^T$ with step size $\mu = 1 / 8 = 1 / L$, the gradient descent
sequence converges geometrically to the exact global minimizer $\boldsymbol{\psi}^* =
[-\pi/4, \pi/4]^T$ with $J(\boldsymbol{\psi}^*) = 0$ and $\nabla J(\boldsymbol{\psi}^*) = 0$. -/
theorem exists_nontrivial_m2_phaseAlignment_convergence :
    ∃ (h₁ h₂ : Fin 2 → ℂ) (ψ₀ ψStar : EuclideanSpace ℝ (Fin 2)) (μ : ℝ),
      (∀ m : Fin 2, (h₁ m).im ≠ 0 ∧ (h₂ m).im ≠ 0) ∧
      0 < phaseAlignCost h₁ h₂ ψ₀ ∧
      0 < μ ∧ phaseAlignLipschitz h₁ h₂ * μ < 2 ∧
      phaseAlignCost h₁ h₂ ψStar = 0 ∧
      phaseAlignGrad h₁ h₂ ψStar = 0 ∧
      Filter.Tendsto (phaseAlignIter h₁ h₂ μ ψ₀) Filter.atTop (𝓝 ψStar) ∧
      Filter.Tendsto (fun n : ℕ => phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n))
        Filter.atTop (𝓝 0) := by
  let h₁ : Fin 2 → ℂ := fun _ => 1 + Complex.I
  let h₂ : Fin 2 → ℂ := fun _ => 1 - Complex.I
  let ψ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let ψStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun k : Fin 2 => if k = 0 then -Real.pi / 4 else Real.pi / 4)
  let μ : ℝ := 1 / 8
  let δ : ℕ → ℝ := Nat.rec (Real.pi / 4) (fun _ d => d - (1 / 2) * Real.sin (2 * d))
  have hδ0 : δ 0 = Real.pi / 4 := rfl
  have hδ_succ : ∀ n : ℕ, δ (n + 1) = δ n - (1 / 2) * Real.sin (2 * δ n) := fun _ => rfl
  have hδ_mem : ∀ n : ℕ, 0 ≤ δ n ∧ δ n ≤ Real.pi / 4 := by
    intro n
    induction n with
    | zero => rw [hδ0]; exact ⟨by positivity, le_rfl⟩
    | succ n ih =>
      rw [hδ_succ]
      have h2nn : 0 ≤ 2 * δ n := by linarith [ih.1]
      have h2le : 2 * δ n ≤ Real.pi := by linarith [ih.2]
      have hsin_le : Real.sin (2 * δ n) ≤ 2 * δ n := Real.sin_le h2nn
      have hsin_nn : 0 ≤ Real.sin (2 * δ n) := Real.sin_nonneg_of_mem_Icc ⟨h2nn, h2le⟩
      exact ⟨by linarith, by linarith [ih.2]⟩
  have hδ_decay : ∀ n : ℕ, δ n ≤ (1 / 2 : ℝ) ^ n * (Real.pi / 4) := by
    intro n
    induction n with
    | zero => rw [hδ0]; simp
    | succ n ih =>
      have hge := half_le_sin_of_nonneg_of_le_pi_div_two (x := 2 * δ n)
        (by linarith [(hδ_mem n).1]) (by linarith [(hδ_mem n).2])
      have hstep : δ (n + 1) ≤ (1 / 2) * δ n := by
        rw [hδ_succ]
        linarith
      calc δ (n + 1) ≤ (1 / 2) * δ n := hstep
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * (Real.pi / 4)) := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) * (Real.pi / 4) := by ring
  have hpart1 : ∀ t : ℝ, phaseCostPartial h₁ t = 4 * Real.cos (2 * t) := by
    intro t
    rw [phaseCostPartial_def, Fin.sum_univ_two]
    simp only [channelImagPart_def, channelRealPart_def, h₁, Complex.add_re, Complex.one_re,
      Complex.I_re, add_zero, Complex.add_im, Complex.one_im, Complex.I_im, zero_add, one_mul]
    rw [Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq t
    linarith [sq (Real.sin t), sq (Real.cos t)]
  have hpart2 : ∀ t : ℝ, phaseCostPartial h₂ t = -4 * Real.cos (2 * t) := by
    intro t
    rw [phaseCostPartial_def, Fin.sum_univ_two]
    simp only [channelImagPart_def, channelRealPart_def, h₂, Complex.sub_re, Complex.one_re,
      Complex.I_re, sub_zero, Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub, one_mul]
    rw [Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq t
    linarith [sq (Real.sin t), sq (Real.cos t)]
  have hiter : ∀ n : ℕ,
      phaseAlignIter h₁ h₂ μ ψ₀ n 0 = -Real.pi / 4 + δ n ∧
      phaseAlignIter h₁ h₂ μ ψ₀ n 1 = Real.pi / 4 - δ n := by
    intro n
    induction n with
    | zero =>
      simp only [phaseAlignIter_zero, ψ₀, PiLp.zero_apply, hδ0]
      constructor <;> ring
    | succ n ih =>
      rw [phaseAlignIter_succ, phaseAlignStep_def, hδ_succ]
      have hcos1 : Real.cos (2 * (-Real.pi / 4 + δ n)) = Real.sin (2 * δ n) := by
        have : 2 * (-Real.pi / 4 + δ n) = 2 * δ n - Real.pi / 2 := by ring
        rw [this, Real.cos_sub_pi_div_two]
      have hcos2 : Real.cos (2 * (Real.pi / 4 - δ n)) = Real.sin (2 * δ n) := by
        have : 2 * (Real.pi / 4 - δ n) = Real.pi / 2 - 2 * δ n := by ring
        rw [this, Real.cos_pi_div_two_sub]
      constructor
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, phaseAlignGrad_apply_zero,
          ih.1, hpart1, hcos1]
        dsimp only [μ]
        ring
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, phaseAlignGrad_apply_one,
          ih.2, hpart2, hcos2]
        dsimp only [μ]
        ring
  have hδ_tend : Filter.Tendsto δ Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hδ_mem n).1) hδ_decay
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (Real.pi / 4))
        Filter.atTop (𝓝 (0 * (Real.pi / 4))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (Real.pi / 4)
    simpa using hpow
  refine ⟨h₁, h₂, ψ₀, ψStar, μ, fun _ => ⟨by simp [h₁], by simp [h₂]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [phaseAlignCost_eq_sum_channelImagPart]
    simp [ψ₀, channelImagPart_def, h₁, h₂]
  · dsimp only [μ]; norm_num
  · have hL : phaseAlignLipschitz h₁ h₂ = 8 := by
      rw [phaseAlignLipschitz_def]
      have hn1 : Complex.normSq (1 + Complex.I) = 2 := by
        simp [Complex.normSq_apply]; norm_num
      have hn2 : Complex.normSq (1 - Complex.I) = 2 := by
        simp [Complex.normSq_apply]; norm_num
      simp [h₁, h₂, hn1, hn2]
      norm_num
    rw [hL]
    dsimp only [μ]
    norm_num
  · rw [phaseAlignCost_eq_sum_channelImagPart]
    have hcos : Real.cos (-Real.pi / 4) = Real.cos (Real.pi / 4) := by
      rw [neg_div, Real.cos_neg]
    have hsin : Real.sin (-Real.pi / 4) = -Real.sin (Real.pi / 4) := by
      rw [neg_div, Real.sin_neg]
    have h4 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp [ψStar, channelImagPart_def, h₁, h₂, hcos, hsin, h4]
  · ext k
    fin_cases k
    · change phaseCostPartial h₁ (-Real.pi / 4) = 0
      rw [hpart1, show 2 * (-Real.pi / 4) = -(Real.pi / 2) by ring, Real.cos_neg,
        Real.cos_pi_div_two, mul_zero]
    · change phaseCostPartial h₂ (Real.pi / 4) = 0
      rw [hpart2, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ n : ℕ,
        ‖phaseAlignIter h₁ h₂ μ ψ₀ n - ψStar‖ = Real.sqrt 2 * δ n := by
      intro n
      have hsq : ‖phaseAlignIter h₁ h₂ μ ψ₀ n - ψStar‖ ^ 2 = (Real.sqrt 2 * δ n) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
          (hiter n).1, (hiter n).2]
        simp [ψStar, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      have hpos : 0 ≤ Real.sqrt 2 * δ n := mul_nonneg (Real.sqrt_nonneg _) (hδ_mem n).1
      nlinarith [norm_nonneg (phaseAlignIter h₁ h₂ μ ψ₀ n - ψStar)]
    simp_rw [hnorm]
    simpa using hδ_tend.const_mul (Real.sqrt 2)
  · have hcost_le : ∀ n : ℕ,
        phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n) ≤ 8 * (δ n) ^ 2 := by
      intro n
      have hsin1 : (channelImagPart h₁ (phaseAlignIter h₁ h₂ μ ψ₀ n 0) 0) ^ 2 =
          2 * (Real.sin (δ n)) ^ 2 := by
        rw [(hiter n).1, channelImagPart_def]
        simp only [h₁, Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.add_im,
          Complex.one_im, Complex.I_im, zero_add, one_mul]
        have h2 : (Real.sin (-Real.pi / 4 + δ n) + Real.cos (-Real.pi / 4 + δ n)) ^ 2 =
            1 + Real.sin (2 * (-Real.pi / 4 + δ n)) := by
          have := Real.sin_two_mul (-Real.pi / 4 + δ n)
          have hsc := Real.sin_sq_add_cos_sq (-Real.pi / 4 + δ n)
          linarith [sq (Real.sin (-Real.pi / 4 + δ n)), sq (Real.cos (-Real.pi / 4 + δ n))]
        rw [h2]
        have hsin2 : Real.sin (2 * (-Real.pi / 4 + δ n)) = -Real.cos (2 * δ n) := by
          have : 2 * (-Real.pi / 4 + δ n) = 2 * δ n - Real.pi / 2 := by ring
          rw [this, Real.sin_sub_pi_div_two]
        rw [hsin2, Real.cos_two_mul']
        have hsc := Real.sin_sq_add_cos_sq (δ n)
        linarith [sq (Real.sin (δ n)), sq (Real.cos (δ n))]
      have hsin2 : (channelImagPart h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n 1) 0) ^ 2 =
          2 * (Real.sin (δ n)) ^ 2 := by
        rw [(hiter n).2, channelImagPart_def]
        simp only [h₂, Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero, Complex.sub_im,
          Complex.one_im, Complex.I_im, zero_sub, one_mul]
        have h2 : (Real.sin (Real.pi / 4 - δ n) + (-1) * Real.cos (Real.pi / 4 - δ n)) ^ 2 =
            1 - Real.sin (2 * (Real.pi / 4 - δ n)) := by
          have := Real.sin_two_mul (Real.pi / 4 - δ n)
          have hsc := Real.sin_sq_add_cos_sq (Real.pi / 4 - δ n)
          linarith [sq (Real.sin (Real.pi / 4 - δ n)), sq (Real.cos (Real.pi / 4 - δ n))]
        rw [h2]
        have hsin2 : Real.sin (2 * (Real.pi / 4 - δ n)) = Real.cos (2 * δ n) := by
          have : 2 * (Real.pi / 4 - δ n) = Real.pi / 2 - 2 * δ n := by ring
          rw [this, Real.sin_pi_div_two_sub]
        rw [hsin2, Real.cos_two_mul']
        have hsc := Real.sin_sq_add_cos_sq (δ n)
        linarith [sq (Real.sin (δ n)), sq (Real.cos (δ n))]
      have hcost_eq : phaseAlignCost h₁ h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n) =
          8 * (Real.sin (δ n)) ^ 2 := by
        rw [phaseAlignCost_eq_sum_channelImagPart, Fin.sum_univ_two, Fin.sum_univ_two]
        have ha : ∀ m : Fin 2, channelImagPart h₁ (phaseAlignIter h₁ h₂ μ ψ₀ n 0) m =
            channelImagPart h₁ (phaseAlignIter h₁ h₂ μ ψ₀ n 0) 0 := fun _ => rfl
        have hb : ∀ m : Fin 2, channelImagPart h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n 1) m =
            channelImagPart h₂ (phaseAlignIter h₁ h₂ μ ψ₀ n 1) 0 := fun _ => rfl
        rw [ha 1, hb 1, hsin1, hsin2]
        ring
      rw [hcost_eq]
      have hsin_le := Real.sin_le (hδ_mem n).1
      have hsin_nn := Real.sin_nonneg_of_mem_Icc
        ⟨(hδ_mem n).1, le_trans (hδ_mem n).2 (by linarith [Real.pi_pos])⟩
      nlinarith [sq_nonneg (δ n - Real.sin (δ n))]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => phaseAlignCost_nonneg h₁ h₂ _) hcost_le
    simpa using (hδ_tend.pow 2).const_mul 8

end Papers.arxiv_2610_38451

end
