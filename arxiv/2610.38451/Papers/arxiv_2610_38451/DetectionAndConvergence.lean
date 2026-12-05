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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_38451.PowerAllocation
public import Papers.arxiv_2610_38451.SystemModel

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Outer-Layer Online Signal Detection, Algorithm 1, and Convergence Analysis

Formalizes Section III-C, Algorithm 1 (`\label{alg:alternating_optimization}`), and Section IV
(`\label{sec:complexity_convergence}`) of Shen et al. for Rydberg Atomic Quantum Receiver (RAQR)
empowered Hybrid NOMA:

1. **Outer-Layer Online Signal Detection (Section III-C, Eqs. 25--28)**:
   - Element-wise phase pre-compensation $\tilde{\mathbf{y}}_t = \mathbf{y}_t \circ e^{-j\psi}$
     (Eq. 25), forward phase rotation $\mathbf{y}_t \circ e^{j\psi}$, linearized amplitude
     observation $\hat{\mathbf{z}}_t = |\tilde{\mathbf{y}}_t| - |\mathbf{b}|$ (Eq. 26), and
     optimal real-valued equivalent channel matrix
     $\mathbf{H}_t^{\mathrm{opt}} = \Re\{\mathbf{H}_t \circ e^{j\boldsymbol{\psi}^*}\}$.
   - Small-signal amplitude linearization bound when the local oscillator is phase-aligned,
     together with a concrete sign-convention discrepancy witness
     (`precompensate_neg_sign_discrepancy`) showing why Eq. (25)'s $e^{-j\boldsymbol{\psi}^*}$
     yields $\Re\{h e^{-j\psi^*}\}$ rather than $\Re\{h e^{j\psi^*}\}$ in Eq. (26) whenever
     $\sin \psi^* \neq 0$.
   - Linear MMSE Gram matrix $\mathbf{H}_{\mathrm{opt}}^T \mathbf{H}_{\mathrm{opt}} + \sigma^2
     \mathbf{I}_2$ and estimator
     $\hat{\mathbf{s}}_{\mathrm{MMSE}} = (\mathbf{H}_{\mathrm{opt}}^T \mathbf{H}_{\mathrm{opt}} +
     \sigma^2 \mathbf{I}_2)^{-1} \mathbf{H}_{\mathrm{opt}}^T \hat{\mathbf{z}}_t$ (Eq. 27),
     proving unconditional positive definiteness for any $\sigma^2 > 0$, exact normal equations,
     and global Tikhonov least-squares optimality and uniqueness.
   - Nearest-constellation PAM hard-decision demapping $\mathcal{Q}(\hat{s}_{k,t})$ (Eq. 28),
     exact Voronoi-cell symbol recovery inside half the minimum distance, and symmetric
     $L$-PAM constellations.
2. **Algorithm 1 and Global Lyapunov Convergence (Algorithm 1 & Section IV-B)**:
   - Alternating outer-loop iteration between inner-layer phase alignment and middle-layer KKT
     power allocation, relative power change $\Delta$, and finite termination within $N_{\max}$
     iterations.
   - Monotone antitonicity of the clamped optimal Hybrid NOMA total power in the effective
     channel gains $(G_{1,1}, G_{1,2}, G_{2,2})$, monotone non-increasing convergence of the
     Lyapunov sequence $\{P_{\mathrm{total}}^{(n)}\}$, and LMMSE operator norm stability
     $\|(\mathbf{H}_{\mathrm{opt}}^T \mathbf{H}_{\mathrm{opt}} + \sigma^2 \mathbf{I}_2)^{-1}
     \mathbf{H}_{\mathrm{opt}}^T\| \le \sqrt{G_{1,1} + G_{2,2}} / \sigma^2$.
3. **Computational Complexity Analysis (Section IV-A)**:
   - Exact arithmetic operation counts and `Asymptotics.IsBigO` / `IsLittleO` scaling as
     $M \to \infty$: $\mathcal{O}(M)$ per inner iteration ($\mathcal{O}(I_{\mathrm{in}} M)$
     cumulative), $\mathcal{O}(1)$ middle layer, $M^2$ multiplications and $M(M - 1)$ additions
     ($\mathcal{O}(M^2)$) for outer detection, $\mathcal{O}(I_{\mathrm{loop}} I_{\mathrm{in}} M)$
     overall optimization complexity, and $o(M^{7/2})$ relative to SDP benchmarks.
4. **End-to-End Three-Layer Non-Vacuity Witness**:
   - `exists_nontrivial_threeLayer_endToEnd`: concrete $M = 2$ instance verifying phase-aligned
     channel matrix construction, KKT optimal power allocation, LMMSE soft estimation, and exact
     PAM hard-decision symbol recovery.

## Main declarations

- `Papers.«arxiv-2610.38451».phasePrecompensate`, `phasePrecompensate_forward`,
  `linearizedAmplitudeObs`, `optRealChannelMatrix`: Eqs. (25)--(26) preprocessing and channel.
- `Papers.«arxiv-2610.38451».linearizedAmplitudeObs_aligned_bound`,
  `precompensate_neg_sign_discrepancy`: small-signal linearization bound and Eq. (25) sign erratum.
- `Papers.«arxiv-2610.38451».lmmseGramMatrix`, `lmmseEstimate`, `tikhonovObjective`,
  `lmmseGramMatrix_posDef`, `lmmseEstimate_satisfies_normalEq`,
  `lmmseEstimate_minimizes_tikhonov`: Eq. (27) LMMSE detector and global Tikhonov optimality.
- `Papers.«arxiv-2610.38451».pamHardDecision`, `symmetricPamConstellation`,
  `pamHardDecision_eq_of_lt_half_minDist`: Eq. (28) PAM hard-decision demapping and Voronoi bound.
- `Papers.«arxiv-2610.38451».outerLoopIter`, `outerLoopHalts`, `relativePowerChange`,
  `outerLoopHalts_of_maxIter`: Algorithm 1 outer iteration and finite termination.
- `Papers.«arxiv-2610.38451».optHybridTotalPower_antitone_gains`,
  `alternatingOpt_power_converges`, `lmmseFilter_l2_opNorm_le`: Section IV-B Lyapunov monotone
  convergence and outer-layer LMMSE operator norm bound.
- `Papers.«arxiv-2610.38451».innerLayerOps`, `middleLayerOps`, `outerDetectionMults`,
  `outerDetectionAdds`, `outerDetectionOps`, `totalOptimizationOps`, `linear_isLittleO_sdp`:
  Section IV-A operation counts and asymptotic complexity bounds.
- `Papers.«arxiv-2610.38451».exists_nontrivial_threeLayer_endToEnd`: end-to-end $M = 2$ witness.

## Source correspondence

- `Paper_draft.tex`, Section III-C (`\label{eq:linear_model}`),
  Algorithm 1 (`\label{alg:alternating_optimization}`), and Section IV
  (`\label{sec:complexity_convergence}`, `\label{subsec:complexity}`,
  `\label{subsec:convergence}`), `arXiv:2610.38451v1`.

## Formalization notes

See `README.md#formalization-notes` regarding the negative phase-precompensation exponent
$e^{-j\boldsymbol{\psi}^*}$ written in Eq. (25) versus the positive rotation
$e^{j\boldsymbol{\psi}^*}$ used to define $\mathbf{h}_{k,t}^{\mathrm{opt}} =
\Re\{\mathbf{h}_{k,t} \circ e^{j\boldsymbol{\psi}^*}\}$ in Eq. (26) (`\label{eq:linear_model}`).
-/

public section

open Filter Topology
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2610_38451

/-! ### 1. Phase Pre-Compensation and Linearized Amplitude Observation (Eqs. 25--26) -/

/-- Element-wise phase pre-compensation $\tilde{\mathbf{y}}_t = \mathbf{y}_t \circ e^{-j\psi}$
from Eq. (25). -/
noncomputable def phasePrecompensate {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) : Fin M → ℂ :=
  fun m => y m * Complex.exp (-Complex.I * ψ)

theorem phasePrecompensate_def {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) :
    phasePrecompensate y ψ = fun m => y m * Complex.exp (-Complex.I * ψ) := by
  unfold phasePrecompensate; rfl

@[simp]
theorem phasePrecompensate_apply {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    phasePrecompensate y ψ m = y m * Complex.exp (-Complex.I * ψ) := by
  unfold phasePrecompensate; rfl

/-- Forward element-wise phase rotation $\mathbf{y}_t \circ e^{j\psi}$ matching the channel
compensation convention $\mathbf{h}_{k,t} \circ e^{j\psi_k}$ in `SystemModel.lean`. -/
noncomputable def phasePrecompensate_forward {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) : Fin M → ℂ :=
  fun m => y m * Complex.exp (Complex.I * ψ)

theorem phasePrecompensate_forward_def {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) :
    phasePrecompensate_forward y ψ = fun m => y m * Complex.exp (Complex.I * ψ) := by
  unfold phasePrecompensate_forward; rfl

@[simp]
theorem phasePrecompensate_forward_apply {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    phasePrecompensate_forward y ψ m = y m * Complex.exp (Complex.I * ψ) := by
  unfold phasePrecompensate_forward; rfl

theorem phasePrecompensate_eq_forward_neg {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) :
    phasePrecompensate y ψ = phasePrecompensate_forward y (-ψ) := by
  ext m
  simp [phasePrecompensate_apply, phasePrecompensate_forward_apply]

theorem norm_phasePrecompensate {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    ‖phasePrecompensate y ψ m‖ = ‖y m‖ := by
  rw [phasePrecompensate_apply, norm_mul,
    show (-Complex.I * (ψ : ℂ)) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_phasePrecompensate_forward {M : ℕ} (y : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    ‖phasePrecompensate_forward y ψ m‖ = ‖y m‖ := by
  rw [phasePrecompensate_forward_apply, norm_mul, mul_comm Complex.I (ψ : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Linearized real-valued amplitude observation
$\hat{\mathbf{z}}_t = |\tilde{\mathbf{y}}_t| - |\mathbf{b}| \in \mathbb{R}^M$ from Eq. (26). -/
noncomputable def linearizedAmplitudeObs {M : ℕ} (yTilde b : Fin M → ℂ) : Fin M → ℝ :=
  fun m => ‖yTilde m‖ - ‖b m‖

theorem linearizedAmplitudeObs_def {M : ℕ} (yTilde b : Fin M → ℂ) :
    linearizedAmplitudeObs yTilde b = fun m => ‖yTilde m‖ - ‖b m‖ := by
  unfold linearizedAmplitudeObs; rfl

@[simp]
theorem linearizedAmplitudeObs_apply {M : ℕ} (yTilde b : Fin M → ℂ) (m : Fin M) :
    linearizedAmplitudeObs yTilde b m = ‖yTilde m‖ - ‖b m‖ := by
  unfold linearizedAmplitudeObs; rfl

/-- Optimal real-valued equivalent two-user channel matrix
$\mathbf{H}_t^{\mathrm{opt}} = \Re\{\mathbf{H}_t \circ e^{j\boldsymbol{\psi}^*}\} \in
\mathbb{R}^{M \times 2}$ from Eq. (26). -/
noncomputable def optRealChannelMatrix {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    Matrix (Fin M) (Fin 2) ℝ :=
  Matrix.of fun m k => if k = 0 then equivRealChannel h₁ (ψ 0) m else equivRealChannel h₂ (ψ 1) m

theorem optRealChannelMatrix_def {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    optRealChannelMatrix h₁ h₂ ψ =
      Matrix.of fun m k =>
        if k = 0 then equivRealChannel h₁ (ψ 0) m else equivRealChannel h₂ (ψ 1) m := by
  unfold optRealChannelMatrix; rfl

@[simp]
theorem optRealChannelMatrix_apply_zero {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ)
    (m : Fin M) :
    optRealChannelMatrix h₁ h₂ ψ m 0 = equivRealChannel h₁ (ψ 0) m := by
  unfold optRealChannelMatrix; rfl

@[simp]
theorem optRealChannelMatrix_apply_one {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ)
    (m : Fin M) :
    optRealChannelMatrix h₁ h₂ ψ m 1 = equivRealChannel h₂ (ψ 1) m := by
  unfold optRealChannelMatrix; rfl

theorem optRealChannelMatrix_mulVec {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ)
    (s : Fin 2 → ℝ) (m : Fin M) :
    (optRealChannelMatrix h₁ h₂ ψ *ᵥ s) m =
      equivRealChannel h₁ (ψ 0) m * s 0 + equivRealChannel h₂ (ψ 1) m * s 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Small-signal linearization bound for `linearizedAmplitudeObs`**: when the local oscillator
has phase-aligned reference $\mathbf{b}_m = r_m e^{-j\psi}$ ($r_m > 0$) and the received signal
is $\mathbf{y}_m = \mathbf{h}_{1,m} s_1 + \mathbf{h}_{2,m} s_2 + \mathbf{b}_m + \mathbf{n}_m$,
applying forward rotation $\mathbf{y}_t \circ e^{j\psi}$ yields
$\bigl|\hat{z}_{m,t} - (\mathbf{H}_t^{\mathrm{opt}} \mathbf{s})_m -
\Re\{n_{m,t} e^{j\psi}\}\bigr| \le
\frac{|\mathbf{h}_{1,m} s_1 + \mathbf{h}_{2,m} s_2 + \mathbf{n}_m|^2}{r_m}$. -/
theorem linearizedAmplitudeObs_aligned_bound {M : ℕ} (h₁ h₂ n : Fin M → ℂ)
    (r : Fin M → ℝ) (hr : ∀ m, 0 < r m) (ψ s₁ s₂ : ℝ) (m : Fin M) :
    let b : Fin M → ℂ := fun i => (r i : ℂ) * Complex.exp (-Complex.I * ψ)
    let y : Fin M → ℂ := rxComplexSignal h₁ h₂ b n (s₁ : ℂ) (s₂ : ℂ)
    let yTilde : Fin M → ℂ := phasePrecompensate_forward y ψ
    let Hopt : Matrix (Fin M) (Fin 2) ℝ := optRealChannelMatrix h₁ h₂ (fun _ => ψ)
    let s : Fin 2 → ℝ := fun k => if k = 0 then s₁ else s₂
    |linearizedAmplitudeObs yTilde b m - (Hopt *ᵥ s) m -
        (n m * Complex.exp (Complex.I * ψ)).re| ≤
      ‖h₁ m * (s₁ : ℂ) + h₂ m * (s₂ : ℂ) + n m‖ ^ 2 / r m := by
  intro b y yTilde Hopt s
  have hexp_cancel :
      Complex.exp (-Complex.I * (ψ : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  have hb_rot : b m * Complex.exp (Complex.I * ψ) = (r m : ℂ) := by
    dsimp only [b]
    rw [mul_assoc, hexp_cancel, mul_one]
  have hb_norm : ‖b m‖ = r m := by
    dsimp only [b]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr m).le,
      show (-Complex.I * (ψ : ℂ)) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  set δ : ℂ := (h₁ m * (s₁ : ℂ) + h₂ m * (s₂ : ℂ) + n m) * Complex.exp (Complex.I * ψ)
  have hyTilde_eq : yTilde m = (r m : ℂ) + δ := by
    dsimp only [yTilde, y, δ]
    rw [phasePrecompensate_forward_apply, rxComplexSignal_apply]
    calc
      (h₁ m * (s₁ : ℂ) + h₂ m * (s₂ : ℂ) + b m + n m) * Complex.exp (Complex.I * ψ)
          = b m * Complex.exp (Complex.I * ψ) +
              (h₁ m * (s₁ : ℂ) + h₂ m * (s₂ : ℂ) + n m) * Complex.exp (Complex.I * ψ) := by ring
      _ = (r m : ℂ) + δ := by rw [hb_rot]
  have hr_ne : (r m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr m).ne'
  have hlin := small_signal_amplitude_linearization (r m : ℂ) δ hr_ne
  have hr_norm : ‖(r m : ℂ)‖ = r m := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr m).le]
  have hunit : (r m : ℂ) / (‖(r m : ℂ)‖ : ℂ) = 1 := by
    rw [hr_norm, div_self hr_ne]
  have hδ_re : (δ * star ((r m : ℂ) / (‖(r m : ℂ)‖ : ℂ))).re =
      (Hopt *ᵥ s) m + (n m * Complex.exp (Complex.I * ψ)).re := by
    rw [hunit, star_one, mul_one]
    dsimp only [δ, Hopt, s]
    rw [optRealChannelMatrix_mulVec]
    simp only [↓reduceIte, one_ne_zero, equivRealChannel_apply]
    have hmul : (h₁ m * (s₁ : ℂ) + h₂ m * (s₂ : ℂ) + n m) * Complex.exp (Complex.I * ψ) =
        (h₁ m * Complex.exp (Complex.I * ψ)) * (s₁ : ℂ) +
          (h₂ m * Complex.exp (Complex.I * ψ)) * (s₂ : ℂ) +
          n m * Complex.exp (Complex.I * ψ) := by ring
    rw [hmul, Complex.add_re, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  have hδ_norm : ‖δ‖ = ‖h₁ m * (s₁ : ℂ) + h₂ m * (s₂ : ℂ) + n m‖ := by
    dsimp only [δ]
    rw [norm_mul,
      show Complex.exp (Complex.I * (ψ : ℂ)) = Complex.exp ((ψ : ℂ) * Complex.I) by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hδ_re, hr_norm, hδ_norm] at hlin
  rw [linearizedAmplitudeObs_apply, hyTilde_eq, hb_norm]
  convert hlin using 2
  ring

/-- **Eq. (25) sign-convention discrepancy witness**: when $\mathbf{h}_1 = [j]^T$,
$\mathbf{b} = [1]^T$, $\psi_1^* = \pi/2$, and $s_1 = 1$, rotating $\mathbf{y}$ by
$e^{-j\psi_1^*} = -j$ as written in Eq. (25) produces first-order amplitude shift
$\Re\{h_1 e^{-j\psi_1^*}\} = 1$, whereas $\mathbf{H}^{\mathrm{opt}} = \Re\{\mathbf{h}_1
e^{j\psi_1^*}\}$ in Eq. (26) has entry $-1$. -/
theorem precompensate_neg_sign_discrepancy :
    let h₁ : Fin 1 → ℂ := fun _ => Complex.I
    let h₂ : Fin 1 → ℂ := fun _ => 0
    let b : Fin 1 → ℂ := fun _ => 1
    let ψ : Fin 2 → ℝ := fun k => if k = 0 then Real.pi / 2 else 0
    let y : Fin 1 → ℂ := rxComplexSignal h₁ h₂ b 0 1 0
    let Hopt : Matrix (Fin 1) (Fin 2) ℝ := optRealChannelMatrix h₁ h₂ ψ
    let s : Fin 2 → ℝ := fun k => if k = 0 then 1 else 0
    (Hopt *ᵥ s) 0 = -1 ∧
      (phasePrecompensate y (ψ 0) 0 - b 0 * Complex.exp (-Complex.I * ψ 0)).re = 1 := by
  intro h₁ h₂ b ψ y Hopt s
  have hexp_pos : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  have hexp_neg : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, hexp_pos, Complex.inv_I]
  constructor
  · rw [optRealChannelMatrix_mulVec]
    simp only [h₁, h₂, ψ, s, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
      equivRealChannel_apply, mul_comm Complex.I _]
    rw [hexp_pos]
    simp
  · simp only [y, b, h₁, h₂, ψ, phasePrecompensate_apply, rxComplexSignal_apply, ↓reduceIte,
      mul_one, zero_mul, add_zero, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
        -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by ring]
    rw [hexp_neg]
    simp

/-! ### 2. Linear MMSE Detection and Global Tikhonov Optimality (Eq. 27) -/

/-- LMMSE regularized Gram matrix
$\mathbf{G}_{\mathrm{MMSE}} = (\mathbf{H}_t^{\mathrm{opt}})^T \mathbf{H}_t^{\mathrm{opt}} +
\sigma^2 \mathbf{I}_2 \in \mathbb{R}^{2 \times 2}$ from Eq. (27). -/
def lmmseGramMatrix {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) (σSq : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Hoptᵀ * Hopt + σSq • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem lmmseGramMatrix_def {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) (σSq : ℝ) :
    lmmseGramMatrix Hopt σSq = Hoptᵀ * Hopt + σSq • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold lmmseGramMatrix; rfl

/-- Linear MMSE symbol estimator
$\hat{\mathbf{s}}_{\mathrm{MMSE}} = \bigl((\mathbf{H}_t^{\mathrm{opt}})^T
\mathbf{H}_t^{\mathrm{opt}} + \sigma^2 \mathbf{I}_2\bigr)^{-1}
(\mathbf{H}_t^{\mathrm{opt}})^T \hat{\mathbf{z}}_t \in \mathbb{R}^2$ from Eq. (27). -/
noncomputable def lmmseEstimate {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) (σSq : ℝ)
    (zHat : Fin M → ℝ) : Fin 2 → ℝ :=
  (lmmseGramMatrix Hopt σSq)⁻¹ *ᵥ (Hoptᵀ *ᵥ zHat)

theorem lmmseEstimate_def {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) (σSq : ℝ)
    (zHat : Fin M → ℝ) :
    lmmseEstimate Hopt σSq zHat = (lmmseGramMatrix Hopt σSq)⁻¹ *ᵥ (Hoptᵀ *ᵥ zHat) := by
  unfold lmmseEstimate; rfl

/-- Tikhonov regularized least-squares objective
$J_{\mathrm{LMMSE}}(\mathbf{s}) = \|\mathbf{H}_{\mathrm{opt}} \mathbf{s} -
\hat{\mathbf{z}}_t\|_2^2 + \sigma^2 \|\mathbf{s}\|_2^2$ minimized by Eq. (27). -/
def tikhonovObjective {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) (σSq : ℝ)
    (zHat : Fin M → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  ∑ m : Fin M, ((Hopt *ᵥ s) m - zHat m) ^ 2 + σSq * ∑ k : Fin 2, (s k) ^ 2

theorem tikhonovObjective_def {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) (σSq : ℝ)
    (zHat : Fin M → ℝ) (s : Fin 2 → ℝ) :
    tikhonovObjective Hopt σSq zHat s =
      ∑ m : Fin M, ((Hopt *ᵥ s) m - zHat m) ^ 2 + σSq * ∑ k : Fin 2, (s k) ^ 2 := by
  unfold tikhonovObjective; rfl

theorem lmmseGramMatrix_isSymm {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) (σSq : ℝ) :
    (lmmseGramMatrix Hopt σSq).IsSymm := by
  rw [lmmseGramMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- **Unconditional positive definiteness of the LMMSE Gram matrix**: for ANY real channel
matrix $\mathbf{H}_{\mathrm{opt}} \in \mathbb{R}^{M \times 2}$ (even rank-deficient or zero) and
any $\sigma^2 > 0$, $(\mathbf{H}_{\mathrm{opt}})^T \mathbf{H}_{\mathrm{opt}} + \sigma^2
\mathbf{I}_2$ is strictly positive definite. -/
theorem lmmseGramMatrix_posDef {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) :
    (lmmseGramMatrix Hopt σSq).PosDef := by
  rw [lmmseGramMatrix_def]
  have hpsd : (Hoptᵀ * Hopt).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Hopt
  have hpd : (σSq • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hσ
  exact hpd.posSemidef_add hpsd

/-- `lmmseEstimate` satisfies the regularized normal equations
$\bigl((\mathbf{H}_t^{\mathrm{opt}})^T \mathbf{H}_t^{\mathrm{opt}} + \sigma^2 \mathbf{I}_2\bigr)
\hat{\mathbf{s}}_{\mathrm{MMSE}} = (\mathbf{H}_t^{\mathrm{opt}})^T \hat{\mathbf{z}}_t$. -/
theorem lmmseEstimate_satisfies_normalEq {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (zHat : Fin M → ℝ) :
    lmmseGramMatrix Hopt σSq *ᵥ lmmseEstimate Hopt σSq zHat = Hoptᵀ *ᵥ zHat := by
  have hu : IsUnit (lmmseGramMatrix Hopt σSq) := (lmmseGramMatrix_posDef Hopt hσ).isUnit
  have hdet : IsUnit (lmmseGramMatrix Hopt σSq).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [lmmseEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma tikhonovObjective_completion_of_squares {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ)
    (σSq : ℝ) (zHat : Fin M → ℝ) {s₀ : Fin 2 → ℝ}
    (hnorm : lmmseGramMatrix Hopt σSq *ᵥ s₀ = Hoptᵀ *ᵥ zHat) (s : Fin 2 → ℝ) :
    tikhonovObjective Hopt σSq zHat s =
      tikhonovObjective Hopt σSq zHat s₀ +
        (s - s₀) ⬝ᵥ (lmmseGramMatrix Hopt σSq *ᵥ (s - s₀)) := by
  set u : Fin 2 → ℝ := s - s₀
  have hs : s = s₀ + u := by
    ext k
    simp [u]
  have hcross : (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ s₀ - zHat) + σSq * (u ⬝ᵥ s₀) = 0 := by
    have h1 : (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ s₀ - zHat) = u ⬝ᵥ ((Hoptᵀ * Hopt) *ᵥ s₀ - Hoptᵀ *ᵥ zHat) := by
      calc (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ s₀ - zHat)
          = (Hopt *ᵥ s₀ - zHat) ⬝ᵥ (Hopt *ᵥ u) := dotProduct_comm _ _
        _ = ((Hopt *ᵥ s₀ - zHat) ᵥ* Hopt) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
        _ = (Hoptᵀ *ᵥ (Hopt *ᵥ s₀ - zHat)) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
        _ = u ⬝ᵥ (Hoptᵀ *ᵥ (Hopt *ᵥ s₀ - zHat)) := dotProduct_comm _ _
        _ = u ⬝ᵥ ((Hoptᵀ * Hopt) *ᵥ s₀ - Hoptᵀ *ᵥ zHat) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hlin : (Hoptᵀ * Hopt) *ᵥ s₀ - Hoptᵀ *ᵥ zHat + σSq • s₀ = 0 := by
      ext k
      have hk := congr_fun hnorm k
      simp only [lmmseGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    calc
      (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ s₀ - zHat) + σSq * (u ⬝ᵥ s₀)
          = u ⬝ᵥ ((Hoptᵀ * Hopt) *ᵥ s₀ - Hoptᵀ *ᵥ zHat + σSq • s₀) := by
            rw [h1, dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = u ⬝ᵥ 0 := by rw [hlin]
      _ = 0 := dotProduct_zero u
  have hquad : u ⬝ᵥ (lmmseGramMatrix Hopt σSq *ᵥ u) =
      (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ u) + σSq * (u ⬝ᵥ u) := by
    calc u ⬝ᵥ (lmmseGramMatrix Hopt σSq *ᵥ u)
        = u ⬝ᵥ (Hoptᵀ *ᵥ (Hopt *ᵥ u) + σSq • u) := by
          rw [lmmseGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            ← Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ (Hoptᵀ *ᵥ (Hopt *ᵥ u)) + σSq * (u ⬝ᵥ u) := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = (u ᵥ* Hoptᵀ) ⬝ᵥ (Hopt *ᵥ u) + σSq * (u ⬝ᵥ u) := by
          rw [Matrix.dotProduct_mulVec]
      _ = (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ u) + σSq * (u ⬝ᵥ u) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hobj_eq : ∀ x : Fin 2 → ℝ, tikhonovObjective Hopt σSq zHat x =
      (Hopt *ᵥ x - zHat) ⬝ᵥ (Hopt *ᵥ x - zHat) + σSq * (x ⬝ᵥ x) := by
    intro x
    simp only [tikhonovObjective_def, dotProduct, Pi.sub_apply, sq]
  rw [hobj_eq s, hobj_eq s₀, hs, Matrix.mulVec_add]
  have hsplit : Hopt *ᵥ s₀ + Hopt *ᵥ u - zHat = (Hopt *ᵥ s₀ - zHat) + Hopt *ᵥ u := by
    ext m
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (Hopt *ᵥ s₀ - zHat) (Hopt *ᵥ u),
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm s₀ u, hquad]
  linarith

/-- **Global optimality and strict uniqueness of the LMMSE detector (Eq. 27)**: for any
$\mathbf{H}_{\mathrm{opt}} \in \mathbb{R}^{M \times 2}$, $\sigma^2 > 0$, and observation
$\hat{\mathbf{z}}_t \in \mathbb{R}^M$, `lmmseEstimate` globally minimizes the Tikhonov
regularized least-squares objective, with equality if and only if $\mathbf{s} =
\hat{\mathbf{s}}_{\mathrm{MMSE}}$. -/
theorem lmmseEstimate_minimizes_tikhonov {M : ℕ} (Hopt : Matrix (Fin M) (Fin 2) ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (zHat : Fin M → ℝ) (s : Fin 2 → ℝ) :
    tikhonovObjective Hopt σSq zHat (lmmseEstimate Hopt σSq zHat) ≤
        tikhonovObjective Hopt σSq zHat s ∧
      (tikhonovObjective Hopt σSq zHat s =
          tikhonovObjective Hopt σSq zHat (lmmseEstimate Hopt σSq zHat) ↔
        s = lmmseEstimate Hopt σSq zHat) := by
  have hpd := lmmseGramMatrix_posDef Hopt hσ
  have hnorm := lmmseEstimate_satisfies_normalEq Hopt hσ zHat
  rw [tikhonovObjective_completion_of_squares Hopt σSq zHat hnorm s]
  have hnn : 0 ≤ (s - lmmseEstimate Hopt σSq zHat) ⬝ᵥ
      (lmmseGramMatrix Hopt σSq *ᵥ (s - lmmseEstimate Hopt σSq zHat)) := by
    simpa only [star_trivial] using
      hpd.posSemidef.dotProduct_mulVec_nonneg (s - lmmseEstimate Hopt σSq zHat)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hpos : 0 < (s - lmmseEstimate Hopt σSq zHat) ⬝ᵥ
        (lmmseGramMatrix Hopt σSq *ᵥ (s - lmmseEstimate Hopt σSq zHat)) := by
      simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl
    simp

/-! ### 3. PAM Hard-Decision Demapping and Voronoi Recovery (Eq. 28) -/

/-- Nearest-constellation PAM hard-decision demapping
$\bar{s}_{k,t} = \mathcal{Q}(\hat{s}_{k,t}) = \arg\min_{c \in \mathcal{C}} |\hat{s}_{k,t} - c|$
from Eq. (28). -/
noncomputable def pamHardDecision (C : Finset ℝ) (hC : C.Nonempty) (sHat : ℝ) : ℝ :=
  (Finset.exists_min_image C (fun c => |sHat - c|) hC).choose

theorem pamHardDecision_def (C : Finset ℝ) (hC : C.Nonempty) (sHat : ℝ) :
    pamHardDecision C hC sHat = (Finset.exists_min_image C (fun c => |sHat - c|) hC).choose := by
  unfold pamHardDecision; rfl

theorem pamHardDecision_mem (C : Finset ℝ) (hC : C.Nonempty) (sHat : ℝ) :
    pamHardDecision C hC sHat ∈ C :=
  (Finset.exists_min_image C (fun c => |sHat - c|) hC).choose_spec.1

theorem pamHardDecision_le_dist (C : Finset ℝ) (hC : C.Nonempty) (sHat : ℝ) {c : ℝ}
    (hc : c ∈ C) :
    |sHat - pamHardDecision C hC sHat| ≤ |sHat - c| :=
  (Finset.exists_min_image C (fun c => |sHat - c|) hC).choose_spec.2 c hc

/-- **Exact Voronoi-cell symbol recovery**: if $c_0 \in \mathcal{C}$ is a constellation point and
the soft LMMSE estimate $\hat{s}$ lies strictly within half the minimum inter-symbol distance
of $c_0$ (i.e. $2|\hat{s} - c_0| < |c - c_0|$ for all $c \in \mathcal{C} \setminus \{c_0\}$),
then $\mathcal{Q}(\hat{s}) = c_0$. -/
theorem pamHardDecision_eq_of_lt_half_minDist (C : Finset ℝ) (hC : C.Nonempty) (sHat c₀ : ℝ)
    (hc₀ : c₀ ∈ C) (hvor : ∀ c ∈ C, c ≠ c₀ → 2 * |sHat - c₀| < |c - c₀|) :
    pamHardDecision C hC sHat = c₀ := by
  by_contra hne
  have hmem := pamHardDecision_mem C hC sHat
  have hmin := pamHardDecision_le_dist C hC sHat hc₀
  have hsep := hvor (pamHardDecision C hC sHat) hmem hne
  have htri : |pamHardDecision C hC sHat - c₀| ≤
      |sHat - pamHardDecision C hC sHat| + |sHat - c₀| := by
    have hsub : pamHardDecision C hC sHat - c₀ =
        (sHat - c₀) - (sHat - pamHardDecision C hC sHat) := by ring
    rw [hsub]
    exact (abs_sub _ _).trans_eq (add_comm _ _)
  linarith

/-- Symmetric $L$-PAM constellation $\{ (2i + 1 - L) d : 0 \le i < L \}$ with half-spacing $d$
(so adjacent symbols are separated by $2d$). -/
noncomputable def symmetricPamConstellation (L : ℕ) (d : ℝ) : Finset ℝ :=
  (Finset.range L).image fun i : ℕ => ((2 * (i : ℝ) + 1 - (L : ℝ)) * d)

theorem symmetricPamConstellation_def (L : ℕ) (d : ℝ) :
    symmetricPamConstellation L d =
      (Finset.range L).image fun i : ℕ => ((2 * (i : ℝ) + 1 - (L : ℝ)) * d) := by
  unfold symmetricPamConstellation; rfl

theorem symmetricPamConstellation_nonempty {L : ℕ} (hL : 0 < L) (d : ℝ) :
    (symmetricPamConstellation L d).Nonempty := by
  rw [symmetricPamConstellation_def]
  exact Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr hL.ne')

theorem symmetricPamConstellation_neg_mem {L : ℕ} {d c : ℝ}
    (hc : c ∈ symmetricPamConstellation L d) :
    -c ∈ symmetricPamConstellation L d := by
  rw [symmetricPamConstellation_def, Finset.mem_image] at hc ⊢
  rcases hc with ⟨i, hi, rfl⟩
  have hilt : i < L := Finset.mem_range.mp hi
  refine ⟨L - 1 - i, Finset.mem_range.mpr (by omega), ?_⟩
  have hcast : ((L - 1 - i : ℕ) : ℝ) = (L : ℝ) - 1 - (i : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  ring

theorem symmetricPamConstellation_minDist {L : ℕ} {d : ℝ} (hd : 0 < d) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ symmetricPamConstellation L d) (hc₂ : c₂ ∈ symmetricPamConstellation L d)
    (hne : c₁ ≠ c₂) :
    2 * d ≤ |c₁ - c₂| := by
  rw [symmetricPamConstellation_def, Finset.mem_image] at hc₁ hc₂
  rcases hc₁ with ⟨i, _, rfl⟩
  rcases hc₂ with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h => hne (by rw [h])
  have hdiff : ((2 * (i : ℝ) + 1 - (L : ℝ)) * d) - ((2 * (j : ℝ) + 1 - (L : ℝ)) * d) =
      2 * d * ((i : ℤ) - (j : ℤ) : ℝ) := by
    push_cast
    ring
  have hzd : (1 : ℝ) ≤ |((i : ℤ) - (j : ℤ) : ℝ)| := by
    have hzne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
    have hzabs : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs hzne
    exact_mod_cast hzabs
  rw [hdiff, abs_mul, abs_of_pos (by linarith)]
  nlinarith

/-! ### 4. Algorithm 1 Outer Loop and Lyapunov Monotone Convergence (Sec. IV-B) -/

/-- Relative total-power change $\Delta = |P_{\mathrm{total}}^{(n+1)} - P_{\mathrm{total}}^{(n)}| /
P_{\mathrm{total}}^{(n)}$ from Step 1(c)(i) of Algorithm 1. -/
noncomputable def relativePowerChange (pPrev pCurr : ℝ) : ℝ :=
  |pCurr - pPrev| / pPrev

theorem relativePowerChange_def (pPrev pCurr : ℝ) :
    relativePowerChange pPrev pCurr = |pCurr - pPrev| / pPrev := by
  unfold relativePowerChange; rfl

theorem relativePowerChange_nonneg {pPrev : ℝ} (hp : 0 ≤ pPrev) (pCurr : ℝ) :
    0 ≤ relativePowerChange pPrev pCurr :=
  div_nonneg (abs_nonneg _) hp

/-- One outer iteration of Algorithm 1: given current gains $(G_{1,1}, G_{1,2}, G_{2,2})$,
an inner-layer phase-alignment update `phaseGainUpdate` producing updated gains
$(G'_{1,1}, G'_{1,2}, G'_{2,2})$, and a middle-layer power allocation update `powerUpdate`,
returns the updated gains and power triple $(P'_{1,1}, P'_{1,2}, P'_{2,2})$. -/
def outerLoopStep
    (phaseGainUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (powerUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (state : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let G' := phaseGainUpdate state.1
  (G', powerUpdate G')

theorem outerLoopStep_def
    (phaseGainUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (powerUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (state : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    outerLoopStep phaseGainUpdate powerUpdate state =
      let G' := phaseGainUpdate state.1
      (G', powerUpdate G') := by
  unfold outerLoopStep; rfl

/-- Sequence of outer-loop iterates generated by Algorithm 1 from initial gains `G₀` and
initial power allocation `P₀`. -/
def outerLoopIter
    (phaseGainUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (powerUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (G₀ P₀ : ℝ × ℝ × ℝ) : ℕ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)
  | 0 => (G₀, P₀)
  | n + 1 =>
      outerLoopStep phaseGainUpdate powerUpdate (outerLoopIter phaseGainUpdate powerUpdate G₀ P₀ n)

@[simp]
theorem outerLoopIter_zero
    (phaseGainUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (powerUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (G₀ P₀ : ℝ × ℝ × ℝ) :
    outerLoopIter phaseGainUpdate powerUpdate G₀ P₀ 0 = (G₀, P₀) :=
  outerLoopIter.eq_1 phaseGainUpdate powerUpdate G₀ P₀

@[simp]
theorem outerLoopIter_succ
    (phaseGainUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (powerUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (G₀ P₀ : ℝ × ℝ × ℝ) (n : ℕ) :
    outerLoopIter phaseGainUpdate powerUpdate G₀ P₀ (n + 1) =
      outerLoopStep phaseGainUpdate powerUpdate
        (outerLoopIter phaseGainUpdate powerUpdate G₀ P₀ n) :=
  outerLoopIter.eq_2 phaseGainUpdate powerUpdate G₀ P₀ n

/-- Stopping condition of Algorithm 1 at iteration $n \ge 1$: either $\Delta_n < \delta$ or
$n \ge N_{\max}$. -/
def outerLoopHalts (pSeq : ℕ → ℝ) (δ : ℝ) (nMax n : ℕ) : Prop :=
  1 ≤ n ∧ (relativePowerChange (pSeq (n - 1)) (pSeq n) < δ ∨ nMax ≤ n)

theorem outerLoopHalts_iff (pSeq : ℕ → ℝ) (δ : ℝ) (nMax n : ℕ) :
    outerLoopHalts pSeq δ nMax n ↔
      1 ≤ n ∧ (relativePowerChange (pSeq (n - 1)) (pSeq n) < δ ∨ nMax ≤ n) :=
  Iff.rfl

/-- **Finite termination of Algorithm 1**: for any $N_{\max} \ge 1$, the outer repeat-until loop
is guaranteed to terminate within at most $N_{\max}$ iterations. -/
theorem outerLoopHalts_of_maxIter (pSeq : ℕ → ℝ) (δ : ℝ) {nMax : ℕ} (hnMax : 1 ≤ nMax) :
    ∃ n ≤ nMax, outerLoopHalts pSeq δ nMax n :=
  ⟨nMax, le_rfl, hnMax, Or.inr le_rfl⟩

/-- **Monotone decrease of optimal Hybrid NOMA total power in effective channel gains**:
when $R \ge 0$, $\sigma^2 > 0$, and $0 < G_{k,t} \le G'_{k,t}$ for $(k,t) \in
\{(1,1),(1,2),(2,2)\}$, the optimal clamped Hybrid NOMA total power satisfies
$P_{\mathrm{total}}^*(G'_{1,1}, G'_{1,2}, G'_{2,2}) \le
P_{\mathrm{total}}^*(G_{1,1}, G_{1,2}, G_{2,2})$. -/
theorem optHybridTotalPower_antitone_gains {Rtarget σSq G₁₁ G₁₂ G₂₂ G₁₁' G₁₂' G₂₂' : ℝ}
    (hR : 0 ≤ Rtarget) (hσ : 0 < σSq)
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂)
    (hle₁₁ : G₁₁ ≤ G₁₁') (hle₁₂ : G₁₂ ≤ G₁₂') (hle₂₂ : G₂₂ ≤ G₂₂') :
    optHybridTotalPower Rtarget G₁₁' G₁₂' G₂₂' σSq ≤
      optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq := by
  have hG₁₁' : 0 < G₁₁' := hG₁₁.trans_le hle₁₁
  have hG₁₂' : 0 < G₁₂' := hG₁₂.trans_le hle₁₂
  have hG₂₂' : 0 < G₂₂' := hG₂₂.trans_le hle₂₂
  set P₁₁ := optP11Clamped Rtarget G₁₁ G₁₂ σSq
  set P₁₂ := optP12Clamped Rtarget G₁₁ G₁₂ σSq
  set P₂₂ := optP22 Rtarget G₂₂ σSq
  set P₂₂' := optP22 Rtarget G₂₂' σSq
  have hP₁₁ : 0 ≤ P₁₁ := optP11Clamped_nonneg Rtarget hR hG₁₁ hG₁₂ hσ
  have hP₁₂ : 0 ≤ P₁₂ := optP12Clamped_nonneg Rtarget hR hG₁₁ hG₁₂ hσ
  have hP₂₂' : 0 ≤ P₂₂' := optP22_nonneg hR hG₂₂' hσ
  have hr1_old : Rtarget ≤ totalRateU1 P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq :=
    (totalRateU1_optClamped Rtarget hG₁₁ hG₁₂ hG₂₂ hσ).ge
  have hr1_new : Rtarget ≤ totalRateU1 P₁₁ P₁₂ P₂₂' G₁₁' G₁₂' G₂₂' σSq := by
    refine hr1_old.trans ?_
    rw [totalRateU1_def, totalRateU1_def, rateU1Slot1_def, rateU1Slot1_def,
      rateU1Slot2_at_optP22 Rtarget P₁₂ G₁₂ hG₂₂.ne',
      rateU1Slot2_at_optP22 Rtarget P₁₂ G₁₂' hG₂₂'.ne']
    have h1_pos : 0 < 1 + P₁₁ * G₁₁ / σSq := by positivity
    have hI_pos : 0 < interferenceTerm Rtarget σSq := interferenceTerm_pos Rtarget hσ
    have h2_pos : 0 < 1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq := by positivity
    have hr11 : Real.logb 2 (1 + P₁₁ * G₁₁ / σSq) ≤ Real.logb 2 (1 + P₁₁ * G₁₁' / σSq) := by
      refine Real.logb_le_logb_of_le one_lt_two h1_pos ?_
      have hmul : P₁₁ * G₁₁ ≤ P₁₁ * G₁₁' := mul_le_mul_of_nonneg_left hle₁₁ hP₁₁
      have hdiv : P₁₁ * G₁₁ / σSq ≤ P₁₁ * G₁₁' / σSq := div_le_div_of_nonneg_right hmul hσ.le
      linarith
    have hr12 : Real.logb 2 (1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq) ≤
        Real.logb 2 (1 + P₁₂ * G₁₂' / interferenceTerm Rtarget σSq) := by
      refine Real.logb_le_logb_of_le one_lt_two h2_pos ?_
      have hmul : P₁₂ * G₁₂ ≤ P₁₂ * G₁₂' := mul_le_mul_of_nonneg_left hle₁₂ hP₁₂
      have hdiv : P₁₂ * G₁₂ / interferenceTerm Rtarget σSq ≤
          P₁₂ * G₁₂' / interferenceTerm Rtarget σSq :=
        div_le_div_of_nonneg_right hmul hI_pos.le
      linarith
    linarith
  have hr2_new : Rtarget ≤ totalRateU2 P₂₂' G₂₂' σSq :=
    (totalRateU2_optP22 Rtarget hG₂₂' hσ).ge
  have hopt := (optClamped_global_optimal hR hG₁₁' hG₁₂' hG₂₂' hσ hP₁₁ hP₁₂ hP₂₂'
    hr1_new hr2_new).1
  rw [optHybridTotalPower_def, hybridTotalPower_def] at hopt
  have hP₂₂_le : P₂₂' ≤ P₂₂ := by
    rw [show P₂₂' = optP22 Rtarget G₂₂' σSq from rfl,
      show P₂₂ = optP22 Rtarget G₂₂ σSq from rfl, optP22_def, optP22_def]
    have hnum_nn : 0 ≤ σSq * ((2 : ℝ) ^ Rtarget - 1) :=
      mul_nonneg hσ.le (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR))
    exact div_le_div_of_nonneg_left hnum_nn hG₂₂ hle₂₂
  rw [optHybridTotalPower_def, optHybridTotalPower_def, hybridTotalPower_def, hybridTotalPower_def]
  rw [hybridTotalPower_def] at hopt
  exact hopt.trans (by linarith)

theorem optHybridTotalPower_nonneg {Rtarget σSq G₁₁ G₁₂ G₂₂ : ℝ}
    (hR : 0 ≤ Rtarget) (hσ : 0 < σSq) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) :
    0 ≤ optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq := by
  rw [optHybridTotalPower_def, hybridTotalPower_def]
  have h1 := optP11Clamped_nonneg Rtarget hR hG₁₁ hG₁₂ hσ
  have h2 := optP12Clamped_nonneg Rtarget hR hG₁₁ hG₁₂ hσ
  have h3 := optP22_nonneg hR hG₂₂ hσ
  linarith

/-- **Global Lyapunov Convergence of Algorithm 1 (Section IV-B)**: along any alternating
optimization sequence whose inner-layer phase updates yield positive, monotonically
non-decreasing effective channel gains $0 < G_{k,t}^{(n)} \le G_{k,t}^{(n+1)}$ for $(k,t) \in
\{(1,1), (1,2), (2,2)\}$, the middle-layer optimal total transmit power sequence
$P_{\mathrm{total}}^{(n)} = P_{\mathrm{total}}^*(G_{1,1}^{(n)}, G_{1,2}^{(n)}, G_{2,2}^{(n)})$
is monotonically non-increasing (`Antitone`), bounded below by $0$, and converges to its
infimum $\inf_{n \ge 0} P_{\mathrm{total}}^{(n)} \ge 0$. -/
theorem alternatingOpt_power_converges {Rtarget σSq : ℝ} (hR : 0 ≤ Rtarget) (hσ : 0 < σSq)
    (G₁₁ G₁₂ G₂₂ : ℕ → ℝ)
    (hpos₁₁ : ∀ n, 0 < G₁₁ n) (hpos₁₂ : ∀ n, 0 < G₁₂ n) (hpos₂₂ : ∀ n, 0 < G₂₂ n)
    (hmono₁₁ : Monotone G₁₁) (hmono₁₂ : Monotone G₁₂) (hmono₂₂ : Monotone G₂₂) :
    let pSeq : ℕ → ℝ := fun n => optHybridTotalPower Rtarget (G₁₁ n) (G₁₂ n) (G₂₂ n) σSq
    Antitone pSeq ∧
      0 ≤ (⨅ n : ℕ, pSeq n) ∧
      Filter.Tendsto pSeq Filter.atTop (𝓝 (⨅ n : ℕ, pSeq n)) := by
  intro pSeq
  have hanti : Antitone pSeq := by
    refine antitone_nat_of_succ_le fun n => ?_
    exact optHybridTotalPower_antitone_gains hR hσ (hpos₁₁ n) (hpos₁₂ n) (hpos₂₂ n)
      (hmono₁₁ (Nat.le_succ n)) (hmono₁₂ (Nat.le_succ n)) (hmono₂₂ (Nat.le_succ n))
  have hbdd : BddBelow (Set.range pSeq) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact optHybridTotalPower_nonneg hR hσ (hpos₁₁ n) (hpos₁₂ n) (hpos₂₂ n)
  refine ⟨hanti, ?_, tendsto_atTop_ciInf hanti hbdd⟩
  exact le_ciInf fun n => optHybridTotalPower_nonneg hR hσ (hpos₁₁ n) (hpos₁₂ n) (hpos₂₂ n)

/-- Concrete middle-layer KKT power allocation update map $(G_{1,1}, G_{1,2}, G_{2,2}) \mapsto
(P_{1,1}^*, P_{1,2}^*, P_{2,2}^*)$ for Algorithm 1. -/
noncomputable def concretePowerUpdate (Rtarget σSq : ℝ) (G : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (optP11Clamped Rtarget G.1 G.2.1 σSq,
   optP12Clamped Rtarget G.1 G.2.1 σSq,
   optP22 Rtarget G.2.2 σSq)

theorem concretePowerUpdate_def (Rtarget σSq : ℝ) (G : ℝ × ℝ × ℝ) :
    concretePowerUpdate Rtarget σSq G =
      (optP11Clamped Rtarget G.1 G.2.1 σSq,
       optP12Clamped Rtarget G.1 G.2.1 σSq,
       optP22 Rtarget G.2.2 σSq) := by
  unfold concretePowerUpdate; rfl

theorem concretePowerUpdate_sum (Rtarget σSq : ℝ) (G : ℝ × ℝ × ℝ) :
    let P := concretePowerUpdate Rtarget σSq G
    hybridTotalPower P.1 P.2.1 P.2.2 =
      optHybridTotalPower Rtarget G.1 G.2.1 G.2.2 σSq := by
  rw [concretePowerUpdate_def, optHybridTotalPower_def]

/-- Concrete instantiation of `outerLoopIter` and `alternatingOpt_power_converges` using the
closed-form clamped KKT power update `concretePowerUpdate`: whenever the inner-layer phase
alignment map `phaseGainUpdate` produces positive, non-decreasing effective channel gains, the
generated power iterates decrease monotonically and converge to their infimum. -/
theorem concreteOuterLoopIter_power_converges {Rtarget σSq : ℝ} (hR : 0 ≤ Rtarget) (hσ : 0 < σSq)
    (phaseGainUpdate : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (G₀ : ℝ × ℝ × ℝ)
    (hpos : ∀ n,
      let G := (outerLoopIter phaseGainUpdate (concretePowerUpdate Rtarget σSq) G₀
        (concretePowerUpdate Rtarget σSq G₀) n).1
      0 < G.1 ∧ 0 < G.2.1 ∧ 0 < G.2.2)
    (hstep : ∀ G : ℝ × ℝ × ℝ, 0 < G.1 → 0 < G.2.1 → 0 < G.2.2 →
      G.1 ≤ (phaseGainUpdate G).1 ∧
      G.2.1 ≤ (phaseGainUpdate G).2.1 ∧
      G.2.2 ≤ (phaseGainUpdate G).2.2) :
    let iter := outerLoopIter phaseGainUpdate (concretePowerUpdate Rtarget σSq) G₀
      (concretePowerUpdate Rtarget σSq G₀)
    let pSeq : ℕ → ℝ := fun n => hybridTotalPower (iter n).2.1 (iter n).2.2.1 (iter n).2.2.2
    Antitone pSeq ∧
      0 ≤ (⨅ n : ℕ, pSeq n) ∧
      Filter.Tendsto pSeq Filter.atTop (𝓝 (⨅ n : ℕ, pSeq n)) := by
  intro iter pSeq
  have hp_eq : ∀ n, (iter n).2 = concretePowerUpdate Rtarget σSq (iter n).1 := by
    intro n
    cases n with
    | zero => rfl
    | succ n => rfl
  have hpSeq_eq : pSeq = fun n =>
      optHybridTotalPower Rtarget (iter n).1.1 (iter n).1.2.1 (iter n).1.2.2 σSq := by
    funext n
    change hybridTotalPower (iter n).2.1 (iter n).2.2.1 (iter n).2.2.2 = _
    rw [hp_eq n]
    exact concretePowerUpdate_sum Rtarget σSq (iter n).1
  rw [hpSeq_eq]
  have hmono₁₁ : Monotone (fun n => (iter n).1.1) :=
    monotone_nat_of_le_succ fun n =>
      (hstep (iter n).1 (hpos n).1 (hpos n).2.1 (hpos n).2.2).1
  have hmono₁₂ : Monotone (fun n => (iter n).1.2.1) :=
    monotone_nat_of_le_succ fun n =>
      (hstep (iter n).1 (hpos n).1 (hpos n).2.1 (hpos n).2.2).2.1
  have hmono₂₂ : Monotone (fun n => (iter n).1.2.2) :=
    monotone_nat_of_le_succ fun n =>
      (hstep (iter n).1 (hpos n).1 (hpos n).2.1 (hpos n).2.2).2.2
  exact alternatingOpt_power_converges hR hσ
    (fun n => (iter n).1.1) (fun n => (iter n).1.2.1) (fun n => (iter n).1.2.2)
    (fun n => (hpos n).1) (fun n => (hpos n).2.1) (fun n => (hpos n).2.2)
    hmono₁₁ hmono₁₂ hmono₂₂

section LMMSEStability

open scoped Matrix.Norms.L2Operator

/-- **Outer-layer LMMSE operator norm stability bound (Section IV-B)**: for any phase vector
$\boldsymbol{\psi}$ with effective channel gains $G_{1,1} = \|\mathbf{h}_{1,t}^{\mathrm{opt}}\|^2$
and $G_{2,2} = \|\mathbf{h}_{2,t}^{\mathrm{opt}}\|^2$, the LMMSE linear filter matrix
$\mathbf{W}_{\mathrm{MMSE}} = \bigl((\mathbf{H}_t^{\mathrm{opt}})^T \mathbf{H}_t^{\mathrm{opt}} +
\sigma^2 \mathbf{I}_2\bigr)^{-1} (\mathbf{H}_t^{\mathrm{opt}})^T$ has Euclidean operator norm
bounded by $\|\mathbf{W}_{\mathrm{MMSE}}\| \le \frac{\sqrt{G_{1,1} + G_{2,2}}}{\sigma^2}$,
ensuring bounded symbol estimation sensitivity once the inner and middle layers converge. -/
theorem lmmseFilter_l2_opNorm_le {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) :
    let Hopt : Matrix (Fin M) (Fin 2) ℝ := optRealChannelMatrix h₁ h₂ ψ
    ‖(lmmseGramMatrix Hopt σSq)⁻¹ * Hoptᵀ‖ ≤
      Real.sqrt (effectiveChannelGain h₁ (ψ 0) + effectiveChannelGain h₂ (ψ 1)) / σSq := by
  intro Hopt
  have hG_symm : (lmmseGramMatrix Hopt σSq).IsSymm := lmmseGramMatrix_isSymm Hopt σSq
  have hG_pd : (lmmseGramMatrix Hopt σSq).PosDef := lmmseGramMatrix_posDef Hopt hσ
  have hG_herm : (lmmseGramMatrix Hopt σSq).IsHermitian := hG_symm
  have hinv_herm : (lmmseGramMatrix Hopt σSq)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hG_herm.eq]
  have hinv_pd : (lmmseGramMatrix Hopt σSq)⁻¹.PosDef := hG_pd.inv
  have hinv_norm : ‖(lmmseGramMatrix Hopt σSq)⁻¹‖ ≤ σSq⁻¹ := by
    rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hinv_herm,
      pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hσ.le)]
    intro i
    have heig_pos : 0 < hinv_herm.eigenvalues i :=
      (Matrix.IsHermitian.posDef_iff_eigenvalues_pos hinv_herm).mp hinv_pd i
    rw [Real.norm_of_nonneg heig_pos.le]
    set v : EuclideanSpace ℝ (Fin 2) := hinv_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hinv_herm.eigenvectorBasis.orthonormal.1 i
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      rw [← hsq, hv_norm, one_pow]
    set u : Fin 2 → ℝ := (lmmseGramMatrix Hopt σSq)⁻¹ *ᵥ v.ofLp
    have hu_eq : u = hinv_herm.eigenvalues i • v.ofLp :=
      hinv_herm.mulVec_eigenvectorBasis i
    have hGu : lmmseGramMatrix Hopt σSq *ᵥ u = v.ofLp := by
      have hdet : IsUnit (lmmseGramMatrix Hopt σSq).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
      rw [show u = (lmmseGramMatrix Hopt σSq)⁻¹ *ᵥ v.ofLp from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hquad_u : u ⬝ᵥ (lmmseGramMatrix Hopt σSq *ᵥ u) = hinv_herm.eigenvalues i := by
      rw [hGu, hu_eq, smul_dotProduct, smul_eq_mul, hv_dot, mul_one]
    have hquad_ge : σSq * (hinv_herm.eigenvalues i) ^ 2 ≤
        u ⬝ᵥ (lmmseGramMatrix Hopt σSq *ᵥ u) := by
      have hvec : u ⬝ᵥ (lmmseGramMatrix Hopt σSq *ᵥ u) =
          (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ u) + σSq * (u ⬝ᵥ u) := by
        calc u ⬝ᵥ (lmmseGramMatrix Hopt σSq *ᵥ u)
            = u ⬝ᵥ (Hoptᵀ *ᵥ (Hopt *ᵥ u) + σSq • u) := by
              rw [lmmseGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                ← Matrix.mulVec_mulVec]
          _ = u ⬝ᵥ (Hoptᵀ *ᵥ (Hopt *ᵥ u)) + σSq * (u ⬝ᵥ u) := by
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          _ = (u ᵥ* Hoptᵀ) ⬝ᵥ (Hopt *ᵥ u) + σSq * (u ⬝ᵥ u) := by
              rw [Matrix.dotProduct_mulVec]
          _ = (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ u) + σSq * (u ⬝ᵥ u) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      have hdot_nn : 0 ≤ (Hopt *ᵥ u) ⬝ᵥ (Hopt *ᵥ u) :=
        Finset.sum_nonneg fun m _ => mul_self_nonneg _
      have hu_dot : u ⬝ᵥ u = (hinv_herm.eigenvalues i) ^ 2 := by
        rw [hu_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv_dot]
        ring
      rw [hu_dot] at hvec
      linarith
    have hsq_le : σSq * (hinv_herm.eigenvalues i) ^ 2 ≤ hinv_herm.eigenvalues i := by linarith
    have hmul_le : σSq * hinv_herm.eigenvalues i ≤ 1 := by
      have hmul : σSq * hinv_herm.eigenvalues i * hinv_herm.eigenvalues i ≤
          1 * hinv_herm.eigenvalues i := by linarith
      exact le_of_mul_le_mul_right hmul heig_pos
    rw [inv_eq_one_div σSq, le_div_iff₀ hσ]
    linarith
  have hH_norm : ‖Hoptᵀ‖ ≤
      Real.sqrt (effectiveChannelGain h₁ (ψ 0) + effectiveChannelGain h₂ (ψ 1)) := by
    have hT : ‖Hoptᵀ‖ = ‖Hopt‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose Hopt
    rw [hT, Matrix.l2_opNorm_def]
    set Gsum := effectiveChannelGain h₁ (ψ 0) + effectiveChannelGain h₂ (ψ 1)
    have hGsum_nn : 0 ≤ Gsum :=
      add_nonneg (effectiveChannelGain_nonneg _ _) (effectiveChannelGain_nonneg _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Gsum) fun x => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg Gsum) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt hGsum_nn, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hcs : ∀ m : Fin M, ((Hopt *ᵥ x.ofLp) m) ^ 2 ≤
        ((equivRealChannel h₁ (ψ 0) m) ^ 2 + (equivRealChannel h₂ (ψ 1) m) ^ 2) *
          ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := by
      intro m
      rw [optRealChannelMatrix_mulVec]
      nlinarith [sq_nonneg (equivRealChannel h₁ (ψ 0) m * x.ofLp 1 -
        equivRealChannel h₂ (ψ 1) m * x.ofLp 0)]
    have hlhs : ∑ m : Fin M,
        (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Hopt x).ofLp m) ^ 2 =
        ∑ m : Fin M, ((Hopt *ᵥ x.ofLp) m) ^ 2 := by
      rfl
    rw [hlhs]
    calc ∑ m : Fin M, ((Hopt *ᵥ x.ofLp) m) ^ 2
        ≤ ∑ m : Fin M, (((equivRealChannel h₁ (ψ 0) m) ^ 2 +
            (equivRealChannel h₂ (ψ 1) m) ^ 2) * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)) :=
          Finset.sum_le_sum fun m _ => hcs m
      _ = (∑ m : Fin M, ((equivRealChannel h₁ (ψ 0) m) ^ 2 +
            (equivRealChannel h₂ (ψ 1) m) ^ 2)) * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := by
          rw [Finset.sum_mul]
      _ = Gsum * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := by
          rw [Finset.sum_add_distrib]
          simp only [Gsum, effectiveChannelGain_def, equivRealChannel_apply]
  calc ‖(lmmseGramMatrix Hopt σSq)⁻¹ * Hoptᵀ‖
      ≤ ‖(lmmseGramMatrix Hopt σSq)⁻¹‖ * ‖Hoptᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ σSq⁻¹ * Real.sqrt (effectiveChannelGain h₁ (ψ 0) + effectiveChannelGain h₂ (ψ 1)) :=
        mul_le_mul hinv_norm hH_norm (norm_nonneg _) (inv_nonneg.mpr hσ.le)
    _ = Real.sqrt (effectiveChannelGain h₁ (ψ 0) + effectiveChannelGain h₂ (ψ 1)) / σSq := by
        rw [inv_mul_eq_div]

end LMMSEStability

/-! ### 5. Computational Complexity Analysis (Section IV-A) -/

/-- Exact arithmetic operation count per inner-layer EM-GS + phase-gradient iteration for a
two-user $M$-element atomic array: $4M$ real-equivalent operations for E/M-step matrix--vector
products plus $4M$ operations for phase gradient evaluation ($8M$ total). -/
def innerLayerStepOps (M : ℕ) : ℕ :=
  8 * M

theorem innerLayerStepOps_def (M : ℕ) : innerLayerStepOps M = 8 * M := by
  unfold innerLayerStepOps; rfl

/-- Cumulative inner-layer arithmetic operation count across $I_{\mathrm{in}}$ inner iterations.
-/
def innerLayerOps (I_in M : ℕ) : ℕ :=
  I_in * innerLayerStepOps M

theorem innerLayerOps_def (I_in M : ℕ) : innerLayerOps I_in M = I_in * innerLayerStepOps M := by
  unfold innerLayerOps; rfl

/-- Middle-layer closed-form KKT power allocation arithmetic operation count (scalar elementary
operations independent of the array size $M$, Eq. (20) and Eq. (24)). -/
def middleLayerOps : ℕ :=
  16

theorem middleLayerOps_def : middleLayerOps = 16 := by
  unfold middleLayerOps; rfl

/-- Exact scalar multiplication count $M \cdot M = M^2$ for the $1 \times M$ by $M \times M$
online detection matrix--vector product in Section IV-A. -/
def outerDetectionMults (M : ℕ) : ℕ :=
  M ^ 2

theorem outerDetectionMults_def (M : ℕ) : outerDetectionMults M = M ^ 2 := by
  unfold outerDetectionMults; rfl

/-- Exact scalar addition count $M \cdot (M - 1)$ for the $M$ length-$M$ dot products in
Section IV-A. -/
def outerDetectionAdds (M : ℕ) : ℕ :=
  M * (M - 1)

theorem outerDetectionAdds_def (M : ℕ) : outerDetectionAdds M = M * (M - 1) := by
  unfold outerDetectionAdds; rfl

/-- Total scalar arithmetic operations for online detection: $M^2 + M(M - 1) = 2M^2 - M$ for
$M \ge 1$. -/
def outerDetectionOps (M : ℕ) : ℕ :=
  outerDetectionMults M + outerDetectionAdds M

theorem outerDetectionOps_def (M : ℕ) :
    outerDetectionOps M = outerDetectionMults M + outerDetectionAdds M := by
  unfold outerDetectionOps; rfl

theorem outerDetectionOps_eq {M : ℕ} (hM : 1 ≤ M) :
    outerDetectionOps M = 2 * M ^ 2 - M := by
  rw [outerDetectionOps_def, outerDetectionMults_def, outerDetectionAdds_def]
  have hle : M ≤ 2 * M ^ 2 := by nlinarith
  zify [hM, hle]
  ring

/-- Total worst-case optimization operation count across $I_{\mathrm{loop}}$ outer alternating
iterations of inner-layer ($I_{\mathrm{in}}$ iterations) and middle-layer updates. -/
def totalOptimizationOps (I_loop I_in M : ℕ) : ℕ :=
  I_loop * (innerLayerOps I_in M + middleLayerOps)

theorem totalOptimizationOps_def (I_loop I_in M : ℕ) :
    totalOptimizationOps I_loop I_in M = I_loop * (innerLayerOps I_in M + middleLayerOps) := by
  unfold totalOptimizationOps; rfl

/-- **Inner-layer per-iteration complexity $\mathcal{O}(M)$** as $M \to \infty$. -/
theorem innerLayerStepOps_isBigO :
    (fun M : ℕ => (innerLayerStepOps M : ℝ)) =O[atTop] (fun M : ℕ => (M : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 (Eventually.of_forall fun M => ?_)
  rw [innerLayerStepOps_def, Nat.cast_mul, Nat.cast_ofNat, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Nat.cast_nonneg M)]

/-- **Cumulative inner-layer complexity $\mathcal{O}(I_{\mathrm{in}} \cdot M)$** for fixed
$I_{\mathrm{in}}$ as $M \to \infty$. -/
theorem innerLayerOps_isBigO_fixed_iter (I_in : ℕ) :
    (fun M : ℕ => (innerLayerOps I_in M : ℝ)) =O[atTop] (fun M : ℕ => (M : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (8 * (I_in : ℝ)) (Eventually.of_forall fun M => ?_)
  rw [innerLayerOps_def, innerLayerStepOps_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg M)]
  exact le_of_eq (by ring)

/-- **Joint inner-layer complexity $\mathcal{O}(I_{\mathrm{in}} \cdot M)$** on `atTop ×ˢ atTop`.
-/
theorem innerLayerOps_isBigO_joint :
    (fun p : ℕ × ℕ => (innerLayerOps p.1 p.2 : ℝ)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 (Eventually.of_forall fun p => ?_)
  rw [innerLayerOps_def, innerLayerStepOps_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

/-- **Middle-layer complexity $\mathcal{O}(1)$** independent of array size $M$. -/
theorem middleLayerOps_isBigO :
    (fun _M : ℕ => (middleLayerOps : ℝ)) =O[atTop] (fun _M : ℕ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 16 (Eventually.of_forall fun _M => ?_)
  rw [middleLayerOps_def]
  norm_num

/-- **Outer-layer online detection complexity $\mathcal{O}(M^2)$** as $M \to \infty$. -/
theorem outerDetectionOps_isBigO :
    (fun M : ℕ => (outerDetectionOps M : ℝ)) =O[atTop] (fun M : ℕ => (M : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun M => ?_)
  rw [outerDetectionOps_def, outerDetectionMults_def, outerDetectionAdds_def, Nat.cast_add,
    Nat.cast_pow, Nat.cast_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (sq_nonneg (M : ℝ))]
  have hsub : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

/-- **Total joint optimization complexity $\mathcal{O}(I_{\mathrm{loop}} \cdot I_{\mathrm{in}}
\cdot M)$** for fixed iteration counts $I_{\mathrm{loop}}, I_{\mathrm{in}} \ge 1$ as
$M \to \infty$. -/
theorem totalOptimizationOps_isBigO (I_loop I_in : ℕ) :
    (fun M : ℕ => (totalOptimizationOps I_loop I_in M : ℝ)) =O[atTop]
      (fun M : ℕ => (M : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((I_loop : ℝ) * (8 * (I_in : ℝ) + 16))
    (eventually_ge_atTop 1 |>.mono fun M hM => ?_)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [totalOptimizationOps_def, innerLayerOps_def, innerLayerStepOps_def, middleLayerOps_def,
    Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) I_loop, Nat.cast_nonneg (α := ℝ) I_in]

/-- **Asymptotic advantage over SDP benchmarks (Section IV-A)**: linear array scaling
$\mathcal{O}(M)$ is strictly sub-polynomial relative to the $\mathcal{O}(M^{3.5})$ complexity of
standard Semi-Definite Programming (SDP) solvers, i.e., $M = o(M^{7/2})$ as $M \to \infty$. -/
theorem linear_isLittleO_sdp :
    (fun M : ℕ => (M : ℝ)) =o[atTop] (fun M : ℕ => (M : ℝ) ^ ((7 : ℝ) / 2)) := by
  rw [Asymptotics.isLittleO_iff_tendsto' ?_]
  · have hlim : Tendsto (fun M : ℕ => ((M : ℝ)) ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun M hM => ?_)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
    have hexp : (M : ℝ) / (M : ℝ) ^ ((7 : ℝ) / 2) = (M : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [show (M : ℝ) / (M : ℝ) ^ ((7 : ℝ) / 2) = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ ((7 : ℝ) / 2) by
        rw [Real.rpow_one], ← Real.rpow_sub hM_pos]
      norm_num
    exact hexp.symm
  · filter_upwards [eventually_ge_atTop 1] with M hM hzero
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
    exact absurd hzero (Real.rpow_pos_of_pos hM_pos _).ne'

/-! ### 6. End-to-End Three-Layer $M = 2$ Non-Vacuity Witness -/

/-- **End-to-end three-layer $M = 2$ non-vacuity witness**: for the two-element atomic array
$\mathbf{h}_1 = [1, 1]^T$, $\mathbf{h}_2 = [2, 2]^T$ with phase alignment
$\boldsymbol{\psi}^* = [0, 0]^T$, noise variance $\sigma^2 = 1$, target rate $R = 1$, and
transmitted 2-PAM symbols $s_1 = 1, s_2 = 1$ in constellation $\mathcal{C} = \{-1, 1\}$,
1. The real equivalent channel matrix $\mathbf{H}^{\mathrm{opt}}$ has entries $(1, 2)$ in both
   rows, yielding effective channel gains $G_{1,1} = 2$ and $G_{1,2} = 8$;
2. The middle-layer closed-form KKT allocation $(P_{1,1}^*, P_{1,2}^*, P_{2,2}^*) =
   (0, 1/4, 1/2)$ satisfies the target rate constraints with total power $3/4$;
3. The outer-layer LMMSE detector produces soft symbol vector
   $\hat{\mathbf{s}}_{\mathrm{MMSE}} = [6/11, 12/11]^T$;
4. Hard-decision PAM demapping $\mathcal{Q}(\hat{s}_{k,t})$ recovers the exact transmitted
   symbols $\bar{s}_1 = 1$ and $\bar{s}_2 = 1$. -/
theorem exists_nontrivial_threeLayer_endToEnd :
    ∃ (h₁ h₂ : Fin 2 → ℂ) (ψ : Fin 2 → ℝ) (zHat : Fin 2 → ℝ)
      (P₁₁ P₁₂ P₂₂ : ℝ) (sHat : Fin 2 → ℝ),
      let Hopt := optRealChannelMatrix h₁ h₂ ψ
      let C := symmetricPamConstellation 2 1
      let hC := symmetricPamConstellation_nonempty (by norm_num : 0 < 2) 1
      effectiveChannelGain h₁ (ψ 0) = 2 ∧
      effectiveChannelGain h₂ (ψ 1) = 8 ∧
      P₁₁ = optP11Clamped 1 (effectiveChannelGain h₁ (ψ 0)) (effectiveChannelGain h₂ (ψ 1)) 1 ∧
      P₁₂ = optP12Clamped 1 (effectiveChannelGain h₁ (ψ 0)) (effectiveChannelGain h₂ (ψ 1)) 1 ∧
      P₂₂ = optP22 1 (effectiveChannelGain h₁ (ψ 0)) 1 ∧
      optHybridTotalPower 1 (effectiveChannelGain h₁ (ψ 0))
        (effectiveChannelGain h₂ (ψ 1)) (effectiveChannelGain h₁ (ψ 0)) 1 = 3 / 4 ∧
      (lmmseGramMatrix Hopt 1).PosDef ∧
      sHat = lmmseEstimate Hopt 1 zHat ∧
      sHat 0 = 6 / 11 ∧
      sHat 1 = 12 / 11 ∧
      pamHardDecision C hC (sHat 0) = 1 ∧
      pamHardDecision C hC (sHat 1) = 1 := by
  let h₁ : Fin 2 → ℂ := fun _ => 1
  let h₂ : Fin 2 → ℂ := fun _ => 2
  let ψ : Fin 2 → ℝ := fun _ => 0
  let zHat : Fin 2 → ℝ := fun _ => 3
  let Hopt := optRealChannelMatrix h₁ h₂ ψ
  let C := symmetricPamConstellation 2 1
  let hC := symmetricPamConstellation_nonempty (by norm_num : 0 < 2) 1
  have hG₁ : effectiveChannelGain h₁ (ψ 0) = 2 := by
    rw [effectiveChannelGain_def]
    simp [h₁, ψ]
  have hG₂ : effectiveChannelGain h₂ (ψ 1) = 8 := by
    rw [effectiveChannelGain_def]
    simp [h₂, ψ]
    norm_num
  have hgt : (2 : ℝ) ^ (2 * (1 : ℝ)) * 2 ≤ 8 := by norm_num
  have hP₁₁ : optP11Clamped 1 2 8 1 = 0 :=
    optP11Clamped_of_gt 1 1 (by norm_num) (by norm_num) hgt
  have hP₁₂ : optP12Clamped 1 2 8 1 = 1 / 4 := by
    rw [optP12Clamped_of_gt 1 1 (by norm_num) (by norm_num) hgt]
    norm_num
  have hP₂₂ : optP22 1 2 1 = 1 / 2 := by
    rw [optP22_def]
    norm_num
  have hPtot : optHybridTotalPower 1 2 8 2 1 = 3 / 4 := by
    rw [optHybridTotalPower_def, hybridTotalPower_def, hP₁₁, hP₁₂, hP₂₂]
    norm_num
  have hpd : (lmmseGramMatrix Hopt 1).PosDef := lmmseGramMatrix_posDef Hopt zero_lt_one
  let sExpected : Fin 2 → ℝ := fun k => if k = 0 then 6 / 11 else 12 / 11
  have hnorm : lmmseGramMatrix Hopt 1 *ᵥ sExpected = Hoptᵀ *ᵥ zHat := by
    ext k
    fin_cases k
    · simp [lmmseGramMatrix_def, Hopt, optRealChannelMatrix_def, h₁, h₂, ψ, zHat, sExpected,
        Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, equivRealChannel_apply]
      norm_num
    · simp [lmmseGramMatrix_def, Hopt, optRealChannelMatrix_def, h₁, h₂, ψ, zHat, sExpected,
        Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, equivRealChannel_apply]
      norm_num
  have hsHat_eq : lmmseEstimate Hopt 1 zHat = sExpected :=
    hpd.mulVec_injective ((lmmseEstimate_satisfies_normalEq Hopt zero_lt_one zHat).trans hnorm.symm)
  have hC_mem_one : (1 : ℝ) ∈ C := by
    rw [show C = symmetricPamConstellation 2 1 from rfl, symmetricPamConstellation_def,
      Finset.mem_image]
    refine ⟨1, Finset.mem_range.mpr (by norm_num), ?_⟩
    norm_num
  have hC_cases : ∀ c ∈ C, c = -1 ∨ c = 1 := by
    intro c hc
    rw [show C = symmetricPamConstellation 2 1 from rfl, symmetricPamConstellation_def,
      Finset.mem_image] at hc
    rcases hc with ⟨i, hi, rfl⟩
    have hilt : i < 2 := Finset.mem_range.mp hi
    interval_cases i
    · left; norm_num
    · right; norm_num
  have hdec0 : pamHardDecision C hC (sExpected 0) = 1 := by
    refine pamHardDecision_eq_of_lt_half_minDist C hC (sExpected 0) 1 hC_mem_one fun c hc hne => ?_
    rcases hC_cases c hc with rfl | rfl
    · simp only [sExpected, ↓reduceIte]
      norm_num
    · exact (hne rfl).elim
  have hdec1 : pamHardDecision C hC (sExpected 1) = 1 := by
    refine pamHardDecision_eq_of_lt_half_minDist C hC (sExpected 1) 1 hC_mem_one fun c hc hne => ?_
    rcases hC_cases c hc with rfl | rfl
    · simp only [sExpected, one_ne_zero, ↓reduceIte]
      norm_num
    · exact (hne rfl).elim
  refine ⟨h₁, h₂, ψ, zHat, 0, 1 / 4, 1 / 2, sExpected,
    hG₁, hG₂, ?_, ?_, ?_, ?_, hpd, hsHat_eq.symm, rfl, rfl, hdec0, hdec1⟩
  · rw [hG₁, hG₂]; exact hP₁₁.symm
  · rw [hG₁, hG₂]; exact hP₁₂.symm
  · rw [hG₁]; exact hP₂₂.symm
  · rw [hG₁, hG₂]; exact hPtot

end Papers.arxiv_2610_38451
