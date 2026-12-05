module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels", arXiv:2604.19061 (v1),
   https://arxiv.org/abs/2604.19061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19061.GenericFramework
public import Papers.arxiv_2604_19061.ModuleA
public import Papers.arxiv_2604_19061.ModuleB
public import Papers.arxiv_2604_19061.ModuleC

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Instantiated Three-Module SC-VAMP, 2-Module Equivalence, and Channel Specializations

This module formalizes the instantiated three-module SC-VAMP receiver for LDPC-coded nonlinear
channels, the exact reduction to two-module SC-VAMP on linear channels ($f = \mathrm{id}$) via
the Woodbury matrix inversion lemma, the Onsager-ablation and LLR-turbo comparison baselines, and
the hyperbolic tangent channel ($f = \tanh$) and block-diagonal channel specializations from
Sections III-B and IV of Tadashi Wadayama and Takumi Takahashi, *Three-Module SC-VAMP for
LDPC-Coded Nonlinear Channels* (`arXiv:2604.19061v1`), under standard Lean axioms.

## Main declarations

- **Instantiated 3-Module SC-VAMP Algorithm (Section III-B)**: `defaultOnsagerEps`, `scvampInit`,
  `scvampStep`, `scvampRun`, `ghScvampStep`, `ghScvampRun`, `scvampStepUnclipped`,
  `scvampRunUnclipped`, `scvampPostMeanB`, `scvampHardDecision`, `isBpskVec_scvampHardDecision`,
  `meanSquaredError_scvampHardDecision`, `scvampRun_var_pos`, `ghScvampRun_var_pos`, and
  `tendsto_ghScvampStep` ($Q \to \infty$ convergence of the Gauss--Hermite outer iteration).
- **Exact Reduction to 2-Module SC-VAMP for Linear Channels ($f = \mathrm{id}$, Section III-B2)**:
  `twoModuleLinearInnovCov`, `twoModuleLinearCovX`, `twoModuleLinearPostMean`,
  `twoModuleLinearPostVar`, `twoModuleLinearAlpha`, `twoModuleLinearExtrinsic`,
  `twoModuleLinearExtrinsicClipped`, `twoModuleLinearRun`, `twoModuleLinearRunClipped`,
  `moduleCCovX_id_eq_woodbury`, `moduleCPostMeanX_id_eq_woodbury`,
  `moduleCPostVarX_id_eq_woodbury`, `moduleCAlphaX_id_eq_woodbury`,
  `moduleCExtrinsicX_id_eq_twoModule`, `scvampRunUnclipped_id_eq_twoModule`, and
  `scvampRun_id_eq_twoModule_of_alpha_mem`.
- **Onsager Ablation & LLR-Turbo Baselines (Section IV-A)**: `noOnsagerStep`, `noOnsagerRun`,
  `noOnsager_moduleA_id_precision`, `llrTurboModuleBExtrinsic`, `llrTurboStep`, `llrTurboRun`,
  `llrTurboModuleBExtrinsic_mean_eq`, and `llrTurboModuleBExtrinsic_var_pos`.
- **Hyperbolic Tangent Channel & Block-Diagonal Full-Iteration Reduction (Section IV-B)**:
  `tanhChannel`, `moduleAPartitionZ_tanh_pos`, `tendsto_ghModuleAExtrinsicClipped_tanh`,
  `scvampRun_tanh_var_pos`, `ghScvampRun_tanh_var_pos`, `blockSliceVec`, `blockRepVec`,
  `moduleCPostMeanX_blockDiag_blockSlice`, `moduleCPostMeanW_blockDiag_blockSlice`,
  `moduleCExtrinsicXClipped_blockDiag_blockSlice`,
  `moduleCExtrinsicWClipped_blockDiag_blockSlice`, `moduleCExtrinsicXClipped_blockDiag_rep`,
  `moduleCExtrinsicWClipped_blockDiag_rep`, and `concreteTanhBlockChannel_scvamp_valid`.

## Source correspondence

From `main.tex` (`arXiv:2604.19061v1`):
- Section III-B (`\label{sec:instance}`, lines 294--303): initialization
  $(\bm{r}_x, v_x) = (\bm{0}, 1)$, $(\bm{r}_w, v_w) = (\bm{y}, \sigma^2)$, outer iteration loop,
  and hard decision $\hat{x}_i = \mathrm{sgn}(\hat{x}_{\mathrm{post}, i}^B)$.
- Section III-B2 (`\label{sec:modA}`, lines 352--355): exact reduction of 3-module SC-VAMP to
  2-module SC-VAMP via the matrix inversion lemma when $f = \mathrm{id}$.
- Section IV-A (`\label{sec:exp_onsager}`, lines 387--423): SC-VAMP vs No-Onsager vs LLR-Turbo
  comparison and precision double-counting analysis.
- Section IV-B (`\label{sec:exp_tanh}`, lines 425--451): $f = \tanh$ channel, $Q = 50$
  Gauss--Hermite quadrature, block-diagonal $\bm{H}$ reduction across blocks, and rate-1/2 LDPC
  receiver instantiation.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped Real Topology

namespace Papers.arxiv_2604_19061

/-! ### 1. Instantiated Three-Module SC-VAMP Iteration and Hard Decision (Section III-B) -/

section InstantiatedThreeModuleSCVAMP

/-- Default Onsager clipping parameter `ε = 10⁻⁶` specified in Section III-B3 (line 377). -/
noncomputable def defaultOnsagerEps : ℝ := (10 : ℝ)⁻¹ ^ 6

theorem defaultOnsagerEps_pos : 0 < defaultOnsagerEps := by
  norm_num [defaultOnsagerEps]

theorem defaultOnsagerEps_lt_half : defaultOnsagerEps < 1 / 2 := by
  norm_num [defaultOnsagerEps]

/-- Standard initialization of 3-module SC-VAMP for nonlinear coded channels (Section III-B,
line 299): `(r_x, v_x) = (0, 1)` on the $X$-side and `(r_w, v_w) = (y, σ^2)` on the $W$-side. -/
def scvampInit {M N : ℕ} (y : Fin M → ℝ) (σ : ℝ) : SCVAMPMessages M N where
  rx := 0
  vx := 1
  rw := y
  vw := σ ^ 2

@[simp]
theorem scvampInit_rx {M N : ℕ} (y : Fin M → ℝ) (σ : ℝ) :
    (scvampInit (N := N) y σ).rx = 0 :=
  rfl

@[simp]
theorem scvampInit_vx {M N : ℕ} (y : Fin M → ℝ) (σ : ℝ) :
    (scvampInit (N := N) y σ).vx = 1 :=
  rfl

@[simp]
theorem scvampInit_rw {M N : ℕ} (y : Fin M → ℝ) (σ : ℝ) :
    (scvampInit (N := N) y σ).rw = y :=
  rfl

@[simp]
theorem scvampInit_vw {M N : ℕ} (y : Fin M → ℝ) (σ : ℝ) :
    (scvampInit (N := N) y σ).vw = σ ^ 2 :=
  rfl

/-- One outer iteration of 3-module SC-VAMP with exact-integral Module A and Onsager clipping
`eps` (Section III-B). -/
noncomputable def scvampStep {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (msg : SCVAMPMessages M N) : SCVAMPMessages M N :=
  let xCOut := moduleCExtrinsicXClipped H msg.rx msg.rw msg.vx msg.vw eps
  let wCOut := moduleCExtrinsicWClipped H msg.rx msg.rw msg.vx msg.vw eps
  let xBOut := moduleBExtrinsicClipped code xCOut.1 xCOut.2 numBpIter eps
  let wAOut := moduleAExtrinsicClipped ch wCOut.1 y wCOut.2 eps
  ⟨xBOut.1, xBOut.2, wAOut.1, wAOut.2⟩

/-- Unfolding equation for `scvampStep`. -/
@[grind =]
theorem scvampStep_def {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (msg : SCVAMPMessages M N) :
    scvampStep ch H code y numBpIter eps msg =
      let xCOut := moduleCExtrinsicXClipped H msg.rx msg.rw msg.vx msg.vw eps
      let wCOut := moduleCExtrinsicWClipped H msg.rx msg.rw msg.vx msg.vw eps
      let xBOut := moduleBExtrinsicClipped code xCOut.1 xCOut.2 numBpIter eps
      let wAOut := moduleAExtrinsicClipped ch wCOut.1 y wCOut.2 eps
      ⟨xBOut.1, xBOut.2, wAOut.1, wAOut.2⟩ :=
  rfl

/-- Execute `t` outer iterations of 3-module SC-VAMP starting from `scvampInit y ch.noiseStd`. -/
noncomputable def scvampRun {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) : ℕ → SCVAMPMessages M N
  | 0 => scvampInit y ch.noiseStd
  | t + 1 => scvampStep ch H code y numBpIter eps (scvampRun ch H code y numBpIter eps t)

@[simp]
theorem scvampRun_zero {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) :
    scvampRun ch H code y numBpIter eps 0 = scvampInit y ch.noiseStd :=
  rfl

@[simp]
theorem scvampRun_succ {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (t : ℕ) :
    scvampRun ch H code y numBpIter eps (t + 1) =
      scvampStep ch H code y numBpIter eps (scvampRun ch H code y numBpIter eps t) :=
  rfl

/-- One outer iteration of 3-module SC-VAMP using `Q`-point Gauss--Hermite quadrature in Module A
for a component-wise scalar nonlinearity `f : ℝ → ℝ` (Section III-B2). -/
noncomputable def ghScvampStep {J M N : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (msg : SCVAMPMessages M N) : SCVAMPMessages M N :=
  let xCOut := moduleCExtrinsicXClipped H msg.rx msg.rw msg.vx msg.vw eps
  let wCOut := moduleCExtrinsicWClipped H msg.rx msg.rw msg.vx msg.vw eps
  let xBOut := moduleBExtrinsicClipped code xCOut.1 xCOut.2 numBpIter eps
  let wAOut := ghModuleAExtrinsicClipped Q f σ wCOut.1 y wCOut.2 eps
  ⟨xBOut.1, xBOut.2, wAOut.1, wAOut.2⟩

/-- Unfolding equation for `ghScvampStep`. -/
@[grind =]
theorem ghScvampStep_def {J M N : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (msg : SCVAMPMessages M N) :
    ghScvampStep Q f σ H code y numBpIter eps msg =
      let xCOut := moduleCExtrinsicXClipped H msg.rx msg.rw msg.vx msg.vw eps
      let wCOut := moduleCExtrinsicWClipped H msg.rx msg.rw msg.vx msg.vw eps
      let xBOut := moduleBExtrinsicClipped code xCOut.1 xCOut.2 numBpIter eps
      let wAOut := ghModuleAExtrinsicClipped Q f σ wCOut.1 y wCOut.2 eps
      ⟨xBOut.1, xBOut.2, wAOut.1, wAOut.2⟩ :=
  rfl

/-- Execute `t` outer iterations of `Q`-point Gauss--Hermite 3-module SC-VAMP starting from
`scvampInit y σ`. -/
noncomputable def ghScvampRun {J M N : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) : ℕ → SCVAMPMessages M N
  | 0 => scvampInit y σ
  | t + 1 => ghScvampStep Q f σ H code y numBpIter eps
      (ghScvampRun Q f σ H code y numBpIter eps t)

@[simp]
theorem ghScvampRun_zero {J M N : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) :
    ghScvampRun Q f σ H code y numBpIter eps 0 = scvampInit y σ :=
  rfl

@[simp]
theorem ghScvampRun_succ {J M N : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (t : ℕ) :
    ghScvampRun Q f σ H code y numBpIter eps (t + 1) =
      ghScvampStep Q f σ H code y numBpIter eps
        (ghScvampRun Q f σ H code y numBpIter eps t) :=
  rfl

/-- Unclipped outer iteration of 3-module SC-VAMP (Section III-B). -/
noncomputable def scvampStepUnclipped {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (msg : SCVAMPMessages M N) : SCVAMPMessages M N :=
  let xCOut := moduleCExtrinsicX H msg.rx msg.rw msg.vx msg.vw
  let wCOut := moduleCExtrinsicW H msg.rx msg.rw msg.vx msg.vw
  let xBOut := moduleBExtrinsic code xCOut.1 xCOut.2 numBpIter
  let wAOut := moduleAExtrinsic ch wCOut.1 y wCOut.2
  ⟨xBOut.1, xBOut.2, wAOut.1, wAOut.2⟩

/-- Unfolding equation for `scvampStepUnclipped`. -/
@[grind =]
theorem scvampStepUnclipped_def {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (msg : SCVAMPMessages M N) :
    scvampStepUnclipped ch H code y numBpIter msg =
      let xCOut := moduleCExtrinsicX H msg.rx msg.rw msg.vx msg.vw
      let wCOut := moduleCExtrinsicW H msg.rx msg.rw msg.vx msg.vw
      let xBOut := moduleBExtrinsic code xCOut.1 xCOut.2 numBpIter
      let wAOut := moduleAExtrinsic ch wCOut.1 y wCOut.2
      ⟨xBOut.1, xBOut.2, wAOut.1, wAOut.2⟩ :=
  rfl

/-- Execute `t` outer iterations of unclipped 3-module SC-VAMP. -/
noncomputable def scvampRunUnclipped {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) : ℕ → SCVAMPMessages M N
  | 0 => scvampInit y ch.noiseStd
  | t + 1 => scvampStepUnclipped ch H code y numBpIter
      (scvampRunUnclipped ch H code y numBpIter t)

@[simp]
theorem scvampRunUnclipped_zero {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) :
    scvampRunUnclipped ch H code y numBpIter 0 = scvampInit y ch.noiseStd :=
  rfl

@[simp]
theorem scvampRunUnclipped_succ {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (t : ℕ) :
    scvampRunUnclipped ch H code y numBpIter (t + 1) =
      scvampStepUnclipped ch H code y numBpIter
        (scvampRunUnclipped ch H code y numBpIter t) :=
  rfl

/-- Module B posterior mean produced after `T` outer iterations of 3-module SC-VAMP
(Section III-B, line 302). -/
noncomputable def scvampPostMeanB {J M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (code : ParityCheckCode J N) (numBpIter : ℕ) (eps : ℝ) (msg : SCVAMPMessages M N) :
    Fin N → ℝ :=
  let xCOut := moduleCExtrinsicXClipped H msg.rx msg.rw msg.vx msg.vw eps
  moduleBPostMean code xCOut.1 xCOut.2 numBpIter

/-- Unfolding equation for `scvampPostMeanB`. -/
@[grind =]
theorem scvampPostMeanB_def {J M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (code : ParityCheckCode J N) (numBpIter : ℕ) (eps : ℝ) (msg : SCVAMPMessages M N) :
    scvampPostMeanB H code numBpIter eps msg =
      let xCOut := moduleCExtrinsicXClipped H msg.rx msg.rw msg.vx msg.vw eps
      moduleBPostMean code xCOut.1 xCOut.2 numBpIter :=
  rfl

/-- Hard decision $\hat{x}_i = \mathrm{sgn}(\hat{x}_{\mathrm{post}, i}^B)$ after `T` outer
iterations of 3-module SC-VAMP (Section III-B, line 302). -/
noncomputable def scvampHardDecision {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (T : ℕ) : Fin N → ℝ :=
  bpskHardDecision
    (scvampPostMeanB H code numBpIter eps (scvampRun ch H code y numBpIter eps T))

/-- Unfolding equation for `scvampHardDecision`. -/
@[grind =]
theorem scvampHardDecision_def {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (T : ℕ) :
    scvampHardDecision ch H code y numBpIter eps T =
      bpskHardDecision
        (scvampPostMeanB H code numBpIter eps (scvampRun ch H code y numBpIter eps T)) :=
  rfl

/-- The hard decision produced by `scvampHardDecision` is always a valid BPSK vector in
`{+1, -1}^N`. -/
theorem isBpskVec_scvampHardDecision {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (T : ℕ) :
    IsBpskVec (scvampHardDecision ch H code y numBpIter eps T) :=
  isBpskVec_bpskHardDecision _

/-- For any transmitted BPSK vector `x`, the MSE and BER of `scvampHardDecision` satisfy
`MSE = 4 · BER` (Section IV). -/
theorem meanSquaredError_scvampHardDecision {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (T : ℕ) {x : Fin N → ℝ} (hx : IsBpskVec x) :
    meanSquaredError (scvampHardDecision ch H code y numBpIter eps T) x =
      4 * bitErrorRate (scvampHardDecision ch H code y numBpIter eps T) x :=
  meanSquaredError_eq_four_mul_bitErrorRate
    (isBpskVec_scvampHardDecision ch H code y numBpIter eps T) hx

/-- **All-iteration strict variance positivity for 3-module SC-VAMP**: whenever `0 < ch.noiseStd`
and `0 < eps < 1 / 2`, every outer iteration `t : ℕ` maintains strictly positive pseudo-observation
variances `0 < vx` and `0 < vw`. -/
theorem scvampRun_var_pos {J M N : ℕ} (ch : NonlinearChannel M) (hσ : 0 < ch.noiseStd)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    ∀ t : ℕ, 0 < (scvampRun ch H code y numBpIter eps t).vx ∧
      0 < (scvampRun ch H code y numBpIter eps t).vw
  | 0 => ⟨zero_lt_one, sq_pos_of_pos hσ⟩
  | t + 1 => by
    obtain ⟨hvx, hvw⟩ := scvampRun_var_pos ch hσ H code y numBpIter heps0 heps1 t
    have hvxC : 0 < (moduleCExtrinsicXClipped H (scvampRun ch H code y numBpIter eps t).rx
        (scvampRun ch H code y numBpIter eps t).rw
        (scvampRun ch H code y numBpIter eps t).vx
        (scvampRun ch H code y numBpIter eps t).vw eps).2 :=
      moduleCExtrinsicXClipped_var_pos H _ _ hvx _ heps0 heps1.le
    have hvwC : 0 < (moduleCExtrinsicWClipped H (scvampRun ch H code y numBpIter eps t).rx
        (scvampRun ch H code y numBpIter eps t).rw
        (scvampRun ch H code y numBpIter eps t).vx
        (scvampRun ch H code y numBpIter eps t).vw eps).2 :=
      moduleCExtrinsicWClipped_var_pos H _ _ _ hvw heps0 heps1.le
    exact ⟨moduleBExtrinsicClipped_var_pos code _ hvxC numBpIter heps0 heps1,
      moduleAExtrinsicClipped_var_pos ch _ y hvwC heps0 heps1⟩

/-- **All-iteration strict variance positivity for Gauss--Hermite 3-module SC-VAMP**: whenever
`0 < σ` and `0 < eps < 1 / 2`, every outer iteration `t : ℕ` of `ghScvampRun` maintains strictly
positive pseudo-observation variances `0 < vx` and `0 < vw`. -/
theorem ghScvampRun_var_pos {J M N : ℕ} (Q : ℕ) (f : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    ∀ t : ℕ, 0 < (ghScvampRun Q f σ H code y numBpIter eps t).vx ∧
      0 < (ghScvampRun Q f σ H code y numBpIter eps t).vw
  | 0 => ⟨zero_lt_one, sq_pos_of_pos hσ⟩
  | t + 1 => by
    obtain ⟨hvx, hvw⟩ := ghScvampRun_var_pos Q f hσ H code y numBpIter heps0 heps1 t
    have hvxC : 0 < (moduleCExtrinsicXClipped H (ghScvampRun Q f σ H code y numBpIter eps t).rx
        (ghScvampRun Q f σ H code y numBpIter eps t).rw
        (ghScvampRun Q f σ H code y numBpIter eps t).vx
        (ghScvampRun Q f σ H code y numBpIter eps t).vw eps).2 :=
      moduleCExtrinsicXClipped_var_pos H _ _ hvx _ heps0 heps1.le
    have hvwC : 0 < (moduleCExtrinsicWClipped H (ghScvampRun Q f σ H code y numBpIter eps t).rx
        (ghScvampRun Q f σ H code y numBpIter eps t).rw
        (ghScvampRun Q f σ H code y numBpIter eps t).vx
        (ghScvampRun Q f σ H code y numBpIter eps t).vw eps).2 :=
      moduleCExtrinsicWClipped_var_pos H _ _ _ hvw heps0 heps1.le
    exact ⟨moduleBExtrinsicClipped_var_pos code _ hvxC numBpIter heps0 heps1,
      ghModuleAExtrinsicClipped_var_pos Q f σ _ y hvwC heps0 heps1⟩

/-- **Outer-step convergence of Gauss--Hermite 3-module SC-VAMP**: for any continuous scalar
nonlinearity `f : ℝ → ℝ`, `0 < σ`, `0 < eps < 1 / 2`, and incoming messages `msg` with
`0 < msg.vw`, the `Q`-point Gauss--Hermite outer step `ghScvampStep` converges to the
exact-integral outer step `scvampStep (componentwiseChannel f σ)` as `Q → ∞`. -/
theorem tendsto_ghScvampStep {J M N : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N)
    (y : Fin M → ℝ) (numBpIter : ℕ) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (msg : SCVAMPMessages M N) (hvw : 0 < msg.vw) :
    Tendsto
      (fun Q : ℕ ↦
        ((ghScvampStep Q f σ H code y numBpIter eps msg).rw,
         (ghScvampStep Q f σ H code y numBpIter eps msg).vw))
      atTop
      (nhds
        ((scvampStep (componentwiseChannel f σ) H code y numBpIter eps msg).rw,
         (scvampStep (componentwiseChannel f σ) H code y numBpIter eps msg).vw)) ∧
    ∀ Q : ℕ,
      ((ghScvampStep Q f σ H code y numBpIter eps msg).rx,
       (ghScvampStep Q f σ H code y numBpIter eps msg).vx) =
      ((scvampStep (componentwiseChannel f σ) H code y numBpIter eps msg).rx,
       (scvampStep (componentwiseChannel f σ) H code y numBpIter eps msg).vx) := by
  let wCOut := moduleCExtrinsicWClipped H msg.rx msg.rw msg.vx msg.vw eps
  have hvwC : 0 < wCOut.2 :=
    moduleCExtrinsicWClipped_var_pos H msg.rx msg.rw msg.vx hvw heps0 heps1.le
  refine ⟨?_, fun _ ↦ rfl⟩
  simpa [ghScvampStep_def, scvampStep_def, wCOut] using
    tendsto_ghModuleAExtrinsicClipped hf hσ wCOut.1 y hvwC heps0 heps1

end InstantiatedThreeModuleSCVAMP

/-! ### 2. Exact Reduction to 2-Module SC-VAMP for Linear Channels ($f = \mathrm{id}$, Sec. III-B2)
-/

section ReductionToTwoModule

/-- Innovation covariance matrix $S = \sigma^2 I_M + v_x H H^\top \in \mathbb{R}^{M \times M}$
in the 2-module SC-VAMP linear observation update (Section III-B2, lines 354--355). -/
noncomputable def twoModuleLinearInnovCov {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σ vx : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ) + vx • (H * Hᵀ)

/-- Unfolding equation for `twoModuleLinearInnovCov`. -/
@[grind =]
theorem twoModuleLinearInnovCov_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σ vx : ℝ) :
    twoModuleLinearInnovCov H σ vx =
      (σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ) + vx • (H * Hᵀ) :=
  rfl

/-- Positive definiteness of `twoModuleLinearInnovCov` when `0 < σ` and `0 < vx`. -/
theorem posDef_twoModuleLinearInnovCov {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {σ vx : ℝ} (hσ : 0 < σ) (hvx : 0 < vx) :
    (twoModuleLinearInnovCov H σ vx).PosDef := by
  have hsymm : (twoModuleLinearInnovCov H σ vx).IsSymm := by
    rw [twoModuleLinearInnovCov_def]
    have hHH : (H * Hᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_transpose]
    exact (isSymm_one.smul (σ ^ 2)).add (hHH.smul vx)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [twoModuleLinearInnovCov_def, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨m, hm⟩ : ∃ m, x m ≠ 0 := Function.ne_iff.mp hx
    rw [dotProduct]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨m, Finset.mem_univ m, mul_self_pos.mpr hm⟩
  have hgram : 0 ≤ x ⬝ᵥ ((H * Hᵀ) *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    exact Finset.sum_nonneg fun n _ ↦ mul_self_nonneg _
  have h1 : 0 < σ ^ 2 * (x ⬝ᵥ x) := mul_pos (sq_pos_of_pos hσ) hxx
  have h2 : 0 ≤ vx * (x ⬝ᵥ ((H * Hᵀ) *ᵥ x)) := mul_nonneg hvx.le hgram
  linarith

/-- Woodbury posterior covariance matrix
$\Sigma_x^{\mathrm{2mod}} = v_x I_N - v_x^2 H^\top (\sigma^2 I_M + v_x H H^\top)^{-1} H$
of the 2-module SC-VAMP linear observation module. -/
noncomputable def twoModuleLinearCovX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σ vx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  vx • (1 : Matrix (Fin N) (Fin N) ℝ) -
    (vx ^ 2) • (Hᵀ * (twoModuleLinearInnovCov H σ vx)⁻¹ * H)

/-- Unfolding equation for `twoModuleLinearCovX`. -/
@[grind =]
theorem twoModuleLinearCovX_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σ vx : ℝ) :
    twoModuleLinearCovX H σ vx =
      vx • (1 : Matrix (Fin N) (Fin N) ℝ) -
        (vx ^ 2) • (Hᵀ * (twoModuleLinearInnovCov H σ vx)⁻¹ * H) :=
  rfl

/-- Posterior mean vector
$\hat{\bm{x}}_{\mathrm{post}}^{\mathrm{2mod}} =
\bm{r}_x + v_x H^\top (\sigma^2 I_M + v_x H H^\top)^{-1} (\bm{y} - H \bm{r}_x)$
of the 2-module SC-VAMP linear observation module. -/
noncomputable def twoModuleLinearPostMean {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin M → ℝ) (σ : ℝ) (rx : Fin N → ℝ) (vx : ℝ) : Fin N → ℝ :=
  rx + vx • (Hᵀ *ᵥ ((twoModuleLinearInnovCov H σ vx)⁻¹ *ᵥ (y - H *ᵥ rx)))

/-- Unfolding equation for `twoModuleLinearPostMean`. -/
@[grind =]
theorem twoModuleLinearPostMean_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin M → ℝ) (σ : ℝ) (rx : Fin N → ℝ) (vx : ℝ) :
    twoModuleLinearPostMean H y σ rx vx =
      rx + vx • (Hᵀ *ᵥ ((twoModuleLinearInnovCov H σ vx)⁻¹ *ᵥ (y - H *ᵥ rx))) :=
  rfl

/-- Scalar posterior variance of the 2-module SC-VAMP linear observation module:
$v_{\mathrm{post}}^{\mathrm{2mod}} =
v_x - \frac{v_x^2}{N}\mathrm{Tr}\bigl(H^\top(\sigma^2 I_M + v_x H H^\top)^{-1} H\bigr)$. -/
noncomputable def twoModuleLinearPostVar {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σ vx : ℝ) : ℝ :=
  vx - (vx ^ 2 / N) * Matrix.trace (Hᵀ * (twoModuleLinearInnovCov H σ vx)⁻¹ * H)

/-- Unfolding equation for `twoModuleLinearPostVar`. -/
@[grind =]
theorem twoModuleLinearPostVar_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σ vx : ℝ) :
    twoModuleLinearPostVar H σ vx =
      vx - (vx ^ 2 / N) * Matrix.trace (Hᵀ * (twoModuleLinearInnovCov H σ vx)⁻¹ * H) :=
  rfl

/-- Onsager coefficient $\alpha^{\mathrm{2mod}} =
1 - \frac{v_x}{N}\mathrm{Tr}\bigl(H^\top(\sigma^2 I_M + v_x H H^\top)^{-1} H\bigr)$
of the 2-module SC-VAMP linear observation module. -/
noncomputable def twoModuleLinearAlpha {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σ vx : ℝ) : ℝ :=
  1 - (vx / N) * Matrix.trace (Hᵀ * (twoModuleLinearInnovCov H σ vx)⁻¹ * H)

/-- Unfolding equation for `twoModuleLinearAlpha`. -/
@[grind =]
theorem twoModuleLinearAlpha_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (σ vx : ℝ) :
    twoModuleLinearAlpha H σ vx =
      1 - (vx / N) * Matrix.trace (Hᵀ * (twoModuleLinearInnovCov H σ vx)⁻¹ * H) :=
  rfl

/-- Unclipped extrinsic output of the 2-module SC-VAMP linear observation module. -/
noncomputable def twoModuleLinearExtrinsic {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin M → ℝ) (σ : ℝ) (rx : Fin N → ℝ) (vx : ℝ) : (Fin N → ℝ) × ℝ :=
  let α := twoModuleLinearAlpha H σ vx
  let μ := twoModuleLinearPostMean H y σ rx vx
  (extrinsicMean μ rx α, extrinsicVar vx α)

/-- Unfolding equation for `twoModuleLinearExtrinsic`. -/
@[grind =]
theorem twoModuleLinearExtrinsic_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin M → ℝ) (σ : ℝ) (rx : Fin N → ℝ) (vx : ℝ) :
    twoModuleLinearExtrinsic H y σ rx vx =
      let α := twoModuleLinearAlpha H σ vx
      let μ := twoModuleLinearPostMean H y σ rx vx
      (extrinsicMean μ rx α, extrinsicVar vx α) :=
  rfl

/-- Clipped extrinsic output of the 2-module SC-VAMP linear observation module. -/
noncomputable def twoModuleLinearExtrinsicClipped {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin M → ℝ) (σ : ℝ) (rx : Fin N → ℝ) (vx eps : ℝ) : (Fin N → ℝ) × ℝ :=
  let α := clipOnsager (twoModuleLinearAlpha H σ vx) eps
  let μ := twoModuleLinearPostMean H y σ rx vx
  (extrinsicMean μ rx α, extrinsicVar vx α)

/-- Unfolding equation for `twoModuleLinearExtrinsicClipped`. -/
@[grind =]
theorem twoModuleLinearExtrinsicClipped_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin M → ℝ) (σ : ℝ) (rx : Fin N → ℝ) (vx eps : ℝ) :
    twoModuleLinearExtrinsicClipped H y σ rx vx eps =
      let α := clipOnsager (twoModuleLinearAlpha H σ vx) eps
      let μ := twoModuleLinearPostMean H y σ rx vx
      (extrinsicMean μ rx α, extrinsicVar vx α) :=
  rfl

/-- Execute `t` outer iterations of unclipped 2-module SC-VAMP for the linear channel
`y = H x + z`. -/
noncomputable def twoModuleLinearRun {J M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (code : ParityCheckCode J N) (y : Fin M → ℝ) (σ : ℝ) (numBpIter : ℕ) :
    ℕ → (Fin N → ℝ) × ℝ
  | 0 => (0, 1)
  | t + 1 =>
      let st := twoModuleLinearRun H code y σ numBpIter t
      let xObsOut := twoModuleLinearExtrinsic H y σ st.1 st.2
      moduleBExtrinsic code xObsOut.1 xObsOut.2 numBpIter

@[simp]
theorem twoModuleLinearRun_zero {J M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (code : ParityCheckCode J N) (y : Fin M → ℝ) (σ : ℝ) (numBpIter : ℕ) :
    twoModuleLinearRun H code y σ numBpIter 0 = (0, 1) :=
  rfl

@[simp]
theorem twoModuleLinearRun_succ {J M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (code : ParityCheckCode J N) (y : Fin M → ℝ) (σ : ℝ) (numBpIter : ℕ) (t : ℕ) :
    twoModuleLinearRun H code y σ numBpIter (t + 1) =
      let st := twoModuleLinearRun H code y σ numBpIter t
      let xObsOut := twoModuleLinearExtrinsic H y σ st.1 st.2
      moduleBExtrinsic code xObsOut.1 xObsOut.2 numBpIter :=
  rfl

/-- Execute `t` outer iterations of Onsager-clipped 2-module SC-VAMP for the linear channel
`y = H x + z`. -/
noncomputable def twoModuleLinearRunClipped {J M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (code : ParityCheckCode J N) (y : Fin M → ℝ) (σ : ℝ) (numBpIter : ℕ) (eps : ℝ) :
    ℕ → (Fin N → ℝ) × ℝ
  | 0 => (0, 1)
  | t + 1 =>
      let st := twoModuleLinearRunClipped H code y σ numBpIter eps t
      let xObsOut := twoModuleLinearExtrinsicClipped H y σ st.1 st.2 eps
      moduleBExtrinsicClipped code xObsOut.1 xObsOut.2 numBpIter eps

@[simp]
theorem twoModuleLinearRunClipped_zero {J M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (code : ParityCheckCode J N) (y : Fin M → ℝ) (σ : ℝ) (numBpIter : ℕ) (eps : ℝ) :
    twoModuleLinearRunClipped H code y σ numBpIter eps 0 = (0, 1) :=
  rfl

@[simp]
theorem twoModuleLinearRunClipped_succ {J M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (code : ParityCheckCode J N) (y : Fin M → ℝ) (σ : ℝ) (numBpIter : ℕ) (eps : ℝ) (t : ℕ) :
    twoModuleLinearRunClipped H code y σ numBpIter eps (t + 1) =
      let st := twoModuleLinearRunClipped H code y σ numBpIter eps t
      let xObsOut := twoModuleLinearExtrinsicClipped H y σ st.1 st.2 eps
      moduleBExtrinsicClipped code xObsOut.1 xObsOut.2 numBpIter eps :=
  rfl

/-- **Woodbury matrix inversion lemma for Module C covariance**: for `0 < vx` and `0 < σ`,
substituting `vw = σ^2` into `moduleCCovX H vx (σ^2)` yields `twoModuleLinearCovX H σ vx`. -/
theorem moduleCCovX_id_eq_woodbury {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx σ : ℝ} (hvx : 0 < vx) (hσ : 0 < σ) :
    moduleCCovX H vx (σ ^ 2) = twoModuleLinearCovX H σ vx := by
  set S : Matrix (Fin M) (Fin M) ℝ := twoModuleLinearInnovCov H σ vx
  have hS : S.PosDef := posDef_twoModuleLinearInnovCov H hσ hvx
  have hSSinv : S * S⁻¹ = 1 :=
    S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hvx0 : vx ≠ 0 := hvx.ne'
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hvxHH : vx • (H * Hᵀ) = S - (σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
    dsimp [S]
    rw [twoModuleLinearInnovCov_def, add_sub_cancel_left]
  rw [moduleCCovX_def, twoModuleLinearCovX_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [moduleCPrecisionX_def, add_mul, mul_sub, mul_sub]
  have t1 : (vx⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) * (vx • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hvx0, one_smul, Matrix.one_mul]
  have t2 : ((σ ^ 2)⁻¹ • (Hᵀ * H)) * (vx • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      (vx * (σ ^ 2)⁻¹) • (Hᵀ * H) := by
    rw [smul_mul_smul_comm, mul_comm (σ ^ 2)⁻¹ vx, Matrix.mul_one]
  have t3 : (vx⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) * ((vx ^ 2) • (Hᵀ * S⁻¹ * H)) =
      vx • (Hᵀ * S⁻¹ * H) := by
    rw [smul_mul_smul_comm, Matrix.one_mul]
    congr 1
    field_simp
  have t4 : ((σ ^ 2)⁻¹ • (Hᵀ * H)) * ((vx ^ 2) • (Hᵀ * S⁻¹ * H)) =
      (vx * (σ ^ 2)⁻¹) • (Hᵀ * H) - vx • (Hᵀ * S⁻¹ * H) := by
    have hassoc : (Hᵀ * H) * (Hᵀ * S⁻¹ * H) = Hᵀ * (H * Hᵀ) * S⁻¹ * H := by
      simp only [Matrix.mul_assoc]
    have hpull : (vx * (σ ^ 2)⁻¹) • (Hᵀ * (vx • (H * Hᵀ)) * S⁻¹ * H) =
        ((σ ^ 2)⁻¹ • (Hᵀ * H)) * ((vx ^ 2) • (Hᵀ * S⁻¹ * H)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← hassoc,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ring
    rw [← hpull, hvxHH, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one]
    have hterm1 : Hᵀ * S * S⁻¹ * H = Hᵀ * H := by
      rw [show Hᵀ * S * S⁻¹ * H = Hᵀ * (S * S⁻¹) * H by simp only [Matrix.mul_assoc],
        hSSinv, Matrix.mul_one]
    rw [hterm1, smul_sub, smul_smul]
    congr 1
    congr 1
    field_simp
  rw [t1, t2, t3, t4]
  abel

/-- **Woodbury posterior mean identity**: for `0 < vx` and `0 < σ`, substituting `(y, σ^2)` into
Module C's LMMSE posterior mean `moduleCPostMeanX` recovers `twoModuleLinearPostMean`. -/
theorem moduleCPostMeanX_id_eq_woodbury {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (y : Fin M → ℝ) {vx σ : ℝ} (hvx : 0 < vx) (hσ : 0 < σ) :
    moduleCPostMeanX H rx y vx (σ ^ 2) = twoModuleLinearPostMean H y σ rx vx := by
  set S : Matrix (Fin M) (Fin M) ℝ := twoModuleLinearInnovCov H σ vx
  have hS : S.PosDef := posDef_twoModuleLinearInnovCov H hσ hvx
  have hSinvS : S⁻¹ * S = 1 :=
    S.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hvx0 : vx ≠ 0 := hvx.ne'
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hvxHH : vx • (H * Hᵀ) = S - (σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
    dsimp [S]
    rw [twoModuleLinearInnovCov_def, add_sub_cancel_left]
  rw [moduleCPostMeanX_def, moduleCCovX_id_eq_woodbury H hvx hσ, twoModuleLinearCovX_def,
    twoModuleLinearPostMean_def, sub_mulVec, mulVec_add, mulVec_add]
  have a1 : (vx • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (vx⁻¹ • rx) = rx := by
    rw [smul_mulVec, mulVec_smul, one_mulVec, smul_smul, mul_inv_cancel₀ hvx0, one_smul]
  have a2 : ((vx ^ 2) • (Hᵀ * S⁻¹ * H)) *ᵥ (vx⁻¹ • rx) =
      vx • (Hᵀ *ᵥ (S⁻¹ *ᵥ (H *ᵥ rx))) := by
    rw [smul_mulVec, mulVec_smul, smul_smul, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    field_simp
  have a3 : (vx • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ ((σ ^ 2)⁻¹ • (Hᵀ *ᵥ y)) =
      (vx * (σ ^ 2)⁻¹) • (Hᵀ *ᵥ y) := by
    rw [smul_mulVec, mulVec_smul, one_mulVec, smul_smul]
  have a4 : ((vx ^ 2) • (Hᵀ * S⁻¹ * H)) *ᵥ ((σ ^ 2)⁻¹ • (Hᵀ *ᵥ y)) =
      (vx * (σ ^ 2)⁻¹) • (Hᵀ *ᵥ y) - vx • (Hᵀ *ᵥ (S⁻¹ *ᵥ y)) := by
    have hmul : (Hᵀ * S⁻¹ * H) *ᵥ (Hᵀ *ᵥ y) = Hᵀ *ᵥ (S⁻¹ *ᵥ ((H * Hᵀ) *ᵥ y)) := by
      simp only [← mulVec_mulVec, Matrix.mul_assoc]
    have hpull : (vx * (σ ^ 2)⁻¹) • (Hᵀ *ᵥ (S⁻¹ *ᵥ ((vx • (H * Hᵀ)) *ᵥ y))) =
        ((vx ^ 2) • (Hᵀ * S⁻¹ * H)) *ᵥ ((σ ^ 2)⁻¹ • (Hᵀ *ᵥ y)) := by
      simp only [smul_mulVec, mulVec_smul, smul_smul, hmul]
      congr 1
      ring
    rw [← hpull, hvxHH, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul]
    have hterm1 : S⁻¹ *ᵥ (S *ᵥ y) = y := by
      rw [mulVec_mulVec, hSinvS, one_mulVec]
    rw [hterm1, mulVec_sub, mulVec_smul, smul_sub, smul_smul]
    congr 1
    congr 1
    field_simp
  rw [a1, a2, a3, a4, mulVec_sub, mulVec_sub, smul_sub]
  abel

/-- **Woodbury posterior variance identity**: for `0 < N`, `0 < vx`, and `0 < σ`,
`moduleCPostVarX H vx (σ^2) = twoModuleLinearPostVar H σ vx`. -/
theorem moduleCPostVarX_id_eq_woodbury {M N : ℕ} (hN : 0 < N) (H : Matrix (Fin M) (Fin N) ℝ)
    {vx σ : ℝ} (hvx : 0 < vx) (hσ : 0 < σ) :
    moduleCPostVarX H vx (σ ^ 2) = twoModuleLinearPostVar H σ vx := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [moduleCPostVarX_def, moduleCCovX_id_eq_woodbury H hvx hσ, twoModuleLinearCovX_def,
    twoModuleLinearPostVar_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  field_simp

/-- **Woodbury Onsager coefficient identity**: for `0 < N`, `0 < vx`, and `0 < σ`,
`moduleCAlphaX H vx (σ^2) = twoModuleLinearAlpha H σ vx`. -/
theorem moduleCAlphaX_id_eq_woodbury {M N : ℕ} (hN : 0 < N) (H : Matrix (Fin M) (Fin N) ℝ)
    {vx σ : ℝ} (hvx : 0 < vx) (hσ : 0 < σ) :
    moduleCAlphaX H vx (σ ^ 2) = twoModuleLinearAlpha H σ vx := by
  rw [moduleCAlphaX_def, moduleCPostVarX_id_eq_woodbury hN H hvx hσ, twoModuleLinearPostVar_def,
    twoModuleLinearAlpha_def]
  have hvx0 : vx ≠ 0 := hvx.ne'
  field_simp

/-- Single-step equivalence of Module C's unclipped $X$-side extrinsic output and the 2-module
SC-VAMP linear observation-module extrinsic output when `0 < N` and `(rw, vw) = (y, σ^2)`. -/
theorem moduleCExtrinsicX_id_eq_twoModule {M N : ℕ} (hN : 0 < N) (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (y : Fin M → ℝ) {vx σ : ℝ} (hvx : 0 < vx) (hσ : 0 < σ) :
    moduleCExtrinsicX H rx y vx (σ ^ 2) = twoModuleLinearExtrinsic H y σ rx vx := by
  rw [moduleCExtrinsicX_def, twoModuleLinearExtrinsic_def,
    moduleCAlphaX_id_eq_woodbury hN H hvx hσ, moduleCPostMeanX_id_eq_woodbury H rx y hvx hσ]
  dsimp only
  rw [extrinsicMean_def, extrinsicVar_def]
  ext i
  · simp [div_eq_inv_mul]
  · rfl

/-- Single-step equivalence of Module C's clipped $X$-side extrinsic output and the 2-module
SC-VAMP clipped linear observation-module extrinsic output when `0 < N` and `(rw, vw) = (y, σ^2)`.
-/
theorem moduleCExtrinsicXClipped_id_eq_twoModule {M N : ℕ} (hN : 0 < N)
    (H : Matrix (Fin M) (Fin N) ℝ) (rx : Fin N → ℝ) (y : Fin M → ℝ)
    {vx σ : ℝ} (hvx : 0 < vx) (hσ : 0 < σ) (eps : ℝ) :
    moduleCExtrinsicXClipped H rx y vx (σ ^ 2) eps =
      twoModuleLinearExtrinsicClipped H y σ rx vx eps := by
  rw [moduleCExtrinsicXClipped_def, twoModuleLinearExtrinsicClipped_def,
    moduleCAlphaX_id_eq_woodbury hN H hvx hσ, moduleCPostMeanX_id_eq_woodbury H rx y hvx hσ]
  dsimp only
  rw [extrinsicMean_def, extrinsicVar_def]
  ext i
  · simp [div_eq_inv_mul]
  · rfl

/-- **Multi-iteration reduction of unclipped 3-module SC-VAMP to 2-module SC-VAMP for $f =
\mathrm{id}$ (Section III-B2, lines 352--355)**: when $f = \mathrm{id}$, `H ≠ 0`, `0 < σ`, and the
$X$-side variance trajectory stays strictly positive up to step `T`, Module A produces constant
extrinsic output `(y, σ^2)` at every step and the 3-module iteration coincides identically with
`twoModuleLinearRun`. -/
theorem scvampRunUnclipped_id_eq_twoModule {J M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {H : Matrix (Fin M) (Fin N) ℝ} (hH : H ≠ 0) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (T : ℕ)
    (hvxPos : ∀ t < T, 0 < (twoModuleLinearRun H code y σ numBpIter t).2) :
    ∀ t ≤ T,
      (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter t).rw = y ∧
      (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter t).vw = σ ^ 2 ∧
      ((scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter t).rx,
       (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter t).vx) =
        twoModuleLinearRun H code y σ numBpIter t := by
  have hM : 0 < M := by
    by_contra hM0
    rw [not_lt, Nat.le_zero] at hM0
    subst hM0
    exact hH (Matrix.ext fun i _ ↦ Fin.elim0 i)
  have hN : 0 < N := by
    by_contra hN0
    rw [not_lt, Nat.le_zero] at hN0
    subst hN0
    exact hH (Matrix.ext fun _ j ↦ Fin.elim0 j)
  intro t ht
  induction t with
  | zero =>
    simp [scvampRunUnclipped_zero, scvampInit, componentwiseChannel_noiseStd,
      twoModuleLinearRun_zero]
  | succ k ih =>
    obtain ⟨hrw, hvw, hrxvx⟩ := ih (Nat.le_of_succ_le ht)
    have hrx : (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rx =
        (twoModuleLinearRun H code y σ numBpIter k).1 :=
      congrArg Prod.fst hrxvx
    have hvx_eq : (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vx =
        (twoModuleLinearRun H code y σ numBpIter k).2 :=
      congrArg Prod.snd hrxvx
    have hvx_k : 0 < (twoModuleLinearRun H code y σ numBpIter k).2 := hvxPos k ht
    have hvwC : 0 < (moduleCExtrinsicW H
        (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rx
        (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rw
        (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vx
        (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vw).2 := by
      rw [hrw, hvw]
      exact moduleCExtrinsicW_var_pos hH _ y (hvx_eq ▸ hvx_k) (sq_pos_of_pos hσ)
    have hmodA : moduleAExtrinsic (componentwiseChannel id σ)
        (moduleCExtrinsicW H
          (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rx
          (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rw
          (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vx
          (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vw).1
        y
        (moduleCExtrinsicW H
          (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rx
          (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rw
          (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vx
          (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vw).2 =
        (y, σ ^ 2) :=
      moduleAExtrinsic_id hM hσ _ y hvwC
    have hmodC : moduleCExtrinsicX H
        (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rx
        (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).rw
        (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vx
        (scvampRunUnclipped (componentwiseChannel id σ) H code y numBpIter k).vw =
        twoModuleLinearExtrinsic H y σ
          (twoModuleLinearRun H code y σ numBpIter k).1
          (twoModuleLinearRun H code y σ numBpIter k).2 := by
      rw [hrx, hrw, hvx_eq, hvw]
      exact moduleCExtrinsicX_id_eq_twoModule hN H _ y hvx_k hσ
    refine ⟨?_, ?_, ?_⟩
    · simp [scvampRunUnclipped_succ, scvampStepUnclipped_def, hmodA]
    · simp [scvampRunUnclipped_succ, scvampStepUnclipped_def, hmodA]
    · simp [scvampRunUnclipped_succ, scvampStepUnclipped_def, twoModuleLinearRun_succ,
        moduleBExtrinsic_def, hmodC]

/-- **Multi-iteration reduction of clipped 3-module SC-VAMP to clipped 2-module SC-VAMP for
$f = \mathrm{id}$**: whenever `0 < M`, `0 < N`, `0 < σ`, `0 < eps < 1 / 2`, and the Module A
Onsager coefficient stays inside `[eps, 1 - eps]` for all steps `t < T`, the clipped 3-module
SC-VAMP trajectory maintains `(rw, vw) = (y, σ^2)` and matches `twoModuleLinearRunClipped` at every
step `t ≤ T`. -/
theorem scvampRun_id_eq_twoModule_of_alpha_mem {J M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N)
    (y : Fin M → ℝ) (numBpIter : ℕ) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (T : ℕ)
    (hclipA : ∀ t < T,
      let st := twoModuleLinearRunClipped H code y σ numBpIter eps t
      let vwCOut := (moduleCExtrinsicWClipped H st.1 y st.2 (σ ^ 2) eps).2
      σ ^ 2 / (vwCOut + σ ^ 2) ∈ Set.Icc eps (1 - eps)) :
    ∀ t ≤ T,
      (scvampRun (componentwiseChannel id σ) H code y numBpIter eps t).rw = y ∧
      (scvampRun (componentwiseChannel id σ) H code y numBpIter eps t).vw = σ ^ 2 ∧
      ((scvampRun (componentwiseChannel id σ) H code y numBpIter eps t).rx,
       (scvampRun (componentwiseChannel id σ) H code y numBpIter eps t).vx) =
        twoModuleLinearRunClipped H code y σ numBpIter eps t := by
  intro t ht
  induction t with
  | zero =>
    simp [scvampRun_zero, scvampInit, componentwiseChannel_noiseStd,
      twoModuleLinearRunClipped_zero]
  | succ k ih =>
    obtain ⟨hrw, hvw, hrxvx⟩ := ih (Nat.le_of_succ_le ht)
    have hrx : (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rx =
        (twoModuleLinearRunClipped H code y σ numBpIter eps k).1 :=
      congrArg Prod.fst hrxvx
    have hvx_eq : (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vx =
        (twoModuleLinearRunClipped H code y σ numBpIter eps k).2 :=
      congrArg Prod.snd hrxvx
    have hvx_k : 0 < (twoModuleLinearRunClipped H code y σ numBpIter eps k).2 :=
      hvx_eq ▸ (scvampRun_var_pos (componentwiseChannel id σ) hσ H code y numBpIter
        heps0 heps1 k).1
    have hvwC : 0 < (moduleCExtrinsicWClipped H
        (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rx
        (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rw
        (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vx
        (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vw eps).2 :=
      moduleCExtrinsicWClipped_var_pos H _ _ _ (hvw ▸ sq_pos_of_pos hσ) heps0 heps1.le
    have hmemA : moduleAAlpha (componentwiseChannel id σ)
        (moduleCExtrinsicWClipped H
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rx
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rw
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vx
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vw eps).1
        y
        (moduleCExtrinsicWClipped H
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rx
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rw
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vx
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vw eps).2 ∈
        Set.Icc eps (1 - eps) := by
      rw [moduleAAlpha_id hM hσ _ y hvwC, hrx, hrw, hvx_eq, hvw]
      exact hclipA k ht
    have hmodA : moduleAExtrinsicClipped (componentwiseChannel id σ)
        (moduleCExtrinsicWClipped H
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rx
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rw
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vx
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vw eps).1
        y
        (moduleCExtrinsicWClipped H
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rx
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rw
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vx
          (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vw eps).2
        eps = (y, σ ^ 2) := by
      rw [moduleAExtrinsicClipped_def, clipOnsager_eq_self hmemA, ← moduleAExtrinsic_def]
      exact moduleAExtrinsic_id hM hσ _ y hvwC
    have hmodC : moduleCExtrinsicXClipped H
        (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rx
        (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).rw
        (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vx
        (scvampRun (componentwiseChannel id σ) H code y numBpIter eps k).vw eps =
        twoModuleLinearExtrinsicClipped H y σ
          (twoModuleLinearRunClipped H code y σ numBpIter eps k).1
          (twoModuleLinearRunClipped H code y σ numBpIter eps k).2 eps := by
      rw [hrx, hrw, hvx_eq, hvw]
      exact moduleCExtrinsicXClipped_id_eq_twoModule hN H _ y hvx_k hσ eps
    refine ⟨?_, ?_, ?_⟩
    · simp [scvampRun_succ, scvampStep_def, hmodA]
    · simp [scvampRun_succ, scvampStep_def, hmodA]
    · simp [scvampRun_succ, scvampStep_def, twoModuleLinearRunClipped_succ,
        moduleBExtrinsicClipped_def, hmodC]

end ReductionToTwoModule

/-! ### 3. Onsager Ablation and LLR-Turbo Baselines (Section IV-A) -/

section OnsagerAblationAndTurbo

/-- One outer iteration of the `No Onsager` ablation baseline (Section IV-A, line 394):
posterior means and variances are passed directly between modules without extrinsic subtraction. -/
noncomputable def noOnsagerStep {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (msg : SCVAMPMessages M N) : SCVAMPMessages M N :=
  let rxC := moduleCPostMeanX H msg.rx msg.rw msg.vx msg.vw
  let vxC := moduleCPostVarX H msg.vx msg.vw
  let rwC := moduleCPostMeanW H msg.rx msg.rw msg.vx msg.vw
  let vwC := moduleCPostVarW H msg.vx msg.vw
  let rxB := moduleBPostMean code rxC vxC numBpIter
  let vxB := moduleBPostVar rxB
  let rwA := moduleAPostMean ch rwC y vwC
  let vwA := moduleAPostVar ch rwC y vwC
  ⟨rxB, vxB, rwA, vwA⟩

/-- Unfolding equation for `noOnsagerStep`. -/
@[grind =]
theorem noOnsagerStep_def {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (msg : SCVAMPMessages M N) :
    noOnsagerStep ch H code y numBpIter msg =
      let rxC := moduleCPostMeanX H msg.rx msg.rw msg.vx msg.vw
      let vxC := moduleCPostVarX H msg.vx msg.vw
      let rwC := moduleCPostMeanW H msg.rx msg.rw msg.vx msg.vw
      let vwC := moduleCPostVarW H msg.vx msg.vw
      let rxB := moduleBPostMean code rxC vxC numBpIter
      let vxB := moduleBPostVar rxB
      let rwA := moduleAPostMean ch rwC y vwC
      let vwA := moduleAPostVar ch rwC y vwC
      ⟨rxB, vxB, rwA, vwA⟩ :=
  rfl

/-- Execute `t` outer iterations of the `No Onsager` baseline starting from
`scvampInit y ch.noiseStd`. -/
noncomputable def noOnsagerRun {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) : ℕ → SCVAMPMessages M N
  | 0 => scvampInit y ch.noiseStd
  | t + 1 => noOnsagerStep ch H code y numBpIter (noOnsagerRun ch H code y numBpIter t)

@[simp]
theorem noOnsagerRun_zero {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) :
    noOnsagerRun ch H code y numBpIter 0 = scvampInit y ch.noiseStd :=
  rfl

@[simp]
theorem noOnsagerRun_succ {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (t : ℕ) :
    noOnsagerRun ch H code y numBpIter (t + 1) =
      noOnsagerStep ch H code y numBpIter (noOnsagerRun ch H code y numBpIter t) :=
  rfl

/-- **Double-counting of precision in `No Onsager` (Section IV-A, line 409)**: when $f =
\mathrm{id}$, passing Module A's posterior variance directly without Onsager subtraction yields
`vw_post = (vwIn * σ^2) / (vwIn + σ^2)`, so the precision `(vw_post)⁻¹ = vwIn⁻¹ + (σ^2)⁻¹`
accumulates the observation precision on top of the incoming precision and strictly shrinks the
variance below `min vwIn (σ^2)`, unlike SC-VAMP's constant `(y, σ^2)`. -/
theorem noOnsager_moduleA_id_precision {M : ℕ} (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ)
    (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    let vwPost := moduleAPostVar (componentwiseChannel id σ) rwIn y vwIn
    vwPost = (vwIn * σ ^ 2) / (vwIn + σ ^ 2) ∧
    vwPost⁻¹ = vwIn⁻¹ + (σ ^ 2)⁻¹ ∧
    vwPost < vwIn ∧ vwPost < σ ^ 2 := by
  dsimp only
  have hval := moduleAPostVar_id hM hσ rwIn y hvw
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hden : 0 < vwIn + σ ^ 2 := add_pos hvw hσ2
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [hval]
    field_simp [hvw.ne', hσ2.ne', hden.ne']
    ring
  · rw [hval, div_lt_iff₀ hden]
    nlinarith
  · rw [hval, div_lt_iff₀ hden]
    nlinarith

/-- Module B extrinsic output in the classical `LLR Turbo` baseline (Section IV-A, line 395):
subtracts incoming LLRs coordinatewise (`L_ext = L_app - L_in`) and converts to BPSK posterior
mean and average symbol variance. -/
noncomputable def llrTurboModuleBExtrinsic {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) : (Fin N → ℝ) × ℝ :=
  let lExt := llrTurboExtrinsicLLR code (bpskInputLLR rxIn vxIn) numIter
  let xExt := bpskPostMeanFromLLR lExt
  (xExt, moduleBPostVar xExt)

/-- Unfolding equation for `llrTurboModuleBExtrinsic`. -/
@[grind =]
theorem llrTurboModuleBExtrinsic_def {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) :
    llrTurboModuleBExtrinsic code rxIn vxIn numIter =
      let lExt := llrTurboExtrinsicLLR code (bpskInputLLR rxIn vxIn) numIter
      let xExt := bpskPostMeanFromLLR lExt
      (xExt, moduleBPostVar xExt) :=
  rfl

/-- Coordinatewise characterization of the extrinsic mean in `llrTurboModuleBExtrinsic`. -/
theorem llrTurboModuleBExtrinsic_mean_eq {J N : ℕ} (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) (i : Fin N) :
    (llrTurboModuleBExtrinsic code rxIn vxIn numIter).1 i =
      Real.tanh ((bpPosteriorLLR code (bpskInputLLR rxIn vxIn) numIter i -
        bpskInputLLR rxIn vxIn i) / 2) :=
  rfl

/-- Strict positivity of the extrinsic variance produced by `llrTurboModuleBExtrinsic` for `0 < N`.
-/
theorem llrTurboModuleBExtrinsic_var_pos {J N : ℕ} (hN : 0 < N) (code : ParityCheckCode J N)
    (rxIn : Fin N → ℝ) (vxIn : ℝ) (numIter : ℕ) :
    0 < (llrTurboModuleBExtrinsic code rxIn vxIn numIter).2 :=
  moduleBPostVar_pos hN _

/-- One outer iteration of the `LLR Turbo` baseline (Section IV-A, line 395): Modules C and A
use Onsager correction while Module B uses classical LLR subtraction `L_ext = L_app - L_in`. -/
noncomputable def llrTurboStep {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (msg : SCVAMPMessages M N) : SCVAMPMessages M N :=
  let xCOut := moduleCExtrinsicXClipped H msg.rx msg.rw msg.vx msg.vw eps
  let wCOut := moduleCExtrinsicWClipped H msg.rx msg.rw msg.vx msg.vw eps
  let xBOut := llrTurboModuleBExtrinsic code xCOut.1 xCOut.2 numBpIter
  let wAOut := moduleAExtrinsicClipped ch wCOut.1 y wCOut.2 eps
  ⟨xBOut.1, xBOut.2, wAOut.1, wAOut.2⟩

/-- Unfolding equation for `llrTurboStep`. -/
@[grind =]
theorem llrTurboStep_def {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (msg : SCVAMPMessages M N) :
    llrTurboStep ch H code y numBpIter eps msg =
      let xCOut := moduleCExtrinsicXClipped H msg.rx msg.rw msg.vx msg.vw eps
      let wCOut := moduleCExtrinsicWClipped H msg.rx msg.rw msg.vx msg.vw eps
      let xBOut := llrTurboModuleBExtrinsic code xCOut.1 xCOut.2 numBpIter
      let wAOut := moduleAExtrinsicClipped ch wCOut.1 y wCOut.2 eps
      ⟨xBOut.1, xBOut.2, wAOut.1, wAOut.2⟩ :=
  rfl

/-- Execute `t` outer iterations of the `LLR Turbo` baseline starting from
`scvampInit y ch.noiseStd`. -/
noncomputable def llrTurboRun {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) : ℕ → SCVAMPMessages M N
  | 0 => scvampInit y ch.noiseStd
  | t + 1 => llrTurboStep ch H code y numBpIter eps (llrTurboRun ch H code y numBpIter eps t)

@[simp]
theorem llrTurboRun_zero {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) :
    llrTurboRun ch H code y numBpIter eps 0 = scvampInit y ch.noiseStd :=
  rfl

@[simp]
theorem llrTurboRun_succ {J M N : ℕ} (ch : NonlinearChannel M)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) (eps : ℝ) (t : ℕ) :
    llrTurboRun ch H code y numBpIter eps (t + 1) =
      llrTurboStep ch H code y numBpIter eps (llrTurboRun ch H code y numBpIter eps t) :=
  rfl

end OnsagerAblationAndTurbo

/-! ### 4. Hyperbolic Tangent Channel ($f = \tanh$) and Block-Diagonal Reduction (Section IV-B) -/

section HyperbolicTangentAndBlockDiagonal

private lemma continuous_tanh_real : Continuous Real.tanh :=
  (Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').congr
    fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm

/-- Hyperbolic tangent nonlinear AWGN channel `y = tanh(H x) + z` (Section IV-B, line 428). -/
noncomputable def tanhChannel (M : ℕ) (σ : ℝ) : NonlinearChannel M :=
  componentwiseChannel Real.tanh σ

@[simp]
theorem tanhChannel_nonlinearity (M : ℕ) (σ : ℝ) (w : Fin M → ℝ) (m : Fin M) :
    (tanhChannel M σ).nonlinearity w m = Real.tanh (w m) :=
  rfl

@[simp]
theorem tanhChannel_noiseStd (M : ℕ) (σ : ℝ) :
    (tanhChannel M σ).noiseStd = σ :=
  rfl

/-- Strict positivity of the Module A partition function for the `tanh` channel whenever `0 < σ`
and `0 < vwIn`. -/
theorem moduleAPartitionZ_tanh_pos (M : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    0 < moduleAPartitionZ (tanhChannel M σ) rwIn y vwIn :=
  moduleAPartitionZ_pos (tanhChannel M σ)
    (measurable_pi_iff.mpr fun m ↦ continuous_tanh_real.measurable.comp (measurable_pi_apply m))
    hσ rwIn y hvw

/-- Convergence of the `Q`-point Gauss--Hermite Module A extrinsic output to the exact-integral
Module A extrinsic output as `Q → ∞` for the `f = tanh` channel (Section IV-B, line 429). -/
theorem tendsto_ghModuleAExtrinsicClipped_tanh {M : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (rwIn y : Fin M → ℝ) {vwIn eps : ℝ} (hvw : 0 < vwIn)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    Tendsto (fun Q : ℕ ↦ ghModuleAExtrinsicClipped Q Real.tanh σ rwIn y vwIn eps)
      atTop (nhds (moduleAExtrinsicClipped (tanhChannel M σ) rwIn y vwIn eps)) :=
  tendsto_ghModuleAExtrinsicClipped continuous_tanh_real hσ rwIn y hvw heps0 heps1

/-- All-iteration strict variance positivity for `Q`-point Gauss--Hermite 3-module SC-VAMP on the
`tanh` channel (including `Q = 50` in Section IV-B, line 429). -/
theorem ghScvampRun_tanh_var_pos {J M N : ℕ} (Q : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (H : Matrix (Fin M) (Fin N) ℝ) (code : ParityCheckCode J N) (y : Fin M → ℝ)
    (numBpIter : ℕ) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    ∀ t : ℕ, 0 < (ghScvampRun Q Real.tanh σ H code y numBpIter eps t).vx ∧
      0 < (ghScvampRun Q Real.tanh σ H code y numBpIter eps t).vw :=
  ghScvampRun_var_pos Q Real.tanh hσ H code y numBpIter heps0 heps1

/-- Extract the `b`-th block slice `Fin k → ℝ` from a concatenated vector `Fin (B * k) → ℝ`. -/
def blockSliceVec {B k : ℕ} (v : Fin (B * k) → ℝ) (b : Fin B) : Fin k → ℝ :=
  fun i ↦ v (finProdFinEquiv (b, i))

@[simp]
theorem blockSliceVec_apply {B k : ℕ} (v : Fin (B * k) → ℝ) (b : Fin B) (i : Fin k) :
    blockSliceVec v b i = v (finProdFinEquiv (b, i)) :=
  rfl

/-- Replicate a single-block vector `v : Fin k → ℝ` across all `B` blocks in `Fin (B * k) → ℝ`. -/
def blockRepVec {B k : ℕ} (v : Fin k → ℝ) : Fin (B * k) → ℝ :=
  fun idx ↦ v (finProdFinEquiv.symm idx).2

@[simp]
theorem blockRepVec_apply {B k : ℕ} (v : Fin k → ℝ) (b : Fin B) (i : Fin k) :
    blockRepVec v (finProdFinEquiv (b, i)) = v i := by
  simp [blockRepVec]

@[simp]
theorem blockSliceVec_blockRepVec {B k : ℕ} (v : Fin k → ℝ) (b : Fin B) :
    blockSliceVec (blockRepVec v) b = v := by
  ext i
  simp

/-- **Block-by-block decoupling of Module C $X$-side posterior mean (Section IV-B, line 434)**:
for any block-diagonal matrix `blockDiagChannelFin B Hb` and arbitrary incoming vectors
`rx : Fin (B * n) → ℝ` and `rw : Fin (B * m) → ℝ`, the `b`-th block slice of `moduleCPostMeanX`
equals `moduleCPostMeanX Hb` applied to the `b`-th block slices of `rx` and `rw` (using only the
single `n × n` covariance `moduleCCovX Hb vx vw`). -/
theorem moduleCPostMeanX_blockDiag_blockSlice (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    (rx : Fin (B * n) → ℝ) (rw : Fin (B * m) → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw)
    (b : Fin B) :
    blockSliceVec (moduleCPostMeanX (blockDiagChannelFin B Hb) rx rw vx vw) b =
      moduleCPostMeanX Hb (blockSliceVec rx b) (blockSliceVec rw b) vx vw :=
  moduleCPostMeanX_blockDiag B Hb rx rw hvx hvw b

/-- **Block-by-block decoupling of Module C $W$-side posterior mean (Section IV-B, line 434)**:
for any block-diagonal matrix `blockDiagChannelFin B Hb` and arbitrary incoming vectors `rx`, `rw`,
the `b`-th block slice of `moduleCPostMeanW` equals `moduleCPostMeanW Hb` applied to the `b`-th
block slices of `rx` and `rw`. -/
theorem moduleCPostMeanW_blockDiag_blockSlice (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    (rx : Fin (B * n) → ℝ) (rw : Fin (B * m) → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw)
    (b : Fin B) :
    blockSliceVec (moduleCPostMeanW (blockDiagChannelFin B Hb) rx rw vx vw) b =
      moduleCPostMeanW Hb (blockSliceVec rx b) (blockSliceVec rw b) vx vw := by
  ext j
  rw [blockSliceVec_apply, moduleCPostMeanW_def, moduleCPostMeanW_def]
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := B) (n := n)), Fintype.sum_prod_type,
    Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [blockDiagChannelFin_apply B Hb b j b i]
    simp only [↓reduceIte]
    have hslice := congrFun (moduleCPostMeanX_blockDiag B Hb rx rw hvx hvw b) i
    exact congrArg (Hb j i * ·) hslice
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [blockDiagChannelFin_apply B Hb b j b' i]
    simp [hb'.symm]
  · simp

/-- **Block-by-block decoupling of Module C clipped $X$-side extrinsic output**: for `0 < B`,
`0 < vx`, and `0 < vw`, each block `b : Fin B` of `moduleCExtrinsicXClipped` on
`blockDiagChannelFin B Hb` matches `moduleCExtrinsicXClipped Hb` on the `b`-th block slices,
requiring only a single `n × n` matrix inversion per outer iteration. -/
theorem moduleCExtrinsicXClipped_blockDiag_blockSlice {B : ℕ} (hB : 0 < B) {m n : ℕ}
    (Hb : Matrix (Fin m) (Fin n) ℝ) (rx : Fin (B * n) → ℝ) (rw : Fin (B * m) → ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) (eps : ℝ) (b : Fin B) :
    blockSliceVec (moduleCExtrinsicXClipped (blockDiagChannelFin B Hb) rx rw vx vw eps).1 b =
      (moduleCExtrinsicXClipped Hb (blockSliceVec rx b) (blockSliceVec rw b) vx vw eps).1 ∧
    (moduleCExtrinsicXClipped (blockDiagChannelFin B Hb) rx rw vx vw eps).2 =
      (moduleCExtrinsicXClipped Hb (blockSliceVec rx b) (blockSliceVec rw b) vx vw eps).2 := by
  have hα : moduleCAlphaX (blockDiagChannelFin B Hb) vx vw = moduleCAlphaX Hb vx vw :=
    moduleCAlphaX_blockDiag hB Hb hvx hvw
  refine ⟨?_, ?_⟩
  · ext i
    simp only [blockSliceVec_apply, moduleCExtrinsicXClipped_def, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [hα, congrFun (moduleCPostMeanX_blockDiag B Hb rx rw hvx hvw b) i]
    rfl
  · simp [moduleCExtrinsicXClipped_def, hα]

/-- **Block-by-block decoupling of Module C clipped $W$-side extrinsic output**: for `0 < B`,
`0 < vx`, and `0 < vw`, each block `b : Fin B` of `moduleCExtrinsicWClipped` on
`blockDiagChannelFin B Hb` matches `moduleCExtrinsicWClipped Hb` on the `b`-th block slices. -/
theorem moduleCExtrinsicWClipped_blockDiag_blockSlice {B : ℕ} (hB : 0 < B) {m n : ℕ}
    (Hb : Matrix (Fin m) (Fin n) ℝ) (rx : Fin (B * n) → ℝ) (rw : Fin (B * m) → ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) (eps : ℝ) (b : Fin B) :
    blockSliceVec (moduleCExtrinsicWClipped (blockDiagChannelFin B Hb) rx rw vx vw eps).1 b =
      (moduleCExtrinsicWClipped Hb (blockSliceVec rx b) (blockSliceVec rw b) vx vw eps).1 ∧
    (moduleCExtrinsicWClipped (blockDiagChannelFin B Hb) rx rw vx vw eps).2 =
      (moduleCExtrinsicWClipped Hb (blockSliceVec rx b) (blockSliceVec rw b) vx vw eps).2 := by
  have hα : moduleCAlphaW (blockDiagChannelFin B Hb) vx vw = moduleCAlphaW Hb vx vw :=
    moduleCAlphaW_blockDiag hB Hb hvx hvw
  refine ⟨?_, ?_⟩
  · ext j
    simp only [blockSliceVec_apply, moduleCExtrinsicWClipped_def, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    have hμ := congrFun (moduleCPostMeanW_blockDiag_blockSlice B Hb rx rw hvx hvw b) j
    rw [blockSliceVec_apply] at hμ
    rw [hα, hμ]
  · simp [moduleCExtrinsicWClipped_def, hα]

/-- Preservation of block replication under Module C's clipped $X$-side extrinsic update for a
block-diagonal channel `blockDiagChannelFin B Hb`. -/
theorem moduleCExtrinsicXClipped_blockDiag_rep {B : ℕ} (hB : 0 < B) {m n : ℕ}
    (Hb : Matrix (Fin m) (Fin n) ℝ) (rxb : Fin n → ℝ) (rwb : Fin m → ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) (eps : ℝ) :
    moduleCExtrinsicXClipped (blockDiagChannelFin B Hb)
        (blockRepVec rxb) (blockRepVec rwb) vx vw eps =
      (blockRepVec (moduleCExtrinsicXClipped Hb rxb rwb vx vw eps).1,
       (moduleCExtrinsicXClipped Hb rxb rwb vx vw eps).2) := by
  ext idx
  · obtain ⟨b, i, rfl⟩ : ∃ b i, finProdFinEquiv (b, i) = idx :=
      ⟨(finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2,
        Equiv.apply_symm_apply _ _⟩
    have h := (moduleCExtrinsicXClipped_blockDiag_blockSlice hB Hb
      (blockRepVec rxb) (blockRepVec rwb) hvx hvw eps b).1
    simpa using congrFun h i
  · simpa using (moduleCExtrinsicXClipped_blockDiag_blockSlice hB Hb
      (blockRepVec rxb) (blockRepVec rwb) hvx hvw eps ⟨0, hB⟩).2

/-- Preservation of block replication under Module C's clipped $W$-side extrinsic update for a
block-diagonal channel `blockDiagChannelFin B Hb`. -/
theorem moduleCExtrinsicWClipped_blockDiag_rep {B : ℕ} (hB : 0 < B) {m n : ℕ}
    (Hb : Matrix (Fin m) (Fin n) ℝ) (rxb : Fin n → ℝ) (rwb : Fin m → ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) (eps : ℝ) :
    moduleCExtrinsicWClipped (blockDiagChannelFin B Hb)
        (blockRepVec rxb) (blockRepVec rwb) vx vw eps =
      (blockRepVec (moduleCExtrinsicWClipped Hb rxb rwb vx vw eps).1,
       (moduleCExtrinsicWClipped Hb rxb rwb vx vw eps).2) := by
  ext idx
  · obtain ⟨b, j, rfl⟩ : ∃ b j, finProdFinEquiv (b, j) = idx :=
      ⟨(finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2,
        Equiv.apply_symm_apply _ _⟩
    have h := (moduleCExtrinsicWClipped_blockDiag_blockSlice hB Hb
      (blockRepVec rxb) (blockRepVec rwb) hvx hvw eps b).1
    simpa using congrFun h j
  · simpa using (moduleCExtrinsicWClipped_blockDiag_blockSlice hB Hb
      (blockRepVec rxb) (blockRepVec rwb) hvx hvw eps ⟨0, hB⟩).2

/-- **End-to-end intended-domain benchmark witness**: instantiating 3-module SC-VAMP with `Q = 50`
Gauss--Hermite quadrature, `T = 20` outer iterations, `20` BP inner iterations, Onsager clipping
`defaultOnsagerEps = 10⁻⁶`, a block-diagonal `6 × 6` channel (`2` blocks of `3 × 3`), the `tanh`
nonlinearity (`σ = 1/2`, `SNR = 4`), and the rate-1/2 parity-check code `concreteRateHalfCode`
yields strictly positive variances across all 20 outer iterations, valid BPSK hard decisions, and
exact `MSE = 4 · BER` on `concreteCodeword`. -/
theorem concreteTanhBlockChannel_scvamp_valid
    (Hb : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 6 → ℝ) :
    let H : Matrix (Fin 6) (Fin 6) ℝ := blockDiagChannelFin 2 Hb
    let ch := tanhChannel 6 (1 / 2)
    let trajExact := scvampRun ch H concreteRateHalfCode y 20 defaultOnsagerEps
    let trajGH := ghScvampRun 50 Real.tanh (1 / 2) H concreteRateHalfCode y 20 defaultOnsagerEps
    let xhat := scvampHardDecision ch H concreteRateHalfCode y 20 defaultOnsagerEps 20
    (∀ t ≤ 20, 0 < (trajExact t).vx ∧ 0 < (trajExact t).vw) ∧
    (∀ t ≤ 20, 0 < (trajGH t).vx ∧ 0 < (trajGH t).vw) ∧
    IsBpskVec xhat ∧
    meanSquaredError xhat concreteCodeword = 4 * bitErrorRate xhat concreteCodeword := by
  dsimp only
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨fun t _ ↦ scvampRun_var_pos (tanhChannel 6 (1 / 2)) hσ (blockDiagChannelFin 2 Hb)
      concreteRateHalfCode y 20 defaultOnsagerEps_pos defaultOnsagerEps_lt_half t,
    fun t _ ↦ ghScvampRun_tanh_var_pos 50 hσ (blockDiagChannelFin 2 Hb)
      concreteRateHalfCode y 20 defaultOnsagerEps_pos defaultOnsagerEps_lt_half t,
    isBpskVec_scvampHardDecision (tanhChannel 6 (1 / 2)) (blockDiagChannelFin 2 Hb)
      concreteRateHalfCode y 20 defaultOnsagerEps 20,
    meanSquaredError_scvampHardDecision (tanhChannel 6 (1 / 2)) (blockDiagChannelFin 2 Hb)
      concreteRateHalfCode y 20 defaultOnsagerEps 20 isCodeword_concreteCodeword.1⟩

end HyperbolicTangentAndBlockDiagonal

end Papers.arxiv_2604_19061
