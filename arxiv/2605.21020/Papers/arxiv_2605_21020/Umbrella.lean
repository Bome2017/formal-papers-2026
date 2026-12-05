module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziang Liu, Zheyu Wu, Bruno Clerckx,
   "Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing: Transmit Beamforming
   Design and DoA Estimation", arXiv:2605.21020 (v1), https://arxiv.org/abs/2605.21020v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21020.ArraySteering
public import Papers.arxiv_2605_21020.BeamformingOptimization
public import Papers.arxiv_2605_21020.FisherCrb
public import Papers.arxiv_2605_21020.MilacNetwork
public import Papers.arxiv_2605_21020.ReceiverDoa

/-!
# MiLAC-Aided MIMO Radar Sensing: Transmit Beamforming Design and DoA Estimation

Formalization of Ziang Liu, Zheyu Wu, and Bruno Clerckx, *"Microwave Linear Analog Computer
(MiLAC)-Aided MIMO Radar Sensing: Transmit Beamforming Design and DoA Estimation"*,
`arXiv:2605.21020v1` (2026), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Overview and module structure

* `Papers.arxiv_2605_21020.ArraySteering` — **Uniform planar array geometry, steering vectors,
  and Fisher derivative matrices (Section II-A and Appendix A)**:
  wavenumber $\kappa = 2\pi / \lambda$, electrical angles $\psi_{x,k}, \psi_{y,k}$, 1-indexed
  ceiling/remainder array coordinates `(gridCoordX, gridCoordY)` and their bijection with
  0-indexed `Fin Ny × Fin Nx`, 1D and 2D Kronecker steering vectors
  $\boldsymbol{a}(\psi_x, \psi_y) = \boldsymbol{a}_y(\psi_y) \otimes \boldsymbol{a}_x(\psi_x)$,
  per-target and composite round-trip steering matrices $\mathbf{A}_k$ and $\mathbf{A}$, and
  Appendix A Kronecker derivative identities and `HasDerivAt` theorems with respect to electrical
  angles $(\psi_x, \psi_y)$ and physical angles $(\vartheta, \varphi)$.
* `Papers.arxiv_2605_21020.MilacNetwork` — **Multiport MiLAC network model, beamforming feasible
  sets, and transmit covariance equivalence (Sections II-B, II-C, II-D, and III-B)**:
  admittance-to-scattering Cayley transform $\boldsymbol{\Theta} = (\mathbf{I} + Z_0\mathbf{Y})^{-1}
  (\mathbf{I} - Z_0\mathbf{Y})$, reciprocity ($\boldsymbol{\Theta} = \boldsymbol{\Theta}^\top$) and
  losslessness ($\boldsymbol{\Theta}^H \boldsymbol{\Theta} = \mathbf{I}$) equivalences, transfer
  matrix extraction $\mathbf{F}_{\mathsf{MiLAC}} = \frac{1}{2}[\boldsymbol{\Theta}]_{M+1:M+N, 1:M}$,
  anti-diagonal symmetric unitary block construction, the scattering-matrix, contraction, and
  Gram-LMI transmit beamforming feasible sets (`milacBeamformingSetScattering`,
  `milacBeamformingSetContraction`, `milacBeamformingSet`) and their inclusion/equality proofs,
  the digital beamforming set `digitalBeamformingSet`, the receiver MiLAC feasible set
  `rxMilacFeasibleSet`, equality of the MiLAC and digital transmit covariance sets
  $\mathcal{R}_{\mathsf{MiLAC}} = \mathcal{R}_{\mathsf{Digital}} = \{\mathbf{R}_x \succeq \mathbf{0}
  \mid \mathrm{tr}(\mathbf{R}_x) \le P_T\}$, and column-orthogonality of full-power MiLAC
  beamformers ($\mathcal{W}_{\mathsf{MiLAC}} \subsetneq \mathcal{W}_{\mathsf{Digital}}$).
* `Papers.arxiv_2605_21020.FisherCrb` — **Multi-target radar signal model, Fisher information
  matrix, and CRB equivalence (Sections II-A, II-D, III-A, and III-B)**:
  RF-chain source signal $\mathbf{C} = \mathrm{diag}(\mathbf{p})^{1/2}\mathbf{S}$, transmitted
  signal $\mathbf{X} = \mathbf{F}_{\mathsf{MiLAC}}\mathbf{C}$, orthogonal waveform condition
  $\mathbf{S}\mathbf{S}^H = L\mathbf{I}$, received UPA signal $\mathbf{R}$ and receiver MiLAC
  output $\mathbf{Z} = \mathbf{V}_{\mathsf{MiLAC}}\mathbf{R}$, noise-free signal derivatives with
  respect to the $4K$ target parameters $\boldsymbol{\xi} = [\boldsymbol{\theta}^\top,
  \boldsymbol{\alpha}^\top]^\top$, raw-observation FIM (`fimFromSignal`) and transmit-covariance
  trace FIM (`fimFromCov`) together with their fundamental equality under
  $\mathbf{S}\mathbf{S}^H = L\mathbf{I}$, block structure, symmetry, linearity, and positive
  semidefiniteness of $\mathbf{J}$, CRB matrix $\boldsymbol{\Xi} = \mathbf{J}^{-1}$, and equality
  of optimal CRB values between MiLAC-aided and fully-digital transmit beamforming.
* `Papers.arxiv_2605_21020.BeamformingOptimization` — **Schur-complement SDP reformulations, PDD
  algorithm, Procrustes SVD update, and digital SDP benchmark (Sections III-C, III-D, III-E, and
  III-F)**:
  Schur-complement LMI equivalences for the CRB epigraph blocks
  $\begin{bmatrix} \mathbf{J} & \mathbf{e}_k \\ \mathbf{e}_k^\top & t_k \end{bmatrix} \succeq
  \mathbf{0} \iff [\mathbf{J}^{-1}]_{k,k} \le t_k$ and the MiLAC Gram block
  $\begin{bmatrix} \mathbf{I} & \mathbf{W} \\ \mathbf{W}^H & \mathrm{diag}(\mathbf{p})
  \end{bmatrix} \succeq \mathbf{0} \iff \mathbf{W}^H \mathbf{W} \preceq \mathrm{diag}(\mathbf{p})$,
  variable-splitting Problem $\mathcal{P}3$, PDD augmented Lagrangian Problem $\mathcal{P}4$,
  inner-loop SDP subproblems $\mathcal{P}5$ and $\mathcal{P}6$, closed-form SVD solution
  $\mathbf{Q} = \mathbf{U}\mathbf{V}^H$, $\mathbf{X} = \mathbf{R}_x^{1/2}\mathbf{U}\mathbf{V}^H$
  globally minimizing the Procrustes subproblem $\mathcal{P}7$, outer-loop dual and geometric
  penalty updates, monotonic inner-loop descent, interior-point SDP complexity scaling
  $\mathcal{O}(N^{6.5})$, and equivalence of the MiLAC and digital transmit beamforming SDPs.
* `Papers.arxiv_2605_21020.ReceiverDoa` — **Receiver-side MiLAC 2D-DFT and fractional 2D-DFT
  DoA estimation (Section IV and Section V-B1)**:
  normalized 1D and 2D DFT matrices (`dftMatrix1D`, `dftMatrix2D`), Kronecker factorization,
  symmetry, and unitarity, closed-form symmetric unitary scattering solution
  $\boldsymbol{\Theta} = \begin{bmatrix} \mathbf{0} & \mathbf{F}_{\mathsf{DFT}}^\top \\
  \mathbf{F}_{\mathsf{DFT}} & \mathbf{0} \end{bmatrix}$ achieving zero Frobenius approximation loss
  at $\beta = 2$ for Problem $\mathcal{P}12$ (and strict positivity for $|\beta| < 2$),
  multi-snapshot fractional 2D DFT matrices (`fracDftMatrix2D`, `fracDftMatrix2DShift`), unitarity
  and exact MiLAC realizability at every snapshot, sequential peak selection
  (`IsSequentialPeakSeq`), modulo-$2$ electrical-angle estimators (`estPsiX`, `estPsiY`,
  `estPsiXRad`, `estPsiYRad`), physical azimuth/elevation angle inversion (`estPhi`, `estTheta`)
  with exact round-trip recovery, and digital 2D-DFT floating-point complexity
  $\frac{34}{9} L N \log_2(N)$.

## Main declarations

* `Papers.arxiv_2605_21020.sInf_weightedAuxObj_compositeFim_milac_eq_digital`: end-to-end
  equality of the optimal weighted epigraph CRB value between the MiLAC transmit beamforming SDP
  ($\mathcal{P}2$) and the digital transmit beamforming SDP ($\mathcal{P}11$) specialized to the
  multi-target physical-angle Fisher information matrix `fimFromCov L σrSq (compositeParamDeriv
  Nx Ny κ dx dy αr ϑ φ)`.
* `Papers.arxiv_2605_21020.sInf_weightedAuxObj_compositeFim_milac_eq_P1`,
  `Papers.arxiv_2605_21020.sInf_weightedAuxObj_compositeFim_digital_eq_P10`, and
  `Papers.arxiv_2605_21020.sInf_weightedCrb_compositeFim_P1_eq_P2_eq_P11_eq_P10`: end-to-end
  specializations for any nonnegative weight vector connecting the physical-angle UPA FIM through
  the full optimization chain $\mathcal{P}1 = \mathcal{P}2 = \mathcal{P}11 = \mathcal{P}10$.
* `Papers.arxiv_2605_21020.intended_domain_upa_2x2_fim_posDef`: strict positive definiteness of
  the $4 \times 4$ multi-parameter Fisher information matrix on a concrete $2 \times 2$ UPA with
  half-wavelength spacing, one target at $(\vartheta, \varphi) = (\pi/6, 0)$, and
  $\mathbf{R}_x = \mathbf{I}_4$.
* `Papers.arxiv_2605_21020.intended_domain_upa_2x2_nonvacuity`: concrete non-degenerate $2 \times
  2$ uniform planar array ($N_x = 2, N_y = 2, N = 4$) joint non-vacuity theorem simultaneously
  instantiating a lossless reciprocal transmit MiLAC scattering matrix, a full-power MiLAC
  beamforming matrix in both $\mathcal{W}_{\mathsf{MiLAC}}$ and $\mathcal{W}_{\mathsf{Digital}}$,
  an orthogonal waveform matrix $\mathbf{S}\mathbf{S}^H = L\mathbf{I}$, the exact lossless
  reciprocal receiver MiLAC 2D-DFT realization with zero approximation loss, strict positive
  definiteness of the physical UPA Fisher information matrix, and joint feasibility of both the
  MiLAC SDP ($\mathcal{P}2$) and digital SDP ($\mathcal{P}11$).

## Source correspondence

* `arXiv:2605.21020v1` (`main_now.tex`):
  * Section II (`\label{sec:sys}`,
    equations (1)–(15)): `Papers.arxiv_2605_21020.ArraySteering`,
    `Papers.arxiv_2605_21020.MilacNetwork`, `Papers.arxiv_2605_21020.FisherCrb`.
  * Section III (`\label{sec:problem_formulation}`, Theorem 1
    `\label{prop:same_crb}`, Remark 1 `\label{rmk:crb_vs_sumrate}`, Problems $\mathcal{P}1$–
    $\mathcal{P}11$ `\label{eq:opt}`–`\label{eq:opt5_rs}`, Algorithms 1 & 2
    `\label{alg:milac_beamforming}`, equations (16)–(38)):
    `Papers.arxiv_2605_21020.MilacNetwork`, `Papers.arxiv_2605_21020.FisherCrb`,
    `Papers.arxiv_2605_21020.BeamformingOptimization`.
  * Section IV (`\label{sec:receiver}`, Problem $\mathcal{P}12$
    `\label{eq:opt_2dft}`, equations (39)–(47)) and Section V-B1:
    `Papers.arxiv_2605_21020.ReceiverDoa`.
  * Appendix A (`\label{appendix_derivative}`, equations (48)–(61)):
    `Papers.arxiv_2605_21020.ArraySteering`.

## Formalization Notes

All seven repairable discrepancies identified in `arXiv:2605.21020v1` (`main_now.tex`) are proved
with both counterexamples and sharp repairs across `BeamformingOptimization` and `ReceiverDoa`
(see `README.md#formalization-notes`):

* Section III-C1, Problems $\mathcal{P}8$ (`\label{eq:optxequ}`, equation (32)) and $\mathcal{P}9$
  (`\label{eq:optq}`, equation (33)): dropping the constant trace terms and factor $-2$ from
  equation (31) flips the optimization sense to $\min \mathfrak{R}(\mathrm{tr}(\cdot))$ rather
  than $\max \mathfrak{R}(\mathrm{tr}(\cdot))$. The closed-form SVD solution
  $\mathbf{Q} = \mathbf{U}\mathbf{V}^H$, $\mathbf{X} = \mathbf{R}_x^{1/2}\mathbf{U}\mathbf{V}^H$
  in equations (34)–(35) maximizes the trace inner product and globally
  minimizes $\mathcal{P}7$ (`frobeniusNormSq_procrustesOptX_sub_le_of_mul_conjTranspose_eq`,
  `exists_procrustesOptX_globalMin_P7`), whereas minimizing the trace inner product maximizes the
  Frobenius error (`procrustes_min_trace_maximizes_frobeniusNormSq_witness`).
* Section III-C1, Problem $\mathcal{P}5$ (`\label{eq:optrxt}`, equation (28)): omits the transmit
  power trace bound $\mathrm{tr}(\mathbf{R}_x) \le P_T$, so positive rescaling
  $(c\mathbf{R}_x, c^{-1}\mathbf{t})$ remains feasible (`isFeasibleP5_scale_of_homogeneous`) and
  drives $\mathrm{tr}(\mathbf{R}_x) \to \infty$ while sending the weighted objective arbitrarily
  close to $0$ (`isFeasibleP5_unbounded_trace_and_obj_lt_eps`).
* Section III-E (Inner-loop convergence analysis): states that all three subproblems
  $\mathcal{P}5$, $\mathcal{P}6$, and $\mathcal{P}7$ are convex, whereas the quadratic equality
  feasible set $\{\mathbf{X} \mid \mathbf{X}\mathbf{X}^H = \mathbf{R}_x\}$ of $\mathcal{P}7$ is
  non-convex (`not_convex_procrustesFeasibleSet`); $\mathcal{P}7$ still admits a global SVD
  minimizer (`exists_procrustesOptX_globalMin_P7`), preserving monotonic inner-loop descent
  (`pddAugLagObj_threeBlock_descent_of_mul_conjTranspose_eq`).
* Section III-F (Complexity analysis): attributes the dominating $(N+M)$-size LMI constraint to
  subproblem $\mathcal{P}7$ instead of subproblem $\mathcal{P}6$ (`\label{eq:optw}`, equation
  (29)); $\mathcal{P}7$ is the closed-form SVD Procrustes update.
* Section IV-B, equation (43): applying the fractional phase shift to the
  row index produces $\mathbf{\Phi}_\ell \mathbf{F}_{\mathsf{DFT}}$, whose output energy spectrum
  is invariant under the snapshot index $\ell$ (`norm_fracDftMatrix2D_mulVec_eq`). Transposing to
  the right-shifted form `fracDftMatrix2DShift` $= \mathbf{F}_{\mathsf{DFT}} \mathbf{\Phi}_\ell$
  preserves unitarity and lossless-reciprocal MiLAC realizability while restoring exact
  single-target peak alignment (`norm_fracDftMatrix2DShift_mulVec_steeringVec2D_peak`).
* Section IV-B, equation (46): the estimators $\widehat{\psi}_{x,k}, \widehat{\psi}_{y,k}$ omit a
  factor of $\pi$ relative to the radian electrical angles $\psi_x, \psi_y \in [-\pi, \pi)$ used
  in equation (47) (`estTheta_literal_estPsi_ne_counterexample`); scaling by $\pi$ (`estPsiXRad`,
  `estPsiYRad`) restores exact recovery (`estTheta_estPhi_estPsiRad_eq`).
* Section IV-B, equation (47): the single-argument $\arctan$ formula restricts the estimated
  azimuth $\widehat{\varphi}_k$ to $(-\pi/2, \pi/2)$ rather than $[0, 2\pi)$
  (`estPhi_pi_ne_pi`).
-/

public section

namespace Papers.arxiv_2605_21020

open Matrix
open scoped ComplexOrder

/-- End-to-end specialization of the SDP equivalence theorem to the multi-target physical-angle
Fisher information matrix `fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ)`: for any
$N_x \times N_y$ uniform planar array with $M = N = N_y N_x$ and $K$ targets, the MiLAC transmit
beamforming SDP and the digital transmit beamforming SDP achieve the exact same optimal weighted
CRB epigraph value. -/
theorem sInf_weightedAuxObj_compositeFim_milac_eq_digital
    {K : ℕ} (Nx Ny : ℕ) (L σrSq κ dx dy PT : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (w : ParamIdx K → ℝ) :
    sInf {v : ℝ | ∃ (W : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
      (p : Fin Ny × Fin Nx → ℝ) (t : ParamIdx K → ℝ),
      IsFeasibleP2 (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ)) PT W p t ∧
        v = weightedAuxObj w t} =
    sInf {v : ℝ | ∃ (Rx : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
      (t : ParamIdx K → ℝ),
      IsFeasibleDigitalSdp (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ))
        PT Rx t ∧ v = weightedAuxObj w t} :=
  sInf_weightedAuxObj_isFeasibleP2_eq_isFeasibleDigitalSdp
    (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ)) w PT

/-- End-to-end specialization equating the optimal weighted epigraph objective of the MiLAC
transmit beamforming SDP to the optimal weighted Cramér–Rao bound of the direct MiLAC transmit
beamforming problem for the multi-target physical-angle UPA Fisher information matrix under
nonnegative weights. -/
theorem sInf_weightedAuxObj_compositeFim_milac_eq_P1
    {K : ℕ} (Nx Ny : ℕ) (L σrSq κ dx dy PT : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) {w : ParamIdx K → ℝ} (hw : ∀ k, 0 ≤ w k) :
    sInf {v : ℝ | ∃ (W : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
      (p : Fin Ny × Fin Nx → ℝ) (t : ParamIdx K → ℝ),
      IsFeasibleP2 (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ)) PT W p t ∧
        v = weightedAuxObj w t} =
    sInf {v : ℝ | ∃ (W : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
      (p : Fin Ny × Fin Nx → ℝ),
      IsFeasibleP1 PT W p ∧
        (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ) (W * Wᴴ)).PosDef ∧
        v = weightedCrbObj w
          (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ) (W * Wᴴ))} :=
  sInf_weightedAuxObj_isFeasibleP2_eq_sInf_weightedCrbObj_isFeasibleP1
    (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ)) hw PT

/-- End-to-end specialization equating the optimal weighted epigraph objective of the digital
transmit beamforming SDP to the optimal weighted Cramér–Rao bound of the direct digital transmit
beamforming problem for the multi-target physical-angle UPA Fisher information matrix under
nonnegative weights. -/
theorem sInf_weightedAuxObj_compositeFim_digital_eq_P10
    {K : ℕ} (Nx Ny : ℕ) (L σrSq κ dx dy PT : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) {w : ParamIdx K → ℝ} (hw : ∀ k, 0 ≤ w k) :
    sInf {v : ℝ | ∃ (Rx : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
      (t : ParamIdx K → ℝ),
      IsFeasibleDigitalSdp (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ))
        PT Rx t ∧ v = weightedAuxObj w t} =
    sInf {v : ℝ | ∃ W : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ,
      IsFeasibleP10 PT W ∧
        (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ) (W * Wᴴ)).PosDef ∧
        v = weightedCrbObj w
          (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ) (W * Wᴴ))} :=
  sInf_weightedAuxObj_isFeasibleDigitalSdp_eq_sInf_weightedCrbObj_isFeasibleP10
    (fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ)) hw PT

/-- Complete end-to-end equivalence chain for the multi-target physical-angle UPA Fisher
information matrix under any nonnegative weight vector: the direct MiLAC CRB problem, the MiLAC
epigraph SDP, the digital epigraph SDP, and the direct digital CRB problem all attain the exact
same optimal value. -/
theorem sInf_weightedCrb_compositeFim_P1_eq_P2_eq_P11_eq_P10
    {K : ℕ} (Nx Ny : ℕ) (L σrSq κ dx dy PT : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) {w : ParamIdx K → ℝ} (hw : ∀ k, 0 ≤ w k) :
    let J := fimFromCov L σrSq (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ)
    let optP1 := sInf {v : ℝ | ∃ (W : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
      (p : Fin Ny × Fin Nx → ℝ),
      IsFeasibleP1 PT W p ∧ (J (W * Wᴴ)).PosDef ∧ v = weightedCrbObj w (J (W * Wᴴ))}
    let optP2 := sInf {v : ℝ | ∃ (W : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
      (p : Fin Ny × Fin Nx → ℝ) (t : ParamIdx K → ℝ),
      IsFeasibleP2 J PT W p t ∧ v = weightedAuxObj w t}
    let optP11 := sInf {v : ℝ | ∃ (Rx : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
      (t : ParamIdx K → ℝ),
      IsFeasibleDigitalSdp J PT Rx t ∧ v = weightedAuxObj w t}
    let optP10 := sInf {v : ℝ | ∃ W : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ,
      IsFeasibleP10 PT W ∧ (J (W * Wᴴ)).PosDef ∧ v = weightedCrbObj w (J (W * Wᴴ))}
    optP1 = optP2 ∧ optP2 = optP11 ∧ optP11 = optP10 :=
  ⟨(sInf_weightedAuxObj_compositeFim_milac_eq_P1 Nx Ny L σrSq κ dx dy PT αr ϑ φ hw).symm,
    sInf_weightedAuxObj_compositeFim_milac_eq_digital Nx Ny L σrSq κ dx dy PT αr ϑ φ w,
    sInf_weightedAuxObj_compositeFim_digital_eq_P10 Nx Ny L σrSq κ dx dy PT αr ϑ φ hw⟩

/-- Strict positive definiteness of the $4 \times 4$ multi-parameter Fisher information matrix on a
concrete $2 \times 2$ uniform planar array ($N_x = 2, N_y = 2$, $K = 1$ target at half-wavelength
spacing $\kappa = \pi, d_x = d_y = 1$, reflection gain $\alpha_r = 1$, elevation $\vartheta =
\pi/6$, azimuth $\varphi = 0$, $L = 1, \sigma_r^2 = 1$, and isotropic transmit covariance
$\mathbf{R}_x = \mathbf{I}_4$). -/
theorem intended_domain_upa_2x2_fim_posDef :
    (fimFromCov 1 1
      (compositeParamDeriv 2 2 Real.pi 1 1
        (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.pi / 6) (fun _ ↦ 0))
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosDef := by
  let dA := compositeParamDeriv 2 2 Real.pi 1 1
    (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.pi / 6) (fun _ ↦ 0)
  let J := fimFromCov 1 1 dA (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  change J.PosDef
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fimFromCov 1 1 dA Matrix.isHermitian_one, fun v hv ↦ ?_⟩
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ i : ParamIdx 1, (v i : ℂ) • dA i
  have hquad : star v ⬝ᵥ (J *ᵥ v) = 2 * frobeniusNormSq M := by
    rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul]
    have hM : (Mᴴ * M).trace =
        ∑ i : ParamIdx 1, ∑ j : ParamIdx 1,
          (v i : ℂ) * (v j : ℂ) *
            ((dA i)ᴴ * dA j * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).trace := by
      have hM1 : Mᴴ * M =
          ∑ i : ParamIdx 1, ∑ j : ParamIdx 1,
            ((v i : ℂ) * (v j : ℂ)) • ((dA i)ᴴ * dA j) := by
        simp only [M, conjTranspose_sum, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hM1, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    rw [hM, Complex.re_sum, Finset.mul_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum, Finset.mul_sum, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [J]
    rw [fimFromCov_apply, Pi.star_apply, star_trivial, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hquad]
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hψx : psiX Real.pi 1 (Real.pi / 6) 0 = Real.pi / 2 := by
      rw [psiX_def, Real.sin_pi_div_six, Real.cos_zero]
      ring
    have hψy : psiY Real.pi 1 (Real.pi / 6) 0 = 0 := by
      rw [psiY_def, Real.sin_zero]
      ring
    have hdψxθ : psiXDerivTheta Real.pi 1 (Real.pi / 6) 0 = Real.pi * Real.sqrt 3 / 2 := by
      rw [psiXDerivTheta_def, Real.cos_pi_div_six, Real.cos_zero]
      ring
    have hdψyθ : psiYDerivTheta Real.pi 1 (Real.pi / 6) 0 = 0 := by
      rw [psiYDerivTheta_def, Real.sin_zero]
      ring
    have hdψxφ : psiXDerivPhi Real.pi 1 (Real.pi / 6) 0 = 0 := by
      rw [psiXDerivPhi_def, Real.sin_zero]
      ring
    have hdψyφ : psiYDerivPhi Real.pi 1 (Real.pi / 6) 0 = Real.pi / 2 := by
      rw [psiYDerivPhi_def, Real.sin_pi_div_six, Real.cos_zero]
      ring
    let a : ℝ := v (Sum.inl (0, 0))
    let b : ℝ := v (Sum.inl (0, 1))
    let c : ℝ := v (Sum.inr (0, 0))
    let d : ℝ := v (Sum.inr (0, 1))
    have hM_entry : ∀ p q : Fin 2 × Fin 2,
        ((1 / 2 : ℂ) * ((a : ℂ) * ((((Real.pi * Real.sqrt 3 / 2 : ℝ) : ℂ) *
            Complex.I * (((p.2 : ℕ) : ℂ) + ((q.2 : ℕ) : ℂ))) + 0) +
          (b : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) *
            Complex.I * (((p.1 : ℕ) : ℂ) + ((q.1 : ℕ) : ℂ))) +
          (c : ℂ) + Complex.I * (d : ℂ))) *
          roundTripSteering 2 2 (Real.pi / 2) 0 p q = 0 := by
      intro p q
      have h0 : M p q = 0 := congrFun (congrFun hM0 p) q
      simp only [M, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one,
        Fin.sum_univ_two] at h0
      simp only [dA, compositeParamDeriv_theta, compositeParamDeriv_phi,
        compositeParamDeriv_alphaRe, compositeParamDeriv_alphaIm,
        compositeDerivTheta_def, compositeDerivPhi_def,
        compositeDerivAlphaRe_def, compositeDerivAlphaIm_def,
        roundTripDerivTheta_def, roundTripDerivPhi_def,
        targetRoundTripSteering_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hψx, hψy, hdψxθ, hdψyθ, hdψxφ, hdψyφ, roundTripDerivPsiX_apply, roundTripDerivPsiY_apply,
        mulVec_derivGenPsiX, mulVec_derivGenPsiY, roundTripSteering_apply] at h0
      rw [roundTripSteering_apply]
      have hrearr :
          ((1 / 2 : ℂ) * ((a : ℂ) * ((((Real.pi * Real.sqrt 3 / 2 : ℝ) : ℂ) *
              Complex.I * (((p.2 : ℕ) : ℂ) + ((q.2 : ℕ) : ℂ))) + 0) +
            (b : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) *
              Complex.I * (((p.1 : ℕ) : ℂ) + ((q.1 : ℕ) : ℂ))) +
            (c : ℂ) + Complex.I * (d : ℂ))) *
            (steeringVec2D 2 2 (Real.pi / 2) 0 p * steeringVec2D 2 2 (Real.pi / 2) 0 q) =
          (a : ℂ) * ((1 / 2 : ℂ) * (1 * (((Real.pi * Real.sqrt 3 / 2 : ℝ) : ℂ) *
              (Complex.I * ((p.2 : ℕ) : ℂ) * steeringVec2D 2 2 (Real.pi / 2) 0 p *
                  steeringVec2D 2 2 (Real.pi / 2) 0 q +
                steeringVec2D 2 2 (Real.pi / 2) 0 p *
                  (Complex.I * ((q.2 : ℕ) : ℂ) * steeringVec2D 2 2 (Real.pi / 2) 0 q)) +
              ((0 : ℝ) : ℂ) * (Complex.I * ((p.1 : ℕ) : ℂ) * steeringVec2D 2 2 (Real.pi / 2) 0 p *
                  steeringVec2D 2 2 (Real.pi / 2) 0 q +
                steeringVec2D 2 2 (Real.pi / 2) 0 p *
                  (Complex.I * ((q.1 : ℕ) : ℂ) * steeringVec2D 2 2 (Real.pi / 2) 0 q))))) +
          (b : ℂ) * ((1 / 2 : ℂ) * (1 * (((0 : ℝ) : ℂ) *
              (Complex.I * ((p.2 : ℕ) : ℂ) * steeringVec2D 2 2 (Real.pi / 2) 0 p *
                  steeringVec2D 2 2 (Real.pi / 2) 0 q +
                steeringVec2D 2 2 (Real.pi / 2) 0 p *
                  (Complex.I * ((q.2 : ℕ) : ℂ) * steeringVec2D 2 2 (Real.pi / 2) 0 q)) +
              ((Real.pi / 2 : ℝ) : ℂ) *
                (Complex.I * ((p.1 : ℕ) : ℂ) * steeringVec2D 2 2 (Real.pi / 2) 0 p *
                  steeringVec2D 2 2 (Real.pi / 2) 0 q +
                steeringVec2D 2 2 (Real.pi / 2) 0 p *
                  (Complex.I * ((q.1 : ℕ) : ℂ) * steeringVec2D 2 2 (Real.pi / 2) 0 q))))) +
          ((c : ℂ) * ((1 / 2 : ℂ) *
              (steeringVec2D 2 2 (Real.pi / 2) 0 p * steeringVec2D 2 2 (Real.pi / 2) 0 q)) +
            (d : ℂ) * ((Complex.I / 2 : ℂ) *
              (steeringVec2D 2 2 (Real.pi / 2) 0 p * steeringVec2D 2 2 (Real.pi / 2) 0 q))) := by
        push_cast
        ring
      exact hrearr.trans h0
    have hA_ne : ∀ p q : Fin 2 × Fin 2, roundTripSteering 2 2 (Real.pi / 2) 0 p q ≠ 0 := by
      intro p q
      rw [roundTripSteering_apply, steeringVec2D_apply, steeringVec2D_apply,
        steeringVecY_apply, steeringVecX_apply, steeringVecY_apply, steeringVecX_apply]
      exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    have hcoeff : ∀ p q : Fin 2 × Fin 2,
        (a : ℂ) * (((Real.pi * Real.sqrt 3 / 2 : ℝ) : ℂ) *
            Complex.I * (((p.2 : ℕ) : ℂ) + ((q.2 : ℕ) : ℂ))) +
          (b : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) *
            Complex.I * (((p.1 : ℕ) : ℂ) + ((q.1 : ℕ) : ℂ))) +
          (c : ℂ) + Complex.I * (d : ℂ) = 0 := by
      intro p q
      have h := (mul_eq_zero.mp (hM_entry p q)).resolve_right (hA_ne p q)
      have h2 := (mul_eq_zero.mp h).resolve_left (by norm_num : (1 / 2 : ℂ) ≠ 0)
      simpa only [add_zero] using h2
    have h00 := hcoeff (0, 0) (0, 0)
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, mul_zero, zero_add] at h00
    have hc : c = 0 := by
      have hre := congrArg Complex.re h00
      simpa using hre
    have hd : d = 0 := by
      have him := congrArg Complex.im h00
      simpa using him
    have h01 := hcoeff (0, 1) (0, 0)
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
      mul_one, mul_zero, hc, hd, Complex.ofReal_zero] at h01
    have ha : a = 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsq : (Real.sqrt 3 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      have hfac : (((Real.pi * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        push_cast
        exact mul_ne_zero (div_ne_zero (mul_ne_zero hpi hsq) (by norm_num)) Complex.I_ne_zero
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h01).resolve_right hfac)
    have h10 := hcoeff (1, 0) (0, 0)
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, zero_add,
      mul_one, mul_zero, hc, hd, Complex.ofReal_zero] at h10
    have hb : b = 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hfac : (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        push_cast
        exact mul_ne_zero (div_ne_zero hpi (by norm_num)) Complex.I_ne_zero
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h10).resolve_right hfac)
    apply hv
    ext x
    rcases x with ⟨k, i⟩ | ⟨k, i⟩ <;> fin_cases k <;> fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hpos : 0 < frobeniusNormSq M :=
    lt_of_le_of_ne (frobeniusNormSq_nonneg M)
      (Ne.symm (mt frobeniusNormSq_eq_zero_iff.mp hM_ne))
  linarith

/-- Concrete intended-domain joint non-vacuity verification on a non-degenerate $2 \times 2$
uniform planar array ($N_x = 2, N_y = 2, N = 4$ antennas) with positive transmit power budget
$P_T = 4$:
1. The identity beamformer $\mathbf{W} = \mathbf{I}_4$ belongs simultaneously to the
   scattering-matrix MiLAC beamforming set $\mathcal{W}_{\mathsf{MiLAC}}^{(0)}(4)$, the Gram-LMI
   MiLAC beamforming set $\mathcal{W}_{\mathsf{MiLAC}}(4)$, and the digital beamforming set
   $\mathcal{W}_{\mathsf{Digital}}(4)$.
2. The identity waveform matrix $\mathbf{S} = \mathbf{I}_4$ satisfies the orthogonal waveform
   constraint $\mathbf{S}\mathbf{S}^H = L\mathbf{I}_4$ with $L = 1$.
3. The receiver-side MiLAC scattering matrix `rxDftScattering 2 2` is lossless and reciprocal, its
   extracted transfer matrix `rxDftMilacTransfer 2 2` belongs to `rxMilacFeasibleSet`, and it
   implements the $4 \times 4$ 2D DFT matrix `dftMatrix2D 2 2` with zero Frobenius-norm
   approximation loss at $\beta = 2$.
4. The physical-angle $4 \times 4$ Fisher information matrix at $(\vartheta, \varphi) = (\pi/6, 0)$
   with $\mathbf{R}_x = \mathbf{I}_4$ is strictly positive definite, and both the MiLAC transmit
   beamforming SDP and the digital transmit beamforming SDP are feasible at
   $(\mathbf{W}, \mathbf{p}) = (\mathbf{I}_4, \mathbf{1})$ and $\mathbf{R}_x = \mathbf{I}_4$. -/
theorem intended_domain_upa_2x2_nonvacuity :
    let Id4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
    let Jfun := fimFromCov 1 1 (compositeParamDeriv 2 2 Real.pi 1 1
      (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.pi / 6) (fun _ ↦ 0))
    Id4 ∈ milacBeamformingSetScattering (ι := Fin 2 × Fin 2) (μ := Fin 2 × Fin 2) 4 ∧
      Id4 ∈ milacBeamformingSet (ι := Fin 2 × Fin 2) (μ := Fin 2 × Fin 2) 4 ∧
      Id4 ∈ digitalBeamformingSet (ι := Fin 2 × Fin 2) (μ := Fin 2 × Fin 2) 4 ∧
      IsOrthogonalWaveform 1 Id4 ∧
      IsLosslessReciprocalScattering (rxDftScattering 2 2) ∧
      rxDftMilacTransfer 2 2 ∈ rxMilacFeasibleSet (ι := Fin 2 × Fin 2) ∧
      dftApproxLoss 2 (rxDftMilacTransfer 2 2) (dftMatrix2D 2 2) = 0 ∧
      (Jfun Id4).PosDef ∧
      (∃ t : ParamIdx 1 → ℝ, IsFeasibleP2 Jfun 4 Id4 (fun _ ↦ 1) t) ∧
      (∃ t : ParamIdx 1 → ℝ, IsFeasibleDigitalSdp Jfun 4 Id4 t) := by
  dsimp only
  let Jfun := fimFromCov 1 1 (compositeParamDeriv 2 2 Real.pi 1 1
    (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.pi / 6) (fun _ ↦ 0))
  have hScat : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∈
      milacBeamformingSetScattering (ι := Fin 2 × Fin 2) (μ := Fin 2 × Fin 2) 4 := by
    refine ⟨antiDiagScattering 1, fun _ ↦ 1, fun _ ↦ zero_le_one, ?_,
      isReciprocalScattering_antiDiagScattering 1,
      isLosslessScattering_antiDiagScattering (by simp), ?_⟩
    · have hsqrt : sqrtPowerDiag (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) = 1 := by
        rw [sqrtPowerDiag_def]
        ext i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [toBlocks₂₁_antiDiagScattering, hsqrt, Matrix.mul_one]
    · simp
  have hMilac : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∈
      milacBeamformingSet (ι := Fin 2 × Fin 2) (μ := Fin 2 × Fin 2) 4 :=
    milacBeamformingSetScattering_subset_milacBeamformingSet 4 hScat
  have hDig : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∈
      digitalBeamformingSet (ι := Fin 2 × Fin 2) (μ := Fin 2 × Fin 2) 4 :=
    milacBeamformingSet_subset_digitalBeamformingSet 4 hMilac
  have hOrth : IsOrthogonalWaveform 1 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [isOrthogonalWaveform_iff]
    simp
  have hPosDef : (Jfun (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosDef :=
    intended_domain_upa_2x2_fim_posDef
  have hP2 : ∃ t : ParamIdx 1 → ℝ,
      IsFeasibleP2 Jfun 4 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (fun _ ↦ 1) t := by
    have hPosDefWW : (Jfun ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (1 : _ )ᴴ)).PosDef :=
      by simpa using hPosDef
    refine ⟨fun k ↦ (Jfun ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (1 : _)ᴴ))⁻¹ k k,
      (isFeasibleP2_iff_isFeasibleP1_and_inv_le hPosDefWW).mpr ⟨?_, fun _ ↦ le_rfl⟩⟩
    rw [isFeasibleP1_iff]
    refine ⟨?_, by simp⟩
    have hpow : powerDiag (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) = 1 := by
      rw [powerDiag_def]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hpow, Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  have hDigSdp : ∃ t : ParamIdx 1 → ℝ,
      IsFeasibleDigitalSdp Jfun 4 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) t := by
    refine ⟨fun k ↦ (Jfun (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))⁻¹ k k, ?_⟩
    rw [isFeasibleDigitalSdp_iff]
    refine ⟨fun k ↦ posSemidef_crbEpigraphBlock_inv_diag hPosDef k, ?_, Matrix.PosSemidef.one⟩
    simp
  refine ⟨hScat, hMilac, hDig, hOrth,
    isLosslessReciprocalScattering_rxDftScattering (by decide) (by decide),
    rxDftMilacTransfer_mem_rxMilacFeasibleSet (by decide) (by decide),
    dftApproxLoss_rxDftMilacTransfer 2 2,
    hPosDef, hP2, hDigSdp⟩

end Papers.arxiv_2605_21020
