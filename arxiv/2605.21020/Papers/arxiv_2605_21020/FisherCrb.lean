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
public import Papers.arxiv_2605_21020.MilacNetwork

/-!
# Multi-Target Fisher Information Matrix and CRB Equivalence for MiLAC-Aided MIMO Radar

This module formalizes the transmit and receive signal models, the multi-target parameter
derivatives of the noise-free received radar signal, the Fisher information matrix (FIM) in both
raw-observation and transmit-covariance trace forms, the Cramér–Rao bound (CRB) matrix and
weighted CRB objectives, and the equivalence of MiLAC-aided and fully-digital transmit beamforming
in terms of achievable FIMs and optimal CRB values under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21020.rfSourceSignal`, `Papers.arxiv_2605_21020.txAntennaSignal`,
  `Papers.arxiv_2605_21020.IsOrthogonalWaveform`: source signal $\mathbf{C} =
  \mathrm{diag}(\mathbf{p})^{1/2}\mathbf{S}$ at the RF chains, transmitted antenna signal
  $\mathbf{X} = \mathbf{F}_{\mathsf{MiLAC}}\mathbf{C}$, and orthogonal waveform condition
  $\mathbf{S}\mathbf{S}^H = L\mathbf{I}$.
* `Papers.arxiv_2605_21020.rxSignalExpanded`, `Papers.arxiv_2605_21020.rxSignal`,
  `Papers.arxiv_2605_21020.rxSignalExpanded_eq_rxSignal`: received UPA radar signal $\mathbf{R}$
  after reflection from $K$ targets and equivalence of its expanded and compact forms.
* `Papers.arxiv_2605_21020.rxMilacOutput`, `Papers.arxiv_2605_21020.rxMilacOutput_rxSignal`:
  analog receiver-side MiLAC output $\mathbf{Z} = \mathbf{V}_{\mathsf{MiLAC}}\mathbf{R}$.
* `Papers.arxiv_2605_21020.ParamIdx`, `Papers.arxiv_2605_21020.targetParamVec`,
  `Papers.arxiv_2605_21020.noiselessSignal`: $4K$-dimensional unknown target parameter index and
  vector $\boldsymbol{\xi} = [\boldsymbol{\theta}^\top, \boldsymbol{\alpha}^\top]^\top$, and
  noise-free received signal $\boldsymbol{\mu} = \mathbf{A}\mathbf{W}\mathbf{S}$.
* `Papers.arxiv_2605_21020.compositeDerivTheta`, `Papers.arxiv_2605_21020.compositeDerivPhi`,
  `Papers.arxiv_2605_21020.compositeDerivAlphaRe`,
  `Papers.arxiv_2605_21020.compositeDerivAlphaIm`,
  `Papers.arxiv_2605_21020.compositeParamDeriv`: partial derivative matrices of the composite
  round-trip steering matrix $\mathbf{A}$ with respect to $\vartheta_k$, $\varphi_k$,
  $\mathfrak{R}\{\alpha_{r,k}\}$, and $\mathfrak{I}\{\alpha_{r,k}\}$, together with `HasDerivAt`
  proofs for both $\mathbf{A}$ and $\boldsymbol{\mu} = \mathbf{A}\mathbf{W}\mathbf{S}$.
* `Papers.arxiv_2605_21020.signalParamDeriv`, `Papers.arxiv_2605_21020.fimFromSignal`,
  `Papers.arxiv_2605_21020.fimFromCov`,
  `Papers.arxiv_2605_21020.fimFromSignal_signalParamDeriv_eq_fimFromCov`: raw-observation and
  covariance-trace FIM formulations and their fundamental equality under orthogonal waveforms
  $\mathbf{S}\mathbf{S}^H = L\mathbf{I}$.
* `Papers.arxiv_2605_21020.fimThetaTheta`, `Papers.arxiv_2605_21020.fimThetaAlpha`,
  `Papers.arxiv_2605_21020.fimAlphaAlpha`, `Papers.arxiv_2605_21020.fimFromCov_eq_fromBlocks`,
  `Papers.arxiv_2605_21020.posSemidef_fimFromCov`: block partition, symmetry, $\mathbb{R}$-linear
  dependence on $\mathbf{R}_x$, and positive semidefiniteness of the Fisher information matrix.
* `Papers.arxiv_2605_21020.crbMatrix`, `Papers.arxiv_2605_21020.crbTraceCov`,
  `Papers.arxiv_2605_21020.weightedCrbCov`,
  `Papers.arxiv_2605_21020.crbMatrix_diag_pos_of_posDef`,
  `Papers.arxiv_2605_21020.crbTraceCov_pos_of_posDef`: CRB matrix $\boldsymbol{\Xi} =
  \mathbf{J}^{-1}$, total/weighted CRB objectives, and strict positivity on positive-definite FIMs.
* `sInf_crbTraceCov_posDef_milacBeamformingSet_eq_digitalBeamformingSet`,
  `sInf_weightedCrbCov_posDef_milacBeamformingSet_eq_digitalBeamformingSet`,
  `sInf_crbTraceCov_posDef_milacBeamformingSet_eq_psdTraceBoundedSet`,
  `sInf_weightedCrbCov_posDef_milacBeamformingSet_eq_psdTraceBoundedSet`
  (in `Papers.arxiv_2605_21020`): equivalence of MiLAC-aided and fully-digital transmit
  beamforming in terms of achievable FIMs and optimal CRB values over positive-definite FIMs.

## Source correspondence

* Section II-A (`\label{sec:sys}`, equation (7) `\label{eq:rx_signal}`): `rfSourceSignal`,
  `txAntennaSignal`, `IsOrthogonalWaveform`, `rxSignalExpanded`, `rxSignal`,
  `rxSignalExpanded_eq_rxSignal`.
* Section II-D (equation (14) `\label{eq:rx_milac_output}`): `rxMilacOutput`,
  `rxMilacOutput_rxSignal`, `rxMilacOutput_singleTarget`.
* Section III-A (`\label{sec:problem_formulation}`, equations (16)–(22)
  `\label{eq:composite_A}`): `ParamIdx`, `targetParamVec`, `noiselessSignal`,
  `compositeDerivTheta`, `compositeDerivPhi`, `compositeDerivAlphaRe`, `compositeDerivAlphaIm`,
  `compositeParamDeriv`, `signalParamDeriv`, `fimFromSignal`, `fimFromCov`,
  `fimFromSignal_signalParamDeriv_eq_fimFromCov`, `fimThetaTheta`, `fimThetaAlpha`,
  `fimAlphaAlpha`, `fimFromCov_eq_fromBlocks`, `posSemidef_fimFromCov`, `crbMatrix`,
  `crbTraceCov`, `weightedCrbCov`, `crbMatrix_diag_pos_of_posDef`, `crbTraceCov_pos_of_posDef`,
  `weightedCrbCov_nonneg_of_posDef`.
* Section III-B (`\label{subsec:crb_equiv}`, Theorem 1 `\label{prop:same_crb}`):
  `fimFromSignal_eq_of_mul_conjTranspose_eq`,
  `image_fimFromCov_milacBeamformingSet_eq_digitalBeamformingSet`,
  `image_crbTraceCov_milacBeamformingSet_eq_digitalBeamformingSet`,
  `sInf_crbTraceCov_posDef_milacBeamformingSet_eq_digitalBeamformingSet`,
  `sInf_weightedCrbCov_posDef_milacBeamformingSet_eq_digitalBeamformingSet`,
  `sInf_crbTraceCov_posDef_milacBeamformingSet_eq_psdTraceBoundedSet`,
  `sInf_weightedCrbCov_posDef_milacBeamformingSet_eq_psdTraceBoundedSet`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

namespace Papers.arxiv_2605_21020

open Matrix
open scoped ComplexOrder

/-! ### Section 1: Transmit Signal, Received Radar Signal, and Receiver MiLAC Output -/

/-- The source signal $\mathbf{C} = \mathrm{diag}(\mathbf{p})^{1/2} \mathbf{S} \in
\mathbb{C}^{M \times L}$ generated at the RF chains from the power allocation vector $\mathbf{p}$
and transmitted symbol matrix $\mathbf{S}$. -/
noncomputable def rfSourceSignal {μ τ : Type*} [Fintype μ] [DecidableEq μ]
    (p : μ → ℝ) (S : Matrix μ τ ℂ) : Matrix μ τ ℂ :=
  sqrtPowerDiag p * S

theorem rfSourceSignal_def {μ τ : Type*} [Fintype μ] [DecidableEq μ]
    (p : μ → ℝ) (S : Matrix μ τ ℂ) :
    rfSourceSignal p S = sqrtPowerDiag p * S :=
  rfl

@[simp, grind =]
theorem rfSourceSignal_apply {μ τ : Type*} [Fintype μ] [DecidableEq μ]
    (p : μ → ℝ) (S : Matrix μ τ ℂ) (m : μ) (t : τ) :
    rfSourceSignal p S m t = (Real.sqrt (p m) : ℂ) * S m t := by
  rw [rfSourceSignal_def, sqrtPowerDiag_def, Matrix.diagonal_mul]

/-- The transmitted signal $\mathbf{X} = \mathbf{F}_{\mathsf{MiLAC}} \mathbf{C} \in
\mathbb{C}^{N \times L}$ radiated at the transmit antennas after analog linear transformation by
the MiLAC transfer matrix $\mathbf{F}_{\mathsf{MiLAC}}$. -/
def txAntennaSignal {ι μ τ : Type*} [Fintype μ]
    (FMiLAC : Matrix ι μ ℂ) (C : Matrix μ τ ℂ) : Matrix ι τ ℂ :=
  FMiLAC * C

theorem txAntennaSignal_def {ι μ τ : Type*} [Fintype μ]
    (FMiLAC : Matrix ι μ ℂ) (C : Matrix μ τ ℂ) :
    txAntennaSignal FMiLAC C = FMiLAC * C :=
  rfl

/-- Orthogonal deterministic radar waveform condition $\mathbf{S} \mathbf{S}^H = L \mathbf{I}_M$
over snapshot length $L$. -/
def IsOrthogonalWaveform {μ τ : Type*} [Fintype τ] [DecidableEq μ]
    (L : ℝ) (S : Matrix μ τ ℂ) : Prop :=
  S * Sᴴ = (L : ℂ) • (1 : Matrix μ μ ℂ)

@[simp, grind =]
theorem isOrthogonalWaveform_iff {μ τ : Type*} [Fintype τ] [DecidableEq μ]
    (L : ℝ) (S : Matrix μ τ ℂ) :
    IsOrthogonalWaveform L S ↔ S * Sᴴ = (L : ℂ) • (1 : Matrix μ μ ℂ) :=
  Iff.rfl

/-- Under the orthogonal waveform condition $\mathbf{S} \mathbf{S}^H = L \mathbf{I}$ and
nonnegative power allocation $p_m \ge 0$, the RF source signal sample product satisfies
$\mathbf{C} \mathbf{C}^H = L\,\mathrm{diag}(\mathbf{p})$. -/
theorem rfSourceSignal_mul_conjTranspose {μ τ : Type*} [Fintype μ] [Fintype τ] [DecidableEq μ]
    {L : ℝ} {p : μ → ℝ} {S : Matrix μ τ ℂ}
    (hS : IsOrthogonalWaveform L S) (hp : ∀ m, 0 ≤ p m) :
    rfSourceSignal p S * (rfSourceSignal p S)ᴴ = (L : ℂ) • powerDiag p := by
  rw [isOrthogonalWaveform_iff] at hS
  calc rfSourceSignal p S * (rfSourceSignal p S)ᴴ
    _ = sqrtPowerDiag p * S * (Sᴴ * (sqrtPowerDiag p)ᴴ) := by
        simp [rfSourceSignal, conjTranspose_mul]
    _ = sqrtPowerDiag p * (S * Sᴴ) * sqrtPowerDiag p := by
        rw [conjTranspose_sqrtPowerDiag]
        simp only [Matrix.mul_assoc]
    _ = sqrtPowerDiag p * ((L : ℂ) • (1 : Matrix μ μ ℂ)) * sqrtPowerDiag p := by
        rw [hS]
    _ = (L : ℂ) • (sqrtPowerDiag p * sqrtPowerDiag p) := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = (L : ℂ) • powerDiag p := by rw [sqrtPowerDiag_mul_self hp]

/-- Relating the transmitted antenna signal $\mathbf{X} = \mathbf{F}_{\mathsf{MiLAC}} \mathbf{C}$
to the effective beamforming matrix $\mathbf{W} = 2\mathbf{F}_{\mathsf{MiLAC}}
\mathrm{diag}(\mathbf{p})^{1/2}$: $\mathbf{X} = \frac{1}{2} \mathbf{W} \mathbf{S}$. -/
theorem txAntennaSignal_rfSourceSignal_eq_half_smul {ι μ τ : Type*} [Fintype μ] [DecidableEq μ]
    (FMiLAC : Matrix ι μ ℂ) (p : μ → ℝ) (S : Matrix μ τ ℂ) :
    txAntennaSignal FMiLAC (rfSourceSignal p S) =
      (1 / 2 : ℂ) • ((((2 : ℂ) • FMiLAC) * sqrtPowerDiag p) * S) := by
  rw [txAntennaSignal_def, rfSourceSignal_def, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  norm_num
  rw [Matrix.mul_assoc]

/-- Under orthogonal waveforms $\mathbf{S} \mathbf{S}^H = L \mathbf{I}$, the transmitted antenna
signal sample product satisfies $\mathbf{X} \mathbf{X}^H = \frac{L}{4} \mathbf{W} \mathbf{W}^H$ for
$\mathbf{W} = 2 \mathbf{F}_{\mathsf{MiLAC}} \mathrm{diag}(\mathbf{p})^{1/2}$. -/
theorem txAntennaSignal_rfSourceSignal_mul_conjTranspose
    {ι μ τ : Type*} [Fintype μ] [Fintype τ] [DecidableEq μ]
    {L : ℝ} (FMiLAC : Matrix ι μ ℂ) (p : μ → ℝ) {S : Matrix μ τ ℂ}
    (hS : IsOrthogonalWaveform L S) :
    txAntennaSignal FMiLAC (rfSourceSignal p S) *
        (txAntennaSignal FMiLAC (rfSourceSignal p S))ᴴ =
      (L / 4 : ℂ) •
        ((((2 : ℂ) • FMiLAC) * sqrtPowerDiag p) *
          (((2 : ℂ) • FMiLAC) * sqrtPowerDiag p)ᴴ) := by
  rw [isOrthogonalWaveform_iff] at hS
  set W : Matrix ι μ ℂ := ((2 : ℂ) • FMiLAC) * sqrtPowerDiag p
  have hX : txAntennaSignal FMiLAC (rfSourceSignal p S) = (1 / 2 : ℂ) • (W * S) :=
    txAntennaSignal_rfSourceSignal_eq_half_smul FMiLAC p S
  rw [hX, conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hWSSW : W * S * (Sᴴ * Wᴴ) = (L : ℂ) • (W * Wᴴ) := by
    calc W * S * (Sᴴ * Wᴴ)
      _ = W * (S * Sᴴ) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * ((L : ℂ) • (1 : Matrix μ μ ℂ)) * Wᴴ := by rw [hS]
      _ = (L : ℂ) • (W * Wᴴ) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hWSSW, smul_smul]
  congr 1
  norm_num
  ring

/-- The received radar signal $\mathbf{R} \in \mathbb{C}^{N \times L}$ at the receive UPA in
expanded form $\sum_{k=1}^K \alpha_{r,k} \mathbf{A}_k(\psi_{x,k}, \psi_{y,k})
\mathbf{F}_{\mathsf{MiLAC}} \mathrm{diag}(\mathbf{p})^{1/2} \mathbf{S} + \mathbf{N}$. -/
noncomputable def rxSignalExpanded {K : ℕ} {τ : Type*} (Nx Ny : ℕ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (p : Fin Ny × Fin Nx → ℝ)
    (S : Matrix (Fin Ny × Fin Nx) τ ℂ)
    (Nmat : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    Matrix (Fin Ny × Fin Nx) τ ℂ :=
  (∑ k : Fin K, αr k •
    (roundTripSteering Nx Ny (ψx k) (ψy k) * FMiLAC * sqrtPowerDiag p * S)) + Nmat

theorem rxSignalExpanded_def {K : ℕ} {τ : Type*} (Nx Ny : ℕ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (p : Fin Ny × Fin Nx → ℝ)
    (S : Matrix (Fin Ny × Fin Nx) τ ℂ)
    (Nmat : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    rxSignalExpanded Nx Ny αr ψx ψy FMiLAC p S Nmat =
      (∑ k : Fin K, αr k •
        (roundTripSteering Nx Ny (ψx k) (ψy k) * FMiLAC * sqrtPowerDiag p * S)) + Nmat :=
  rfl

/-- The received radar signal $\mathbf{R} \in \mathbb{C}^{N \times L}$ at the receive UPA in
compact RF-source form
$\sum_{k=1}^K \alpha_{r,k} \mathbf{A}_k(\psi_{x,k}, \psi_{y,k})
\mathbf{F}_{\mathsf{MiLAC}} \mathbf{C} + \mathbf{N}$. -/
noncomputable def rxSignal {K : ℕ} {τ : Type*} (Nx Ny : ℕ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (C : Matrix (Fin Ny × Fin Nx) τ ℂ)
    (Nmat : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    Matrix (Fin Ny × Fin Nx) τ ℂ :=
  (∑ k : Fin K, αr k • (roundTripSteering Nx Ny (ψx k) (ψy k) * FMiLAC * C)) + Nmat

theorem rxSignal_def {K : ℕ} {τ : Type*} (Nx Ny : ℕ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (C : Matrix (Fin Ny × Fin Nx) τ ℂ)
    (Nmat : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    rxSignal Nx Ny αr ψx ψy FMiLAC C Nmat =
      (∑ k : Fin K, αr k • (roundTripSteering Nx Ny (ψx k) (ψy k) * FMiLAC * C)) + Nmat :=
  rfl

/-- Equality of the expanded and compact forms of the received UPA radar signal $\mathbf{R}$ with
$\mathbf{C} = \mathrm{diag}(\mathbf{p})^{1/2} \mathbf{S}$. -/
theorem rxSignalExpanded_eq_rxSignal {K : ℕ} {τ : Type*} (Nx Ny : ℕ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (p : Fin Ny × Fin Nx → ℝ)
    (S : Matrix (Fin Ny × Fin Nx) τ ℂ)
    (Nmat : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    rxSignalExpanded Nx Ny αr ψx ψy FMiLAC p S Nmat =
      rxSignal Nx Ny αr ψx ψy FMiLAC (rfSourceSignal p S) Nmat := by
  simp only [rxSignalExpanded_def, rxSignal_def, rfSourceSignal_def, Matrix.mul_assoc]

/-- The output $\mathbf{Z} = \mathbf{V}_{\mathsf{MiLAC}} \mathbf{R}$ of the receiver-side MiLAC
with transfer matrix $\mathbf{V}_{\mathsf{MiLAC}}$. -/
def rxMilacOutput {ι τ : Type*} [Fintype ι]
    (VMiLAC : Matrix ι ι ℂ) (R : Matrix ι τ ℂ) : Matrix ι τ ℂ :=
  VMiLAC * R

theorem rxMilacOutput_def {ι τ : Type*} [Fintype ι]
    (VMiLAC : Matrix ι ι ℂ) (R : Matrix ι τ ℂ) :
    rxMilacOutput VMiLAC R = VMiLAC * R :=
  rfl

/-- Multi-target expansion of the receiver-side MiLAC output
$\mathbf{Z} = \mathbf{V}_{\mathsf{MiLAC}} \mathbf{R} =
\sum_{k=1}^K \alpha_{r,k} \mathbf{V}_{\mathsf{MiLAC}} \mathbf{A}_k(\psi_{x,k}, \psi_{y,k})
\mathbf{F}_{\mathsf{MiLAC}} \mathbf{C} + \mathbf{V}_{\mathsf{MiLAC}} \mathbf{N}$. -/
theorem rxMilacOutput_rxSignal {K : ℕ} {τ : Type*} (Nx Ny : ℕ)
    (VMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (C : Matrix (Fin Ny × Fin Nx) τ ℂ)
    (Nmat : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    rxMilacOutput VMiLAC (rxSignal Nx Ny αr ψx ψy FMiLAC C Nmat) =
      (∑ k : Fin K, αr k •
        (VMiLAC * roundTripSteering Nx Ny (ψx k) (ψy k) * FMiLAC * C)) +
      VMiLAC * Nmat := by
  rw [rxMilacOutput_def, rxSignal_def, Matrix.mul_add, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

/-- Single-target expansion of the receiver-side MiLAC output
$\mathbf{Z} = \mathbf{V}_{\mathsf{MiLAC}} (\mathbf{A}(\psi_x, \psi_y) \mathbf{F}_{\mathsf{MiLAC}}
\mathbf{C} + \mathbf{N}) = \mathbf{V}_{\mathsf{MiLAC}} \mathbf{A}(\psi_x, \psi_y)
\mathbf{F}_{\mathsf{MiLAC}} \mathbf{C} + \mathbf{V}_{\mathsf{MiLAC}} \mathbf{N}$. -/
theorem rxMilacOutput_singleTarget {τ : Type*} (Nx Ny : ℕ)
    (VMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (ψx ψy : ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (C : Matrix (Fin Ny × Fin Nx) τ ℂ)
    (Nmat : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    rxMilacOutput VMiLAC (roundTripSteering Nx Ny ψx ψy * FMiLAC * C + Nmat) =
      VMiLAC * roundTripSteering Nx Ny ψx ψy * FMiLAC * C + VMiLAC * Nmat := by
  rw [rxMilacOutput_def, Matrix.mul_add]
  simp only [Matrix.mul_assoc]

/-! ### Section 2: Parameter Index, Noise-Free Signal, and Steering Matrix Derivatives -/

/-- Index type `(Fin K × Fin 2) ⊕ (Fin K × Fin 2)` for the $4K$ real unknown parameters
$\boldsymbol{\xi} = [\boldsymbol{\theta}^\top, \boldsymbol{\alpha}^\top]^\top \in \mathbb{R}^{4K}$
of $K$ radar targets, where the left summand indexes the target angles
$\boldsymbol{\theta}_k = [\vartheta_k, \varphi_k]^\top$ and the right summand indexes the real and
imaginary parts of the reflection coefficients
$\boldsymbol{\alpha}_k = [\mathfrak{R}\{\alpha_{r,k}\}, \mathfrak{I}\{\alpha_{r,k}\}]^\top$. -/
abbrev ParamIdx (K : ℕ) : Type :=
  (Fin K × Fin 2) ⊕ (Fin K × Fin 2)

/-- The parameter index type `ParamIdx K` for $K$ targets has cardinality $4K$. -/
theorem card_paramIdx (K : ℕ) : Fintype.card (ParamIdx K) = 4 * K := by
  change Fintype.card ((Fin K × Fin 2) ⊕ (Fin K × Fin 2)) = 4 * K
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- The $4K$-dimensional real unknown parameter vector
$\boldsymbol{\xi} = [\boldsymbol{\theta}^\top, \boldsymbol{\alpha}^\top]^\top$ collecting the
elevation angles $\vartheta_k$, azimuth angles $\varphi_k$, and real and imaginary reflection
coefficients $\mathfrak{R}\{\alpha_{r,k}\}, \mathfrak{I}\{\alpha_{r,k}\}$ across all $K$
targets. -/
def targetParamVec {K : ℕ} (ϑ φ : Fin K → ℝ) (αr : Fin K → ℂ) : ParamIdx K → ℝ
  | Sum.inl (k, i) => if i = 0 then ϑ k else φ k
  | Sum.inr (k, i) => if i = 0 then (αr k).re else (αr k).im

@[simp, grind =]
theorem targetParamVec_theta {K : ℕ} (ϑ φ : Fin K → ℝ) (αr : Fin K → ℂ) (k : Fin K) :
    targetParamVec ϑ φ αr (Sum.inl (k, 0)) = ϑ k :=
  rfl

@[simp, grind =]
theorem targetParamVec_phi {K : ℕ} (ϑ φ : Fin K → ℝ) (αr : Fin K → ℂ) (k : Fin K) :
    targetParamVec ϑ φ αr (Sum.inl (k, 1)) = φ k :=
  rfl

@[simp, grind =]
theorem targetParamVec_alphaRe {K : ℕ} (ϑ φ : Fin K → ℝ) (αr : Fin K → ℂ) (k : Fin K) :
    targetParamVec ϑ φ αr (Sum.inr (k, 0)) = (αr k).re :=
  rfl

@[simp, grind =]
theorem targetParamVec_alphaIm {K : ℕ} (ϑ φ : Fin K → ℝ) (αr : Fin K → ℂ) (k : Fin K) :
    targetParamVec ϑ φ αr (Sum.inr (k, 1)) = (αr k).im :=
  rfl

/-- The noise-free received radar signal $\boldsymbol{\mu} = \mathbf{A} \mathbf{W} \mathbf{S} \in
\mathbb{C}^{N \times L}$ associated with composite steering matrix $\mathbf{A}$, transmit
beamforming matrix $\mathbf{W}$, and waveform matrix $\mathbf{S}$. -/
def noiselessSignal {ι μ τ : Type*} [Fintype ι] [Fintype μ]
    (A : Matrix ι ι ℂ) (W : Matrix ι μ ℂ) (S : Matrix μ τ ℂ) : Matrix ι τ ℂ :=
  A * W * S

theorem noiselessSignal_def {ι μ τ : Type*} [Fintype ι] [Fintype μ]
    (A : Matrix ι ι ℂ) (W : Matrix ι μ ℂ) (S : Matrix μ τ ℂ) :
    noiselessSignal A W S = A * W * S :=
  rfl

/-- Factoring the composite steering matrix $\mathbf{A} = \frac{1}{2} \sum_{k=1}^K \alpha_{r,k}
\mathbf{A}_k(\psi_{x,k}, \psi_{y,k})$ out of the noise-free received signal sum:
$\frac{1}{2} \sum_{k=1}^K \alpha_{r,k} \mathbf{A}_k \mathbf{W} \mathbf{S} =
\mathbf{A} \mathbf{W} \mathbf{S}$. -/
theorem half_smul_sum_roundTripSteering_eq_noiselessSignal {K : ℕ} {μ τ : Type*}
    [Fintype μ] (Nx Ny : ℕ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (W : Matrix (Fin Ny × Fin Nx) μ ℂ)
    (S : Matrix μ τ ℂ) :
    (1 / 2 : ℂ) • (∑ k : Fin K, αr k •
      (roundTripSteering Nx Ny (ψx k) (ψy k) * W * S)) =
      noiselessSignal (compositeSteering Nx Ny αr ψx ψy) W S := by
  rw [noiselessSignal_def, compositeSteering_def, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.sum_mul, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mul]

/-- The three-step noise-free received signal identity relating the MiLAC transfer matrix
$\mathbf{F}_{\mathsf{MiLAC}}$ and effective beamforming matrix
$\mathbf{W} = 2\mathbf{F}_{\mathsf{MiLAC}}\mathrm{diag}(\mathbf{p})^{1/2}$:
$\sum_{k=1}^K \alpha_{r,k} \mathbf{A}_k \mathbf{F}_{\mathsf{MiLAC}} \mathrm{diag}(\mathbf{p})^{1/2}
\mathbf{S} = \frac{1}{2} \sum_{k=1}^K \alpha_{r,k} \mathbf{A}_k \mathbf{W} \mathbf{S} =
\mathbf{A} \mathbf{W} \mathbf{S}$. -/
theorem sum_roundTripSteering_fMiLAC_eq_noiselessSignal {K : ℕ} {τ : Type*} (Nx Ny : ℕ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (p : Fin Ny × Fin Nx → ℝ)
    (S : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    (∑ k : Fin K, αr k •
      (roundTripSteering Nx Ny (ψx k) (ψy k) * FMiLAC * sqrtPowerDiag p * S)) =
      noiselessSignal (compositeSteering Nx Ny αr ψx ψy)
        (((2 : ℂ) • FMiLAC) * sqrtPowerDiag p) S := by
  rw [← half_smul_sum_roundTripSteering_eq_noiselessSignal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm (1 / 2 : ℂ) (αr k)]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  norm_num

/-- The received radar signal $\mathbf{R}$ decomposes into the noise-free signal
$\boldsymbol{\mu} = \mathbf{A} \mathbf{W} \mathbf{S}$ plus additive noise $\mathbf{N}$. -/
theorem rxSignalExpanded_eq_noiselessSignal_add {K : ℕ} {τ : Type*} (Nx Ny : ℕ)
    (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (FMiLAC : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ)
    (p : Fin Ny × Fin Nx → ℝ)
    (S : Matrix (Fin Ny × Fin Nx) τ ℂ)
    (Nmat : Matrix (Fin Ny × Fin Nx) τ ℂ) :
    rxSignalExpanded Nx Ny αr ψx ψy FMiLAC p S Nmat =
      noiselessSignal (compositeSteering Nx Ny αr ψx ψy)
        (((2 : ℂ) • FMiLAC) * sqrtPowerDiag p) S + Nmat := by
  rw [rxSignalExpanded_def, sum_roundTripSteering_fMiLAC_eq_noiselessSignal]

/-- Partial derivative matrix $\frac{\partial \mathbf{A}}{\partial \vartheta_k} =
\frac{1}{2} \alpha_{r,k} \dot{\mathbf{A}}_{\vartheta_k}$ of the composite steering matrix
$\mathbf{A}$ with respect to the elevation angle $\vartheta_k$ of target $k$. -/
noncomputable def compositeDerivTheta {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (1 / 2 : ℂ) • (αr k • roundTripDerivTheta Nx Ny κ dx dy (ϑ k) (φ k))

theorem compositeDerivTheta_def {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeDerivTheta Nx Ny κ dx dy αr ϑ φ k =
      (1 / 2 : ℂ) • (αr k • roundTripDerivTheta Nx Ny κ dx dy (ϑ k) (φ k)) :=
  rfl

/-- Partial derivative matrix $\frac{\partial \mathbf{A}}{\partial \varphi_k} =
\frac{1}{2} \alpha_{r,k} \dot{\mathbf{A}}_{\varphi_k}$ of the composite steering matrix
$\mathbf{A}$ with respect to the azimuth angle $\varphi_k$ of target $k$. -/
noncomputable def compositeDerivPhi {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (1 / 2 : ℂ) • (αr k • roundTripDerivPhi Nx Ny κ dx dy (ϑ k) (φ k))

theorem compositeDerivPhi_def {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeDerivPhi Nx Ny κ dx dy αr ϑ φ k =
      (1 / 2 : ℂ) • (αr k • roundTripDerivPhi Nx Ny κ dx dy (ϑ k) (φ k)) :=
  rfl

/-- Partial derivative matrix $\frac{\partial \mathbf{A}}{\partial \mathfrak{R}\{\alpha_{r,k}\}} =
\frac{1}{2} \mathbf{A}_k(\vartheta_k, \varphi_k)$ of the composite steering matrix $\mathbf{A}$
with respect to the real part $\mathfrak{R}\{\alpha_{r,k}\}$ of the reflection coefficient of
target $k$. -/
noncomputable def compositeDerivAlphaRe {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (ϑ φ : Fin K → ℝ) (k : Fin K) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (1 / 2 : ℂ) • targetRoundTripSteering Nx Ny κ dx dy (ϑ k) (φ k)

theorem compositeDerivAlphaRe_def {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeDerivAlphaRe Nx Ny κ dx dy ϑ φ k =
      (1 / 2 : ℂ) • targetRoundTripSteering Nx Ny κ dx dy (ϑ k) (φ k) :=
  rfl

/-- Partial derivative matrix $\frac{\partial \mathbf{A}}{\partial \mathfrak{I}\{\alpha_{r,k}\}} =
\frac{j}{2} \mathbf{A}_k(\vartheta_k, \varphi_k)$ of the composite steering matrix $\mathbf{A}$
with respect to the imaginary part $\mathfrak{I}\{\alpha_{r,k}\}$ of the reflection coefficient of
target $k$. -/
noncomputable def compositeDerivAlphaIm {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (ϑ φ : Fin K → ℝ) (k : Fin K) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (Complex.I / 2 : ℂ) • targetRoundTripSteering Nx Ny κ dx dy (ϑ k) (φ k)

theorem compositeDerivAlphaIm_def {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeDerivAlphaIm Nx Ny κ dx dy ϑ φ k =
      (Complex.I / 2 : ℂ) • targetRoundTripSteering Nx Ny κ dx dy (ϑ k) (φ k) :=
  rfl

/-- The imaginary-part reflection derivative satisfies
$\frac{\partial \mathbf{A}}{\partial \mathfrak{I}\{\alpha_{r,k}\}} =
j \frac{\partial \mathbf{A}}{\partial \mathfrak{R}\{\alpha_{r,k}\}}$, matching the Kronecker
factor $\begin{bmatrix} 1 & j \end{bmatrix}^\top \otimes \frac{1}{2} \mathbf{A}_k$. -/
theorem compositeDerivAlphaIm_eq_I_smul_compositeDerivAlphaRe {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeDerivAlphaIm Nx Ny κ dx dy ϑ φ k =
      Complex.I • compositeDerivAlphaRe Nx Ny κ dx dy ϑ φ k := by
  rw [compositeDerivAlphaIm_def, compositeDerivAlphaRe_def, smul_smul]
  congr 1
  ring

/-- Unified family of partial derivative matrices $\frac{\partial \mathbf{A}}{\partial \xi_i}$ of
the composite steering matrix $\mathbf{A}$ indexed by $i \in \mathrm{ParamIdx}(K)$. -/
noncomputable def compositeParamDeriv {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) :
    ParamIdx K → Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ
  | Sum.inl (k, i) =>
      if i = 0 then compositeDerivTheta Nx Ny κ dx dy αr ϑ φ k
      else compositeDerivPhi Nx Ny κ dx dy αr ϑ φ k
  | Sum.inr (k, i) =>
      if i = 0 then compositeDerivAlphaRe Nx Ny κ dx dy ϑ φ k
      else compositeDerivAlphaIm Nx Ny κ dx dy ϑ φ k

@[simp, grind =]
theorem compositeParamDeriv_theta {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeParamDeriv Nx Ny κ dx dy αr ϑ φ (Sum.inl (k, 0)) =
      compositeDerivTheta Nx Ny κ dx dy αr ϑ φ k :=
  rfl

@[simp, grind =]
theorem compositeParamDeriv_phi {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeParamDeriv Nx Ny κ dx dy αr ϑ φ (Sum.inl (k, 1)) =
      compositeDerivPhi Nx Ny κ dx dy αr ϑ φ k :=
  rfl

@[simp, grind =]
theorem compositeParamDeriv_alphaRe {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeParamDeriv Nx Ny κ dx dy αr ϑ φ (Sum.inr (k, 0)) =
      compositeDerivAlphaRe Nx Ny κ dx dy ϑ φ k :=
  rfl

@[simp, grind =]
theorem compositeParamDeriv_alphaIm {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) :
    compositeParamDeriv Nx Ny κ dx dy αr ϑ φ (Sum.inr (k, 1)) =
      compositeDerivAlphaIm Nx Ny κ dx dy ϑ φ k :=
  rfl

/-- Helper lemma for differentiating a finite sum of complex-valued functions of a real variable
by induction on the index `Finset`. -/
private theorem hasDerivAt_finset_sum {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℂ} {f' : ι → ℂ} {t₀ : ℝ}
    (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ j ∈ s, f j t) (∑ j ∈ s, f' j) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const t₀ 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Helper derivative lemma for a finite sum in which only the $k$-th summand varies with a real
parameter $t$. -/
private theorem hasDerivAt_sum_update {K : ℕ} (f : Fin K → ℝ → ℂ) {df : ℂ}
    (k : Fin K) (v : Fin K → ℝ)
    (hk : HasDerivAt (f k) df (v k)) :
    HasDerivAt (fun t : ℝ ↦ ∑ j : Fin K, f j (Function.update v k t j)) df (v k) := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin K, f j (Function.update v k t j))
      (∑ j : Fin K, if j = k then df else 0) (v k) := by
    refine hasDerivAt_finset_sum Finset.univ fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, ↓reduceIte]
      exact hk
    · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
      exact hasDerivAt_const (v k) (f j (v j))
  simpa using hsum

/-- Entrywise derivative of the physical-angle composite steering matrix $\mathbf{A}$ with respect
to the elevation angle $\vartheta_k$ of target $k$:
$\frac{\partial \mathbf{A}}{\partial \vartheta_k} =
\frac{1}{2} \alpha_{r,k} \dot{\mathbf{A}}_{\vartheta_k}$. -/
theorem hasDerivAt_compositeSteeringPhysical_theta {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) (p q : Fin Ny × Fin Nx) :
    HasDerivAt
      (fun ϑk : ℝ ↦
        compositeSteeringPhysical Nx Ny κ dx dy αr (Function.update ϑ k ϑk) φ p q)
      (compositeDerivTheta Nx Ny κ dx dy αr ϑ φ k p q) (ϑ k) := by
  simp only [compositeSteeringPhysical_def, compositeSteering_apply,
    ← targetRoundTripSteering_apply, compositeDerivTheta_def, Matrix.smul_apply, smul_eq_mul]
  have hsum := hasDerivAt_sum_update
    (fun j t ↦ αr j * targetRoundTripSteering Nx Ny κ dx dy t (φ j) p q) k ϑ
    ((hasDerivAt_targetRoundTripSteering_theta Nx Ny κ dx dy (ϑ k) (φ k) p q).const_mul (αr k))
  exact hsum.const_mul (1 / 2 : ℂ)

/-- Entrywise derivative of the physical-angle composite steering matrix $\mathbf{A}$ with respect
to the azimuth angle $\varphi_k$ of target $k$:
$\frac{\partial \mathbf{A}}{\partial \varphi_k} =
\frac{1}{2} \alpha_{r,k} \dot{\mathbf{A}}_{\varphi_k}$. -/
theorem hasDerivAt_compositeSteeringPhysical_phi {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) (p q : Fin Ny × Fin Nx) :
    HasDerivAt
      (fun φk : ℝ ↦
        compositeSteeringPhysical Nx Ny κ dx dy αr ϑ (Function.update φ k φk) p q)
      (compositeDerivPhi Nx Ny κ dx dy αr ϑ φ k p q) (φ k) := by
  simp only [compositeSteeringPhysical_def, compositeSteering_apply,
    ← targetRoundTripSteering_apply, compositeDerivPhi_def, Matrix.smul_apply, smul_eq_mul]
  have hsum := hasDerivAt_sum_update
    (fun j t ↦ αr j * targetRoundTripSteering Nx Ny κ dx dy (ϑ j) t p q) k φ
    ((hasDerivAt_targetRoundTripSteering_phi Nx Ny κ dx dy (ϑ k) (φ k) p q).const_mul (αr k))
  exact hsum.const_mul (1 / 2 : ℂ)

/-- Entrywise derivative of the physical-angle composite steering matrix $\mathbf{A}$ with respect
to the real part $\mathfrak{R}\{\alpha_{r,k}\}$ of the reflection coefficient of target $k$:
$\frac{\partial \mathbf{A}}{\partial \mathfrak{R}\{\alpha_{r,k}\}} =
\frac{1}{2} \mathbf{A}_k(\vartheta_k, \varphi_k)$. -/
theorem hasDerivAt_compositeSteeringPhysical_alphaRe {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) (p q : Fin Ny × Fin Nx) :
    HasDerivAt
      (fun αre : ℝ ↦
        compositeSteeringPhysical Nx Ny κ dx dy
          (Function.update αr k ((αre : ℂ) + Complex.I * ((αr k).im : ℂ))) ϑ φ p q)
      (compositeDerivAlphaRe Nx Ny κ dx dy ϑ φ k p q) (αr k).re := by
  simp only [compositeSteeringPhysical_def, compositeSteering_apply, compositeDerivAlphaRe_def,
    targetRoundTripSteering_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : HasDerivAt
      (fun αre : ℝ ↦ ∑ j : Fin K,
        Function.update αr k ((αre : ℂ) + Complex.I * ((αr k).im : ℂ)) j *
          roundTripSteering Nx Ny (psiX κ dx (ϑ j) (φ j)) (psiY κ dy (ϑ j) (φ j)) p q)
      (∑ j : Fin K, if j = k then
        roundTripSteering Nx Ny (psiX κ dx (ϑ k) (φ k)) (psiY κ dy (ϑ k) (φ k)) p q else 0)
      (αr k).re := by
    refine hasDerivAt_finset_sum Finset.univ fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun αre : ℝ ↦ (αre : ℂ) + Complex.I * ((αr j).im : ℂ))
          1 (αr j).re := by
        simpa using Complex.ofRealCLM.hasDerivAt.add_const (Complex.I * ((αr j).im : ℂ))
      simpa using h1.mul_const
        (roundTripSteering Nx Ny (psiX κ dx (ϑ j) (φ j)) (psiY κ dy (ϑ j) (φ j)) p q)
    · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
      exact hasDerivAt_const (αr k).re _
  simpa using hsum.const_mul (1 / 2 : ℂ)

/-- Entrywise derivative of the physical-angle composite steering matrix $\mathbf{A}$ with respect
to the imaginary part $\mathfrak{I}\{\alpha_{r,k}\}$ of the reflection coefficient of target $k$:
$\frac{\partial \mathbf{A}}{\partial \mathfrak{I}\{\alpha_{r,k}\}} =
\frac{j}{2} \mathbf{A}_k(\vartheta_k, \varphi_k)$. -/
theorem hasDerivAt_compositeSteeringPhysical_alphaIm {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) (k : Fin K) (p q : Fin Ny × Fin Nx) :
    HasDerivAt
      (fun αim : ℝ ↦
        compositeSteeringPhysical Nx Ny κ dx dy
          (Function.update αr k (((αr k).re : ℂ) + Complex.I * (αim : ℂ))) ϑ φ p q)
      (compositeDerivAlphaIm Nx Ny κ dx dy ϑ φ k p q) (αr k).im := by
  simp only [compositeSteeringPhysical_def, compositeSteering_apply, compositeDerivAlphaIm_def,
    targetRoundTripSteering_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : HasDerivAt
      (fun αim : ℝ ↦ ∑ j : Fin K,
        Function.update αr k (((αr k).re : ℂ) + Complex.I * (αim : ℂ)) j *
          roundTripSteering Nx Ny (psiX κ dx (ϑ j) (φ j)) (psiY κ dy (ϑ j) (φ j)) p q)
      (∑ j : Fin K, if j = k then
        Complex.I *
          roundTripSteering Nx Ny (psiX κ dx (ϑ k) (φ k)) (psiY κ dy (ϑ k) (φ k)) p q else 0)
      (αr k).im := by
    refine hasDerivAt_finset_sum Finset.univ fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun αim : ℝ ↦ ((αr j).re : ℂ) + Complex.I * (αim : ℂ))
          Complex.I (αr j).im := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).const_add
          ((αr j).re : ℂ)
      exact h1.mul_const
        (roundTripSteering Nx Ny (psiX κ dx (ϑ j) (φ j)) (psiY κ dy (ϑ j) (φ j)) p q)
    · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
      exact hasDerivAt_const (αr k).im _
  convert hsum.const_mul (1 / 2 : ℂ) using 1
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The partial derivative matrix $\frac{\partial \boldsymbol{\mu}}{\partial \xi_i} =
\frac{\partial \mathbf{A}}{\partial \xi_i} \mathbf{W} \mathbf{S}$ of the noise-free received signal
$\boldsymbol{\mu} = \mathbf{A} \mathbf{W} \mathbf{S}$ with respect to parameter $i$. -/
def signalParamDeriv {π ι μ τ : Type*} [Fintype ι] [Fintype μ]
    (dA : π → Matrix ι ι ℂ) (W : Matrix ι μ ℂ) (S : Matrix μ τ ℂ) (i : π) :
    Matrix ι τ ℂ :=
  dA i * W * S

theorem signalParamDeriv_def {π ι μ τ : Type*} [Fintype ι] [Fintype μ]
    (dA : π → Matrix ι ι ℂ) (W : Matrix ι μ ℂ) (S : Matrix μ τ ℂ) (i : π) :
    signalParamDeriv dA W S i = dA i * W * S :=
  rfl

/-- Linearity of `noiselessSignal` under entrywise differentiation of the steering matrix
$\mathbf{A}(x)$: if $\frac{\partial \mathbf{A}}{\partial x} = \dot{\mathbf{A}}$, then
$\frac{\partial (\mathbf{A}\mathbf{W}\mathbf{S})}{\partial x} =
\dot{\mathbf{A}}\mathbf{W}\mathbf{S}$. -/
theorem hasDerivAt_noiselessSignal_apply {ι μ τ : Type*} [Fintype ι] [Fintype μ]
    {A : ℝ → Matrix ι ι ℂ} {dA : Matrix ι ι ℂ} {t₀ : ℝ}
    (W : Matrix ι μ ℂ) (S : Matrix μ τ ℂ) (p : ι) (t : τ)
    (hA : ∀ i j : ι, HasDerivAt (fun x : ℝ ↦ A x i j) (dA i j) t₀) :
    HasDerivAt (fun x : ℝ ↦ noiselessSignal (A x) W S p t)
      ((dA * W * S) p t) t₀ := by
  simp only [noiselessSignal_def, Matrix.mul_apply]
  refine hasDerivAt_finset_sum Finset.univ fun m _ ↦ ?_
  refine (hasDerivAt_finset_sum Finset.univ fun q _ ↦ ?_).mul_const (S m t)
  exact (hA p q).mul_const (W q m)

/-- Derivative of the noise-free received signal $\boldsymbol{\mu} = \mathbf{A}\mathbf{W}\mathbf{S}$
with respect to the elevation angle $\vartheta_k$ of target $k$:
$\frac{\partial \boldsymbol{\mu}}{\partial \vartheta_k} =
\frac{\partial \mathbf{A}}{\partial \vartheta_k} \mathbf{W} \mathbf{S} =
\frac{1}{2} \alpha_{r,k} \dot{\mathbf{A}}_{\vartheta_k} \mathbf{W} \mathbf{S}$. -/
theorem hasDerivAt_noiselessSignal_theta {K : ℕ} {μ τ : Type*} [Fintype μ]
    (Nx Ny : ℕ) (κ dx dy : ℝ) (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ)
    (W : Matrix (Fin Ny × Fin Nx) μ ℂ) (S : Matrix μ τ ℂ)
    (k : Fin K) (p : Fin Ny × Fin Nx) (t : τ) :
    HasDerivAt
      (fun ϑk : ℝ ↦
        noiselessSignal
          (compositeSteeringPhysical Nx Ny κ dx dy αr (Function.update ϑ k ϑk) φ) W S p t)
      (signalParamDeriv (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ) W S (Sum.inl (k, 0)) p t)
      (ϑ k) := by
  rw [signalParamDeriv_def, compositeParamDeriv_theta]
  exact hasDerivAt_noiselessSignal_apply W S p t
    (hasDerivAt_compositeSteeringPhysical_theta Nx Ny κ dx dy αr ϑ φ k)

/-- Derivative of the noise-free received signal $\boldsymbol{\mu} = \mathbf{A}\mathbf{W}\mathbf{S}$
with respect to the azimuth angle $\varphi_k$ of target $k$:
$\frac{\partial \boldsymbol{\mu}}{\partial \varphi_k} =
\frac{\partial \mathbf{A}}{\partial \varphi_k} \mathbf{W} \mathbf{S} =
\frac{1}{2} \alpha_{r,k} \dot{\mathbf{A}}_{\varphi_k} \mathbf{W} \mathbf{S}$. -/
theorem hasDerivAt_noiselessSignal_phi {K : ℕ} {μ τ : Type*} [Fintype μ]
    (Nx Ny : ℕ) (κ dx dy : ℝ) (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ)
    (W : Matrix (Fin Ny × Fin Nx) μ ℂ) (S : Matrix μ τ ℂ)
    (k : Fin K) (p : Fin Ny × Fin Nx) (t : τ) :
    HasDerivAt
      (fun φk : ℝ ↦
        noiselessSignal
          (compositeSteeringPhysical Nx Ny κ dx dy αr ϑ (Function.update φ k φk)) W S p t)
      (signalParamDeriv (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ) W S (Sum.inl (k, 1)) p t)
      (φ k) := by
  rw [signalParamDeriv_def, compositeParamDeriv_phi]
  exact hasDerivAt_noiselessSignal_apply W S p t
    (hasDerivAt_compositeSteeringPhysical_phi Nx Ny κ dx dy αr ϑ φ k)

/-- Derivative of the noise-free received signal $\boldsymbol{\mu} = \mathbf{A}\mathbf{W}\mathbf{S}$
with respect to the real part $\mathfrak{R}\{\alpha_{r,k}\}$ of the reflection coefficient of
target $k$:
$\frac{\partial \boldsymbol{\mu}}{\partial \mathfrak{R}\{\alpha_{r,k}\}} =
\frac{1}{2} \mathbf{A}_k \mathbf{W} \mathbf{S}$. -/
theorem hasDerivAt_noiselessSignal_alphaRe {K : ℕ} {μ τ : Type*} [Fintype μ]
    (Nx Ny : ℕ) (κ dx dy : ℝ) (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ)
    (W : Matrix (Fin Ny × Fin Nx) μ ℂ) (S : Matrix μ τ ℂ)
    (k : Fin K) (p : Fin Ny × Fin Nx) (t : τ) :
    HasDerivAt
      (fun αre : ℝ ↦
        noiselessSignal
          (compositeSteeringPhysical Nx Ny κ dx dy
            (Function.update αr k ((αre : ℂ) + Complex.I * ((αr k).im : ℂ))) ϑ φ) W S p t)
      (signalParamDeriv (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ) W S (Sum.inr (k, 0)) p t)
      (αr k).re := by
  rw [signalParamDeriv_def, compositeParamDeriv_alphaRe]
  exact hasDerivAt_noiselessSignal_apply W S p t
    (hasDerivAt_compositeSteeringPhysical_alphaRe Nx Ny κ dx dy αr ϑ φ k)

/-- Derivative of the noise-free received signal $\boldsymbol{\mu} = \mathbf{A}\mathbf{W}\mathbf{S}$
with respect to the imaginary part $\mathfrak{I}\{\alpha_{r,k}\}$ of the reflection coefficient of
target $k$:
$\frac{\partial \boldsymbol{\mu}}{\partial \mathfrak{I}\{\alpha_{r,k}\}} =
\frac{j}{2} \mathbf{A}_k \mathbf{W} \mathbf{S}$. -/
theorem hasDerivAt_noiselessSignal_alphaIm {K : ℕ} {μ τ : Type*} [Fintype μ]
    (Nx Ny : ℕ) (κ dx dy : ℝ) (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ)
    (W : Matrix (Fin Ny × Fin Nx) μ ℂ) (S : Matrix μ τ ℂ)
    (k : Fin K) (p : Fin Ny × Fin Nx) (t : τ) :
    HasDerivAt
      (fun αim : ℝ ↦
        noiselessSignal
          (compositeSteeringPhysical Nx Ny κ dx dy
            (Function.update αr k (((αr k).re : ℂ) + Complex.I * (αim : ℂ))) ϑ φ) W S p t)
      (signalParamDeriv (compositeParamDeriv Nx Ny κ dx dy αr ϑ φ) W S (Sum.inr (k, 1)) p t)
      (αr k).im := by
  rw [signalParamDeriv_def, compositeParamDeriv_alphaIm]
  exact hasDerivAt_noiselessSignal_apply W S p t
    (hasDerivAt_compositeSteeringPhysical_alphaIm Nx Ny κ dx dy αr ϑ φ k)

/-! ### Section 3: Fisher Information Matrix (FIM) and Cramér–Rao Bound (CRB) -/

/-- The Fisher information matrix (FIM) $\mathbf{J}$ defined directly from the signal partial
derivatives $\frac{\partial \boldsymbol{\mu}}{\partial \xi_i}$ across $L$ snapshots:
$[\mathbf{J}]_{i, j} = \frac{2}{\sigma_r^2}
\mathfrak{R}\left\{\mathrm{tr}\left(\left(\frac{\partial \boldsymbol{\mu}}{\partial \xi_i}\right)^H
\frac{\partial \boldsymbol{\mu}}{\partial \xi_j}\right)\right\}$. -/
noncomputable def fimFromSignal {π ι τ : Type*} [Fintype ι] [Fintype τ]
    (σrSq : ℝ) (dμ : π → Matrix ι τ ℂ) : Matrix π π ℝ :=
  Matrix.of fun i j ↦ (2 / σrSq) * Complex.re ((dμ i)ᴴ * dμ j).trace

theorem fimFromSignal_def {π ι τ : Type*} [Fintype ι] [Fintype τ]
    (σrSq : ℝ) (dμ : π → Matrix ι τ ℂ) :
    fimFromSignal σrSq dμ =
      Matrix.of fun i j ↦ (2 / σrSq) * Complex.re ((dμ i)ᴴ * dμ j).trace :=
  rfl

@[simp, grind =]
theorem fimFromSignal_apply {π ι τ : Type*} [Fintype ι] [Fintype τ]
    (σrSq : ℝ) (dμ : π → Matrix ι τ ℂ) (i j : π) :
    fimFromSignal σrSq dμ i j = (2 / σrSq) * Complex.re ((dμ i)ᴴ * dμ j).trace :=
  rfl

/-- Expansion of the raw-observation FIM entry as a sum of column inner products across snapshots
$\ell \in \tau$:
$[\mathbf{J}]_{i, j} = \frac{2}{\sigma_r^2} \mathfrak{R}\left\{\sum_{\ell=1}^L
\frac{\partial \boldsymbol{\mu}[\ell]^H}{\partial \xi_i}
\frac{\partial \boldsymbol{\mu}[\ell]}{\partial \xi_j}\right\}$. -/
theorem fimFromSignal_apply_eq_sum_snapshots {π ι τ : Type*} [Fintype ι] [Fintype τ]
    (σrSq : ℝ) (dμ : π → Matrix ι τ ℂ) (i j : π) :
    fimFromSignal σrSq dμ i j =
      (2 / σrSq) * Complex.re (∑ l : τ, ∑ n : ι, star (dμ i n l) * dμ j n l) := by
  simp [fimFromSignal_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- The Fisher information matrix (FIM) $\mathbf{J}$ expressed as a function of the transmit
covariance matrix $\mathbf{R}_x = \mathbf{W} \mathbf{W}^H$:
$[\mathbf{J}]_{i, j} = \frac{2 L}{\sigma_r^2}
\mathfrak{R}\left\{\mathrm{tr}\left(\frac{\partial \mathbf{A}^H}{\partial \xi_i}
\frac{\partial \mathbf{A}}{\partial \xi_j} \mathbf{R}_x\right)\right\}$. -/
noncomputable def fimFromCov {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) : Matrix π π ℝ :=
  Matrix.of fun i j ↦ (2 * L / σrSq) * Complex.re ((dA i)ᴴ * dA j * Rx).trace

theorem fimFromCov_def {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    fimFromCov L σrSq dA Rx =
      Matrix.of fun i j ↦ (2 * L / σrSq) * Complex.re ((dA i)ᴴ * dA j * Rx).trace :=
  rfl

@[simp, grind =]
theorem fimFromCov_apply {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) (i j : π) :
    fimFromCov L σrSq dA Rx i j =
      (2 * L / σrSq) * Complex.re ((dA i)ᴴ * dA j * Rx).trace :=
  rfl

/-- Fundamental FIM trace reduction: under the orthogonal waveform condition
$\mathbf{S} \mathbf{S}^H = L \mathbf{I}$, the raw-observation FIM of
$\frac{\partial \boldsymbol{\mu}}{\partial \xi_i} =
\frac{\partial \mathbf{A}}{\partial \xi_i} \mathbf{W} \mathbf{S}$ reduces to the covariance-trace
FIM evaluated at $\mathbf{R}_x = \mathbf{W} \mathbf{W}^H$. -/
theorem fimFromSignal_signalParamDeriv_eq_fimFromCov
    {π ι μ τ : Type*} [Fintype ι] [Fintype μ] [Fintype τ] [DecidableEq μ]
    {L : ℝ} (σrSq : ℝ) (dA : π → Matrix ι ι ℂ)
    (W : Matrix ι μ ℂ) {S : Matrix μ τ ℂ} (hS : IsOrthogonalWaveform L S) :
    fimFromSignal σrSq (signalParamDeriv dA W S) = fimFromCov L σrSq dA (W * Wᴴ) := by
  rw [isOrthogonalWaveform_iff] at hS
  ext i j
  rw [fimFromSignal_apply, fimFromCov_apply]
  have htr : ((signalParamDeriv dA W S i)ᴴ * signalParamDeriv dA W S j).trace =
      (L : ℂ) * ((dA i)ᴴ * dA j * (W * Wᴴ)).trace := by
    let X : Matrix μ μ ℂ := (dA i * W)ᴴ * (dA j * W)
    have h1 : (signalParamDeriv dA W S i)ᴴ * signalParamDeriv dA W S j = Sᴴ * (X * S) := by
      simp only [signalParamDeriv_def, X, conjTranspose_mul, Matrix.mul_assoc]
    have h2 : (Sᴴ * (X * S)).trace = (X * (S * Sᴴ)).trace := by
      rw [Matrix.trace_mul_comm Sᴴ (X * S), Matrix.mul_assoc]
    have h3 : (X * (S * Sᴴ)).trace = (L : ℂ) * X.trace := by
      rw [hS, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have h4 : X.trace = ((dA i)ᴴ * dA j * (W * Wᴴ)).trace := by
      have hX : X = Wᴴ * ((dA i)ᴴ * dA j * W) := by
        simp only [X, conjTranspose_mul, Matrix.mul_assoc]
      rw [hX, Matrix.trace_mul_comm Wᴴ ((dA i)ᴴ * dA j * W), Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
  rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- When the transmit covariance matrix $\mathbf{R}_x$ is Hermitian, the Fisher information matrix
`fimFromCov L σrSq dA Rx` is symmetric. -/
theorem transpose_fimFromCov {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) {Rx : Matrix ι ι ℂ} (hRx : Rx.IsHermitian) :
    (fimFromCov L σrSq dA Rx)ᵀ = fimFromCov L σrSq dA Rx := by
  ext i j
  rw [Matrix.transpose_apply, fimFromCov_apply, fimFromCov_apply]
  congr 1
  let M : Matrix ι ι ℂ := (dA i)ᴴ * dA j * Rx
  have hM_conj : Mᴴ = Rx * ((dA j)ᴴ * dA i) := by
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, hRx.eq, Matrix.mul_assoc]
  have htr : ((dA j)ᴴ * dA i * Rx).trace = star M.trace := by
    calc ((dA j)ᴴ * dA i * Rx).trace
      _ = (Rx * ((dA j)ᴴ * dA i)).trace := by
          rw [Matrix.trace_mul_comm ((dA j)ᴴ * dA i) Rx]
      _ = Mᴴ.trace := by rw [hM_conj]
      _ = star M.trace := Matrix.trace_conjTranspose M
  rw [htr, RCLike.star_def, Complex.conj_re]

/-- When the transmit covariance matrix $\mathbf{R}_x$ is Hermitian, the real Fisher information
matrix `fimFromCov L σrSq dA Rx` is Hermitian. -/
theorem isHermitian_fimFromCov {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) {Rx : Matrix ι ι ℂ} (hRx : Rx.IsHermitian) :
    (fimFromCov L σrSq dA Rx).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_fimFromCov L σrSq dA hRx

/-- The angle-angle block $\mathbf{J}_{\boldsymbol{\theta}\boldsymbol{\theta}} \in
\mathbb{R}^{2K \times 2K}$ of the $4K \times 4K$ Fisher information matrix. -/
noncomputable def fimThetaTheta {K : ℕ} {ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : ParamIdx K → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℝ :=
  (fimFromCov L σrSq dA Rx).toBlocks₁₁

theorem fimThetaTheta_def {K : ℕ} {ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : ParamIdx K → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    fimThetaTheta L σrSq dA Rx = (fimFromCov L σrSq dA Rx).toBlocks₁₁ :=
  rfl

/-- The angle-reflection cross-information block
$\mathbf{J}_{\boldsymbol{\theta}\boldsymbol{\alpha}} \in \mathbb{R}^{2K \times 2K}$ of the
$4K \times 4K$ Fisher information matrix. -/
noncomputable def fimThetaAlpha {K : ℕ} {ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : ParamIdx K → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℝ :=
  (fimFromCov L σrSq dA Rx).toBlocks₁₂

theorem fimThetaAlpha_def {K : ℕ} {ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : ParamIdx K → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    fimThetaAlpha L σrSq dA Rx = (fimFromCov L σrSq dA Rx).toBlocks₁₂ :=
  rfl

/-- The reflection-reflection block $\mathbf{J}_{\boldsymbol{\alpha}\boldsymbol{\alpha}} \in
\mathbb{R}^{2K \times 2K}$ of the $4K \times 4K$ Fisher information matrix. -/
noncomputable def fimAlphaAlpha {K : ℕ} {ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : ParamIdx K → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℝ :=
  (fimFromCov L σrSq dA Rx).toBlocks₂₂

theorem fimAlphaAlpha_def {K : ℕ} {ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : ParamIdx K → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    fimAlphaAlpha L σrSq dA Rx = (fimFromCov L σrSq dA Rx).toBlocks₂₂ :=
  rfl

/-- Symmetric $2 \times 2$ block decomposition of the $4K \times 4K$ Fisher information matrix:
$\mathbf{J} = \begin{bmatrix} \mathbf{J}_{\boldsymbol{\theta}\boldsymbol{\theta}} &
\mathbf{J}_{\boldsymbol{\theta}\boldsymbol{\alpha}} \\
\mathbf{J}_{\boldsymbol{\theta}\boldsymbol{\alpha}}^\top &
\mathbf{J}_{\boldsymbol{\alpha}\boldsymbol{\alpha}} \end{bmatrix}$. -/
theorem fimFromCov_eq_fromBlocks {K : ℕ} {ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : ParamIdx K → Matrix ι ι ℂ) {Rx : Matrix ι ι ℂ} (hRx : Rx.IsHermitian) :
    fimFromCov L σrSq dA Rx =
      Matrix.fromBlocks
        (fimThetaTheta L σrSq dA Rx)
        (fimThetaAlpha L σrSq dA Rx)
        (fimThetaAlpha L σrSq dA Rx)ᵀ
        (fimAlphaAlpha L σrSq dA Rx) := by
  have h21 : (fimFromCov L σrSq dA Rx).toBlocks₂₁ = (fimThetaAlpha L σrSq dA Rx)ᵀ := by
    ext i j
    change fimFromCov L σrSq dA Rx (Sum.inr i) (Sum.inl j) =
      fimFromCov L σrSq dA Rx (Sum.inl j) (Sum.inr i)
    rw [← Matrix.transpose_apply (fimFromCov L σrSq dA Rx), transpose_fimFromCov L σrSq dA hRx]
  rw [← h21, fimThetaTheta_def, fimThetaAlpha_def, fimAlphaAlpha_def, Matrix.fromBlocks_toBlocks]

/-- At zero transmit covariance $\mathbf{R}_x = \mathbf{0}$, the Fisher information matrix is
zero. -/
@[simp, grind =]
theorem fimFromCov_zero {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) :
    fimFromCov L σrSq dA (0 : Matrix ι ι ℂ) = 0 := by
  ext i j
  simp [fimFromCov_apply]

/-- Additivity of the Fisher information matrix `fimFromCov` with respect to the transmit
covariance matrix $\mathbf{R}_x$. -/
theorem fimFromCov_add {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (Rx₁ Rx₂ : Matrix ι ι ℂ) :
    fimFromCov L σrSq dA (Rx₁ + Rx₂) =
      fimFromCov L σrSq dA Rx₁ + fimFromCov L σrSq dA Rx₂ := by
  ext i j
  simp only [fimFromCov_apply, Matrix.add_apply, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  ring

/-- Real-scalar homogeneity of the Fisher information matrix `fimFromCov` with respect to the
transmit covariance matrix $\mathbf{R}_x$. -/
theorem fimFromCov_smul {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (c : ℝ) (Rx : Matrix ι ι ℂ) :
    fimFromCov L σrSq dA (c • Rx) = c • fimFromCov L σrSq dA Rx := by
  ext i j
  simp only [fimFromCov_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    smul_eq_mul]
  ring

/-- Complex-cast real-scalar homogeneity of the Fisher information matrix `fimFromCov` with respect
to the transmit covariance matrix $\mathbf{R}_x$. -/
theorem fimFromCov_ofReal_smul {π ι : Type*} [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (c : ℝ) (Rx : Matrix ι ι ℂ) :
    fimFromCov L σrSq dA ((c : ℂ) • Rx) = c • fimFromCov L σrSq dA Rx :=
  fimFromCov_smul L σrSq dA c Rx

/-- For any positive semidefinite transmit covariance matrix $\mathbf{R}_x \succeq \mathbf{0}$,
snapshot length $L \ge 0$, and positive noise variance $\sigma_r^2 > 0$, the Fisher information
matrix `fimFromCov L σrSq dA Rx` is positive semidefinite. -/
theorem posSemidef_fimFromCov {π ι : Type*} [Fintype ι]
    {L σrSq : ℝ} (hL : 0 ≤ L) (hσ : 0 < σrSq)
    (dA : π → Matrix ι ι ℂ) {Rx : Matrix ι ι ℂ} (hRx : Rx.PosSemidef) :
    (fimFromCov L σrSq dA Rx).PosSemidef := by
  refine ⟨isHermitian_fimFromCov L σrSq dA hRx.isHermitian, fun v ↦ ?_⟩
  let B : Matrix ι ι ℂ := ∑ i ∈ v.support, (v i : ℂ) • dA i
  have hquad :
      (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * fimFromCov L σrSq dA Rx i j * xj) =
        (2 * L / σrSq) * Complex.re ((Bᴴ)ᴴ * Rx * Bᴴ).trace := by
    have htr_comm : ((Bᴴ)ᴴ * Rx * Bᴴ).trace = (Bᴴ * B * Rx).trace := by
      rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm (B * Rx) Bᴴ, Matrix.mul_assoc]
    rw [htr_comm]
    have hB : (Bᴴ * B * Rx).trace =
        ∑ i ∈ v.support, ∑ j ∈ v.support,
          (v i : ℂ) * (v j : ℂ) * ((dA i)ᴴ * dA j * Rx).trace := by
      have hB1 : Bᴴ * B =
          ∑ i ∈ v.support, ∑ j ∈ v.support, ((v i : ℂ) * (v j : ℂ)) • ((dA i)ᴴ * dA j) := by
        simp only [B, conjTranspose_sum, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hB1, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hB, Complex.re_sum, Finset.mul_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum, Finset.mul_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fimFromCov_apply, star_trivial, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hquad]
  have hPSD : ((Bᴴ)ᴴ * Rx * Bᴴ).PosSemidef := hRx.conjTranspose_mul_mul_same Bᴴ
  have htr_nonneg : 0 ≤ Complex.re ((Bᴴ)ᴴ * Rx * Bᴴ).trace :=
    (Complex.nonneg_iff.mp hPSD.trace_nonneg).1
  have hcoef : 0 ≤ 2 * L / σrSq := div_nonneg (by linarith) hσ.le
  exact mul_nonneg hcoef htr_nonneg

/-- The Cramér–Rao bound (CRB) matrix $\boldsymbol{\Xi} = \mathbf{J}^{-1}$ defined as the matrix
inverse of the Fisher information matrix $\mathbf{J}$. -/
noncomputable def crbMatrix {π : Type*} [Fintype π] [DecidableEq π]
    (J : Matrix π π ℝ) : Matrix π π ℝ :=
  J⁻¹

theorem crbMatrix_def {π : Type*} [Fintype π] [DecidableEq π]
    (J : Matrix π π ℝ) :
    crbMatrix J = J⁻¹ :=
  rfl

/-- The total CRB objective $\mathrm{tr}(\boldsymbol{\Xi}) =
\mathrm{tr}(\mathbf{J}(\mathbf{R}_x)^{-1})$ evaluated at a transmit covariance matrix
$\mathbf{R}_x$. -/
noncomputable def crbTraceCov {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) : ℝ :=
  (crbMatrix (fimFromCov L σrSq dA Rx)).trace

theorem crbTraceCov_def {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    crbTraceCov L σrSq dA Rx = (crbMatrix (fimFromCov L σrSq dA Rx)).trace :=
  rfl

/-- The weighted CRB objective $\sum_{i} w_i [\boldsymbol{\Xi}]_{i,i} =
\sum_{i} w_i [\mathbf{J}(\mathbf{R}_x)^{-1}]_{i,i}$ with parameter weights $w_i$. -/
noncomputable def weightedCrbCov {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (w : π → ℝ) (Rx : Matrix ι ι ℂ) : ℝ :=
  ∑ i : π, w i * (crbMatrix (fimFromCov L σrSq dA Rx)) i i

theorem weightedCrbCov_def {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (w : π → ℝ) (Rx : Matrix ι ι ℂ) :
    weightedCrbCov L σrSq dA w Rx =
      ∑ i : π, w i * (crbMatrix (fimFromCov L σrSq dA Rx)) i i :=
  rfl

/-- With uniform unit weights $w_i = 1$, the weighted CRB objective coincides with the total CRB
trace objective $\mathrm{tr}(\boldsymbol{\Xi})$. -/
@[simp, grind =]
theorem weightedCrbCov_one {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (Rx : Matrix ι ι ℂ) :
    weightedCrbCov L σrSq dA (fun _ ↦ 1) Rx = crbTraceCov L σrSq dA Rx := by
  simp [weightedCrbCov_def, crbTraceCov_def, Matrix.trace]

/-- Every diagonal entry of the CRB matrix $\boldsymbol{\Xi} = \mathbf{J}^{-1}$ is strictly
positive whenever the Fisher information matrix $\mathbf{J}$ is positive definite. -/
theorem crbMatrix_diag_pos_of_posDef {π : Type*} [Fintype π] [DecidableEq π]
    {J : Matrix π π ℝ} (hJ : J.PosDef) (k : π) :
    0 < crbMatrix J k k := by
  rw [crbMatrix_def]
  exact hJ.inv.diag_pos

/-- Whenever the Fisher information matrix $\mathbf{J}(\mathbf{R}_x)$ is positive definite on a
nonempty parameter index set, the total CRB trace $\mathrm{tr}(\mathbf{J}(\mathbf{R}_x)^{-1})$
is strictly positive. -/
theorem crbTraceCov_pos_of_posDef {π ι : Type*} [Fintype π] [DecidableEq π] [Nonempty π]
    [Fintype ι] {L σrSq : ℝ} {dA : π → Matrix ι ι ℂ} {Rx : Matrix ι ι ℂ}
    (hJ : (fimFromCov L σrSq dA Rx).PosDef) :
    0 < crbTraceCov L σrSq dA Rx := by
  rw [crbTraceCov_def, crbMatrix_def]
  exact hJ.inv.trace_pos

/-- Whenever the Fisher information matrix $\mathbf{J}(\mathbf{R}_x)$ is positive definite and
the parameter weights are nonnegative, the weighted CRB objective is nonnegative. -/
theorem weightedCrbCov_nonneg_of_posDef {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι]
    {L σrSq : ℝ} {dA : π → Matrix ι ι ℂ} {w : π → ℝ} {Rx : Matrix ι ι ℂ}
    (hw : ∀ k, 0 ≤ w k) (hJ : (fimFromCov L σrSq dA Rx).PosDef) :
    0 ≤ weightedCrbCov L σrSq dA w Rx := by
  rw [weightedCrbCov_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (crbMatrix_diag_pos_of_posDef hJ k).le

/-- Whenever the Fisher information matrix $\mathbf{J}(\mathbf{R}_x)$ is positive definite on a
nonempty parameter index set and the parameter weights are strictly positive, the weighted CRB
objective is strictly positive. -/
theorem weightedCrbCov_pos_of_posDef {π ι : Type*} [Fintype π] [DecidableEq π] [Nonempty π]
    [Fintype ι] {L σrSq : ℝ} {dA : π → Matrix ι ι ℂ} {w : π → ℝ} {Rx : Matrix ι ι ℂ}
    (hw : ∀ k, 0 < w k) (hJ : (fimFromCov L σrSq dA Rx).PosDef) :
    0 < weightedCrbCov L σrSq dA w Rx := by
  rw [weightedCrbCov_def]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (hw k) (crbMatrix_diag_pos_of_posDef hJ k))
    Finset.univ_nonempty

/-! ### Section 4: Equivalence of MiLAC-Aided and Digital Beamforming in Terms of CRB -/

/-- Under orthogonal waveforms $\mathbf{S}_1 \mathbf{S}_1^H = L \mathbf{I}$ and
$\mathbf{S}_2 \mathbf{S}_2^H = L \mathbf{I}$, any two transmit beamforming matrices $\mathbf{W}_1$
and $\mathbf{W}_2$ that produce the same transmit covariance
$\mathbf{W}_1 \mathbf{W}_1^H = \mathbf{W}_2 \mathbf{W}_2^H$ yield identical raw-observation Fisher
information matrices. -/
theorem fimFromSignal_eq_of_mul_conjTranspose_eq
    {π ι μ₁ μ₂ τ : Type*} [Fintype ι] [Fintype μ₁] [Fintype μ₂] [Fintype τ]
    [DecidableEq μ₁] [DecidableEq μ₂]
    {L : ℝ} (σrSq : ℝ) (dA : π → Matrix ι ι ℂ)
    {W₁ : Matrix ι μ₁ ℂ} {W₂ : Matrix ι μ₂ ℂ}
    {S₁ : Matrix μ₁ τ ℂ} {S₂ : Matrix μ₂ τ ℂ}
    (hS₁ : IsOrthogonalWaveform L S₁) (hS₂ : IsOrthogonalWaveform L S₂)
    (hW : W₁ * W₁ᴴ = W₂ * W₂ᴴ) :
    fimFromSignal σrSq (signalParamDeriv dA W₁ S₁) =
      fimFromSignal σrSq (signalParamDeriv dA W₂ S₂) := by
  rw [fimFromSignal_signalParamDeriv_eq_fimFromCov σrSq dA W₁ hS₁,
    fimFromSignal_signalParamDeriv_eq_fimFromCov σrSq dA W₂ hS₂, hW]

/-- Under orthogonal waveforms $\mathbf{S} \mathbf{S}^H = L \mathbf{I}$, any two transmit
beamforming matrices $\mathbf{W}_1, \mathbf{W}_2 \in \mathbb{C}^{N \times M}$ sharing the same
transmit covariance $\mathbf{W}_1 \mathbf{W}_1^H = \mathbf{W}_2 \mathbf{W}_2^H$ yield identical
CRB matrices. -/
theorem crbMatrix_fimFromSignal_eq_of_mul_conjTranspose_eq
    {π ι μ τ : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [Fintype μ] [Fintype τ]
    [DecidableEq μ]
    {L : ℝ} (σrSq : ℝ) (dA : π → Matrix ι ι ℂ)
    {W₁ W₂ : Matrix ι μ ℂ} {S : Matrix μ τ ℂ}
    (hS : IsOrthogonalWaveform L S) (hW : W₁ * W₁ᴴ = W₂ * W₂ᴴ) :
    crbMatrix (fimFromSignal σrSq (signalParamDeriv dA W₁ S)) =
      crbMatrix (fimFromSignal σrSq (signalParamDeriv dA W₂ S)) := by
  rw [fimFromSignal_eq_of_mul_conjTranspose_eq σrSq dA hS hS hW]

/-- Helper lemma expressing the image of `W ↦ f (W * Wᴴ)` over `milacBeamformingSetScattering PT`
as the image of `f` over `milacCovarianceSetScattering PT`. -/
theorem image_covObjective_milacBeamformingSetScattering_eq_digitalBeamformingSet
    {ι α : Type*} [Fintype ι] [DecidableEq ι] (f : Matrix ι ι ℂ → α) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' milacBeamformingSetScattering PT =
      (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' digitalBeamformingSet PT := by
  have h1 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' milacBeamformingSetScattering PT =
      f '' milacCovarianceSetScattering PT := by
    ext y
    simp
  have h2 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' digitalBeamformingSet PT =
      f '' digitalCovarianceSet PT := by
    ext y
    simp
  rw [h1, h2, milacCovarianceSetScattering_eq_psdTraceBoundedSet,
    digitalCovarianceSet_eq_psdTraceBoundedSet]

/-- Helper lemma expressing the image of `W ↦ f (W * Wᴴ)` over `digitalBeamformingSet PT` as the
image of `f` over `psdTraceBoundedSet PT`. -/
theorem image_covObjective_digitalBeamformingSet_eq_psdTraceBoundedSet
    {ι α : Type*} [Fintype ι] (f : Matrix ι ι ℂ → α) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' digitalBeamformingSet PT =
      f '' psdTraceBoundedSet PT := by
  have h : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' digitalBeamformingSet PT =
      f '' digitalCovarianceSet PT := by
    ext y
    simp
  rw [h, digitalCovarianceSet_eq_psdTraceBoundedSet]

/-- The set of Fisher information matrices achievable by MiLAC-aided transmit beamforming
$\mathcal{W}_{\mathsf{MiLAC}}(P_T)$ equals the set of Fisher information matrices achievable by
fully-digital transmit beamforming $\mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem image_fimFromCov_milacBeamformingSet_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ fimFromCov L σrSq dA (W * Wᴴ)) '' milacBeamformingSet PT =
      (fun W : Matrix ι ι ℂ ↦ fimFromCov L σrSq dA (W * Wᴴ)) '' digitalBeamformingSet PT :=
  image_covObjective_milacBeamformingSet_eq_digitalBeamformingSet (fimFromCov L σrSq dA) PT

/-- The set of Fisher information matrices achievable by the scattering-matrix MiLAC beamforming
set $\mathcal{W}_{\mathsf{MiLAC}}^{(0)}(P_T)$ equals the set of Fisher information matrices
achievable by fully-digital transmit beamforming $\mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem image_fimFromCov_milacBeamformingSetScattering_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ fimFromCov L σrSq dA (W * Wᴴ)) ''
        milacBeamformingSetScattering PT =
      (fun W : Matrix ι ι ℂ ↦ fimFromCov L σrSq dA (W * Wᴴ)) '' digitalBeamformingSet PT :=
  image_covObjective_milacBeamformingSetScattering_eq_digitalBeamformingSet
    (fimFromCov L σrSq dA) PT

/-- The set of Fisher information matrices achievable by MiLAC-aided transmit beamforming equals
the image of the positive semidefinite trace-bounded covariance set
$\{\mathbf{R}_x \succeq \mathbf{0} \mid \mathrm{tr}(\mathbf{R}_x) \le P_T\}$. -/
theorem image_fimFromCov_milacBeamformingSet_eq_psdTraceBoundedSet
    {π ι : Type*} [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ fimFromCov L σrSq dA (W * Wᴴ)) '' milacBeamformingSet PT =
      fimFromCov L σrSq dA '' psdTraceBoundedSet PT := by
  rw [image_fimFromCov_milacBeamformingSet_eq_digitalBeamformingSet,
    image_covObjective_digitalBeamformingSet_eq_psdTraceBoundedSet]

/-- Under orthogonal waveforms $\mathbf{S} \mathbf{S}^H = L \mathbf{I}$, the set of raw-observation
Fisher information matrices achievable by MiLAC-aided transmit beamforming equals that of
fully-digital transmit beamforming. -/
theorem image_fimFromSignal_milacBeamformingSet_eq_digitalBeamformingSet
    {π ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    {L : ℝ} (σrSq : ℝ) (dA : π → Matrix ι ι ℂ) {S : Matrix ι τ ℂ}
    (hS : IsOrthogonalWaveform L S) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ fimFromSignal σrSq (signalParamDeriv dA W S)) ''
        milacBeamformingSet PT =
      (fun W : Matrix ι ι ℂ ↦ fimFromSignal σrSq (signalParamDeriv dA W S)) ''
        digitalBeamformingSet PT := by
  have hfun : (fun W : Matrix ι ι ℂ ↦ fimFromSignal σrSq (signalParamDeriv dA W S)) =
      (fun W : Matrix ι ι ℂ ↦ fimFromCov L σrSq dA (W * Wᴴ)) := by
    ext W i j
    rw [fimFromSignal_signalParamDeriv_eq_fimFromCov σrSq dA W hS]
  rw [hfun]
  exact image_fimFromCov_milacBeamformingSet_eq_digitalBeamformingSet L σrSq dA PT

/-- The set of total CRB trace values achievable by MiLAC-aided transmit beamforming
$\mathcal{W}_{\mathsf{MiLAC}}(P_T)$ equals the set of total CRB trace values achievable by
fully-digital transmit beamforming $\mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem image_crbTraceCov_milacBeamformingSet_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) '' milacBeamformingSet PT =
      (fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) '' digitalBeamformingSet PT :=
  image_covObjective_milacBeamformingSet_eq_digitalBeamformingSet (crbTraceCov L σrSq dA) PT

/-- The set of total CRB trace values achievable by the scattering-matrix MiLAC beamforming set
$\mathcal{W}_{\mathsf{MiLAC}}^{(0)}(P_T)$ equals the set of total CRB trace values achievable by
fully-digital transmit beamforming $\mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem image_crbTraceCov_milacBeamformingSetScattering_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) ''
        milacBeamformingSetScattering PT =
      (fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) '' digitalBeamformingSet PT :=
  image_covObjective_milacBeamformingSetScattering_eq_digitalBeamformingSet
    (crbTraceCov L σrSq dA) PT

/-- The set of total CRB trace values achievable by MiLAC-aided transmit beamforming equals the
set of total CRB trace values over the positive semidefinite trace-bounded covariance set
$\{\mathbf{R}_x \succeq \mathbf{0} \mid \mathrm{tr}(\mathbf{R}_x) \le P_T\}$. -/
theorem image_crbTraceCov_milacBeamformingSet_eq_psdTraceBoundedSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) '' milacBeamformingSet PT =
      crbTraceCov L σrSq dA '' psdTraceBoundedSet PT := by
  rw [image_crbTraceCov_milacBeamformingSet_eq_digitalBeamformingSet,
    image_covObjective_digitalBeamformingSet_eq_psdTraceBoundedSet]

/-- The set of weighted CRB objective values achievable by MiLAC-aided transmit beamforming
$\mathcal{W}_{\mathsf{MiLAC}}(P_T)$ equals that of fully-digital transmit beamforming
$\mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem image_weightedCrbCov_milacBeamformingSet_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (w : π → ℝ) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) '' milacBeamformingSet PT =
      (fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) ''
        digitalBeamformingSet PT :=
  image_covObjective_milacBeamformingSet_eq_digitalBeamformingSet
    (weightedCrbCov L σrSq dA w) PT

/-- The set of weighted CRB objective values achievable by the scattering-matrix MiLAC beamforming
set $\mathcal{W}_{\mathsf{MiLAC}}^{(0)}(P_T)$ equals that of fully-digital transmit beamforming
$\mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem image_weightedCrbCov_milacBeamformingSetScattering_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (w : π → ℝ) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) ''
        milacBeamformingSetScattering PT =
      (fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) ''
        digitalBeamformingSet PT :=
  image_covObjective_milacBeamformingSetScattering_eq_digitalBeamformingSet
    (weightedCrbCov L σrSq dA w) PT

/-- Over the subset of transmit beamformers for which the Fisher information matrix is strictly
positive definite ($\mathbf{J}(\mathbf{W}\mathbf{W}^H) \succ \mathbf{0}$), any covariance-level
objective $f(\mathbf{W}\mathbf{W}^H)$ has the same achievable image under MiLAC-aided and
fully-digital transmit beamforming. -/
theorem image_covObjective_posDef_milacBeamformingSet_eq_digitalBeamformingSet
    {π ι α : Type*} [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (f : Matrix ι ι ℂ → α) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
        (milacBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) =
      (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
        (digitalBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) := by
  have h1 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
      (milacBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) =
      f '' (milacCovarianceSet PT ∩ {Rx | (fimFromCov L σrSq dA Rx).PosDef}) := by
    ext y
    constructor
    · rintro ⟨W, ⟨hW, hPD⟩, rfl⟩
      exact ⟨W * Wᴴ, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
    · rintro ⟨Rx, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
      exact ⟨W, ⟨hW, hPD⟩, rfl⟩
  have h2 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
      (digitalBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) =
      f '' (digitalCovarianceSet PT ∩ {Rx | (fimFromCov L σrSq dA Rx).PosDef}) := by
    ext y
    constructor
    · rintro ⟨W, ⟨hW, hPD⟩, rfl⟩
      exact ⟨W * Wᴴ, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
    · rintro ⟨Rx, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
      exact ⟨W, ⟨hW, hPD⟩, rfl⟩
  rw [h1, h2, milacCovarianceSet_eq_digitalCovarianceSet]

/-- Over the subset of transmit beamformers with strictly positive definite Fisher information
matrix ($\mathbf{J}(\mathbf{W}\mathbf{W}^H) \succ \mathbf{0}$), any covariance-level objective
$f(\mathbf{W}\mathbf{W}^H)$ has the same achievable image under scattering-matrix MiLAC-aided and
fully-digital transmit beamforming. -/
theorem image_covObjective_posDef_milacBeamformingSetScattering_eq_digitalBeamformingSet
    {π ι α : Type*} [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (f : Matrix ι ι ℂ → α) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
        (milacBeamformingSetScattering PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) =
      (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
        (digitalBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) := by
  have h1 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
      (milacBeamformingSetScattering PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) =
      f '' (milacCovarianceSetScattering PT ∩ {Rx | (fimFromCov L σrSq dA Rx).PosDef}) := by
    ext y
    constructor
    · rintro ⟨W, ⟨hW, hPD⟩, rfl⟩
      exact ⟨W * Wᴴ, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
    · rintro ⟨Rx, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
      exact ⟨W, ⟨hW, hPD⟩, rfl⟩
  have h2 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
      (digitalBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) =
      f '' (digitalCovarianceSet PT ∩ {Rx | (fimFromCov L σrSq dA Rx).PosDef}) := by
    ext y
    constructor
    · rintro ⟨W, ⟨hW, hPD⟩, rfl⟩
      exact ⟨W * Wᴴ, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
    · rintro ⟨Rx, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
      exact ⟨W, ⟨hW, hPD⟩, rfl⟩
  rw [h1, h2, milacCovarianceSetScattering_eq_milacCovarianceSet,
    milacCovarianceSet_eq_digitalCovarianceSet]

/-- Over the positive-definite FIM regime ($\mathbf{J}(\mathbf{W}\mathbf{W}^H) \succ \mathbf{0}$),
any covariance-level objective $f(\mathbf{W}\mathbf{W}^H)$ has the same achievable image under
MiLAC-aided transmit beamforming as over the PSD trace-bounded covariance set
$\{\mathbf{R}_x \succeq \mathbf{0} \mid \mathrm{tr}(\mathbf{R}_x) \le P_T\}$. -/
theorem image_covObjective_posDef_milacBeamformingSet_eq_psdTraceBoundedSet
    {π ι α : Type*} [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (f : Matrix ι ι ℂ → α) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
        (milacBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) =
      f '' (psdTraceBoundedSet PT ∩ {Rx | (fimFromCov L σrSq dA Rx).PosDef}) := by
  have h1 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) ''
      (milacBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef}) =
      f '' (milacCovarianceSet PT ∩ {Rx | (fimFromCov L σrSq dA Rx).PosDef}) := by
    ext y
    constructor
    · rintro ⟨W, ⟨hW, hPD⟩, rfl⟩
      exact ⟨W * Wᴴ, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
    · rintro ⟨Rx, ⟨⟨W, hW, rfl⟩, hPD⟩, rfl⟩
      exact ⟨W, ⟨hW, hPD⟩, rfl⟩
  rw [h1, milacCovarianceSet_eq_digitalCovarianceSet, digitalCovarianceSet_eq_psdTraceBoundedSet]

/-- Over the positive-definite FIM regime $\{\mathbf{W} \mid
\mathbf{J}(\mathbf{W}\mathbf{W}^H) \succ \mathbf{0}\}$, MiLAC-aided and fully-digital transmit
beamforming achieve the same optimal (infimum) total CRB trace value. -/
theorem sInf_crbTraceCov_posDef_milacBeamformingSet_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    sInf ((fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) ''
        (milacBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) =
      sInf ((fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) ''
        (digitalBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) := by
  rw [image_covObjective_posDef_milacBeamformingSet_eq_digitalBeamformingSet
    L σrSq dA (crbTraceCov L σrSq dA) PT]

/-- Over the positive-definite FIM regime $\{\mathbf{W} \mid
\mathbf{J}(\mathbf{W}\mathbf{W}^H) \succ \mathbf{0}\}$, scattering-matrix MiLAC-aided and
fully-digital transmit beamforming achieve the same optimal (infimum) total CRB trace value. -/
theorem sInf_crbTraceCov_posDef_milacBeamformingSetScattering_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    sInf ((fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) ''
        (milacBeamformingSetScattering PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) =
      sInf ((fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) ''
        (digitalBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) := by
  rw [image_covObjective_posDef_milacBeamformingSetScattering_eq_digitalBeamformingSet
    L σrSq dA (crbTraceCov L σrSq dA) PT]

/-- Over the positive-definite FIM regime, MiLAC-aided transmit beamforming achieves the same
optimal (infimum) total CRB trace value as the PSD trace-bounded covariance set. -/
theorem sInf_crbTraceCov_posDef_milacBeamformingSet_eq_psdTraceBoundedSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (PT : ℝ) :
    sInf ((fun W : Matrix ι ι ℂ ↦ crbTraceCov L σrSq dA (W * Wᴴ)) ''
        (milacBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) =
      sInf (crbTraceCov L σrSq dA ''
        (psdTraceBoundedSet PT ∩ {Rx | (fimFromCov L σrSq dA Rx).PosDef})) := by
  rw [image_covObjective_posDef_milacBeamformingSet_eq_psdTraceBoundedSet
    L σrSq dA (crbTraceCov L σrSq dA) PT]

/-- Over the positive-definite FIM regime $\{\mathbf{W} \mid
\mathbf{J}(\mathbf{W}\mathbf{W}^H) \succ \mathbf{0}\}$, MiLAC-aided and fully-digital transmit
beamforming achieve the same optimal (infimum) weighted CRB value for any weight vector $w$. -/
theorem sInf_weightedCrbCov_posDef_milacBeamformingSet_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (w : π → ℝ) (PT : ℝ) :
    sInf ((fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) ''
        (milacBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) =
      sInf ((fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) ''
        (digitalBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) := by
  rw [image_covObjective_posDef_milacBeamformingSet_eq_digitalBeamformingSet
    L σrSq dA (weightedCrbCov L σrSq dA w) PT]

/-- Over the positive-definite FIM regime $\{\mathbf{W} \mid
\mathbf{J}(\mathbf{W}\mathbf{W}^H) \succ \mathbf{0}\}$, scattering-matrix MiLAC-aided and
fully-digital transmit beamforming achieve the same optimal (infimum) weighted CRB value for any
weight vector $w$. -/
theorem sInf_weightedCrbCov_posDef_milacBeamformingSetScattering_eq_digitalBeamformingSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (w : π → ℝ) (PT : ℝ) :
    sInf ((fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) ''
        (milacBeamformingSetScattering PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) =
      sInf ((fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) ''
        (digitalBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) := by
  rw [image_covObjective_posDef_milacBeamformingSetScattering_eq_digitalBeamformingSet
    L σrSq dA (weightedCrbCov L σrSq dA w) PT]

/-- Over the positive-definite FIM regime, MiLAC-aided transmit beamforming achieves the same
optimal (infimum) weighted CRB value as the PSD trace-bounded covariance set for any weights $w$. -/
theorem sInf_weightedCrbCov_posDef_milacBeamformingSet_eq_psdTraceBoundedSet
    {π ι : Type*} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι]
    (L σrSq : ℝ) (dA : π → Matrix ι ι ℂ) (w : π → ℝ) (PT : ℝ) :
    sInf ((fun W : Matrix ι ι ℂ ↦ weightedCrbCov L σrSq dA w (W * Wᴴ)) ''
        (milacBeamformingSet PT ∩ {W | (fimFromCov L σrSq dA (W * Wᴴ)).PosDef})) =
      sInf (weightedCrbCov L σrSq dA w ''
        (psdTraceBoundedSet PT ∩ {Rx | (fimFromCov L σrSq dA Rx).PosDef})) := by
  rw [image_covObjective_posDef_milacBeamformingSet_eq_psdTraceBoundedSet
    L σrSq dA (weightedCrbCov L σrSq dA w) PT]

end Papers.arxiv_2605_21020
