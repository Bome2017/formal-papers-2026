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

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2605_21020.ArraySteering
public import Papers.arxiv_2605_21020.MilacNetwork

/-!
# Receiver-Side MiLAC Design for 2D DFT and Fractional 2D DFT DoA Estimation

This module formalizes the receiver-side microwave linear analog computer (MiLAC) design for
analog-domain direction-of-arrival (DoA) estimation under standard Lean axioms. We define the
normalized 1D and 2D discrete Fourier transform (DFT) matrices (reusing the canonical
`Matrix.dftMatrix` from `PaperLib.LinearAlgebra.Matrix.Spark`), prove their Kronecker
factorization, symmetry, and unitarity, and prove that the closed-form block anti-diagonal
scattering matrix realizes the scaled 2D DFT with zero Frobenius-norm approximation error for
Problem $\mathcal{P}12$. We then formalize both the literal multi-snapshot fractional 2D DFT matrix
and its transposed right-shifted repair (proving spectrum invariance of the literal left-shifted
form and exact single-target peak alignment of the repaired form), sequential peak selection over
the spatial-temporal spectrum, modulo electrical-angle wrapping, the repaired radian-scaled
electrical-angle estimators together with physical azimuth/elevation inversion and counterexamples
for the literal formulas, and the computational complexity comparison between digital and
MiLAC-aided fractional 2D DFT processing.

## Main declarations

- `Papers.arxiv_2605_21020.dftMatrix1D`, `Papers.arxiv_2605_21020.dftMatrix2D`:
  normalized 1D and 2D DFT matrices, together with their Kronecker factorization
  `dftMatrix2D_eq_kronecker`, symmetry (`transpose_dftMatrix1D`, `transpose_dftMatrix2D`), and
  unitarity (`conjTranspose_dftMatrix1D_mul_self`, `conjTranspose_dftMatrix2D_mul_self`).
- `Papers.arxiv_2605_21020.dftApproxLoss`, `Papers.arxiv_2605_21020.rxDftScattering`,
  `Papers.arxiv_2605_21020.rxDftMilacTransfer`: the Frobenius-norm approximation loss for Problem
  $\mathcal{P}12$, the closed-form lossless reciprocal scattering matrix, global optimality at
  $\beta = 2$, uniqueness of the global minimizer, and strict positivity of the loss over
  `rxMilacFeasibleSet` whenever $|\beta| < 2$.
- `Papers.arxiv_2605_21020.fracDftMatrix2D`, `Papers.arxiv_2605_21020.fracPhaseDiag`,
  `Papers.arxiv_2605_21020.norm_fracDftMatrix2D_mulVec_eq`,
  `Papers.arxiv_2605_21020.fracDftMatrix2DShift`,
  `Papers.arxiv_2605_21020.rxFracDftShiftScattering`,
  `Papers.arxiv_2605_21020.rxFracDftShiftMilacTransfer`: the literal left-shifted fractional
  2D DFT matrix (with proof that its output energy spectrum is invariant under $\ell$) and its
  repaired transposed right-shifted form $\mathbf{F}_{\mathsf{DFT}} \mathbf{\Phi}_\ell$, with
  unitarity, exact lossless reciprocal MiLAC realization, and exact noiseless single-target peak
  alignment (`norm_fracDftMatrix2DShift_mulVec_steeringVec2D_le`,
  `norm_fracDftMatrix2DShift_mulVec_steeringVec2D_peak`).
- `Papers.arxiv_2605_21020.spectrumEnergy`, `Papers.arxiv_2605_21020.IsSequentialPeakSeq`:
  the spatial-temporal energy spectrum $|z_{n,\ell}|^2$ and sequential peak selection predicate,
  with proofs of pairwise peak distinctness (`IsSequentialPeakSeq.injective`) and non-increasing
  peak energy (`IsSequentialPeakSeq.spectrumEnergy_antitone`).
- `Papers.arxiv_2605_21020.modTwo`, `Papers.arxiv_2605_21020.wrapSymmetricUnit`,
  `Papers.arxiv_2605_21020.estPsiX`, `Papers.arxiv_2605_21020.estPsiY`,
  `Papers.arxiv_2605_21020.estPsiXRad`, `Papers.arxiv_2605_21020.estPsiYRad`: modulo-$2$
  wrapping, the literal normalized electrical-angle estimators, the repaired radian-scaled
  estimators $\pi \widehat{\psi}_{x,k}$ and $\pi \widehat{\psi}_{y,k}$, and counterexamples/repairs
  for equations (46)–(47).
- `Papers.arxiv_2605_21020.estPhi`, `Papers.arxiv_2605_21020.estTheta`,
  `Papers.arxiv_2605_21020.estTheta_psiX_psiY`, `Papers.arxiv_2605_21020.estPhi_psiX_psiY`,
  `Papers.arxiv_2605_21020.estTheta_literal_estPsi_ne_counterexample`,
  `Papers.arxiv_2605_21020.estTheta_estPhi_estPsiRad_eq`,
  `Papers.arxiv_2605_21020.estPhi_pi_ne_pi`: physical azimuth and elevation angle estimators,
  exact round-trip inversion theorems, and counterexamples to the unscaled and principal-branch
  formulas.
- `Papers.arxiv_2605_21020.dft1DComplexity`,
  `Papers.arxiv_2605_21020.digital2DDftSnapshotComplexity`,
  `Papers.arxiv_2605_21020.digitalFrac2DDftComplexity`: digital 1D, 2D, and multi-snapshot
  fractional 2D DFT floating-point complexity formulas and their logarithmic product identity.

## Source correspondence

- Section IV-A (`\label{sec:receiver}`, equations (39)–(42)): `dftMatrix1D`, `dftMatrix2D`,
  `dftMatrix2D_eq_kronecker`, `conjTranspose_dftMatrix2D_mul_self`, `dftApproxLoss`,
  `rxDftScattering`, `rxDftMilacTransfer`, `isLosslessReciprocalScattering_rxDftScattering`,
  `dftApproxLoss_rxDftMilacTransfer`.
- Section IV-B (`\label{subsec:fracdft}`, equations (43)–(47)): `fracDftMatrix2D`,
  `fracPhaseDiag`, `fracDftMatrix2D_eq_fracPhaseDiag_mul`,
  `norm_fracDftMatrix2D_mulVec_eq`, `fracDftMatrix2DShift`,
  `fracDftMatrix2DShift_eq_mul_fracPhaseDiag`,
  `norm_fracDftMatrix2DShift_mulVec_steeringVec2D_peak`, `spectrumEnergy`, `IsSequentialPeakSeq`,
  `modTwo`, `wrapSymmetricUnit`, `estPsiX`, `estPsiY`, `estPsiXRad`, `estPsiYRad`, `estPhi`,
  `estTheta`, `estTheta_psiX_psiY`, `estPhi_psiX_psiY`,
  `estTheta_literal_estPsi_ne_counterexample`, `estTheta_estPhi_estPsiRad_eq`, `estPhi_pi_ne_pi`.
- Section V-B1 (Computational Complexity): `dft1DComplexity`, `digital2DDftSnapshotComplexity`,
  `digitalFrac2DDftComplexity`, `mul_digital2DDftSnapshotComplexity_eq_digitalFrac2DDftComplexity`.

## Formalization Notes

- Section IV-B, equation (43) in `arXiv:2605.21020v1`: the fractional phase
  shift multiplies the row index, giving $\mathbf{\Phi}_\ell \mathbf{F}_{\mathsf{DFT}}$ whose
  output energy spectrum is invariant under $\ell$ (`norm_fracDftMatrix2D_mulVec_eq`). Transposing
  yields `fracDftMatrix2DShift` $= \mathbf{F}_{\mathsf{DFT}} \mathbf{\Phi}_\ell$, which is
  unitary, lossless-reciprocal MiLAC-realizable, and achieves exact single-target peak alignment.
- Section IV-B, equation (46) in `arXiv:2605.21020v1`: $\widehat{\psi}_{x,k}, \widehat{\psi}_{y,k}$
  omit a factor of $\pi$ relative to radian $\psi_x, \psi_y \in [-\pi, \pi)$ in equation (47)
  (`estTheta_literal_estPsi_ne_counterexample`); scaling by $\pi$ (`estPsiXRad`, `estPsiYRad`)
  restores exact recovery (`estTheta_estPhi_estPsiRad_eq`).
- Section IV-B, equation (47) in `arXiv:2605.21020v1`: single-argument $\arctan$ restricts
  $\widehat{\varphi}_k$ to $(-\pi/2, \pi/2)$ rather than $[0, 2\pi)$ (`estPhi_pi_ne_pi`).
-/

public section

namespace Papers.arxiv_2605_21020

open Matrix
open scoped Kronecker

/-! ### Section 1: Normalized 1D and 2D DFT Matrices -/

/-- The normalized 1D discrete Fourier transform (DFT) matrix of size $M$, with 0-indexed entries
$[\mathbf{F}_{M}]_{a, b} = \frac{1}{\sqrt{M}} e^{-j 2\pi a b / M}$ (corresponding to 1-indexed
$\frac{1}{\sqrt{M}} e^{-j 2\pi (a-1)(b-1) / M}$ for $a, b \in \{1, \dots, M\}$), defined via the
canonical `Matrix.dftMatrix`. -/
noncomputable def dftMatrix1D (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.dftMatrix M

theorem dftMatrix1D_def (M : ℕ) :
    dftMatrix1D M = Matrix.dftMatrix M := by rfl

@[simp, grind =]
theorem dftMatrix1D_apply (M : ℕ) (a b : Fin M) :
    dftMatrix1D M a b =
      (1 / Real.sqrt (M : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi) * ((a : ℕ) : ℂ) * ((b : ℕ) : ℂ) / (M : ℂ)) := by
  rw [dftMatrix1D_def, Matrix.dftMatrix_apply, one_div]; congr 2; ring

/-- The normalized 2D DFT matrix $\mathbf{F}_{\mathsf{DFT}} \in \mathbb{C}^{N \times N}$ with
$N = N_y N_x$, indexed by 0-indexed planar coordinates `p, q : Fin Ny × Fin Nx`. -/
noncomputable def dftMatrix2D (Nx Ny : ℕ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  Matrix.of fun p q ↦
    (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (2 * Real.pi) * ((p.2 : ℕ) : ℂ) * ((q.2 : ℕ) : ℂ) / (Nx : ℂ)) *
      Complex.exp (-Complex.I * (2 * Real.pi) * ((p.1 : ℕ) : ℂ) * ((q.1 : ℕ) : ℂ) / (Ny : ℂ))

theorem dftMatrix2D_def (Nx Ny : ℕ) :
    dftMatrix2D Nx Ny =
      Matrix.of fun p q ↦
        (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) *
          Complex.exp
            (-Complex.I * (2 * Real.pi) * ((p.2 : ℕ) : ℂ) * ((q.2 : ℕ) : ℂ) / (Nx : ℂ)) *
          Complex.exp
            (-Complex.I * (2 * Real.pi) * ((p.1 : ℕ) : ℂ) * ((q.1 : ℕ) : ℂ) / (Ny : ℂ)) := by rfl

@[simp, grind =]
theorem dftMatrix2D_apply (Nx Ny : ℕ) (p q : Fin Ny × Fin Nx) :
    dftMatrix2D Nx Ny p q =
      (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi) * ((p.2 : ℕ) : ℂ) * ((q.2 : ℕ) : ℂ) / (Nx : ℂ)) *
        Complex.exp (-Complex.I * (2 * Real.pi) * ((p.1 : ℕ) : ℂ) * ((q.1 : ℕ) : ℂ) / (Ny : ℂ)) :=
  by rfl

/-- The normalized 2D DFT matrix factors as $\mathbf{F}_{N_y} \otimes \mathbf{F}_{N_x}$. -/
theorem dftMatrix2D_eq_kronecker (Nx Ny : ℕ) :
    dftMatrix2D Nx Ny = dftMatrix1D Ny ⊗ₖ dftMatrix1D Nx := by
  ext p q
  rw [dftMatrix2D_apply, Matrix.kroneckerMap_apply, dftMatrix1D_apply, dftMatrix1D_apply,
    show Real.sqrt ((Ny * Nx : ℕ) : ℝ) = Real.sqrt (Ny : ℝ) * Real.sqrt (Nx : ℝ) by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg Ny)]]
  push_cast; ring

/-- The normalized 1D DFT matrix is complex symmetric ($\mathbf{F}_M^\top = \mathbf{F}_M$). -/
@[simp, grind =]
theorem transpose_dftMatrix1D (M : ℕ) :
    (dftMatrix1D M)ᵀ = dftMatrix1D M := by
  ext a b; simp only [Matrix.transpose_apply, dftMatrix1D_apply]; ring_nf

/-- The normalized 2D DFT matrix is complex symmetric. -/
@[simp, grind =]
theorem transpose_dftMatrix2D (Nx Ny : ℕ) :
    (dftMatrix2D Nx Ny)ᵀ = dftMatrix2D Nx Ny := by
  ext p q; simp only [Matrix.transpose_apply, dftMatrix2D_apply]; ring_nf

/-- Left-unitarity of the normalized 1D DFT matrix for $M > 0$. -/
theorem conjTranspose_dftMatrix1D_mul_self {M : ℕ} (hM : 0 < M) :
    (dftMatrix1D M)ᴴ * dftMatrix1D M = 1 := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  rw [dftMatrix1D_def]; exact Matrix.dftMatrix_conjTranspose_mul_self M

/-- Right-unitarity of the normalized 1D DFT matrix for $M > 0$. -/
theorem dftMatrix1D_mul_conjTranspose_self {M : ℕ} (hM : 0 < M) :
    dftMatrix1D M * (dftMatrix1D M)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_dftMatrix1D_mul_self hM)

private theorem conjTranspose_kronecker_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k2 _ ↦ ?_; ring

/-- Left-unitarity of the normalized 2D DFT matrix for $N_x, N_y > 0$. -/
theorem conjTranspose_dftMatrix2D_mul_self {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    (dftMatrix2D Nx Ny)ᴴ * dftMatrix2D Nx Ny = 1 := by
  rw [dftMatrix2D_eq_kronecker, conjTranspose_kronecker_mul,
    conjTranspose_dftMatrix1D_mul_self hNy, conjTranspose_dftMatrix1D_mul_self hNx,
    Matrix.one_kronecker_one]

/-- Right-unitarity of the normalized 2D DFT matrix for $N_x, N_y > 0$. -/
theorem dftMatrix2D_mul_conjTranspose_self {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    dftMatrix2D Nx Ny * (dftMatrix2D Nx Ny)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_dftMatrix2D_mul_self hNx hNy)

/-- The squared Frobenius norm of `dftMatrix2D Nx Ny` equals $N_y N_x$ for $N_x, N_y > 0$. -/
theorem frobeniusNormSq_dftMatrix2D {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    frobeniusNormSq (dftMatrix2D Nx Ny) = (Ny * Nx : ℝ) := by
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, conjTranspose_dftMatrix2D_mul_self hNx hNy,
    Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp

/-! ### Section 2: Problem $\mathcal{P}12$ and Closed-Form Receiver MiLAC Design -/

/-- The squared Frobenius norm of a complex matrix vanishes if and only if the matrix is zero. -/
theorem frobeniusNormSq_eq_zero_iff {ι μ : Type*} [Fintype ι] [Fintype μ]
    {W : Matrix ι μ ℂ} :
    frobeniusNormSq W = 0 ↔ W = 0 := by
  rw [frobeniusNormSq_eq_sum_norm_sq]
  constructor
  · intro h; ext i m
    have hi : ∑ m' : μ, ‖W i m'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun m' _ ↦ sq_nonneg ‖W i' m'‖).mp h i (Finset.mem_univ i)
    have hm : ‖W i m‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ sq_nonneg ‖W i m'‖).mp hi m (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  · rintro rfl; simp

private theorem frobeniusNormSq_real_smul {ι μ : Type*} [Fintype ι] [Fintype μ]
    (β : ℝ) (W : Matrix ι μ ℂ) :
    frobeniusNormSq ((β : ℂ) • W) = β ^ 2 * frobeniusNormSq W := by
  rw [frobeniusNormSq_eq_sum_norm_sq, frobeniusNormSq_eq_sum_norm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- The Frobenius-norm approximation error
$\|\beta \mathbf{V}_{\mathsf{MiLAC}} - \mathbf{F}_{\mathsf{target}}\|_F^2$ for Problem
$\mathcal{P}12$. -/
def dftApproxLoss {ι : Type*} [Fintype ι]
    (β : ℝ) (VMiLAC Ftarget : Matrix ι ι ℂ) : ℝ :=
  frobeniusNormSq ((β : ℂ) • VMiLAC - Ftarget)

theorem dftApproxLoss_def {ι : Type*} [Fintype ι]
    (β : ℝ) (VMiLAC Ftarget : Matrix ι ι ℂ) :
    dftApproxLoss β VMiLAC Ftarget = frobeniusNormSq ((β : ℂ) • VMiLAC - Ftarget) := by rfl

/-- The DFT approximation loss $\mathcal{L}$ is always nonnegative. -/
theorem dftApproxLoss_nonneg {ι : Type*} [Fintype ι]
    (β : ℝ) (VMiLAC Ftarget : Matrix ι ι ℂ) :
    0 ≤ dftApproxLoss β VMiLAC Ftarget :=
  frobeniusNormSq_nonneg _

/-- The DFT approximation loss vanishes iff $\beta \mathbf{V}_{\mathsf{MiLAC}} =
\mathbf{F}_{\mathsf{target}}$. -/
theorem dftApproxLoss_eq_zero_iff {ι : Type*} [Fintype ι]
    (β : ℝ) (VMiLAC Ftarget : Matrix ι ι ℂ) :
    dftApproxLoss β VMiLAC Ftarget = 0 ↔ (β : ℂ) • VMiLAC = Ftarget := by
  rw [dftApproxLoss_def, frobeniusNormSq_eq_zero_iff, sub_eq_zero]

/-- Closed-form receiver-side MiLAC scattering matrix implementing the 2D DFT. -/
noncomputable def rxDftScattering (Nx Ny : ℕ) :
    Matrix ((Fin Ny × Fin Nx) ⊕ (Fin Ny × Fin Nx))
      ((Fin Ny × Fin Nx) ⊕ (Fin Ny × Fin Nx)) ℂ :=
  antiDiagScattering (dftMatrix2D Nx Ny)

theorem rxDftScattering_def (Nx Ny : ℕ) :
    rxDftScattering Nx Ny = antiDiagScattering (dftMatrix2D Nx Ny) := by rfl

/-- Closed-form receiver-side MiLAC transfer matrix
$\mathbf{V}_{\mathsf{MiLAC}} = \frac{1}{2} \mathbf{F}_{\mathsf{DFT}}$. -/
noncomputable def rxDftMilacTransfer (Nx Ny : ℕ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (1 / 2 : ℂ) • dftMatrix2D Nx Ny

theorem rxDftMilacTransfer_def (Nx Ny : ℕ) :
    rxDftMilacTransfer Nx Ny = (1 / 2 : ℂ) • dftMatrix2D Nx Ny := by rfl

/-- `rxDftScattering Nx Ny` is reciprocal for all $N_x, N_y$. -/
theorem isReciprocalScattering_rxDftScattering (Nx Ny : ℕ) :
    IsReciprocalScattering (rxDftScattering Nx Ny) :=
  isReciprocalScattering_antiDiagScattering (dftMatrix2D Nx Ny)

/-- `rxDftScattering Nx Ny` is lossless for $N_x, N_y > 0$. -/
theorem isLosslessScattering_rxDftScattering {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    IsLosslessScattering (rxDftScattering Nx Ny) :=
  isLosslessScattering_antiDiagScattering (conjTranspose_dftMatrix2D_mul_self hNx hNy)

/-- `rxDftScattering Nx Ny` is lossless and reciprocal for $N_x, N_y > 0$. -/
theorem isLosslessReciprocalScattering_rxDftScattering {Nx Ny : ℕ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) :
    IsLosslessReciprocalScattering (rxDftScattering Nx Ny) :=
  isLosslessReciprocalScattering_antiDiagScattering (conjTranspose_dftMatrix2D_mul_self hNx hNy)

/-- The MiLAC transfer matrix extracted from `rxDftScattering` equals `rxDftMilacTransfer`. -/
@[simp, grind =]
theorem milacTransferMatrix_rxDftScattering (Nx Ny : ℕ) :
    milacTransferMatrix (rxDftScattering Nx Ny) = rxDftMilacTransfer Nx Ny := by rfl

/-- `rxDftMilacTransfer Nx Ny` belongs to `rxMilacFeasibleSet` for $N_x, N_y > 0$. -/
theorem rxDftMilacTransfer_mem_rxMilacFeasibleSet {Nx Ny : ℕ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) :
    rxDftMilacTransfer Nx Ny ∈ rxMilacFeasibleSet :=
  half_smul_mem_rxMilacFeasibleSet (conjTranspose_dftMatrix2D_mul_self hNx hNy)

/-- At $\beta = 2$, `rxDftMilacTransfer Nx Ny` achieves zero loss for Problem $\mathcal{P}12$. -/
@[simp, grind =]
theorem dftApproxLoss_rxDftMilacTransfer (Nx Ny : ℕ) :
    dftApproxLoss 2 (rxDftMilacTransfer Nx Ny) (dftMatrix2D Nx Ny) = 0 := by
  rw [dftApproxLoss_eq_zero_iff, rxDftMilacTransfer_def, smul_smul]; norm_num

/-- Global optimality of `rxDftMilacTransfer Nx Ny` at $\beta = 2$ for Problem $\mathcal{P}12$. -/
theorem dftApproxLoss_rxDftMilacTransfer_le (Nx Ny : ℕ) (β : ℝ)
    (V : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ) :
    dftApproxLoss 2 (rxDftMilacTransfer Nx Ny) (dftMatrix2D Nx Ny) ≤
      dftApproxLoss β V (dftMatrix2D Nx Ny) := by
  rw [dftApproxLoss_rxDftMilacTransfer]; exact dftApproxLoss_nonneg β V (dftMatrix2D Nx Ny)

/-- Uniqueness of the global minimizer at $\beta = 2$. -/
theorem dftApproxLoss_two_eq_zero_iff (Nx Ny : ℕ)
    (V : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ) :
    dftApproxLoss 2 V (dftMatrix2D Nx Ny) = 0 ↔ V = rxDftMilacTransfer Nx Ny := by
  rw [dftApproxLoss_eq_zero_iff, rxDftMilacTransfer_def]
  constructor
  · intro h
    calc V = (1 / 2 : ℂ) • ((2 : ℂ) • V) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℂ) • dftMatrix2D Nx Ny := by rw [show (2 : ℂ) • V = dftMatrix2D Nx Ny by simpa]
  · rintro rfl; rw [smul_smul]; norm_num

/-- Sharpness of $\beta = 2$: if $|\beta| < 2$, no $V \in \mathcal{V}_{\mathsf{MiLAC}}$ achieves
zero approximation loss for `dftMatrix2D Nx Ny` when $N_x, N_y > 0$. -/
theorem dftApproxLoss_pos_of_abs_lt_two {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {β : ℝ} (hβ : |β| < 2)
    {V : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ} (hV : V ∈ rxMilacFeasibleSet) :
    0 < dftApproxLoss β V (dftMatrix2D Nx Ny) := by
  refine lt_of_le_of_ne (dftApproxLoss_nonneg β V (dftMatrix2D Nx Ny)) fun hzero ↦ ?_
  have hnorm_eq := congrArg frobeniusNormSq
    ((dftApproxLoss_eq_zero_iff β V (dftMatrix2D Nx Ny)).mp hzero.symm)
  rw [frobeniusNormSq_real_smul, frobeniusNormSq_dftMatrix2D hNx hNy] at hnorm_eq
  have hV_le : frobeniusNormSq V ≤ (Ny * Nx : ℝ) / 4 := by
    simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      frobeniusNormSq_le_card_div_four_of_mem_rxMilacFeasibleSet hV
  have hβ_sq : β ^ 2 < 4 := by
    have : β ^ 2 < (2 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using hβ)
    linarith
  have hN_pos : (0 : ℝ) < (Ny * Nx : ℝ) := by positivity
  have hlt : β ^ 2 * frobeniusNormSq V < (Ny * Nx : ℝ) := by
    calc β ^ 2 * frobeniusNormSq V ≤ β ^ 2 * ((Ny * Nx : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hV_le (sq_nonneg β)
      _ < 4 * ((Ny * Nx : ℝ) / 4) := mul_lt_mul_of_pos_right hβ_sq (div_pos hN_pos (by norm_num))
      _ = (Ny * Nx : ℝ) := by ring
  linarith

/-! ### Section 3: Fractional 2D DFT and Multi-Snapshot Receiver MiLAC Reconfiguration -/

/-- The normalized fractional 2D DFT matrix $\mathbf{F}_{\mathsf{DFT}, \ell} \in
\mathbb{C}^{N \times N}$ at snapshot index $\ell = (\ell_y, \ell_x) \in
\mathrm{Fin}\ L_y \times \mathrm{Fin}\ L_x$, where $L = L_y L_x$ snapshots are partitioned into
$L_y$ blocks of length $L_x$. -/
noncomputable def fracDftMatrix2D (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  Matrix.of fun p q ↦
    (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) *
        (((q.2 : ℕ) : ℂ) + ((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) *
      Complex.exp (-Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) *
        (((q.1 : ℕ) : ℂ) + ((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ)))

theorem fracDftMatrix2D_def (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    fracDftMatrix2D Nx Ny Lx Ly ℓ =
      Matrix.of fun p q ↦
        (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) *
            (((q.2 : ℕ) : ℂ) + ((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) *
          Complex.exp (-Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) *
            (((q.1 : ℕ) : ℂ) + ((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ))) := by
  rfl

@[simp, grind =]
theorem fracDftMatrix2D_apply (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx)
    (p q : Fin Ny × Fin Nx) :
    fracDftMatrix2D Nx Ny Lx Ly ℓ p q =
      (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) *
          (((q.2 : ℕ) : ℂ) + ((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) *
        Complex.exp (-Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) *
          (((q.1 : ℕ) : ℂ) + ((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ))) := by
  rfl

/-- The diagonal fractional-frequency phase-shift matrix at snapshot $\ell = (\ell_y, \ell_x)$,
with diagonal entries
$\exp(-j 2\pi \frac{n_x - 1}{N_x} \frac{\ell_x - 1}{L_x})
\exp(-j 2\pi \frac{n_y - 1}{N_y} \frac{\ell_y - 1}{L_y})$. -/
noncomputable def fracPhaseDiag (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  Matrix.diagonal fun p ↦
    Complex.exp (-Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) *
      (((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) *
    Complex.exp (-Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) *
      (((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ)))

theorem fracPhaseDiag_def (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    fracPhaseDiag Nx Ny Lx Ly ℓ =
      Matrix.diagonal fun p ↦
        Complex.exp (-Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) *
          (((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) *
        Complex.exp (-Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) *
          (((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ))) := by
  rfl

/-- The fractional 2D DFT matrix factors as the diagonal fractional phase-shift matrix multiplied
by the standard 2D DFT matrix:
$\mathbf{F}_{\mathsf{DFT}, \ell} = \mathbf{\Phi}_\ell \mathbf{F}_{\mathsf{DFT}}$. -/
theorem fracDftMatrix2D_eq_fracPhaseDiag_mul (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    fracDftMatrix2D Nx Ny Lx Ly ℓ = fracPhaseDiag Nx Ny Lx Ly ℓ * dftMatrix2D Nx Ny := by
  ext p q
  rw [fracDftMatrix2D_apply, fracPhaseDiag_def, Matrix.diagonal_mul, dftMatrix2D_apply]
  have hx :
      Complex.exp (-Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) *
          (((q.2 : ℕ) : ℂ) + ((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) =
        Complex.exp (-Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) *
            (((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) *
          Complex.exp (-Complex.I * (2 * Real.pi) * ((p.2 : ℕ) : ℂ) * ((q.2 : ℕ) : ℂ) / (Nx : ℂ)) :=
    by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hy :
      Complex.exp (-Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) *
          (((q.1 : ℕ) : ℂ) + ((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ))) =
        Complex.exp (-Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) *
            (((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ))) *
          Complex.exp (-Complex.I * (2 * Real.pi) * ((p.1 : ℕ) : ℂ) * ((q.1 : ℕ) : ℂ) / (Ny : ℂ)) :=
    by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hx, hy]
  ring

/-- At the initial snapshot $\ell = (0, 0)$ (corresponding to 1-indexed $\ell_y = 1, \ell_x = 1$),
the fractional phase-shift matrix is the identity matrix. -/
@[simp, grind =]
theorem fracPhaseDiag_zero (Nx Ny Lx Ly : ℕ) (hLy : 0 < Ly) (hLx : 0 < Lx) :
    fracPhaseDiag Nx Ny Lx Ly (⟨0, hLy⟩, ⟨0, hLx⟩) = 1 := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [fracPhaseDiag_def]
  · simp [fracPhaseDiag_def, Matrix.diagonal_apply_ne, hpq]

/-- At the initial snapshot $\ell = (0, 0)$ (1-indexed $\ell_y = 1, \ell_x = 1$), the fractional
2D DFT matrix reduces to the standard 2D DFT matrix $\mathbf{F}_{\mathsf{DFT}}$. -/
@[simp, grind =]
theorem fracDftMatrix2D_zero (Nx Ny Lx Ly : ℕ) (hLy : 0 < Ly) (hLx : 0 < Lx) :
    fracDftMatrix2D Nx Ny Lx Ly (⟨0, hLy⟩, ⟨0, hLx⟩) = dftMatrix2D Nx Ny := by
  rw [fracDftMatrix2D_eq_fracPhaseDiag_mul, fracPhaseDiag_zero Nx Ny Lx Ly hLy hLx,
    Matrix.one_mul]

/-- Every diagonal entry of `fracPhaseDiag` has unit complex modulus. -/
private theorem norm_fracPhaseDiag_entry (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx)
    (p : Fin Ny × Fin Nx) :
    ‖Complex.exp (-Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) *
        (((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) *
      Complex.exp (-Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) *
        (((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ)))‖ = 1 := by
  have h1 :
      -Complex.I * (2 * Real.pi) * (((p.2 : ℕ) : ℂ) / (Nx : ℂ)) * (((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ)) =
        ((-(2 * Real.pi) * ((p.2 : ℝ) / (Nx : ℝ)) * ((ℓ.2 : ℝ) / (Lx : ℝ)) : ℝ) : ℂ) * Complex.I :=
    by push_cast; ring
  have h2 :
      -Complex.I * (2 * Real.pi) * (((p.1 : ℕ) : ℂ) / (Ny : ℂ)) * (((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ)) =
        ((-(2 * Real.pi) * ((p.1 : ℝ) / (Ny : ℝ)) * ((ℓ.1 : ℝ) / (Ly : ℝ)) : ℝ) : ℂ) * Complex.I :=
    by push_cast; ring
  rw [norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The diagonal fractional phase-shift matrix `fracPhaseDiag` is unitary:
$\mathbf{\Phi}_\ell^H \mathbf{\Phi}_\ell = \mathbf{I}_N$. -/
@[simp, grind =]
theorem conjTranspose_fracPhaseDiag_mul_self (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    (fracPhaseDiag Nx Ny Lx Ly ℓ)ᴴ * fracPhaseDiag Nx Ny Lx Ly ℓ = 1 := by
  rw [fracPhaseDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext p
  rw [Pi.star_apply, mul_comm (star _), RCLike.star_def, Complex.mul_conj',
    norm_fracPhaseDiag_entry, Complex.ofReal_one, one_pow]

/-- Left-unitarity of `fracDftMatrix2D` for $N_x > 0$ and $N_y > 0$. -/
theorem conjTranspose_fracDftMatrix2D_mul_self {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    (fracDftMatrix2D Nx Ny Lx Ly ℓ)ᴴ * fracDftMatrix2D Nx Ny Lx Ly ℓ = 1 := by
  rw [fracDftMatrix2D_eq_fracPhaseDiag_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (fracPhaseDiag Nx Ny Lx Ly ℓ)ᴴ, conjTranspose_fracPhaseDiag_mul_self,
    Matrix.one_mul, conjTranspose_dftMatrix2D_mul_self hNx hNy]

/-- Right-unitarity of `fracDftMatrix2D` for $N_x > 0$ and $N_y > 0$. -/
theorem fracDftMatrix2D_mul_conjTranspose_self {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    fracDftMatrix2D Nx Ny Lx Ly ℓ * (fracDftMatrix2D Nx Ny Lx Ly ℓ)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_fracDftMatrix2D_mul_self hNx hNy Lx Ly ℓ)

/-- Counterexample to the literal left-shifted fractional 2D DFT matrix: because
`fracDftMatrix2D = fracPhaseDiag * dftMatrix2D`, applying it to any received vector `r` multiplies
each output bin by a unit-modulus phase factor and leaves the output magnitude invariant under
$\ell$. -/
theorem norm_fracDftMatrix2D_mulVec_eq (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx)
    (r : Fin Ny × Fin Nx → ℂ) (p : Fin Ny × Fin Nx) :
    ‖(fracDftMatrix2D Nx Ny Lx Ly ℓ *ᵥ r) p‖ = ‖(dftMatrix2D Nx Ny *ᵥ r) p‖ := by
  rw [fracDftMatrix2D_eq_fracPhaseDiag_mul, ← Matrix.mulVec_mulVec, fracPhaseDiag_def,
    Matrix.mulVec_diagonal, norm_mul, norm_fracPhaseDiag_entry, one_mul]

/-- Output energy spectrum invariance of the literal left-shifted matrix `fracDftMatrix2D`. -/
theorem norm_fracDftMatrix2D_mulVec_sq_eq (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx)
    (r : Fin Ny × Fin Nx → ℂ) (p : Fin Ny × Fin Nx) :
    ‖(fracDftMatrix2D Nx Ny Lx Ly ℓ *ᵥ r) p‖ ^ 2 = ‖(dftMatrix2D Nx Ny *ᵥ r) p‖ ^ 2 := by
  rw [norm_fracDftMatrix2D_mulVec_eq]

/-- The reconfigured receiver-side MiLAC scattering matrix
$\mathbf{\Theta}_\ell = \begin{bmatrix} \mathbf{0} & \mathbf{F}_{\mathsf{DFT}, \ell}^\top \\
\mathbf{F}_{\mathsf{DFT}, \ell} & \mathbf{0} \end{bmatrix}$ at snapshot $\ell$. -/
noncomputable def rxFracDftScattering (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    Matrix ((Fin Ny × Fin Nx) ⊕ (Fin Ny × Fin Nx))
      ((Fin Ny × Fin Nx) ⊕ (Fin Ny × Fin Nx)) ℂ :=
  antiDiagScattering (fracDftMatrix2D Nx Ny Lx Ly ℓ)

theorem rxFracDftScattering_def (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    rxFracDftScattering Nx Ny Lx Ly ℓ = antiDiagScattering (fracDftMatrix2D Nx Ny Lx Ly ℓ) := by
  rfl

/-- The reconfigured receiver-side MiLAC transfer matrix
$\mathbf{V}_{\mathsf{MiLAC}, \ell} = \frac{1}{2} \mathbf{F}_{\mathsf{DFT}, \ell}$. -/
noncomputable def rxFracDftMilacTransfer (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (1 / 2 : ℂ) • fracDftMatrix2D Nx Ny Lx Ly ℓ

theorem rxFracDftMilacTransfer_def (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    rxFracDftMilacTransfer Nx Ny Lx Ly ℓ = (1 / 2 : ℂ) • fracDftMatrix2D Nx Ny Lx Ly ℓ := by rfl

/-- At every snapshot $\ell$, `rxFracDftScattering` is lossless and reciprocal for
$N_x, N_y > 0$. -/
theorem isLosslessReciprocalScattering_rxFracDftScattering {Nx Ny : ℕ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    IsLosslessReciprocalScattering (rxFracDftScattering Nx Ny Lx Ly ℓ) :=
  isLosslessReciprocalScattering_antiDiagScattering
    (conjTranspose_fracDftMatrix2D_mul_self hNx hNy Lx Ly ℓ)

/-- The transfer matrix extracted from `rxFracDftScattering` equals `rxFracDftMilacTransfer`. -/
@[simp, grind =]
theorem milacTransferMatrix_rxFracDftScattering (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    milacTransferMatrix (rxFracDftScattering Nx Ny Lx Ly ℓ) =
      rxFracDftMilacTransfer Nx Ny Lx Ly ℓ := by rfl

/-- At every snapshot $\ell$, `rxFracDftMilacTransfer` belongs to `rxMilacFeasibleSet`. -/
theorem rxFracDftMilacTransfer_mem_rxMilacFeasibleSet {Nx Ny : ℕ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    rxFracDftMilacTransfer Nx Ny Lx Ly ℓ ∈ rxMilacFeasibleSet :=
  half_smul_mem_rxMilacFeasibleSet (conjTranspose_fracDftMatrix2D_mul_self hNx hNy Lx Ly ℓ)

/-- At every snapshot $\ell$, `rxFracDftMilacTransfer` achieves zero loss at $\beta = 2$. -/
@[simp, grind =]
theorem dftApproxLoss_rxFracDftMilacTransfer (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    dftApproxLoss 2 (rxFracDftMilacTransfer Nx Ny Lx Ly ℓ) (fracDftMatrix2D Nx Ny Lx Ly ℓ) = 0 := by
  rw [dftApproxLoss_eq_zero_iff, rxFracDftMilacTransfer_def, smul_smul]; norm_num

/-- The transposed (right-shifted) fractional 2D DFT matrix
$\widetilde{\mathbf{F}}_{\mathsf{DFT}, \ell} = \mathbf{F}_{\mathsf{DFT}, \ell}^\top =
\mathbf{F}_{\mathsf{DFT}} \mathbf{\Phi}_\ell$, applying the fractional phase shift on the antenna
(column) index prior to the 2D DFT. -/
noncomputable def fracDftMatrix2DShift (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (fracDftMatrix2D Nx Ny Lx Ly ℓ)ᵀ

theorem fracDftMatrix2DShift_def (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    fracDftMatrix2DShift Nx Ny Lx Ly ℓ = (fracDftMatrix2D Nx Ny Lx Ly ℓ)ᵀ := by rfl

@[simp, grind =]
theorem fracDftMatrix2DShift_apply (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx)
    (p q : Fin Ny × Fin Nx) :
    fracDftMatrix2DShift Nx Ny Lx Ly ℓ p q =
      (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi) * (((q.2 : ℕ) : ℂ) / (Nx : ℂ)) *
          (((p.2 : ℕ) : ℂ) + ((ℓ.2 : ℕ) : ℂ) / (Lx : ℂ))) *
        Complex.exp (-Complex.I * (2 * Real.pi) * (((q.1 : ℕ) : ℂ) / (Ny : ℂ)) *
          (((p.1 : ℕ) : ℂ) + ((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ))) := by
  rw [fracDftMatrix2DShift_def, Matrix.transpose_apply, fracDftMatrix2D_apply]

/-- Right-multiplication factorization:
$\widetilde{\mathbf{F}}_{\mathsf{DFT}, \ell} = \mathbf{F}_{\mathsf{DFT}} \mathbf{\Phi}_\ell$. -/
theorem fracDftMatrix2DShift_eq_mul_fracPhaseDiag (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    fracDftMatrix2DShift Nx Ny Lx Ly ℓ = dftMatrix2D Nx Ny * fracPhaseDiag Nx Ny Lx Ly ℓ := by
  rw [fracDftMatrix2DShift_def, fracDftMatrix2D_eq_fracPhaseDiag_mul, Matrix.transpose_mul,
    transpose_dftMatrix2D, fracPhaseDiag_def, Matrix.diagonal_transpose]

/-- Left-unitarity of `fracDftMatrix2DShift` for $N_x > 0$ and $N_y > 0$. -/
theorem conjTranspose_fracDftMatrix2DShift_mul_self {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    (fracDftMatrix2DShift Nx Ny Lx Ly ℓ)ᴴ * fracDftMatrix2DShift Nx Ny Lx Ly ℓ = 1 := by
  rw [fracDftMatrix2DShift_eq_mul_fracPhaseDiag, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (dftMatrix2D Nx Ny)ᴴ, conjTranspose_dftMatrix2D_mul_self hNx hNy,
    Matrix.one_mul, conjTranspose_fracPhaseDiag_mul_self]

/-- Right-unitarity of `fracDftMatrix2DShift` for $N_x > 0$ and $N_y > 0$. -/
theorem fracDftMatrix2DShift_mul_conjTranspose_self {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    fracDftMatrix2DShift Nx Ny Lx Ly ℓ * (fracDftMatrix2DShift Nx Ny Lx Ly ℓ)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_fracDftMatrix2DShift_mul_self hNx hNy Lx Ly ℓ)

/-- Receiver-side MiLAC scattering matrix implementing `fracDftMatrix2DShift` at snapshot $\ell$. -/
noncomputable def rxFracDftShiftScattering (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    Matrix ((Fin Ny × Fin Nx) ⊕ (Fin Ny × Fin Nx))
      ((Fin Ny × Fin Nx) ⊕ (Fin Ny × Fin Nx)) ℂ :=
  antiDiagScattering (fracDftMatrix2DShift Nx Ny Lx Ly ℓ)

theorem rxFracDftShiftScattering_def (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    rxFracDftShiftScattering Nx Ny Lx Ly ℓ =
      antiDiagScattering (fracDftMatrix2DShift Nx Ny Lx Ly ℓ) := by rfl

/-- Receiver-side MiLAC transfer matrix
$\widetilde{\mathbf{V}}_{\mathsf{MiLAC}, \ell} =
\frac{1}{2} \widetilde{\mathbf{F}}_{\mathsf{DFT}, \ell}$. -/
noncomputable def rxFracDftShiftMilacTransfer (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (1 / 2 : ℂ) • fracDftMatrix2DShift Nx Ny Lx Ly ℓ

theorem rxFracDftShiftMilacTransfer_def (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    rxFracDftShiftMilacTransfer Nx Ny Lx Ly ℓ =
      (1 / 2 : ℂ) • fracDftMatrix2DShift Nx Ny Lx Ly ℓ := by rfl

/-- At every snapshot $\ell$, `rxFracDftShiftScattering` is lossless and reciprocal. -/
theorem isLosslessReciprocalScattering_rxFracDftShiftScattering {Nx Ny : ℕ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    IsLosslessReciprocalScattering (rxFracDftShiftScattering Nx Ny Lx Ly ℓ) :=
  isLosslessReciprocalScattering_antiDiagScattering
    (conjTranspose_fracDftMatrix2DShift_mul_self hNx hNy Lx Ly ℓ)

/-- The transfer matrix extracted from `rxFracDftShiftScattering` equals
`rxFracDftShiftMilacTransfer`. -/
@[simp, grind =]
theorem milacTransferMatrix_rxFracDftShiftScattering (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    milacTransferMatrix (rxFracDftShiftScattering Nx Ny Lx Ly ℓ) =
      rxFracDftShiftMilacTransfer Nx Ny Lx Ly ℓ := by rfl

/-- At every snapshot $\ell$, `rxFracDftShiftMilacTransfer` belongs to `rxMilacFeasibleSet`. -/
theorem rxFracDftShiftMilacTransfer_mem_rxMilacFeasibleSet {Nx Ny : ℕ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    rxFracDftShiftMilacTransfer Nx Ny Lx Ly ℓ ∈ rxMilacFeasibleSet :=
  half_smul_mem_rxMilacFeasibleSet (conjTranspose_fracDftMatrix2DShift_mul_self hNx hNy Lx Ly ℓ)

/-- At every snapshot $\ell$, `rxFracDftShiftMilacTransfer` achieves zero loss at $\beta = 2$. -/
@[simp, grind =]
theorem dftApproxLoss_rxFracDftShiftMilacTransfer (Nx Ny Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) :
    dftApproxLoss 2 (rxFracDftShiftMilacTransfer Nx Ny Lx Ly ℓ)
      (fracDftMatrix2DShift Nx Ny Lx Ly ℓ) = 0 := by
  rw [dftApproxLoss_eq_zero_iff, rxFracDftShiftMilacTransfer_def, smul_smul]; norm_num

private theorem norm_exp_fracShift_factor (q N p ℓ L : ℕ) :
    ‖Complex.exp (-Complex.I * (2 * Real.pi) * ((q : ℂ) / (N : ℂ)) *
      ((p : ℂ) + (ℓ : ℂ) / (L : ℂ)))‖ = 1 := by
  have h : -Complex.I * (2 * Real.pi) * ((q : ℂ) / (N : ℂ)) * ((p : ℂ) + (ℓ : ℂ) / (L : ℂ)) =
      ((-(2 * Real.pi) * ((q : ℝ) / (N : ℝ)) * ((p : ℝ) + (ℓ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
        Complex.I := by push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private theorem exp_fracShift_mul_steering_eq_one {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (p q ℓ : ℕ) {ψ : ℝ} {k : ℤ}
    (hψ : ψ = 2 * Real.pi * ((p : ℝ) / (N : ℝ) + (ℓ : ℝ) / ((N * L : ℕ) : ℝ) + (k : ℝ))) :
    Complex.exp (-Complex.I * (2 * Real.pi) * ((q : ℂ) / (N : ℂ)) *
        ((p : ℂ) + (ℓ : ℂ) / (L : ℂ))) *
      Complex.exp (Complex.I * (ψ : ℂ) * (q : ℂ)) = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL)
  rw [← Complex.exp_add, hψ]
  have harg :
      -Complex.I * (2 * Real.pi) * ((q : ℂ) / (N : ℂ)) * ((p : ℂ) + (ℓ : ℂ) / (L : ℂ)) +
        Complex.I * ((2 * Real.pi * ((p : ℝ) / (N : ℝ) +
          (ℓ : ℝ) / ((N * L : ℕ) : ℝ) + (k : ℝ)) : ℝ) : ℂ) * (q : ℂ) =
        ((((q : ℤ) * k : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hN_ne, hL_ne]; ring
  rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I ((q : ℤ) * k)

/-- Universal energy upper bound for `fracDftMatrix2DShift` applied to any single-target 2D UPA
steering vector $\boldsymbol{a}(\psi_x, \psi_y)$: for $N_x, N_y > 0$, every snapshot $\ell$, and
every bin $p$, the output squared magnitude is at most $N_y N_x$. -/
theorem norm_fracDftMatrix2DShift_mulVec_steeringVec2D_le {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Lx Ly : ℕ) (ℓ : Fin Ly × Fin Lx) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ^ 2 ≤
      (Ny * Nx : ℝ) := by
  have hN_pos : (0 : ℝ) < ((Ny * Nx : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hNy hNx
  have hsqrt_pos : 0 < Real.sqrt ((Ny * Nx : ℕ) : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hterm : ∀ q : Fin Ny × Fin Nx,
      ‖fracDftMatrix2DShift Nx Ny Lx Ly ℓ p q * steeringVec2D Nx Ny ψx ψy q‖ =
        1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) := by
    intro q
    rw [norm_mul, fracDftMatrix2DShift_apply, steeringVec2D_apply, steeringVecY_apply,
      steeringVecX_apply, norm_mul, norm_mul, norm_mul, norm_exp_fracShift_factor,
      norm_exp_fracShift_factor]
    have hc : ‖(1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ)‖ = 1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hy : ‖Complex.exp (Complex.I * (ψy : ℂ) * ((q.1 : ℕ) : ℂ))‖ = 1 := by
      rw [show Complex.I * (ψy : ℂ) * ((q.1 : ℕ) : ℂ) = (((ψy * (q.1 : ℝ)) : ℝ) : ℂ) * Complex.I
        by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
    have hx : ‖Complex.exp (Complex.I * (ψx : ℂ) * ((q.2 : ℕ) : ℂ))‖ = 1 := by
      rw [show Complex.I * (ψx : ℂ) * ((q.2 : ℕ) : ℂ) = (((ψx * (q.2 : ℝ)) : ℝ) : ℂ) * Complex.I
        by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hc, hy, hx]; ring
  have hnorm_le :
      ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ≤
        Real.sqrt ((Ny * Nx : ℕ) : ℝ) := by
    rw [Matrix.mulVec, dotProduct]
    calc
      ‖∑ q : Fin Ny × Fin Nx,
          fracDftMatrix2DShift Nx Ny Lx Ly ℓ p q * steeringVec2D Nx Ny ψx ψy q‖
        ≤ ∑ q : Fin Ny × Fin Nx,
            ‖fracDftMatrix2DShift Nx Ny Lx Ly ℓ p q * steeringVec2D Nx Ny ψx ψy q‖ :=
          norm_sum_le _ _
      _ = ∑ _q : Fin Ny × Fin Nx, (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun q _ ↦ hterm q
      _ = ((Ny * Nx : ℕ) : ℝ) * (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ)) := by
          simp [Fintype.card_prod, Fintype.card_fin]
      _ = Real.sqrt ((Ny * Nx : ℕ) : ℝ) := by
          field_simp [ne_of_gt hsqrt_pos]; exact (Real.sq_sqrt (le_of_lt hN_pos)).symm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [Real.sq_sqrt (le_of_lt hN_pos), Nat.cast_mul] at hsq
  exact hsq

/-- Exact noiseless single-target peak alignment modulo $2\pi$: whenever $(\psi_x, \psi_y)$ agree
modulo $2\pi$ with $2\pi(p_x / N_x + \ell_x / (N_x L_x))$ and
$2\pi(p_y / N_y + \ell_y / (N_y L_y))$, the output of `fracDftMatrix2DShift` at bin $(p, \ell)$
equals $\sqrt{N_y N_x}$ and attains the global maximum squared energy $N_y N_x$ over all
$(p', \ell')$. -/
theorem fracDftMatrix2DShift_mulVec_steeringVec2D_peak_mod_two_pi
    {Nx Ny Lx Ly : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (ℓ : Fin Ly × Fin Lx) (p : Fin Ny × Fin Nx) {ψx ψy : ℝ} {kx ky : ℤ}
    (hψx : ψx = 2 * Real.pi *
      ((p.2.val : ℝ) / (Nx : ℝ) + (ℓ.2.val : ℝ) / ((Nx * Lx : ℕ) : ℝ) + (kx : ℝ)))
    (hψy : ψy = 2 * Real.pi *
      ((p.1.val : ℝ) / (Ny : ℝ) + (ℓ.1.val : ℝ) / ((Ny * Ly : ℕ) : ℝ) + (ky : ℝ))) :
    (fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p =
        (Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) ∧
      ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ^ 2 =
        (Ny * Nx : ℝ) ∧
      ∀ (ℓ' : Fin Ly × Fin Lx) (p' : Fin Ny × Fin Nx),
        ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ' *ᵥ steeringVec2D Nx Ny ψx ψy) p'‖ ^ 2 ≤
          ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < ((Ny * Nx : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hNy hNx
  have hsqrt_ne : (Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hN_pos))
  have hval :
      (fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p =
        (Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) := by
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ q : Fin Ny × Fin Nx,
        fracDftMatrix2DShift Nx Ny Lx Ly ℓ p q * steeringVec2D Nx Ny ψx ψy q =
          (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) := by
      intro q
      rw [fracDftMatrix2DShift_apply, steeringVec2D_apply, steeringVecY_apply, steeringVecX_apply]
      have hx := exp_fracShift_mul_steering_eq_one hNx hLx p.2.val q.2.val ℓ.2.val hψx
      have hy := exp_fracShift_mul_steering_eq_one hNy hLy p.1.val q.1.val ℓ.1.val hψy
      linear_combination
        (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (2 * Real.pi) * (((q.1 : ℕ) : ℂ) / (Ny : ℂ)) *
            (((p.1 : ℕ) : ℂ) + ((ℓ.1 : ℕ) : ℂ) / (Ly : ℂ))) *
            Complex.exp (Complex.I * (ψy : ℂ) * ((q.1 : ℕ) : ℂ))) * hx +
        (1 / Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) * hy
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have hsq : (Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) ^ 2 = ((Ny * Nx : ℕ) : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hN_pos)]; push_cast; rfl
    field_simp [hsqrt_ne]; exact hsq.symm
  have hnorm_sq :
      ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ^ 2 =
        (Ny * Nx : ℝ) := by
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (le_of_lt hN_pos), Nat.cast_mul]
  refine ⟨hval, hnorm_sq, fun ℓ' p' ↦ ?_⟩
  rw [hnorm_sq]
  exact norm_fracDftMatrix2DShift_mulVec_steeringVec2D_le hNx hNy Lx Ly ℓ' ψx ψy p'

/-- Exact noiseless single-target peak alignment for `fracDftMatrix2DShift` at the matched
fractional bin $(p, \ell)$ with $\psi_x = 2\pi(p_x / N_x + \ell_x / (N_x L_x))$ and
$\psi_y = 2\pi(p_y / N_y + \ell_y / (N_y L_y))$. -/
theorem norm_fracDftMatrix2DShift_mulVec_steeringVec2D_peak
    {Nx Ny Lx Ly : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (ℓ : Fin Ly × Fin Lx) (p : Fin Ny × Fin Nx) {ψx ψy : ℝ}
    (hψx : ψx = 2 * Real.pi * ((p.2.val : ℝ) / (Nx : ℝ) + (ℓ.2.val : ℝ) / ((Nx * Lx : ℕ) : ℝ)))
    (hψy : ψy = 2 * Real.pi * ((p.1.val : ℝ) / (Ny : ℝ) + (ℓ.1.val : ℝ) / ((Ny * Ly : ℕ) : ℝ))) :
    (fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p =
        (Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) ∧
      ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ^ 2 =
        (Ny * Nx : ℝ) ∧
      ∀ (ℓ' : Fin Ly × Fin Lx) (p' : Fin Ny × Fin Nx),
        ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ' *ᵥ steeringVec2D Nx Ny ψx ψy) p'‖ ^ 2 ≤
          ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ^ 2 :=
  fracDftMatrix2DShift_mulVec_steeringVec2D_peak_mod_two_pi hNx hNy hLx hLy ℓ p (kx := 0) (ky := 0)
    (by simpa using hψx) (by simpa using hψy)

/-! ### Section 4: Sequential Peak Selection Across Spatial-Temporal Bins -/

/-- The spatial-temporal energy spectrum $|z_{n, \ell}|^2$ of the MiLAC-processed receiver output
matrix $\mathbf{Z}$ at spatial-temporal bin `idx = (n, ℓ)`. -/
noncomputable def spectrumEnergy {ι τ : Type*} (Z : Matrix ι τ ℂ) (idx : ι × τ) : ℝ :=
  ‖Z idx.1 idx.2‖ ^ 2

theorem spectrumEnergy_def {ι τ : Type*} (Z : Matrix ι τ ℂ) (idx : ι × τ) :
    spectrumEnergy Z idx = ‖Z idx.1 idx.2‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem spectrumEnergy_apply {ι τ : Type*} (Z : Matrix ι τ ℂ) (n : ι) (ℓ : τ) :
    spectrumEnergy Z (n, ℓ) = ‖Z n ℓ‖ ^ 2 := by
  rfl

/-- The energy spectrum $|z_{n, \ell}|^2$ is nonnegative at every spatial-temporal bin. -/
theorem spectrumEnergy_nonneg {ι τ : Type*} (Z : Matrix ι τ ℂ) (idx : ι × τ) :
    0 ≤ spectrumEnergy Z idx :=
  sq_nonneg _

/-- The finite set $\widehat{\mathcal{I}}_{k-1} = \{(\widehat{n}_1, \widehat{\ell}_1), \dots,
(\widehat{n}_{k-1}, \widehat{\ell}_{k-1})\}$ of previously identified peak indices before target
step $k$. -/
def prevPeakSet {ι τ : Type*} {K : ℕ} [DecidableEq (ι × τ)]
    (peaks : Fin K → ι × τ) (k : Fin K) : Finset (ι × τ) :=
  (Finset.univ.filter fun j : Fin K ↦ j < k).image peaks

@[simp, grind =]
theorem mem_prevPeakSet_iff {ι τ : Type*} {K : ℕ} [DecidableEq (ι × τ)]
    (peaks : Fin K → ι × τ) (k : Fin K) (idx : ι × τ) :
    idx ∈ prevPeakSet peaks k ↔ ∃ j : Fin K, j < k ∧ peaks j = idx := by
  simp [prevPeakSet]

/-- At the initial target step $k = 0$ (1-indexed $k = 1$), the set of previously identified peak
indices is empty ($\widehat{\mathcal{I}}_0 = \emptyset$). -/
@[simp, grind =]
theorem prevPeakSet_zero {ι τ : Type*} {K : ℕ} [DecidableEq (ι × τ)]
    (peaks : Fin K → ι × τ) (hK : 0 < K) :
    prevPeakSet peaks ⟨0, hK⟩ = ∅ := by
  ext idx
  simp [Fin.lt_def]

/-- Predicate characterizing a sequential $K$-target peak sequence
$\{(\widehat{n}_k, \widehat{\ell}_k)\}_{k=1}^K$ for the receiver output $\mathbf{Z}$: at each step
$k$, the selected bin `peaks k` does not belong to the previously identified peak set
$\widehat{\mathcal{I}}_{k-1}$ and maximizes $|z_{n, \ell}|^2$ over all remaining bins
$(n, \ell) \notin \widehat{\mathcal{I}}_{k-1}$. -/
def IsSequentialPeakSeq {ι τ : Type*} {K : ℕ}
    (Z : Matrix ι τ ℂ) (peaks : Fin K → ι × τ) : Prop :=
  ∀ k : Fin K,
    (∀ j : Fin K, j < k → peaks k ≠ peaks j) ∧
      ∀ idx : ι × τ, (∀ j : Fin K, j < k → idx ≠ peaks j) →
        spectrumEnergy Z idx ≤ spectrumEnergy Z (peaks k)

theorem isSequentialPeakSeq_def {ι τ : Type*} {K : ℕ}
    (Z : Matrix ι τ ℂ) (peaks : Fin K → ι × τ) :
    IsSequentialPeakSeq Z peaks ↔
      ∀ k : Fin K,
        (∀ j : Fin K, j < k → peaks k ≠ peaks j) ∧
          ∀ idx : ι × τ, (∀ j : Fin K, j < k → idx ≠ peaks j) →
            spectrumEnergy Z idx ≤ spectrumEnergy Z (peaks k) := by
  rfl

/-- Characterization of `IsSequentialPeakSeq` directly in terms of the excluded finite set
$\widehat{\mathcal{I}}_{k-1} =$ `prevPeakSet peaks k`. -/
theorem isSequentialPeakSeq_iff_prevPeakSet {ι τ : Type*} {K : ℕ} [DecidableEq (ι × τ)]
    (Z : Matrix ι τ ℂ) (peaks : Fin K → ι × τ) :
    IsSequentialPeakSeq Z peaks ↔
      ∀ k : Fin K,
        peaks k ∉ prevPeakSet peaks k ∧
          ∀ idx ∉ prevPeakSet peaks k,
            spectrumEnergy Z idx ≤ spectrumEnergy Z (peaks k) := by
  rw [isSequentialPeakSeq_def]
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · simp [mem_prevPeakSet_iff, eq_comm]
  · refine forall_congr' fun idx ↦ imp_congr_left ?_
    simp [mem_prevPeakSet_iff, eq_comm]

/-- All peaks selected by a sequential peak sequence are pairwise distinct. -/
theorem IsSequentialPeakSeq.injective {ι τ : Type*} {K : ℕ}
    {Z : Matrix ι τ ℂ} {peaks : Fin K → ι × τ} (h : IsSequentialPeakSeq Z peaks) :
    Function.Injective peaks := by
  intro k₁ k₂ hEq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h k₂).1 k₁ hlt hEq.symm
  · exact (h k₁).1 k₂ hgt hEq

/-- The energy values $|z_{\widehat{n}_k, \widehat{\ell}_k}|^2$ along any sequential peak sequence
are non-increasing with respect to the target order $k$:
$|z_{\widehat{n}_1, \widehat{\ell}_1}|^2 \ge |z_{\widehat{n}_2, \widehat{\ell}_2}|^2 \ge \dots$. -/
theorem IsSequentialPeakSeq.spectrumEnergy_antitone {ι τ : Type*} {K : ℕ}
    {Z : Matrix ι τ ℂ} {peaks : Fin K → ι × τ} (h : IsSequentialPeakSeq Z peaks) :
    Antitone (fun k : Fin K ↦ spectrumEnergy Z (peaks k)) := by
  intro k₁ k₂ hle
  refine (h k₁).2 (peaks k₂) ?_
  intro j hj
  exact (h k₂).1 j (lt_of_lt_of_le hj hle)

/-- For any finite spatial-temporal grid $\iota \times \tau$, any receiver output matrix
$\mathbf{Z}$, and any target count $K \le |\iota \times \tau|$, there exists a sequential peak
sequence of length $K$ satisfying `IsSequentialPeakSeq Z peaks`. -/
theorem exists_isSequentialPeakSeq {ι τ : Type*} [Fintype ι] [Fintype τ]
    (Z : Matrix ι τ ℂ) {K : ℕ} (hK : K ≤ Fintype.card (ι × τ)) :
    ∃ peaks : Fin K → ι × τ, IsSequentialPeakSeq Z peaks := by
  classical
  induction K with
  | zero =>
    refine ⟨Fin.elim0, fun k ↦ k.elim0⟩
  | succ K ih =>
    rcases ih (Nat.le_of_succ_le hK) with ⟨peaks₀, h₀⟩
    let used : Finset (ι × τ) := Finset.univ.image peaks₀
    let rem : Finset (ι × τ) := Finset.univ \ used
    have hused_card : used.card ≤ K := by
      calc used.card
        _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
        _ = K := Fintype.card_fin K
    have hrem_pos : 0 < rem.card := by
      have hsub : (Finset.univ : Finset (ι × τ)).card - used.card ≤ rem.card :=
        le_trans (Finset.le_card_sdiff used Finset.univ) (le_refl _)
      have huniv : (Finset.univ : Finset (ι × τ)).card = Fintype.card (ι × τ) := Finset.card_univ
      omega
    rcases Finset.exists_max_image rem (spectrumEnergy Z) (Finset.card_pos.mp hrem_pos) with
      ⟨pMax, hpMax_mem, hpMax_max⟩
    have hpMax_not_used : ∀ j : Fin K, pMax ≠ peaks₀ j := by
      intro j hEq
      have hmem : pMax ∈ used := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩
      exact (Finset.mem_sdiff.mp hpMax_mem).2 hmem
    refine ⟨Fin.snoc peaks₀ pMax, ?_⟩
    intro k
    refine Fin.lastCases ?_ ?_ k
    · constructor
      · intro j hj
        rcases Fin.exists_castSucc_eq.mpr (ne_of_lt hj) with ⟨j', rfl⟩
        simpa [Fin.snoc_last, Fin.snoc_castSucc] using hpMax_not_used j'
      · intro idx hidx
        have hidx_rem : idx ∈ rem := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ idx, ?_⟩
          rw [Finset.mem_image]
          rintro ⟨j', _, hEq⟩
          have hj_lt : j'.castSucc < Fin.last K := Fin.castSucc_lt_last j'
          have hne := hidx j'.castSucc hj_lt
          rw [Fin.snoc_castSucc] at hne
          exact hne hEq.symm
        simpa [Fin.snoc_last] using hpMax_max idx hidx_rem
    · intro k'
      constructor
      · intro j hj
        have hj_ne : j ≠ Fin.last K := ne_of_lt (lt_trans hj (Fin.castSucc_lt_last k'))
        rcases Fin.exists_castSucc_eq.mpr hj_ne with ⟨j', rfl⟩
        have hj'_lt : j' < k' := Fin.castSucc_lt_castSucc_iff.mp hj
        simpa [Fin.snoc_castSucc] using (h₀ k').1 j' hj'_lt
      · intro idx hidx
        have hidx' : ∀ j' : Fin K, j' < k' → idx ≠ peaks₀ j' := by
          intro j' hj'
          have h := hidx j'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj')
          simpa [Fin.snoc_castSucc] using h
        simpa [Fin.snoc_castSucc] using (h₀ k').2 idx hidx'

/-! ### Section 5: Electrical Angle Wrapping and Azimuth/Elevation Inversion -/

/-- Real modulo-$2$ reduction $\mathrm{mod}(x, 2) = x - 2 \lfloor x / 2 \rfloor \in [0, 2)$. -/
noncomputable def modTwo (x : ℝ) : ℝ :=
  x - 2 * (⌊x / 2⌋ : ℝ)

theorem modTwo_def (x : ℝ) :
    modTwo x = x - 2 * (⌊x / 2⌋ : ℝ) := by
  rfl

/-- The modulo-$2$ reduction `modTwo x` is always nonnegative. -/
theorem modTwo_nonneg (x : ℝ) : 0 ≤ modTwo x := by
  rw [modTwo_def]
  have h := Int.floor_le (x / 2)
  linarith

/-- The modulo-$2$ reduction `modTwo x` is strictly less than $2$. -/
theorem modTwo_lt_two (x : ℝ) : modTwo x < 2 := by
  rw [modTwo_def]
  have h := Int.lt_floor_add_one (x / 2)
  linarith

/-- Periodicity of `modTwo` under arbitrary even integer shifts:
$\mathrm{mod}(x + 2k, 2) = \mathrm{mod}(x, 2)$. -/
@[simp, grind =]
theorem modTwo_add_two_mul_int (x : ℝ) (k : ℤ) : modTwo (x + 2 * (k : ℝ)) = modTwo x := by
  rw [modTwo_def, modTwo_def]
  have hdiv : (x + 2 * (k : ℝ)) / 2 = x / 2 + (k : ℝ) := by ring
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

/-- The modulo-$2$ reduction is periodic with period $2$: $\mathrm{mod}(x + 2, 2) =
\mathrm{mod}(x, 2)$. -/
@[simp, grind =]
theorem modTwo_add_two (x : ℝ) : modTwo (x + 2) = modTwo x := by
  simpa using modTwo_add_two_mul_int x 1

/-- For $x \in [0, 2)$, $\mathrm{mod}(x, 2) = x$. -/
theorem modTwo_eq_self {x : ℝ} (h0 : 0 ≤ x) (h2 : x < 2) : modTwo x = x := by
  rw [modTwo_def]
  have hfl : ⌊x / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl]; simp

/-- Symmetric interval wrapping $u \mapsto \mathrm{mod}(2u + 1, 2) - 1$, which maps a normalized
spatial frequency $u$ into $[-1, 1)$. -/
noncomputable def wrapSymmetricUnit (u : ℝ) : ℝ :=
  modTwo (2 * u + 1) - 1

theorem wrapSymmetricUnit_def (u : ℝ) :
    wrapSymmetricUnit u = modTwo (2 * u + 1) - 1 := by rfl

/-- For every real input $u$, `wrapSymmetricUnit u` lies in $[-1, 1)$. -/
theorem wrapSymmetricUnit_mem_Ico (u : ℝ) :
    -1 ≤ wrapSymmetricUnit u ∧ wrapSymmetricUnit u < 1 := by
  rw [wrapSymmetricUnit_def]
  have h0 := modTwo_nonneg (2 * u + 1)
  have h2 := modTwo_lt_two (2 * u + 1)
  constructor <;> linarith

/-- Periodicity of `wrapSymmetricUnit` with period $1$. -/
@[simp, grind =]
theorem wrapSymmetricUnit_add_one (u : ℝ) :
    wrapSymmetricUnit (u + 1) = wrapSymmetricUnit u := by
  rw [wrapSymmetricUnit_def, wrapSymmetricUnit_def,
    show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by ring, modTwo_add_two]

/-- On the fundamental unambiguous spatial-frequency interval $u \in [-1/2, 1/2)$,
$\mathrm{wrapSymmetricUnit}(u) = 2u$. -/
theorem wrapSymmetricUnit_eq_two_mul {u : ℝ} (h1 : -1 / 2 ≤ u) (h2 : u < 1 / 2) :
    wrapSymmetricUnit u = 2 * u := by
  rw [wrapSymmetricUnit_def, modTwo_eq_self (by linarith) (by linarith)]; ring

/-- The literal $x$-axis electrical-angle estimator
$\widehat{\psi}_{x,k} = \mathrm{mod}(2(n_x / N_x + \ell_x / (N_x L_x)) + 1, 2) - 1 \in [-1, 1)$. -/
noncomputable def estPsiX (Nx Lx : ℕ) (nx ℓx : ℕ) : ℝ :=
  wrapSymmetricUnit (((nx : ℝ) / (Nx : ℝ)) + ((ℓx : ℝ) / ((Nx * Lx : ℕ) : ℝ)))

theorem estPsiX_def (Nx Lx : ℕ) (nx ℓx : ℕ) :
    estPsiX Nx Lx nx ℓx =
      wrapSymmetricUnit (((nx : ℝ) / (Nx : ℝ)) + ((ℓx : ℝ) / ((Nx * Lx : ℕ) : ℝ))) := by rfl

/-- The literal $y$-axis electrical-angle estimator
$\widehat{\psi}_{y,k} = \mathrm{mod}(2(n_y / N_y + \ell_y / (N_y L_y)) + 1, 2) - 1 \in [-1, 1)$. -/
noncomputable def estPsiY (Ny Ly : ℕ) (ny ℓy : ℕ) : ℝ :=
  wrapSymmetricUnit (((ny : ℝ) / (Ny : ℝ)) + ((ℓy : ℝ) / ((Ny * Ly : ℕ) : ℝ)))

theorem estPsiY_def (Ny Ly : ℕ) (ny ℓy : ℕ) :
    estPsiY Ny Ly ny ℓy =
      wrapSymmetricUnit (((ny : ℝ) / (Ny : ℝ)) + ((ℓy : ℝ) / ((Ny * Ly : ℕ) : ℝ))) := by rfl

/-- The estimated $x$-axis electrical angle `estPsiX` always lies in $[-1, 1)$. -/
theorem estPsiX_mem_Ico (Nx Lx nx ℓx : ℕ) :
    -1 ≤ estPsiX Nx Lx nx ℓx ∧ estPsiX Nx Lx nx ℓx < 1 :=
  wrapSymmetricUnit_mem_Ico _

/-- The estimated $y$-axis electrical angle `estPsiY` always lies in $[-1, 1)$. -/
theorem estPsiY_mem_Ico (Ny Ly ny ℓy : ℕ) :
    -1 ≤ estPsiY Ny Ly ny ℓy ∧ estPsiY Ny Ly ny ℓy < 1 :=
  wrapSymmetricUnit_mem_Ico _

/-- Repaired radian-scaled $x$-axis electrical-angle estimator
$\widehat{\psi}_{x,k}^{\mathrm{rad}} = \pi \widehat{\psi}_{x,k} \in [-\pi, \pi)$. -/
noncomputable def estPsiXRad (Nx Lx nx ℓx : ℕ) : ℝ :=
  Real.pi * estPsiX Nx Lx nx ℓx

theorem estPsiXRad_def (Nx Lx nx ℓx : ℕ) :
    estPsiXRad Nx Lx nx ℓx = Real.pi * estPsiX Nx Lx nx ℓx := by rfl

/-- Repaired radian-scaled $y$-axis electrical-angle estimator
$\widehat{\psi}_{y,k}^{\mathrm{rad}} = \pi \widehat{\psi}_{y,k} \in [-\pi, \pi)$. -/
noncomputable def estPsiYRad (Ny Ly ny ℓy : ℕ) : ℝ :=
  Real.pi * estPsiY Ny Ly ny ℓy

theorem estPsiYRad_def (Ny Ly ny ℓy : ℕ) :
    estPsiYRad Ny Ly ny ℓy = Real.pi * estPsiY Ny Ly ny ℓy := by rfl

/-- The repaired $x$-axis electrical-angle estimator `estPsiXRad` lies in $[-\pi, \pi)$. -/
theorem estPsiXRad_mem_Ico (Nx Lx nx ℓx : ℕ) :
    -Real.pi ≤ estPsiXRad Nx Lx nx ℓx ∧ estPsiXRad Nx Lx nx ℓx < Real.pi := by
  rcases estPsiX_mem_Ico Nx Lx nx ℓx with ⟨hlo, hhi⟩
  rw [estPsiXRad_def]
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- The repaired $y$-axis electrical-angle estimator `estPsiYRad` lies in $[-\pi, \pi)$. -/
theorem estPsiYRad_mem_Ico (Ny Ly ny ℓy : ℕ) :
    -Real.pi ≤ estPsiYRad Ny Ly ny ℓy ∧ estPsiYRad Ny Ly ny ℓy < Real.pi := by
  rcases estPsiY_mem_Ico Ny Ly ny ℓy with ⟨hlo, hhi⟩
  rw [estPsiYRad_def]
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private theorem pi_mul_wrapSymmetricUnit_eq_of_mod_two_pi {u ψ : ℝ} {k : ℤ}
    (hlo : -Real.pi ≤ ψ) (hhi : ψ < Real.pi)
    (hmod : ψ = 2 * Real.pi * (u + (k : ℝ))) :
    Real.pi * wrapSymmetricUnit u = ψ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have h2u : 2 * u + 1 = (ψ / Real.pi + 1) + 2 * ((-k : ℤ) : ℝ) := by
    push_cast; field_simp [hpi_ne]; linarith
  have hlo' : 0 ≤ ψ / Real.pi + 1 := by
    have : -1 ≤ ψ / Real.pi := (le_div_iff₀ hpi).mpr (by linarith)
    linarith
  have hhi' : ψ / Real.pi + 1 < 2 := by
    have : ψ / Real.pi < 1 := (div_lt_iff₀ hpi).mpr (by linarith)
    linarith
  rw [wrapSymmetricUnit_def, h2u, modTwo_add_two_mul_int, modTwo_eq_self hlo' hhi']
  field_simp [hpi_ne]; ring

/-- Exact recovery of $\psi_x \in [-\pi, \pi)$ by `estPsiXRad` when $\psi_x$ agrees modulo $2\pi$
with the fractional spatial-frequency bin $2\pi(n_x / N_x + \ell_x / (N_x L_x))$. -/
theorem estPsiXRad_of_psiX {Nx Lx nx ℓx : ℕ} {ψx : ℝ} {k : ℤ}
    (hlo : -Real.pi ≤ ψx) (hhi : ψx < Real.pi)
    (hmatch : ψx = 2 * Real.pi *
      ((nx : ℝ) / (Nx : ℝ) + (ℓx : ℝ) / ((Nx * Lx : ℕ) : ℝ) + (k : ℝ))) :
    estPsiXRad Nx Lx nx ℓx = ψx := by
  rw [estPsiXRad_def, estPsiX_def]
  exact pi_mul_wrapSymmetricUnit_eq_of_mod_two_pi hlo hhi hmatch

/-- Exact recovery of $\psi_y \in [-\pi, \pi)$ by `estPsiYRad` when $\psi_y$ agrees modulo $2\pi$
with the fractional spatial-frequency bin $2\pi(n_y / N_y + \ell_y / (N_y L_y))$. -/
theorem estPsiYRad_of_psiY {Ny Ly ny ℓy : ℕ} {ψy : ℝ} {k : ℤ}
    (hlo : -Real.pi ≤ ψy) (hhi : ψy < Real.pi)
    (hmatch : ψy = 2 * Real.pi *
      ((ny : ℝ) / (Ny : ℝ) + (ℓy : ℝ) / ((Ny * Ly : ℕ) : ℝ) + (k : ℝ))) :
    estPsiYRad Ny Ly ny ℓy = ψy := by
  rw [estPsiYRad_def, estPsiY_def]
  exact pi_mul_wrapSymmetricUnit_eq_of_mod_two_pi hlo hhi hmatch

/-- Exact noiseless single-target peak alignment for `fracDftMatrix2DShift` when the target
electrical angles equal the radian-scaled wrapped estimates `π * estPsiX` and `π * estPsiY`. -/
theorem norm_fracDftMatrix2DShift_mulVec_steeringVec2D_peak_estPsiRad
    {Nx Ny Lx Ly : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (ℓ : Fin Ly × Fin Lx) (p : Fin Ny × Fin Nx) :
    let ψx := Real.pi * estPsiX Nx Lx p.2.val ℓ.2.val
    let ψy := Real.pi * estPsiY Ny Ly p.1.val ℓ.1.val
    (fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p =
        (Real.sqrt ((Ny * Nx : ℕ) : ℝ) : ℂ) ∧
      ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ^ 2 =
        (Ny * Nx : ℝ) ∧
      ∀ (ℓ' : Fin Ly × Fin Lx) (p' : Fin Ny × Fin Nx),
        ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ' *ᵥ steeringVec2D Nx Ny ψx ψy) p'‖ ^ 2 ≤
          ‖(fracDftMatrix2DShift Nx Ny Lx Ly ℓ *ᵥ steeringVec2D Nx Ny ψx ψy) p‖ ^ 2 := by
  dsimp only
  refine fracDftMatrix2DShift_mulVec_steeringVec2D_peak_mod_two_pi hNx hNy hLx hLy ℓ p
    (kx := -⌊(2 * ((p.2.val : ℝ) / (Nx : ℝ) + (ℓ.2.val : ℝ) / ((Nx * Lx : ℕ) : ℝ)) + 1) / 2⌋)
    (ky := -⌊(2 * ((p.1.val : ℝ) / (Ny : ℝ) + (ℓ.1.val : ℝ) / ((Ny * Ly : ℕ) : ℝ)) + 1) / 2⌋)
    ?_ ?_
  · rw [estPsiX_def, wrapSymmetricUnit_def, modTwo_def]; push_cast; ring
  · rw [estPsiY_def, wrapSymmetricUnit_def, modTwo_def]; push_cast; ring

/-- The physical azimuth angle estimator
$\widehat{\varphi}_k = \arctan\!\left(\frac{\widehat{\psi}_{y,k} d_x}{\widehat{\psi}_{x,k}
d_y}\right)$. -/
noncomputable def estPhi (dx dy ψxHat ψyHat : ℝ) : ℝ :=
  Real.arctan ((ψyHat * dx) / (ψxHat * dy))

theorem estPhi_def (dx dy ψxHat ψyHat : ℝ) :
    estPhi dx dy ψxHat ψyHat = Real.arctan ((ψyHat * dx) / (ψxHat * dy)) := by rfl

/-- The physical elevation angle estimator
$\widehat{\vartheta}_k = \arcsin\!\left(\frac{1}{\kappa} \sqrt{\frac{\widehat{\psi}_{x,k}^2}{d_x^2}
+ \frac{\widehat{\psi}_{y,k}^2}{d_y^2}}\right)$. -/
noncomputable def estTheta (κ dx dy ψxHat ψyHat : ℝ) : ℝ :=
  Real.arcsin ((1 / κ) * Real.sqrt ((ψxHat / dx) ^ 2 + (ψyHat / dy) ^ 2))

theorem estTheta_def (κ dx dy ψxHat ψyHat : ℝ) :
    estTheta κ dx dy ψxHat ψyHat =
      Real.arcsin ((1 / κ) * Real.sqrt ((ψxHat / dx) ^ 2 + (ψyHat / dy) ^ 2)) := by rfl

/-- Exact round-trip inversion for the elevation angle $\vartheta \in [0, \pi / 2]$. -/
@[simp, grind =]
theorem estTheta_psiX_psiY {κ dx dy ϑ : ℝ} (φ : ℝ)
    (hκ : 0 < κ) (hdx : 0 < dx) (hdy : 0 < dy)
    (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ ≤ Real.pi / 2) :
    estTheta κ dx dy (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) = ϑ := by
  rw [estTheta_def, psiX_div_sq_add_psiY_div_sq κ dx dy ϑ φ (ne_of_gt hdx) (ne_of_gt hdy)]
  have hprod : 0 ≤ κ * Real.sin ϑ :=
    mul_nonneg (le_of_lt hκ) (Real.sin_nonneg_of_nonneg_of_le_pi hϑ₀ (by linarith [Real.pi_pos]))
  rw [Real.sqrt_sq hprod, show (1 / κ) * (κ * Real.sin ϑ) = Real.sin ϑ by field_simp [ne_of_gt hκ]]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) hϑ₁

/-- Exact round-trip inversion for the azimuth angle $\varphi \in (-\pi / 2, \pi / 2)$ when
$\vartheta \in (0, \pi / 2]$. -/
@[simp, grind =]
theorem estPhi_psiX_psiY {κ dx dy ϑ φ : ℝ}
    (hκ : 0 < κ) (hdx : 0 < dx) (hdy : 0 < dy)
    (hϑ₀ : 0 < ϑ) (hϑ₁ : ϑ ≤ Real.pi / 2)
    (hφ₀ : -(Real.pi / 2) < φ) (hφ₁ : φ < Real.pi / 2) :
    estPhi dx dy (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) = φ := by
  rw [estPhi_def, psiX_def, psiY_def]
  have hsin_ne : Real.sin ϑ ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hϑ₀ (by linarith [Real.pi_pos]))
  have hcos_ne : Real.cos φ ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨hφ₀, hφ₁⟩)
  rw [show (κ * dy * Real.sin ϑ * Real.sin φ * dx) / (κ * dx * Real.sin ϑ * Real.cos φ * dy) =
      Real.tan φ by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [ne_of_gt hκ, ne_of_gt hdx, ne_of_gt hdy, hsin_ne, hcos_ne]]
  exact Real.arctan_tan hφ₀ hφ₁

/-- End-to-end exact physical DoA recovery using the repaired radian-scaled estimators
`estPsiXRad` and `estPsiYRad` on a matched fractional spatial-frequency bin. -/
theorem estTheta_estPhi_estPsiRad_eq {Nx Ny Lx Ly nx ny ℓx ℓy : ℕ}
    {κ dx dy ϑ φ : ℝ} {kx ky : ℤ}
    (hκ : 0 < κ) (hdx : 0 < dx) (hdy : 0 < dy)
    (hϑ₀ : 0 < ϑ) (hϑ₁ : ϑ ≤ Real.pi / 2)
    (hφ₀ : -(Real.pi / 2) < φ) (hφ₁ : φ < Real.pi / 2)
    (hψx_lo : -Real.pi ≤ psiX κ dx ϑ φ) (hψx_hi : psiX κ dx ϑ φ < Real.pi)
    (hψy_lo : -Real.pi ≤ psiY κ dy ϑ φ) (hψy_hi : psiY κ dy ϑ φ < Real.pi)
    (hmatchX : psiX κ dx ϑ φ = 2 * Real.pi *
      ((nx : ℝ) / (Nx : ℝ) + (ℓx : ℝ) / ((Nx * Lx : ℕ) : ℝ) + (kx : ℝ)))
    (hmatchY : psiY κ dy ϑ φ = 2 * Real.pi *
      ((ny : ℝ) / (Ny : ℝ) + (ℓy : ℝ) / ((Ny * Ly : ℕ) : ℝ) + (ky : ℝ))) :
    estTheta κ dx dy (estPsiXRad Nx Lx nx ℓx) (estPsiYRad Ny Ly ny ℓy) = ϑ ∧
      estPhi dx dy (estPsiXRad Nx Lx nx ℓx) (estPsiYRad Ny Ly ny ℓy) = φ := by
  rw [estPsiXRad_of_psiX hψx_lo hψx_hi hmatchX, estPsiYRad_of_psiY hψy_lo hψy_hi hmatchY]
  exact ⟨estTheta_psiX_psiY φ hκ hdx hdy (le_of_lt hϑ₀) hϑ₁,
    estPhi_psiX_psiY hκ hdx hdy hϑ₀ hϑ₁ hφ₀ hφ₁⟩

/-- Counterexample showing that literal `estPsiX` and `estPsiY` omit a factor of $\pi$ relative to
`psiX`, `psiY`, and `estTheta`: at half-wavelength spacing ($\lambda = 2, d_x = d_y = 1,
\kappa = \pi$) and $(\vartheta, \varphi) = (\pi / 6, 0)$ on a $4 \times 4$ UPA ($L_x = L_y = 1$),
bin $(p, \ell) = ((0, 1), (0, 0))$ gives `estPsiX = 1/2 ≠ π/2` and
`estTheta = arcsin(1/(2π)) ≠ π/6`. -/
theorem estTheta_literal_estPsi_ne_counterexample :
    wavenumber 2 = Real.pi ∧
      psiX Real.pi 1 (Real.pi / 6) 0 = Real.pi / 2 ∧
      psiY Real.pi 1 (Real.pi / 6) 0 = 0 ∧
      estPsiX 4 1 1 0 = 1 / 2 ∧
      estPsiX 4 1 1 0 ≠ psiX Real.pi 1 (Real.pi / 6) 0 ∧
      estPsiY 4 1 0 0 = 0 ∧
      estTheta Real.pi 1 1 (estPsiX 4 1 1 0) (estPsiY 4 1 0 0) =
        Real.arcsin (1 / (2 * Real.pi)) ∧
      estTheta Real.pi 1 1 (estPsiX 4 1 1 0) (estPsiY 4 1 0 0) ≠ Real.pi / 6 := by
  have hw : wavenumber 2 = Real.pi := by rw [wavenumber_def]; ring
  have hpx : psiX Real.pi 1 (Real.pi / 6) 0 = Real.pi / 2 := by
    rw [psiX_def, Real.sin_pi_div_six, Real.cos_zero]; ring
  have hpy : psiY Real.pi 1 (Real.pi / 6) 0 = 0 := by rw [psiY_def, Real.sin_zero]; ring
  have hex : estPsiX 4 1 1 0 = 1 / 2 := by
    rw [estPsiX_def]; norm_num
    rw [wrapSymmetricUnit_eq_two_mul (by norm_num) (by norm_num)]; norm_num
  have hey : estPsiY 4 1 0 0 = 0 := by
    rw [estPsiY_def]; norm_num
    rw [wrapSymmetricUnit_eq_two_mul (by norm_num) (by norm_num)]; norm_num
  have hθ : estTheta Real.pi 1 1 (estPsiX 4 1 1 0) (estPsiY 4 1 0 0) =
      Real.arcsin (1 / (2 * Real.pi)) := by
    rw [estTheta_def, hex, hey, div_one, zero_div, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by norm_num)]
    congr 1; ring
  have hne_ψ : estPsiX 4 1 1 0 ≠ psiX Real.pi 1 (Real.pi / 6) 0 := by
    rw [hex, hpx]; linarith [Real.two_le_pi]
  have hne_θ : estTheta Real.pi 1 1 (estPsiX 4 1 1 0) (estPsiY 4 1 0 0) ≠ Real.pi / 6 := by
    rw [hθ]
    intro heq
    have hsin := congrArg Real.sin heq
    have hle1 : 1 / (2 * Real.pi) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Real.two_le_pi])
    have hge1 : -1 ≤ 1 / (2 * Real.pi) := by
      have : 0 ≤ 1 / (2 * Real.pi) := by positivity
      linarith
    rw [Real.sin_arcsin hge1 hle1, Real.sin_pi_div_six] at hsin
    have hpi1 : Real.pi = 1 := by
      have hne : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hne] at hsin; linarith
    linarith [Real.two_le_pi]
  exact ⟨hw, hpx, hpy, hex, hne_ψ, hey, hθ, hne_θ⟩

/-- Counterexample showing that single-argument `arctan` in `estPhi` cannot recover azimuth angles
outside $(-\pi/2, \pi/2)$: for $\kappa, d_x, d_y > 0$ and $(\vartheta, \varphi) = (\pi / 4, \pi)$,
the denominator $\psi_x d_y$ is nonzero, yet `estPhi` evaluates to $0 \neq \pi$. -/
theorem estPhi_pi_ne_pi {κ dx dy : ℝ} (hκ : 0 < κ) (hdx : 0 < dx) (hdy : 0 < dy) :
    psiX κ dx (Real.pi / 4) Real.pi * dy ≠ 0 ∧
      estPhi dx dy (psiX κ dx (Real.pi / 4) Real.pi) (psiY κ dy (Real.pi / 4) Real.pi) = 0 ∧
      estPhi dx dy (psiX κ dx (Real.pi / 4) Real.pi) (psiY κ dy (Real.pi / 4) Real.pi) ≠
        Real.pi := by
  have hden : psiX κ dx (Real.pi / 4) Real.pi * dy ≠ 0 := by
    rw [psiX_def, Real.sin_pi_div_four, Real.cos_pi]
    have hpos : 0 < κ * dx * (Real.sqrt 2 / 2) * dy := by positivity
    nlinarith
  have hval : estPhi dx dy (psiX κ dx (Real.pi / 4) Real.pi) (psiY κ dy (Real.pi / 4) Real.pi) =
      0 := by
    rw [estPhi_def, psiY_def, Real.sin_pi]; simp
  exact ⟨hden, hval, by rw [hval]; exact Real.pi_ne_zero.symm⟩

/-! ### Section 6: Computational Complexity of Digital vs. MiLAC Fractional 2D DFT -/

/-- Floating-point operation count $\frac{34}{9} M \log_2 M$ of a 1D split-radix FFT of length
$M$. -/
noncomputable def dft1DComplexity (M : ℝ) : ℝ :=
  (34 / 9) * M * Real.logb 2 M

theorem dft1DComplexity_def (M : ℝ) :
    dft1DComplexity M = (34 / 9) * M * Real.logb 2 M := by rfl

/-- Per-snapshot floating-point complexity of a digital 2D DFT executed via $N_x$ column 1D FFTs of
length $N_y$ and $N_y$ row 1D FFTs of length $N_x$. -/
noncomputable def digital2DDftSnapshotComplexity (Nx Ny : ℝ) : ℝ :=
  Nx * dft1DComplexity Ny + Ny * dft1DComplexity Nx

theorem digital2DDftSnapshotComplexity_def (Nx Ny : ℝ) :
    digital2DDftSnapshotComplexity Nx Ny = Nx * dft1DComplexity Ny + Ny * dft1DComplexity Nx := by
  rfl

/-- Total floating-point complexity $\frac{34}{9} L N \log_2 N$ of the $L$-snapshot digital
fractional 2D DFT over $N = N_x N_y$ antennas. -/
noncomputable def digitalFrac2DDftComplexity (L N : ℝ) : ℝ :=
  (34 / 9) * L * N * Real.logb 2 N

theorem digitalFrac2DDftComplexity_def (L N : ℝ) :
    digitalFrac2DDftComplexity L N = (34 / 9) * L * N * Real.logb 2 N := by rfl

/-- For $N_x > 0$ and $N_y > 0$, the sum of the $N_x$ column 1D-DFT complexities and $N_y$ row
1D-DFT complexities equals $\frac{34}{9} (N_x N_y) \log_2(N_x N_y)$. -/
theorem digital2DDftSnapshotComplexity_eq {Nx Ny : ℝ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    digital2DDftSnapshotComplexity Nx Ny = (34 / 9) * (Nx * Ny) * Real.logb 2 (Nx * Ny) := by
  rw [digital2DDftSnapshotComplexity_def, dft1DComplexity_def, dft1DComplexity_def,
    Real.logb_mul (ne_of_gt hNx) (ne_of_gt hNy)]
  ring

/-- Across $L$ snapshots with $N_x > 0$ and $N_y > 0$, the cumulative digital 2D-DFT complexity
equals `digitalFrac2DDftComplexity L (Nx * Ny)`. -/
theorem mul_digital2DDftSnapshotComplexity_eq_digitalFrac2DDftComplexity
    (L : ℝ) {Nx Ny : ℝ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    L * digital2DDftSnapshotComplexity Nx Ny = digitalFrac2DDftComplexity L (Nx * Ny) := by
  rw [digital2DDftSnapshotComplexity_eq hNx hNy, digitalFrac2DDftComplexity_def]; ring

end Papers.arxiv_2605_21020
