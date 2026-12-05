module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent
   Metasurfaces", arXiv:2602.20983 (v1), https://arxiv.org/abs/2602.20983. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_20983.Defs

import PaperLib.Probability.Moments.ProperComplexQuadratic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# SIM Channel Model, Uplink MMSE Estimation, PPZF Precoding, and Wishart Proxies

Complete formalization of the system model, channel statistics, linear MMSE estimation theory,
protective partial zero-forcing (PPZF) precoding properties, passive SIM operator-norm bounds,
deterministic Wishart proxy derivations, and compiled-source discrepancy witnesses from
`arXiv:2602.20983v1`, proved under standard Lean axioms:

1. **SIM Phase-Shift Unitarity, Geometry & Passive Spectral Norm**: unitarity of `simPhaseMatrix`,
   zero-coupling reduction of `couplingAwarePhaseMatrix`, grid index and 3D propagation distance
   bounds, unit modulus of `losSteeringEntry`, and strict contraction
   `‖simCascadeMatrix θ₁ H₁ θ H‖ < 1` whenever all inter-layer propagation matrices satisfy
   `‖H ℓ‖ < 1` and `‖H₁‖ < 1`.
2. **Instantaneous Ricean Channel Law & Second Moment**: affine pushforward law `channelLaw` from
   standard circularly symmetric complex Gaussian NLoS components, exact second moment
   `kappa * barBeta * losTraceGain F zBar + barBeta * simTraceGain F`, and passive-SIM
   counterexample for the transposed inner-product formula.
3. **Uplink Linear MMSE Estimation & Spectral Inequalities**: positive definiteness of
   `mmsePilotDenomMatrix`, Hermiticity and covariance propagation of `mmseFilterMatrix`, Gaussian
   pushforward law of the MMSE channel estimate, positive semidefiniteness of `mmseEstCovMatrix`
   and `mmseErrorCovMatrix` via simultaneous unitary spectral diagonalization of `Fᴴ * F`,
   collinear pilot-sharing scaling, exact second moment of the MMSE estimate, universal Jensen
   lower bound `mmseGamma ≤ (mmseEstCovMatrix ...).trace.re` (and error-variance upper bound
   `(mmseErrorCovMatrix ...).trace.re ≤ closedFormErrorVar`), exact equality in the isotropic
   regime `Fᴴ * F = c₀ • 1`, and passive-SIM strict-inequality witness for anisotropic `F`.
4. **Power Budget, PPZF Null-Space Projection & Deterministic Wishart Proxies**: normalized
   downlink transmit power equivalence, Hermiticity, idempotence, IR-nulling, and exact trace
   `N - K_I` of `irNullProjection` (with `N = 2, K_I = 1` non-identity witness and asymptotic
   normalized trace limit `1`), exact norm-squared and biorthogonality identities for
   `zfRawPrecoder`, `pmrtRawPrecoder`, `zfPrecoder`, and `pmrtPrecoder` (plus exponent sign
   witness), positive definiteness of `proxyWishartMatrix`, strict positivity of `alphaZFApprox`
   and `alphaPMRTApprox`, diagonal evaluation, and noiseless trace convergence
   `(mmseEstCovMatrix ...).trace.re → barBeta * simTraceGain F`.

## Source correspondence

* `arXiv:2602.20983v1`, Section II (`\label{sec:Sysmodel}`), Remark 1, Equations
  `\label{eq:Fm}`, `\label{eq:rayleigh_sommerfeld_coeffi}`, `\label{eq:3D_distance}`, Remark 2
  (`\label{remark:2ndmoment_gmk}`).
* `arXiv:2602.20983v1`, Section II-B (`\label{phase:ULforCE}`), Section II-C
  (`\label{eq:transmitpowerconstraint}`), Section II-D (`\label{eq:wemrtzf}`,
  `\label{eq:alphapzf:approx}`, `\label{eq:alphapzf2:approx}`, `\label{eq:alphapmrt:approx}`).
* `arXiv:2602.20983v1`, Section VI-A (`\label{sec:simsettings}`) and Appendix A
  (`\label{appendix:A1}`).
-/

public section

namespace Papers.arxiv_2602_20983

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

/-! ### 1. SIM Phase-Shift Unitarity, Geometry, and Passive Cascade Spectral Norm -/

private lemma star_exp_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp

/-- Every diagonal metasurface phase-shift matrix satisfies `Φᴴ * Φ = 1`. -/
theorem simPhaseMatrix_conjTranspose_mul_self {S : ℕ} (θ : Fin S → ℝ) :
    (simPhaseMatrix θ)ᴴ * simPhaseMatrix θ = 1 := by
  rw [simPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext s
  rw [Pi.star_apply, star_exp_I_mul_ofReal, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Every diagonal metasurface phase-shift matrix satisfies `Φ * Φᴴ = 1`. -/
theorem simPhaseMatrix_mul_conjTranspose_self {S : ℕ} (θ : Fin S → ℝ) :
    simPhaseMatrix θ * (simPhaseMatrix θ)ᴴ = 1 := by
  rw [simPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext s
  rw [Pi.star_apply, star_exp_I_mul_ofReal, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- When mutual coupling vanishes (`Smat = 0`), the multiport coupling-aware metasurface response
reduces identically to the diagonal phase-shift matrix `simPhaseMatrix θ`. -/
theorem couplingAwarePhaseMatrix_zero {S : ℕ} (θ : Fin S → ℝ) :
    couplingAwarePhaseMatrix θ 0 = simPhaseMatrix θ := by
  have h1 : (1 : Matrix (Fin S) (Fin S) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [couplingAwarePhaseMatrix_def, Matrix.mul_zero, sub_zero, h1, Matrix.mul_one]

/-- On any positive-width planar grid, the 1-indexed vertical coordinate is at least `1`. -/
theorem elemCoordZ_pos {gridWidth : ℕ} (hW : 0 < gridWidth) (s : ℕ) :
    1 ≤ elemCoordZ gridWidth s := by
  rw [elemCoordZ_apply]; exact (Nat.le_div_iff_mul_le hW).2 (by omega)

/-- On any positive-width planar grid, the 1-indexed horizontal element coordinate lies in
`[1, gridWidth]`. -/
theorem elemCoordY_bounds {gridWidth : ℕ} (hW : 0 < gridWidth) (s : ℕ) :
    1 ≤ elemCoordY gridWidth s ∧ elemCoordY gridWidth s ≤ gridWidth := by
  rw [elemCoordY_apply]; have := Nat.mod_lt s hW; omega

/-- Inter-layer propagation distance is bounded below by `dSIM` whenever `0 ≤ dSIM`. -/
theorem interLayerDist_ge_dSIM {dPS dSIM sz sy s'z s'y : ℝ} (hd : 0 ≤ dSIM) :
    dSIM ≤ interLayerDist dPS dSIM sz sy s'z s'y := by
  conv_lhs => rw [← Real.sqrt_sq hd]
  rw [interLayerDist_apply]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Inter-layer propagation distance is strictly positive whenever `0 < dSIM`. -/
theorem interLayerDist_pos {dPS dSIM sz sy s'z s'y : ℝ} (hd : 0 < dSIM) :
    0 < interLayerDist dPS dSIM sz sy s'z s'y :=
  lt_of_lt_of_le hd (interLayerDist_ge_dSIM hd.le)

/-- Every planar-array LoS steering entry has unit complex modulus. -/
theorem norm_losSteeringEntry (dPS lam sz sy chi eps : ℝ) :
    ‖losSteeringEntry dPS lam sz sy chi eps‖ = 1 := by
  rw [losSteeringEntry_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Every diagonal metasurface phase-shift matrix has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_simPhaseMatrix_le {S : ℕ} (θ : Fin S → ℝ) :
    ‖simPhaseMatrix θ‖ ≤ 1 := by
  rw [simPhaseMatrix_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The `ℓ²` operator norm of an `L`-stage metasurface layer product is bounded by the product of
the inter-layer propagation operator norms. -/
theorem l2_opNorm_simLayerProduct_le {S L : ℕ} (θ : Fin L → Fin S → ℝ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) :
    ‖simLayerProduct L θ H‖ ≤ ∏ ℓ : Fin L, ‖H ℓ‖ := by
  induction L with
  | zero =>
    simpa only [simLayerProduct_zero, Finset.univ_eq_empty, Finset.prod_empty] using
      (Matrix.l2_opNorm_one_le : ‖(1 : Matrix (Fin S) (Fin S) ℂ)‖ ≤ 1)
  | succ L ih =>
    rw [simLayerProduct_succ, Fin.prod_univ_castSucc]
    have h1 := (simPhaseMatrix (θ (Fin.last L)) * H (Fin.last L)).l2_opNorm_mul
      (simLayerProduct L (θ ∘ Fin.castSucc) (H ∘ Fin.castSucc))
    have h2 := (simPhaseMatrix (θ (Fin.last L))).l2_opNorm_mul (H (Fin.last L))
    have hphi := l2_opNorm_simPhaseMatrix_le (θ (Fin.last L))
    have hih := ih (θ ∘ Fin.castSucc) (H ∘ Fin.castSucc)
    have hprod_nn : 0 ≤ ∏ i : Fin L, ‖H (Fin.castSucc i)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    calc
      ‖simPhaseMatrix (θ (Fin.last L)) * H (Fin.last L) *
          simLayerProduct L (θ ∘ Fin.castSucc) (H ∘ Fin.castSucc)‖
        ≤ (‖simPhaseMatrix (θ (Fin.last L))‖ * ‖H (Fin.last L)‖) *
            ‖simLayerProduct L (θ ∘ Fin.castSucc) (H ∘ Fin.castSucc)‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (1 * ‖H (Fin.last L)‖) * ∏ i : Fin L, ‖H (Fin.castSucc i)‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hphi (norm_nonneg _)) hih
            (norm_nonneg _) (by positivity)
      _ = (∏ i : Fin L, ‖H (Fin.castSucc i)‖) * ‖H (Fin.last L)‖ := by ring

/-- Submultiplicative `ℓ²` operator-norm bound for the full `(L + 1)`-layer SIM cascade matrix. -/
theorem l2_opNorm_simCascadeMatrix_le {S N L : ℕ} (θ₁ : Fin S → ℝ)
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (θ : Fin L → Fin S → ℝ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ) :
    ‖simCascadeMatrix θ₁ H₁ θ H‖ ≤ (∏ ℓ : Fin L, ‖H ℓ‖) * ‖H₁‖ := by
  rw [simCascadeMatrix_def]
  have h1 := (simLayerProduct L θ H).l2_opNorm_mul (simPhaseMatrix θ₁ * H₁)
  have h2 := (simPhaseMatrix θ₁).l2_opNorm_mul H₁
  calc
    ‖simLayerProduct L θ H * (simPhaseMatrix θ₁ * H₁)‖
      ≤ ‖simLayerProduct L θ H‖ * (‖simPhaseMatrix θ₁‖ * ‖H₁‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ ≤ (∏ ℓ : Fin L, ‖H ℓ‖) * (1 * ‖H₁‖) :=
        mul_le_mul (l2_opNorm_simLayerProduct_le θ H)
          (mul_le_mul_of_nonneg_right (l2_opNorm_simPhaseMatrix_le θ₁) (norm_nonneg _))
          (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = (∏ ℓ : Fin L, ‖H ℓ‖) * ‖H₁‖ := by ring

private lemma prod_le_one_of_le_one :
    ∀ {L : ℕ} (f : Fin L → ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → ∏ i : Fin L, f i ≤ 1
  | 0, _, _, _ => by simp
  | L + 1, f, hf0, hf1 => by
    rw [Fin.prod_univ_castSucc]
    calc
      (∏ i : Fin L, f (Fin.castSucc i)) * f (Fin.last L)
        ≤ 1 * 1 := mul_le_mul (prod_le_one_of_le_one _ (fun _ ↦ hf0 _) (fun _ ↦ hf1 _))
            (hf1 _) (hf0 _) zero_le_one
      _ = 1 := one_mul 1

/-- Passive SIM energy conservation: when `‖H₁‖ < 1` and `∀ ℓ, ‖H ℓ‖ < 1`, the full SIM cascade
matrix satisfies `‖simCascadeMatrix θ₁ H₁ θ H‖ < 1` for all phase-shift vectors. -/
theorem l2_opNorm_simCascadeMatrix_lt_one {S N L : ℕ} (θ₁ : Fin S → ℝ)
    (H₁ : Matrix (Fin S) (Fin N) ℂ) (θ : Fin L → Fin S → ℝ)
    (H : Fin L → Matrix (Fin S) (Fin S) ℂ)
    (hH₁ : ‖H₁‖ < 1) (hH : ∀ ℓ, ‖H ℓ‖ < 1) :
    ‖simCascadeMatrix θ₁ H₁ θ H‖ < 1 := by
  have hprod_le : ∏ ℓ : Fin L, ‖H ℓ‖ ≤ 1 :=
    prod_le_one_of_le_one (fun ℓ ↦ ‖H ℓ‖) (fun _ ↦ norm_nonneg _) fun ℓ ↦ (hH ℓ).le
  calc
    ‖simCascadeMatrix θ₁ H₁ θ H‖
      ≤ (∏ ℓ : Fin L, ‖H ℓ‖) * ‖H₁‖ := l2_opNorm_simCascadeMatrix_le θ₁ H₁ θ H
    _ ≤ 1 * ‖H₁‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    _ < 1 := by linarith

/-! ### 2. Instantaneous Channel Law, Second Moment, and Discrepancy Witness -/

/-- `losTraceGain F zBar` equals the squared Euclidean norm `∑ n, ‖(Fᴴ *ᵥ zBar) n‖ ^ 2`. -/
theorem losTraceGain_eq_sum_norm_sq {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ)
    (zBar : Fin S → ℂ) :
    losTraceGain F zBar = ∑ n : Fin N, ‖(Fᴴ *ᵥ zBar) n‖ ^ 2 := by
  rw [losTraceGain_apply]
  have htr : (F * Fᴴ * Matrix.vecMulVec zBar (star zBar)).trace =
      ((∑ n : Fin N, ‖(Fᴴ *ᵥ zBar) n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    calc
      ∑ s₁ : Fin S, ∑ s₂ : Fin S,
          (∑ n : Fin N, F s₁ n * star (F s₂ n)) * (zBar s₂ * star (zBar s₁))
        = ∑ n : Fin N,
            (∑ s₂ : Fin S, star (F s₂ n) * zBar s₂) *
              (∑ s₁ : Fin S, F s₁ n * star (zBar s₁)) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext s₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by ring
      _ = ∑ n : Fin N, ((‖∑ s : Fin S, star (F s n) * zBar s‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hconj : (∑ s₁ : Fin S, F s₁ n * star (zBar s₁)) =
              star (∑ s : Fin S, star (F s n) * zBar s) := by
            rw [star_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by rw [star_mul', star_star, mul_comm]
          rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [htr, Complex.ofReal_re]

/-- `losTraceGain F zBar` is always nonnegative. -/
theorem losTraceGain_nonneg {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) :
    0 ≤ losTraceGain F zBar := by
  rw [losTraceGain_eq_sum_norm_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Cyclic trace symmetry `simTraceGain F = (Fᴴ * F).trace.re`. -/
theorem simTraceGain_eq_trace_conjTranspose_mul_self {S N : ℕ}
    (F : Matrix (Fin S) (Fin N) ℂ) :
    simTraceGain F = (Fᴴ * F).trace.re := by
  rw [simTraceGain_apply, Matrix.trace_mul_comm F Fᴴ]

/-- `simTraceGain F` is always nonnegative. -/
theorem simTraceGain_nonneg {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    0 ≤ simTraceGain F := by
  rw [simTraceGain_apply]
  have htr : (F * Fᴴ).trace = ((∑ s : Fin S, ∑ n : Fin N, ‖F s n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [htr, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_norm_sq_losChannelMean {S N : ℕ} {barBeta kappa : ℝ}
    (hBeta : 0 ≤ barBeta) (hKappa : 0 ≤ kappa) (F : Matrix (Fin S) (Fin N) ℂ)
    (zBar : Fin S → ℂ) :
    (∑ n : Fin N, ‖losChannelMean barBeta kappa F zBar n‖ ^ 2) =
      kappa * barBeta * losTraceGain F zBar := by
  simp only [losChannelMean_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt (mul_nonneg hBeta hKappa), ← Finset.mul_sum,
    ← losTraceGain_eq_sum_norm_sq]
  ring

private lemma posSemidef_smul_conjTranspose_mul_self {S N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    (((c : ℝ) : ℂ) • (Fᴴ * F)).PosSemidef := by
  let B : Matrix (Fin S) (Fin N) ℂ := ((Real.sqrt c : ℝ) : ℂ) • F
  have hB : Bᴴ * B = ((c : ℝ) : ℂ) • (Fᴴ * F) := by
    simp only [B, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hc]
  rw [← hB]; exact Matrix.posSemidef_conjTranspose_mul_self B

/-- Pushing `zTilde ~ CN(0, I_S)` forward through `instantaneousChannel barBeta kappa F zBar`
yields `properComplexGaussianMeasure (losChannelMean barBeta kappa F zBar) (barBeta • Fᴴ F)`. -/
theorem map_instantaneousChannel_properComplexGaussianMeasure {S N : ℕ} {barBeta : ℝ}
    (hBeta : 0 ≤ barBeta) (kappa : ℝ) (F : Matrix (Fin S) (Fin N) ℂ)
    (zBar : Fin S → ℂ) :
    (properComplexGaussianMeasure (0 : Fin S → ℂ) 1).map
        (instantaneousChannel barBeta kappa F zBar) =
      properComplexGaussianMeasure (losChannelMean barBeta kappa F zBar)
        (((barBeta : ℝ) : ℂ) • (Fᴴ * F)) := by
  let L : Matrix (Fin N) (Fin S) ℂ := ((Real.sqrt barBeta : ℝ) : ℂ) • Fᴴ
  have hfun : instantaneousChannel barBeta kappa F zBar =
      fun zTilde ↦ L *ᵥ zTilde + losChannelMean barBeta kappa F zBar := by
    funext zTilde; ext n
    simp only [instantaneousChannel_apply, riceanSurfaceChannel_def, losChannelMean_apply,
      Pi.add_apply, L, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Real.sqrt_mul hBeta, Complex.ofReal_mul]; ring
  have hcov : L * (1 : Matrix (Fin S) (Fin S) ℂ) * Lᴴ = ((barBeta : ℝ) : ℂ) • (Fᴴ * F) := by
    simp only [L, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hBeta]
  have hpsd : (1 : Matrix (Fin S) (Fin S) ℂ).PosSemidef := by
    simpa only [Matrix.conjTranspose_one, Matrix.mul_one] using
      Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin S) (Fin S) ℂ)
  simpa only [hfun, hcov, Matrix.mulVec_zero, zero_add] using
    map_affine_properComplexGaussianMeasure (0 : Fin S → ℂ) hpsd L
      (losChannelMean barBeta kappa F zBar)

/-- Pushing `zTilde ~ CN(0, I_S)` forward through `instantaneousChannel` yields `channelLaw`. -/
theorem map_instantaneousChannel_eq_channelLaw {S N : ℕ} {barBeta : ℝ}
    (hBeta : 0 ≤ barBeta) (kappa : ℝ) (F : Matrix (Fin S) (Fin N) ℂ)
    (zBar : Fin S → ℂ) :
    (properComplexGaussianMeasure (0 : Fin S → ℂ) 1).map
        (instantaneousChannel barBeta kappa F zBar) =
      channelLaw barBeta kappa F zBar := by
  rw [channelLaw_def]
  exact map_instantaneousChannel_properComplexGaussianMeasure hBeta kappa F zBar

/-- For `0 ≤ barBeta` and `0 ≤ kappa`, the expected squared Euclidean norm of
`instantaneousChannel barBeta kappa F zBar` under `zTilde ~ CN(0, I_S)` equals
`kappa * barBeta * losTraceGain F zBar + barBeta * simTraceGain F`. -/
theorem integral_norm_sq_instantaneousChannel {S N : ℕ} {barBeta kappa : ℝ}
    (hBeta : 0 ≤ barBeta) (hKappa : 0 ≤ kappa) (F : Matrix (Fin S) (Fin N) ℂ)
    (zBar : Fin S → ℂ) :
    ∫ zTilde, (∑ n : Fin N, ‖instantaneousChannel barBeta kappa F zBar zTilde n‖ ^ 2)
        ∂properComplexGaussianMeasure (0 : Fin S → ℂ) 1 =
      kappa * barBeta * losTraceGain F zBar + barBeta * simTraceGain F := by
  have hmeas : Measurable (instantaneousChannel barBeta kappa F zBar) := by
    have h : instantaneousChannel barBeta kappa F zBar = fun zTilde ↦
        Fᴴ *ᵥ fun s ↦ (Real.sqrt barBeta : ℂ) * ((Real.sqrt kappa : ℂ) * zBar s + zTilde s) := by
      funext zTilde; rw [instantaneousChannel_def, riceanSurfaceChannel_def]
    rw [h]; fun_prop
  have hint := integrable_sum_norm_sq_properComplexGaussianMeasure
    (losChannelMean barBeta kappa F zBar) (((barBeta : ℝ) : ℂ) • (Fᴴ * F))
  have hmap := map_instantaneousChannel_properComplexGaussianMeasure hBeta kappa F zBar
  rw [← hmap] at hint
  have hval := integral_sum_norm_sq_properComplexGaussianMeasure
    (losChannelMean barBeta kappa F zBar) (posSemidef_smul_conjTranspose_mul_self hBeta F)
  rw [← hmap, integral_map hmeas.aemeasurable hint.aestronglyMeasurable] at hval
  rw [hval, sum_norm_sq_losChannelMean hBeta hKappa, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, ← simTraceGain_eq_trace_conjTranspose_mul_self]

/-- On `S = 2, N = 2` with passive SIM cascade matrix `F = diag(1/2, 0)` (`‖F‖ < 1`),
unit-modulus steering vector `zBar = (1, 1)`, and `barBeta = 1, kappa = 1`, the expected squared
norm `1/2` strictly differs from `(∑ s, ‖zBar s‖ ^ 2) * simTraceGain F + simTraceGain F = 3/4`. -/
theorem counterexample_remark2_transposed_inner_product :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℂ) (zBar : Fin 2 → ℂ),
      ‖F‖ < 1 ∧ (∀ s, ‖zBar s‖ = 1) ∧
        (∫ zTilde, (∑ n : Fin 2, ‖instantaneousChannel 1 1 F zBar zTilde n‖ ^ 2)
            ∂properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) ≠
          1 * 1 * (∑ s : Fin 2, ‖zBar s‖ ^ 2) * simTraceGain F + 1 * simTraceGain F := by
  let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), 0]
  let zBar : Fin 2 → ℂ := fun _ ↦ 1
  refine ⟨F, zBar, ?_, fun _ ↦ norm_one, ?_⟩
  · rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
      (fun i ↦ by fin_cases i <;> norm_num) |>.trans_lt (by norm_num)
  · rw [integral_norm_sq_instantaneousChannel zero_le_one zero_le_one,
      losTraceGain_eq_sum_norm_sq, simTraceGain_apply]
    have hFz0 : (Fᴴ *ᵥ zBar) 0 = 1 / 2 := by
      simp [F, zBar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff]
    have hFz1 : (Fᴴ *ᵥ zBar) 1 = 0 := by
      simp [F, zBar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hFF : (F * Fᴴ).trace.re = 1 / 4 := by
      simp only [F, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      norm_num
    simp only [Fin.sum_univ_two, hFz0, hFz1, hFF, zBar]
    norm_num

/-! ### 3. Uplink MMSE Estimation, Spectral Diagonalization, and Jensen Bound -/

private noncomputable def conjUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (d : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ

private lemma conjUnitary_one {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    conjUnitary U (fun _ ↦ 1) = 1 := by
  simp only [conjUnitary, Matrix.diagonal_one, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.1 U.2

private lemma conjUnitary_smul {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (c : ℂ) (d : Fin N → ℂ) :
    c • conjUnitary U d = conjUnitary U (fun n ↦ c * d n) := by
  dsimp only [conjUnitary]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  refine congrArg (fun D ↦ (U : Matrix (Fin N) (Fin N) ℂ) * D * _) ?_
  ext i j; by_cases h : i = j <;> simp [h]

private lemma conjUnitary_add {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (d₁ d₂ : Fin N → ℂ) :
    conjUnitary U d₁ + conjUnitary U d₂ = conjUnitary U (fun n ↦ d₁ n + d₂ n) := by
  simp only [conjUnitary, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]

private lemma conjUnitary_sub {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (d₁ d₂ : Fin N → ℂ) :
    conjUnitary U d₁ - conjUnitary U d₂ = conjUnitary U (fun n ↦ d₁ n - d₂ n) := by
  simp only [conjUnitary, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

private lemma conjUnitary_mul {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (d₁ d₂ : Fin N → ℂ) :
    conjUnitary U d₁ * conjUnitary U d₂ = conjUnitary U (fun n ↦ d₁ n * d₂ n) := by
  have hUU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.2
  calc
    conjUnitary U d₁ * conjUnitary U d₂
      = (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d₁ *
          ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)) *
          Matrix.diagonal d₂ * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
        simp only [conjUnitary, Matrix.mul_assoc]
    _ = conjUnitary U (fun n ↦ d₁ n * d₂ n) := by
        rw [hUU, Matrix.mul_one, Matrix.mul_assoc _ (Matrix.diagonal d₁),
          Matrix.diagonal_mul_diagonal]
        rfl

private lemma conjUnitary_inv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    {d : Fin N → ℂ} (hd : ∀ n, d n ≠ 0) :
    (conjUnitary U d)⁻¹ = conjUnitary U (fun n ↦ (d n)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [conjUnitary_mul]
  convert conjUnitary_one U with n
  exact mul_inv_cancel₀ (hd n)

private lemma conjUnitary_trace {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (d : Fin N → ℂ) :
    (conjUnitary U d).trace = ∑ n : Fin N, d n := by
  have hUU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [conjUnitary, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma posSemidef_conjUnitary_ofReal {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    {d : Fin N → ℝ} (hd : ∀ n, 0 ≤ d n) :
    (conjUnitary U (fun n ↦ ((d n : ℝ) : ℂ))).PosSemidef := by
  let B : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun n ↦ ((Real.sqrt (d n) : ℝ) : ℂ)) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
  have hBB : Bᴴ * B = conjUnitary U (fun n ↦ ((d n : ℝ) : ℂ)) := by
    simp only [B, conjUnitary, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (U : Matrix (Fin N) (Fin N) ℂ),
      Matrix.diagonal_mul_diagonal]
    refine congrArg (fun D ↦ (U : Matrix (Fin N) (Fin N) ℂ) * D * _)
      (congrArg Matrix.diagonal (funext fun n ↦ ?_))
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (hd n)]
  rw [← hBB]; exact Matrix.posSemidef_conjTranspose_mul_self B

private noncomputable def gramUnitary {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  (Matrix.posSemidef_conjTranspose_mul_self F).1.eigenvectorUnitary

private noncomputable def gramEigenvalues {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    Fin N → ℝ :=
  (Matrix.posSemidef_conjTranspose_mul_self F).1.eigenvalues

private lemma gramEigenvalues_nonneg {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) (n : Fin N) :
    0 ≤ gramEigenvalues F n :=
  (Matrix.posSemidef_conjTranspose_mul_self F).eigenvalues_nonneg n

private lemma gram_eq_conjUnitary {S N : ℕ} (F : Matrix (Fin S) (Fin N) ℂ) :
    Fᴴ * F = conjUnitary (gramUnitary F) (fun n ↦ ((gramEigenvalues F n : ℝ) : ℂ)) := by
  simpa only [conjUnitary, gramUnitary, gramEigenvalues, Unitary.conjStarAlgAut_apply,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal] using
    (Matrix.posSemidef_conjTranspose_mul_self F).1.spectral_theorem

private lemma conjUnitary_conjTranspose {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (d : Fin N → ℂ) :
    (conjUnitary U d)ᴴ = conjUnitary U (star d) := by
  simp only [conjUnitary, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose]
  rw [← Matrix.mul_assoc]

private lemma mmsePilotDenomMatrix_eq_conjUnitary {S N : ℕ}
    (tau rhoU sigmaSq pilotBetaSum : ℝ) (F : Matrix (Fin S) (Fin N) ℂ) :
    mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F =
      conjUnitary (gramUnitary F)
        (fun n ↦ ((tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq : ℝ) : ℂ)) := by
  rw [mmsePilotDenomMatrix_def, gram_eq_conjUnitary F, ← conjUnitary_one (gramUnitary F),
    conjUnitary_smul, conjUnitary_smul, conjUnitary_add]
  exact congrArg (conjUnitary (gramUnitary F)) (funext fun n ↦ by push_cast; ring)

private lemma mmseFilterMatrix_eq_conjUnitary {S N : ℕ}
    {tau rhoU sigmaSq : ℝ} (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq)
    (barBeta : ℝ) {pilotBetaSum : ℝ} (hpilot : 0 ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F =
      conjUnitary (gramUnitary F) fun n ↦
        (((Real.sqrt (tau * rhoU) * barBeta * gramEigenvalues F n) /
            (tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq) : ℝ) : ℂ) := by
  have hpos (n : Fin N) : 0 < tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq := by
    have := gramEigenvalues_nonneg F n; positivity
  rw [mmseFilterMatrix_def, mmsePilotDenomMatrix_eq_conjUnitary,
    conjUnitary_inv (gramUnitary F) (fun n ↦ Complex.ofReal_ne_zero.2 (hpos n).ne'),
    gram_eq_conjUnitary F, conjUnitary_smul, conjUnitary_mul]
  refine congrArg (conjUnitary (gramUnitary F)) (funext fun n ↦ ?_)
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv]

private lemma mmseEstCovMatrix_eq_conjUnitary {S N : ℕ}
    {tau rhoU sigmaSq barBeta pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq) (hpilot : 0 ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F =
      conjUnitary (gramUnitary F) fun n ↦
        (((tau * rhoU * barBeta ^ 2 * gramEigenvalues F n ^ 2) /
            (tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq) : ℝ) : ℂ) := by
  rw [mmseEstCovMatrix_def, mmseFilterMatrix_eq_conjUnitary htau hrho hsigma barBeta hpilot F,
    gram_eq_conjUnitary F, conjUnitary_smul, conjUnitary_mul]
  refine congrArg (conjUnitary (gramUnitary F)) (funext fun n ↦ ?_)
  simp only [← Complex.ofReal_mul]; congr 1
  have hsq : Real.sqrt (tau * rhoU) * Real.sqrt (tau * rhoU) = tau * rhoU :=
    Real.mul_self_sqrt (mul_nonneg htau hrho)
  calc
    Real.sqrt (tau * rhoU) * barBeta * gramEigenvalues F n *
        (Real.sqrt (tau * rhoU) * barBeta * gramEigenvalues F n /
          (tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq))
      = (Real.sqrt (tau * rhoU) * Real.sqrt (tau * rhoU)) * barBeta ^ 2 *
          gramEigenvalues F n ^ 2 /
          (tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq) := by ring
    _ = tau * rhoU * barBeta ^ 2 * gramEigenvalues F n ^ 2 /
          (tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq) := by rw [hsq]

/-- For `0 ≤ tau`, `0 ≤ rhoU`, `0 ≤ pilotBetaSum`, and `0 < sigmaSq`, the uplink pilot observation
covariance matrix `mmsePilotDenomMatrix` is Hermitian positive definite. -/
theorem posDef_mmsePilotDenomMatrix {S N : ℕ} {tau rhoU sigmaSq pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hpilot : 0 ≤ pilotBetaSum) (hsigma : 0 < sigmaSq)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    (mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F).PosDef := by
  rw [mmsePilotDenomMatrix_def]
  have h1 : (((tau * rhoU * pilotBetaSum : ℝ) : ℂ) • (Fᴴ * F)).PosSemidef :=
    posSemidef_smul_conjTranspose_mul_self (by positivity) F
  have h2 : (((sigmaSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef := by
    have hdiag : (((sigmaSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        Matrix.diagonal fun _ ↦ ((sigmaSq : ℝ) : ℂ) := by
      rw [← Matrix.diagonal_one]; ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ (RCLike.ofReal_pos (K := ℂ)).2 hsigma
  exact h2.posSemidef_add h1

/-- Under `0 ≤ tau`, `0 ≤ rhoU`, `0 ≤ pilotBetaSum`, and `0 < sigmaSq`, `mmsePilotDenomMatrix`
is a matrix unit, so its nonsingular inverse is a genuine two-sided inverse. -/
theorem isUnit_mmsePilotDenomMatrix {S N : ℕ} {tau rhoU sigmaSq pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hpilot : 0 ≤ pilotBetaSum) (hsigma : 0 < sigmaSq)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    IsUnit (mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F) :=
  (posDef_mmsePilotDenomMatrix htau hrho hpilot hsigma F).isUnit

/-- The linear MMSE filter matrix `mmseFilterMatrix` is Hermitian whenever `0 ≤ tau`, `0 ≤ rhoU`,
`0 < sigmaSq`, and `0 ≤ pilotBetaSum`. -/
theorem mmseFilterMatrix_isHermitian {S N : ℕ} {tau rhoU sigmaSq barBeta pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq) (hpilot : 0 ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    (mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).IsHermitian := by
  rw [Matrix.IsHermitian, mmseFilterMatrix_eq_conjUnitary htau hrho hsigma barBeta hpilot F,
    conjUnitary_conjTranspose]
  exact congrArg (conjUnitary (gramUnitary F)) (funext fun n ↦ by simp)

/-- Quadratic covariance propagation through the linear MMSE filter: `A * C_yy * Aᴴ` equals
`mmseEstCovMatrix`. -/
theorem mmseFilterMatrix_mul_denom_mul_conjTranspose {S N : ℕ}
    {tau rhoU sigmaSq barBeta pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq) (hpilot : 0 ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F *
        mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F *
        (mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F)ᴴ =
      mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F := by
  have hpos (n : Fin N) : 0 < tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq := by
    have := gramEigenvalues_nonneg F n; positivity
  rw [(mmseFilterMatrix_isHermitian htau hrho hsigma hpilot F).eq,
    mmseFilterMatrix_eq_conjUnitary htau hrho hsigma barBeta hpilot F,
    mmsePilotDenomMatrix_eq_conjUnitary,
    mmseEstCovMatrix_eq_conjUnitary htau hrho hsigma hpilot F,
    conjUnitary_mul, conjUnitary_mul]
  refine congrArg (conjUnitary (gramUnitary F)) (funext fun n ↦ ?_)
  simp only [← Complex.ofReal_mul]; congr 1
  have hne := (hpos n).ne'
  field_simp [hne]
  rw [Real.sq_sqrt (mul_nonneg htau hrho)]

/-- Pushing zero-mean pilot innovation `yTilde ~ CN(0, mmsePilotDenomMatrix ...)` forward through
the linear MMSE estimator `yTilde ↦ A *ᵥ yTilde + losChannelMean` yields
`properComplexGaussianMeasure (losChannelMean ...) (mmseEstCovMatrix ...)`. -/
theorem map_mmseEstimate_properComplexGaussianMeasure {S N : ℕ}
    {tau rhoU sigmaSq barBeta pilotBetaSum kappa : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq) (hpilot : 0 ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ)
        (mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F)).map
      (fun yTilde ↦ mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F *ᵥ yTilde +
        losChannelMean barBeta kappa F zBar) =
      properComplexGaussianMeasure (losChannelMean barBeta kappa F zBar)
        (mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F) := by
  simpa only [Matrix.mulVec_zero, zero_add,
    mmseFilterMatrix_mul_denom_mul_conjTranspose htau hrho hsigma hpilot F] using
    map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ)
      (posDef_mmsePilotDenomMatrix htau hrho hpilot hsigma F).posSemidef
      (mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F)
      (losChannelMean barBeta kappa F zBar)

/-- The uplink MMSE channel-estimate covariance matrix `mmseEstCovMatrix` is Hermitian positive
semidefinite whenever `0 ≤ tau`, `0 ≤ rhoU`, `0 < sigmaSq`, and `0 ≤ pilotBetaSum`. -/
theorem posSemidef_mmseEstCovMatrix {S N : ℕ} {tau rhoU sigmaSq barBeta pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq) (hpilot : 0 ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    (mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).PosSemidef := by
  rw [mmseEstCovMatrix_eq_conjUnitary htau hrho hsigma hpilot F]
  refine posSemidef_conjUnitary_ofReal _ fun n ↦ ?_
  have := gramEigenvalues_nonneg F n; positivity

/-- Whenever `0 ≤ barBeta ≤ pilotBetaSum`, the MMSE estimation-error covariance matrix
`mmseErrorCovMatrix` is Hermitian positive semidefinite. -/
theorem posSemidef_mmseErrorCovMatrix {S N : ℕ} {tau rhoU sigmaSq barBeta pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq)
    (hBeta : 0 ≤ barBeta) (hle : barBeta ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    (mmseErrorCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).PosSemidef := by
  have hpilot : 0 ≤ pilotBetaSum := hBeta.trans hle
  rw [mmseErrorCovMatrix_def, mmseEstCovMatrix_eq_conjUnitary htau hrho hsigma hpilot F,
    gram_eq_conjUnitary F, conjUnitary_smul, conjUnitary_sub]
  have hsub : (fun n : Fin N ↦ ((barBeta : ℝ) : ℂ) * ((gramEigenvalues F n : ℝ) : ℂ) -
        (((tau * rhoU * barBeta ^ 2 * gramEigenvalues F n ^ 2) /
          (tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq) : ℝ) : ℂ)) =
      fun n ↦ (((barBeta * gramEigenvalues F n *
        (tau * rhoU * (pilotBetaSum - barBeta) * gramEigenvalues F n + sigmaSq)) /
          (tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq) : ℝ) : ℂ) := by
    ext n
    have hev := gramEigenvalues_nonneg F n
    have hden : 0 < tau * rhoU * pilotBetaSum * gramEigenvalues F n + sigmaSq := by positivity
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub]; congr 1
    field_simp [hden.ne']; ring
  rw [hsub]
  refine posSemidef_conjUnitary_ofReal _ fun n ↦ ?_
  have := gramEigenvalues_nonneg F n; have := sub_nonneg.2 hle; positivity

/-- Pilot-sharing collinearity of MMSE filters: for co-pilot users sharing `pilotBetaSum` with
`barBeta ≠ 0`, `mmseFilterMatrix` scales by `barBeta' / barBeta`. -/
theorem mmseFilterMatrix_pilotSharing_scale {S N : ℕ}
    (tau rhoU sigmaSq : ℝ) {barBeta : ℝ} (hbarBeta : barBeta ≠ 0)
    (barBeta' pilotBetaSum : ℝ) (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseFilterMatrix tau rhoU sigmaSq barBeta' pilotBetaSum F =
      ((barBeta' / barBeta : ℝ) : ℂ) •
        mmseFilterMatrix tau rhoU sigmaSq barBeta pilotBetaSum F := by
  simp only [mmseFilterMatrix_def, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul]
  congr 2; field_simp [hbarBeta]

/-- Exact second moment of the uplink MMSE channel estimate `gHat ~ CN(losChannelMean, Sigma)`:
`E[‖gHat‖²] = kappa * barBeta * losTraceGain F zBar + Sigma.trace.re`. -/
theorem integral_norm_sq_mmseEstimate {S N : ℕ} {tau rhoU sigmaSq barBeta pilotBetaSum kappa : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq)
    (hBeta : 0 ≤ barBeta) (hpilot : 0 ≤ pilotBetaSum) (hKappa : 0 ≤ kappa)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) :
    ∫ gHat, (∑ n : Fin N, ‖gHat n‖ ^ 2)
        ∂properComplexGaussianMeasure (losChannelMean barBeta kappa F zBar)
          (mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F) =
      kappa * barBeta * losTraceGain F zBar +
        (mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).trace.re := by
  rw [integral_sum_norm_sq_properComplexGaussianMeasure _
      (posSemidef_mmseEstCovMatrix htau hrho hsigma hpilot F),
    sum_norm_sq_losChannelMean hBeta hKappa]

/-- Universal Jensen / Cauchy-Schwarz lower bound for all SIM cascade matrices `F`: the scalar
closed-form expression `mmseGamma` never exceeds `(mmseEstCovMatrix ...).trace.re`. -/
theorem mmseGamma_le_trace_mmseEstCovMatrix {S N : ℕ}
    {tau rhoU sigmaSq barBeta pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq) (hpilot : 0 ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    mmseGamma tau rhoU sigmaSq barBeta pilotBetaSum F ≤
      (mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).trace.re := by
  let ev := gramEigenvalues F
  have htr_est : (mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).trace.re =
      ∑ n : Fin N, (tau * rhoU * barBeta ^ 2 * ev n ^ 2) /
        (tau * rhoU * pilotBetaSum * ev n + sigmaSq) := by
    rw [mmseEstCovMatrix_eq_conjUnitary htau hrho hsigma hpilot F, conjUnitary_trace,
      Complex.re_sum]
    simp only [Complex.ofReal_re, ev]
  have htr_sim : simTraceGain F = ∑ n : Fin N, ev n := by
    rw [simTraceGain_eq_trace_conjTranspose_mul_self, gram_eq_conjUnitary F, conjUnitary_trace,
      Complex.re_sum]
    simp only [Complex.ofReal_re, ev]
  rw [mmseGamma_apply, htr_est, htr_sim]
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    let den (n : Fin N) : ℝ := tau * rhoU * pilotBetaSum * ev n + sigmaSq
    have hden_pos (n : Fin N) : 0 < den n := by
      have := gramEigenvalues_nonneg F n; dsimp only [den, ev]; positivity
    have hsum_den : ∑ n : Fin N, den n =
        tau * rhoU * pilotBetaSum * (∑ n : Fin N, ev n) + (N : ℝ) * sigmaSq := by
      simp only [den, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_den_pos : 0 < ∑ n : Fin N, den n := by
      rw [hsum_den]
      have : 0 ≤ ∑ n : Fin N, ev n := Finset.sum_nonneg fun n _ ↦ gramEigenvalues_nonneg F n
      positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun n : Fin N ↦ ev n / Real.sqrt (den n)) (fun n : Fin N ↦ Real.sqrt (den n))
    have hlhs : (∑ n : Fin N, ev n / Real.sqrt (den n) * Real.sqrt (den n)) =
        ∑ n : Fin N, ev n :=
      Finset.sum_congr rfl fun n _ ↦ div_mul_cancel₀ _ (Real.sqrt_pos.2 (hden_pos n)).ne'
    have hrhs1 : (∑ n : Fin N, (ev n / Real.sqrt (den n)) ^ 2) =
        ∑ n : Fin N, ev n ^ 2 / den n :=
      Finset.sum_congr rfl fun n _ ↦ by rw [div_pow, Real.sq_sqrt (hden_pos n).le]
    have hrhs2 : (∑ n : Fin N, Real.sqrt (den n) ^ 2) = ∑ n : Fin N, den n :=
      Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (hden_pos n).le
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hdiv : (∑ n : Fin N, ev n) ^ 2 / (∑ n : Fin N, den n) ≤
        ∑ n : Fin N, ev n ^ 2 / den n := (div_le_iff₀ hsum_den_pos).2 hcs
    rw [← hsum_den]
    calc
      tau * rhoU * barBeta ^ 2 * (∑ n : Fin N, ev n) ^ 2 / ∑ n : Fin N, den n
        = (tau * rhoU * barBeta ^ 2) * ((∑ n : Fin N, ev n) ^ 2 / ∑ n : Fin N, den n) := by
          ring
      _ ≤ (tau * rhoU * barBeta ^ 2) * ∑ n : Fin N, ev n ^ 2 / den n :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = ∑ n : Fin N, tau * rhoU * barBeta ^ 2 * ev n ^ 2 / den n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Exact estimation-error trace upper bound: `(mmseErrorCovMatrix ...).trace.re` never exceeds
`closedFormErrorVar` across all SIM cascade matrices `F`. -/
theorem trace_mmseErrorCovMatrix_le_closedFormErrorVar {S N : ℕ}
    {tau rhoU sigmaSq barBeta pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq) (hpilot : 0 ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    (mmseErrorCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).trace.re ≤
      closedFormErrorVar tau rhoU sigmaSq barBeta pilotBetaSum F := by
  rw [mmseErrorCovMatrix_def, closedFormErrorVar_apply, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
    ← simTraceGain_eq_trace_conjTranspose_mul_self]
  linarith [mmseGamma_le_trace_mmseEstCovMatrix (barBeta := barBeta) htau hrho hsigma hpilot F]

private lemma star_single_one_dotProduct_mulVec_single_one {K : ℕ}
    (M : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) :
    star (Pi.single k (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single k (1 : ℂ)) = M k k := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    Pi.single_eq_same, star_one, one_mul,
    Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    Pi.single_eq_same, mul_one]

/-- When `0 ≤ barBeta ≤ pilotBetaSum`, `closedFormErrorVar` is nonnegative for all `F`. -/
theorem closedFormErrorVar_nonneg {S N : ℕ}
    {tau rhoU sigmaSq barBeta pilotBetaSum : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq)
    (hBeta : 0 ≤ barBeta) (hle : barBeta ≤ pilotBetaSum)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    0 ≤ closedFormErrorVar tau rhoU sigmaSq barBeta pilotBetaSum F := by
  have herr_psd := posSemidef_mmseErrorCovMatrix htau hrho hsigma hBeta hle F
  have htr_nn : 0 ≤ (mmseErrorCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun n _ ↦ ?_
    have h := herr_psd.dotProduct_mulVec_nonneg (Pi.single n 1)
    rw [star_single_one_dotProduct_mulVec_single_one] at h
    exact (RCLike.nonneg_iff.1 h).1
  exact htr_nn.trans
    (trace_mmseErrorCovMatrix_le_closedFormErrorVar htau hrho hsigma (hBeta.trans hle) F)

/-- In the isotropic / column-orthogonal SIM regime `Fᴴ * F = c₀ • 1` (`0 ≤ c₀`, `0 < N`), the
scalar closed-form `mmseGamma` and `closedFormErrorVar` match the exact estimation and error
covariance traces with equality. -/
theorem trace_mmseEstCovMatrix_eq_mmseGamma_of_isotropic {S N : ℕ} (hN : 0 < N)
    {tau rhoU sigmaSq barBeta pilotBetaSum c₀ : ℝ}
    (htau : 0 ≤ tau) (hrho : 0 ≤ rhoU) (hsigma : 0 < sigmaSq)
    (hpilot : 0 ≤ pilotBetaSum) (hc₀ : 0 ≤ c₀)
    {F : Matrix (Fin S) (Fin N) ℂ} (hiso : Fᴴ * F = ((c₀ : ℝ) : ℂ) • 1) :
    (mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).trace.re =
        mmseGamma tau rhoU sigmaSq barBeta pilotBetaSum F ∧
      (mmseErrorCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).trace.re =
        closedFormErrorVar tau rhoU sigmaSq barBeta pilotBetaSum F := by
  let d : ℝ := tau * rhoU * pilotBetaSum * c₀ + sigmaSq
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hsim : simTraceGain F = (N : ℝ) * c₀ := by
    rw [simTraceGain_eq_trace_conjTranspose_mul_self, hiso, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  have hden : mmsePilotDenomMatrix tau rhoU sigmaSq pilotBetaSum F = ((d : ℝ) : ℂ) • 1 := by
    rw [mmsePilotDenomMatrix_def, hiso, smul_smul, ← add_smul]; congr 1; simp [d]
  have hden_inv : (((d : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ = (((d⁻¹ : ℝ) : ℂ) • 1) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hd_pos.ne'), one_smul]
  have hest : (mmseEstCovMatrix tau rhoU sigmaSq barBeta pilotBetaSum F).trace.re =
      mmseGamma tau rhoU sigmaSq barBeta pilotBetaSum F := by
    rw [mmseEstCovMatrix_def, mmseFilterMatrix_def, hden, hden_inv, hiso]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re, mmseGamma_apply, hsim]
    have hN_den : tau * rhoU * pilotBetaSum * ((N : ℝ) * c₀) + (N : ℝ) * sigmaSq =
        (N : ℝ) * d := by dsimp only [d]; ring
    rw [hN_den]; field_simp [hd_pos.ne', hN_ne]
    rw [Real.sq_sqrt (mul_nonneg htau hrho)]
  refine ⟨hest, ?_⟩
  rw [mmseErrorCovMatrix_def, closedFormErrorVar_apply, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
    ← simTraceGain_eq_trace_conjTranspose_mul_self, hest]

/-- On `S = 2, N = 2` with passive anisotropic SIM cascade matrix `F = diag(1/2, 0)` (`‖F‖ < 1`)
and unit parameters `tau = rhoU = sigmaSq = barBeta = pilotBetaSum = 1`, the exact trace
`(mmseEstCovMatrix ...).trace.re = 1/20` strictly exceeds `mmseGamma ... = 1/36`. -/
theorem counterexample_mmseEstCovMatrix_trace_ne_mmseGamma :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ,
      ‖F‖ < 1 ∧
        mmseGamma 1 1 1 1 1 F < (mmseEstCovMatrix 1 1 1 1 1 F).trace.re ∧
        mmseGamma 1 1 1 1 1 F ≠ (mmseEstCovMatrix 1 1 1 1 1 F).trace.re := by
  let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), 0]
  refine ⟨F, ?_, ?_⟩
  · rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
      (fun i ↦ by fin_cases i <;> norm_num) |>.trans_lt (by norm_num)
  · have hFF : Fᴴ * F = Matrix.diagonal ![(1 / 4 : ℂ), 0] := by
      dsimp only [F]; rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]; norm_num
    have hsim : simTraceGain F = 1 / 4 := by
      rw [simTraceGain_eq_trace_conjTranspose_mul_self, hFF, Matrix.trace_diagonal,
        Fin.sum_univ_two]
      norm_num
    have hgam : mmseGamma 1 1 1 1 1 F = 1 / 36 := by rw [mmseGamma_apply, hsim]; norm_num
    have hden_inv : (mmsePilotDenomMatrix 1 1 1 1 F)⁻¹ =
        Matrix.diagonal ![(4 / 5 : ℂ), 1] := by
      apply Matrix.inv_eq_right_inv; rw [mmsePilotDenomMatrix_def, hFF]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num [Complex.ext_iff]
    have hest : (mmseEstCovMatrix 1 1 1 1 1 F).trace.re = 1 / 20 := by
      rw [mmseEstCovMatrix_def, mmseFilterMatrix_def, hden_inv, hFF]
      simp only [mul_one, Real.sqrt_one, Complex.ofReal_one, one_smul,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
    rw [hgam, hest]; exact ⟨by norm_num, by norm_num⟩

/-! ### 4. Power Constraint, PPZF Precoders, and Deterministic Wishart Proxies -/

/-- Downlink average transmit power equivalence: for `0 < rhoD`,
`a_m * (rhoD * ∑ ki, etaI ki) + (1 - a_m) * (rhoD * ∑ ke, etaE ke) ≤ rhoD` holds if and only if
`a_m * ∑ ki, etaI ki + (1 - a_m) * ∑ ke, etaE ke ≤ 1`. -/
theorem downlink_power_budget_iff {K_I K_E : ℕ} {rhoD : ℝ} (hrho : 0 < rhoD)
    (a_m : ℝ) (etaI : Fin K_I → ℝ) (etaE : Fin K_E → ℝ) :
    a_m * (rhoD * ∑ ki : Fin K_I, etaI ki) +
        (1 - a_m) * (rhoD * ∑ ke : Fin K_E, etaE ke) ≤ rhoD ↔
      a_m * (∑ ki : Fin K_I, etaI ki) + (1 - a_m) * (∑ ke : Fin K_E, etaE ke) ≤ 1 := by
  have hlhs : a_m * (rhoD * ∑ ki : Fin K_I, etaI ki) +
      (1 - a_m) * (rhoD * ∑ ke : Fin K_E, etaE ke) =
      rhoD * (a_m * (∑ ki : Fin K_I, etaI ki) + (1 - a_m) * (∑ ke : Fin K_E, etaE ke)) := by
    ring
  rw [hlhs, mul_le_iff_le_one_right hrho]

/-- The IR orthogonal-complement matrix `irNullProjection GhatI` is always Hermitian. -/
theorem irNullProjection_isHermitian {N K_I : ℕ} (GhatI : Matrix (Fin N) (Fin K_I) ℂ) :
    (irNullProjection GhatI).IsHermitian := by
  rw [irNullProjection_def]
  have hinv : (GhatIᴴ * GhatI)⁻¹.IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self GhatI).isHermitian.inv
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hinv.eq, Matrix.mul_assoc]

/-- Whenever `GhatIᴴ * GhatI` is invertible, `irNullProjection GhatI` is idempotent. -/
theorem irNullProjection_idem {N K_I : ℕ} {GhatI : Matrix (Fin N) (Fin K_I) ℂ}
    (hUnit : IsUnit (GhatIᴴ * GhatI)) :
    irNullProjection GhatI * irNullProjection GhatI = irNullProjection GhatI := by
  have hmul : (GhatIᴴ * GhatI) * (GhatIᴴ * GhatI)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hUnit)
  let P : Matrix (Fin N) (Fin N) ℂ := GhatI * (GhatIᴴ * GhatI)⁻¹ * GhatIᴴ
  have hPP : P * P = P := by
    calc
      P * P = GhatI * (GhatIᴴ * GhatI)⁻¹ * ((GhatIᴴ * GhatI) * (GhatIᴴ * GhatI)⁻¹) * GhatIᴴ := by
        simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hmul, Matrix.mul_one]
  rw [irNullProjection_def]; change (1 - P) * (1 - P) = 1 - P
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]

/-- Whenever `GhatIᴴ * GhatI` is invertible, `GhatIᴴ * irNullProjection GhatI = 0`. -/
theorem conjTranspose_mul_irNullProjection {N K_I : ℕ} {GhatI : Matrix (Fin N) (Fin K_I) ℂ}
    (hUnit : IsUnit (GhatIᴴ * GhatI)) :
    GhatIᴴ * irNullProjection GhatI = 0 := by
  have hmul : (GhatIᴴ * GhatI) * (GhatIᴴ * GhatI)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hUnit)
  rw [irNullProjection_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hmul, Matrix.one_mul, sub_self]

/-- Whenever `GhatIᴴ * GhatI` is invertible, every PMRT precoder vector lies in the null space of
all estimated IR channels: `star (GhatI · ki) ⬝ᵥ pmrtPrecoder alphaPMRT GhatI GhatE ke = 0`. -/
theorem conjTranspose_mulVec_pmrtPrecoder {N K_I K_E : ℕ} (alphaPMRT : ℝ)
    {GhatI : Matrix (Fin N) (Fin K_I) ℂ} (hUnit : IsUnit (GhatIᴴ * GhatI))
    (GhatE : Matrix (Fin N) (Fin K_E) ℂ) (ki : Fin K_I) (ke : Fin K_E) :
    star (fun n ↦ GhatI n ki) ⬝ᵥ pmrtPrecoder alphaPMRT GhatI GhatE ke = 0 := by
  have hcol : star (fun n ↦ GhatI n ki) ⬝ᵥ pmrtPrecoder alphaPMRT GhatI GhatE ke =
      (GhatIᴴ *ᵥ pmrtPrecoder alphaPMRT GhatI GhatE ke) ki := by simp [Matrix.mulVec, dotProduct]
  rw [hcol, pmrtPrecoder_def, pmrtRawPrecoder_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, conjTranspose_mul_irNullProjection hUnit, Matrix.zero_mul,
    Matrix.zero_mulVec, smul_zero, Pi.zero_apply]

/-- Whenever `GhatIᴴ * GhatI` is invertible, `(irNullProjection GhatI).trace = N - K_I`. -/
theorem trace_irNullProjection {N K_I : ℕ} {GhatI : Matrix (Fin N) (Fin K_I) ℂ}
    (hUnit : IsUnit (GhatIᴴ * GhatI)) :
    (irNullProjection GhatI).trace = (N : ℂ) - (K_I : ℂ) := by
  have hmul : (GhatIᴴ * GhatI) * (GhatIᴴ * GhatI)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hUnit)
  rw [irNullProjection_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_mul_comm (GhatI * (GhatIᴴ * GhatI)⁻¹) GhatIᴴ, ← Matrix.mul_assoc, hmul,
    Matrix.trace_one, Fintype.card_fin]

/-- For `N = 2, K_I = 1`, any full-column-rank `GhatI` satisfies `irNullProjection GhatI ≠ 1`
with trace `1 ≠ 2`, and hence `∫ G, irNullProjection G ∂μ ≠ 1` for every probability measure `μ`
supported on full-column-rank matrices (exhibited explicitly on `G₀ = [1; 0]`). -/
theorem counterexample_irNullProjection_ne_one :
    (∃ G₀ : Matrix (Fin 2) (Fin 1) ℂ,
      IsUnit (G₀ᴴ * G₀) ∧ irNullProjection G₀ ≠ 1 ∧
        (irNullProjection G₀).trace ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ).trace) ∧
    (∀ μ : Measure (Matrix (Fin 2) (Fin 1) ℂ), IsProbabilityMeasure μ →
      Integrable irNullProjection μ → (∀ᵐ G ∂μ, IsUnit (Gᴴ * G)) →
      ∫ G, irNullProjection G ∂μ ≠ 1) := by
  constructor
  · let G₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    have hgram : G₀ᴴ * G₀ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [G₀, Matrix.mul_apply]
    have hunit : IsUnit (G₀ᴴ * G₀) := by rw [hgram]; exact isUnit_one
    have htr : (irNullProjection G₀).trace ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ).trace := by
      rw [trace_irNullProjection hunit, Matrix.trace_one, Fintype.card_fin]; norm_num
    exact ⟨G₀, hunit, fun heq ↦ htr (congrArg Matrix.trace heq), htr⟩
  · intro μ _ hint hae heq
    let trCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
      (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
    have hcomm : (∫ G, (irNullProjection G).trace ∂μ) = (∫ G, irNullProjection G ∂μ).trace :=
      trCLM.integral_comp_comm hint
    have htr_val : (∫ G, (irNullProjection G).trace ∂μ) = 1 := by
      have hae_tr : (fun G ↦ (irNullProjection G).trace) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
        filter_upwards [hae] with G hG
        rw [trace_irNullProjection hG]; norm_num
      rw [integral_congr_ae hae_tr, integral_const, probReal_univ, one_smul]
    rw [heq, htr_val, Matrix.trace_one, Fintype.card_fin] at hcomm
    norm_num at hcomm

/-- Asymptotic massive-MIMO trace normalization: for fixed `K_I`, the normalized projection trace
`((N : ℝ) - (K_I : ℝ)) / (N : ℝ)` converges to `1` as `N → ∞`. -/
theorem tendsto_normalized_trace_irNullProjection (K_I : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) - (K_I : ℝ)) / (N : ℝ)) Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - (K_I : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp [hN']

/-- Whenever `GhatIᴴ * GhatI` is invertible, the squared Euclidean norm of
`zfRawPrecoder GhatI ki` equals the `ki`-th diagonal entry of `(GhatIᴴ * GhatI)⁻¹`. -/
theorem norm_sq_zfRawPrecoder {N K_I : ℕ} {GhatI : Matrix (Fin N) (Fin K_I) ℂ}
    (hUnit : IsUnit (GhatIᴴ * GhatI)) (ki : Fin K_I) :
    ∑ n : Fin N, ‖zfRawPrecoder GhatI ki n‖ ^ 2 = ((GhatIᴴ * GhatI)⁻¹ ki ki).re := by
  have hmul : (GhatIᴴ * GhatI) * (GhatIᴴ * GhatI)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hUnit)
  have hherm : (GhatIᴴ * GhatI)⁻¹.IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self GhatI).isHermitian.inv
  let v := zfRawPrecoder GhatI ki
  have hdot : star v ⬝ᵥ v = ((∑ n : Fin N, ‖v n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have heval : star v ⬝ᵥ v = (GhatIᴴ * GhatI)⁻¹ ki ki := by
    dsimp only [v]
    rw [zfRawPrecoder_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.conjTranspose_mul, hherm.eq, Matrix.mulVec_mulVec]
    have hassoc : (GhatIᴴ * GhatI)⁻¹ * GhatIᴴ * (GhatI * (GhatIᴴ * GhatI)⁻¹) =
        (GhatIᴴ * GhatI)⁻¹ * ((GhatIᴴ * GhatI) * (GhatIᴴ * GhatI)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hmul, Matrix.mul_one, star_single_one_dotProduct_mulVec_single_one]
  simpa only [Complex.ofReal_re, v] using congrArg Complex.re (hdot.symm.trans heval)

/-- Whenever `GhatIᴴ * GhatI` is invertible, the squared Euclidean norm of
`pmrtRawPrecoder GhatI GhatE ke` equals `((GhatEᴴ * irNullProjection GhatI * GhatE) ke ke).re`. -/
theorem norm_sq_pmrtRawPrecoder {N K_I K_E : ℕ} {GhatI : Matrix (Fin N) (Fin K_I) ℂ}
    (hUnit : IsUnit (GhatIᴴ * GhatI)) (GhatE : Matrix (Fin N) (Fin K_E) ℂ) (ke : Fin K_E) :
    ∑ n : Fin N, ‖pmrtRawPrecoder GhatI GhatE ke n‖ ^ 2 =
      ((GhatEᴴ * irNullProjection GhatI * GhatE) ke ke).re := by
  let w := pmrtRawPrecoder GhatI GhatE ke
  have hdot : star w ⬝ᵥ w = ((∑ n : Fin N, ‖w n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have heval : star w ⬝ᵥ w = (GhatEᴴ * irNullProjection GhatI * GhatE) ke ke := by
    dsimp only [w]
    rw [pmrtRawPrecoder_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.conjTranspose_mul, (irNullProjection_isHermitian GhatI).eq, Matrix.mulVec_mulVec]
    have hassoc : GhatEᴴ * irNullProjection GhatI * (irNullProjection GhatI * GhatE) =
        GhatEᴴ * (irNullProjection GhatI * irNullProjection GhatI) * GhatE := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, irNullProjection_idem hUnit, star_single_one_dotProduct_mulVec_single_one]
  simpa only [Complex.ofReal_re, w] using congrArg Complex.re (hdot.symm.trans heval)

/-- Zero-forcing biorthogonality: whenever `GhatIᴴ * GhatI` is invertible,
`star (GhatI · ki') ⬝ᵥ zfPrecoder alphaZF GhatI ki` equals `alphaZF` if `ki' = ki` and `0`
otherwise. -/
theorem conjTranspose_mulVec_zfPrecoder {N K_I : ℕ} (alphaZF : ℝ)
    {GhatI : Matrix (Fin N) (Fin K_I) ℂ} (hUnit : IsUnit (GhatIᴴ * GhatI))
    (ki' ki : Fin K_I) :
    star (fun n ↦ GhatI n ki') ⬝ᵥ zfPrecoder alphaZF GhatI ki =
      if ki' = ki then (alphaZF : ℂ) else 0 := by
  have hmul : (GhatIᴴ * GhatI) * (GhatIᴴ * GhatI)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hUnit)
  have hcol : star (fun n ↦ GhatI n ki') ⬝ᵥ zfPrecoder alphaZF GhatI ki =
      (GhatIᴴ *ᵥ zfPrecoder alphaZF GhatI ki) ki' := by simp [Matrix.mulVec, dotProduct]
  rw [hcol, zfPrecoder_def, zfRawPrecoder_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, hmul, Matrix.one_mulVec]
  by_cases h : ki' = ki <;> simp [h]

/-- For `G₀ = [2; 0]` on `N = 2, K_I = 1`, the raw ZF precoder has squared norm `1/4` and
normalization factor `α = (1/4)^(-1/2) = 2`; `zfPrecoder α G₀ 0` (`α • v`) achieves unit norm
`1`, whereas `(α⁻¹ : ℂ) • v` gives squared norm `1/16 ≠ 1`. -/
theorem counterexample_zfPrecoder_inv_norm :
    ∃ (G₀ : Matrix (Fin 2) (Fin 1) ℂ) (α : ℝ),
      IsUnit (G₀ᴴ * G₀) ∧
        α = (∑ n : Fin 2, ‖zfRawPrecoder G₀ 0 n‖ ^ 2) ^ (-(1 / 2 : ℝ)) ∧
        (∑ n : Fin 2, ‖zfPrecoder α G₀ 0 n‖ ^ 2) = 1 ∧
        (∑ n : Fin 2, ‖(((α⁻¹ : ℝ) : ℂ) • zfRawPrecoder G₀ 0) n‖ ^ 2) ≠ 1 := by
  let G₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
  have hgram : G₀ᴴ * G₀ = Matrix.diagonal ![(4 : ℂ)] := by
    ext i j; fin_cases i; fin_cases j
    simp only [G₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    norm_num [Complex.ext_iff]
  have hmul_one : (G₀ᴴ * G₀) * Matrix.diagonal ![(1 / 4 : ℂ)] = 1 := by
    rw [hgram, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i; fin_cases j; simp
  have hinv : (G₀ᴴ * G₀)⁻¹ = Matrix.diagonal ![(1 / 4 : ℂ)] :=
    Matrix.inv_eq_right_inv hmul_one
  have hunit : IsUnit (G₀ᴴ * G₀) := IsUnit.of_mul_eq_one _ hmul_one
  have hraw : ∑ n : Fin 2, ‖zfRawPrecoder G₀ 0 n‖ ^ 2 = 1 / 4 := by
    rw [norm_sq_zfRawPrecoder hunit, hinv]; norm_num
  refine ⟨G₀, 2, hunit, ?_, ?_, ?_⟩
  · rw [hraw, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · simp only [zfPrecoder_apply, norm_mul, mul_pow, ← Finset.mul_sum, hraw]; norm_num
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hraw]; norm_num

/-- Whenever `0 ≤ kappa` and `∀ k, 0 < barBeta k`, `proxyWishartMatrix kappa barBeta Zbar F` is
Hermitian positive definite. -/
theorem posDef_proxyWishartMatrix {S N K : ℕ} {kappa : ℝ} (hKappa : 0 ≤ kappa)
    {barBeta : Fin K → ℝ} (hBeta : ∀ k, 0 < barBeta k)
    (Zbar : Matrix (Fin S) (Fin K) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) :
    (proxyWishartMatrix kappa barBeta Zbar F).PosDef := by
  rw [proxyWishartMatrix_def]
  let Dsqrt : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun k ↦ ((Real.sqrt (barBeta k) : ℝ) : ℂ)
  let A : Matrix (Fin N) (Fin K) ℂ := Fᴴ * Zbar * Dsqrt
  have hDsqrt_herm : Dsqrtᴴ = Dsqrt := by
    simp only [Dsqrt, Matrix.diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext fun k ↦ by simp)
  have hAA : Aᴴ * A = Dsqrt * Zbarᴴ * F * Fᴴ * Zbar * Dsqrt := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDsqrt_herm,
      Matrix.mul_assoc]
  have hpsd : (((kappa : ℝ) : ℂ) • (Dsqrt * Zbarᴴ * F * Fᴴ * Zbar * Dsqrt)).PosSemidef := by
    rw [← hAA]; exact posSemidef_smul_conjTranspose_mul_self hKappa A
  have hD : (Matrix.diagonal fun k ↦ ((barBeta k : ℝ) : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun k ↦ (RCLike.ofReal_pos (K := ℂ)).2 (hBeta k)
  exact hD.posSemidef_add hpsd

private lemma posDef_diag_re_pos {K : ℕ} {M : Matrix (Fin K) (Fin K) ℂ}
    (hM : M.PosDef) (k : Fin K) : 0 < (M k k).re := by
  have h := hM.dotProduct_mulVec_pos (x := Pi.single k (1 : ℂ)) fun h0 ↦ by
    have h1 := congrFun h0 k; simp at h1
  rw [star_single_one_dotProduct_mulVec_single_one] at h
  exact (RCLike.pos_iff.1 h).1

/-- Whenever `0 ≤ kappa` and `∀ ki, 0 < barBetaI ki`, `alphaZFApprox` is strictly positive. -/
theorem alphaZFApprox_pos {S N K_I : ℕ} {kappa : ℝ} (hKappa : 0 ≤ kappa)
    {barBetaI : Fin K_I → ℝ} (hBeta : ∀ ki, 0 < barBetaI ki)
    (ZbarI : Matrix (Fin S) (Fin K_I) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) (ki : Fin K_I) :
    0 < alphaZFApprox kappa barBetaI ZbarI F ki := by
  rw [alphaZFApprox_apply]
  exact inv_pos.2 (Real.sqrt_pos.2
    (posDef_diag_re_pos (posDef_proxyWishartMatrix hKappa hBeta ZbarI F).inv ki))

/-- Whenever `0 ≤ kappa` and `∀ ke, 0 < barBetaE ke`, `alphaPMRTApprox` is strictly positive. -/
theorem alphaPMRTApprox_pos {S N K_E : ℕ} {kappa : ℝ} (hKappa : 0 ≤ kappa)
    {barBetaE : Fin K_E → ℝ} (hBeta : ∀ ke, 0 < barBetaE ke)
    (ZbarE : Matrix (Fin S) (Fin K_E) ℂ) (F : Matrix (Fin S) (Fin N) ℂ) (ke : Fin K_E) :
    0 < alphaPMRTApprox kappa barBetaE ZbarE F ke := by
  rw [alphaPMRTApprox_apply]
  exact inv_pos.2 (Real.sqrt_pos.2
    (posDef_diag_re_pos (posDef_proxyWishartMatrix hKappa hBeta ZbarE F) ke))

/-- For `0 ≤ barBeta k`, the `k`-th diagonal entry of `proxyWishartMatrix` equals
`kappa * barBeta k * losTraceGain F (Zbar · k) + barBeta k`. -/
theorem proxyWishartMatrix_diag_apply {S N K : ℕ} (kappa : ℝ) {barBeta : Fin K → ℝ}
    (Zbar : Matrix (Fin S) (Fin K) ℂ) (F : Matrix (Fin S) (Fin N) ℂ)
    {k : Fin K} (hBeta : 0 ≤ barBeta k) :
    (proxyWishartMatrix kappa barBeta Zbar F k k).re =
      kappa * barBeta k * losTraceGain F (fun s ↦ Zbar s k) + barBeta k := by
  rw [proxyWishartMatrix_apply, losTraceGain_eq_sum_norm_sq]
  let Dsqrt : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun j ↦ ((Real.sqrt (barBeta j) : ℝ) : ℂ)
  let A : Matrix (Fin N) (Fin K) ℂ := Fᴴ * Zbar * Dsqrt
  have hDsqrt_herm : Dsqrtᴴ = Dsqrt := by
    simp only [Dsqrt, Matrix.diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext fun j ↦ by simp)
  have hAA : Dsqrt * Zbarᴴ * F * Fᴴ * Zbar * Dsqrt = Aᴴ * A := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDsqrt_herm,
      Matrix.mul_assoc]
  have hAk (n : Fin N) : A n k =
      ((Fᴴ *ᵥ fun s ↦ Zbar s k) n) * ((Real.sqrt (barBeta k) : ℝ) : ℂ) := by
    dsimp only [A, Dsqrt]; rw [Matrix.mul_diagonal]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hdiag : ((Aᴴ * A) k k).re =
      barBeta k * ∑ n : Fin N, ‖(Fᴴ *ᵥ fun s ↦ Zbar s k) n‖ ^ 2 := by
    have hc : (Aᴴ * A) k k = ((∑ n : Fin N, ‖A n k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hc, Complex.ofReal_re]
    simp only [hAk, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt hBeta, mul_comm, ← Finset.mul_sum]
  change ((((kappa : ℝ) : ℂ) • (Dsqrt * Zbarᴴ * F * Fᴴ * Zbar * Dsqrt) +
    Matrix.diagonal fun j ↦ ((barBeta j : ℝ) : ℂ)) k k).re = _
  rw [hAA]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re, hdiag]
  ring

/-- For uncontaminated pilot training (`pilotBetaSum = barBeta ≥ 0`) with `0 < tau` and
`0 < rhoU`, as receiver noise `sigmaSq → 0⁺`,
`(mmseEstCovMatrix tau rhoU sigmaSq barBeta barBeta F).trace.re` converges to
`barBeta * simTraceGain F` (and hence to `barBeta` whenever `simTraceGain F = 1`). -/
theorem tendsto_trace_mmseEstCovMatrix_nhdsWithin_zero {S N : ℕ}
    {tau rhoU barBeta : ℝ} (htau : 0 < tau) (hrho : 0 < rhoU) (hBeta : 0 ≤ barBeta)
    (F : Matrix (Fin S) (Fin N) ℂ) :
    Filter.Tendsto
      (fun sigmaSq : ℝ ↦ (mmseEstCovMatrix tau rhoU sigmaSq barBeta barBeta F).trace.re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (barBeta * simTraceGain F)) := by
  let ev := gramEigenvalues F
  have hsim : barBeta * simTraceGain F = ∑ n : Fin N, barBeta * ev n := by
    rw [simTraceGain_eq_trace_conjTranspose_mul_self, gram_eq_conjUnitary F, conjUnitary_trace,
      Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [ev]
  rw [hsim]
  have hterm (n : Fin N) : Filter.Tendsto
      (fun sigmaSq : ℝ ↦ (tau * rhoU * barBeta ^ 2 * ev n ^ 2) /
        (tau * rhoU * barBeta * ev n + sigmaSq))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (barBeta * ev n)) := by
    by_cases h0 : barBeta * ev n = 0
    · have hnum : tau * rhoU * barBeta ^ 2 * ev n ^ 2 = 0 := by
        calc
          tau * rhoU * barBeta ^ 2 * ev n ^ 2 = tau * rhoU * (barBeta * ev n) ^ 2 := by ring
          _ = 0 := by rw [h0]; ring
      simp only [hnum, zero_div, h0, tendsto_const_nhds]
    · have hev_pos : 0 < barBeta * ev n :=
        lt_of_le_of_ne (mul_nonneg hBeta (gramEigenvalues_nonneg F n)) (Ne.symm h0)
      have hden_ne : tau * rhoU * barBeta * ev n + 0 ≠ 0 := by
        have : 0 < tau * rhoU * (barBeta * ev n) := by positivity
        linarith
      have hlim : Filter.Tendsto
          (fun sigmaSq : ℝ ↦ (tau * rhoU * barBeta ^ 2 * ev n ^ 2) /
            (tau * rhoU * barBeta * ev n + sigmaSq))
          (nhds 0)
          (nhds ((tau * rhoU * barBeta ^ 2 * ev n ^ 2) /
            (tau * rhoU * barBeta * ev n + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add Filter.tendsto_id) hden_ne
      have hval : (tau * rhoU * barBeta ^ 2 * ev n ^ 2) /
          (tau * rhoU * barBeta * ev n + 0) = barBeta * ev n := by
        rw [add_zero]
        have hc_ne : tau * rhoU * (barBeta * ev n) ≠ 0 := by positivity
        calc
          tau * rhoU * barBeta ^ 2 * ev n ^ 2 / (tau * rhoU * barBeta * ev n)
            = (tau * rhoU * (barBeta * ev n)) * (barBeta * ev n) /
                (tau * rhoU * (barBeta * ev n)) := by ring
          _ = barBeta * ev n := mul_div_cancel_left₀ _ hc_ne
      rw [hval] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
  refine (tendsto_finsetSum Finset.univ fun n _ ↦ hterm n).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with sigmaSq hsigma
  have hpos : 0 < sigmaSq := hsigma
  rw [mmseEstCovMatrix_eq_conjUnitary htau.le hrho.le hpos hBeta F, conjUnitary_trace,
    Complex.re_sum]
  simp only [Complex.ofReal_re, ev]

end Papers.arxiv_2602_20983
