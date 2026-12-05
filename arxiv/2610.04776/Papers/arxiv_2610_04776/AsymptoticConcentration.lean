module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Li, Raviraj Adve, Israfil Bahceci,
   Yahia Ahmed, "Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO
   Networks", arXiv:2610.04776 (v1), https://arxiv.org/abs/2610.04776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_04776.HadamardQuarticDE
public import Papers.arxiv_2610_04776.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.RandomMatrix.QuadFormMoment
import PaperLib.Probability.RandomMatrix.QuadraticForm
import PaperLib.Probability.RandomMatrix.QuadraticFormTrace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# MRC Algebraic Decomposition and Asymptotic Concentration Helpers

This module provides the algebraic maximum-ratio-combining (MRC) SIQNR reduction and the
operator/Frobenius/Gaussian concentration inequalities used in `AsymptoticDE.lean` for Section 3
of Li, Adve, Bahceci, and Ahmed (`arXiv:2610.04776v1`):

* Cluster-slice extraction `clusterZSlice`, normalized channel `mrcNormalizedChannel`, MRC
  estimated channel `mrcEstimatedChannel`, normalized stochastic components
  `sgnlStoch`, `nsStoch`, `impfStoch`, `intfStoch`, `qn1Stoch`–`qn4Stoch`, and the exact ratio
  decomposition `siqnr_mrc_eq_stochasticRatio` (Section 3, Eqs. (414), (422), (452)–(505)).
* Euclidean operator-norm and Frobenius-norm matrix bounds (`l2_opNorm_le_frobenius`,
  `l2_opNorm_cfcSqrt_mul_cfcSqrt_le`, `l2_opNorm_diagonal_hadamard_le`,
  `frobenius_mul_le_l2_opNorm_mul_frobenius`, `clusterBlockDiag_l2_opNorm_le`).
* Single-quadratic and conditional multi-user `L⁴`/`L²` concentration bounds for proper complex
  Gaussian vectors (`quadForm_centered_moments`, `multiUserSum_fluctuation_pow_four_le`).

## Main declarations

* `Papers.arxiv_2610_04776.clusterZSlice`,
  `Papers.arxiv_2610_04776.mrcNormalizedChannel`,
  `Papers.arxiv_2610_04776.mrcEstimatedChannel`,
  `Papers.arxiv_2610_04776.sgnlStoch`, `Papers.arxiv_2610_04776.nsStoch`,
  `Papers.arxiv_2610_04776.impfStoch`, `Papers.arxiv_2610_04776.intfStoch`,
  `Papers.arxiv_2610_04776.qn1Stoch`, `Papers.arxiv_2610_04776.qn2Stoch`,
  `Papers.arxiv_2610_04776.qn3Stoch`, `Papers.arxiv_2610_04776.qn4Stoch`,
  `Papers.arxiv_2610_04776.siqnr_mrc_eq_stochasticRatio`: MRC SIQNR reduction.
* `Papers.arxiv_2610_04776.clusterBlockDiag_l2_opNorm_le`,
  `Papers.arxiv_2610_04776.l2_opNorm_cfcSqrt_mul_cfcSqrt_le`,
  `Papers.arxiv_2610_04776.l2_opNorm_diagonal_hadamard_le`,
  `Papers.arxiv_2610_04776.frobenius_mul_le_l2_opNorm_mul_frobenius`: matrix norm bounds.
* `Papers.arxiv_2610_04776.quadForm_centered_moments`,
  `Papers.arxiv_2610_04776.multiUserSum_fluctuation_pow_four_le`: Gaussian concentration bounds.

## Source correspondence

* `GC2026_FINAL_Oct2.tex`:
  - Section 3 (`\label{eqn:de_siqnr}`–`\label{eq:QN4u}`, L414–505): MRC combiner and algebraic
    SIQNR expansion in normalized channels `b_{C_u u'}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_04776

section MRCDecomposition

variable {R U : Type*} {M : ℕ}

/-- Extracts per-AP `Fin M → ℂ` slices from a cluster-level vector `z : Fin M × ↥C → ℂ`,
padding outside `C` with `0`. -/
def clusterZSlice [DecidableEq R] (C : Finset R) (z : Fin M × ↥C → ℂ) (r : R) :
    Fin M → ℂ :=
  fun m ↦ if hr : r ∈ C then z (m, ⟨r, hr⟩) else 0

lemma clusterZSlice_def [DecidableEq R] (C : Finset R) (z : Fin M × ↥C → ℂ) (r : R) :
    clusterZSlice C z r = fun m ↦ if hr : r ∈ C then z (m, ⟨r, hr⟩) else 0 := by
  rfl

@[simp]
lemma clusterZSlice_apply_mem [DecidableEq R] (C : Finset R) (z : Fin M × ↥C → ℂ)
    {r : R} (hr : r ∈ C) (m : Fin M) :
    clusterZSlice C z r m = z (m, ⟨r, hr⟩) := by
  simp [clusterZSlice_def, hr]

@[simp]
lemma clusterVec_clusterZSlice [DecidableEq R] (C : Finset R) (z : Fin M × ↥C → ℂ) :
    clusterVec C (clusterZSlice C z) = z := by
  ext ⟨m, r⟩
  simp [clusterVec_apply, r.2]

/-- Cluster-level normalized channel `b_{C_u u'} = Ψ_{C_u u'}^{1/2} z_{C_u u'}` (L422). -/
def mrcNormalizedChannel [DecidableEq R] (C : Finset R) (Ψ : R → Matrix (Fin M) (Fin M) ℂ)
    (z : Fin M × ↥C → ℂ) : Fin M × ↥C → ℂ :=
  CFC.sqrt (clusterBlockDiag C Ψ) *ᵥ z

lemma mrcNormalizedChannel_def [DecidableEq R] (C : Finset R)
    (Ψ : R → Matrix (Fin M) (Fin M) ℂ) (z : Fin M × ↥C → ℂ) :
    mrcNormalizedChannel C Ψ z = CFC.sqrt (clusterBlockDiag C Ψ) *ᵥ z := by
  rfl

/-- Per-AP estimated channel `hHat_{ru'} = √M_u Ψ_{ru'}^{1/2} z_{ru'}` (Eqs. (1), (422)). -/
def mrcEstimatedChannel [DecidableEq R] (M : ℕ) (C : Finset R)
    (Ψ : R → Matrix (Fin M) (Fin M) ℂ) (z : Fin M × ↥C → ℂ) (r : R) : Fin M → ℂ :=
  (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • (CFC.sqrt (Ψ r) *ᵥ clusterZSlice C z r)

lemma mrcEstimatedChannel_def [DecidableEq R] (M : ℕ) (C : Finset R)
    (Ψ : R → Matrix (Fin M) (Fin M) ℂ) (z : Fin M × ↥C → ℂ) (r : R) :
    mrcEstimatedChannel M C Ψ z r =
      (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • (CFC.sqrt (Ψ r) *ᵥ clusterZSlice C z r) := by
  rfl

lemma clusterVec_mrcEstimatedChannel [DecidableEq R] (M : ℕ) (C : Finset R)
    {Ψ : R → Matrix (Fin M) (Fin M) ℂ} (hΨ : ∀ r ∈ C, (Ψ r).PosSemidef)
    (z : Fin M × ↥C → ℂ) :
    clusterVec C (mrcEstimatedChannel M C Ψ z) =
      (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • mrcNormalizedChannel C Ψ z := by
  have h1 : clusterVec C (fun r ↦ (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) •
      (CFC.sqrt (Ψ r) *ᵥ clusterZSlice C z r)) =
      (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) •
        clusterVec C (fun r ↦ CFC.sqrt (Ψ r) *ᵥ clusterZSlice C z r) :=
    clusterVec_smul C _ _
  have h2 : clusterVec C (fun r ↦ CFC.sqrt (Ψ r) *ᵥ clusterZSlice C z r) =
      clusterBlockDiag C (fun r ↦ CFC.sqrt (Ψ r)) *ᵥ clusterVec C (clusterZSlice C z) :=
    (clusterBlockDiag_mulVec C (fun r ↦ CFC.sqrt (Ψ r)) (clusterZSlice C z)).symm
  rw [show mrcEstimatedChannel M C Ψ z = fun r ↦ (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) •
      (CFC.sqrt (Ψ r) *ᵥ clusterZSlice C z r) from rfl, h1, h2, clusterVec_clusterZSlice,
    ← cfcSqrt_clusterBlockDiag C hΨ, mrcNormalizedChannel_def]

/-- Normalized desired signal power `Sgnl_u = p_u |b_u^H b_u|^2` (Eq. (456)). -/
def sgnlStoch (C : Finset R) (b : U → Fin M × ↥C → ℂ) (p : U → ℝ) (u : U) : ℝ :=
  p u * ‖star (b u) ⬝ᵥ b u‖ ^ 2

/-- Normalized thermal noise power `Ns_u = M_u⁻¹ b_u^H Σ_{n_{C_u}} b_u` (Eq. (458)). -/
def nsStoch [DecidableEq R] (M : ℕ) (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) : ℝ :=
  ((M * C.card : ℕ) : ℝ)⁻¹ * (star (b u) ⬝ᵥ (clusterBlockDiag C noiseCov *ᵥ b u)).re

/-- Normalized channel imperfection power `Impf_u` (Eq. (460)). -/
def impfStoch [DecidableEq R] [Fintype U] (M : ℕ) (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) : ℝ :=
  ((M * C.card : ℕ) : ℝ)⁻¹ * ∑ u' : U, p u' *
    (star (b u) ⬝ᵥ (clusterBlockDiag C (fun r ↦ Ψtilde r u') *ᵥ b u)).re

/-- Normalized multi-user interference power `Intf_u` (Eq. (464)). -/
def intfStoch [Fintype U] [DecidableEq U] (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (p : U → ℝ) (u : U) : ℝ :=
  ∑ u' ∈ Finset.univ.erase u, p u' * ‖star (b u) ⬝ᵥ b u'‖ ^ 2

/-- Normalized thermal quantization noise `QN_{1,u}` (Eq. (469)). -/
def qn1Stoch [DecidableEq R] (M : ℕ) (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) : ℝ :=
  ((M * C.card : ℕ) : ℝ)⁻¹ * (star (b u) ⬝ᵥ
    (clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ noiseCov r) *ᵥ b u)).re

/-- Normalized estimation-error quantization noise `QN_{2,u}` (Eq. (479)). -/
def qn2Stoch [DecidableEq R] [Fintype U] (M : ℕ) (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U) : ℝ :=
  ((M * C.card : ℕ) : ℝ)⁻¹ * ∑ u' : U, p u' * (star (b u) ⬝ᵥ
    (clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ Ψtilde r u') *ᵥ b u)).re

/-- Normalized interfering-user quantization noise `QN_{3,u}` (Eq. (488)). -/
def qn3Stoch [DecidableEq R] [Fintype U] [DecidableEq U] (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (κ : R → ℝ) (p : U → ℝ) (u : U) : ℝ :=
  ∑ u' ∈ Finset.univ.erase u, p u' * (star (b u) ⬝ᵥ
    ((Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙
      Matrix.vecMulVec (b u') (star (b u'))) *ᵥ b u)).re

/-- Normalized self-channel quantization noise `QN_{4,u}` (Eq. (497)). -/
def qn4Stoch [DecidableEq R] (C : Finset R) (b : U → Fin M × ↥C → ℂ) (κ : R → ℝ) (p : U → ℝ)
    (u : U) : ℝ :=
  p u * (star (b u) ⬝ᵥ
    ((Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙
      Matrix.vecMulVec (b u) (star (b u))) *ᵥ b u)).re

lemma sgnlStoch_def (C : Finset R) (b : U → Fin M × ↥C → ℂ) (p : U → ℝ) (u : U) :
    sgnlStoch C b p u = p u * ‖star (b u) ⬝ᵥ b u‖ ^ 2 := by
  rfl

lemma nsStoch_def [DecidableEq R] (M : ℕ) (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) :
    nsStoch M C b noiseCov u =
      ((M * C.card : ℕ) : ℝ)⁻¹ * (star (b u) ⬝ᵥ (clusterBlockDiag C noiseCov *ᵥ b u)).re := by
  rfl

lemma impfStoch_def [DecidableEq R] [Fintype U] (M : ℕ) (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    impfStoch M C b Ψtilde p u =
      ((M * C.card : ℕ) : ℝ)⁻¹ * ∑ u' : U, p u' *
        (star (b u) ⬝ᵥ (clusterBlockDiag C (fun r ↦ Ψtilde r u') *ᵥ b u)).re := by
  rfl

lemma intfStoch_def [Fintype U] [DecidableEq U] (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (p : U → ℝ) (u : U) :
    intfStoch C b p u = ∑ u' ∈ Finset.univ.erase u, p u' * ‖star (b u) ⬝ᵥ b u'‖ ^ 2 := by
  rfl

lemma qn1Stoch_def [DecidableEq R] (M : ℕ) (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) :
    qn1Stoch M C b κ noiseCov u = ((M * C.card : ℕ) : ℝ)⁻¹ * (star (b u) ⬝ᵥ
      (clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ noiseCov r) *ᵥ b u)).re := by
  rfl

lemma qn2Stoch_def [DecidableEq R] [Fintype U] (M : ℕ) (C : Finset R) (b : U → Fin M × ↥C → ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U) :
    qn2Stoch M C b Ψtilde κ p u = ((M * C.card : ℕ) : ℝ)⁻¹ * ∑ u' : U, p u' * (star (b u) ⬝ᵥ
      (clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ Ψtilde r u') *ᵥ b u)).re := by
  rfl

lemma qn3Stoch_def [DecidableEq R] [Fintype U] [DecidableEq U] (C : Finset R)
    (b : U → Fin M × ↥C → ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U) :
    qn3Stoch C b κ p u = ∑ u' ∈ Finset.univ.erase u, p u' * (star (b u) ⬝ᵥ
      ((Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙
        Matrix.vecMulVec (b u') (star (b u'))) *ᵥ b u)).re := by
  rfl

lemma qn4Stoch_def [DecidableEq R] (C : Finset R) (b : U → Fin M × ↥C → ℂ) (κ : R → ℝ)
    (p : U → ℝ) (u : U) :
    qn4Stoch C b κ p u = p u * (star (b u) ⬝ᵥ
      ((Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙
        Matrix.vecMulVec (b u) (star (b u))) *ᵥ b u)).re := by
  rfl

private lemma star_smul_dotProduct_mulVec_smul {ι : Type*} [Fintype ι] (c : ℝ)
    (hc : 0 ≤ c) (x y : ι → ℂ) (A : Matrix ι ι ℂ) :
    (star ((Real.sqrt c : ℂ) • x) ⬝ᵥ (A *ᵥ ((Real.sqrt c : ℂ) • y))).re =
      c * (star x ⬝ᵥ (A *ᵥ y)).re := by
  rw [show star ((Real.sqrt c : ℂ) • x) = (Real.sqrt c : ℂ) • star x by ext i; simp,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, Complex.re_ofReal_mul]

private lemma norm_star_smul_dotProduct_smul_sq {ι : Type*} [Fintype ι] (c : ℝ)
    (hc : 0 ≤ c) (x y : ι → ℂ) :
    ‖star ((Real.sqrt c : ℂ) • x) ⬝ᵥ ((Real.sqrt c : ℂ) • y)‖ ^ 2 =
      c ^ 2 * ‖star x ⬝ᵥ y‖ ^ 2 := by
  rw [show star ((Real.sqrt c : ℂ) • x) = (Real.sqrt c : ℂ) • star x by ext i; simp,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc, mul_pow]

private lemma matrix_hadamard_sum {α m n : Type*} [NonUnitalNonAssocSemiring α]
    {ι : Type*} (s : Finset ι) (A : Matrix m n α) (B : ι → Matrix m n α) :
    A ⊙ ∑ i ∈ s, B i = ∑ i ∈ s, A ⊙ B i := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp
  | insert i s hi ih => simp_rw [Finset.sum_insert hi, Matrix.hadamard_add, ih]

private lemma clusterBlockDiag_hadamard_vecMulVec [DecidableEq R] (C : Finset R)
    (κ : R → ℝ) (v : R → Fin M → ℂ) :
    clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙
        Matrix.vecMulVec (v r) (star (v r))) =
      Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙
        Matrix.vecMulVec (clusterVec C v) (star (clusterVec C v)) := by
  ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
  rw [Matrix.hadamard_apply]
  by_cases hr : r₁ = r₂
  · subst hr
    rw [clusterBlockDiag_apply_same, Matrix.hadamard_apply]
    by_cases hm : m₁ = m₂
    · subst hm
      simp [diagonalGainMatrix_apply_same, Matrix.vecMulVec_apply, clusterVec_apply]
    · have hne : (m₁, r₁) ≠ (m₂, r₁) := fun h ↦ hm (congrArg Prod.fst h)
      simp [diagonalGainMatrix_apply_ne _ _ hm, hne]
  · have hne : (m₁, r₁) ≠ (m₂, r₂) := fun h ↦ hr (congrArg Prod.snd h)
    simp [clusterBlockDiag_apply_ne _ _ _ _ hr, hne]

private lemma qn_vecMulVec_mrc_eq [DecidableEq R] (M : ℕ) (C : Finset R)
    (κ : R → ℝ) (bu bu' : Fin M × ↥C → ℂ) (hu' : Fin M → R → ℂ)
    (hbu' : ∀ (r : R) (hr : r ∈ C) (m : Fin M),
      hu' m r = (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) * bu' (m, ⟨r, hr⟩)) :
    (star ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • bu) ⬝ᵥ
        (clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙
          Matrix.vecMulVec (fun m ↦ hu' m r) (star fun m ↦ hu' m r)) *ᵥ
          ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • bu))).re =
      ((M * C.card : ℕ) : ℝ) ^ 2 *
        (star bu ⬝ᵥ ((Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙
          Matrix.vecMulVec bu' (star bu')) *ᵥ bu)).re := by
  have hcbd :
      clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙
          Matrix.vecMulVec (fun m ↦ hu' m r) (star fun m ↦ hu' m r)) =
        (((M * C.card : ℕ) : ℝ) : ℂ) •
          (Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙
            Matrix.vecMulVec bu' (star bu')) := by
    ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
    rw [Matrix.smul_apply, Matrix.hadamard_apply]
    by_cases hr : r₁ = r₂
    · subst hr
      rw [clusterBlockDiag_apply_same, Matrix.hadamard_apply]
      by_cases hm : m₁ = m₂
      · subst hm
        simp only [diagonalGainMatrix_apply_same, Matrix.diagonal_apply_eq,
          Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, smul_eq_mul]
        rw [hbu' r₁.1 r₁.2 m₁, map_mul, Complex.conj_ofReal]
        have hsq : (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) *
            (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) = (((M * C.card : ℕ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        calc
          (κ r₁.1 : ℂ) * (((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) * bu' (m₁, r₁)) *
              ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) * starRingEnd ℂ (bu' (m₁, r₁))))
              = (((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) *
                  (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ)) *
                  ((κ r₁.1 : ℂ) * (bu' (m₁, r₁) * starRingEnd ℂ (bu' (m₁, r₁))))) := by ring
          _ = (((M * C.card : ℕ) : ℝ) : ℂ) *
                ((κ r₁.1 : ℂ) * (bu' (m₁, r₁) * starRingEnd ℂ (bu' (m₁, r₁)))) := by rw [hsq]
      · have hne : (m₁, r₁) ≠ (m₂, r₁) := fun h ↦ hm (congrArg Prod.fst h)
        simp [diagonalGainMatrix_apply_ne _ _ hm, hne]
    · have hne : (m₁, r₁) ≠ (m₂, r₂) := fun h ↦ hr (congrArg Prod.snd h)
      simp [clusterBlockDiag_apply_ne _ _ _ _ hr, hne]
  rw [hcbd, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    star_smul_dotProduct_mulVec_smul _ (Nat.cast_nonneg _)]
  ring

/-- Exact algebraic reduction of instantaneous `siqnr` under MRC (`w = hHat_u = √M_u b_u`) to
the ratio `sgnlStoch / (nsStoch + impfStoch + intfStoch + ∑ qn_iStoch)` (Section 3,
Eqs. (452)–(505)). -/
theorem siqnr_mrc_eq_stochasticRatio [DecidableEq R] [Fintype U] [DecidableEq U]
    (M : ℕ) (C : Finset R) (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U)
    (z : U → Fin M × ↥C → ℂ) (hM : 0 < M) (hC : C.Nonempty)
    (hΨ : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef) :
    let hHat : R → U → Fin M → ℂ := fun r u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u') r
    let w : R → Fin M → ℂ := fun r ↦ hHat r u
    let quantCov : R → Matrix (Fin M) (Fin M) ℂ :=
      fun r ↦ distortionCov (κ r) (fun u' ↦ hHat r u') (fun u' ↦ Ψtilde r u') (noiseCov r) p
    let b : U → Fin M × ↥C → ℂ := fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u')
    siqnr C w hHat noiseCov quantCov Ψtilde p u =
      sgnlStoch C b p u /
        (nsStoch M C b noiseCov u + impfStoch M C b Ψtilde p u + intfStoch C b p u +
          qn1Stoch M C b κ noiseCov u + qn2Stoch M C b Ψtilde κ p u +
          qn3Stoch C b κ p u + qn4Stoch C b κ p u) := by
  dsimp only
  set hHat : R → U → Fin M → ℂ := fun r u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u') r
  set w : R → Fin M → ℂ := fun r ↦ hHat r u
  set quantCov : R → Matrix (Fin M) (Fin M) ℂ :=
    fun r ↦ distortionCov (κ r) (fun u' ↦ hHat r u') (fun u' ↦ Ψtilde r u') (noiseCov r) p
  set b : U → Fin M × ↥C → ℂ := fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u')
  set N : ℕ := M * C.card
  have hN_pos : 0 < N := mul_pos hM hC.card_pos
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_real.ne'
  have hcv : ∀ u', clusterVec C (fun r ↦ hHat r u') = (Real.sqrt (N : ℝ) : ℂ) • b u' := fun u' ↦
    clusterVec_mrcEstimatedChannel M C (fun r hr ↦ hΨ r hr u') (z u')
  have hcw : clusterVec C w = (Real.sqrt (N : ℝ) : ℂ) • b u := hcv u
  have hsgnl : p u * ‖star (clusterVec C w) ⬝ᵥ clusterVec C (fun r ↦ hHat r u)‖ ^ 2 =
      (N : ℝ) ^ 2 * sgnlStoch C b p u := by
    rw [hcw, norm_star_smul_dotProduct_smul_sq (N : ℝ) hN_real.le, sgnlStoch_def]
    ring
  have hintf : interference C w hHat p u = (N : ℝ) ^ 2 * intfStoch C b p u := by
    rw [interference_def, intfStoch_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [hcw, hcv u', norm_star_smul_dotProduct_smul_sq (N : ℝ) hN_real.le]
    ring
  have hq_split : clusterBlockDiag C quantCov =
      clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ noiseCov r) +
      (∑ u' : U, (p u' : ℂ) •
        clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ Ψtilde r u')) +
      (∑ u' ∈ Finset.univ.erase u, (p u' : ℂ) •
        clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙
          Matrix.vecMulVec (hHat r u') (star (hHat r u')))) +
      (p u : ℂ) • clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙
        Matrix.vecMulVec (hHat r u) (star (hHat r u))) := by
    have hpt : ∀ r, quantCov r =
        (diagonalGainMatrix (κ r) M ⊙ noiseCov r) +
        (∑ u' : U, (p u' : ℂ) • (diagonalGainMatrix (κ r) M ⊙ Ψtilde r u')) +
        ((∑ u' ∈ Finset.univ.erase u, (p u' : ℂ) •
          (diagonalGainMatrix (κ r) M ⊙ Matrix.vecMulVec (hHat r u') (star (hHat r u')))) +
          (p u : ℂ) • (diagonalGainMatrix (κ r) M ⊙
            Matrix.vecMulVec (hHat r u) (star (hHat r u)))) := fun r ↦ by
      rw [show quantCov r = distortionCov (κ r) (fun u' ↦ hHat r u')
          (fun u' ↦ Ψtilde r u') (noiseCov r) p from rfl, distortionCov_def,
        Matrix.hadamard_add, matrix_hadamard_sum]
      simp_rw [Matrix.hadamard_smul, Matrix.hadamard_add, smul_add]
      rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      abel
    have hcbd : clusterBlockDiag C quantCov =
        clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ noiseCov r) +
        clusterBlockDiag C (fun r ↦ ∑ u' : U, (p u' : ℂ) •
          (diagonalGainMatrix (κ r) M ⊙ Ψtilde r u')) +
        (clusterBlockDiag C (fun r ↦ ∑ u' ∈ Finset.univ.erase u, (p u' : ℂ) •
          (diagonalGainMatrix (κ r) M ⊙ Matrix.vecMulVec (hHat r u') (star (hHat r u')))) +
          clusterBlockDiag C (fun r ↦ (p u : ℂ) •
            (diagonalGainMatrix (κ r) M ⊙ Matrix.vecMulVec (hHat r u) (star (hHat r u))))) := by
      rw [show quantCov = fun r ↦ _ from funext hpt]
      simp_rw [← clusterBlockDiag_add]
      rfl
    rw [hcbd, clusterBlockDiag_sum, clusterBlockDiag_sum]
    simp_rw [clusterBlockDiag_smul]
    abel
  have hb_slice : ∀ u' (r : R) (hr : r ∈ C) (m : Fin M),
      hHat r u' m = (Real.sqrt (N : ℝ) : ℂ) * b u' (m, ⟨r, hr⟩) := fun u' r hr m ↦ by
    have hcv_m := congrFun (hcv u') (m, ⟨r, hr⟩)
    simpa [clusterVec_apply, Pi.smul_apply, smul_eq_mul] using hcv_m
  have hns : (star (clusterVec C w) ⬝ᵥ (clusterBlockDiag C noiseCov *ᵥ clusterVec C w)).re =
      (N : ℝ) ^ 2 * nsStoch M C b noiseCov u := by
    rw [hcw, star_smul_dotProduct_mulVec_smul (N : ℝ) hN_real.le, nsStoch_def]
    change (N : ℝ) * _ = (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * _)
    rw [← mul_assoc, sq, mul_assoc (N : ℝ) (N : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hN_ne, mul_one]
  have himpf : (star (clusterVec C w) ⬝ᵥ
      ((∑ u' : U, (p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')) *ᵥ
        clusterVec C w)).re =
      (N : ℝ) ^ 2 * impfStoch M C b Ψtilde p u := by
    rw [hcw, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, impfStoch_def]
    have hterm : ∀ u' : U, (star ((Real.sqrt (N : ℝ) : ℂ) • b u) ⬝ᵥ
        (((p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')) *ᵥ
          ((Real.sqrt (N : ℝ) : ℂ) • b u))).re =
        (N : ℝ) * (p u' *
          (star (b u) ⬝ᵥ (clusterBlockDiag C (fun r ↦ Ψtilde r u') *ᵥ b u)).re) := fun u' ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
        star_smul_dotProduct_mulVec_smul (N : ℝ) hN_real.le]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (N : ℝ) * _ = (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * _)
    rw [← mul_assoc, sq, mul_assoc (N : ℝ) (N : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hN_ne, mul_one]
  have hqn1 : (star (clusterVec C w) ⬝ᵥ
      (clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ noiseCov r) *ᵥ
        clusterVec C w)).re =
      (N : ℝ) ^ 2 * qn1Stoch M C b κ noiseCov u := by
    rw [hcw, star_smul_dotProduct_mulVec_smul (N : ℝ) hN_real.le, qn1Stoch_def]
    change (N : ℝ) * _ = (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * _)
    rw [← mul_assoc, sq, mul_assoc (N : ℝ) (N : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hN_ne, mul_one]
  have hqn2 : (star (clusterVec C w) ⬝ᵥ
      ((∑ u' : U, (p u' : ℂ) •
        clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ Ψtilde r u')) *ᵥ
          clusterVec C w)).re =
      (N : ℝ) ^ 2 * qn2Stoch M C b Ψtilde κ p u := by
    rw [hcw, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, qn2Stoch_def]
    have hterm : ∀ u' : U, (star ((Real.sqrt (N : ℝ) : ℂ) • b u) ⬝ᵥ
        (((p u' : ℂ) • clusterBlockDiag C (fun r ↦
          diagonalGainMatrix (κ r) M ⊙ Ψtilde r u')) *ᵥ
          ((Real.sqrt (N : ℝ) : ℂ) • b u))).re =
        (N : ℝ) * (p u' * (star (b u) ⬝ᵥ
          (clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ Ψtilde r u') *ᵥ b u)).re) :=
      fun u' ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
          star_smul_dotProduct_mulVec_smul (N : ℝ) hN_real.le]
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (N : ℝ) * _ = (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * _)
    rw [← mul_assoc, sq, mul_assoc (N : ℝ) (N : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hN_ne, mul_one]
  have hqn3 : (star (clusterVec C w) ⬝ᵥ
      ((∑ u' ∈ Finset.univ.erase u, (p u' : ℂ) • clusterBlockDiag C (fun r ↦
        diagonalGainMatrix (κ r) M ⊙ Matrix.vecMulVec (hHat r u') (star (hHat r u')))) *ᵥ
          clusterVec C w)).re =
      (N : ℝ) ^ 2 * qn3Stoch C b κ p u := by
    rw [hcw, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, qn3Stoch_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      qn_vecMulVec_mrc_eq M C κ (b u) (b u') (fun m r ↦ hHat r u' m) (hb_slice u')]
    ring
  have hqn4 : (star (clusterVec C w) ⬝ᵥ
      (((p u : ℂ) • clusterBlockDiag C (fun r ↦
        diagonalGainMatrix (κ r) M ⊙ Matrix.vecMulVec (hHat r u) (star (hHat r u)))) *ᵥ
          clusterVec C w)).re =
      (N : ℝ) ^ 2 * qn4Stoch C b κ p u := by
    rw [hcw, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, qn4Stoch_def,
      qn_vecMulVec_mrc_eq M C κ (b u) (b u) (fun m r ↦ hHat r u m) (hb_slice u)]
    ring
  have hen : effectiveNoise C w noiseCov quantCov Ψtilde p =
      (N : ℝ) ^ 2 * (nsStoch M C b noiseCov u + impfStoch M C b Ψtilde p u +
        qn1Stoch M C b κ noiseCov u + qn2Stoch M C b Ψtilde κ p u +
        qn3Stoch C b κ p u + qn4Stoch C b κ p u) := by
    rw [effectiveNoise_def, hq_split]
    simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    linarith [hns, himpf, hqn1, hqn2, hqn3, hqn4]
  rw [siqnr_def, hsgnl, hen, hintf]
  have hden_eq :
      (N : ℝ) ^ 2 * (nsStoch M C b noiseCov u + impfStoch M C b Ψtilde p u +
          qn1Stoch M C b κ noiseCov u + qn2Stoch M C b Ψtilde κ p u +
          qn3Stoch C b κ p u + qn4Stoch C b κ p u) + (N : ℝ) ^ 2 * intfStoch C b p u =
        (N : ℝ) ^ 2 * (nsStoch M C b noiseCov u + impfStoch M C b Ψtilde p u +
          intfStoch C b p u + qn1Stoch M C b κ noiseCov u + qn2Stoch M C b Ψtilde κ p u +
          qn3Stoch C b κ p u + qn4Stoch C b κ p u) := by ring
  rw [hden_eq, mul_div_mul_left _ _ (pow_ne_zero 2 hN_ne)]

end MRCDecomposition

section MatrixNormBounds

open scoped Matrix.Norms.L2Operator

/-- For a positive semidefinite matrix `B`, `‖CFC.sqrt B‖ ^ 2 = ‖B‖` in Euclidean operator norm.
-/
theorem l2_opNorm_cfcSqrt_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    ‖CFC.sqrt B‖ ^ 2 = ‖B‖ := by
  have hherm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hstar : star (CFC.sqrt B) = CFC.sqrt B := hherm.eq
  have hcs := CStarRing.norm_star_mul_self (x := CFC.sqrt B)
  rw [hstar, CFC.sqrt_mul_sqrt_self B hB.nonneg] at hcs
  rw [hcs, sq]

/-- For `B.PosSemidef`, `‖CFC.sqrt B * D * CFC.sqrt B‖ ≤ ‖B‖ * ‖D‖` in Euclidean operator norm.
-/
theorem l2_opNorm_cfcSqrt_mul_cfcSqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (D : Matrix ι ι ℂ) :
    ‖CFC.sqrt B * D * CFC.sqrt B‖ ≤ ‖B‖ * ‖D‖ := by
  have h1 : ‖CFC.sqrt B * D * CFC.sqrt B‖ ≤ ‖CFC.sqrt B‖ * ‖D‖ * ‖CFC.sqrt B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  calc
    ‖CFC.sqrt B * D * CFC.sqrt B‖
        ≤ ‖CFC.sqrt B‖ * ‖D‖ * ‖CFC.sqrt B‖ := h1
    _ = ‖CFC.sqrt B‖ ^ 2 * ‖D‖ := by ring
    _ = ‖B‖ * ‖D‖ := by rw [l2_opNorm_cfcSqrt_sq hB]

/-- Operator-norm bound for `Matrix.diagonal (fun i ↦ (d i : ℂ)) ⊙ M`. -/
theorem l2_opNorm_diagonal_hadamard_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (hd : ∀ i, |d i| ≤ K) (M : Matrix ι ι ℂ) :
    ‖Matrix.diagonal (fun i ↦ (d i : ℂ)) ⊙ M‖ ≤ K * ‖M‖ := by
  rw [diagonal_hadamard, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : Finset.univ.sup (fun i ↦ ‖(d i : ℂ) * M i i‖₊) ≤
      ⟨K * ‖M‖, mul_nonneg hK (norm_nonneg M)⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    change ‖(d i : ℂ) * M i i‖ ≤ K * ‖M‖
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hd i) (Matrix.norm_apply_le_l2_opNorm M i i) (norm_nonneg _) hK
  exact NNReal.coe_le_coe.mpr hsup

/-- Euclidean operator-norm bound for block-diagonal concatenation `clusterBlockDiag C A`. -/
theorem clusterBlockDiag_l2_opNorm_le {R : Type*} [DecidableEq R] {M : ℕ} (C : Finset R)
    {A : R → Matrix (Fin M) (Fin M) ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : ∀ r ∈ C, ‖A r‖ ≤ K) :
    ‖clusterBlockDiag C A‖ ≤ K := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin M × ↥C) (𝕜 := ℂ)
    (clusterBlockDiag C A)).opNorm_le_bound hK fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  let xr : EuclideanSpace ℂ (Fin M) := (EuclideanSpace.equiv (Fin M) ℂ).symm (fun m ↦ x.ofLp (m, r))
  have hmul : ∀ m : Fin M,
      (clusterBlockDiag C A *ᵥ x.ofLp) (m, r) = (A r.1 *ᵥ xr.ofLp) m := fun m ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun m' _ ↦ ?_
      simp [clusterBlockDiag_apply_same, xr]
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun m' _ ↦ by
        simp [clusterBlockDiag_apply_ne C A m m' hr'.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hvec := Matrix.l2_opNorm_mulVec (A r.1) xr
  have hvec_sq := pow_le_pow_left₀ (norm_nonneg _) hvec 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hvec_sq
  have hxr_norm : (∑ m : Fin M, ‖xr.ofLp m‖ ^ 2) = ∑ m : Fin M, ‖x.ofLp (m, r)‖ ^ 2 := by
    simp [xr]
  have hlhs : (∑ m : Fin M, ‖(clusterBlockDiag C A *ᵥ x.ofLp) (m, r)‖ ^ 2) =
      ∑ m : Fin M, ‖((EuclideanSpace.equiv (Fin M) ℂ).symm (A r.1 *ᵥ xr.ofLp)).ofLp m‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [hmul m]
  rw [hlhs]
  refine hvec_sq.trans ?_
  rw [hxr_norm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hA r.1 r.2) 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma frobenius_norm_sq_eq_sum_norm {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm B ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Complex.normSq_eq_norm_sq]

/-- Euclidean operator norm is bounded above by the Frobenius norm. -/
theorem l2_opNorm_le_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    ‖B‖ ≤ @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm B := by
  have hnn : 0 ≤ @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm B :=
    @norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup B
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B).opNorm_le_bound hnn fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_norm, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc ∑ i : ι, ‖∑ j : ι, B i j * x j‖ ^ 2
      ≤ ∑ i : ι, (∑ j : ι, ‖B i j‖ * ‖x j‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])) 2
    _ ≤ ∑ i : ι, (∑ j : ι, ‖B i j‖ ^ 2) * (∑ j : ι, ‖x j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2) * ∑ j : ι, ‖x j‖ ^ 2 := by
        rw [Finset.sum_mul]

/-- Submultiplicativity `‖M * N‖_F ≤ ‖M‖_op * ‖N‖_F` mixing operator and Frobenius norms. -/
theorem frobenius_mul_le_l2_opNorm_mul_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm (M * N) ≤
      ‖M‖ * @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm N := by
  have hN_nn : 0 ≤ @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm N :=
    @norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup N
  have hMN_nn :
      0 ≤ @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm (M * N) :=
    @norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup (M * N)
  refine (sq_le_sq₀ hMN_nn (mul_nonneg (norm_nonneg M) hN_nn)).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_norm, frobenius_norm_sq_eq_sum_norm]
  conv_lhs => rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let col : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (fun i ↦ N i j)
  have hvec := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec M col) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hvec
  have hlhs : (∑ i : ι, ‖(M * N) i j‖ ^ 2) =
      ∑ i : ι, ‖((EuclideanSpace.equiv ι ℂ).symm (M *ᵥ col.ofLp)).ofLp i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col]
  have hrhs : (∑ i : ι, ‖col.ofLp i‖ ^ 2) = ∑ i : ι, ‖N i j‖ ^ 2 := by simp [col]
  rw [hlhs]
  exact hvec.trans_eq (by rw [hrhs, Finset.mul_sum])

/-- Right-multiplication bound `‖N * M‖_F ≤ ‖N‖_F * ‖M‖_op`. -/
theorem frobenius_mul_l2_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N M : Matrix ι ι ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm (N * M) ≤
      @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm N * ‖M‖ := by
  have hconj : ∀ A : Matrix ι ι ℂ,
      @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Aᴴ =
        @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := fun A ↦ by
    have h1 : 0 ≤ @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Aᴴ :=
      @norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup Aᴴ
    have h2 : 0 ≤ @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A :=
      @norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup A
    refine (sq_eq_sq₀ h1 h2).mp ?_
    simp_rw [frobenius_norm_sq_eq_sum_norm, Matrix.conjTranspose_apply, norm_star]
    exact Finset.sum_comm
  have hop_conj : ‖Mᴴ‖ = ‖M‖ := by
    have hstar : star M = Mᴴ := rfl
    rw [← hstar, norm_star]
  have h1 := frobenius_mul_le_l2_opNorm_mul_frobenius Mᴴ Nᴴ
  rw [← Matrix.conjTranspose_mul, hconj (N * M), hconj N, hop_conj, mul_comm] at h1
  exact h1

/-- Frobenius norm of `vecMulVec w (star w)` equals `∑ i, ‖w i‖ ^ 2`. -/
theorem frobenius_vecMulVec_self {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
        (Matrix.vecMulVec w (star w)) =
      ∑ i, ‖w i‖ ^ 2 := by
  have hF_nn : 0 ≤ @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (Matrix.vecMulVec w (star w)) :=
    @norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup _
  have hnn : 0 ≤ ∑ i : ι, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_eq_sq₀ hF_nn hnn).mp ?_
  rw [frobenius_norm_sq_eq_sum_norm]
  simp_rw [Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Frobenius norm of a diagonal matrix is at most the `ℓ¹` sum of its entry norms. -/
theorem frobenius_diagonal_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm (Matrix.diagonal v) ≤
      ∑ i, ‖v i‖ := by
  have hF_nn : 0 ≤ @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (Matrix.diagonal v) :=
    @norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup _
  have hnn : 0 ≤ ∑ i : ι, ‖v i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine (sq_le_sq₀ hF_nn hnn).mp ?_
  rw [frobenius_norm_sq_eq_sum_norm]
  have hdiag : (∑ i : ι, ∑ j : ι, ‖(Matrix.diagonal v) i j‖ ^ 2) = ∑ i : ι, ‖v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- Euclidean `ℓ²` norm-square contraction `∑ i, ‖M *ᵥ v i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, ‖v i‖ ^ 2`. -/
theorem sum_norm_sq_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  let x : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm v
  have hvec := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec M x) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hvec
  simpa [x] using hvec

/-- Normalized trace bound `|N⁻¹ * (B * D).trace.re| ≤ KB * KD` from operator-norm bounds. -/
theorem abs_normalized_re_trace_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B D : Matrix ι ι ℂ) {KB KD : ℝ} (hKB : ‖B‖ ≤ KB) (hKD : ‖D‖ ≤ KD) :
    |((Fintype.card ι : ℝ)⁻¹ : ℝ) * ((B * D).trace).re| ≤ KB * KD := by
  by_cases hN : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
    have h0 : 0 ≤ KB * KD := mul_nonneg ((norm_nonneg B).trans hKB) ((norm_nonneg D).trans hKD)
    simpa [hN] using h0
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    have htr : |((B * D).trace).re| ≤ (Fintype.card ι : ℝ) * ‖B * D‖ :=
      (Complex.abs_re_le_norm _).trans (Matrix.norm_trace_le_card_mul_l2_opNorm (B * D))
    have hBD : ‖B * D‖ ≤ KB * KD :=
      (norm_mul_le B D).trans (mul_le_mul hKB hKD (norm_nonneg D) ((norm_nonneg B).trans hKB))
    calc
      (Fintype.card ι : ℝ)⁻¹ * |((B * D).trace).re|
          ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * (KB * KD)) :=
            mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul_of_nonneg_left hBD hpos.le))
              (by positivity)
      _ = KB * KD := by field_simp [hpos.ne']

end MatrixNormBounds

section GaussianVectorMoments

/-- Uniform `L²` bound `E[(∑ i, ‖z i‖^2)^2] ≤ 2` for `z ~ CN(0, N⁻¹ I_N)`. -/
theorem integral_sum_norm_sq_pow_two_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {z : Ω → ι → ℂ}
    (hz : HasLaw z (properComplexGaussianMeasure (0 : ι → ℂ)
      ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) P) :
    ∫ ω, (∑ i : ι, ‖z ω i‖ ^ 2) ^ 2 ∂P ≤ 2 := by
  by_cases hN : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
    simp
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hC : ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      have hc : (0 : ℂ) ≤ Complex.ofReal (Fintype.card ι : ℝ)⁻¹ := by
        rw [RCLike.nonneg_iff]; exact ⟨by simp [inv_nonneg], by simp⟩
      exact Matrix.PosSemidef.one.smul hc
    have hmem_sq (i : ι) : MemLp (fun ω ↦ ‖z ω i‖ ^ 2) 2 P := by
      have hi : MemLp (fun ω ↦ z ω i) 4 P :=
        ((memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
          hz.aemeasurable).mp (hz.map_eq ▸
            memLp_apply_properComplexGaussianMeasure 0 _ i 4 (by norm_num)))
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      simpa only [sq] using hi.norm.fun_mul hi.norm
    have hsum_mem : MemLp (fun ω ↦ ∑ i : ι, ‖z ω i‖ ^ 2) 2 P := by
      rw [show (fun ω ↦ ∑ i : ι, ‖z ω i‖ ^ 2) = ∑ i : ι, fun ω ↦ ‖z ω i‖ ^ 2 from by
        ext _; simp]
      exact memLp_finsetSum' Finset.univ fun i _ ↦ hmem_sq i
    have hint_lhs : Integrable (fun ω ↦ (∑ i : ι, ‖z ω i‖ ^ 2) ^ 2) P := by
      have hsq := (memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).1 hsum_mem
      refine hsq.congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, sq_abs]
    have hint_i (i : ι) : Integrable (fun ω ↦ ‖z ω i‖ ^ 4) P := by
      have hsq := (memLp_two_iff_integrable_sq_norm (hmem_sq i).aestronglyMeasurable).1 (hmem_sq i)
      refine hsq.congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring
    have hpt (ω : Ω) : (∑ i : ι, ‖z ω i‖ ^ 2) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, ‖z ω i‖ ^ 4 := by
      have hj := _root_.pow_sum_div_card_le_sum_pow
        (s := (Finset.univ : Finset ι)) (f := fun i ↦ ‖z ω i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) 1
      rw [Finset.card_univ, pow_one, div_le_iff₀ hpos] at hj
      refine hj.trans_eq ?_
      rw [mul_comm]
      refine congrArg ((Fintype.card ι : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    have hint_rhs : Integrable (fun ω ↦ (Fintype.card ι : ℝ) * ∑ i : ι, ‖z ω i‖ ^ 4) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _
    refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    have hm4 (i : ι) : ∫ ω, ‖z ω i‖ ^ 4 ∂P = 2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 := by
      simpa using integral_norm_pow_four_of_hasLaw_properComplexGaussian hC hz i
    simp_rw [hm4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hpos.ne']

/-- Uniform `L⁴` bound `E[(∑ i, ‖z i‖^2)^4] ≤ 24` for `z ~ CN(0, N⁻¹ I_N)`. -/
theorem integral_sum_norm_sq_pow_four_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {z : Ω → ι → ℂ}
    (hz : HasLaw z (properComplexGaussianMeasure (0 : ι → ℂ)
      ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) P) :
    ∫ ω, (∑ i : ι, ‖z ω i‖ ^ 2) ^ 4 ∂P ≤ 24 := by
  by_cases hN : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
    simp
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hC : ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      have hc : (0 : ℂ) ≤ Complex.ofReal (Fintype.card ι : ℝ)⁻¹ := by
        rw [RCLike.nonneg_iff]; exact ⟨by simp [inv_nonneg], by simp⟩
      exact Matrix.PosSemidef.one.smul hc
    have hmem_sq (i : ι) : MemLp (fun ω ↦ ‖z ω i‖ ^ 2) 4 P := by
      have hi : MemLp (fun ω ↦ z ω i) 8 P :=
        memLp_eight_eval_of_hasLaw_properComplexGaussian hz i
      let : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
      simpa only [sq] using hi.norm.fun_mul hi.norm
    have hsum_mem : MemLp (fun ω ↦ ∑ i : ι, ‖z ω i‖ ^ 2) 4 P := by
      rw [show (fun ω ↦ ∑ i : ι, ‖z ω i‖ ^ 2) = ∑ i : ι, fun ω ↦ ‖z ω i‖ ^ 2 from by
        ext _; simp]
      exact memLp_finsetSum' Finset.univ fun i _ ↦ hmem_sq i
    have hsum_sq_mem : MemLp (fun ω ↦ (∑ i : ι, ‖z ω i‖ ^ 2) ^ 2) 2 P := by
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      simpa only [sq] using hsum_mem.fun_mul hsum_mem
    have hint_lhs : Integrable (fun ω ↦ (∑ i : ι, ‖z ω i‖ ^ 2) ^ 4) P := by
      have hsq := (memLp_two_iff_integrable_sq_norm
        hsum_sq_mem.aestronglyMeasurable).1 hsum_sq_mem
      refine hsq.congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring
    have hint_i (i : ι) : Integrable (fun ω ↦ ‖z ω i‖ ^ 8) P := by
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      have h4 : MemLp (fun ω ↦ ‖z ω i‖ ^ 2 * ‖z ω i‖ ^ 2) 2 P := (hmem_sq i).fun_mul (hmem_sq i)
      have hsq := (memLp_two_iff_integrable_sq_norm h4.aestronglyMeasurable).1 h4
      refine hsq.congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring
    have hpt (ω : Ω) : (∑ i : ι, ‖z ω i‖ ^ 2) ^ 4 ≤
        (Fintype.card ι : ℝ) ^ 3 * ∑ i : ι, ‖z ω i‖ ^ 8 := by
      have hj := _root_.pow_sum_div_card_le_sum_pow
        (s := (Finset.univ : Finset ι)) (f := fun i ↦ ‖z ω i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) 3
      rw [Finset.card_univ, div_le_iff₀ (pow_pos hpos 3)] at hj
      refine hj.trans_eq ?_
      rw [mul_comm]
      refine congrArg ((Fintype.card ι : ℝ) ^ 3 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    have hint_rhs : Integrable (fun ω ↦ (Fintype.card ι : ℝ) ^ 3 * ∑ i : ι, ‖z ω i‖ ^ 8) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _
    refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    have hm8 (i : ι) : ∫ ω, ‖z ω i‖ ^ 8 ∂P = 24 * ((Fintype.card ι : ℝ)⁻¹) ^ 4 := by
      simpa using integral_norm_pow_eight_of_hasLaw_properComplexGaussian hC hz i
    simp_rw [hm8, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hpos.ne']

/-- Helper bridging `L⁴` integral bounds to `L²` integral bounds via Cauchy–Schwarz. -/
theorem integral_norm_sq_le_sqrt_integral_norm_pow_four {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hf : MemLp f 4 P) {B : ℝ} (hf4 : ∫ ω, ‖f ω‖ ^ 4 ∂P ≤ B) :
    ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ Real.sqrt B := by
  have hf2 : MemLp (fun ω ↦ ‖f ω‖ ^ 2) 2 P := by
    let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    simpa only [sq] using hf.norm.fun_mul hf.norm
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hf2
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, probReal_univ, mul_one] at hcs
  have hsq_eq : (∫ ω, (‖f ω‖ ^ 2) ^ 2 ∂P) = ∫ ω, ‖f ω‖ ^ 4 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by ring)
  rw [hsq_eq] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans hf4)

private lemma properComplexGaussian_coord_bounds {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {z : Ω → ι → ℂ}
    (hz : HasLaw z (properComplexGaussianMeasure (0 : ι → ℂ)
      ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) P) :
    iIndepFun (fun i ω ↦ z ω i) P ∧
      (∀ i, MemLp (fun ω ↦ z ω i) 8 P) ∧
      (∀ i, ∫ ω, z ω i ∂P = 0) ∧
      (∀ i, ∫ ω, ‖z ω i‖ ^ 2 ∂P = (Fintype.card ι : ℝ)⁻¹) ∧
      (∀ i, ∫ ω, ‖z ω i‖ ^ 4 ∂P ≤ 2 / (Fintype.card ι : ℝ) ^ 2) ∧
      (∀ i, ∫ ω, ‖z ω i‖ ^ 8 ∂P ≤ 24 / (Fintype.card ι : ℝ) ^ 4) := by
  have hs : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hC : ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    have hc : (0 : ℂ) ≤ Complex.ofReal (Fintype.card ι : ℝ)⁻¹ := by
      rw [RCLike.nonneg_iff]; exact ⟨by simp [hs], by simp⟩
    exact Matrix.PosSemidef.one.smul hc
  let μ := properComplexGaussianMeasure (0 : ι → ℂ)
    ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))
  refine ⟨hasLaw_iIndepFun_eval_properComplexGaussianMeasure_smul_one hs hz, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact memLp_eight_eval_of_hasLaw_properComplexGaussian hz i
  · intro i
    have hint : Integrable (fun w : ι → ℂ ↦ w) μ := by
      have hm (j : ι) := (memLp_apply_properComplexGaussianMeasure
        (0 : ι → ℂ) ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • 1) j 1
          (by norm_num)).integrable (by norm_num)
      exact integrable_pi_iff.mpr hm
    have hproj :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).integral_comp_comm hint
    simp only [ContinuousLinearMap.proj_apply] at hproj
    have hI := (integral_map hz.aemeasurable (measurable_pi_apply i).aestronglyMeasurable).symm
    rw [hz.map_eq] at hI
    change ∫ ω, (fun w : ι → ℂ ↦ w i) (z ω) ∂P = 0
    rw [hI, hproj, integral_id_properComplexGaussianMeasure, Pi.zero_apply]
  · intro i
    have hI := (integral_map hz.aemeasurable
      (by fun_prop : Continuous fun w : ι → ℂ ↦ ‖w i‖ ^ 2).aestronglyMeasurable).symm
    rw [hz.map_eq] at hI
    change ∫ ω, (fun w : ι → ℂ ↦ ‖w i‖ ^ 2) (z ω) ∂P = (Fintype.card ι : ℝ)⁻¹
    rw [hI, show (fun w : ι → ℂ ↦ ‖w i‖ ^ 2) = fun w ↦ ‖w i - (0 : ι → ℂ) i‖ ^ 2 by simp,
      integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC i]
    simp
  · intro i
    rw [integral_norm_pow_four_of_hasLaw_properComplexGaussian hC hz i]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [div_eq_mul_inv, inv_pow]
  · intro i
    rw [integral_norm_pow_eight_of_hasLaw_properComplexGaussian hC hz i]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [div_eq_mul_inv, inv_pow]

open scoped Matrix.Norms.L2Operator in
/-- Single-quadratic `L⁴` and `L²` concentration for `b = B^{1/2} z` with `z ~ CN(0, N⁻¹ I)`
and deterministic `D`:
`E[‖b^H D b - N⁻¹ tr(B D)‖^4] ≤ 131392 * (KB * KD)^4 / N^2`. -/
theorem quadForm_centered_moments {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {z : Ω → ι → ℂ}
    {B D : Matrix ι ι ℂ} {KB KD : ℝ} (hB : B.PosSemidef)
    (hKB_nn : 0 ≤ KB) (hKD_nn : 0 ≤ KD) (hKB : ‖B‖ ≤ KB) (hKD : ‖D‖ ≤ KD)
    (hz : HasLaw z (properComplexGaussianMeasure (0 : ι → ℂ)
      ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) P) :
    let f : Ω → ℂ := fun ω ↦
      star (CFC.sqrt B *ᵥ z ω) ⬝ᵥ (D *ᵥ (CFC.sqrt B *ᵥ z ω)) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * (B * D).trace
    MemLp f 4 P ∧
      ∫ ω, ‖f ω‖ ^ 4 ∂P ≤ 131392 * (KB * KD) ^ 4 / (Fintype.card ι : ℝ) ^ 2 ∧
      ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ 363 * (KB * KD) ^ 2 / (Fintype.card ι : ℝ) := by
  dsimp only
  set A : Matrix ι ι ℂ := CFC.sqrt B * D * CFC.sqrt B
  have hS_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have htr : A.trace = (B * D).trace :=
    (hB.trace_sqrt_mul_mul_sqrt D).trans (Matrix.trace_mul_comm D B)
  have hquad : ∀ ω, star (CFC.sqrt B *ᵥ z ω) ⬝ᵥ (D *ᵥ (CFC.sqrt B *ᵥ z ω)) =
      star (z ω) ⬝ᵥ (A *ᵥ z ω) := fun ω ↦ by
    rw [Matrix.star_mulVec, hS_herm.eq, ← Matrix.dotProduct_mulVec]
    simp only [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hA_op : ‖A‖ ≤ KB * KD :=
    (l2_opNorm_cfcSqrt_mul_cfcSqrt_le hB D).trans
      (mul_le_mul hKB hKD (norm_nonneg D) hKB_nn)
  rcases eq_or_lt_of_le (Nat.zero_le (Fintype.card ι)) with hN0 | hNpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN0.symm
    have hf0 : (fun ω ↦ star (CFC.sqrt B *ᵥ z ω) ⬝ᵥ (D *ᵥ (CFC.sqrt B *ᵥ z ω)) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * (B * D).trace) = fun _ ↦ 0 := by
      ext ω; simp [dotProduct, Matrix.trace]
    rw [hf0]
    exact ⟨memLp_const 0, by simp, by simp⟩
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hNpos
    have hmom := properComplexGaussian_coord_bounds hz
    have hind_const : IndepFun (fun _ : Ω ↦ A) (fun ω i ↦ z ω i) P := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      by_cases hs : A ∈ s <;> simp [hs]
    have hmem := memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun
      (s := (Fintype.card ι : ℝ)⁻¹) (M4 := 2 / (Fintype.card ι : ℝ) ^ 2)
      (M8 := 24 / (Fintype.card ι : ℝ) ^ 4) (K := KB * KD) aemeasurable_const hind_const
      hmom.1 hmom.2.1 hmom.2.2.1 hmom.2.2.2.1 hmom.2.2.2.2.1 hmom.2.2.2.2.2
      (by positivity) (by positivity) (mul_nonneg hKB_nn hKD_nn) (.of_forall fun _ ↦ hA_op)
    have hbd := integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le_of_indepFun
      (s := (Fintype.card ι : ℝ)⁻¹) (M4 := 2 / (Fintype.card ι : ℝ) ^ 2)
      (M8 := 24 / (Fintype.card ι : ℝ) ^ 4) (K := KB * KD) aemeasurable_const hind_const
      hmom.1 hmom.2.1 hmom.2.2.1 hmom.2.2.2.1 hmom.2.2.2.2.1 hmom.2.2.2.2.2
      (by positivity) (by positivity) (mul_nonneg hKB_nn hKD_nn) (.of_forall fun _ ↦ hA_op)
    have hbd' : ∫ ω, ‖star (z ω) ⬝ᵥ (A *ᵥ z ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * A.trace‖ ^ 4 ∂P ≤
        131392 * (KB * KD) ^ 4 / (Fintype.card ι : ℝ) ^ 2 := by
      refine hbd.trans_eq ?_
      field_simp [hpos.ne']
      ring
    simp_rw [hquad, ← htr]
    refine ⟨hmem, hbd', ?_⟩
    have h2 := integral_norm_sq_le_sqrt_integral_norm_pow_four hmem hbd'
    refine h2.trans ?_
    have hsqrt : Real.sqrt (131392 * (KB * KD) ^ 4 / (Fintype.card ι : ℝ) ^ 2) ≤
        363 * (KB * KD) ^ 2 / (Fintype.card ι : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc
        131392 * (KB * KD) ^ 4 / (Fintype.card ι : ℝ) ^ 2
            ≤ (363 ^ 2) * (KB * KD) ^ 4 / (Fintype.card ι : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_right (by norm_num)
                (pow_nonneg (mul_nonneg hKB_nn hKD_nn) 4)
        _ = (363 * (KB * KD) ^ 2 / (Fintype.card ι : ℝ)) ^ 2 := by ring
    exact hsqrt

open scoped Matrix.Norms.Frobenius in
private lemma quadForm_fixedMatrix_l4_l2 {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {y : Ω → ι → ℂ}
    (hy : HasLaw y (properComplexGaussianMeasure (0 : ι → ℂ)
      ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) P) (B : Matrix ι ι ℂ) :
    MemLp (fun ω ↦ star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace) 4 P ∧
      ∫ ω, star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace ∂P = 0 ∧
      ∫ ω, ‖star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace‖ ^ 2 ∂P ≤
        4 * ‖B‖ ^ 2 / (Fintype.card ι : ℝ) ^ 2 ∧
      ∫ ω, ‖star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace‖ ^ 4 ∂P ≤
        131392 * ‖B‖ ^ 4 / (Fintype.card ι : ℝ) ^ 4 := by
  by_cases hN : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
    have h0 : (fun ω ↦ star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace) = fun _ ↦ 0 := by
      ext ω; simp [dotProduct, Matrix.trace]
    rw [h0]
    exact ⟨memLp_const 0, by simp, by simp, by simp⟩
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hmom := properComplexGaussian_coord_bounds hy
    have hmem2 : ∀ i, MemLp (fun ω ↦ y ω i) 2 P := fun i ↦ (hmom.2.1 i).mono_exponent (by norm_num)
    have hmem4 : ∀ i, MemLp (fun ω ↦ y ω i) 4 P := fun i ↦ (hmom.2.1 i).mono_exponent (by norm_num)
    have hortho : Pairwise fun i j ↦ ∫ ω, star (y ω i) * y ω j ∂P = 0 := fun i j hij ↦ by
      have hind := (hmom.1.indepFun hij).comp continuous_star.measurable measurable_id
      dsimp only [Function.comp_def, id_eq] at hind
      dsimp only
      rw [hind.integral_fun_mul_eq_mul_integral (hmem2 i).star.aestronglyMeasurable
        (hmem2 j).aestronglyMeasurable, hmom.2.2.1 j, mul_zero]
    have hmean_qf : ∫ ω, star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace ∂P = 0 := by
      have hint_qf := integrable_star_dotProduct_mulVec (X := fun i ω ↦ y ω i) hmem2 B
      rw [integral_sub hint_qf (integrable_const _),
        integral_star_dotProduct_mulVec_eq_mul_trace hmem2 hortho hmom.2.2.2.1 B,
        integral_const, probReal_univ, one_smul, sub_self]
    have hl2 : ∫ ω, ‖star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace‖ ^ 2 ∂P ≤
        4 * ‖B‖ ^ 2 / (Fintype.card ι : ℝ) ^ 2 := by
      have h0 := integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_frobenius
        (s := (Fintype.card ι : ℝ)⁻¹) (M4 := 2 / (Fintype.card ι : ℝ) ^ 2)
        hmom.1 hmem4 hmom.2.2.1 hmom.2.2.2.1 hmom.2.2.2.2.1 (by positivity) B
      refine h0.trans_eq ?_
      ring
    have hl4 : ∫ ω, ‖star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace‖ ^ 4 ∂P ≤
        131392 * ‖B‖ ^ 4 / (Fintype.card ι : ℝ) ^ 4 := by
      have h0 := integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le
        (s := (Fintype.card ι : ℝ)⁻¹) (M4 := 2 / (Fintype.card ι : ℝ) ^ 2)
        (M8 := 24 / (Fintype.card ι : ℝ) ^ 4) hmom.1 hmom.2.1 hmom.2.2.1 hmom.2.2.2.1
        hmom.2.2.2.2.1 hmom.2.2.2.2.2 (by positivity) (by positivity) B
      refine h0.trans_eq ?_
      field_simp [hpos.ne']
      ring
    have hmem_qf : MemLp (fun ω ↦ star (y ω) ⬝ᵥ (B *ᵥ y ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * B.trace) 4 P := by
      have h_ind : IndepFun (fun _ : Ω ↦ B) (fun ω i ↦ y ω i) P := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro s t _ _; by_cases hs : B ∈ s <;> simp [hs]
      have hint_f : Integrable (fun _ : Ω ↦ (∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2) ^ 2) P :=
        integrable_const _
      exact memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun_sumSq
        (s := (Fintype.card ι : ℝ)⁻¹) (M4 := 2 / (Fintype.card ι : ℝ) ^ 2)
        (M8 := 24 / (Fintype.card ι : ℝ) ^ 4) aemeasurable_const h_ind hint_f
        hmom.1 hmom.2.1 hmom.2.2.1 hmom.2.2.2.1 hmom.2.2.2.2.1 hmom.2.2.2.2.2
        (by positivity) (by positivity)
    exact ⟨hmem_qf, hmean_qf, hl2, hl4⟩

open scoped Matrix.Norms.Frobenius in
private lemma multiUserSum_slice_pow_four_le {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN0 : Fintype.card ι ≠ 0) {s : Finset α} (p : α → ℝ) {Kp CF ρ : ℝ}
    (hp_nn : ∀ a ∈ s, 0 ≤ p a) (hp_le : ∀ a ∈ s, p a ≤ Kp)
    (hKp : 0 ≤ Kp) (hρ : 0 ≤ ρ)
    (hcard : (s.card : ℝ) ≤ ρ * (Fintype.card ι : ℝ))
    {μr : Measure (↥s → ι → ℂ)} [IsProbabilityMeasure μr]
    (hy_law : ∀ a : ↥s, HasLaw (fun y : ↥s → ι → ℂ ↦ y a)
      (properComplexGaussianMeasure (0 : ι → ℂ)
        ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) μr)
    (hy_indep : iIndepFun (fun a (y : ↥s → ι → ℂ) ↦ y a) μr)
    (A : ↥s → (ι → ℂ) → Matrix ι ι ℂ)
    (hA_frob : ∀ a v, ‖A a v‖ ≤ CF * ∑ i, ‖v i‖ ^ 2)
    (v : ι → ℂ) :
    ∫ y, ‖∑ a : ↥s, (p a.1 : ℂ) *
        (star (y a) ⬝ᵥ (A a v *ᵥ y a) -
          (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * (A a v).trace)‖ ^ 4 ∂μr ≤
      ((131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4) /
        (Fintype.card ι : ℝ) ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) ^ 4 := by
  classical
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hN_ge1 : (1 : ℝ) ≤ N := by
    dsimp only [N]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN0)
  let Y : ↥s → (↥s → ι → ℂ) → ℂ := fun a y ↦
    (p a.1 : ℂ) * (star (y a) ⬝ᵥ (A a v *ᵥ y a) - (Complex.ofReal N⁻¹) * (A a v).trace)
  have hY_stats (a : ↥s) :
      MemLp (Y a) 4 μr ∧
      ∫ y, Y a y ∂μr = 0 ∧
      ∫ y, ‖Y a y‖ ^ 2 ∂μr ≤ Kp ^ 2 * (4 * ‖A a v‖ ^ 2 / N ^ 2) ∧
      ∫ y, ‖Y a y‖ ^ 4 ∂μr ≤ Kp ^ 4 * (131392 * ‖A a v‖ ^ 4 / N ^ 4) := by
    obtain ⟨hYm, hY0, hY2, hY4⟩ := quadForm_fixedMatrix_l4_l2 (hy_law a) (A a v)
    have hY_eq : Y a = fun y ↦ (p a.1 : ℂ) *
        (star (y a) ⬝ᵥ (A a v *ᵥ y a) - (Complex.ofReal N⁻¹) * (A a v).trace) := rfl
    have hpa : ‖(p a.1 : ℂ)‖ ≤ Kp := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn a.1 a.2)]; exact hp_le a.1 a.2
    refine ⟨hYm.const_mul _, ?_, ?_, ?_⟩
    · rw [hY_eq, integral_const_mul, hY0, mul_zero]
    · have heq : (fun y ↦ ‖Y a y‖ ^ 2) = fun y ↦ ‖(p a.1 : ℂ)‖ ^ 2 *
          ‖star (y a) ⬝ᵥ (A a v *ᵥ y a) - (Complex.ofReal N⁻¹) * (A a v).trace‖ ^ 2 := by
        ext y; simp only [Y, norm_mul, mul_pow]
      rw [heq, integral_const_mul]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hpa 2) hY2
        (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg Kp)
    · have heq : (fun y ↦ ‖Y a y‖ ^ 4) = fun y ↦ ‖(p a.1 : ℂ)‖ ^ 4 *
          ‖star (y a) ⬝ᵥ (A a v *ᵥ y a) - (Complex.ofReal N⁻¹) * (A a v).trace‖ ^ 4 := by
        ext y; simp only [Y, norm_mul, mul_pow]
      rw [heq, integral_const_mul]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hpa 4) hY4
        (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) (pow_nonneg hKp 4)
  have hY_indep : iIndepFun Y μr := by
    let g : ↥s → (ι → ℂ) → ℂ := fun a w ↦
      (p a.1 : ℂ) * (star w ⬝ᵥ (A a v *ᵥ w) - (Complex.ofReal N⁻¹) * (A a v).trace)
    have hg_meas (a : ↥s) : Measurable (g a) := by
      dsimp only [g]
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact hy_indep.comp g hg_meas
  have hsum_bd := integral_norm_finsetSum_pow_four_le_of_indepFun
    (s := (Finset.univ : Finset ↥s)) hY_indep (fun a _ ↦ (hY_stats a).1)
    (fun a _ ↦ (hY_stats a).2.1)
  have hA_le (a : ↥s) : ‖A a v‖ ^ 2 ≤ (CF * ∑ i, ‖v i‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hA_frob a v) 2
  have hA_le4 (a : ↥s) : ‖A a v‖ ^ 4 ≤ (CF * ∑ i, ‖v i‖ ^ 2) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (hA_frob a v) 4
  have hsum4 : ∑ a : ↥s, ∫ y, ‖Y a y‖ ^ 4 ∂μr ≤
      (131392 * ρ * (Kp * CF) ^ 4 / N ^ 3) * (∑ i, ‖v i‖ ^ 2) ^ 4 := by
    have h1 : ∑ a : ↥s, ∫ y, ‖Y a y‖ ^ 4 ∂μr ≤
        ∑ _a : ↥s, Kp ^ 4 * (131392 * (CF * ∑ i, ‖v i‖ ^ 2) ^ 4 / N ^ 4) :=
      Finset.sum_le_sum fun a _ ↦ (hY_stats a).2.2.2.trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hA_le4 a) (by positivity)) (by positivity))
          (pow_nonneg hKp 4))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1
    refine h1.trans ?_
    have hcalc : (s.card : ℝ) * (Kp ^ 4 * (131392 * (CF * ∑ i, ‖v i‖ ^ 2) ^ 4 / N ^ 4)) ≤
        (ρ * N) * (Kp ^ 4 * (131392 * (CF * ∑ i, ‖v i‖ ^ 2) ^ 4 / N ^ 4)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    refine hcalc.trans_eq ?_
    dsimp only [N]
    field_simp [hN_pos.ne']
  have hsum2 : 3 * (∑ a : ↥s, ∫ y, ‖Y a y‖ ^ 2 ∂μr) ^ 2 ≤
      (48 * ρ ^ 2 * (Kp * CF) ^ 4 / N ^ 2) * (∑ i, ‖v i‖ ^ 2) ^ 4 := by
    have h1 : ∑ a : ↥s, ∫ y, ‖Y a y‖ ^ 2 ∂μr ≤
        ∑ _a : ↥s, Kp ^ 2 * (4 * (CF * ∑ i, ‖v i‖ ^ 2) ^ 2 / N ^ 2) :=
      Finset.sum_le_sum fun a _ ↦ (hY_stats a).2.2.1.trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hA_le a) (by positivity)) (by positivity))
          (sq_nonneg Kp))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1
    have h2 : (∑ a : ↥s, ∫ y, ‖Y a y‖ ^ 2 ∂μr) ^ 2 ≤
        ((ρ * N) * (Kp ^ 2 * (4 * (CF * ∑ i, ‖v i‖ ^ 2) ^ 2 / N ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (h1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) 2
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq ?_
    dsimp only [N]
    field_simp [hN_pos.ne']
    ring
  have hN3_le_N2 : 131392 * ρ * (Kp * CF) ^ 4 / N ^ 3 ≤
      131392 * ρ * (Kp * CF) ^ 4 / N ^ 2 := by
    refine div_le_div_of_nonneg_left (by positivity) (pow_pos hN_pos 2) ?_
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_left hN_ge1 (sq_nonneg N)
      _ = N ^ 3 := by ring
  have htot : (131392 * ρ * (Kp * CF) ^ 4 / N ^ 3) * (∑ i, ‖v i‖ ^ 2) ^ 4 +
      (48 * ρ ^ 2 * (Kp * CF) ^ 4 / N ^ 2) * (∑ i, ‖v i‖ ^ 2) ^ 4 ≤
      ((131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4) / N ^ 2) *
        (∑ i, ‖v i‖ ^ 2) ^ 4 := by
    have h_comb :
        (131392 * ρ * (Kp * CF) ^ 4 / N ^ 3) * (∑ i : ι, ‖v i‖ ^ 2) ^ 4 +
          (48 * ρ ^ 2 * (Kp * CF) ^ 4 / N ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) ^ 4 ≤
        (131392 * ρ * (Kp * CF) ^ 4 / N ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) ^ 4 +
          (48 * ρ ^ 2 * (Kp * CF) ^ 4 / N ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) ^ 4 :=
      add_le_add
        (mul_le_mul_of_nonneg_right hN3_le_N2
          (pow_nonneg (Finset.sum_nonneg (s := Finset.univ) fun (i : ι) _ ↦ sq_nonneg ‖v i‖) 4))
        le_rfl
    refine h_comb.trans_eq ?_
    ring
  exact hsum_bd.trans ((add_le_add hsum4 hsum2).trans htot)

open scoped Matrix.Norms.Frobenius in
private lemma multiUserSum_psi_measurable {α ι : Type*} [Fintype ι]
    {s : Finset α} (N : ℝ) (p : α → ℝ) (A : ↥s → (ι → ℂ) → Matrix ι ι ℂ)
    (hA_meas : ∀ a, Measurable (A a)) :
    Measurable (fun q : (ι → ℂ) × (↥s → ι → ℂ) ↦ ∑ a : ↥s, (p a.1 : ℂ) *
      (star (q.2 a) ⬝ᵥ (A a q.1 *ᵥ q.2 a) - (Complex.ofReal N⁻¹) * (A a q.1).trace)) := by
  refine Finset.measurable_sum _ fun a _ ↦ measurable_const.mul ?_
  have hmA : Measurable (fun q : (ι → ℂ) × (↥s → ι → ℂ) ↦ A a q.1) :=
    (hA_meas a).comp measurable_fst
  have hmy : Measurable (fun q : (ι → ℂ) × (↥s → ι → ℂ) ↦ q.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  refine Measurable.sub (Finset.measurable_sum _ fun i _ ↦ ?_)
    (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦ hmA.eval_matrix))
  have hi : Measurable (fun q : (ι → ℂ) × (↥s → ι → ℂ) ↦ q.2 a i) :=
    (measurable_pi_apply i).comp hmy
  refine (continuous_star.measurable.comp hi).mul (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hj : Measurable (fun q : (ι → ℂ) × (↥s → ι → ℂ) ↦ q.2 a j) :=
    (measurable_pi_apply j).comp hmy
  exact (hmA.eval_matrix).mul hj

open scoped Matrix.Norms.Frobenius in
private lemma multiUserSum_psi_integrable_prod {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset α} {μu : Measure (ι → ℂ)} {μr : Measure (↥s → ι → ℂ)}
    [IsProbabilityMeasure μr]
    (hN_pos : 0 < (Fintype.card ι : ℝ))
    (hμu_law : HasLaw (id : (ι → ℂ) → ι → ℂ) (properComplexGaussianMeasure (0 : ι → ℂ)
      ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) μu)
    (hy_law : ∀ a : ↥s, HasLaw (fun y : ↥s → ι → ℂ ↦ y a)
      (properComplexGaussianMeasure (0 : ι → ℂ)
        ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) μr)
    (p : α → ℝ) {Kp CF : ℝ} (hp_nn : ∀ a ∈ s, 0 ≤ p a) (hp_le : ∀ a ∈ s, p a ≤ Kp)
    (hKp : 0 ≤ Kp) (A : ↥s → (ι → ℂ) → Matrix ι ι ℂ) (hA_meas : ∀ a, Measurable (A a))
    (hA_frob : ∀ a v, ‖A a v‖ ≤ CF * ∑ i, ‖v i‖ ^ 2) :
    let psi : (ι → ℂ) × (↥s → ι → ℂ) → ℂ := fun q ↦ ∑ a : ↥s, (p a.1 : ℂ) *
      (star (q.2 a) ⬝ᵥ (A a q.1 *ᵥ q.2 a) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * (A a q.1).trace)
    Integrable (fun q ↦ ‖psi q‖ ^ 4) (μu.prod μr) ∧
      Integrable (fun v : ι → ℂ ↦ (∑ i : ι, ‖v i‖ ^ 2) ^ 4) μu := by
  intro psi
  let N : ℝ := (Fintype.card ι : ℝ)
  have hpsi_meas : Measurable psi := multiUserSum_psi_measurable N p A hA_meas
  have hphi_meas : Measurable (fun q ↦ ‖psi q‖ ^ 4) := hpsi_meas.norm.pow_const 4
  have hpt_bound (q : (ι → ℂ) × (↥s → ι → ℂ)) :
      ‖psi q‖ ^ 4 ≤ (∑ i : ι, ‖q.1 i‖ ^ 2) ^ 4 *
        (Kp * CF * ∑ a : ↥s, (∑ i : ι, ‖q.2 a i‖ ^ 2 + 1)) ^ 4 := by
    have hsum_le : ‖psi q‖ ≤
        (∑ i : ι, ‖q.1 i‖ ^ 2) * (Kp * CF * ∑ a : ↥s, (∑ i : ι, ‖q.2 a i‖ ^ 2 + 1)) := by
      have hterm : ∀ a : ↥s,
          ‖(p a.1 : ℂ) * (star (q.2 a) ⬝ᵥ (A a q.1 *ᵥ q.2 a) -
            (Complex.ofReal N⁻¹) * (A a q.1).trace)‖ ≤
            (∑ i : ι, ‖q.1 i‖ ^ 2) * (Kp * CF * (∑ i : ι, ‖q.2 a i‖ ^ 2 + 1)) := fun a ↦ by
        have hp_abs : ‖(p a.1 : ℂ)‖ ≤ Kp := by
          rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn a.1 a.2)]; exact hp_le a.1 a.2
        have hA_op : @Norm.norm (Matrix ι ι ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm
            (A a q.1) ≤ ‖A a q.1‖ :=
          l2_opNorm_le_frobenius (A a q.1)
        have hq1 : ‖star (q.2 a) ⬝ᵥ (A a q.1 *ᵥ q.2 a)‖ ≤
            ‖A a q.1‖ * ∑ i : ι, ‖q.2 a i‖ ^ 2 := by
          open scoped Matrix.Norms.L2Operator in
          exact (Matrix.norm_star_dotProduct_mulVec_le_l2_opNorm (A a q.1) (q.2 a)).trans
            (mul_le_mul_of_nonneg_right hA_op (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hq2 : ‖(Complex.ofReal N⁻¹) * (A a q.1).trace‖ ≤ ‖A a q.1‖ := by
          open scoped Matrix.Norms.L2Operator in
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
          exact (mul_le_mul_of_nonneg_left
            ((Matrix.norm_trace_le_card_mul_l2_opNorm (A a q.1)).trans
              (mul_le_mul_of_nonneg_left hA_op hN_pos.le)) (by positivity)).trans_eq
            (by field_simp [hN_pos.ne'])
        have hsub : ‖star (q.2 a) ⬝ᵥ (A a q.1 *ᵥ q.2 a) -
            (Complex.ofReal N⁻¹) * (A a q.1).trace‖ ≤
            (CF * ∑ i : ι, ‖q.1 i‖ ^ 2) * (∑ i : ι, ‖q.2 a i‖ ^ 2 + 1) := by
          calc
            ‖star (q.2 a) ⬝ᵥ (A a q.1 *ᵥ q.2 a) - (Complex.ofReal N⁻¹) * (A a q.1).trace‖
                ≤ ‖star (q.2 a) ⬝ᵥ (A a q.1 *ᵥ q.2 a)‖ +
                    ‖(Complex.ofReal N⁻¹) * (A a q.1).trace‖ := norm_sub_le _ _
            _ ≤ ‖A a q.1‖ * (∑ i : ι, ‖q.2 a i‖ ^ 2 + 1) := by linarith
            _ ≤ (CF * ∑ i : ι, ‖q.1 i‖ ^ 2) * (∑ i : ι, ‖q.2 a i‖ ^ 2 + 1) :=
                  mul_le_mul_of_nonneg_right (hA_frob a q.1)
                    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one)
        rw [norm_mul]
        exact (mul_le_mul hp_abs hsub (norm_nonneg _) hKp).trans_eq (by ring)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq ?_)
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact (pow_le_pow_left₀ (norm_nonneg _) hsum_le 4).trans_eq (mul_pow _ _ 4)
  have hf1_int : Integrable (fun v : ι → ℂ ↦ (∑ i : ι, ‖v i‖ ^ 2) ^ 4) μu := by
    have hm_sq (i : ι) : MemLp (fun v : ι → ℂ ↦ ‖v i‖ ^ 2) 4 μu := by
      have hi : MemLp (fun v : ι → ℂ ↦ v i) 8 μu :=
        memLp_eight_eval_of_hasLaw_properComplexGaussian hμu_law i
      let : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
      simpa only [sq] using hi.norm.fun_mul hi.norm
    have hm_sum : MemLp (fun v : ι → ℂ ↦ ∑ i : ι, ‖v i‖ ^ 2) 4 μu := by
      rw [show (fun v : ι → ℂ ↦ ∑ i : ι, ‖v i‖ ^ 2) = ∑ i : ι, fun v ↦ ‖v i‖ ^ 2 from by
        ext _; simp]
      exact memLp_finsetSum' Finset.univ fun i _ ↦ hm_sq i
    have hm_sq2 : MemLp (fun v : ι → ℂ ↦ (∑ i : ι, ‖v i‖ ^ 2) ^ 2) 2 μu := by
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      simpa only [sq] using hm_sum.fun_mul hm_sum
    have hsq := (memLp_two_iff_integrable_sq_norm hm_sq2.aestronglyMeasurable).1 hm_sq2
    refine hsq.congr (.of_forall fun v ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring
  have hf2_int : Integrable (fun y : ↥s → ι → ℂ ↦
      (Kp * CF * ∑ a : ↥s, (∑ i : ι, ‖y a i‖ ^ 2 + 1)) ^ 4) μr := by
    have hm_a (a : ↥s) : MemLp (fun y : ↥s → ι → ℂ ↦ ∑ i : ι, ‖y a i‖ ^ 2 + 1) 4 μr := by
      have hm_sq (i : ι) : MemLp (fun y : ↥s → ι → ℂ ↦ ‖y a i‖ ^ 2) 4 μr := by
        have hi : MemLp (fun y : ↥s → ι → ℂ ↦ y a i) 8 μr :=
          memLp_eight_eval_of_hasLaw_properComplexGaussian (hy_law a) i
        let : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
        simpa only [sq] using hi.norm.fun_mul hi.norm
      have hm_sum : MemLp (fun y : ↥s → ι → ℂ ↦ ∑ i : ι, ‖y a i‖ ^ 2) 4 μr := by
        rw [show (fun y : ↥s → ι → ℂ ↦ ∑ i : ι, ‖y a i‖ ^ 2) =
            ∑ i : ι, fun y ↦ ‖y a i‖ ^ 2 from by ext _; simp]
        exact memLp_finsetSum' Finset.univ fun i _ ↦ hm_sq i
      exact hm_sum.add (memLp_const 1)
    have hm_tot : MemLp (fun y : ↥s → ι → ℂ ↦
        Kp * CF * ∑ a : ↥s, (∑ i : ι, ‖y a i‖ ^ 2 + 1)) 4 μr := by
      have hm_sum : MemLp (fun y : ↥s → ι → ℂ ↦
          ∑ a : ↥s, (∑ i : ι, ‖y a i‖ ^ 2 + 1)) 4 μr := by
        rw [show (fun y : ↥s → ι → ℂ ↦ ∑ a : ↥s, (∑ i : ι, ‖y a i‖ ^ 2 + 1)) =
            ∑ a : ↥s, fun y ↦ ∑ i : ι, ‖y a i‖ ^ 2 + 1 from by ext _; simp]
        exact memLp_finsetSum' Finset.univ fun a _ ↦ hm_a a
      exact hm_sum.const_mul _
    have hm_sq2 : MemLp (fun y : ↥s → ι → ℂ ↦
        (Kp * CF * ∑ a : ↥s, (∑ i : ι, ‖y a i‖ ^ 2 + 1)) ^ 2) 2 μr := by
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      simpa only [sq] using hm_tot.fun_mul hm_tot
    have hsq := (memLp_two_iff_integrable_sq_norm hm_sq2.aestronglyMeasurable).1 hm_sq2
    refine hsq.congr (.of_forall fun y ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring
  refine ⟨(hf1_int.mul_prod hf2_int).mono' hphi_meas.aestronglyMeasurable (.of_forall fun q ↦ ?_),
    hf1_int⟩
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  exact hpt_bound q

open scoped Matrix.Norms.Frobenius in
/-- Unified conditional `L⁴` & `L²` concentration bound for sums over interfering users `a ∈ s`
(`Intf_u` and `QN_{3,u}`), proved via `iIndepFun.indepFun_finset₀`, `integral_prod`,
`integral_norm_finsetSum_pow_four_le_of_indepFun`, and `integral_sum_norm_sq_pow_four_le`. -/
theorem multiUserSum_fluctuation_pow_four_le {Ω α ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {z : α → Ω → ι → ℂ} (hindep : iIndepFun z P)
    (hz : ∀ a, HasLaw (z a) (properComplexGaussianMeasure (0 : ι → ℂ)
      ((Complex.ofReal (Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ))) P)
    {u : α} {s : Finset α} (hus : u ∉ s) (p : α → ℝ) {Kp CF ρ : ℝ}
    (hp_nn : ∀ a ∈ s, 0 ≤ p a) (hp_le : ∀ a ∈ s, p a ≤ Kp)
    (hKp : 0 ≤ Kp) (hρ : 0 ≤ ρ)
    (hcard : (s.card : ℝ) ≤ ρ * (Fintype.card ι : ℝ))
    (A : ↥s → (ι → ℂ) → Matrix ι ι ℂ) (hA_meas : ∀ a, Measurable (A a))
    (hA_frob : ∀ a v, ‖A a v‖ ≤ CF * ∑ i, ‖v i‖ ^ 2) :
    let T : Ω → ℂ := fun ω ↦ ∑ a : ↥s, (p a.1 : ℂ) *
      (star (z a.1 ω) ⬝ᵥ (A a (z u ω) *ᵥ z a.1 ω) -
        (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * (A a (z u ω)).trace)
    MemLp T 4 P ∧
      ∫ ω, ‖T ω‖ ^ 4 ∂P ≤
        24 * (131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4) /
          (Fintype.card ι : ℝ) ^ 2 ∧
      ∫ ω, ‖T ω‖ ^ 2 ∂P ≤
        Real.sqrt (24 * (131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4)) /
          (Fintype.card ι : ℝ) := by
  classical
  dsimp only
  let N : ℝ := (Fintype.card ι : ℝ)
  let T : Ω → ℂ := fun ω ↦ ∑ a : ↥s, (p a.1 : ℂ) *
    (star (z a.1 ω) ⬝ᵥ (A a (z u ω) *ᵥ z a.1 ω) -
      (Complex.ofReal (Fintype.card ι : ℝ)⁻¹) * (A a (z u ω)).trace)
  change MemLp T 4 P ∧
    ∫ ω, ‖T ω‖ ^ 4 ∂P ≤
      24 * (131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4) /
        (Fintype.card ι : ℝ) ^ 2 ∧
    ∫ ω, ‖T ω‖ ^ 2 ∂P ≤
      Real.sqrt (24 * (131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4)) /
        (Fintype.card ι : ℝ)
  by_cases hN0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN0
    have hT0 : T = fun _ ↦ 0 := by ext ω; simp [T, dotProduct, Matrix.trace]
    rw [hT0]
    exact ⟨memLp_const 0, by simp, by simp⟩
  · have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    let z_u : Ω → ι → ℂ := z u
    let z_rem : Ω → (↥s → ι → ℂ) := fun ω a ↦ z a.1 ω
    have hz_u_meas : AEMeasurable z_u P := (hz u).aemeasurable
    have hz_rem_meas : AEMeasurable z_rem P :=
      aemeasurable_pi_iff.mpr fun a ↦ (hz a.1).aemeasurable
    have hind_pair : IndepFun z_u z_rem P := by
      have hfin := hindep.indepFun_finset₀ {u} s (Finset.disjoint_singleton_left.mpr hus)
        (fun a ↦ (hz a).aemeasurable)
      have heval : Measurable (fun g : ({u} : Finset α) → ι → ℂ ↦
          g ⟨u, Finset.mem_singleton_self u⟩) := measurable_pi_apply _
      exact hfin.comp heval measurable_id
    have hmap_prod : P.map (fun ω ↦ (z_u ω, z_rem ω)) = (P.map z_u).prod (P.map z_rem) :=
      hind_pair.map_prod_eq_prod_map_map hz_u_meas hz_rem_meas
    let μu : Measure (ι → ℂ) := P.map z_u
    let μr : Measure (↥s → ι → ℂ) := P.map z_rem
    have hμu_law : HasLaw (id : (ι → ℂ) → ι → ℂ) (properComplexGaussianMeasure (0 : ι → ℂ)
        ((Complex.ofReal N⁻¹) • (1 : Matrix ι ι ℂ))) μu :=
      ⟨aemeasurable_id, by rw [Measure.map_id]; exact (hz u).map_eq⟩
    have hμu_prob : IsProbabilityMeasure μu := inferInstance
    have hμr_prob : IsProbabilityMeasure μr := inferInstance
    have hy_law : ∀ a : ↥s, HasLaw (fun y : ↥s → ι → ℂ ↦ y a)
        (properComplexGaussianMeasure (0 : ι → ℂ) ((Complex.ofReal N⁻¹) • (1 : Matrix ι ι ℂ)))
          μr :=
      fun a ↦ by
        refine ⟨(measurable_pi_apply a).aemeasurable, ?_⟩
        rw [show μr = P.map z_rem from rfl,
          AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply a).aemeasurable hz_rem_meas]
        exact (hz a.1).map_eq
    have hy_indep : iIndepFun (fun a (y : ↥s → ι → ℂ) ↦ y a) μr := by
      have hind_sub : iIndepFun (fun (a : ↥s) ω ↦ z a.1 ω) P :=
        hindep.precomp Subtype.val_injective
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun t S hS ↦ ?_
      have hm_inter : MeasurableSet (⋂ a ∈ t, (fun y : ↥s → ι → ℂ ↦ y a) ⁻¹' S a) :=
        Finset.measurableSet_biInter t fun a ha ↦ (measurable_pi_apply a) (hS a ha)
      have hL : μr (⋂ a ∈ t, (fun y : ↥s → ι → ℂ ↦ y a) ⁻¹' S a) =
          P (⋂ a ∈ t, (fun ω ↦ z a.1 ω) ⁻¹' S a) := by
        rw [show μr = P.map z_rem from rfl, Measure.map_apply_of_aemeasurable hz_rem_meas hm_inter]
        congr 1; ext ω; simp [z_rem]
      have hR : ∏ a ∈ t, μr ((fun y : ↥s → ι → ℂ ↦ y a) ⁻¹' S a) =
          ∏ a ∈ t, P ((fun ω ↦ z a.1 ω) ⁻¹' S a) := by
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        rw [show μr = P.map z_rem from rfl,
          Measure.map_apply_of_aemeasurable hz_rem_meas ((measurable_pi_apply a) (hS a ha))]
        congr 1
      rw [hL, hR]
      exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_sub t hS
    let psi : (ι → ℂ) × (↥s → ι → ℂ) → ℂ := fun q ↦ ∑ a : ↥s, (p a.1 : ℂ) *
      (star (q.2 a) ⬝ᵥ (A a q.1 *ᵥ q.2 a) - (Complex.ofReal N⁻¹) * (A a q.1).trace)
    have hpsi_meas : Measurable psi := multiUserSum_psi_measurable N p A hA_meas
    have hphi_meas : Measurable (fun q ↦ ‖psi q‖ ^ 4) := hpsi_meas.norm.pow_const 4
    have hT_eq : T = fun ω ↦ psi (z_u ω, z_rem ω) := rfl
    obtain ⟨hphi_int_prod, hf1_int⟩ := multiUserSum_psi_integrable_prod hN_pos hμu_law hy_law p
      hp_nn hp_le hKp A hA_meas hA_frob
    have hT4_psi_int : Integrable (fun ω ↦ ‖psi (z_u ω, z_rem ω)‖ ^ 4) P :=
      (integrable_map_measure hphi_meas.aestronglyMeasurable
        (hz_u_meas.prodMk hz_rem_meas)).1 (by rwa [hmap_prod])
    have hT_mem4 : MemLp T 4 P := by
      rw [hT_eq]
      have hT_ae : AEStronglyMeasurable (fun ω ↦ psi (z_u ω, z_rem ω)) P :=
        hpsi_meas.aestronglyMeasurable.comp_aemeasurable (hz_u_meas.prodMk hz_rem_meas)
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hT_ae]
      have hfin := hT4_psi_int.hasFiniteIntegral
      simp_rw [ENNReal.toReal_ofNat, show ∀ ω, ‖psi (z_u ω, z_rem ω)‖ₑ ^ (4 : ℝ) =
          ‖‖psi (z_u ω, z_rem ω)‖ ^ 4‖ₑ from fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4),
          ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ofReal_norm]
        rfl]
      exact hfin
    have hslice : ∀ v : ι → ℂ, ∫ y, ‖psi (v, y)‖ ^ 4 ∂μr ≤
        ((131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4) / N ^ 2) *
          (∑ i : ι, ‖v i‖ ^ 2) ^ 4 := fun v ↦
      multiUserSum_slice_pow_four_le hN0 p hp_nn hp_le hKp hρ hcard hy_law hy_indep
        A hA_frob v
    have hT4_bd : ∫ ω, ‖T ω‖ ^ 4 ∂P ≤
        24 * (131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4) / N ^ 2 := by
      have h_int_eq : ∫ ω, ‖T ω‖ ^ 4 ∂P = ∫ q, ‖psi q‖ ^ 4 ∂(μu.prod μr) := by
        rw [hT_eq, ← integral_map (hz_u_meas.prodMk hz_rem_meas) hphi_meas.aestronglyMeasurable,
          hmap_prod]
      rw [h_int_eq, integral_prod _ hphi_int_prod]
      have hf1_c : Integrable (fun v : ι → ℂ ↦
          ((131392 * ρ * (Kp * CF) ^ 4 + 48 * ρ ^ 2 * (Kp * CF) ^ 4) / N ^ 2) *
            (∑ i : ι, ‖v i‖ ^ 2) ^ 4) μu :=
        hf1_int.const_mul _
      refine (integral_mono hphi_int_prod.integral_prod_left hf1_c hslice).trans ?_
      rw [integral_const_mul]
      have h24 : ∫ v : ι → ℂ, (∑ i : ι, ‖v i‖ ^ 2) ^ 4 ∂μu ≤ 24 :=
        integral_sum_norm_sq_pow_four_le hμu_law
      refine (mul_le_mul_of_nonneg_left h24 (by positivity)).trans_eq ?_
      ring
    refine ⟨hT_mem4, hT4_bd, ?_⟩
    have h2 := integral_norm_sq_le_sqrt_integral_norm_pow_four hT_mem4 hT4_bd
    refine h2.trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hN_pos.le]

end GaussianVectorMoments

end Papers.arxiv_2610_04776
