module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Panahi, Amirhossein Nazerian, Ali
   Pezeshki, "Dynamics to decision: A mathematical theory of Lyapunov spectra and decision
   boundaries in deep classifiers", arXiv:2609.39190 (v1), https://arxiv.org/abs/2609.39190v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Dynamical Framework, Proper-Loss Recovery, and Gaussian Class Models

Foundational definitions and preliminary results from Section 2 and Appendix A of
Panahi, Nazerian, and Pezeshki, *Dynamics to decision: A mathematical theory of Lyapunov
spectra and decision boundaries in deep classifiers* (`arXiv:2609.39190v1`).

## Main declarations

* `LayeredClassifier` — finite nonautonomous discrete dynamical model of a feed-forward
  classifier with hidden, logit, and probability endpoints (`eq:nonautonomous-system`).
* `rawExpansion`, `ftmleSpectrum`, `ftmle`, `hiddenExpansion`, `hiddenFTMLE`,
  `logitExpansion`, `logitFTMLE`, `probExpansion`, `probFTMLE` — raw singular-value
  expansions and depth-normalized finite-time maximum Lyapunov exponents.
* `IsStrictNormalFTMLEMax`, `IsStrictNormalFTMLEMin` — strict normal FTMLE ridge
  criteria (`def:normal-ridge`).
* `binaryBayesBoundary`, `activeBoundaryFacet`, `activeBoundary` — binary and multiclass
  active decision boundaries (`sec:statistical-setting`).
* `softmaxVec`, `softmaxCovMatrix`, `hasFDerivAt_softmaxVec` — softmax map and its
  positive-semidefinite covariance Jacobian $G(p) = \mathrm{diag}(p) - pp^\top$.
* `binarySqRisk_ge_self`, `binaryCrossEntropy_ge_self`, `brierRisk_ge_self`,
  `categoricalCrossEntropy_ge_self`, `pointwise_eq_of_ae_eq_of_pos_density`,
  `fderiv_eq_of_eqOn_open` — proper-loss uniqueness and pointwise recovery on open domains of
  positive density (`lem:proper-loss`).
* `EqualPriorGaussianModel`, `RegularSimplexGaussianModel`, `bayesPosterior` — equal-prior
  spherical and regular-simplex Gaussian classification models (`ass:gaussian`, `ass:cclass`),
  together with non-degenerate intended-domain instances.

## Source correspondence

* Section 2 (`sec:framework`, `eq:nonautonomous-system`, `def:normal-ridge`)
* Section 2.1 (`sec:statistical-setting`, `ass:learning`, `lem:proper-loss`, `ass:gaussian`,
  `ass:cclass`)
* Appendix A (`app:statistical-details`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_39190

/-! ### Finite nonautonomous discrete dynamical system and FTMLE -/

/-- A feed-forward classifier modeled as a finite nonautonomous discrete dynamical system
with `K` hidden propagation steps followed by a readout layer and a probability link. -/
structure LayeredClassifier (d K : ℕ) where
  /-- Width `d_k` at each hidden layer `k = 0, ..., K`. -/
  hiddenDim : ℕ → ℕ
  /-- Input width coincides with `d`. -/
  hiddenDim_zero : hiddenDim 0 = d
  /-- Dimension of the logit space. -/
  logitDim : ℕ
  /-- Dimension of the probability output space. -/
  probDim : ℕ
  /-- Nonlinear layer transition `F_k : ℝ^{d_k} → ℝ^{d_{k+1}}` for `0 ≤ k < K`. -/
  hiddenStep : (k : Fin K) →
    EuclideanSpace ℝ (Fin (hiddenDim k.1)) → EuclideanSpace ℝ (Fin (hiddenDim (k.1 + 1)))
  /-- Readout transformation `F_K : ℝ^{d_K} → ℝ^{d_{K+1}}`. -/
  readoutMap : EuclideanSpace ℝ (Fin (hiddenDim K)) → EuclideanSpace ℝ (Fin logitDim)
  /-- Probability link `F_{K+1} : ℝ^{d_{K+1}} → ℝ^{d_{K+2}}`. -/
  probLink : EuclideanSpace ℝ (Fin logitDim) → EuclideanSpace ℝ (Fin probDim)

/-- Cumulative hidden trajectory state `h_k(x)` for `k ≤ K`. -/
def LayeredClassifier.hiddenState {d K : ℕ} (c : LayeredClassifier d K) :
    (k : ℕ) → k ≤ K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (c.hiddenDim k))
  | 0, _, x => c.hiddenDim_zero.symm ▸ x
  | k + 1, hk, x =>
      c.hiddenStep ⟨k, Nat.lt_of_succ_le hk⟩ (c.hiddenState k (Nat.le_of_succ_le hk) x)

/-- Final hidden representation `h_θ(x) = h_K(x)`. -/
def LayeredClassifier.hiddenMap {d K : ℕ} (c : LayeredClassifier d K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (c.hiddenDim K)) :=
  c.hiddenState K le_rfl x

/-- Logit output `ℓ_θ(x) = F_K(h_K(x))`. -/
def LayeredClassifier.logitMap {d K : ℕ} (c : LayeredClassifier d K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin c.logitDim) :=
  c.readoutMap (c.hiddenMap x)

/-- Probability output `p_θ(x) = F_{K+1}(ℓ_θ(x))`. -/
def LayeredClassifier.probMap {d K : ℕ} (c : LayeredClassifier d K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin c.probDim) :=
  c.probLink (c.logitMap x)

@[simp]
lemma LayeredClassifier.hiddenState_zero {d K : ℕ} (c : LayeredClassifier d K)
    (x : EuclideanSpace ℝ (Fin d)) :
    c.hiddenState 0 (Nat.zero_le K) x = c.hiddenDim_zero.symm ▸ x := rfl

@[simp]
lemma LayeredClassifier.hiddenState_succ {d K : ℕ} (c : LayeredClassifier d K)
    {k : ℕ} (hk : k + 1 ≤ K) (x : EuclideanSpace ℝ (Fin d)) :
    c.hiddenState (k + 1) hk x =
      c.hiddenStep ⟨k, Nat.lt_of_succ_le hk⟩ (c.hiddenState k (Nat.le_of_succ_le hk) x) := rfl

section SingularSpectrum

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Raw expansion `Λ(J) = σ₁(J)` (leading singular value) of a Jacobian operator `J`. -/
def rawExpansion (J : E →L[ℝ] F) : ℝ :=
  (J : E →ₗ[ℝ] F).singularValues 0

/-- The `i`-th finite-time Lyapunov exponent `λ_{i}^{(k)}(J) = k⁻¹ log σ_i(J)` at depth `k`. -/
def ftmleSpectrum (k : ℕ) (J : E →L[ℝ] F) (i : ℕ) : ℝ :=
  (1 / (k : ℝ)) * Real.log ((J : E →ₗ[ℝ] F).singularValues i)

/-- The Finite-Time Maximum Lyapunov Exponent (FTMLE) `λ^{(k)}(J) = k⁻¹ log σ₁(J)`. -/
def ftmle (k : ℕ) (J : E →L[ℝ] F) : ℝ :=
  ftmleSpectrum k J 0

lemma rawExpansion_def (J : E →L[ℝ] F) :
    rawExpansion J = (J : E →ₗ[ℝ] F).singularValues 0 := rfl

lemma ftmle_def (k : ℕ) (J : E →L[ℝ] F) :
    ftmle k J = (1 / (k : ℝ)) * Real.log (rawExpansion J) := rfl

/-- Raw singular-value expansion is always nonnegative. -/
theorem rawExpansion_nonneg (J : E →L[ℝ] F) : 0 ≤ rawExpansion J :=
  (J : E →ₗ[ℝ] F).singularValues_nonneg 0

/-- The leading singular value `rawExpansion J` coincides with the operator norm `‖J‖`. -/
theorem rawExpansion_eq_opNorm (J : E →L[ℝ] F) : rawExpansion J = ‖J‖ := by
  apply le_antisymm
  · by_cases hE : Module.finrank ℝ E = 0
    · rw [rawExpansion_def, (J : E →ₗ[ℝ] F).singularValues_of_finrank_le (by omega)]
      exact norm_nonneg J
    · have h0 : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hE
      let i₀ : Fin (Module.finrank ℝ E) := ⟨0, h0⟩
      have hnorm := (J : E →ₗ[ℝ] F).norm_apply_rightSingularBasis i₀
      have hv1 : ‖(J : E →ₗ[ℝ] F).rightSingularBasis i₀‖ = 1 :=
        (J : E →ₗ[ℝ] F).rightSingularBasis.norm_eq_one i₀
      calc rawExpansion J
          = ‖J ((J : E →ₗ[ℝ] F).rightSingularBasis i₀)‖ := hnorm.symm
        _ ≤ ‖J‖ * ‖(J : E →ₗ[ℝ] F).rightSingularBasis i₀‖ := J.le_opNorm _
        _ = ‖J‖ := by rw [hv1, mul_one]
  · refine ContinuousLinearMap.opNorm_le_bound J (rawExpansion_nonneg J) fun x => ?_
    by_cases hE : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hE
      have hx : x = 0 := Subsingleton.elim _ _
      simp [hx]
    · set v := (J : E →ₗ[ℝ] F).rightSingularBasis
      have hsq : ‖J x‖ ^ 2 ≤ rawExpansion J ^ 2 * ‖x‖ ^ 2 := by
        have hrepr : J x = ∑ i, ⟪v i, x⟫ • J (v i) := by
          conv_lhs => rw [← v.sum_repr' x]
          simp [map_sum, map_smul]
        have hinner : ‖J x‖ ^ 2 =
            Finset.univ.sum fun i : Fin (Module.finrank ℝ E) =>
              ((J : E →ₗ[ℝ] F).singularValues i.1) ^ 2 * ⟪v i, x⟫ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hrepr, sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum, Finset.sum_eq_single i]
          · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
            have hvv : ⟪J (v i), J (v i)⟫ = ((J : E →ₗ[ℝ] F).singularValues i.1) ^ 2 := by
              simpa [v, OrthonormalBasis.inner_eq_one] using
                (J : E →ₗ[ℝ] F).inner_apply_rightSingularBasis i (v i)
            rw [hvv]
            ring
          · intro j _ hji
            simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
            have hvv : ⟪J (v i), J (v j)⟫ = 0 := by
              have h0 := (J : E →ₗ[ℝ] F).inner_apply_rightSingularBasis i (v j)
              change ⟪J (v i), J (v j)⟫ =
                ((J : E →ₗ[ℝ] F).singularValues i.1) ^ 2 * ⟪v i, v j⟫ at h0
              rw [orthonormal_iff_ite.mp v.orthonormal,
                ite_eq_right_iff.mpr fun h => absurd h hji.symm] at h0
              simpa using h0
            rw [hvv]
            ring
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hinner, ← v.sum_sq_norm_inner_right x, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hσ : (J : E →ₗ[ℝ] F).singularValues i.1 ≤ rawExpansion J :=
          (J : E →ₗ[ℝ] F).singularValues_antitone (Nat.zero_le i.1)
        have hσ2 : ((J : E →ₗ[ℝ] F).singularValues i.1) ^ 2 ≤ rawExpansion J ^ 2 :=
          pow_le_pow_left₀ ((J : E →ₗ[ℝ] F).singularValues_nonneg _) hσ 2
        simpa [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right hσ2 (sq_nonneg ⟪v i, x⟫)
      have hle : ‖J x‖ ≤ rawExpansion J * ‖x‖ := by
        have hnonneg : 0 ≤ rawExpansion J * ‖x‖ :=
          mul_nonneg (rawExpansion_nonneg J) (norm_nonneg x)
        rw [sq, sq] at hsq
        nlinarith [norm_nonneg (J x), hnonneg]
      exact hle

/-- Scaling a Jacobian by `c : ℝ` scales its raw expansion by `|c|`. -/
theorem rawExpansion_smul (c : ℝ) (J : E →L[ℝ] F) :
    rawExpansion (c • J) = |c| * rawExpansion J := by
  rw [rawExpansion_eq_opNorm, rawExpansion_eq_opNorm, norm_smul, Real.norm_eq_abs]

/-- Positive-depth FTMLE is strictly increasing in positive raw expansion. -/
theorem ftmle_lt_ftmle_of_rawExpansion_lt {k : ℕ} (hk : 0 < k) {J₁ J₂ : E →L[ℝ] F}
    (hpos : 0 < rawExpansion J₁) (hlt : rawExpansion J₁ < rawExpansion J₂) :
    ftmle k J₁ < ftmle k J₂ := by
  rw [ftmle_def, ftmle_def]
  have hk' : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hpos hlt) hk'

/-- Raw expansion at the hidden-representation endpoint `h_θ`. -/
def hiddenExpansion (h : E → F) (x : E) : ℝ :=
  rawExpansion (fderiv ℝ h x)

/-- Hidden-endpoint FTMLE `λ_H(x) = K⁻¹ log Λ_H(x)`. -/
def hiddenFTMLE (K : ℕ) (h : E → F) (x : E) : ℝ :=
  ftmle K (fderiv ℝ h x)

/-- Raw expansion at the logit endpoint `ℓ_θ`. -/
def logitExpansion (l : E → F) (x : E) : ℝ :=
  rawExpansion (fderiv ℝ l x)

/-- Logit-endpoint FTMLE `λ_ℓ(x) = (K + 1)⁻¹ log Λ_ℓ(x)`. -/
def logitFTMLE (K : ℕ) (l : E → F) (x : E) : ℝ :=
  ftmle (K + 1) (fderiv ℝ l x)

/-- Raw expansion at the probability endpoint `p_θ`. -/
def probExpansion (p : E → F) (x : E) : ℝ :=
  rawExpansion (fderiv ℝ p x)

/-- Probability-endpoint FTMLE `λ_p(x) = (K + 2)⁻¹ log Λ_p(x)`. -/
def probFTMLE (K : ℕ) (p : E → F) (x : E) : ℝ :=
  ftmle (K + 2) (fderiv ℝ p x)

end SingularSpectrum

/-! ### Normal FTMLE ridges and active decision boundaries -/

section RidgesAndBoundaries

/-- Strict normal FTMLE maximum at `x₀` along unit normal `n`: `t = 0` is a strict local
maximum of `t ↦ ftmleFn(x₀ + t • n)` (`def:normal-ridge`). -/
def IsStrictNormalFTMLEMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ftmleFn : E → ℝ) (x₀ n : E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, t ≠ 0 → ftmleFn (x₀ + t • n) < ftmleFn x₀

/-- Strict normal FTMLE minimum at `x₀` along unit normal `n`: `t = 0` is a strict local
minimum of `t ↦ ftmleFn(x₀ + t • n)`. -/
def IsStrictNormalFTMLEMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ftmleFn : E → ℝ) (x₀ n : E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, t ≠ 0 → ftmleFn x₀ < ftmleFn (x₀ + t • n)

/-- Binary Bayes decision boundary `B⋆ = {x | η(x) = 1/2}`. -/
def binaryBayesBoundary {E : Type*} (η : E → ℝ) : Set E :=
  {x | η x = 1 / 2}

/-- Smooth active pairwise Bayes facet `mathring{B}_{ij}⋆` where classes `i ≠ j` tie for the
unique maximum posterior probability (`sec:statistical-setting`). -/
def activeBoundaryFacet {E : Type*} {C : ℕ} (η : E → Fin C → ℝ) (i j : Fin C) : Set E :=
  {x | i ≠ j ∧ η x i = η x j ∧ ∀ m, m ≠ i → m ≠ j → η x m < η x i}

lemma activeBoundaryFacet_iff {E : Type*} {C : ℕ} (η : E → Fin C → ℝ) (i j : Fin C) (x : E) :
    x ∈ activeBoundaryFacet η i j ↔
      i ≠ j ∧ η x i = η x j ∧ ∀ m, m ≠ i → m ≠ j → η x m < η x i := Iff.rfl

/-- Full active multiclass Bayes decision boundary `B⋆ = ⋃_{i < j} mathring{B}_{ij}⋆`. -/
def activeBoundary {E : Type*} {C : ℕ} (η : E → Fin C → ℝ) : Set E :=
  ⋃ (i : Fin C) (j : Fin C) (_ : i < j), activeBoundaryFacet η i j

end RidgesAndBoundaries

/-! ### Multiclass softmax and its covariance Jacobian `G(p)` -/

section SoftmaxGeometry

/-- Multiclass softmax map `ℝ^C → ℝ^C` defined via canonical `Finset.softmax`. -/
def softmaxVec (C : ℕ) (ℓ : EuclideanSpace ℝ (Fin C)) : EuclideanSpace ℝ (Fin C) :=
  WithLp.toLp 2 (Finset.univ.softmax fun i => ℓ i)

@[simp]
lemma softmaxVec_apply {C : ℕ} (ℓ : EuclideanSpace ℝ (Fin C)) (i : Fin C) :
    softmaxVec C ℓ i = Finset.univ.softmax (fun j => ℓ j) i := rfl

/-- Every component of `softmaxVec C ℓ` is strictly positive. -/
theorem softmaxVec_pos {C : ℕ} (ℓ : EuclideanSpace ℝ (Fin C)) (i : Fin C) :
    0 < softmaxVec C ℓ i :=
  Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ _ i

/-- The components of `softmaxVec C ℓ` sum to `1` when `0 < C`. -/
theorem sum_softmaxVec {C : ℕ} [NeZero C] (ℓ : EuclideanSpace ℝ (Fin C)) :
    ∑ i : Fin C, softmaxVec C ℓ i = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- Log ratio of two softmax probabilities equals the difference of their logits. -/
theorem log_softmaxVec_div {C : ℕ} (ℓ : EuclideanSpace ℝ (Fin C)) (i j : Fin C) :
    Real.log (softmaxVec C ℓ i / softmaxVec C ℓ j) = ℓ i - ℓ j := by
  have hs : (Finset.univ : Finset (Fin C)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [Real.log_div (softmaxVec_pos ℓ i).ne' (softmaxVec_pos ℓ j).ne',
    softmaxVec_apply, softmaxVec_apply, Finset.log_softmax hs, Finset.log_softmax hs]
  ring

/-- Softmax covariance matrix `G(p) = diag(p) - p pᵀ` (`sec:statistical-setting`). -/
def softmaxCovMatrix (C : ℕ) (p : Fin C → ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

lemma softmaxCovMatrix_apply {C : ℕ} (p : Fin C → ℝ) (i j : Fin C) :
    softmaxCovMatrix C p i j = (if i = j then p i else 0) - p i * p j := by
  simp [softmaxCovMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `G(p)` is symmetric for every vector `p`. -/
theorem softmaxCovMatrix_isSymm {C : ℕ} (p : Fin C → ℝ) :
    (softmaxCovMatrix C p).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [softmaxCovMatrix_apply, h, h', mul_comm]

/-- `G(p) 1 = 0` whenever `∑ i, p i = 1`. -/
theorem softmaxCovMatrix_mulVec_one {C : ℕ} {p : Fin C → ℝ} (hp : ∑ i, p i = 1) :
    (softmaxCovMatrix C p).mulVec 1 = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, softmaxCovMatrix_apply, Pi.one_apply, mul_one,
    Finset.sum_sub_distrib, Pi.zero_apply, ← Finset.mul_sum, hp]
  have hdiag : (∑ x : Fin C, if i = x then p i else 0) = p i := by
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hji))
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  rw [hdiag, sub_self]

/-- Quadratic form `wᵀ G(p) w = ∑_i p_i w_i^2 - (∑_i p_i w_i)^2`. -/
theorem dotProduct_softmaxCovMatrix_mulVec {C : ℕ} (p w : Fin C → ℝ) :
    dotProduct w ((softmaxCovMatrix C p).mulVec w) =
      (∑ i, p i * w i ^ 2) - (∑ i, p i * w i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, softmaxCovMatrix_apply]
  have h1 : ∀ i : Fin C,
      w i * ∑ j : Fin C, ((if i = j then p i else 0) - p i * p j) * w j =
        (w i * ∑ j : Fin C, (if i = j then p i else 0) * w j) -
          (w i * ∑ j : Fin C, p i * p j * w j) := by
    intro i
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte]
    ring
  · rw [sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `G(p)` is positive semidefinite for every probability vector `p` on `Fin C`. -/
theorem softmaxCovMatrix_posSemidef {C : ℕ} {p : Fin C → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    (softmaxCovMatrix C p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨softmaxCovMatrix_isSymm p, fun w => ?_⟩
  simp only [star_trivial]
  rw [dotProduct_softmaxCovMatrix_mulVec]
  set μ : ℝ := ∑ i, p i * w i
  have hvar : 0 ≤ ∑ i, p i * (w i - μ) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp₀ i) (sq_nonneg _)
  have hexp : ∑ i, p i * (w i - μ) ^ 2 = (∑ i, p i * w i ^ 2) - μ ^ 2 := by
    calc ∑ i, p i * (w i - μ) ^ 2
        = ∑ i, (p i * w i ^ 2 - 2 * μ * (p i * w i) + μ ^ 2 * p i) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, p i * w i ^ 2) - 2 * μ * (∑ i, p i * w i) + μ ^ 2 * (∑ i, p i) := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i, p i * w i ^ 2) - μ ^ 2 := by
            rw [hp₁]
            dsimp [μ]
            ring
  linarith

/-- Fréchet derivative `D_ℓ softmax(ℓ) = G(softmax(ℓ))` (`sec:statistical-setting`). -/
theorem hasFDerivAt_softmaxVec {C : ℕ} (ℓ : EuclideanSpace ℝ (Fin C)) :
    HasFDerivAt (softmaxVec C)
      (softmaxCovMatrix C (softmaxVec C ℓ)).toEuclideanLin.toContinuousLinearMap ℓ := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    exact (Asymptotics.isLittleO_zero (fun h : EuclideanSpace ℝ (Fin 0) => h) (nhds 0)).congr'
      (Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _)
      (Filter.Eventually.of_forall fun _ => rfl)
  · have : NeZero C := ⟨hC.ne'⟩
    have hs : (Finset.univ : Finset (Fin C)).Nonempty := Finset.univ_nonempty
    let e : (Fin C → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin C) :=
      (WithLp.linearEquiv 2 ℝ (Fin C → ℝ)).symm.toContinuousLinearEquiv
    have hcomp : softmaxVec C =
        fun x => e (fun i => Real.exp (x i) / ∑ j : Fin C, Real.exp (x j)) := rfl
    rw [hcomp]
    let toFunCLM : EuclideanSpace ℝ (Fin C) →L[ℝ] (Fin C → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin C → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    let projCLM (j : Fin C) : EuclideanSpace ℝ (Fin C) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C => ℝ) j).comp toFunCLM
    have hproj (j : Fin C) :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin C) => x.ofLp j) (projCLM j) ℓ :=
      (projCLM j).hasFDerivAt
    have hcoord : ∀ i : Fin C, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin C) =>
        Real.exp (x i) / ∑ j : Fin C, Real.exp (x j))
        (∑ j : Fin C, softmaxCovMatrix C (softmaxVec C ℓ) i j • projCLM j) ℓ := by
      intro i
      have hnum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin C) => Real.exp (x.ofLp i))
          (Real.exp (ℓ i) • projCLM i) ℓ := by
        change HasFDerivAt (Real.exp ∘ fun x : EuclideanSpace ℝ (Fin C) => x.ofLp i)
          (Real.exp (ℓ i) • projCLM i) ℓ
        exact (Real.hasDerivAt_exp (ℓ i)).comp_hasFDerivAt ℓ (hproj i)
      have hden : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin C) => ∑ j : Fin C, Real.exp (x.ofLp j))
          (∑ j : Fin C, Real.exp (ℓ j) • projCLM j) ℓ :=
        HasFDerivAt.fun_sum fun j _ => by
          change HasFDerivAt (Real.exp ∘ fun x : EuclideanSpace ℝ (Fin C) => x.ofLp j)
            (Real.exp (ℓ j) • projCLM j) ℓ
          exact (Real.hasDerivAt_exp (ℓ j)).comp_hasFDerivAt ℓ (hproj j)
      set Z : ℝ := ∑ j : Fin C, Real.exp (ℓ j)
      have hZ : Z ≠ 0 := (Finset.sum_exp_pos hs fun j => ℓ j).ne'
      have hinv : HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin C) => (∑ j : Fin C, Real.exp (x.ofLp j))⁻¹)
          ((-(Z ^ 2)⁻¹) • ∑ j : Fin C, Real.exp (ℓ j) • projCLM j) ℓ := by
        change HasFDerivAt
          (Inv.inv ∘ fun x : EuclideanSpace ℝ (Fin C) => ∑ j : Fin C, Real.exp (x.ofLp j))
          ((-(Z ^ 2)⁻¹) • ∑ j : Fin C, Real.exp (ℓ j) • projCLM j) ℓ
        exact (hasDerivAt_inv hZ).comp_hasFDerivAt ℓ hden
      have hdiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin C) =>
          Real.exp (x.ofLp i) / ∑ j : Fin C, Real.exp (x.ofLp j))
          (Real.exp (ℓ i) • ((-(Z ^ 2)⁻¹) • ∑ j : Fin C, Real.exp (ℓ j) • projCLM j) +
            Z⁻¹ • (Real.exp (ℓ i) • projCLM i)) ℓ := by
        simp only [div_eq_mul_inv]
        exact HasFDerivAt.mul hnum hinv
      refine hdiv.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, sum_apply,
        projCLM, toFunCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
        smul_eq_mul, softmaxCovMatrix_apply, softmaxVec_apply, Finset.softmax_apply]
      change Real.exp (ℓ i) * (-(Z ^ 2)⁻¹ * ∑ j : Fin C, Real.exp (ℓ j) * v j) +
          Z⁻¹ * (Real.exp (ℓ i) * v i) =
        ∑ j : Fin C, ((if i = j then Real.exp (ℓ i) / Z else 0) -
          (Real.exp (ℓ i) / Z) * (Real.exp (ℓ j) / Z)) * v j
      simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have hsum : ∑ j : Fin C, Real.exp (ℓ i) / Z * (Real.exp (ℓ j) / Z) * v j =
          (Real.exp (ℓ i) * ∑ j : Fin C, Real.exp (ℓ j) * v j) / Z ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hZ]
      rw [hsum]
      field_simp [hZ]
      ring
    have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin C) =>
        fun i => Real.exp (x i) / ∑ j : Fin C, Real.exp (x j))
        (ContinuousLinearMap.pi fun i =>
          ∑ j : Fin C, softmaxCovMatrix C (softmaxVec C ℓ) i j • projCLM j) ℓ :=
      hasFDerivAt_pi.mpr hcoord
    refine (e.hasFDerivAt.comp ℓ hpi).congr_fderiv ?_
    ext v i
    have hsoft : (softmaxVec C ℓ).ofLp =
        fun i => Real.exp (ℓ.ofLp i) / ∑ j : Fin C, Real.exp (ℓ.ofLp j) := rfl
    simp [e, projCLM, toFunCLM, Matrix.mulVec, dotProduct, hsoft]

end SoftmaxGeometry

/-! ### Proper losses and pointwise recovery (`lem:proper-loss`, Appendix A) -/

section ProperLossRecovery

/-- Binary conditional squared probability risk `η (1 - p)^2 + (1 - η) p^2`. -/
def binarySqRisk (η p : ℝ) : ℝ :=
  η * (1 - p) ^ 2 + (1 - η) * p ^ 2

/-- Identity `binarySqRisk η p = η (1 - η) + (p - η)^2` (`app:statistical-details`). -/
theorem binarySqRisk_eq (η p : ℝ) :
    binarySqRisk η p = η * (1 - η) + (p - η) ^ 2 := by
  unfold binarySqRisk
  ring

/-- Binary squared probability risk is uniquely minimized at `p = η`. -/
theorem binarySqRisk_ge_self (η p : ℝ) : binarySqRisk η η ≤ binarySqRisk η p := by
  rw [binarySqRisk_eq, binarySqRisk_eq]
  linarith [sq_nonneg (p - η)]

theorem binarySqRisk_eq_self_iff (η p : ℝ) :
    binarySqRisk η p = binarySqRisk η η ↔ p = η := by
  rw [binarySqRisk_eq, binarySqRisk_eq]
  constructor
  · intro h
    have hsq : (p - η) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    rfl

/-- Binary conditional cross-entropy `-η log p - (1 - η) log (1 - p)`. -/
def binaryCrossEntropy (η p : ℝ) : ℝ :=
  -η * Real.log p - (1 - η) * Real.log (1 - p)

/-- Gibbs' inequality for binary cross-entropy: minimized uniquely at `p = η` on `(0, 1)`. -/
theorem binaryCrossEntropy_ge_self {η p : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    binaryCrossEntropy η η ≤ binaryCrossEntropy η p := by
  have h1 : Real.log (p / η) ≤ p / η - 1 := Real.log_le_sub_one_of_pos (div_pos hp₀ hη₀)
  have h2 : Real.log ((1 - p) / (1 - η)) ≤ (1 - p) / (1 - η) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp₁) (sub_pos.mpr hη₁))
  rw [Real.log_div hp₀.ne' hη₀.ne'] at h1
  rw [Real.log_div (sub_pos.mpr hp₁).ne' (sub_pos.mpr hη₁).ne'] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 hη₀.le
  have hm2 := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hη₁).le
  have hs1 : η * (p / η - 1) = p - η := by field_simp [hη₀.ne']
  have hs2 : (1 - η) * ((1 - p) / (1 - η) - 1) = η - p := by
    field_simp [(sub_pos.mpr hη₁).ne']
    ring
  unfold binaryCrossEntropy
  linarith

theorem binaryCrossEntropy_eq_self_iff {η p : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    binaryCrossEntropy η p = binaryCrossEntropy η η ↔ p = η := by
  constructor
  · intro heq
    by_contra hne
    have hdiv : p / η ≠ 1 := fun h => hne ((div_eq_one_iff_eq hη₀.ne').mp h)
    have hlt : Real.log (p / η) < p / η - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hp₀ hη₀) hdiv
    have h2 : Real.log ((1 - p) / (1 - η)) ≤ (1 - p) / (1 - η) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp₁) (sub_pos.mpr hη₁))
    rw [Real.log_div hp₀.ne' hη₀.ne'] at hlt
    rw [Real.log_div (sub_pos.mpr hp₁).ne' (sub_pos.mpr hη₁).ne'] at h2
    have hm1 := mul_lt_mul_of_pos_left hlt hη₀
    have hm2 := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hη₁).le
    have hs1 : η * (p / η - 1) = p - η := by field_simp [hη₀.ne']
    have hs2 : (1 - η) * ((1 - p) / (1 - η) - 1) = η - p := by
      field_simp [(sub_pos.mpr hη₁).ne']
      ring
    unfold binaryCrossEntropy at heq
    linarith
  · rintro rfl
    rfl

/-- Conditional multiclass Brier risk `𝔼[‖e_Y - p‖₂² | X = x]`. -/
def brierRisk {C : ℕ} (η p : Fin C → ℝ) : ℝ :=
  ∑ y : Fin C, η y * ∑ j : Fin C, ((if j = y then (1 : ℝ) else 0) - p j) ^ 2

/-- Identity `brierRisk η p = 1 - ∑ j, η j ^ 2 + ∑ j, (p j - η j) ^ 2`
(`app:statistical-details`). -/
theorem brierRisk_eq {C : ℕ} {η : Fin C → ℝ} (hη : ∑ y, η y = 1) (p : Fin C → ℝ) :
    brierRisk η p = 1 - (∑ j, η j ^ 2) + ∑ j, (p j - η j) ^ 2 := by
  unfold brierRisk
  have hinner : ∀ y : Fin C,
      (∑ j : Fin C, ((if j = y then (1 : ℝ) else 0) - p j) ^ 2) =
        1 - 2 * p y + ∑ j : Fin C, p j ^ 2 := by
    intro y
    calc ∑ j : Fin C, ((if j = y then (1 : ℝ) else 0) - p j) ^ 2
        = ∑ j : Fin C, ((if j = y then (1 : ℝ) else 0) -
            2 * (if j = y then (1 : ℝ) else 0) * p j + p j ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = (∑ j : Fin C, if j = y then (1 : ℝ) else 0) -
            (∑ j : Fin C, 2 * (if j = y then (1 : ℝ) else 0) * p j) + ∑ j : Fin C, p j ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 1 - 2 * p y + ∑ j : Fin C, p j ^ 2 := by
          rw [Finset.sum_ite_eq']
          have h2 : (∑ j : Fin C, 2 * (if j = y then (1 : ℝ) else 0) * p j) = 2 * p y := by
            rw [Finset.sum_eq_single y (fun j _ hjy => by simp [hjy])
              (fun h => absurd (Finset.mem_univ y) h)]
            simp
          rw [h2, ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ y) h]
  simp only [hinner, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hη, one_mul, mul_one]
  have hquad : ∑ j : Fin C, (p j - η j) ^ 2 =
      (∑ j, p j ^ 2) - 2 * (∑ j, η j * p j) + ∑ j, η j ^ 2 := by
    calc ∑ j : Fin C, (p j - η j) ^ 2
        = ∑ j : Fin C, (p j ^ 2 - 2 * (η j * p j) + η j ^ 2) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j, p j ^ 2) - 2 * (∑ j, η j * p j) + ∑ j, η j ^ 2 := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcross : ∑ x : Fin C, η x * (2 * p x) = 2 * ∑ x : Fin C, η x * p x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  linarith

/-- Multiclass Brier risk is uniquely minimized at `p = η`. -/
theorem brierRisk_ge_self {C : ℕ} {η : Fin C → ℝ} (hη : ∑ y, η y = 1) (p : Fin C → ℝ) :
    brierRisk η η ≤ brierRisk η p := by
  rw [brierRisk_eq hη, brierRisk_eq hη]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  have hnn : 0 ≤ ∑ j, (p j - η j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

theorem brierRisk_eq_self_iff {C : ℕ} {η : Fin C → ℝ} (hη : ∑ y, η y = 1) (p : Fin C → ℝ) :
    brierRisk η p = brierRisk η η ↔ p = η := by
  rw [brierRisk_eq hη, brierRisk_eq hη]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  constructor
  · intro h
    have hsum : ∑ j, (p j - η j) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at hsum
    ext j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum j (Finset.mem_univ j)))
  · rintro rfl
    simp

/-- Conditional categorical cross-entropy `-∑_i η_i log p_i`. -/
def categoricalCrossEntropy {C : ℕ} (η p : Fin C → ℝ) : ℝ :=
  -∑ i : Fin C, η i * Real.log (p i)

/-- Excess categorical cross-entropy equals discrete Kullback-Leibler divergence
`D_KL(η ‖ p)` (`app:statistical-details`). -/
theorem categoricalCrossEntropy_sub_self_eq_discreteKLDiv {C : ℕ} {η p : Fin C → ℝ}
    (hη : ∀ i, 0 < η i) (hp : ∀ i, 0 < p i) :
    categoricalCrossEntropy η p - categoricalCrossEntropy η η =
      InformationTheory.discreteKLDiv η p := by
  rw [InformationTheory.discreteKLDiv_eq_sum]
  unfold categoricalCrossEntropy
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (hη i).ne' (hp i).ne']
  ring

/-- Categorical cross-entropy is minimized at `p = η` on the probability simplex. -/
theorem categoricalCrossEntropy_ge_self {C : ℕ} {η p : Fin C → ℝ}
    (hη₀ : ∀ i, 0 < η i) (hp₀ : ∀ i, 0 < p i)
    (hη₁ : ∑ i, η i = 1) (hp₁ : ∑ i, p i = 1) :
    categoricalCrossEntropy η η ≤ categoricalCrossEntropy η p := by
  have hkl := InformationTheory.discreteKLDiv_nonneg
    (fun i => (hη₀ i).le) (fun i => (hp₀ i).le) hη₁ hp₁ (fun i h => absurd h (hp₀ i).ne')
  linarith [categoricalCrossEntropy_sub_self_eq_discreteKLDiv hη₀ hp₀]

/-- Strict uniqueness of the minimizer `p = η` for categorical cross-entropy on the positive
simplex (`lem:proper-loss`). -/
theorem categoricalCrossEntropy_eq_self_iff {C : ℕ} {η p : Fin C → ℝ}
    (hη₀ : ∀ i, 0 < η i) (hp₀ : ∀ i, 0 < p i)
    (hη₁ : ∑ i, η i = 1) (hp₁ : ∑ i, p i = 1) :
    categoricalCrossEntropy η p = categoricalCrossEntropy η η ↔ p = η := by
  constructor
  · intro heq
    have hle : ∀ i : Fin C, η i * Real.log (p i / η i) ≤ η i * (p i / η i - 1) := fun i =>
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp₀ i) (hη₀ i))) (hη₀ i).le
    have hterm : ∀ i : Fin C, η i * (p i / η i - 1) = p i - η i := fun i => by
      field_simp [(hη₀ i).ne']
    have hsum_zero : ∑ i : Fin C, η i * (p i / η i - 1 - Real.log (p i / η i)) = 0 := by
      have h1 : ∑ i : Fin C, η i * Real.log (p i / η i) = 0 := by
        have hkl := categoricalCrossEntropy_sub_self_eq_discreteKLDiv hη₀ hp₀
        rw [heq, sub_self, InformationTheory.discreteKLDiv_eq_sum] at hkl
        have hneg : ∑ i : Fin C, η i * Real.log (p i / η i) =
            -∑ i : Fin C, η i * Real.log (η i / p i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.log_div (hp₀ i).ne' (hη₀ i).ne', Real.log_div (hη₀ i).ne' (hp₀ i).ne']
          ring
        linarith
      calc ∑ i : Fin C, η i * (p i / η i - 1 - Real.log (p i / η i))
          = (∑ i : Fin C, η i * (p i / η i - 1)) - ∑ i : Fin C, η i * Real.log (p i / η i) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
        _ = (∑ i : Fin C, (p i - η i)) - 0 := by simp_rw [hterm, h1]
        _ = (∑ i : Fin C, p i) - (∑ i : Fin C, η i) := by rw [Finset.sum_sub_distrib, sub_zero]
        _ = 0 := by rw [hp₁, hη₁, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hη₀ i).le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (hp₀ i) (hη₀ i))))]
      at hsum_zero
    ext i
    have hi := (mul_eq_zero.mp (hsum_zero i (Finset.mem_univ i))).resolve_left (hη₀ i).ne'
    have hlog_eq : Real.log (p i / η i) = p i / η i - 1 := by linarith
    by_contra hne
    have hdiv : p i / η i ≠ 1 := fun h => hne ((div_eq_one_iff_eq (hη₀ i).ne').mp h)
    exact (Real.log_lt_sub_one_of_pos (div_pos (hp₀ i) (hη₀ i)) hdiv).ne hlog_eq
  · rintro rfl
    rfl

/-- Pointwise recovery on an open domain `U` of positive density (`lem:proper-loss`):
two continuous maps agreeing almost everywhere under a positive density agree pointwise on `U`. -/
theorem pointwise_eq_of_ae_eq_of_pos_density {d : ℕ} {F : Type*}
    [TopologicalSpace F] [T2Space F]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {p η : EuclideanSpace ℝ (Fin d) → F}
    (hp : ContinuousOn p U) (hη : ContinuousOn η U)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ)
    (hρ_pos : ∀ x ∈ U, 0 < ρ x)
    (hae : p =ᵐ[volume.withDensity (fun x => ENNReal.ofReal (ρ x))] η) :
    ∀ x ∈ U, p x = η x := by
  intro x hx
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hxV₂, hdisj⟩ := t2_separation hne
  obtain ⟨W₁, hW₁_open, hxW₁, hW₁_sub⟩ := continuousOn_iff.mp hp x hx V₁ hV₁ hxV₁
  obtain ⟨W₂, hW₂_open, hxW₂, hW₂_sub⟩ := continuousOn_iff.mp hη x hx V₂ hV₂ hxV₂
  set S : Set (EuclideanSpace ℝ (Fin d)) := U ∩ W₁ ∩ W₂
  have hS_open : IsOpen S := (hU.inter hW₁_open).inter hW₂_open
  have hxS : x ∈ S := ⟨⟨hx, hxW₁⟩, hxW₂⟩
  have hvol_pos : 0 < volume S := hS_open.measure_pos volume ⟨x, hxS⟩
  have hdens_pos : 0 < volume.withDensity (fun z => ENNReal.ofReal (ρ z)) S := by
    rw [withDensity_apply _ hS_open.measurableSet]
    refine (lintegral_pos_iff_support hρ_meas.ennreal_ofReal).mpr ?_
    have hsub : S ⊆ Function.support (fun z => ENNReal.ofReal (ρ z)) := by
      intro z hz
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hρ_pos z hz.1.1
    calc 0 < volume S := hvol_pos
      _ = (volume.restrict S) S := (Measure.restrict_apply_self volume S).symm
      _ ≤ (volume.restrict S) (Function.support fun z => ENNReal.ofReal (ρ z)) :=
          measure_mono hsub
  have hzero : volume.withDensity (fun z => ENNReal.ofReal (ρ z)) S = 0 := by
    rw [← Measure.restrict_apply_univ]
    have hfalse : ∀ᵐ z ∂(volume.withDensity (fun z => ENNReal.ofReal (ρ z))).restrict S, False := by
      rw [ae_restrict_iff' hS_open.measurableSet]
      filter_upwards [hae] with z hz hzS
      have hpz : p z ∈ V₁ := hW₁_sub ⟨hzS.1.2, hzS.1.1⟩
      have hηz : η z ∈ V₂ := hW₂_sub ⟨hzS.2, hzS.1.1⟩
      have hmem : p z ∈ V₁ ∩ V₂ := ⟨hpz, hz ▸ hηz⟩
      exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
    exact measure_mono_null (fun z _ => (Set.mem_compl_iff _ _).mpr id) hfalse
  exact hdens_pos.ne' hzero

/-- Differentiable pointwise recovery: if `p` and `η` agree on an open set `U`, their
Fréchet derivatives agree everywhere on `U` (`lem:proper-loss`). -/
theorem fderiv_eq_of_eqOn_open {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {p η : EuclideanSpace ℝ (Fin d) → F}
    (heq : Set.EqOn p η U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    fderiv ℝ p x = fderiv ℝ η x :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq)

end ProperLossRecovery

/-! ### Equal-prior spherical and regular-simplex Gaussian models (`ass:gaussian`, `ass:cclass`) -/

section GaussianModels

/-- Equal-prior spherical Gaussian classification model (`ass:gaussian`):
`C ≥ 2`, `σ > 0`, distinct means `μ_0, ..., μ_{C-1} ∈ ℝ^d`, `ℙ(Y = i) = 1/C`, and
`X | Y = i ~ N(μ_i, σ² I_d)`. -/
structure EqualPriorGaussianModel (C d : ℕ) where
  /-- At least two classes. -/
  two_le_classes : 2 ≤ C
  /-- Common isotropic standard deviation `σ > 0`. -/
  sigma : ℝ
  /-- Positivity of `σ`. -/
  sigma_pos : 0 < sigma
  /-- Class means `μ_0, ..., μ_{C-1} ∈ ℝ^d`. -/
  means : Fin C → EuclideanSpace ℝ (Fin d)
  /-- Distinctness of the class means. -/
  means_injective : Function.Injective means

theorem EqualPriorGaussianModel.classes_pos {C d : ℕ} (m : EqualPriorGaussianModel C d) :
    0 < C := by
  have := m.two_le_classes
  omega

/-- Isotropic Gaussian class-conditional density `f_{X|Y=i}(x)` on `ℝ^d`. -/
def EqualPriorGaussianModel.classCondDensity {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (i : Fin C) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (m.means i) ((m.sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x

lemma EqualPriorGaussianModel.classCondDensity_apply {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (i : Fin C) (x : EuclideanSpace ℝ (Fin d)) :
    m.classCondDensity i x = TauCeti.Probability.multivariateGaussianPDFReal
      (m.means i) ((m.sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := rfl

/-- Equal-prior Gaussian mixture density `f_X(x) = C⁻¹ ∑_i f_{X|Y=i}(x)`. -/
def EqualPriorGaussianModel.mixtureDensity {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (C : ℝ)) * ∑ i : Fin C, m.classCondDensity i x

lemma EqualPriorGaussianModel.mixtureDensity_apply {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) :
    m.mixtureDensity x = (1 / (C : ℝ)) * ∑ i : Fin C, m.classCondDensity i x := rfl

/-- Bayes posterior `η_i(x) = ℙ(Y = i | X = x)` under equal priors. -/
def EqualPriorGaussianModel.bayesPosterior {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin C) : ℝ :=
  ((1 / (C : ℝ)) * m.classCondDensity i x) / m.mixtureDensity x

lemma EqualPriorGaussianModel.bayesPosterior_apply {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin C) :
    m.bayesPosterior x i = ((1 / (C : ℝ)) * m.classCondDensity i x) / m.mixtureDensity x := rfl

theorem EqualPriorGaussianModel.classCondDensity_pos {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (i : Fin C) (x : EuclideanSpace ℝ (Fin d)) :
    0 < m.classCondDensity i x := by
  unfold EqualPriorGaussianModel.classCondDensity
  refine TauCeti.Probability.multivariateGaussianPDFReal_pos ?_ _ _
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_pos (sq_pos_of_pos m.sigma_pos) _

theorem EqualPriorGaussianModel.mixtureDensity_pos {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < m.mixtureDensity x := by
  unfold EqualPriorGaussianModel.mixtureDensity
  have hC : (0 : ℝ) < C := Nat.cast_pos.mpr m.classes_pos
  have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp m.classes_pos
  refine mul_pos (one_div_pos.mpr hC) ?_
  exact Finset.sum_pos (fun i _ => m.classCondDensity_pos i x) Finset.univ_nonempty

theorem EqualPriorGaussianModel.bayesPosterior_pos {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin C) :
    0 < m.bayesPosterior x i := by
  unfold EqualPriorGaussianModel.bayesPosterior
  have hC : (0 : ℝ) < C := Nat.cast_pos.mpr m.classes_pos
  exact div_pos (mul_pos (one_div_pos.mpr hC) (m.classCondDensity_pos i x)) (m.mixtureDensity_pos x)

theorem EqualPriorGaussianModel.sum_bayesPosterior {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin C, m.bayesPosterior x i = 1 := by
  unfold EqualPriorGaussianModel.bayesPosterior EqualPriorGaussianModel.mixtureDensity
  rw [← Finset.sum_div, ← Finset.mul_sum]
  exact div_self (m.mixtureDensity_pos x).ne'

/-- `C`-class regular-simplex Gaussian model (`ass:cclass`): centered means `ν_i = μ_i - c`
form a regular `(C - 1)`-simplex of radius `ρ > 0` in `ℝ^d` (`C ≥ 3`, `d ≥ C - 1`). -/
structure RegularSimplexGaussianModel (C d : ℕ) extends EqualPriorGaussianModel C d where
  /-- At least three classes. -/
  three_le_classes : 3 ≤ C
  /-- Ambient dimension accommodates the `(C - 1)`-simplex. -/
  dim_ge : C - 1 ≤ d
  /-- Simplex radius `ρ > 0`. -/
  radius : ℝ
  /-- Positivity of `ρ`. -/
  radius_pos : 0 < radius
  /-- Centered means sum to zero: `∑_i ν_i = 0`. -/
  sum_centered : ∑ i : Fin C, (means i - ((1 / (C : ℝ)) • ∑ j : Fin C, means j)) = 0
  /-- Equal squared norm `‖ν_i‖² = ρ²`. -/
  norm_sq_centered : ∀ i : Fin C,
    ‖means i - ((1 / (C : ℝ)) • ∑ j : Fin C, means j)‖ ^ 2 = radius ^ 2
  /-- Constant pairwise inner product `⟪ν_i, ν_j⟫ = -ρ² / (C - 1)` for `i ≠ j`. -/
  inner_centered_of_ne : ∀ i j : Fin C, i ≠ j →
    inner ℝ (means i - ((1 / (C : ℝ)) • ∑ k : Fin C, means k))
      (means j - ((1 / (C : ℝ)) • ∑ k : Fin C, means k)) = -(radius ^ 2 / ((C : ℝ) - 1))

/-- Mean centroid `c = C⁻¹ ∑_i μ_i`. -/
def RegularSimplexGaussianModel.center {C d : ℕ} (m : RegularSimplexGaussianModel C d) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (C : ℝ)) • ∑ j : Fin C, m.means j

/-- Centered class mean `ν_i = μ_i - c`. -/
def RegularSimplexGaussianModel.nu {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    (i : Fin C) : EuclideanSpace ℝ (Fin d) :=
  m.means i - m.center

lemma RegularSimplexGaussianModel.nu_def {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    (i : Fin C) : m.nu i = m.means i - m.center := rfl

/-- Common pairwise distance `d_μ = ρ √(2C / (C - 1))` (`ass:cclass`). -/
def RegularSimplexGaussianModel.pairwiseDist {C d : ℕ} (m : RegularSimplexGaussianModel C d) : ℝ :=
  m.radius * Real.sqrt (2 * (C : ℝ) / ((C : ℝ) - 1))

lemma RegularSimplexGaussianModel.pairwiseDist_def {C d : ℕ} (m : RegularSimplexGaussianModel C d) :
    m.pairwiseDist = m.radius * Real.sqrt (2 * (C : ℝ) / ((C : ℝ) - 1)) := rfl

/-- Unit pairwise boundary normal `n_{ij} = (ν_i - ν_j) / d_μ` (`ass:cclass`). -/
def RegularSimplexGaussianModel.pairwiseNormal {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    (i j : Fin C) : EuclideanSpace ℝ (Fin d) :=
  (m.pairwiseDist)⁻¹ • (m.nu i - m.nu j)

lemma RegularSimplexGaussianModel.pairwiseNormal_def {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    (i j : Fin C) : m.pairwiseNormal i j = (m.pairwiseDist)⁻¹ • (m.nu i - m.nu j) := rfl

/-- Signed pairwise coordinate `r_{ij}(x) = ⟪n_{ij}, x - c⟫` (`ass:cclass`). -/
def RegularSimplexGaussianModel.signedCoord {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    (i j : Fin C) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪m.pairwiseNormal i j, x - m.center⟫

lemma RegularSimplexGaussianModel.signedCoord_def {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    (i j : Fin C) (x : EuclideanSpace ℝ (Fin d)) :
    m.signedCoord i j x = ⟪m.pairwiseNormal i j, x - m.center⟫ := rfl

/-! ### Non-degenerate intended-domain instances -/

/-- Non-degenerate 2D binary Gaussian model with `μ₀ = (-1, 0)`, `μ₁ = (1, 0)`, `σ = 1`. -/
def exampleBinaryGaussianModel : EqualPriorGaussianModel 2 2 where
  two_le_classes := le_rfl
  sigma := 1
  sigma_pos := zero_lt_one
  means := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
  means_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij
      norm_num at h0
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij
      norm_num at h0
    · rfl

/-- Non-degenerate 2D three-class regular-simplex Gaussian model with unit radius `ρ = 1`
and equilateral triangle vertices `(1, 0)`, `(-1/2, √3/2)`, `(-1/2, -√3/2)`. -/
def exampleThreeClassSimplexModel : RegularSimplexGaussianModel 3 2 where
  two_le_classes := by omega
  three_le_classes := le_rfl
  dim_ge := by omega
  sigma := 1
  sigma_pos := zero_lt_one
  radius := 1
  radius_pos := zero_lt_one
  means := ![
    WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2],
    WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)]
  ]
  means_injective := by
    intro i j hij
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij; norm_num at h0
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij; norm_num at h0
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij; norm_num at h0
    · rfl
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hij; simp at h1; linarith
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij; norm_num at h0
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hij; simp at h1; linarith
    · rfl
  sum_centered := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three]
  norm_sq_centered := by
    intro i
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcenter : ((1 / ((3 : ℕ) : ℝ)) • ∑ j : Fin 3,
        (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2],
          WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)]] :
            Fin 3 → EuclideanSpace ℝ (Fin 2)) j) = 0 := by
      ext k
      fin_cases k <;> simp [Fin.sum_univ_three]; ring
    rw [hcenter, sub_zero, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [Fin.sum_univ_two] <;> linarith
  inner_centered_of_ne := by
    intro i j hij
    have hcenter : ((1 / ((3 : ℕ) : ℝ)) • ∑ j : Fin 3,
        (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2],
          WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)]] :
            Fin 3 → EuclideanSpace ℝ (Fin 2)) j) = 0 := by
      ext k
      fin_cases k <;> simp [Fin.sum_univ_three]; ring
    rw [hcenter, sub_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, star_trivial, Matrix.dotProduct_cons, Matrix.head_cons,
        Matrix.tail_cons, Matrix.dotProduct_of_isEmpty, add_zero]
      norm_num
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.reduceFinMk,
        Matrix.cons_val, star_trivial, Matrix.dotProduct_cons, Matrix.head_cons,
        Matrix.tail_cons, Matrix.dotProduct_of_isEmpty, add_zero]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.zero_eta, star_trivial, Matrix.dotProduct_cons, Matrix.head_cons,
        Matrix.tail_cons, Matrix.dotProduct_of_isEmpty, add_zero]
      norm_num
    · exact absurd rfl hij
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.reduceFinMk, Matrix.cons_val, star_trivial, Matrix.dotProduct_cons, Matrix.head_cons,
        Matrix.tail_cons, Matrix.dotProduct_of_isEmpty, add_zero]
      norm_num
      linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, star_trivial, Matrix.dotProduct_cons, Matrix.head_cons,
        Matrix.tail_cons, Matrix.dotProduct_of_isEmpty, add_zero]
      norm_num
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero, star_trivial, Matrix.dotProduct_cons,
        Matrix.head_cons, Matrix.tail_cons, Matrix.dotProduct_of_isEmpty, add_zero]
      norm_num
      linarith
    · exact absurd rfl hij

end GaussianModels

end Papers.arxiv_2609_39190
