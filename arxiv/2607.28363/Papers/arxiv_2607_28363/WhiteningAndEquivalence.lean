module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Low-Pathwidth GRAND:
   Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise",
   arXiv:2607.28363, https://arxiv.org/abs/2607.28363v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Analysis.Toeplitz.PosSemidef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2607_28363.GaussMarkovModel
public import Papers.arxiv_2607_28363.ModelMetric

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Triangular


/-!
# Banded Cholesky Whitening, Precision Modification, and Finite-Block Metric Equivalence

Formalizes precision-matrix modification and symmetrization invariance, the banded Cholesky
whitening representation, finite-block linear Gaussian metric equivalence, the causal two-tap
intersymbol-interference (ISI) channel and its boundary non-equivalence with stationary AR(1)
Gauss–Markov precision matrices, and the block-product Gaussian approximation metric
(`arXiv:2607.28363v1`) under standard Lean axioms.

## Main declarations
- `bandTruncate`, `modifiedPrecision`, `relativeSpectralPerturbation`
- `modifiedPrecision_posDef_of_posSemidef`, `modifiedPrecision_posDef_of_posDef`,
  `dotProduct_mulVec_symPart`, `quadEnergy_symPart`,
  `candidateEnergy_symPart`, `candidateEnergy_eq_zero_add_quadMetric_symPart`
- `quadEnergy_choleskyUpper`, `map_choleskyUpper_multivariateGaussian_zero`,
  `map_choleskyUpper_multivariateGaussian_bpskMod`,
  `choleskyUpper_upper_bandwidth_le`, `choleskyUpper_mulVec_eq_banded_sum`,
  `banded_cholesky_whitening_representation`, `exists_banded_posDef_not_toeplitz_cholesky`
- `linearChannelPrec`, `linearChannelObs`, `linearChannelOffset`, `linearChannelPrec_posDef`,
  `linear_gaussian_metric_equivalence`, `areOrderEquivalent_linear_gaussian`
- `twoTapISIMatrix`, `isi_metric_equivalence`, `causalTwoTapMatrix`,
  `not_exists_gmPrec_eq_linearChannelPrec_causalTwoTap`
- `blockIndex`, `extractBlock`, `extractPrincipalBlock`, `blockProductEnergy`,
  `blockProductEnergy_smul_one`, `extractPrincipalBlock_gmCov_inv_ne_of_two_le`,
  `extractPrincipalBlock_gmCov_four_inv_ne`, `whitening_equivalence_benchmark_witness`

## Source correspondence
- Exactness contract, sparsification, diagonal loading, and symmetrization (`arXiv:2607.28363v1`):
  `ssec:exact_contract`, `eq:sparsified_precision`
- Banded Cholesky whitening representation and proof: `prop:whitening_relation`,
  `eq:whitened_metric`, `eq:whitened_channel`, `eq:banded_whitening_action`,
  `app:proof_prop_whitening_relation`
- Finite-block linear Gaussian metric equivalence and AR(1) vs. two-tap Toeplitz boundary
  distinction: `rem:finite_block_metric_equivalence`, `eq:linear_gaussian_metric_equivalence`
- Causal two-tap ISI channel precision and metric equivalence: `eq:two_tap_precision`,
  `eq:isi_metric_equivalence`
- Block-product Gaussian metric, memoryless coincidence, and block-boundary discrepancy:
  `eq:block_product_metric`, `ssec:rate_correlation_abandonment`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace
open MeasureTheory ProbabilityTheory TauCeti.Probability

section PrecisionModificationAndSymmetrization

/-- Banded truncation retaining entries `Q i j` within half-bandwidth `ν` and zeroing out-of-band
entries with `|i - j| > ν`. -/
def bandTruncate {n : ℕ} (ν : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ν then Q i j else 0

/-- Definitional unfolding lemma for `bandTruncate`. -/
theorem bandTruncate_def {n : ℕ} (ν : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    bandTruncate ν Q = Matrix.of (fun i j : Fin n ↦
      if Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ν then Q i j else 0) := by rfl

@[simp]
theorem bandTruncate_apply {n : ℕ} (ν : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    bandTruncate ν Q i j = if Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ν then Q i j else 0 := by rfl

/-- `bandTruncate ν Q` always has half-bandwidth at most `ν`. -/
theorem bandTruncate_hasHalfBandwidth {n : ℕ} (ν : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.HasBandwidth (bandTruncate ν Q) ν := by
  rw [Matrix.hasBandwidth_def]
  intro i j hgt
  simp [bandTruncate_apply, show ¬ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ν by omega]

/-- Banded truncation leaves `Q` unchanged iff `Matrix.HasBandwidth Q ν`. -/
theorem bandTruncate_eq_self_iff {n : ℕ} (ν : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    bandTruncate ν Q = Q ↔ Matrix.HasBandwidth Q ν := by
  rw [Matrix.hasBandwidth_def]
  refine ⟨fun heq i j hgt ↦ ?_, fun hBW ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) heq
    simpa [bandTruncate_apply, show ¬ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ν by omega] using hij.symm
  · rw [bandTruncate_apply]
    split_ifs with hle
    · rfl
    · exact (hBW i j (by omega)).symm

/-- Symmetry is preserved by `bandTruncate`. -/
theorem bandTruncate_isSymm {n : ℕ} (ν : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    (bandTruncate ν Q).IsSymm := by
  ext i j
  have habs : Int.natAbs ((j : ℤ) - (i : ℤ)) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by omega
  simp only [Matrix.transpose_apply, bandTruncate_apply, habs, hQ.apply j i]

/-- If symmetric `Q` violates `Matrix.HasBandwidth Q ν`, omitting out-of-band terms via
`bandTruncate ν Q` strictly changes `quadMetric`. -/
theorem exists_quadMetric_bandTruncate_ne_of_not_hasHalfBandwidth {n ν : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hnot : ¬ Matrix.HasBandwidth Q ν) :
    ∃ (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2),
      quadMetric (bandTruncate ν Q) r z ≠ quadMetric Q r z := by
  rw [Matrix.hasBandwidth_def] at hnot
  push Not at hnot
  obtain ⟨i₀, j₀, hgt₀, hne₀⟩ := hnot
  have hij_ne : i₀ ≠ j₀ := fun h ↦ by subst h; simp at hgt₀
  obtain ⟨i, j, hij, hgt, hQij⟩ :
      ∃ i j : Fin n, i < j ∧ ν < Int.natAbs ((i : ℤ) - (j : ℤ)) ∧ Q i j ≠ 0 := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt'
    · exact ⟨i₀, j₀, hlt, hgt₀, hne₀⟩
    · exact ⟨j₀, i₀, hgt', by omega, by rwa [hQ.apply i₀ j₀]⟩
  let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let z : Fin n → ZMod 2 := fun k ↦ if k = i ∨ k = j then 1 else 0
  refine ⟨r, z, fun heq ↦ hQij ?_⟩
  have href : ∀ k : Fin n, hardDecisionRef r k = 1 := fun k ↦ by
    simp [hardDecisionRef_apply, show (0 : ℝ) ≤ r k by change (0 : ℝ) ≤ 1; norm_num]
  have hres : (residualRef r).ofLp = 0 := by
    ext k
    rw [Pi.zero_apply]
    change residualRef r k = 0
    rw [residualRef_apply, href k]
    change (1 : ℝ) - 1 = 0
    ring
  have hunary : ∀ k : Fin n, unaryCoeff (bandTruncate ν Q) r k = unaryCoeff Q r k := fun k ↦ by
    rw [unaryCoeff_def, unaryCoeff_def, hres, Matrix.mulVec_zero]; simp [bandTruncate_apply]
  have hpair : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      (∑ a : Fin n, ∑ b : Fin n with a < b,
        pairwiseCoeff M r a b * bitToReal (z a) * bitToReal (z b)) = 4 * M i j := by
    intro M
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hzi : bitToReal (z i) = 1 := by simp [z]
        have hzj : bitToReal (z j) = 1 := by simp [z]
        rw [hzi, hzj, pairwiseCoeff_def, href i, href j]; ring
      · intro b hb hbj
        have hbi : b ≠ i := (Finset.mem_filter.mp hb).2.ne'
        simp [z, hbi, hbj]
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
    · intro a _ hai
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hab : a < b := (Finset.mem_filter.mp hb).2
      by_cases haj : a = j
      · subst haj
        simp [z, (lt_trans hij hab).ne', hab.ne']
      · simp [z, hai, haj]
    · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ _))
  rw [quadMetric_def, quadMetric_def] at heq
  simp_rw [hunary] at heq
  rw [hpair (bandTruncate ν Q), hpair Q, bandTruncate_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at heq
  linarith

/-- Sparsified and diagonally loaded precision matrix `Q̃ = S(Q) + λ I_n`. -/
def modifiedPrecision {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S Q + lam • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding lemma for `modifiedPrecision`. -/
theorem modifiedPrecision_def {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    modifiedPrecision S lam Q = S Q + lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp]
theorem modifiedPrecision_apply {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    modifiedPrecision S lam Q i j = S Q i j + if i = j then lam else 0 := by
  rw [modifiedPrecision_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Symmetry of `modifiedPrecision S lam Q` when `S Q` is symmetric. -/
theorem modifiedPrecision_isSymm {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (hSQ : (S Q).IsSymm) :
    (modifiedPrecision S lam Q).IsSymm := by
  rw [modifiedPrecision_def]
  exact hSQ.add (Matrix.isSymm_one.smul lam)

/-- Positive definiteness of `modifiedPrecision S lam Q` when `(S Q).PosSemidef` and `0 < lam`. -/
theorem modifiedPrecision_posDef_of_posSemidef {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hSQ : (S Q).PosSemidef) (hlam : 0 < lam) :
    (modifiedPrecision S lam Q).PosDef := by
  rw [modifiedPrecision_def, add_comm]
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef hSQ

/-- Positive definiteness of `modifiedPrecision S lam Q` when `(S Q).PosDef` and `0 ≤ lam`. -/
theorem modifiedPrecision_posDef_of_posDef {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hSQ : (S Q).PosDef) (hlam : 0 ≤ lam) :
    (modifiedPrecision S lam Q).PosDef := by
  rw [modifiedPrecision_def]
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simpa using hSQ
  · exact hSQ.add (Matrix.PosDef.one.smul hpos)

/-- Relative spectral-norm perturbation `δ_Q = ‖Q - Q̃‖₂ / ‖Q‖₂` in operator `ℓ₂` norm. -/
noncomputable def relativeSpectralPerturbation {n : ℕ}
    (Q Qtilde : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Q - Qtilde‖ / ‖Q‖

/-- Definitional unfolding lemma for `relativeSpectralPerturbation`. -/
theorem relativeSpectralPerturbation_def {n : ℕ}
    (Q Qtilde : Matrix (Fin n) (Fin n) ℝ) :
    relativeSpectralPerturbation Q Qtilde = ‖Q - Qtilde‖ / ‖Q‖ := by rfl

/-- Nonnegativity of `relativeSpectralPerturbation`. -/
theorem relativeSpectralPerturbation_nonneg {n : ℕ}
    (Q Qtilde : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ relativeSpectralPerturbation Q Qtilde :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem relativeSpectralPerturbation_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    relativeSpectralPerturbation Q Q = 0 := by
  simp [relativeSpectralPerturbation_def]

/-- For nonzero `Q`, `relativeSpectralPerturbation Q Qtilde = 0` iff `Qtilde = Q`. -/
theorem relativeSpectralPerturbation_eq_zero_iff {n : ℕ}
    {Q Qtilde : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ≠ 0) :
    relativeSpectralPerturbation Q Qtilde = 0 ↔ Qtilde = Q := by
  rw [relativeSpectralPerturbation_def, div_eq_zero_iff]
  simp [norm_ne_zero_iff.mpr hQ, sub_eq_zero, eq_comm]

/-- Relative spectral-norm perturbation `|lam| / ‖Q‖` under pure diagonal loading (`0 < n`). -/
theorem relativeSpectralPerturbation_diagLoading {n : ℕ} (hn : 0 < n) (lam : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    relativeSpectralPerturbation Q (modifiedPrecision id lam Q) = |lam| / ‖Q‖ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [relativeSpectralPerturbation_def, modifiedPrecision_def, id_eq, sub_add_cancel_left,
    norm_neg, norm_smul, Real.norm_eq_abs, norm_one, mul_one]

/-- Symmetrization `Matrix.symPart` preserves the quadratic form `vᵀ Q̂ v = vᵀ Q̂_sym v`. -/
theorem dotProduct_mulVec_symPart {n : ℕ} (Qhat : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    dotProduct v (Qhat.symPart *ᵥ v) = dotProduct v (Qhat *ᵥ v) := by
  have htr : dotProduct v (Qhatᵀ *ᵥ v) = dotProduct v (Qhat *ᵥ v) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [Matrix.symPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, htr, smul_eq_mul]
  ring

/-- The skew-symmetric part `Qhat - Qhatᵀ` contributes zero to every real quadratic form. -/
theorem dotProduct_sub_transpose_mulVec_self {n : ℕ} (Qhat : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    dotProduct v ((Qhat - Qhatᵀ) *ᵥ v) = 0 := by
  have htr : dotProduct v (Qhatᵀ *ᵥ v) = dotProduct v (Qhat *ᵥ v) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [Matrix.sub_mulVec, dotProduct_sub, htr, sub_self]

/-- Symmetrization `Matrix.symPart` leaves `quadEnergy` unchanged for all vectors `r, x`. -/
theorem quadEnergy_symPart {n : ℕ} (Qhat : Matrix (Fin n) (Fin n) ℝ)
    (r x : EuclideanSpace ℝ (Fin n)) :
    quadEnergy Qhat.symPart r x = quadEnergy Qhat r x := by
  rw [quadEnergy_def, quadEnergy_def, dotProduct_mulVec_symPart]

/-- Symmetrization `Matrix.symPart` leaves `candidateEnergy` unchanged for all `r` and `z`. -/
@[simp]
theorem candidateEnergy_symPart {n : ℕ} (Qhat : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    candidateEnergy Qhat.symPart r z = candidateEnergy Qhat r z := by
  rw [candidateEnergy_eq_quadEnergy, candidateEnergy_eq_quadEnergy, quadEnergy_symPart]

/-- Symmetrization `Matrix.symPart` leaves `codewordEnergy` unchanged for all `r` and `c`. -/
@[simp]
theorem codewordEnergy_symPart {n : ℕ} (Qhat : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) :
    codewordEnergy Qhat.symPart r c = codewordEnergy Qhat r c := by
  rw [codewordEnergy_eq_quadEnergy, codewordEnergy_eq_quadEnergy, quadEnergy_symPart]

/-- Decomposition of `candidateEnergy Qhat r z` via `quadMetric Qhat.symPart`. -/
theorem candidateEnergy_eq_zero_add_quadMetric_symPart {n : ℕ}
    (Qhat : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    candidateEnergy Qhat r z =
      candidateEnergy Qhat r 0 + quadMetric Qhat.symPart r z := by
  rw [← candidateEnergy_symPart Qhat r z, ← candidateEnergy_symPart Qhat r 0]
  exact candidateEnergy_eq_zero_add_quadMetric (Matrix.symPart_transpose Qhat) r z

end PrecisionModificationAndSymmetrization

section BandedCholeskyWhitening

/-- Euclidean metric whitening identity `(1/2) (r - x)ᵀ Q (r - x) = (1/2) ‖U (r - x)‖₂² =
(1/2) ‖U r - U x‖₂²` for any Gram factorization `Q = Uᵀ * U`. -/
theorem quadEnergy_eq_whitened_of_eq_transpose_mul_self {m n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin m) (Fin n) ℝ} (hQ : Q = Uᵀ * U)
    (r x : EuclideanSpace ℝ (Fin n)) :
    quadEnergy Q r x = (1 / 2 : ℝ) * ‖U.toEuclideanLin (r - x)‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖U.toEuclideanLin (r - x)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖U.toEuclideanLin r - U.toEuclideanLin x‖ ^ 2 := by
  refine ⟨?_, by rw [map_sub]⟩
  rw [quadEnergy_def, hQ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happly : (U.toEuclideanLin (r - x)) i = (U *ᵥ (r.ofLp - x.ofLp)) i := rfl
  rw [happly, Real.norm_eq_abs, sq_abs, sq]

/-- Euclidean metric whitening identity for the canonical upper Cholesky factor
`hQ.choleskyUpper`. -/
theorem quadEnergy_choleskyUpper {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (r x : EuclideanSpace ℝ (Fin n)) :
    quadEnergy Q r x = (1 / 2 : ℝ) * ‖hQ.choleskyUpper.toEuclideanLin (r - x)‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖hQ.choleskyUpper.toEuclideanLin (r - x)‖ ^ 2 =
        (1 / 2 : ℝ) *
          ‖hQ.choleskyUpper.toEuclideanLin r - hQ.choleskyUpper.toEuclideanLin x‖ ^ 2 :=
  quadEnergy_eq_whitened_of_eq_transpose_mul_self hQ.transpose_choleskyUpper_mul_self.symm r x

/-- Codeword decoding energy whitening identity `codewordEnergy Q r c =
(1/2) ‖U r - U x(c)‖₂²` for `U = hQ.choleskyUpper`. -/
theorem codewordEnergy_choleskyUpper {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (r : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) :
    codewordEnergy Q r c =
      (1 / 2 : ℝ) *
        ‖hQ.choleskyUpper.toEuclideanLin r -
          hQ.choleskyUpper.toEuclideanLin (bpskMod c)‖ ^ 2 := by
  rw [codewordEnergy_eq_quadEnergy]
  exact (quadEnergy_choleskyUpper hQ r (bpskMod c)).1.trans
    (quadEnergy_choleskyUpper hQ r (bpskMod c)).2

/-- Pushing forward `multivariateGaussian μ S` along `A.toEuclideanLin` yields
`multivariateGaussian (A.toEuclideanLin μ) (A * S * Aᵀ)` whenever `S.PosSemidef`. -/
theorem map_toEuclideanLin_multivariateGaussian {m n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) :
    (multivariateGaussian μ S).map A.toEuclideanLin =
      multivariateGaussian (A.toEuclideanLin μ) (A * S * Aᵀ) := by
  have hASA : (A * S * Aᵀ).PosSemidef := by
    have hconj : Aᵀ = Aᴴ := by ext i j; simp
    rw [hconj]; exact hS.mul_mul_conjTranspose_same A
  have hf_meas : Measurable (A.toEuclideanLin :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  apply Measure.ext_of_charFun
  ext t
  have hcont_exp : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (↑(inner ℝ y t) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [charFun_apply, integral_map hf_meas.aemeasurable hcont_exp.aestronglyMeasurable]
  have hadj : ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℝ (A.toEuclideanLin x) t = inner ℝ x (Aᵀ.toEuclideanLin t) := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change dotProduct t.ofLp (A *ᵥ x.ofLp) = dotProduct (Aᵀ *ᵥ t.ofLp) x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp_rw [hadj]
  rw [← charFun_apply, charFun_multivariateGaussian hS, charFun_multivariateGaussian hASA]
  have hmean : inner ℝ (Aᵀ.toEuclideanLin t) μ = inner ℝ t (A.toEuclideanLin μ) := by
    rw [real_inner_comm, ← hadj μ, real_inner_comm]
  have hquad : dotProduct (Aᵀ.toEuclideanLin t).ofLp (S *ᵥ (Aᵀ.toEuclideanLin t).ofLp) =
      dotProduct t.ofLp ((A * S * Aᵀ) *ᵥ t.ofLp) := by
    change dotProduct (Aᵀ *ᵥ t.ofLp) (S *ᵥ (Aᵀ *ᵥ t.ofLp)) =
      dotProduct t.ofLp ((A * S * Aᵀ) *ᵥ t.ofLp)
    calc
      dotProduct (Aᵀ *ᵥ t.ofLp) (S *ᵥ (Aᵀ *ᵥ t.ofLp))
        = dotProduct (t.ofLp ᵥ* A) (S *ᵥ (Aᵀ *ᵥ t.ofLp)) := by rw [Matrix.mulVec_transpose]
      _ = dotProduct t.ofLp (A *ᵥ (S *ᵥ (Aᵀ *ᵥ t.ofLp))) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct t.ofLp ((A * S * Aᵀ) *ᵥ t.ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmean, hquad]

private theorem choleskyUpper_mul_inv_mul_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : hQ.choleskyUpper * Q⁻¹ * hQ.choleskyUpperᵀ = 1 := by
  have hinv := hQ.inv_eq_choleskyUpper_inv_mul_conjTranspose
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hinv
  have hdet : IsUnit hQ.choleskyUpper.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit_choleskyUpper
  calc
    hQ.choleskyUpper * Q⁻¹ * hQ.choleskyUpperᵀ
      = (hQ.choleskyUpper * hQ.choleskyUpper⁻¹) *
          ((hQ.choleskyUpper⁻¹)ᵀ * hQ.choleskyUpperᵀ) := by
        rw [hinv]; simp only [Matrix.mul_assoc]
    _ = (hQ.choleskyUpper * hQ.choleskyUpper⁻¹) *
          (hQ.choleskyUpper * hQ.choleskyUpper⁻¹)ᵀ := by rw [← Matrix.transpose_mul]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv hQ.choleskyUpper hdet, Matrix.transpose_one, Matrix.mul_one]

/-- Gaussian noise whitening: if `N ~ N(0, Q⁻¹)` and `U = hQ.choleskyUpper`, then
`U N ~ N(0, I_n) = stdGaussian`. -/
theorem map_choleskyUpper_multivariateGaussian_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    (multivariateGaussian 0 Q⁻¹).map hQ.choleskyUpper.toEuclideanLin =
        multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (multivariateGaussian 0 Q⁻¹).map hQ.choleskyUpper.toEuclideanLin =
        stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hmap : (multivariateGaussian 0 Q⁻¹).map hQ.choleskyUpper.toEuclideanLin =
      multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [map_toEuclideanLin_multivariateGaussian 0 hQ.inv.posSemidef hQ.choleskyUpper, map_zero,
      choleskyUpper_mul_inv_mul_transpose hQ]
  exact ⟨hmap, hmap.trans multivariateGaussian_zero_one⟩

/-- Whitened BPSK channel law: pushing forward `multivariateGaussian (bpskMod c) Q⁻¹` along
`hQ.choleskyUpper.toEuclideanLin` yields
`multivariateGaussian (hQ.choleskyUpper.toEuclideanLin (bpskMod c)) 1`. -/
theorem map_choleskyUpper_multivariateGaussian_bpskMod {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (c : Fin n → ZMod 2) :
    (multivariateGaussian (bpskMod c) Q⁻¹).map hQ.choleskyUpper.toEuclideanLin =
      multivariateGaussian (hQ.choleskyUpper.toEuclideanLin (bpskMod c))
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [map_toEuclideanLin_multivariateGaussian (bpskMod c) hQ.inv.posSemidef hQ.choleskyUpper,
    choleskyUpper_mul_inv_mul_transpose hQ]

/-- Explicit additive white Gaussian noise representation `R̄ = U x(c) + V` with
`V ~ N(0, I_n)` for `U = hQ.choleskyUpper`. -/
theorem choleskyUpper_whitened_channel_eq_add_white_noise {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (c : Fin n → ZMod 2) :
    (multivariateGaussian (bpskMod c) Q⁻¹).map hQ.choleskyUpper.toEuclideanLin =
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
        (fun v ↦ hQ.choleskyUpper.toEuclideanLin (bpskMod c) + v) := by
  rw [map_choleskyUpper_multivariateGaussian_bpskMod hQ c, multivariateGaussian_zero_one]
  simp [multivariateGaussian]

/-- Bandwidth preservation of upper Cholesky factorization: if `Matrix.HasBandwidth Q ν` and
`hQ : Q.PosDef`, then `hQ.choleskyUpper i j = 0` whenever `j - i > ν`. -/
theorem choleskyUpper_upper_bandwidth_le {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hBW : Matrix.HasBandwidth Q ν) :
    ∀ i j : Fin n, ν < (j : ℕ) - (i : ℕ) → hQ.choleskyUpper i j = 0 := by
  suffices h : ∀ m : ℕ, ∀ (hm : m < n) (j : Fin n), ν < (j : ℕ) - m →
      hQ.choleskyUpper ⟨m, hm⟩ j = 0 from
    fun i j hij ↦ h (i : ℕ) i.isLt j hij
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm j hgt
    let i : Fin n := ⟨m, hm⟩
    have hdist : ν < Int.natAbs ((i : ℤ) - (j : ℤ)) := by
      change ν < Int.natAbs ((m : ℤ) - (j : ℤ)); omega
    have hQij : Q i j = 0 := hBW.apply_eq_zero hdist
    rw [← hQ.transpose_choleskyUpper_mul_self, Matrix.mul_apply] at hQij
    simp only [Matrix.transpose_apply] at hQij
    rw [Finset.sum_eq_single i] at hQij
    · exact (mul_eq_zero.mp hQij).resolve_left (hQ.choleskyUpper_diag_pos i).ne'
    · intro k _ hki
      rcases lt_or_gt_of_ne (fun heq : (k : ℕ) = m ↦ hki (Fin.ext heq)) with hkm | hmk
      · rw [ih (k : ℕ) hkm k.isLt j (by omega), mul_zero]
      · have hik : i < k := Fin.lt_def.mpr hmk
        rw [hQ.isUpperTriangular_choleskyUpper hik, zero_mul]
    · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))

/-- Corollary: `hQ.choleskyUpper` satisfies `Matrix.HasBandwidth hQ.choleskyUpper ν` when
`Matrix.HasBandwidth Q ν`. -/
theorem choleskyUpper_hasBandwidth {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hBW : Matrix.HasBandwidth Q ν) :
    Matrix.HasBandwidth hQ.choleskyUpper ν := by
  rw [Matrix.hasBandwidth_def]
  intro i j hgt
  rcases lt_or_ge j i with hji | hij
  · exact hQ.isUpperTriangular_choleskyUpper hji
  · have hle : (i : ℕ) ≤ (j : ℕ) := hij
    exact choleskyUpper_upper_bandwidth_le hQ hBW i j (by omega)

/-- Banded whitening action: `(hQ.choleskyUpper *ᵥ x) i` sums over `i ≤ j` with `j - i ≤ ν`. -/
theorem choleskyUpper_mulVec_eq_banded_sum {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hBW : Matrix.HasBandwidth Q ν) (x : Fin n → ℝ) (i : Fin n) :
    (hQ.choleskyUpper *ᵥ x) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) - (i : ℕ) ≤ ν),
        hQ.choleskyUpper i j * x j := by
  rw [Matrix.mulVec, dotProduct]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
  rcases hj with hji | hgt
  · rw [hQ.isUpperTriangular_choleskyUpper hji, zero_mul]
  · rw [choleskyUpper_upper_bandwidth_le hQ hBW i j hgt, zero_mul]

/-- The support window `{j : Fin n | i ≤ j ∧ j - i ≤ ν}` equals the consecutive interval
`Finset.Icc i ⟨min (i + ν) (n - 1), _⟩` and has cardinality at most `ν + 1`. -/
theorem card_banded_whitening_window_le {n ν : ℕ} (i : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) - (i : ℕ) ≤ ν) =
        Finset.Icc i ⟨min ((i : ℕ) + ν) (n - 1), by have := i.isLt; omega⟩ ∧
      (Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) - (i : ℕ) ≤ ν)).card ≤ ν + 1 := by
  refine ⟨?_, ?_⟩
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
    have := j.isLt; omega
  · calc
      (Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) - (i : ℕ) ≤ ν)).card
        ≤ (Finset.range (ν + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun j : Fin n ↦ (j : ℕ) - (i : ℕ)) ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hj ⊢
            omega
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.le_def] at hj₁ hj₂
            dsimp only at heq
            exact Fin.ext (by omega)
      _ = ν + 1 := Finset.card_range (ν + 1)

/-- Unified banded Cholesky whitening representation: for `Q.PosDef` with half-bandwidth `ν`,
there exists a unique upper Cholesky factor `U` (namely `hQ.choleskyUpper`), and it whitens the
quadratic metric, noise, and BPSK channel while preserving upper bandwidth `ν` and `(ν + 1)`-tap
support. -/
theorem banded_cholesky_whitening_representation {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hBW : Matrix.HasBandwidth Q ν) :
    ∃! U : Matrix (Fin n) (Fin n) ℝ,
      (U.IsUpperTriangular ∧ (∀ i : Fin n, 0 < U i i) ∧ Uᵀ * U = Q) ∧
        (∀ r x : EuclideanSpace ℝ (Fin n),
          quadEnergy Q r x = (1 / 2 : ℝ) * ‖U.toEuclideanLin (r - x)‖ ^ 2 ∧
            (1 / 2 : ℝ) * ‖U.toEuclideanLin (r - x)‖ ^ 2 =
              (1 / 2 : ℝ) * ‖U.toEuclideanLin r - U.toEuclideanLin x‖ ^ 2) ∧
        (multivariateGaussian 0 Q⁻¹).map U.toEuclideanLin =
          multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) ∧
        (∀ c : Fin n → ZMod 2,
          (multivariateGaussian (bpskMod c) Q⁻¹).map U.toEuclideanLin =
            multivariateGaussian (U.toEuclideanLin (bpskMod c)) (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
        (∀ i j : Fin n, ν < (j : ℕ) - (i : ℕ) → U i j = 0) ∧
        (∀ (x : Fin n → ℝ) (i : Fin n),
          (U *ᵥ x) i =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) - (i : ℕ) ≤ ν),
              U i j * x j) := by
  refine ⟨hQ.choleskyUpper,
    ⟨⟨hQ.isUpperTriangular_choleskyUpper, hQ.choleskyUpper_diag_pos,
        hQ.transpose_choleskyUpper_mul_self⟩,
      quadEnergy_choleskyUpper hQ,
      (map_choleskyUpper_multivariateGaussian_zero hQ).1,
      map_choleskyUpper_multivariateGaussian_bpskMod hQ,
      choleskyUpper_upper_bandwidth_le hQ hBW,
      choleskyUpper_mulVec_eq_banded_sum hQ hBW⟩, ?_⟩
  rintro U ⟨⟨hUtri, hUpos, hUgram⟩, _⟩
  exact hQ.eq_choleskyUpper_of_isUpperTriangular hUtri hUpos
    (by rwa [Matrix.conjTranspose_eq_transpose_of_trivial])

private noncomputable def benchmarkUpperCholesky : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.sqrt 2 else -1 / Real.sqrt 2)
    else (if j = 0 then 0 else Real.sqrt (3 / 2))

private theorem choleskyUpper_benchmarkPrecision_eq :
    benchmarkPrecision_posDef.choleskyUpper = benchmarkUpperCholesky := by
  symm
  refine benchmarkPrecision_posDef.eq_choleskyUpper_of_isUpperTriangular ?_ ?_ ?_
  · intro i j hji
    fin_cases i <;> fin_cases j <;> simp [benchmarkUpperCholesky] at hji ⊢
  · intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, benchmarkUpperCholesky,
      Matrix.of_apply, ↓reduceIte, one_ne_zero] <;> positivity
  · rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq3 : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
    have hrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, benchmarkPrecision_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.transpose_apply, benchmarkUpperCholesky, Matrix.of_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero]
    · linarith
    · field_simp [hrt2_ne]; linarith
    · field_simp [hrt2_ne]; linarith
    · field_simp [hrt2_ne]
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num

/-- Bandedness (even of a Toeplitz symmetric positive-definite tridiagonal precision matrix) does
not imply that its upper-triangular Cholesky factor `U` is Toeplitz (`U 0 0 ≠ U 1 1`). -/
theorem exists_banded_posDef_not_toeplitz_cholesky :
    ∃ Q U : Matrix (Fin 2) (Fin 2) ℝ,
      Q.PosDef ∧ Q.IsToeplitz ∧ Matrix.HasBandwidth Q 1 ∧
        (U.IsUpperTriangular ∧ (∀ i : Fin 2, 0 < U i i) ∧ Uᵀ * U = Q) ∧
        U 0 0 ≠ U 1 1 ∧ ¬ U.IsToeplitz := by
  have hne : benchmarkUpperCholesky 0 0 ≠ benchmarkUpperCholesky 1 1 := by
    intro heq
    have hsq : benchmarkUpperCholesky 0 0 * benchmarkUpperCholesky 0 0 =
        benchmarkUpperCholesky 1 1 * benchmarkUpperCholesky 1 1 :=
      congrArg (fun t : ℝ ↦ t * t) heq
    simp only [benchmarkUpperCholesky, Matrix.of_apply, ↓reduceIte, one_ne_zero] at hsq
    rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)] at hsq
    norm_num at hsq
  refine ⟨benchmarkPrecision, benchmarkPrecision_posDef.choleskyUpper, benchmarkPrecision_posDef,
    ?_, benchmark_witness.2.2.1,
    ⟨benchmarkPrecision_posDef.isUpperTriangular_choleskyUpper,
      benchmarkPrecision_posDef.choleskyUpper_diag_pos,
      benchmarkPrecision_posDef.transpose_choleskyUpper_mul_self⟩,
    ?_, ?_⟩
  · rw [Matrix.isToeplitz_iff]
    intro i₁ j₁ i₂ j₂ hdiff
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [benchmarkPrecision_apply] at hdiff ⊢
  · rwa [choleskyUpper_benchmarkPrecision_eq]
  · rw [choleskyUpper_benchmarkPrecision_eq]
    exact fun htoep ↦ hne ((Matrix.isToeplitz_iff).mp htoep 0 0 1 1 (by decide))

end BandedCholeskyWhitening

section LinearGaussianAndTwoTapISI

/-- Effective precision matrix `Q_H = σ_v⁻² Hᵀ H` of a finite-block linear Gaussian channel
`R̄ = H x(C) + V` with `V ~ N(0, σ_v² I_m)`. -/
noncomputable def linearChannelPrec {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  σvSq⁻¹ • (Hᵀ * H)

/-- Definitional unfolding lemma for `linearChannelPrec`. -/
theorem linearChannelPrec_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ) :
    linearChannelPrec H σvSq = σvSq⁻¹ • (Hᵀ * H) := by rfl

@[simp]
theorem linearChannelPrec_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ)
    (i j : Fin n) :
    linearChannelPrec H σvSq i j = σvSq⁻¹ * (Hᵀ * H) i j := by
  simp [linearChannelPrec_def]

/-- Symmetry of `linearChannelPrec H σvSq`. -/
theorem linearChannelPrec_isSymm {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ) :
    (linearChannelPrec H σvSq).IsSymm := by
  rw [linearChannelPrec_def]
  have hgram : (Hᵀ * H).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hgram.smul σvSq⁻¹

/-- Positive definiteness of `linearChannelPrec H σvSq` when `Function.Injective H.mulVec` and
`0 < σvSq`. -/
theorem linearChannelPrec_posDef {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ} {σvSq : ℝ}
    (hH : Function.Injective H.mulVec) (hσ : 0 < σvSq) :
    (linearChannelPrec H σvSq).PosDef := by
  rw [linearChannelPrec_def]
  have hgram : (Hᵀ * H).PosDef := by
    have hsymm : (Hᵀ * H).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    simp only [star_trivial]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hHx : H *ᵥ x ≠ 0 := fun h0 ↦ hx (hH (h0.trans (Matrix.mulVec_zero H).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hHx
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg ((H *ᵥ x) j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact hgram.smul (inv_pos.mpr hσ)

/-- Precision-domain sufficient-statistic vector `r_H = Q_H⁻¹ (σ_v⁻² Hᵀ r̄)`. -/
noncomputable def linearChannelObs {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ)
    (rBar : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((linearChannelPrec H σvSq)⁻¹ *ᵥ (σvSq⁻¹ • (Hᵀ *ᵥ rBar.ofLp)))

/-- Definitional unfolding lemma for `linearChannelObs`. -/
theorem linearChannelObs_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ)
    (rBar : EuclideanSpace ℝ (Fin m)) :
    linearChannelObs H σvSq rBar =
      WithLp.toLp 2 ((linearChannelPrec H σvSq)⁻¹ *ᵥ (σvSq⁻¹ • (Hᵀ *ᵥ rBar.ofLp))) := by rfl

@[simp]
theorem linearChannelObs_ofLp {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ)
    (rBar : EuclideanSpace ℝ (Fin m)) :
    (linearChannelObs H σvSq rBar).ofLp =
      (linearChannelPrec H σvSq)⁻¹ *ᵥ (σvSq⁻¹ • (Hᵀ *ᵥ rBar.ofLp)) := by rfl

/-- Normal equation `Q_H r_H = σ_v⁻² Hᵀ r̄` when `H` has full column rank and `0 < σvSq`. -/
theorem linearChannelPrec_mulVec_linearChannelObs {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {σvSq : ℝ} (hH : Function.Injective H.mulVec) (hσ : 0 < σvSq)
    (rBar : EuclideanSpace ℝ (Fin m)) :
    linearChannelPrec H σvSq *ᵥ (linearChannelObs H σvSq rBar).ofLp =
      σvSq⁻¹ • (Hᵀ *ᵥ rBar.ofLp) := by
  have hdet : IsUnit (linearChannelPrec H σvSq).det :=
    isUnit_iff_ne_zero.mpr (linearChannelPrec_posDef hH hσ).det_pos.ne'
  rw [linearChannelObs_ofLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (linearChannelPrec H σvSq) hdet, Matrix.one_mulVec]

/-- Candidate-independent offset `κ(r̄) = (1 / (2 σ_v²)) ‖r̄‖₂² - (1 / 2) r_Hᵀ Q_H r_H`. -/
noncomputable def linearChannelOffset {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ)
    (rBar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (2 * σvSq)) * ‖rBar‖ ^ 2 -
    (1 / 2 : ℝ) * dotProduct (linearChannelObs H σvSq rBar).ofLp
      (linearChannelPrec H σvSq *ᵥ (linearChannelObs H σvSq rBar).ofLp)

/-- Definitional unfolding lemma for `linearChannelOffset`. -/
theorem linearChannelOffset_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (σvSq : ℝ)
    (rBar : EuclideanSpace ℝ (Fin m)) :
    linearChannelOffset H σvSq rBar =
      (1 / (2 * σvSq)) * ‖rBar‖ ^ 2 -
        (1 / 2 : ℝ) * dotProduct (linearChannelObs H σvSq rBar).ofLp
          (linearChannelPrec H σvSq *ᵥ (linearChannelObs H σvSq rBar).ofLp) := by rfl

private theorem norm_sq_euclidean_eq_dotProduct {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    ‖u‖ ^ 2 = dotProduct u.ofLp u.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Exact finite-block linear Gaussian metric identity: for full-column-rank `H` and `0 < σvSq`,
`(1 / (2 σ_v²)) ‖r̄ - H x‖₂² = quadEnergy Q_H r_H x + κ(r̄)` holds for every
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem linear_gaussian_metric_equivalence {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {σvSq : ℝ} (hH : Function.Injective H.mulVec) (hσ : 0 < σvSq)
    (rBar : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (1 / (2 * σvSq)) * ‖rBar - H.toEuclideanLin x‖ ^ 2 =
      quadEnergy (linearChannelPrec H σvSq) (linearChannelObs H σvSq rBar) x +
        linearChannelOffset H σvSq rBar := by
  let QH := linearChannelPrec H σvSq
  let rH := linearChannelObs H σvSq rBar
  have hsymm : dotProduct x.ofLp (QH *ᵥ rH.ofLp) = dotProduct rH.ofLp (QH *ᵥ x.ofLp) := by
    have hQsymm : QH.IsSymm := linearChannelPrec_isSymm H σvSq
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hQsymm.eq, Matrix.vecMul_transpose,
      dotProduct_comm]
  have hcross : dotProduct x.ofLp (QH *ᵥ rH.ofLp) =
      σvSq⁻¹ * dotProduct rBar.ofLp (H *ᵥ x.ofLp) := by
    rw [linearChannelPrec_mulVec_linearChannelObs hH hσ rBar, dotProduct_smul, smul_eq_mul,
      Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  have hquad_x : dotProduct x.ofLp (QH *ᵥ x.ofLp) =
      σvSq⁻¹ * dotProduct (H *ᵥ x.ofLp) (H *ᵥ x.ofLp) := by
    dsimp only [QH]
    rw [linearChannelPrec_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hlhs : ‖rBar - H.toEuclideanLin x‖ ^ 2 =
      dotProduct rBar.ofLp rBar.ofLp - 2 * dotProduct rBar.ofLp (H *ᵥ x.ofLp) +
        dotProduct (H *ᵥ x.ofLp) (H *ᵥ x.ofLp) := by
    rw [norm_sq_euclidean_eq_dotProduct]
    change dotProduct (rBar.ofLp - H *ᵥ x.ofLp) (rBar.ofLp - H *ᵥ x.ofLp) = _
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_comm (H *ᵥ x.ofLp) rBar.ofLp]
    ring
  rw [hlhs, quadEnergy_def, linearChannelOffset_def, norm_sq_euclidean_eq_dotProduct rBar]
  change (1 / (2 * σvSq)) *
        (dotProduct rBar.ofLp rBar.ofLp - 2 * dotProduct rBar.ofLp (H *ᵥ x.ofLp) +
          dotProduct (H *ᵥ x.ofLp) (H *ᵥ x.ofLp)) =
      (1 / 2 : ℝ) * dotProduct (rH.ofLp - x.ofLp) (QH *ᵥ (rH.ofLp - x.ofLp)) +
        ((1 / (2 * σvSq)) * dotProduct rBar.ofLp rBar.ofLp -
          (1 / 2 : ℝ) * dotProduct rH.ofLp (QH *ᵥ rH.ofLp))
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← hsymm, hcross, hquad_x]
  field_simp [hσ.ne']
  ring

/-- Order-equivalence between the finite-block linear Gaussian channel negative log-likelihood
metric `(1 / (2 σ_v²)) ‖r̄ - H x(c)‖₂²` and `codewordEnergy Q_H r_H c`. -/
theorem areOrderEquivalent_linear_gaussian {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {σvSq : ℝ} (hH : Function.Injective H.mulVec) (hσ : 0 < σvSq)
    (rBar : EuclideanSpace ℝ (Fin m)) :
    AreOrderEquivalent
      (fun c : Fin n → ZMod 2 ↦ (1 / (2 * σvSq)) * ‖rBar - H.toEuclideanLin (bpskMod c)‖ ^ 2)
      (codewordEnergy (linearChannelPrec H σvSq) (linearChannelObs H σvSq rBar)) := by
  rw [areOrderEquivalent_iff]
  refine ⟨1, one_pos, -linearChannelOffset H σvSq rBar, fun c ↦ ?_⟩
  rw [one_mul, codewordEnergy_eq_quadEnergy,
    linear_gaussian_metric_equivalence hH hσ rBar (bpskMod c)]
  ring

/-- Causal unit-diagonal two-tap ISI channel matrix `(H_isi)_{i, i} = 1`,
`(H_isi)_{i, i - 1} = h₁`, and `0` elsewhere (assuming zero pre-block input symbol; specializing
`h₁ = 1 / 2` recovers the benchmark two-tap ISI channel). -/
def twoTapISIMatrix (n : ℕ) (h₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if (j : ℕ) + 1 = (i : ℕ) then h₁ else 0

/-- Definitional unfolding lemma for `twoTapISIMatrix`. -/
theorem twoTapISIMatrix_def (n : ℕ) (h₁ : ℝ) :
    twoTapISIMatrix n h₁ =
      Matrix.of fun i j : Fin n ↦
        if i = j then 1 else if (j : ℕ) + 1 = (i : ℕ) then h₁ else 0 := by rfl

@[simp]
theorem twoTapISIMatrix_apply (n : ℕ) (h₁ : ℝ) (i j : Fin n) :
    twoTapISIMatrix n h₁ i j =
      if i = j then 1 else if (j : ℕ) + 1 = (i : ℕ) then h₁ else 0 := by rfl

/-- Unit diagonal entries of `twoTapISIMatrix n h₁`. -/
theorem twoTapISIMatrix_apply_diag (n : ℕ) (h₁ : ℝ) (i : Fin n) :
    twoTapISIMatrix n h₁ i i = 1 := by
  simp [twoTapISIMatrix_apply]

/-- Lower triangularity of `twoTapISIMatrix n h₁`. -/
theorem twoTapISIMatrix_isLowerTriangular (n : ℕ) (h₁ : ℝ) :
    (twoTapISIMatrix n h₁).IsLowerTriangular := by
  intro i j hij
  have hlt : (i : ℕ) < (j : ℕ) := hij
  have hne : i ≠ j := fun h ↦ by subst h; omega
  have hnot : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
  rw [twoTapISIMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- Unit determinant `(twoTapISIMatrix n h₁).det = 1`. -/
@[simp]
theorem det_twoTapISIMatrix (n : ℕ) (h₁ : ℝ) :
    (twoTapISIMatrix n h₁).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (twoTapISIMatrix_isLowerTriangular n h₁)]; simp

/-- Nonsingularity (`IsUnit`) of `twoTapISIMatrix n h₁`. -/
theorem isUnit_twoTapISIMatrix (n : ℕ) (h₁ : ℝ) : IsUnit (twoTapISIMatrix n h₁) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_twoTapISIMatrix]; exact isUnit_one

/-- Full column rank (`Function.Injective (twoTapISIMatrix n h₁).mulVec`) for every `h₁ : ℝ`. -/
theorem twoTapISIMatrix_mulVec_injective (n : ℕ) (h₁ : ℝ) :
    Function.Injective (twoTapISIMatrix n h₁).mulVec :=
  Matrix.mulVec_injective_of_isUnit (isUnit_twoTapISIMatrix n h₁)

/-- Positive definiteness of the two-tap ISI precision matrix `Q = σ_w⁻² H_isiᵀ H_isi`. -/
theorem twoTapISIPrec_posDef (n : ℕ) (h₁ : ℝ) {σwSq : ℝ} (hσ : 0 < σwSq) :
    (linearChannelPrec (twoTapISIMatrix n h₁) σwSq).PosDef :=
  linearChannelPrec_posDef (twoTapISIMatrix_mulVec_injective n h₁) hσ

/-- Tridiagonality (`Matrix.HasBandwidth _ 1`) of
`linearChannelPrec (twoTapISIMatrix n h₁) σwSq`. -/
theorem twoTapISIPrec_hasHalfBandwidth (n : ℕ) (h₁ σwSq : ℝ) :
    Matrix.HasBandwidth (linearChannelPrec (twoTapISIMatrix n h₁) σwSq) 1 := by
  rw [Matrix.hasBandwidth_def]
  intro i j hgt
  rw [linearChannelPrec_apply, Matrix.mul_apply]
  suffices hsum : (∑ k : Fin n, (twoTapISIMatrix n h₁)ᵀ i k * twoTapISIMatrix n h₁ k j) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.transpose_apply]
  rcases eq_or_ne k i with rfl | hki
  · have hij : k ≠ j := fun heq ↦ by subst heq; simp at hgt
    have hnot : (j : ℕ) + 1 ≠ (k : ℕ) := by omega
    rw [twoTapISIMatrix_apply n h₁ k j, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
  · by_cases hki1 : (i : ℕ) + 1 = (k : ℕ)
    · have hkj : k ≠ j := fun heq ↦ by subst heq; omega
      have hnot : (j : ℕ) + 1 ≠ (k : ℕ) := by omega
      rw [twoTapISIMatrix_apply n h₁ k j, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
    · rw [twoTapISIMatrix_apply n h₁ k i, ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hki1), zero_mul]

private theorem twoTapISIPrec_inv {n : ℕ} (h₁ : ℝ) {σwSq : ℝ} (hσ : 0 < σwSq) :
    (linearChannelPrec (twoTapISIMatrix n h₁) σwSq)⁻¹ =
      σwSq • ((twoTapISIMatrix n h₁)⁻¹ * ((twoTapISIMatrix n h₁)⁻¹)ᵀ) := by
  let H := twoTapISIMatrix n h₁
  have hdetH : IsUnit H.det := by simp [H]
  apply Matrix.inv_eq_right_inv
  calc
    linearChannelPrec H σwSq * (σwSq • (H⁻¹ * (H⁻¹)ᵀ))
      = (σwSq * σwSq⁻¹) • (Hᵀ * (H * H⁻¹) * (H⁻¹)ᵀ) := by
          rw [linearChannelPrec_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          simp only [Matrix.mul_assoc]
    _ = (H⁻¹ * H)ᵀ := by
          rw [mul_inv_cancel₀ hσ.ne', one_smul, Matrix.mul_nonsing_inv H hdetH, Matrix.mul_one,
            ← Matrix.transpose_mul]
    _ = 1 := by rw [Matrix.nonsing_inv_mul H hdetH, Matrix.transpose_one]

/-- For the invertible square two-tap ISI channel (`0 < σwSq`), `linearChannelObs` reduces to
`r = H_isi⁻¹ r̄`. -/
theorem linearChannelObs_twoTapISIMatrix {n : ℕ} (h₁ : ℝ) {σwSq : ℝ} (hσ : 0 < σwSq)
    (rBar : EuclideanSpace ℝ (Fin n)) :
    linearChannelObs (twoTapISIMatrix n h₁) σwSq rBar =
      (twoTapISIMatrix n h₁)⁻¹.toEuclideanLin rBar := by
  let H := twoTapISIMatrix n h₁
  have hdetH : IsUnit H.det := by simp [H]
  have htr : (H⁻¹)ᵀ * Hᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv H hdetH, Matrix.transpose_one]
  ext i
  change ((linearChannelPrec H σwSq)⁻¹ *ᵥ (σwSq⁻¹ • (Hᵀ *ᵥ rBar.ofLp))) i = (H⁻¹ *ᵥ rBar.ofLp) i
  rw [twoTapISIPrec_inv h₁ hσ, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul,
    inv_mul_cancel₀ hσ.ne', one_smul, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ (H⁻¹)ᵀ Hᵀ, htr, Matrix.one_mulVec]

/-- Zero-offset exact metric identity for the causal two-tap ISI channel: setting `r = H_isi⁻¹ r̄`
gives `(1 / 2) (r - x(c))ᵀ Q (r - x(c)) = (1 / (2 σ_w²)) ‖r̄ - H_isi x(c)‖₂²`. -/
theorem isi_metric_equivalence {n : ℕ} (h₁ : ℝ) {σwSq : ℝ} (hσ : 0 < σwSq)
    (rBar : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) :
    codewordEnergy (linearChannelPrec (twoTapISIMatrix n h₁) σwSq)
        ((twoTapISIMatrix n h₁)⁻¹.toEuclideanLin rBar) c =
      (1 / (2 * σwSq)) *
        ‖rBar - (twoTapISIMatrix n h₁).toEuclideanLin (bpskMod c)‖ ^ 2 := by
  let H := twoTapISIMatrix n h₁
  let u : Fin n → ℝ := rBar.ofLp - H *ᵥ (bpskMod c).ofLp
  have hdetH : IsUnit H.det := by simp [H]
  have hsub : ((H⁻¹.toEuclideanLin rBar).ofLp - (bpskMod c).ofLp) = H⁻¹ *ᵥ u := by
    change H⁻¹ *ᵥ rBar.ofLp - (bpskMod c).ofLp = H⁻¹ *ᵥ (rBar.ofLp - H *ᵥ (bpskMod c).ofLp)
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdetH,
      Matrix.one_mulVec]
  have hQu : linearChannelPrec H σwSq *ᵥ (H⁻¹ *ᵥ u) = σwSq⁻¹ • (Hᵀ *ᵥ u) := by
    change (σwSq⁻¹ • (Hᵀ * H)) *ᵥ (H⁻¹ *ᵥ u) = σwSq⁻¹ • (Hᵀ *ᵥ u)
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec u H H⁻¹,
      Matrix.mul_nonsing_inv H hdetH, Matrix.one_mulVec]
  have hdot : dotProduct (H⁻¹ *ᵥ u) (Hᵀ *ᵥ u) = dotProduct u u := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdetH, Matrix.one_mulVec]
  rw [codewordEnergy_eq_quadEnergy, quadEnergy_def, hsub, hQu, dotProduct_smul, smul_eq_mul, hdot,
    norm_sq_euclidean_eq_dotProduct (rBar - H.toEuclideanLin (bpskMod c))]
  change (1 / 2 : ℝ) * (σwSq⁻¹ * dotProduct u u) = (1 / (2 * σwSq)) * dotProduct u u
  field_simp [hσ.ne']

/-- Pushing forward the causal two-tap ISI received law `N(H_isi x(c), σ_w² I_n)` along `H_isi⁻¹`
yields `N(x(c), Q⁻¹)`. -/
theorem map_inv_twoTapISIMatrix_multivariateGaussian {n : ℕ} (h₁ : ℝ) {σwSq : ℝ} (hσ : 0 < σwSq)
    (c : Fin n → ZMod 2) :
    (multivariateGaussian ((twoTapISIMatrix n h₁).toEuclideanLin (bpskMod c))
        (σwSq • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (twoTapISIMatrix n h₁)⁻¹.toEuclideanLin =
      multivariateGaussian (bpskMod c) (linearChannelPrec (twoTapISIMatrix n h₁) σwSq)⁻¹ := by
  let H := twoTapISIMatrix n h₁
  have hdetH : IsUnit H.det := by simp [H]
  have hPSD : (σwSq • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    (Matrix.PosDef.one.smul hσ).posSemidef
  rw [map_toEuclideanLin_multivariateGaussian _ hPSD H⁻¹]
  have hmean : H⁻¹.toEuclideanLin (H.toEuclideanLin (bpskMod c)) = bpskMod c := by
    ext i
    change (H⁻¹ *ᵥ (H *ᵥ (bpskMod c).ofLp)) i = (bpskMod c) i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdetH, Matrix.one_mulVec]
  have hcov : H⁻¹ * (σwSq • (1 : Matrix (Fin n) (Fin n) ℝ)) * (H⁻¹)ᵀ =
      (linearChannelPrec H σwSq)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, twoTapISIPrec_inv h₁ hσ]
  rw [hmean, hcov]

/-- General causal two-tap Toeplitz convolution matrix `H_{i, i} = h₀`, `H_{i, i - 1} = h₁`, and
`0` elsewhere on `Fin n`. -/
def causalTwoTapMatrix (n : ℕ) (h₀ h₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then h₀ else if (j : ℕ) + 1 = (i : ℕ) then h₁ else 0

/-- Definitional unfolding lemma for `causalTwoTapMatrix`. -/
theorem causalTwoTapMatrix_def (n : ℕ) (h₀ h₁ : ℝ) :
    causalTwoTapMatrix n h₀ h₁ =
      Matrix.of fun i j : Fin n ↦
        if i = j then h₀ else if (j : ℕ) + 1 = (i : ℕ) then h₁ else 0 := by rfl

@[simp]
theorem causalTwoTapMatrix_apply (n : ℕ) (h₀ h₁ : ℝ) (i j : Fin n) :
    causalTwoTapMatrix n h₀ h₁ i j =
      if i = j then h₀ else if (j : ℕ) + 1 = (i : ℕ) then h₁ else 0 := by rfl

/-- `twoTapISIMatrix n h₁` is the unit-main-tap specialization `causalTwoTapMatrix n 1 h₁`. -/
theorem twoTapISIMatrix_eq_causalTwoTapMatrix (n : ℕ) (h₁ : ℝ) :
    twoTapISIMatrix n h₁ = causalTwoTapMatrix n 1 h₁ := by rfl

/-- `causalTwoTapMatrix n h₀ h₁` is Toeplitz for all `n, h₀, h₁`. -/
theorem causalTwoTapMatrix_isToeplitz (n : ℕ) (h₀ h₁ : ℝ) :
    (causalTwoTapMatrix n h₀ h₁).IsToeplitz := by
  rw [Matrix.isToeplitz_iff]
  intro i₁ j₁ i₂ j₂ hdiff
  simp only [causalTwoTapMatrix_apply]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

private theorem causalTwoTap_gram_first {n : ℕ} (hn : 2 ≤ n) (h₀ h₁ : ℝ) :
    ((causalTwoTapMatrix n h₀ h₁)ᵀ * causalTwoTapMatrix n h₀ h₁)
        ⟨0, by omega⟩ ⟨0, by omega⟩ = h₀ ^ 2 + h₁ ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h ↦ one_ne_zero (congrArg Fin.val h)
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
  have ht0 : (causalTwoTapMatrix n h₀ h₁)ᵀ i0 i0 * causalTwoTapMatrix n h₀ h₁ i0 i0 = h₀ ^ 2 := by
    simp only [Matrix.transpose_apply, causalTwoTapMatrix_apply, ↓reduceIte]; ring
  have ht1 : (causalTwoTapMatrix n h₀ h₁)ᵀ i0 i1 * causalTwoTapMatrix n h₀ h₁ i1 i0 = h₁ ^ 2 := by
    simp only [Matrix.transpose_apply, causalTwoTapMatrix_apply, hne, ↓reduceIte, i0, i1,
      zero_add]
    ring
  have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
      (causalTwoTapMatrix n h₀ h₁)ᵀ i0 k * causalTwoTapMatrix n h₀ h₁ k i0 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hk1 : k ≠ i1 := Finset.ne_of_mem_erase hk
    have hval1 : 0 + 1 ≠ (k : ℕ) := fun heq ↦ hk1 (Fin.ext heq.symm)
    simp [Matrix.transpose_apply, causalTwoTapMatrix_apply, hk0, hval1, i0]
  rw [ht0, ht1, hrest, add_zero]

private theorem causalTwoTap_gram_last {n : ℕ} (hn : 2 ≤ n) (h₀ h₁ : ℝ) :
    ((causalTwoTapMatrix n h₀ h₁)ᵀ * causalTwoTapMatrix n h₀ h₁)
        ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = h₀ ^ 2 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · simp only [Matrix.transpose_apply, causalTwoTapMatrix_apply, ↓reduceIte]; ring
  · intro k _ hk
    have hk_lt := k.isLt
    have hnot : (n - 1) + 1 ≠ (k : ℕ) := by omega
    simp [Matrix.transpose_apply, causalTwoTapMatrix_apply, hk, hnot]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private theorem causalTwoTap_gram_adj {n : ℕ} (hn : 2 ≤ n) (h₀ h₁ : ℝ) :
    ((causalTwoTapMatrix n h₀ h₁)ᵀ * causalTwoTapMatrix n h₀ h₁)
        ⟨0, by omega⟩ ⟨1, by omega⟩ = h₀ * h₁ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h ↦ one_ne_zero (congrArg Fin.val h)
  rw [Matrix.mul_apply, Finset.sum_eq_single i1]
  · simp only [Matrix.transpose_apply, causalTwoTapMatrix_apply, hne, ↓reduceIte, i0, i1,
      zero_add]
    ring
  · intro k _ hk1
    by_cases hk0 : k = i0
    · subst hk0
      simp [Matrix.transpose_apply, causalTwoTapMatrix_apply, hne.symm, i0, i1]
    · have hval1 : 0 + 1 ≠ (k : ℕ) := fun heq ↦ hk1 (Fin.ext heq.symm)
      simp [Matrix.transpose_apply, causalTwoTapMatrix_apply, hk0, hval1, i0]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i1))

/-- Finite-block boundary non-equivalence: for `2 ≤ n`, `0 < σSq`, `|ρ| < 1`, and `ρ ≠ 0`, no
causal two-tap Toeplitz matrix `H = causalTwoTapMatrix n h₀ h₁` and variance `σvSq > 0` satisfy
`gmPrec n σSq ρ = linearChannelPrec H σvSq`. -/
theorem not_exists_gmPrec_eq_linearChannelPrec_causalTwoTap {n : ℕ} (hn : 2 ≤ n)
    {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    ¬ ∃ (h₀ h₁ σvSq : ℝ), 0 < σvSq ∧
      gmPrec n σSq ρ = linearChannelPrec (causalTwoTapMatrix n h₀ h₁) σvSq := by
  rintro ⟨h₀, h₁, σvSq, hσv, heq⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hfirst : gmPrec n σSq ρ i0 i0 =
      linearChannelPrec (causalTwoTapMatrix n h₀ h₁) σvSq i0 i0 :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i0 i0) heq
  have hlast : gmPrec n σSq ρ ilast ilast =
      linearChannelPrec (causalTwoTapMatrix n h₀ h₁) σvSq ilast ilast :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ilast ilast) heq
  have hadj : gmPrec n σSq ρ i0 i1 = linearChannelPrec (causalTwoTapMatrix n h₀ h₁) σvSq i0 i1 :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i0 i1) heq
  rw [gmPrec_apply_first hn σSq ρ (i := i0) rfl, linearChannelPrec_apply,
    causalTwoTap_gram_first hn h₀ h₁] at hfirst
  rw [gmPrec_apply_last hn σSq ρ (i := ilast) rfl, linearChannelPrec_apply,
    causalTwoTap_gram_last hn h₀ h₁] at hlast
  have hadj_abs : Int.natAbs ((i0 : ℤ) - (i1 : ℤ)) = 1 := by
    change Int.natAbs ((0 : ℤ) - (1 : ℤ)) = 1; norm_num
  rw [gmPrec_apply_adj σSq ρ hadj_abs, linearChannelPrec_apply,
    causalTwoTap_gram_adj hn h₀ h₁] at hadj
  have hh1_sq : σvSq⁻¹ * h₁ ^ 2 = 0 := by linarith
  have hh1 : h₁ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hh1_sq).resolve_left (inv_ne_zero hσv.ne'))
  rw [hh1, mul_zero, mul_zero] at hadj
  have h1 : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  exact div_ne_zero (neg_ne_zero.mpr hρ0) (mul_ne_zero hσ.ne' h1.ne') hadj

end LinearGaussianAndTwoTapISI

section BlockProductMetric

/-- Coordinate embedding `(j, k) ↦ j * b + k` mapping block `j : Fin J` and intra-block index
`k : Fin b` into `Fin (J * b)`. -/
def blockIndex {J b : ℕ} (j : Fin J) (k : Fin b) : Fin (J * b) :=
  ⟨(j : ℕ) * b + (k : ℕ), by
    calc
      (j : ℕ) * b + (k : ℕ) < (j : ℕ) * b + b := Nat.add_lt_add_left k.isLt _
      _ = ((j : ℕ) + 1) * b := (Nat.succ_mul (j : ℕ) b).symm
      _ ≤ J * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.isLt)⟩

/-- Definitional unfolding lemma for `blockIndex`. -/
theorem blockIndex_def {J b : ℕ} (j : Fin J) (k : Fin b) :
    (blockIndex j k : ℕ) = (j : ℕ) * b + (k : ℕ) := by rfl

@[simp]
theorem val_blockIndex {J b : ℕ} (j : Fin J) (k : Fin b) :
    (blockIndex j k : ℕ) = (j : ℕ) * b + (k : ℕ) := by rfl

/-- Injectivity of `blockIndex j : Fin b → Fin (J * b)` for fixed block `j`. -/
theorem blockIndex_right_injective {J b : ℕ} (j : Fin J) :
    Function.Injective (blockIndex j : Fin b → Fin (J * b)) := by
  intro k₁ k₂ heq
  have hv : (j : ℕ) * b + (k₁ : ℕ) = (j : ℕ) * b + (k₂ : ℕ) := congrArg Fin.val heq
  exact Fin.ext (by omega)

/-- Equivalence `(Fin J × Fin b) ≃ Fin (J * b)` induced by consecutive block partitioning. -/
def blockIndexEquiv (J b : ℕ) : (Fin J × Fin b) ≃ Fin (J * b) where
  toFun p := blockIndex p.1 p.2
  invFun idx :=
    have hb_pos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · exact False.elim (Nat.not_lt_zero idx.1 (by simpa using idx.2))
      · exact hpos
    (⟨(idx : ℕ) / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr idx.isLt⟩,
      ⟨(idx : ℕ) % b, Nat.mod_lt _ hb_pos⟩)
  left_inv p := by
    rcases p with ⟨j, k⟩
    have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hdiv : ((j : ℕ) * b + (k : ℕ)) / b = (j : ℕ) := by
      rw [mul_comm (j : ℕ) b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod : ((j : ℕ) * b + (k : ℕ)) % b = (k : ℕ) := by
      rw [mul_comm (j : ℕ) b, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    ext <;> dsimp [blockIndex] <;> [exact hdiv; exact hmod]
  right_inv idx := by
    ext
    dsimp [blockIndex]
    rw [mul_comm (_ / b) b]
    exact Nat.div_add_mod (idx : ℕ) b

/-- Restriction `r_{B_j}` of a vector `v : EuclideanSpace ℝ (Fin (J * b))` to block
`j : Fin J`. -/
noncomputable def extractBlock {J b : ℕ} (j : Fin J)
    (v : EuclideanSpace ℝ (Fin (J * b))) : EuclideanSpace ℝ (Fin b) :=
  WithLp.toLp 2 (fun k : Fin b ↦ v (blockIndex j k))

/-- Definitional unfolding lemma for `extractBlock`. -/
theorem extractBlock_def {J b : ℕ} (j : Fin J) (v : EuclideanSpace ℝ (Fin (J * b))) :
    extractBlock j v = WithLp.toLp 2 (fun k : Fin b ↦ v (blockIndex j k)) := by rfl

@[simp]
theorem extractBlock_apply {J b : ℕ} (j : Fin J) (v : EuclideanSpace ℝ (Fin (J * b)))
    (k : Fin b) :
    extractBlock j v k = v (blockIndex j k) := by rfl

/-- Compatibility of `extractBlock` with BPSK modulation `bpskMod`. -/
theorem extractBlock_bpskMod {J b : ℕ} (j : Fin J) (c : Fin (J * b) → ZMod 2) :
    extractBlock j (bpskMod c) = bpskMod (fun k : Fin b ↦ c (blockIndex j k)) := by
  ext k; simp [extractBlock_apply, bpskMod_apply]

/-- Principal submatrix `Σ_{B_j, B_j}` of `cov` indexed by block `j : Fin J`. -/
def extractPrincipalBlock {J b : ℕ} (j : Fin J)
    (cov : Matrix (Fin (J * b)) (Fin (J * b)) ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  cov.submatrix (blockIndex j) (blockIndex j)

/-- Definitional unfolding lemma for `extractPrincipalBlock`. -/
theorem extractPrincipalBlock_def {J b : ℕ} (j : Fin J)
    (cov : Matrix (Fin (J * b)) (Fin (J * b)) ℝ) :
    extractPrincipalBlock j cov = cov.submatrix (blockIndex j) (blockIndex j) := by rfl

@[simp]
theorem extractPrincipalBlock_apply {J b : ℕ} (j : Fin J)
    (cov : Matrix (Fin (J * b)) (Fin (J * b)) ℝ) (k₁ k₂ : Fin b) :
    extractPrincipalBlock j cov k₁ k₂ = cov (blockIndex j k₁) (blockIndex j k₂) := by rfl

/-- Positive definiteness of every principal block `extractPrincipalBlock j cov` when
`cov.PosDef`. -/
theorem extractPrincipalBlock_posDef {J b : ℕ} (j : Fin J)
    {cov : Matrix (Fin (J * b)) (Fin (J * b)) ℝ} (hcov : cov.PosDef) :
    (extractPrincipalBlock j cov).PosDef :=
  hcov.submatrix (blockIndex_right_injective j)

/-- Block-product Gaussian approximation metric summing marginal block quadratic energies
`quadEnergy (extractPrincipalBlock j cov)⁻¹ (extractBlock j r) (extractBlock j (bpskMod c))`
over `j : Fin J`. -/
noncomputable def blockProductEnergy {J b : ℕ}
    (cov : Matrix (Fin (J * b)) (Fin (J * b)) ℝ)
    (r : EuclideanSpace ℝ (Fin (J * b))) (c : Fin (J * b) → ZMod 2) : ℝ :=
  ∑ j : Fin J,
    quadEnergy (extractPrincipalBlock j cov)⁻¹ (extractBlock j r) (extractBlock j (bpskMod c))

/-- Definitional unfolding lemma for `blockProductEnergy`. -/
theorem blockProductEnergy_def {J b : ℕ}
    (cov : Matrix (Fin (J * b)) (Fin (J * b)) ℝ)
    (r : EuclideanSpace ℝ (Fin (J * b))) (c : Fin (J * b) → ZMod 2) :
    blockProductEnergy cov r c =
      ∑ j : Fin J,
        quadEnergy (extractPrincipalBlock j cov)⁻¹
          (extractBlock j r) (extractBlock j (bpskMod c)) := by rfl

/-- Factored `(1 / 2) * ∑_j ...` quadratic-form expression of `blockProductEnergy`. -/
theorem blockProductEnergy_eq_half_sum {J b : ℕ}
    (cov : Matrix (Fin (J * b)) (Fin (J * b)) ℝ)
    (r : EuclideanSpace ℝ (Fin (J * b))) (c : Fin (J * b) → ZMod 2) :
    blockProductEnergy cov r c =
      (1 / 2 : ℝ) * ∑ j : Fin J,
        dotProduct ((extractBlock j r).ofLp - (extractBlock j (bpskMod c)).ofLp)
          ((extractPrincipalBlock j cov)⁻¹ *ᵥ
            ((extractBlock j r).ofLp - (extractBlock j (bpskMod c)).ofLp)) := by
  rw [blockProductEnergy_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ quadEnergy_def _ _ _

/-- Up to codeword-independent constants, `blockProductEnergy cov r c` equals the negative
logarithm of the product of marginal block Gaussian likelihoods when `cov.PosDef`. -/
theorem neg_log_prod_block_multivariateGaussianPDFReal_eq {J b : ℕ}
    {cov : Matrix (Fin (J * b)) (Fin (J * b)) ℝ} (hcov : cov.PosDef)
    (r : EuclideanSpace ℝ (Fin (J * b))) (c : Fin (J * b) → ZMod 2) :
    -Real.log (∏ j : Fin J,
        multivariateGaussianPDFReal (extractBlock j (bpskMod c))
          (extractPrincipalBlock j cov) (extractBlock j r)) =
      blockProductEnergy cov r c +
        ∑ j : Fin J, ((b : ℝ) / 2 * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * Real.log (extractPrincipalBlock j cov).det) := by
  have hpos : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      multivariateGaussianPDFReal (extractBlock j (bpskMod c))
        (extractPrincipalBlock j cov) (extractBlock j r) ≠ 0 :=
    fun j _ ↦ (multivariateGaussianPDFReal_pos
      (extractPrincipalBlock_posDef j hcov).det_pos _ _).ne'
  rw [Real.log_prod hpos, ← Finset.sum_neg_distrib, blockProductEnergy_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := extractPrincipalBlock_posDef j hcov
  rw [multivariateGaussianPDFReal_eq_scale_mul_exp]
  have hpi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have ha : (2 * Real.pi) ^ (-(b : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpi_pos _)
  have hb : (extractPrincipalBlock j cov).det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hj.det_pos _)
  have hc : Real.exp (-quadEnergy (extractPrincipalBlock j cov)⁻¹
      (extractBlock j r) (extractBlock j (bpskMod c))) ≠ 0 := ne_of_gt (Real.exp_pos _)
  rw [Real.log_mul (mul_ne_zero ha hb) hc, Real.log_mul ha hb,
    Real.log_rpow hpi_pos, Real.log_rpow hj.det_pos, Real.log_exp]
  ring

/-- In the memoryless isotropic case `cov = σSq • 1` (`0 < σSq`), `blockProductEnergy` coincides
identically with `codewordEnergy cov⁻¹ r c`. -/
theorem blockProductEnergy_smul_one {J b : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (r : EuclideanSpace ℝ (Fin (J * b))) (c : Fin (J * b) → ZMod 2) :
    blockProductEnergy (σSq • (1 : Matrix (Fin (J * b)) (Fin (J * b)) ℝ)) r c =
      codewordEnergy (σSq • (1 : Matrix (Fin (J * b)) (Fin (J * b)) ℝ))⁻¹ r c := by
  have hinv_full : (σSq • (1 : Matrix (Fin (J * b)) (Fin (J * b)) ℝ))⁻¹ =
      σSq⁻¹ • (1 : Matrix (Fin (J * b)) (Fin (J * b)) ℝ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ.ne', one_smul,
      Matrix.mul_one])
  have hinv_blk : ∀ j : Fin J,
      (extractPrincipalBlock j (σSq • (1 : Matrix (Fin (J * b)) (Fin (J * b)) ℝ)))⁻¹ =
        σSq⁻¹ • (1 : Matrix (Fin b) (Fin b) ℝ) := fun j ↦ by
    have hblk : extractPrincipalBlock j (σSq • (1 : Matrix (Fin (J * b)) (Fin (J * b)) ℝ)) =
        σSq • (1 : Matrix (Fin b) (Fin b) ℝ) := by
      ext k₁ k₂
      simp [extractPrincipalBlock_apply, Matrix.one_apply, (blockIndex_right_injective j).eq_iff]
    rw [hblk]
    exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ.ne', one_smul,
      Matrix.mul_one])
  rw [blockProductEnergy_def, codewordEnergy_eq_quadEnergy, hinv_full, quadEnergy_def]
  simp_rw [hinv_blk, quadEnergy_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [← Fintype.sum_prod_type' (fun j k ↦
    ((extractBlock j r).ofLp - (extractBlock j (bpskMod c)).ofLp) k *
      ((extractBlock j r).ofLp - (extractBlock j (bpskMod c)).ofLp) k)]
  exact Equiv.sum_comp (blockIndexEquiv J b) (fun idx ↦
    (r.ofLp - (bpskMod c).ofLp) idx * (r.ofLp - (bpskMod c).ofLp) idx)

/-- Memoryless Gauss–Markov specialization (`ρ = 0`): `blockProductEnergy (gmCov (J * b) σSq 0)`
equals `codewordEnergy (gmPrec (J * b) σSq 0)` whenever `0 < σSq`. -/
theorem blockProductEnergy_gmCov_zero {J b : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (r : EuclideanSpace ℝ (Fin (J * b))) (c : Fin (J * b) → ZMod 2) :
    blockProductEnergy (gmCov (J * b) σSq 0) r c =
      codewordEnergy (gmPrec (J * b) σSq 0) r c := by
  have hρ : |(0 : ℝ)| < 1 := by norm_num
  rw [← gmCov_inv (J * b) hσ hρ, gmCov_zero_rho]
  exact blockProductEnergy_smul_one hσ r c

/-- Shift invariance of principal blocks of `gmCov`: every `b × b` principal block equals
`gmCov b σSq ρ`. -/
theorem extractPrincipalBlock_gmCov {J b : ℕ} (j : Fin J) (σSq ρ : ℝ) :
    extractPrincipalBlock j (gmCov (J * b) σSq ρ) = gmCov b σSq ρ := by
  ext k₁ k₂; simp only [extractPrincipalBlock_apply, gmCov_apply, val_blockIndex]; congr 2; omega

/-- Artificial block-boundary discrepancy: for `2 ≤ J`, `2 ≤ b`, `0 < σSq`, `|ρ| < 1`, and
`ρ ≠ 0`, `(extractPrincipalBlock 0 cov)⁻¹ ≠ extractPrincipalBlock 0 (cov⁻¹)`. -/
theorem extractPrincipalBlock_gmCov_inv_ne_of_two_le {J b : ℕ} (hJ : 2 ≤ J) (hb : 2 ≤ b)
    {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    (extractPrincipalBlock ⟨0, by omega⟩ (gmCov (J * b) σSq ρ))⁻¹ ≠
      extractPrincipalBlock ⟨0, by omega⟩ ((gmCov (J * b) σSq ρ)⁻¹) := by
  intro heq
  let j0 : Fin J := ⟨0, by omega⟩
  let kb : Fin b := ⟨b - 1, by omega⟩
  have hentry : (extractPrincipalBlock j0 (gmCov (J * b) σSq ρ))⁻¹ kb kb =
      extractPrincipalBlock j0 ((gmCov (J * b) σSq ρ)⁻¹) kb kb :=
    congrArg (fun M : Matrix (Fin b) (Fin b) ℝ ↦ M kb kb) heq
  rw [extractPrincipalBlock_gmCov j0 σSq ρ, gmCov_inv b hσ hρ,
    gmPrec_apply_last hb σSq ρ (i := kb) rfl] at hentry
  have hval : (blockIndex j0 kb : ℕ) = b - 1 := by simp [j0, kb]
  have hint0 : 0 < (blockIndex j0 kb : ℕ) := by omega
  have hintn : (blockIndex j0 kb : ℕ) < J * b - 1 := by
    have h2b : 2 * b ≤ J * b := Nat.mul_le_mul_right b hJ
    omega
  rw [gmCov_inv (J * b) hσ hρ, extractPrincipalBlock_apply,
    gmPrec_apply_interior σSq ρ hint0 hintn] at hentry
  have h1 : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  have hdenom : σSq * (1 - ρ ^ 2) ≠ 0 := mul_ne_zero hσ.ne' h1.ne'
  have hnum : (1 : ℝ) = 1 + ρ ^ 2 := by
    have hmul : 1 / (σSq * (1 - ρ ^ 2)) * (σSq * (1 - ρ ^ 2)) =
        (1 + ρ ^ 2) / (σSq * (1 - ρ ^ 2)) * (σSq * (1 - ρ ^ 2)) :=
      congrArg (· * (σSq * (1 - ρ ^ 2))) hentry
    rwa [div_mul_cancel₀ _ hdenom, div_mul_cancel₀ _ hdenom] at hmul
  exact hρ0 (sq_eq_zero_iff.mp (by linarith))

/-- Concrete `4 × 4` (`J = 2`, `b = 2`) stationary Gauss–Markov boundary discrepancy witness at
`σ² = 1` and `ρ = 1 / 2`: `(extractPrincipalBlock 0 cov)⁻¹ ≠ extractPrincipalBlock 0 (cov⁻¹)`. -/
theorem extractPrincipalBlock_gmCov_four_inv_ne :
    (extractPrincipalBlock (J := 2) (b := 2) 0 (gmCov 4 1 (1 / 2)))⁻¹ ≠
      extractPrincipalBlock (J := 2) (b := 2) 0 ((gmCov 4 1 (1 / 2))⁻¹) :=
  extractPrincipalBlock_gmCov_inv_ne_of_two_le (by omega) (by omega) one_pos
    (by norm_num) (by norm_num)

end BlockProductMetric

section BenchmarkWitness

/-- Joint non-vacuity benchmark witness instantiating precision diagonal loading, banded Cholesky
whitening, the `n = 64` (`h₁ = 1 / 2`, `σ_w² = 4 / 5`) causal two-tap ISI channel, causal two-tap
Toeplitz boundary non-equivalence with `gmPrec`, and `4 × 4` block-product discrepancy. -/
theorem whitening_equivalence_benchmark_witness :
    (modifiedPrecision (bandTruncate 1) (1 / 2) (gmPrec 4 1 (1 / 2))).PosDef ∧
      (∃! U : Matrix (Fin 4) (Fin 4) ℝ,
        U.IsUpperTriangular ∧ (∀ i : Fin 4, 0 < U i i) ∧ Uᵀ * U = gmPrec 4 1 (1 / 2)) ∧
      (linearChannelPrec (twoTapISIMatrix 64 (1 / 2)) (4 / 5)).PosDef ∧
      Matrix.HasBandwidth (linearChannelPrec (twoTapISIMatrix 64 (1 / 2)) (4 / 5)) 1 ∧
      (∀ (rBar : EuclideanSpace ℝ (Fin 64)) (c : Fin 64 → ZMod 2),
        codewordEnergy (linearChannelPrec (twoTapISIMatrix 64 (1 / 2)) (4 / 5))
            ((twoTapISIMatrix 64 (1 / 2))⁻¹.toEuclideanLin rBar) c =
          (1 / (2 * (4 / 5 : ℝ))) *
            ‖rBar - (twoTapISIMatrix 64 (1 / 2)).toEuclideanLin (bpskMod c)‖ ^ 2) ∧
      (¬ ∃ (h₀ h₁ σvSq : ℝ), 0 < σvSq ∧
        gmPrec 4 1 (1 / 2) = linearChannelPrec (causalTwoTapMatrix 4 h₀ h₁) σvSq) ∧
      (extractPrincipalBlock (J := 2) (b := 2) 0 (gmCov 4 1 (1 / 2)))⁻¹ ≠
        extractPrincipalBlock (J := 2) (b := 2) 0 ((gmCov 4 1 (1 / 2))⁻¹) := by
  have hgm : (gmPrec 4 1 (1 / 2)).PosDef := gmPrec_posDef 4 one_pos (by norm_num)
  have hbw : bandTruncate 1 (gmPrec 4 1 (1 / 2)) = gmPrec 4 1 (1 / 2) :=
    (bandTruncate_eq_self_iff 1 _).mpr (gmPrec_hasHalfBandwidth 4 1 (1 / 2))
  refine ⟨modifiedPrecision_posDef_of_posDef (hbw.symm ▸ hgm) (by norm_num),
    hgm.existsUnique_isUpperTriangular_transpose_mul_self,
    twoTapISIPrec_posDef 64 (1 / 2) (by norm_num),
    twoTapISIPrec_hasHalfBandwidth 64 (1 / 2) (4 / 5),
    isi_metric_equivalence (1 / 2) (by norm_num),
    not_exists_gmPrec_eq_linearChannelPrec_causalTwoTap (by omega) one_pos
      (by norm_num) (by norm_num),
    extractPrincipalBlock_gmCov_four_inv_ne⟩

end BenchmarkWitness

end Papers.arxiv_2607_28363
