module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis N. Páez-Chala, Alfred Peris,
   "Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
   Transitions", arXiv:2610.29485, https://arxiv.org/abs/2610.29485. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WaveletMRA.DiscreteHaar.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar Transform and Dyadic Multiresolution Analysis (Section 3)

Formalization under standard Lean axioms of the Haar transform and discrete multiresolution
analysis (MRA) from Section 3 of Dennis N. Páez-Chala and Alfred Peris, *"Frequency Structure of
AMM Liquidity Pools: A Multiresolution Analysis of Regime Transitions"* (`arXiv:2610.29485`):

1. **Haar Mother Wavelet and Scaling Vector (Section 3.1)**: normalized 2-tap Haar mother wavelet
   `ψ = (1 / √2, -1 / √2)` and scaling vector `φ = (1 / √2, 1 / √2)` (`haarMotherCoord`,
   `haarMotherWavelet`, `haarScalingCoord`, `haarScalingVector`), zero-sum and unit-norm
   properties, Euclidean orthogonality, normalized-average / normalized-difference formulas, and
   two-point orthonormal energy conservation (`haarPair_orthonormal_energy`).
2. **Multiresolution Analysis (MRA) and Discrete Parseval's Theorem (Section 3.2)**: dyadic Haar
   DWT approximation and detail coefficients (`mraApproxCoeff`, `mraDetailCoeff`),
   piecewise-constant reconstructed signals (`mraApproxSignal`, `mraDetailSignal`), exact MRA
   decomposition (`mra_decomposition`), and Discrete Parseval's Theorem (`mra_parseval_energy`,
   `mra_parseval_energy_two_pow`, `mra_signal_parseval_energy`).

## Main declarations

- `Papers.arxiv_2610_29485.haarMotherCoord`, `Papers.arxiv_2610_29485.haarMotherWavelet`,
  `Papers.arxiv_2610_29485.haarScalingCoord`, `Papers.arxiv_2610_29485.haarScalingVector`,
  `Papers.arxiv_2610_29485.haarMotherWavelet_sum_eq_zero`,
  `Papers.arxiv_2610_29485.haarMotherWavelet_norm_sq_eq_one`,
  `Papers.arxiv_2610_29485.haarScalingVector_norm_sq_eq_one`,
  `Papers.arxiv_2610_29485.haarScalingVector_inner_mother_eq_zero`,
  `Papers.arxiv_2610_29485.haarPair_orthonormal`,
  `Papers.arxiv_2610_29485.haarPair_orthonormal_energy`.
- `Papers.arxiv_2610_29485.mraApproxCoeff`, `Papers.arxiv_2610_29485.mraDetailCoeff`,
  `Papers.arxiv_2610_29485.mraApproxSignal`, `Papers.arxiv_2610_29485.mraDetailSignal`,
  `Papers.arxiv_2610_29485.mra_decomposition`, `Papers.arxiv_2610_29485.mra_parseval_energy`,
  `Papers.arxiv_2610_29485.mra_parseval_energy_two_pow`,
  `Papers.arxiv_2610_29485.mra_signal_parseval_energy`.

## Source correspondence

- `AMM_MRA.tex`:
  - Section 3.1:
    `haarMotherCoord`, `haarMotherWavelet`, `haarScalingCoord`, `haarScalingVector`,
    `haarMotherWavelet_sum_eq_zero`, `haarMotherWavelet_norm_sq_eq_one`,
    `haarScalingVector_norm_sq_eq_one`, `haarScalingVector_inner_mother_eq_zero`,
    `haarPair_orthonormal_energy`.
  - Section 3.2: `mraApproxCoeff`, `mraDetailCoeff`, `mraApproxSignal`, `mraDetailSignal`,
    `mra_decomposition`, `mra_parseval_energy`, `mra_parseval_energy_two_pow`,
    `mra_signal_parseval_energy`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2610_29485

/-! ### 1. Haar Mother Wavelet and Scaling Vector (Section 3.1) -/

/-- Coordinate vector of the discrete Haar mother wavelet `(1 / √2, -1 / √2)` on `Fin 2`. -/
noncomputable def haarMotherCoord : Fin 2 → ℝ := Analysis.haarMotherVec

/-- Definitional equation for `haarMotherCoord`. -/
theorem haarMotherCoord_def : haarMotherCoord = Analysis.haarMotherVec := by rfl

/-- Explicit 2-tuple form of `haarMotherCoord`. -/
theorem haarMotherCoord_eq_vec : haarMotherCoord = ![1 / √2, -1 / √2] :=
  Analysis.haarMotherVec_def

/-- Evaluation of `haarMotherCoord` at index `0`. -/
@[simp] theorem haarMotherCoord_zero : haarMotherCoord 0 = 1 / √2 :=
  Analysis.haarMotherVec_zero

/-- Evaluation of `haarMotherCoord` at index `1`. -/
@[simp] theorem haarMotherCoord_one : haarMotherCoord 1 = -1 / √2 :=
  Analysis.haarMotherVec_one

/-- The Haar mother wavelet `ψ = (1 / √2, -1 / √2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def haarMotherWavelet : EuclideanSpace ℝ (Fin 2) := Analysis.haarMotherEuclidean

/-- Definitional equation for `haarMotherWavelet`. -/
theorem haarMotherWavelet_def : haarMotherWavelet = Analysis.haarMotherEuclidean := by rfl

/-- Coordinate evaluation of `haarMotherWavelet`. -/
@[simp] theorem haarMotherWavelet_apply (i : Fin 2) :
    haarMotherWavelet i = haarMotherCoord i :=
  Analysis.haarMotherEuclidean_apply i

/-- Coordinate vector of the discrete Haar scaling vector `(1 / √2, 1 / √2)` on `Fin 2`. -/
noncomputable def haarScalingCoord : Fin 2 → ℝ := Analysis.haarScalingVec

/-- Definitional equation for `haarScalingCoord`. -/
theorem haarScalingCoord_def : haarScalingCoord = Analysis.haarScalingVec := by rfl

/-- Explicit 2-tuple form of `haarScalingCoord`. -/
theorem haarScalingCoord_eq_vec : haarScalingCoord = ![1 / √2, 1 / √2] :=
  Analysis.haarScalingVec_def

/-- Evaluation of `haarScalingCoord` at index `0`. -/
@[simp] theorem haarScalingCoord_zero : haarScalingCoord 0 = 1 / √2 :=
  Analysis.haarScalingVec_zero

/-- Evaluation of `haarScalingCoord` at index `1`. -/
@[simp] theorem haarScalingCoord_one : haarScalingCoord 1 = 1 / √2 :=
  Analysis.haarScalingVec_one

/-- The Haar scaling vector `φ = (1 / √2, 1 / √2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def haarScalingVector : EuclideanSpace ℝ (Fin 2) := Analysis.haarScalingEuclidean

/-- Definitional equation for `haarScalingVector`. -/
theorem haarScalingVector_def : haarScalingVector = Analysis.haarScalingEuclidean := by rfl

/-- Coordinate evaluation of `haarScalingVector`. -/
@[simp] theorem haarScalingVector_apply (i : Fin 2) :
    haarScalingVector i = haarScalingCoord i :=
  Analysis.haarScalingEuclidean_apply i

/-- The coordinates of the Haar mother wavelet sum to `0`. -/
theorem haarMotherWavelet_sum_eq_zero : ∑ i : Fin 2, haarMotherCoord i = 0 :=
  Analysis.sum_haarMotherVec_eq_zero

/-- The squared coordinates of the Haar mother wavelet sum to `1`. -/
theorem haarMotherCoord_sum_sq_eq_one : ∑ i : Fin 2, haarMotherCoord i ^ 2 = 1 :=
  Analysis.sum_sq_haarMotherVec_eq_one

/-- The Haar mother wavelet has unit squared Euclidean norm `‖haarMotherWavelet‖ ^ 2 = 1`. -/
theorem haarMotherWavelet_norm_sq_eq_one : ‖haarMotherWavelet‖ ^ 2 = 1 :=
  Analysis.norm_sq_haarMotherEuclidean_eq_one

/-- The Haar mother wavelet has unit Euclidean norm `‖haarMotherWavelet‖ = 1`. -/
theorem haarMotherWavelet_norm_eq_one : ‖haarMotherWavelet‖ = 1 :=
  Analysis.norm_haarMotherEuclidean_eq_one

/-- The squared coordinates of the Haar scaling vector sum to `1`. -/
theorem haarScalingCoord_sum_sq_eq_one : ∑ i : Fin 2, haarScalingCoord i ^ 2 = 1 :=
  Analysis.sum_sq_haarScalingVec_eq_one

/-- The Haar scaling vector has unit squared Euclidean norm `‖haarScalingVector‖ ^ 2 = 1`. -/
theorem haarScalingVector_norm_sq_eq_one : ‖haarScalingVector‖ ^ 2 = 1 :=
  Analysis.norm_sq_haarScalingEuclidean_eq_one

/-- The Haar scaling vector has unit Euclidean norm `‖haarScalingVector‖ = 1`. -/
theorem haarScalingVector_norm_eq_one : ‖haarScalingVector‖ = 1 :=
  Analysis.norm_haarScalingEuclidean_eq_one

/-- The Haar scaling and mother coordinate vectors have dot product `0`. -/
theorem haarScalingCoord_dot_mother_eq_zero :
    ∑ i : Fin 2, haarScalingCoord i * haarMotherCoord i = 0 :=
  Analysis.dot_haarScalingVec_haarMotherVec_eq_zero

/-- The Haar scaling vector and Haar mother wavelet are orthogonal in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem haarScalingVector_inner_mother_eq_zero :
    ⟪haarScalingVector, haarMotherWavelet⟫_ℝ = 0 :=
  Analysis.inner_haarScalingEuclidean_haarMotherEuclidean_eq_zero

/-- The pair `(haarScalingVector, haarMotherWavelet)` is orthonormal in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem haarPair_orthonormal :
    Orthonormal ℝ ![haarScalingVector, haarMotherWavelet] :=
  Analysis.orthonormal_haarEuclidean

/-- Applying `haarScalingCoord` to a pair `(u, v)` computes its normalized average
`(u + v) / √2`. -/
theorem haarScalingCoord_dot_pair (u v : ℝ) :
    ∑ i : Fin 2, haarScalingCoord i * ![u, v] i = (u + v) / √2 := by
  rw [Fin.sum_univ_two]
  simp only [haarScalingCoord_zero, haarScalingCoord_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Applying `haarMotherCoord` to a pair `(u, v)` computes its normalized difference
`(u - v) / √2`. -/
theorem haarMotherCoord_dot_pair (u v : ℝ) :
    ∑ i : Fin 2, haarMotherCoord i * ![u, v] i = (u - v) / √2 := by
  rw [Fin.sum_univ_two]
  simp only [haarMotherCoord_zero, haarMotherCoord_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Orthonormal two-point energy conservation for the Haar scaling and mother filter pair. -/
theorem haarPair_orthonormal_energy (u v : ℝ) :
    (∑ i : Fin 2, haarScalingCoord i * ![u, v] i) ^ 2 +
      (∑ i : Fin 2, haarMotherCoord i * ![u, v] i) ^ 2 = u ^ 2 + v ^ 2 := by
  rw [haarScalingCoord_dot_pair, haarMotherCoord_dot_pair]
  exact Analysis.two_point_haar_energy_conservation u v

/-! ### 2. Multiresolution Analysis (MRA) and Discrete Parseval's Theorem (Section 3.2) -/

/-- Level-`j` dyadic Haar MRA approximation coefficient `a_{j,k}` of `f : ℕ → ℝ`. -/
noncomputable def mraApproxCoeff (f : ℕ → ℝ) (j k : ℕ) : ℝ :=
  Analysis.haarDwtApprox f j k

/-- Definitional equation for `mraApproxCoeff`. -/
theorem mraApproxCoeff_def (f : ℕ → ℝ) (j k : ℕ) :
    mraApproxCoeff f j k = Analysis.haarDwtApprox f j k := by rfl

/-- At level `0`, `mraApproxCoeff f 0 k` equals `f k`. -/
@[simp] theorem mraApproxCoeff_zero (f : ℕ → ℝ) (k : ℕ) : mraApproxCoeff f 0 k = f k := by rfl

/-- Recursive step relation for `mraApproxCoeff` at level `j + 1`. -/
@[simp] theorem mraApproxCoeff_succ (f : ℕ → ℝ) (j k : ℕ) :
    mraApproxCoeff f (j + 1) k =
      (mraApproxCoeff f j (2 * k) + mraApproxCoeff f j (2 * k + 1)) / √2 := by rfl

/-- Dyadic block-sum formula for `mraApproxCoeff`. -/
theorem mraApproxCoeff_eq_block_sum (f : ℕ → ℝ) (j k : ℕ) :
    mraApproxCoeff f j k =
      (∑ r ∈ Finset.range (2 ^ j), f (2 ^ j * k + r)) / √(2 ^ j) :=
  Analysis.haarDwtApprox_eq_block_sum f j k

/-- Level-`j` dyadic Haar MRA detail coefficient `d_{j,k}` of `f : ℕ → ℝ`. -/
noncomputable def mraDetailCoeff (f : ℕ → ℝ) (j k : ℕ) : ℝ :=
  Analysis.haarDwtDetail f j k

/-- Definitional equation for `mraDetailCoeff`. -/
theorem mraDetailCoeff_def (f : ℕ → ℝ) (j k : ℕ) :
    mraDetailCoeff f j k = Analysis.haarDwtDetail f j k := by rfl

/-- At level `0`, `mraDetailCoeff f 0 k` equals `0`. -/
@[simp] theorem mraDetailCoeff_zero (f : ℕ → ℝ) (k : ℕ) : mraDetailCoeff f 0 k = 0 := by rfl

/-- Recursive step relation for `mraDetailCoeff` at level `j + 1`. -/
@[simp] theorem mraDetailCoeff_succ (f : ℕ → ℝ) (j k : ℕ) :
    mraDetailCoeff f (j + 1) k =
      (mraApproxCoeff f j (2 * k) - mraApproxCoeff f j (2 * k + 1)) / √2 := by rfl

/-- Reconstructed MRA approximation signal `A_j` of `f : ℕ → ℝ` at level `j` and index `n`. -/
noncomputable def mraApproxSignal (f : ℕ → ℝ) (j n : ℕ) : ℝ :=
  Analysis.haarMraApprox f j n

/-- Definitional equation for `mraApproxSignal`. -/
theorem mraApproxSignal_def (f : ℕ → ℝ) (j n : ℕ) :
    mraApproxSignal f j n = Analysis.haarMraApprox f j n := by rfl

/-- At level `0`, `mraApproxSignal f 0 n` recovers `f n`. -/
@[simp] theorem mraApproxSignal_zero (f : ℕ → ℝ) (n : ℕ) : mraApproxSignal f 0 n = f n :=
  Analysis.haarMraApprox_zero f n

/-- Expression of `mraApproxSignal f j n` in terms of `mraApproxCoeff`. -/
theorem mraApproxSignal_eq_coeff (f : ℕ → ℝ) (j n : ℕ) :
    mraApproxSignal f j n = mraApproxCoeff f j (n / 2 ^ j) / √(2 ^ j) :=
  Analysis.haarMraApprox_def f j n

/-- Block-average representation of `mraApproxSignal f j n`. -/
theorem mraApproxSignal_eq_block_avg (f : ℕ → ℝ) (j n : ℕ) :
    mraApproxSignal f j n =
      (∑ r ∈ Finset.range (2 ^ j), f (2 ^ j * (n / 2 ^ j) + r)) / (2 ^ j : ℝ) :=
  Analysis.haarMraApprox_eq_block_avg f j n

/-- Reconstructed MRA detail signal `D_j` of `f : ℕ → ℝ` at level `j` and index `n`. -/
noncomputable def mraDetailSignal (f : ℕ → ℝ) (j n : ℕ) : ℝ :=
  Analysis.haarMraDetail f j n

/-- Definitional equation for `mraDetailSignal`. -/
theorem mraDetailSignal_def (f : ℕ → ℝ) (j n : ℕ) :
    mraDetailSignal f j n = Analysis.haarMraDetail f j n := by rfl

/-- At level `0`, `mraDetailSignal f 0 n` equals `0`. -/
@[simp] theorem mraDetailSignal_zero (f : ℕ → ℝ) (n : ℕ) : mraDetailSignal f 0 n = 0 :=
  Analysis.haarMraDetail_zero f n

/-- Expression of `mraDetailSignal f j n` as an inter-level approximation difference. -/
theorem mraDetailSignal_eq_sub (f : ℕ → ℝ) (j n : ℕ) :
    mraDetailSignal f j n = mraApproxSignal f (j - 1) n - mraApproxSignal f j n :=
  Analysis.haarMraDetail_def f j n

/-- Step formula for `mraDetailSignal` at level `j + 1`. -/
@[simp] theorem mraDetailSignal_succ (f : ℕ → ℝ) (j n : ℕ) :
    mraDetailSignal f (j + 1) n = mraApproxSignal f j n - mraApproxSignal f (j + 1) n := by
  rw [mraDetailSignal_eq_sub, Nat.add_sub_cancel]

/-- Exact multiresolution decomposition of a discrete signal `f : ℕ → ℝ` at level `J`:
`f n = mraApproxSignal f J n + ∑ j ∈ Finset.Icc 1 J, mraDetailSignal f j n`. -/
theorem mra_decomposition (f : ℕ → ℝ) (J n : ℕ) :
    f n = mraApproxSignal f J n + ∑ j ∈ Finset.Icc 1 J, mraDetailSignal f j n :=
  Analysis.haarMra_decomposition f J n

/-- Discrete Parseval's Theorem for the `J`-level dyadic Haar MRA on `Finset.range (2 ^ J * M)`:
the total signal energy equals the coarse approximation energy plus the sum of detail energies
across levels `1 ≤ j ≤ J`. -/
theorem mra_parseval_energy (f : ℕ → ℝ) (J M : ℕ) :
    ∑ n ∈ Finset.range (2 ^ J * M), f n ^ 2 =
      ∑ k ∈ Finset.range M, mraApproxCoeff f J k ^ 2 +
        ∑ j ∈ Finset.Icc 1 J,
          ∑ k ∈ Finset.range (2 ^ (J - j) * M), mraDetailCoeff f j k ^ 2 :=
  Analysis.haarMra_parseval_energy f J M

/-- Dyadic length specialization of Discrete Parseval's Theorem on `Finset.range (2 ^ K)` for
`J ≤ K` with explicit exponent differences `2 ^ (K - J)` and `2 ^ (K - j)`. -/
theorem mra_parseval_energy_two_pow_sub (f : ℕ → ℝ) {J K : ℕ} (hJK : J ≤ K) :
    ∑ n ∈ Finset.range (2 ^ K), f n ^ 2 =
      ∑ k ∈ Finset.range (2 ^ (K - J)), mraApproxCoeff f J k ^ 2 +
        ∑ j ∈ Finset.Icc 1 J,
          ∑ k ∈ Finset.range (2 ^ (K - j)), mraDetailCoeff f j k ^ 2 := by
  have hpowK : 2 ^ K = 2 ^ J * 2 ^ (K - J) := by
    rw [← pow_add, Nat.add_sub_cancel' hJK]
  rw [hpowK, mra_parseval_energy f J (2 ^ (K - J))]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
  have hexp : (J - j) + (K - J) = K - j := by omega
  rw [← pow_add, hexp]

/-- Dyadic length specialization of Discrete Parseval's Theorem for `N = 2 ^ K` and `J ≤ K`
expressed with quotient block counts `N / 2 ^ J` and `N / 2 ^ j`. -/
theorem mra_parseval_energy_two_pow (f : ℕ → ℝ) {N J K : ℕ} (hN : N = 2 ^ K) (hJK : J ≤ K) :
    ∑ n ∈ Finset.range N, f n ^ 2 =
      ∑ k ∈ Finset.range (N / 2 ^ J), mraApproxCoeff f J k ^ 2 +
        ∑ j ∈ Finset.Icc 1 J,
          ∑ k ∈ Finset.range (N / 2 ^ j), mraDetailCoeff f j k ^ 2 := by
  subst hN
  have hdiv : ∀ m : ℕ, m ≤ K → 2 ^ K / 2 ^ m = 2 ^ (K - m) := fun m hm ↦ by
    have hpow : 2 ^ K = 2 ^ m * 2 ^ (K - m) := by rw [← pow_add, Nat.add_sub_cancel' hm]
    rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hdiv J hJK, mra_parseval_energy_two_pow_sub f hJK]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hdiv j ((Finset.mem_Icc.mp hj).2.trans hJK)]

/-- Signal-domain Discrete Parseval identity for the `J`-level Haar MRA. -/
theorem mra_signal_parseval_energy (f : ℕ → ℝ) (J M : ℕ) :
    ∑ n ∈ Finset.range (2 ^ J * M), f n ^ 2 =
      ∑ n ∈ Finset.range (2 ^ J * M), mraApproxSignal f J n ^ 2 +
        ∑ j ∈ Finset.Icc 1 J,
          ∑ n ∈ Finset.range (2 ^ J * M), mraDetailSignal f j n ^ 2 :=
  Analysis.haarMra_signal_parseval_energy f J M

end Papers.arxiv_2610_29485
