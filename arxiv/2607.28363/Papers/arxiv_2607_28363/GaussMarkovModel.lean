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

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2607_28363.ModelMetric

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Stationary First-Order Gauss–Markov Noise and Precision Model

Formalizes the stationary first-order Gauss–Markov correlated Gaussian noise model and its
tridiagonal precision structure (`arXiv:2607.28363v1`) under standard Lean axioms:

1. **Covariance, tridiagonal precision, and AR(1) innovation factorization**: the Toeplitz
   covariance `gmCov`, tridiagonal precision matrix `gmPrec`, lower-triangular AR(1) filter
   `gmInnovationMatrix`, diagonal innovation covariance `gmInnovationDiag`, exact matrix
   inversion `gmCov * gmPrec = 1`, innovation quadratic-form and negative log-density
   identities, positive definiteness, determinant closed form, and Gaussian pushforward law
   equivalence on `ProbabilityTheory.multivariateGaussian`.
2. **Path-graph sparsity and nearest-neighbor chain metric**: identification of
   `precisionGraph (gmPrec n σSq ρ)` with `SimpleGraph.pathGraph n` for `2 ≤ n` and `ρ ≠ 0`,
   exact edge set and edge count `n - 1`, exact pathwidth `1`, chain coupling coefficients
   `gmChainBeta`, and the nearest-neighbor quadratic metric expansion.
3. **Memoryless Gaussian special case**: reduction at `ρ = 0` to `σSq • 1`, `σSq⁻¹ • 1`,
   edgeless precision graph `⊥`, vanishing pairwise couplings, reliability-weighted unary
   coefficients `2 * |r i| / σSq`, and coordinate-additive memoryless metric.
4. **Nominal SNR parameterization and normalized coupling asymmetry**: marginal noise variance
   `nominalNoiseVariance`, strict antitonicity in code rate and nominal `E_b / N_0`, fixed
   marginal variance vs. correlation-dependent covariance determinant, order-preserving rescaled
   precision `gmNormalizedPrec`, and normalized nearest-neighbor coupling `gmCoupling` with its
   exact rational asymmetry values at `0.25`, `0.5`, and `0.75`.

## Main declarations
- `gmCov`, `gmPrec`, `gmInnovationMatrix`, `gmInnovationDiag`
- `gmCov_mul_gmPrec`, `gmPrec_mul_gmCov`, `gmCov_inv`, `gmPrec_inv`
- `gmPrec_quadForm_eq`, `gmPrec_posDef`, `gmCov_posDef`,
  `neg_log_multivariateGaussianPDFReal_gmCov_eq`
- `gmInnovationMatrix_mul_diag_mul_transpose`, `det_gmCov`,
  `map_gmInnovationMatrix_multivariateGaussian`
- `precisionGraph_gmPrec_eq_pathGraph`, `edgeFinset_precisionGraph_gmPrec_card`,
  `pathwidth_precisionGraph_gmPrec`, `gmChainBeta`, `quadMetric_gmPrec_eq_chain`
- `gmCov_zero_rho`, `gmPrec_zero_rho`, `precisionGraph_gmPrec_zero`,
  `unaryCoeff_gmPrec_zero`, `quadMetric_gmPrec_zero`
- `nominalNoiseVariance`, `gmNormalizedPrec`, `gmCoupling`,
  `areOrderEquivalent_quadMetric_gmNormalizedPrec`, `gmCoupling_asymmetry`
- `gm_benchmark_witness`

## Source correspondence
- Experimental AR(1) recursion and nominal SNR noise variance (`arXiv:2607.28363v1`):
  `sec:numerical_evaluation`, `eq:numerical_noise_variance`
- Stationary first-order Gauss–Markov covariance, precision, and chain metric:
  `ssec:gauss_markov`, `eq:gm_covariance`, `eq:gm_precision`, `eq:chain_metric`, `eq:gm_beta`
- Memoryless Gaussian special case: `rem:memoryless_case`, `eq:memoryless_metric`
- Normalized precision scaling and coupling asymmetry: `ssec:ordering_robustness`
- First-order Gauss–Markov innovation negative log-density and precision derivation:
  `app:gm_precision`, `eq:gm_negative_log_density`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory TauCeti.Probability

section CovarianceAndPrecision

/-- Stationary first-order Gauss–Markov covariance matrix `Σ_{ij} = σ² ρ^{|i - j|}` on `Fin n`. -/
def gmCov (n : ℕ) (σSq ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ σSq * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

/-- Definitional unfolding lemma for `gmCov`. -/
theorem gmCov_def (n : ℕ) (σSq ρ : ℝ) :
    gmCov n σSq ρ =
      Matrix.of fun i j : Fin n ↦ σSq * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by rfl

@[simp]
theorem gmCov_apply (n : ℕ) (σSq ρ : ℝ) (i j : Fin n) :
    gmCov n σSq ρ i j = σSq * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by rfl

/-- Marginal variance along the diagonal of `gmCov n σSq ρ` equals `σSq`. -/
theorem gmCov_apply_diag (n : ℕ) (σSq ρ : ℝ) (i : Fin n) :
    gmCov n σSq ρ i i = σSq := by
  simp [gmCov_apply]

/-- Symmetry of the Gauss–Markov covariance matrix `gmCov n σSq ρ`. -/
theorem gmCov_isSymm (n : ℕ) (σSq ρ : ℝ) : (gmCov n σSq ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gmCov_apply]
  have habs : Int.natAbs ((j : ℤ) - (i : ℤ)) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by omega
  rw [habs]

/-- Tridiagonal precision matrix `Q` of the stationary first-order Gauss–Markov model on `Fin n`
(reducing to `σSq⁻¹ • 1` when `n ≤ 1`). -/
noncomputable def gmPrec (n : ℕ) (σSq ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if n ≤ 1 then
    Matrix.of fun i j ↦ if i = j then σSq⁻¹ else 0
  else
    Matrix.of fun i j ↦
      if i = j then
        if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then
          1 / (σSq * (1 - ρ ^ 2))
        else
          (1 + ρ ^ 2) / (σSq * (1 - ρ ^ 2))
      else if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then
        -ρ / (σSq * (1 - ρ ^ 2))
      else
        0

/-- Definitional unfolding lemma for `gmPrec`. -/
theorem gmPrec_def (n : ℕ) (σSq ρ : ℝ) :
    gmPrec n σSq ρ =
      if n ≤ 1 then
        Matrix.of fun i j : Fin n ↦ if i = j then σSq⁻¹ else 0
      else
        Matrix.of fun i j : Fin n ↦
          if i = j then
            if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then
              1 / (σSq * (1 - ρ ^ 2))
            else
              (1 + ρ ^ 2) / (σSq * (1 - ρ ^ 2))
          else if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then
            -ρ / (σSq * (1 - ρ ^ 2))
          else
            0 := by rfl

/-- Explicit entry formula for `gmPrec n σSq ρ` when `2 ≤ n`. -/
theorem gmPrec_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (σSq ρ : ℝ) (i j : Fin n) :
    gmPrec n σSq ρ i j =
      if i = j then
        if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then
          1 / (σSq * (1 - ρ ^ 2))
        else
          (1 + ρ ^ 2) / (σSq * (1 - ρ ^ 2))
      else if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then
        -ρ / (σSq * (1 - ρ ^ 2))
      else
        0 := by
  have hle : ¬ n ≤ 1 := by omega
  rw [gmPrec_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
  rfl

/-- Upper-left endpoint diagonal entry `Q_{0, 0} = 1 / (σ² (1 - ρ²))` for `2 ≤ n`. -/
theorem gmPrec_apply_first {n : ℕ} (hn : 2 ≤ n) (σSq ρ : ℝ) {i : Fin n}
    (hi : (i : ℕ) = 0) :
    gmPrec n σSq ρ i i = 1 / (σSq * (1 - ρ ^ 2)) := by
  rw [gmPrec_apply_of_two_le hn]
  simp [hi]

/-- Lower-right endpoint diagonal entry `Q_{n - 1, n - 1} = 1 / (σ² (1 - ρ²))` for `2 ≤ n`. -/
theorem gmPrec_apply_last {n : ℕ} (hn : 2 ≤ n) (σSq ρ : ℝ) {i : Fin n}
    (hi : (i : ℕ) = n - 1) :
    gmPrec n σSq ρ i i = 1 / (σSq * (1 - ρ ^ 2)) := by
  rw [gmPrec_apply_of_two_le hn]
  simp [hi]

/-- Interior diagonal entry `Q_{i, i} = (1 + ρ²) / (σ² (1 - ρ²))` for `0 < i < n - 1`. -/
theorem gmPrec_apply_interior {n : ℕ} (σSq ρ : ℝ) {i : Fin n}
    (hi0 : 0 < (i : ℕ)) (hin : (i : ℕ) < n - 1) :
    gmPrec n σSq ρ i i = (1 + ρ ^ 2) / (σSq * (1 - ρ ^ 2)) := by
  have hn : 2 ≤ n := by omega
  have hne0 : (i : ℕ) ≠ 0 := by omega
  have hnen : (i : ℕ) ≠ n - 1 := by omega
  rw [gmPrec_apply_of_two_le hn]
  simp [hne0, hnen]

/-- Nearest-neighbor off-diagonal entry `Q_{i, j} = -ρ / (σ² (1 - ρ²))` when `|i - j| = 1`. -/
theorem gmPrec_apply_adj {n : ℕ} (σSq ρ : ℝ) {i j : Fin n}
    (hadj : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1) :
    gmPrec n σSq ρ i j = -ρ / (σSq * (1 - ρ ^ 2)) := by
  have hi := i.isLt
  have hj := j.isLt
  have hn : 2 ≤ n := by omega
  have hne : i ≠ j := by
    intro heq
    subst heq
    simp at hadj
  rw [gmPrec_apply_of_two_le hn]
  simp [hne, hadj]

/-- Vanishing of non-adjacent entries `Q_{i, j} = 0` whenever `|i - j| > 1`. -/
theorem gmPrec_apply_of_gt_one {n : ℕ} (σSq ρ : ℝ) {i j : Fin n}
    (hgt : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    gmPrec n σSq ρ i j = 0 := by
  have hne : i ≠ j := by
    intro heq
    subst heq
    simp at hgt
  have hne1 : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 1 := by omega
  rw [gmPrec_def]
  split_ifs with hle
  · simp [hne]
  · simp [hne, hne1]

/-- Symmetry of the Gauss–Markov precision matrix `gmPrec n σSq ρ`. -/
theorem gmPrec_isSymm (n : ℕ) (σSq ρ : ℝ) : (gmPrec n σSq ρ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gmPrec_def]
  split_ifs with hle
  · simp [eq_comm]
  · simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := Ne.symm hij
      have habs : Int.natAbs ((j : ℤ) - (i : ℤ)) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by omega
      simp [hij, hji, habs]

/-- Tridiagonality of `gmPrec n σSq ρ`: its half-bandwidth is at most `1`. -/
theorem gmPrec_hasHalfBandwidth (n : ℕ) (σSq ρ : ℝ) :
    Matrix.HasBandwidth (gmPrec n σSq ρ) 1 := by
  rw [Matrix.hasBandwidth_def]
  intro i j hgt
  exact gmPrec_apply_of_gt_one σSq ρ hgt

end CovarianceAndPrecision

section InnovationAndInverse

/-- Lower-triangular causal AR(1) filter matrix mapping the innovation vector
`(N_0, V_1, ..., V_{n-1})` to the Gauss–Markov noise vector `N`. -/
def gmInnovationMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if (j : ℕ) ≤ (i : ℕ) then ρ ^ ((i : ℕ) - (j : ℕ)) else 0

/-- Definitional unfolding lemma for `gmInnovationMatrix`. -/
theorem gmInnovationMatrix_def (n : ℕ) (ρ : ℝ) :
    gmInnovationMatrix n ρ =
      Matrix.of fun i j : Fin n ↦
        if (j : ℕ) ≤ (i : ℕ) then ρ ^ ((i : ℕ) - (j : ℕ)) else 0 := by rfl

@[simp]
theorem gmInnovationMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    gmInnovationMatrix n ρ i j =
      if (j : ℕ) ≤ (i : ℕ) then ρ ^ ((i : ℕ) - (j : ℕ)) else 0 := by rfl

/-- Unit diagonal entries `(gmInnovationMatrix n ρ) i i = 1`. -/
theorem gmInnovationMatrix_apply_diag (n : ℕ) (ρ : ℝ) (i : Fin n) :
    gmInnovationMatrix n ρ i i = 1 := by
  simp [gmInnovationMatrix_apply]

/-- Lower triangularity of `gmInnovationMatrix n ρ`. -/
theorem gmInnovationMatrix_isLowerTriangular (n : ℕ) (ρ : ℝ) :
    (gmInnovationMatrix n ρ).IsLowerTriangular := by
  intro i j hij
  have hlt : (i : ℕ) < (j : ℕ) := hij
  have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
  simp [gmInnovationMatrix_apply, hnot]

/-- Unit determinant of `gmInnovationMatrix n ρ`. -/
@[simp]
theorem det_gmInnovationMatrix (n : ℕ) (ρ : ℝ) :
    (gmInnovationMatrix n ρ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (gmInnovationMatrix_isLowerTriangular n ρ)]
  simp

/-- Initial condition `(gmInnovationMatrix n ρ *ᵥ w)_0 = w_0` of the AR(1) recursion. -/
theorem gmInnovationMatrix_mulVec_zero {n : ℕ} (ρ : ℝ) (w : Fin n → ℝ) (h0 : 0 < n) :
    (gmInnovationMatrix n ρ *ᵥ w) ⟨0, h0⟩ = w ⟨0, h0⟩ := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨0, h0⟩]
  · simp
  · intro j _ hj
    have hjval : (j : ℕ) ≠ 0 := fun heq ↦ hj (Fin.ext heq)
    have hj0 : ¬ (j : ℕ) ≤ 0 := by omega
    simp [gmInnovationMatrix_apply, hj0]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- First-order AR(1) state recursion `N_{k+1} = ρ N_k + w_{k+1}` generated by
`gmInnovationMatrix n ρ`. -/
theorem gmInnovationMatrix_mulVec_succ {n : ℕ} (ρ : ℝ) (w : Fin n → ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    (gmInnovationMatrix n ρ *ᵥ w) ⟨k + 1, hk⟩ =
      ρ * (gmInnovationMatrix n ρ *ᵥ w) ⟨k, by omega⟩ + w ⟨k + 1, hk⟩ := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hpart : (Finset.univ : Finset (Fin n)) =
      insert (⟨k + 1, hk⟩ : Fin n) (Finset.univ.erase ⟨k + 1, hk⟩) :=
    (Finset.insert_erase (Finset.mem_univ _)).symm
  conv_lhs => rw [hpart, Finset.sum_insert (Finset.notMem_erase _ _)]
  conv_rhs => rw [hpart, Finset.sum_insert (Finset.notMem_erase _ _)]
  have htop_l : gmInnovationMatrix n ρ ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ * w ⟨k + 1, hk⟩ =
      w ⟨k + 1, hk⟩ := by simp
  have htop_r : ρ * (gmInnovationMatrix n ρ ⟨k, by omega⟩ ⟨k + 1, hk⟩ * w ⟨k + 1, hk⟩) = 0 := by
    simp [gmInnovationMatrix_apply]
  have hrest : (∑ j ∈ Finset.univ.erase ⟨k + 1, hk⟩,
        gmInnovationMatrix n ρ ⟨k + 1, hk⟩ j * w j) =
      ∑ j ∈ Finset.univ.erase ⟨k + 1, hk⟩,
        ρ * (gmInnovationMatrix n ρ ⟨k, by omega⟩ j * w j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : (j : ℕ) ≠ k + 1 := by
      intro heq
      exact (Finset.ne_of_mem_erase hj) (Fin.ext heq)
    by_cases hle : (j : ℕ) ≤ k
    · have hle' : (j : ℕ) ≤ k + 1 := by omega
      have hsub : k + 1 - (j : ℕ) = (k - (j : ℕ)) + 1 := by omega
      simp only [gmInnovationMatrix_apply, hle, hle', ↓reduceIte, hsub, pow_succ]
      ring
    · have hle' : ¬ (j : ℕ) ≤ k + 1 := by omega
      simp [gmInnovationMatrix_apply, hle, hle']
  rw [htop_l, htop_r, zero_add, hrest]
  ring

/-- Diagonal covariance matrix `diag(σ², σ² (1 - ρ²), ..., σ² (1 - ρ²))` of the independent
AR(1) innovations `(N_0, V_1, ..., V_{n-1})`. -/
def gmInnovationDiag (n : ℕ) (σSq ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) = 0 then σSq else σSq * (1 - ρ ^ 2)

/-- Definitional unfolding lemma for `gmInnovationDiag`. -/
theorem gmInnovationDiag_def (n : ℕ) (σSq ρ : ℝ) :
    gmInnovationDiag n σSq ρ =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) = 0 then σSq else σSq * (1 - ρ ^ 2) := by rfl

@[simp]
theorem gmInnovationDiag_apply_diag (n : ℕ) (σSq ρ : ℝ) (i : Fin n) :
    gmInnovationDiag n σSq ρ i i = if (i : ℕ) = 0 then σSq else σSq * (1 - ρ ^ 2) := by
  simp [gmInnovationDiag_def]

theorem gmInnovationDiag_apply_of_ne (n : ℕ) (σSq ρ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    gmInnovationDiag n σSq ρ i j = 0 := by
  simp [gmInnovationDiag_def, hij]

/-- Unit lower-bidiagonal one-step whitening operator mapping `N` to its innovation vector. -/
private def gmDiffMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if (j : ℕ) + 1 = (i : ℕ) then -ρ else 0

private theorem gmDiffMatrix_mulVec_zero {n : ℕ} (ρ : ℝ) (u : Fin n → ℝ) (h0 : 0 < n) :
    (gmDiffMatrix n ρ *ᵥ u) ⟨0, h0⟩ = u ⟨0, h0⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, h0⟩]
  · simp [gmDiffMatrix]
  · intro j _ hj
    have hjne : (⟨0, h0⟩ : Fin n) ≠ j := hj.symm
    simp [gmDiffMatrix, hjne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem gmDiffMatrix_mulVec_succ {n : ℕ} (ρ : ℝ) (u : Fin n → ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    (gmDiffMatrix n ρ *ᵥ u) ⟨k + 1, hk⟩ = u ⟨k + 1, hk⟩ - ρ * u ⟨k, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let kp1 : Fin n := ⟨k + 1, hk⟩
  let k0 : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  have hne : kp1 ≠ k0 := by
    intro h
    have hv : k + 1 = k := congrArg Fin.val h
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kp1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k0⟩)]
  have h1 : gmDiffMatrix n ρ kp1 kp1 * u kp1 = u kp1 := by
    simp [gmDiffMatrix, kp1]
  have h2 : gmDiffMatrix n ρ kp1 k0 * u k0 = -ρ * u k0 := by
    simp [gmDiffMatrix, hne, kp1, k0]
  have h3 : ∑ j ∈ (Finset.univ.erase kp1).erase k0,
      gmDiffMatrix n ρ kp1 j * u j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ kp1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hj2 : j ≠ k0 := Finset.ne_of_mem_erase hj
    have hjval : (j : ℕ) ≠ k := fun heq ↦ hj2 (Fin.ext heq)
    simp [gmDiffMatrix, hj1.symm, hjval, kp1]
  rw [h1, h2, h3]
  dsimp [kp1, k0]
  ring

private theorem sum_gmDiffMatrix_mul_of_lt {n : ℕ} (ρ : ℝ) (i : Fin n) (f : Fin n → ℝ)
    (h : (i : ℕ) + 1 < n) :
    (∑ m : Fin n, gmDiffMatrix n ρ m i * f m) =
      f i - ρ * f ⟨(i : ℕ) + 1, h⟩ := by
  let ip1 : Fin n := ⟨(i : ℕ) + 1, h⟩
  have hne : ip1 ≠ i := by
    intro heq
    have hv : (i : ℕ) + 1 = (i : ℕ) := congrArg Fin.val heq
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ip1⟩)]
  have h1 : gmDiffMatrix n ρ i i * f i = f i := by simp [gmDiffMatrix]
  have h2 : gmDiffMatrix n ρ ip1 i * f ip1 = -ρ * f ip1 := by
    simp [gmDiffMatrix, hne, ip1]
  have h3 : ∑ m ∈ (Finset.univ.erase i).erase ip1, gmDiffMatrix n ρ m i * f m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmi : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    have hms : m ≠ ip1 := Finset.ne_of_mem_erase hm
    have hmval : (i : ℕ) + 1 ≠ (m : ℕ) := fun heq ↦ hms (Fin.ext heq.symm)
    simp [gmDiffMatrix, hmi, hmval]
  rw [h1, h2, h3]
  dsimp [ip1]
  ring

private theorem sum_gmDiffMatrix_mul_of_not_lt {n : ℕ} (ρ : ℝ) (i : Fin n) (f : Fin n → ℝ)
    (h : ¬ (i : ℕ) + 1 < n) :
    (∑ m : Fin n, gmDiffMatrix n ρ m i * f m) = f i := by
  rw [Finset.sum_eq_single i]
  · simp [gmDiffMatrix]
  · intro m _ hmi
    have hm_lt := m.isLt
    have hmval : (i : ℕ) + 1 ≠ (m : ℕ) := by omega
    simp [gmDiffMatrix, hmi, hmval]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem gmDiffMatrix_mul_gmInnovationMatrix (n : ℕ) (ρ : ℝ) :
    gmDiffMatrix n ρ * gmInnovationMatrix n ρ = 1 := by
  ext i j
  change (gmDiffMatrix n ρ *ᵥ fun m ↦ gmInnovationMatrix n ρ m j) i = (1 : Matrix _ _ ℝ) i j
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · have hi : i = ⟨0, hn0⟩ := Fin.ext hi0
    rw [hi, gmDiffMatrix_mulVec_zero ρ _ hn0]
    by_cases hj0 : (j : ℕ) = 0
    · have hj : j = ⟨0, hn0⟩ := Fin.ext hj0
      rw [hj]
      simp
    · have hne : (⟨0, hn0⟩ : Fin n) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
      have hnot : ¬ (j : ℕ) ≤ 0 := by omega
      simp [gmInnovationMatrix_apply, hnot, Matrix.one_apply_ne hne]
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
    have hk : k + 1 < n := by have := i.isLt; omega
    have hi : i = ⟨k + 1, hk⟩ := Fin.ext hk_eq
    rw [hi, gmDiffMatrix_mulVec_succ ρ _ hk]
    rcases lt_trichotomy (j : ℕ) (k + 1) with hlt | heq | hgt
    · have hle1 : (j : ℕ) ≤ k + 1 := by omega
      have hle2 : (j : ℕ) ≤ k := by omega
      have hsub : k + 1 - (j : ℕ) = (k - (j : ℕ)) + 1 := by omega
      have hne : (⟨k + 1, hk⟩ : Fin n) ≠ j := fun h ↦ by
        have hv : k + 1 = (j : ℕ) := congrArg Fin.val h
        omega
      simp only [gmInnovationMatrix_apply, hle1, hle2, ↓reduceIte, hsub, pow_succ,
        Matrix.one_apply_ne hne]
      ring
    · have hj : j = ⟨k + 1, hk⟩ := Fin.ext heq
      rw [hj]
      have hnot : ¬ k + 1 ≤ k := by omega
      simp [gmInnovationMatrix_apply, hnot]
    · have hnot1 : ¬ (j : ℕ) ≤ k + 1 := by omega
      have hnot2 : ¬ (j : ℕ) ≤ k := by omega
      have hne : (⟨k + 1, hk⟩ : Fin n) ≠ j := fun h ↦ by
        have hv : k + 1 = (j : ℕ) := congrArg Fin.val h
        omega
      simp [gmInnovationMatrix_apply, hnot1, hnot2, Matrix.one_apply_ne hne]

private theorem gmInnovationMatrix_mul_gmDiffMatrix (n : ℕ) (ρ : ℝ) :
    gmInnovationMatrix n ρ * gmDiffMatrix n ρ = 1 :=
  mul_eq_one_comm.mp (gmDiffMatrix_mul_gmInnovationMatrix n ρ)

private theorem gmDiffMatrix_mul_gmCov (n : ℕ) (σSq ρ : ℝ) :
    gmDiffMatrix n ρ * gmCov n σSq ρ =
      gmInnovationDiag n σSq ρ * (gmInnovationMatrix n ρ)ᵀ := by
  ext i j
  change (gmDiffMatrix n ρ *ᵥ fun m ↦ gmCov n σSq ρ m j) i =
    (gmInnovationDiag n σSq ρ * (gmInnovationMatrix n ρ)ᵀ) i j
  rw [gmInnovationDiag_def, Matrix.diagonal_mul, Matrix.transpose_apply]
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · have hi : i = ⟨0, hn0⟩ := Fin.ext hi0
    rw [hi, gmDiffMatrix_mulVec_zero ρ _ hn0]
    simp [gmCov_apply, gmInnovationMatrix_apply]
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
    have hk : k + 1 < n := by have := i.isLt; omega
    have hi : i = ⟨k + 1, hk⟩ := Fin.ext hk_eq
    rw [hi, gmDiffMatrix_mulVec_succ ρ _ hk]
    by_cases hle : k + 1 ≤ (j : ℕ)
    · have habs1 : Int.natAbs (((k + 1 : ℕ) : ℤ) - (j : ℤ)) = (j : ℕ) - (k + 1) := by omega
      have habs2 : Int.natAbs (((k : ℕ) : ℤ) - (j : ℤ)) = ((j : ℕ) - (k + 1)) + 1 := by omega
      simp only [gmCov_apply, gmInnovationMatrix_apply, hle, ↓reduceIte,
        Nat.succ_ne_zero, habs1, habs2, pow_succ]
      ring
    · have habs1 : Int.natAbs (((k + 1 : ℕ) : ℤ) - (j : ℤ)) = (k - (j : ℕ)) + 1 := by omega
      have habs2 : Int.natAbs (((k : ℕ) : ℤ) - (j : ℤ)) = k - (j : ℕ) := by omega
      simp only [gmCov_apply, gmInnovationMatrix_apply, hle, ↓reduceIte,
        Nat.succ_ne_zero, habs1, habs2, pow_succ, mul_zero]
      ring

/-- Exact innovation triangular factorization `L D Lᵀ = Σ` of `gmCov n σSq ρ`. -/
theorem gmInnovationMatrix_mul_diag_mul_transpose (n : ℕ) (σSq ρ : ℝ) :
    gmInnovationMatrix n ρ * gmInnovationDiag n σSq ρ * (gmInnovationMatrix n ρ)ᵀ =
      gmCov n σSq ρ := by
  rw [Matrix.mul_assoc, ← gmDiffMatrix_mul_gmCov, ← Matrix.mul_assoc,
    gmInnovationMatrix_mul_gmDiffMatrix, Matrix.one_mul]

/-- Closed-form determinant `det (gmCov n σSq ρ) = (σ²)ⁿ (1 - ρ²)^{n - 1}` for `1 ≤ n`. -/
theorem det_gmCov {n : ℕ} (hn : 1 ≤ n) (σSq ρ : ℝ) :
    (gmCov n σSq ρ).det = σSq ^ n * (1 - ρ ^ 2) ^ (n - 1) := by
  rw [← gmInnovationMatrix_mul_diag_mul_transpose, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_gmInnovationMatrix, one_mul, mul_one, gmInnovationDiag_def,
    Matrix.det_diagonal]
  have hne0 : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_add, pow_one]
  ring

private noncomputable def gmInnovationInvDiag (n : ℕ) (σSq ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) = 0 then 1 / σSq else 1 / (σSq * (1 - ρ ^ 2))

private theorem gmInnovationDiag_mul_invDiag (n : ℕ) {σSq ρ : ℝ}
    (hσ : σSq ≠ 0) (hρ : 1 - ρ ^ 2 ≠ 0) :
    gmInnovationDiag n σSq ρ * gmInnovationInvDiag n σSq ρ = 1 := by
  rw [gmInnovationDiag_def, gmInnovationInvDiag, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin n) (α := ℝ) using 2
  ext i
  split_ifs
  · exact mul_one_div_cancel hσ
  · exact mul_one_div_cancel (mul_ne_zero hσ hρ)

private theorem gmPrec_eq_transpose_mul_invDiag_mul_diff (n : ℕ) (σSq ρ : ℝ)
    (hρ : 1 - ρ ^ 2 ≠ 0) :
    gmPrec n σSq ρ =
      (gmDiffMatrix n ρ)ᵀ * gmInnovationInvDiag n σSq ρ * gmDiffMatrix n ρ := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [gmInnovationInvDiag, Matrix.diagonal_mul, Matrix.transpose_apply]
  by_cases hn1 : n ≤ 1
  · have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hij : i = j := Fin.ext (by omega)
    subst hij
    have hi0 : (i : ℕ) = 0 := by omega
    have hnot : ¬ (i : ℕ) + 1 < n := by omega
    rw [sum_gmDiffMatrix_mul_of_not_lt ρ i _ hnot, gmPrec_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hn1 h)]
    simp [gmDiffMatrix, hi0, one_div]
  · have hn2 : 2 ≤ n := by omega
    rw [gmPrec_apply_of_two_le hn2]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : (i : ℕ) = 0
      · have h0 : 0 < n := by omega
        have hi_eq : i = ⟨0, h0⟩ := Fin.ext hi0
        rw [hi_eq]
        have hlt : ((⟨0, h0⟩ : Fin n) : ℕ) + 1 < n := by dsimp only; omega
        rw [sum_gmDiffMatrix_mul_of_lt ρ ⟨0, h0⟩ _ hlt]
        have hne10 : (⟨1, hlt⟩ : Fin n) ≠ ⟨0, h0⟩ :=
          fun h ↦ one_ne_zero (congrArg Fin.val h)
        simp only [↓reduceIte, true_or, gmDiffMatrix, Matrix.of_apply,
          hne10, zero_add, one_ne_zero]
        by_cases hσ : σSq = 0
        · subst hσ; simp
        · field_simp [hσ, hρ]; ring
      · by_cases hin : (i : ℕ) = n - 1
        · have hnot : ¬ (i : ℕ) + 1 < n := by omega
          have hn1_ne : n - 1 ≠ 0 := by omega
          rw [sum_gmDiffMatrix_mul_of_not_lt ρ i _ hnot]
          simp only [↓reduceIte, hin, or_true, hn1_ne, gmDiffMatrix, Matrix.of_apply]
          ring
        · have hi_lt := i.isLt
          have hlt : (i : ℕ) + 1 < n := by omega
          rw [sum_gmDiffMatrix_mul_of_lt ρ i _ hlt]
          have hne : (⟨(i : ℕ) + 1, hlt⟩ : Fin n) ≠ i := by
            intro h
            have hv : (i : ℕ) + 1 = (i : ℕ) := congrArg Fin.val h
            omega
          have hval_succ : ((⟨(i : ℕ) + 1, hlt⟩ : Fin n) : ℕ) ≠ 0 := by
            dsimp only
            omega
          simp only [↓reduceIte, hi0, hin, or_self, gmDiffMatrix, Matrix.of_apply,
            hne, hval_succ]
          ring
    · simp only [hij, ↓reduceIte]
      by_cases hadj : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1
      · simp only [hadj, ↓reduceIte]
        have hcases : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by omega
        rcases hcases with hij1 | hji1
        · have hj_lt := j.isLt
          have hlt : (i : ℕ) + 1 < n := by omega
          rw [sum_gmDiffMatrix_mul_of_lt ρ i _ hlt]
          have hnot_ji : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
          have heq_j : (⟨(i : ℕ) + 1, hlt⟩ : Fin n) = j := Fin.ext hij1
          have hj0 : (j : ℕ) ≠ 0 := by omega
          rw [heq_j]
          simp only [gmDiffMatrix, Matrix.of_apply, hij, hnot_ji, hj0, ↓reduceIte]
          ring
        · have hi0 : (i : ℕ) ≠ 0 := by omega
          by_cases hlt : (i : ℕ) + 1 < n
          · rw [sum_gmDiffMatrix_mul_of_lt ρ i _ hlt]
            have hne_j : (⟨(i : ℕ) + 1, hlt⟩ : Fin n) ≠ j := by
              intro h
              have hv : (i : ℕ) + 1 = (j : ℕ) := congrArg Fin.val h
              omega
            have hself : (i : ℕ) ≠ ((⟨(i : ℕ) + 1, hlt⟩ : Fin n) : ℕ) := by
              dsimp only
              omega
            simp only [gmDiffMatrix, Matrix.of_apply, hij, hji1, hi0, hne_j, hself, ↓reduceIte]
            ring
          · rw [sum_gmDiffMatrix_mul_of_not_lt ρ i _ hlt]
            simp only [gmDiffMatrix, Matrix.of_apply, hij, hji1, hi0, ↓reduceIte]
            ring
      · simp only [hadj, ↓reduceIte]
        have hnot_ji : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
        by_cases hlt : (i : ℕ) + 1 < n
        · rw [sum_gmDiffMatrix_mul_of_lt ρ i _ hlt]
          have hne_j : (⟨(i : ℕ) + 1, hlt⟩ : Fin n) ≠ j := by
            intro h
            have hv : (i : ℕ) + 1 = (j : ℕ) := congrArg Fin.val h
            omega
          have hnot_j : (j : ℕ) + 1 ≠ ((⟨(i : ℕ) + 1, hlt⟩ : Fin n) : ℕ) := by
            dsimp only
            omega
          simp only [gmDiffMatrix, Matrix.of_apply, hij, hnot_ji, hne_j, hnot_j, ↓reduceIte]
          ring
        · rw [sum_gmDiffMatrix_mul_of_not_lt ρ i _ hlt]
          simp only [gmDiffMatrix, Matrix.of_apply, hij, hnot_ji, ↓reduceIte]
          ring

/-- Right inverse identity `gmCov n σSq ρ * gmPrec n σSq ρ = 1` for `0 < σSq` and `|ρ| < 1`. -/
theorem gmCov_mul_gmPrec (n : ℕ) {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) :
    gmCov n σSq ρ * gmPrec n σSq ρ = 1 := by
  have h1 : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  rw [← gmInnovationMatrix_mul_diag_mul_transpose,
    gmPrec_eq_transpose_mul_invDiag_mul_diff n σSq ρ h1.ne']
  calc
    gmInnovationMatrix n ρ * gmInnovationDiag n σSq ρ * (gmInnovationMatrix n ρ)ᵀ *
        ((gmDiffMatrix n ρ)ᵀ * gmInnovationInvDiag n σSq ρ * gmDiffMatrix n ρ)
      = gmInnovationMatrix n ρ * gmInnovationDiag n σSq ρ *
          ((gmDiffMatrix n ρ * gmInnovationMatrix n ρ)ᵀ *
            gmInnovationInvDiag n σSq ρ * gmDiffMatrix n ρ) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = gmInnovationMatrix n ρ *
          (gmInnovationDiag n σSq ρ * gmInnovationInvDiag n σSq ρ) * gmDiffMatrix n ρ := by
          rw [gmDiffMatrix_mul_gmInnovationMatrix, Matrix.transpose_one, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [gmInnovationDiag_mul_invDiag n hσ.ne' h1.ne', Matrix.mul_one,
            gmInnovationMatrix_mul_gmDiffMatrix]

/-- Left inverse identity `gmPrec n σSq ρ * gmCov n σSq ρ = 1` for `0 < σSq` and `|ρ| < 1`. -/
theorem gmPrec_mul_gmCov (n : ℕ) {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) :
    gmPrec n σSq ρ * gmCov n σSq ρ = 1 :=
  mul_eq_one_comm.mp (gmCov_mul_gmPrec n hσ hρ)

/-- Nonsingular matrix inverse `(gmCov n σSq ρ)⁻¹ = gmPrec n σSq ρ`. -/
theorem gmCov_inv (n : ℕ) {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) :
    (gmCov n σSq ρ)⁻¹ = gmPrec n σSq ρ :=
  Matrix.inv_eq_right_inv (gmCov_mul_gmPrec n hσ hρ)

/-- Nonsingular matrix inverse `(gmPrec n σSq ρ)⁻¹ = gmCov n σSq ρ`. -/
theorem gmPrec_inv (n : ℕ) {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) :
    (gmPrec n σSq ρ)⁻¹ = gmCov n σSq ρ :=
  Matrix.inv_eq_right_inv (gmPrec_mul_gmCov n hσ hρ)

/-- Exact innovation sum-of-squares decomposition of the precision quadratic form
`(1 / 2) uᵀ Q u` for `1 ≤ n` and `|ρ| < 1`. -/
theorem gmPrec_quadForm_eq {n : ℕ} (hn : 1 ≤ n) (σSq : ℝ) {ρ : ℝ} (hρ : |ρ| < 1)
    (u : Fin n → ℝ) :
    (1 / 2 : ℝ) * dotProduct u (gmPrec n σSq ρ *ᵥ u) =
      u ⟨0, by omega⟩ ^ 2 / (2 * σSq) +
        ∑ k : Fin (n - 1),
          (u ⟨(k : ℕ) + 1, by omega⟩ - ρ * u ⟨(k : ℕ), by omega⟩) ^ 2 /
            (2 * σSq * (1 - ρ ^ 2)) := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := by
    have hsq : ρ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  rw [gmPrec_eq_transpose_mul_invDiag_mul_diff n σSq ρ h1, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  let w : Fin n → ℝ := gmDiffMatrix n ρ *ᵥ u
  change (1 / 2 : ℝ) * dotProduct w (gmInnovationInvDiag n σSq ρ *ᵥ w) = _
  simp only [gmInnovationInvDiag, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
  have hne0 : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  rw [Fin.sum_univ_succ]
  have hw0 : w ⟨0, Nat.succ_pos m⟩ = u ⟨0, Nat.succ_pos m⟩ :=
    gmDiffMatrix_mulVec_zero ρ u (Nat.succ_pos m)
  have ht0 : (1 / 2 : ℝ) *
      (w 0 * ((if ((0 : Fin (m + 1)) : ℕ) = 0 then 1 / σSq else 1 / (σSq * (1 - ρ ^ 2))) * w 0)) =
      u ⟨0, Nat.succ_pos m⟩ ^ 2 / (2 * σSq) := by
    change (1 / 2 : ℝ) *
      (w ⟨0, Nat.succ_pos m⟩ * ((1 / σSq) * w ⟨0, Nat.succ_pos m⟩)) = _
    rw [hw0]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [ht0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwk : w k.succ = u ⟨(k : ℕ) + 1, by omega⟩ - ρ * u ⟨(k : ℕ), by omega⟩ :=
    gmDiffMatrix_mulVec_succ ρ u (by omega)
  simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, hwk, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Positive definiteness of `gmPrec n σSq ρ` for `0 < σSq` and `|ρ| < 1`. -/
theorem gmPrec_posDef (n : ℕ) {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) :
    (gmPrec n σSq ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gmPrec_isSymm n σSq ρ) fun u hu ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim (hu (Subsingleton.elim _ _))
  · have h1 : 0 < 1 - ρ ^ 2 := by
      have hsq : ρ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
      linarith
    have hquad := gmPrec_quadForm_eq hn σSq hρ u
    simp only [star_trivial]
    by_contra hle
    push Not at hle
    have hnonpos : (1 / 2 : ℝ) * dotProduct u (gmPrec n σSq ρ *ᵥ u) ≤ 0 := by linarith
    rw [hquad] at hnonpos
    have ht0_nonneg : 0 ≤ u ⟨0, hn⟩ ^ 2 / (2 * σSq) := by positivity
    have hsum_nonneg : 0 ≤ ∑ k : Fin (n - 1),
        (u ⟨(k : ℕ) + 1, by omega⟩ - ρ * u ⟨(k : ℕ), by omega⟩) ^ 2 /
          (2 * σSq * (1 - ρ ^ 2)) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    have ht0_zero : u ⟨0, hn⟩ ^ 2 / (2 * σSq) = 0 := by linarith
    have hsum_zero : ∑ k : Fin (n - 1),
        (u ⟨(k : ℕ) + 1, by omega⟩ - ρ * u ⟨(k : ℕ), by omega⟩) ^ 2 /
          (2 * σSq * (1 - ρ ^ 2)) = 0 := by linarith
    have hsum_eq_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ by positivity)).mp hsum_zero
    have hw_zero : gmDiffMatrix n ρ *ᵥ u = 0 := by
      ext i
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · have hi : i = ⟨0, hn⟩ := Fin.ext hi0
        rw [hi, gmDiffMatrix_mulVec_zero ρ u hn, Pi.zero_apply]
        have hsq0 : u ⟨0, hn⟩ ^ 2 = 0 :=
          (div_eq_zero_iff.mp ht0_zero).resolve_right (by positivity)
        exact sq_eq_zero_iff.mp hsq0
      · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
        have hk : k + 1 < n := by have := i.isLt; omega
        have hi : i = ⟨k + 1, hk⟩ := Fin.ext hk_eq
        rw [hi, gmDiffMatrix_mulVec_succ ρ u hk, Pi.zero_apply]
        have hk_zero := hsum_eq_zero ⟨k, by omega⟩ (Finset.mem_univ _)
        have hsq0 : (u ⟨k + 1, hk⟩ - ρ * u ⟨k, by omega⟩) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hk_zero).resolve_right (by positivity)
        exact sq_eq_zero_iff.mp hsq0
    apply hu
    calc
      u = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = gmInnovationMatrix n ρ *ᵥ (gmDiffMatrix n ρ *ᵥ u) := by
            rw [Matrix.mulVec_mulVec, gmInnovationMatrix_mul_gmDiffMatrix]
      _ = 0 := by rw [hw_zero, Matrix.mulVec_zero]

/-- Positive definiteness of `gmCov n σSq ρ` for `0 < σSq` and `|ρ| < 1`. -/
theorem gmCov_posDef (n : ℕ) {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) :
    (gmCov n σSq ρ).PosDef := by
  rw [← gmPrec_inv n hσ hρ]
  exact (gmPrec_posDef n hσ hρ).inv

/-- Exact innovation representation of the zero-mean Gauss–Markov negative log-density
`-log f_N(u)` for `2 ≤ n`, `0 < σSq`, and `|ρ| < 1`. -/
theorem neg_log_multivariateGaussianPDFReal_gmCov_eq {n : ℕ} (hn : 2 ≤ n)
    {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) (u : EuclideanSpace ℝ (Fin n)) :
    -Real.log (multivariateGaussianPDFReal 0 (gmCov n σSq ρ) u) =
      ((n : ℝ) / 2 * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log (gmCov n σSq ρ).det) +
        u ⟨0, by omega⟩ ^ 2 / (2 * σSq) +
        ∑ k : Fin (n - 1),
          (u ⟨(k : ℕ) + 1, by omega⟩ - ρ * u ⟨(k : ℕ), by omega⟩) ^ 2 /
            (2 * σSq * (1 - ρ ^ 2)) := by
  have hcov : (gmCov n σSq ρ).PosDef := gmCov_posDef n hσ hρ
  rw [multivariateGaussianPDFReal_eq_scale_mul_exp]
  have hpi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have ha : (2 * Real.pi) ^ (-(n : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hpi_pos _)
  have hb : (gmCov n σSq ρ).det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hcov.det_pos _)
  have hc : Real.exp (-quadEnergy (gmCov n σSq ρ)⁻¹ u 0) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  rw [Real.log_mul (mul_ne_zero ha hb) hc, Real.log_mul ha hb,
    Real.log_rpow hpi_pos, Real.log_rpow hcov.det_pos, Real.log_exp]
  have hqe : quadEnergy (gmCov n σSq ρ)⁻¹ u 0 =
      (1 / 2 : ℝ) * dotProduct u.ofLp (gmPrec n σSq ρ *ᵥ u.ofLp) := by
    rw [quadEnergy_def, gmCov_inv n hσ hρ]
    simp
  rw [hqe, gmPrec_quadForm_eq (by omega) σSq hρ u.ofLp]
  change -(-(n : ℝ) / 2 * Real.log (2 * Real.pi) +
      -(1 : ℝ) / 2 * Real.log (gmCov n σSq ρ).det +
      -(u ⟨0, by omega⟩ ^ 2 / (2 * σSq) +
        ∑ k : Fin (n - 1),
          (u ⟨(k : ℕ) + 1, by omega⟩ - ρ * u ⟨(k : ℕ), by omega⟩) ^ 2 /
            (2 * σSq * (1 - ρ ^ 2)))) = _
  ring

/-- Positive semidefiniteness of `gmInnovationDiag n σSq ρ` when `0 ≤ σSq` and `|ρ| ≤ 1`. -/
theorem gmInnovationDiag_posSemidef (n : ℕ) {σSq ρ : ℝ}
    (hσ : 0 ≤ σSq) (hρ : |ρ| ≤ 1) :
    (gmInnovationDiag n σSq ρ).PosSemidef := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
    linarith
  rw [gmInnovationDiag_def, Matrix.posSemidef_diagonal_iff]
  intro i
  split_ifs
  · exact hσ
  · exact mul_nonneg hσ h1

/-- Positive semidefiniteness of `gmCov n σSq ρ` when `0 ≤ σSq` and `|ρ| ≤ 1`. -/
theorem gmCov_posSemidef (n : ℕ) {σSq ρ : ℝ} (hσ : 0 ≤ σSq) (hρ : |ρ| ≤ 1) :
    (gmCov n σSq ρ).PosSemidef := by
  rw [← gmInnovationMatrix_mul_diag_mul_transpose]
  have hconj : (gmInnovationMatrix n ρ)ᵀ = (gmInnovationMatrix n ρ)ᴴ := by
    ext i j
    simp
  rw [hconj]
  exact (gmInnovationDiag_posSemidef n hσ hρ).mul_mul_conjTranspose_same _

/-- Pushing forward the diagonal innovation Gaussian measure
`multivariateGaussian 0 (gmInnovationDiag n σSq ρ)` along `(gmInnovationMatrix n ρ).toEuclideanLin`
yields `multivariateGaussian 0 (gmCov n σSq ρ)`. -/
theorem map_gmInnovationMatrix_multivariateGaussian (n : ℕ) {σSq ρ : ℝ}
    (hσ : 0 ≤ σSq) (hρ : |ρ| ≤ 1) :
    (multivariateGaussian 0 (gmInnovationDiag n σSq ρ)).map
        (gmInnovationMatrix n ρ).toEuclideanLin =
      multivariateGaussian 0 (gmCov n σSq ρ) := by
  let L := gmInnovationMatrix n ρ
  let D := gmInnovationDiag n σSq ρ
  have hf_cont : Continuous (L.toEuclideanLin :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    L.toEuclideanLin.continuous_of_finiteDimensional
  have hf_meas : Measurable (L.toEuclideanLin :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    hf_cont.measurable
  apply Measure.ext_of_charFun
  ext t
  have hcont_exp : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (↑(inner ℝ x t) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [charFun_apply, integral_map hf_meas.aemeasurable hcont_exp.aestronglyMeasurable]
  have hadj : ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℝ (L.toEuclideanLin x) t = inner ℝ x (Lᵀ.toEuclideanLin t) := by
    intro x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change dotProduct t.ofLp (L *ᵥ x.ofLp) = dotProduct (Lᵀ *ᵥ t.ofLp) x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp_rw [hadj]
  rw [← charFun_apply,
    charFun_multivariateGaussian (gmInnovationDiag_posSemidef n hσ hρ),
    charFun_multivariateGaussian (gmCov_posSemidef n hσ hρ)]
  have hquad : dotProduct (Lᵀ.toEuclideanLin t).ofLp
      (gmInnovationDiag n σSq ρ *ᵥ (Lᵀ.toEuclideanLin t).ofLp) =
      dotProduct t.ofLp (gmCov n σSq ρ *ᵥ t.ofLp) := by
    change dotProduct (Lᵀ *ᵥ t.ofLp) (D *ᵥ (Lᵀ *ᵥ t.ofLp)) =
      dotProduct t.ofLp (gmCov n σSq ρ *ᵥ t.ofLp)
    rw [← gmInnovationMatrix_mul_diag_mul_transpose n σSq ρ]
    change dotProduct (Lᵀ *ᵥ t.ofLp) (D *ᵥ (Lᵀ *ᵥ t.ofLp)) =
      dotProduct t.ofLp ((L * D * Lᵀ) *ᵥ t.ofLp)
    calc
      dotProduct (Lᵀ *ᵥ t.ofLp) (D *ᵥ (Lᵀ *ᵥ t.ofLp))
        = dotProduct (t.ofLp ᵥ* L) (D *ᵥ (Lᵀ *ᵥ t.ofLp)) := by rw [Matrix.mulVec_transpose]
      _ = dotProduct t.ofLp (L *ᵥ (D *ᵥ (Lᵀ *ᵥ t.ofLp))) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct t.ofLp ((L * D * Lᵀ) *ᵥ t.ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hquad]
  simp [inner_zero_right]

end InnovationAndInverse

section PathGraphAndChainMetric

/-- For `0 < σSq`, `|ρ| < 1`, and `ρ ≠ 0`, the precision-induced interaction graph
`precisionGraph (gmPrec n σSq ρ)` equals `SimpleGraph.pathGraph n`. -/
theorem precisionGraph_gmPrec_eq_pathGraph {n : ℕ} {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    precisionGraph (gmPrec n σSq ρ) = SimpleGraph.pathGraph n := by
  have h1 : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  ext u v
  rw [precisionGraph_adj_iff (gmPrec_isSymm n σSq ρ), SimpleGraph.pathGraph_adj]
  constructor
  · rintro ⟨huv, hQ⟩
    have hnot0 : Int.natAbs ((u : ℤ) - (v : ℤ)) ≠ 0 := by
      intro h0
      apply huv
      exact Fin.ext (by omega)
    by_contra hnot_adj
    have hgt1 : 1 < Int.natAbs ((u : ℤ) - (v : ℤ)) := by omega
    exact hQ (gmPrec_apply_of_gt_one σSq ρ hgt1)
  · intro hadj
    have habs : Int.natAbs ((u : ℤ) - (v : ℤ)) = 1 := by omega
    have huv : u ≠ v := by
      intro heq
      subst heq
      simp at habs
    refine ⟨huv, ?_⟩
    rw [gmPrec_apply_adj σSq ρ habs]
    exact div_ne_zero (neg_ne_zero.mpr hρ0) (mul_ne_zero hσ.ne' h1.ne')

/-- Explicit nearest-neighbor edge set `{{i, i + 1} | i < n - 1}` of
`precisionGraph (gmPrec n σSq ρ)` when `0 < σSq`, `|ρ| < 1`, and `ρ ≠ 0`. -/
theorem edgeFinset_precisionGraph_gmPrec {n : ℕ} {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    (precisionGraph (gmPrec n σSq ρ)).edgeFinset =
      Finset.univ.image (fun i : Fin (n - 1) ↦
        s((⟨(i : ℕ), by omega⟩ : Fin n), ⟨(i : ℕ) + 1, by omega⟩)) := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, precisionGraph_gmPrec_eq_pathGraph hσ hρ hρ0,
    Finset.mem_image]
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj, Finset.mem_univ, true_and,
      Sym2.eq_iff]
    constructor
    · rintro (huv | hvu)
      · refine ⟨⟨(u : ℕ), by have := v.isLt; omega⟩, Or.inl ⟨Fin.ext rfl, ?_⟩⟩
        exact Fin.ext (by dsimp only; omega)
      · refine ⟨⟨(v : ℕ), by have := u.isLt; omega⟩, Or.inr ⟨Fin.ext rfl, ?_⟩⟩
        exact Fin.ext (by dsimp only; omega)
    · rintro ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · left
        rw [← hu, ← hv]
      · right
        rw [← hu, ← hv]

/-- Exact edge count `n - 1` of `precisionGraph (gmPrec n σSq ρ)` when `0 < σSq`, `|ρ| < 1`,
and `ρ ≠ 0`. -/
theorem edgeFinset_precisionGraph_gmPrec_card {n : ℕ} {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    (precisionGraph (gmPrec n σSq ρ)).edgeFinset.card = n - 1 := by
  rw [edgeFinset_precisionGraph_gmPrec hσ hρ hρ0, Finset.card_image_of_injective]
  · exact Fintype.card_fin (n - 1)
  · intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have v1 : (i : ℕ) = (j : ℕ) := congrArg (fun x : Fin n ↦ (x : ℕ)) h1
      exact Fin.ext v1
    · have v1 : (i : ℕ) = (j : ℕ) + 1 := congrArg (fun x : Fin n ↦ (x : ℕ)) h1
      have v2 : (i : ℕ) + 1 = (j : ℕ) := congrArg (fun x : Fin n ↦ (x : ℕ)) h2
      omega

/-- Exact pathwidth `1` of `precisionGraph (gmPrec n σSq ρ)` when `2 ≤ n` and `ρ ≠ 0`. -/
theorem pathwidth_precisionGraph_gmPrec {n : ℕ} (hn : 2 ≤ n) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    (precisionGraph (gmPrec n σSq ρ)).pathwidth = 1 := by
  rw [precisionGraph_gmPrec_eq_pathGraph hσ hρ hρ0]
  exact SimpleGraph.pathwidth_pathGraph_of_two_le hn

/-- Nearest-neighbor chain coupling coefficient `β_i = β_{i, i + 1}` of the first-order
Gauss–Markov noise-effect metric. -/
noncomputable def gmChainBeta {n : ℕ} (σSq ρ : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) : ℝ :=
  pairwiseCoeff (gmPrec n σSq ρ) r ⟨(i : ℕ), by omega⟩ ⟨(i : ℕ) + 1, by omega⟩

/-- Definitional unfolding lemma for `gmChainBeta`. -/
theorem gmChainBeta_def {n : ℕ} (σSq ρ : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) :
    gmChainBeta σSq ρ r i =
      pairwiseCoeff (gmPrec n σSq ρ) r ⟨(i : ℕ), by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ := by rfl

/-- Closed-form expression `β_i = -(4 ρ / (σ² (1 - ρ²))) s_i s_{i + 1}` for `gmChainBeta`. -/
theorem gmChainBeta_eq {n : ℕ} (σSq ρ : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) :
    gmChainBeta σSq ρ r i =
      -(4 * ρ / (σSq * (1 - ρ ^ 2))) *
        hardDecisionRef r ⟨(i : ℕ), by omega⟩ *
        hardDecisionRef r ⟨(i : ℕ) + 1, by omega⟩ := by
  have hadj : Int.natAbs ((((⟨(i : ℕ), by omega⟩ : Fin n) : ℕ) : ℤ) -
      (((⟨(i : ℕ) + 1, by omega⟩ : Fin n) : ℕ) : ℤ)) = 1 := by
    dsimp only
    omega
  rw [gmChainBeta_def, pairwiseCoeff_def, gmPrec_apply_adj σSq ρ hadj]
  ring

/-- Nearest-neighbor chain reduction of `quadMetric (gmPrec n σSq ρ) r z`. -/
theorem quadMetric_gmPrec_eq_chain {n : ℕ} (σSq ρ : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) :
    quadMetric (gmPrec n σSq ρ) r z =
      (∑ i : Fin n, unaryCoeff (gmPrec n σSq ρ) r i * bitToReal (z i)) +
        ∑ i : Fin (n - 1),
          gmChainBeta σSq ρ r i *
            bitToReal (z ⟨(i : ℕ), by omega⟩) *
            bitToReal (z ⟨(i : ℕ) + 1, by omega⟩) := by
  rw [quadMetric_def]
  congr 1
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n with i < j,
        pairwiseCoeff (gmPrec n σSq ρ) r i j * bitToReal (z i) * bitToReal (z j)) =
      if h : (i : ℕ) + 1 < n then
        pairwiseCoeff (gmPrec n σSq ρ) r i ⟨(i : ℕ) + 1, h⟩ *
          bitToReal (z i) * bitToReal (z ⟨(i : ℕ) + 1, h⟩)
      else 0 := by
    intro i
    split_ifs with h
    · let ip1 : Fin n := ⟨(i : ℕ) + 1, h⟩
      rw [Finset.sum_eq_single ip1]
      · intro j hj hne
        rw [Finset.mem_filter] at hj
        have hlt : (i : ℕ) < (j : ℕ) := hj.2
        have hjne : (j : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hne (Fin.ext heq)
        have hgt : 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) := by omega
        rw [pairwiseCoeff_def, gmPrec_apply_of_gt_one σSq ρ hgt]
        ring
      · intro hnotmem
        rw [Finset.mem_filter] at hnotmem
        have hip1 : i < ip1 := Fin.lt_def.mpr (by dsimp [ip1]; omega)
        exact False.elim (hnotmem ⟨Finset.mem_univ _, hip1⟩)
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hlt : (i : ℕ) < (j : ℕ) := hj.2
      have hj_lt := j.isLt
      omega
  simp_rw [hinner]
  let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) + 1 < n)
  have hdite : (∑ i : Fin n,
      if h : (i : ℕ) + 1 < n then
        pairwiseCoeff (gmPrec n σSq ρ) r i ⟨(i : ℕ) + 1, h⟩ *
          bitToReal (z i) * bitToReal (z ⟨(i : ℕ) + 1, h⟩)
      else 0) =
      ∑ i ∈ S,
        if h : (i : ℕ) + 1 < n then
          pairwiseCoeff (gmPrec n σSq ρ) r i ⟨(i : ℕ) + 1, h⟩ *
            bitToReal (z i) * bitToReal (z ⟨(i : ℕ) + 1, h⟩)
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  rw [hdite]
  refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ S) ↦
      (⟨(i : ℕ), by
        have hi' : (i : ℕ) + 1 < n := (Finset.mem_filter.mp hi).2
        omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro i₁ _ i₂ _ heq
    have hv : (i₁ : ℕ) = (i₂ : ℕ) := congrArg (fun x : Fin (n - 1) ↦ (x : ℕ)) heq
    exact Fin.ext hv
  · intro k _
    refine ⟨⟨(k : ℕ), by omega⟩, ?_, Fin.ext rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i hi
    have h : (i : ℕ) + 1 < n := (Finset.mem_filter.mp hi).2
    simp only [h, ↓reduceDIte, gmChainBeta_def]

end PathGraphAndChainMetric

section MemorylessSpecialCase

/-- At `ρ = 0`, `gmCov n σSq 0` reduces to the isotropic covariance `σSq • 1`. -/
theorem gmCov_zero_rho (n : ℕ) (σSq : ℝ) :
    gmCov n σSq 0 = σSq • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hpos : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by
      intro h0
      apply hij
      exact Fin.ext (by omega)
    simp [gmCov_apply, Matrix.one_apply_ne hij, zero_pow hpos]

/-- At `ρ = 0`, `gmPrec n σSq 0` reduces to the diagonal precision `σSq⁻¹ • 1`. -/
theorem gmPrec_zero_rho (n : ℕ) (σSq : ℝ) :
    gmPrec n σSq 0 = σSq⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [gmPrec_def]
  split_ifs with hle
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs <;> simp [one_div]
    · simp [hij]

/-- At `ρ = 0`, the precision-induced interaction graph is edgeless (`⊥`). -/
theorem precisionGraph_gmPrec_zero (n : ℕ) (σSq : ℝ) :
    precisionGraph (gmPrec n σSq 0) = ⊥ := by
  ext i j
  rw [precisionGraph_adj_iff (gmPrec_isSymm n σSq 0)]
  simp only [SimpleGraph.bot_adj, iff_false, not_and, not_not]
  intro hij
  rw [gmPrec_zero_rho, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-- At `ρ = 0`, `edgeFinset` of `precisionGraph (gmPrec n σSq 0)` is empty. -/
theorem edgeFinset_precisionGraph_gmPrec_zero (n : ℕ) (σSq : ℝ) :
    (precisionGraph (gmPrec n σSq 0)).edgeFinset = ∅ := by
  ext e
  simp [precisionGraph_gmPrec_zero]

/-- At `ρ = 0`, all off-diagonal pairwise coefficients vanish (`β_{ij} = 0` for `i ≠ j`). -/
theorem pairwiseCoeff_gmPrec_zero_of_ne {n : ℕ} (σSq : ℝ) (r : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    pairwiseCoeff (gmPrec n σSq 0) r i j = 0 := by
  rw [pairwiseCoeff_def, gmPrec_zero_rho, Matrix.smul_apply, Matrix.one_apply_ne hij,
    smul_zero, mul_zero]

/-- At `ρ = 0`, every chain coupling coefficient vanishes (`gmChainBeta σSq 0 r i = 0`). -/
@[simp]
theorem gmChainBeta_zero {n : ℕ} (σSq : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) :
    gmChainBeta σSq 0 r i = 0 := by
  rw [gmChainBeta_eq]
  simp

/-- At `ρ = 0`, the unary coefficient reduces to the coordinatewise reliability weight
`α_i = 2 |r_i| / σ²`. -/
theorem unaryCoeff_gmPrec_zero {n : ℕ} (σSq : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    unaryCoeff (gmPrec n σSq 0) r i = 2 * |r i| / σSq := by
  rw [unaryCoeff_def, gmPrec_zero_rho]
  have hmv : ((σSq⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (residualRef r).ofLp) i =
      σSq⁻¹ * (r i - hardDecisionRef r i) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Pi.smul_apply, residualRef_apply]
  rw [hmv, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  calc
    2 * hardDecisionRef r i * (σSq⁻¹ * (r i - hardDecisionRef r i)) + 2 * σSq⁻¹
      = 2 * σSq⁻¹ *
          (hardDecisionRef r i * r i - hardDecisionRef r i ^ 2 + 1) := by ring
    _ = 2 * |r i| / σSq := by
          rw [hardDecisionRef_mul_self, hardDecisionRef_sq]
          ring

/-- Coordinate-additive memoryless Gaussian metric `W_r(z) = (2 / σ²) ∑_i |r_i| z_i` at `ρ = 0`. -/
theorem quadMetric_gmPrec_zero {n : ℕ} (σSq : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) :
    quadMetric (gmPrec n σSq 0) r z =
      (2 / σSq) * ∑ i : Fin n, |r i| * bitToReal (z i) := by
  rw [quadMetric_gmPrec_eq_chain]
  simp only [gmChainBeta_zero, zero_mul, Finset.sum_const_zero, add_zero,
    unaryCoeff_gmPrec_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end MemorylessSpecialCase

section NominalSNRAndCoupling

/-- Nominal marginal noise variance `σ² = (2 R_c 10^{(E_b / N_0)_{dB} / 10})⁻¹` for a binary
code of rate `Rc` and unit-energy BPSK signaling. -/
noncomputable def nominalNoiseVariance (Rc ebN0dB : ℝ) : ℝ :=
  (2 * Rc * (10 : ℝ) ^ (ebN0dB / 10))⁻¹

/-- Definitional unfolding lemma for `nominalNoiseVariance`. -/
theorem nominalNoiseVariance_def (Rc ebN0dB : ℝ) :
    nominalNoiseVariance Rc ebN0dB = (2 * Rc * (10 : ℝ) ^ (ebN0dB / 10))⁻¹ := by rfl

/-- Positivity of `nominalNoiseVariance Rc ebN0dB` whenever `0 < Rc`. -/
theorem nominalNoiseVariance_pos {Rc : ℝ} (hRc : 0 < Rc) (ebN0dB : ℝ) :
    0 < nominalNoiseVariance Rc ebN0dB := by
  rw [nominalNoiseVariance_def]
  have h10 : 0 < (10 : ℝ) ^ (ebN0dB / 10) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-- Strict antitonicity of `nominalNoiseVariance` in the code rate `Rc` on `(0, ∞)`. -/
theorem nominalNoiseVariance_lt_of_rc_lt {Rc₁ Rc₂ : ℝ} (hRc₁ : 0 < Rc₁)
    (h : Rc₁ < Rc₂) (ebN0dB : ℝ) :
    nominalNoiseVariance Rc₂ ebN0dB < nominalNoiseVariance Rc₁ ebN0dB := by
  rw [nominalNoiseVariance_def, nominalNoiseVariance_def]
  have h10 : 0 < (10 : ℝ) ^ (ebN0dB / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos : 0 < 2 * Rc₁ * (10 : ℝ) ^ (ebN0dB / 10) := by positivity
  have hlt : 2 * Rc₁ * (10 : ℝ) ^ (ebN0dB / 10) < 2 * Rc₂ * (10 : ℝ) ^ (ebN0dB / 10) :=
    mul_lt_mul_of_pos_right (by linarith) h10
  exact inv_strictAnti₀ hpos hlt

/-- Strict antitonicity of `nominalNoiseVariance Rc` in `ebN0dB` when `0 < Rc`. -/
theorem nominalNoiseVariance_strictAnti_ebN0dB {Rc : ℝ} (hRc : 0 < Rc) :
    StrictAnti (nominalNoiseVariance Rc) := by
  intro d₁ d₂ hd
  rw [nominalNoiseVariance_def, nominalNoiseVariance_def]
  have h10_1 : 0 < (10 : ℝ) ^ (d₁ / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have hrpow : (10 : ℝ) ^ (d₁ / 10) < (10 : ℝ) ^ (d₂ / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hpos : 0 < 2 * Rc * (10 : ℝ) ^ (d₁ / 10) := by positivity
  have hlt : 2 * Rc * (10 : ℝ) ^ (d₁ / 10) < 2 * Rc * (10 : ℝ) ^ (d₂ / 10) :=
    mul_lt_mul_of_pos_left hrpow (by positivity)
  exact inv_strictAnti₀ hpos hlt

/-- Under `nominalNoiseVariance`, varying `ρ` preserves every coordinate's marginal variance
`Σ_{ii} = nominalNoiseVariance Rc ebN0dB`, while for `2 ≤ n` the finite-block covariance
determinant strictly decreases as `|ρ|` increases on `[0, 1)`. -/
theorem nominalNoiseVariance_marginal_invariant_and_det_strictAnti {n : ℕ} (hn : 2 ≤ n)
    {Rc : ℝ} (hRc : 0 < Rc) (ebN0dB : ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ : |ρ₁| < |ρ₂|) (hρ₂ : |ρ₂| < 1) :
    (∀ i : Fin n, gmCov n (nominalNoiseVariance Rc ebN0dB) ρ₁ i i =
        nominalNoiseVariance Rc ebN0dB ∧
      gmCov n (nominalNoiseVariance Rc ebN0dB) ρ₂ i i =
        nominalNoiseVariance Rc ebN0dB) ∧
      (gmCov n (nominalNoiseVariance Rc ebN0dB) ρ₂).det <
        (gmCov n (nominalNoiseVariance Rc ebN0dB) ρ₁).det := by
  refine ⟨fun i ↦ ⟨gmCov_apply_diag _ _ _ i, gmCov_apply_diag _ _ _ i⟩, ?_⟩
  have hσ : 0 < nominalNoiseVariance Rc ebN0dB := nominalNoiseVariance_pos hRc ebN0dB
  rw [det_gmCov (by omega), det_gmCov (by omega)]
  have hsq_lt : ρ₁ ^ 2 < ρ₂ ^ 2 := by
    have h1 : |ρ₁| ^ 2 < |ρ₂| ^ 2 :=
      pow_lt_pow_left₀ hρ (abs_nonneg _) (by omega)
    simpa only [sq_abs] using h1
  have hsq2 : ρ₂ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  have hpow : (1 - ρ₂ ^ 2) ^ (n - 1) < (1 - ρ₁ ^ 2) ^ (n - 1) :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  exact mul_lt_mul_of_pos_left hpow (pow_pos hσ n)

/-- Scaling a precision matrix by a scalar `c` scales `quadMetric` by `c`. -/
theorem quadMetric_smul {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    quadMetric (c • Q) r z = c * quadMetric Q r z := by
  rw [quadMetric_def, quadMetric_def, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unaryCoeff_def, unaryCoeff_def, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pairwiseCoeff_def, pairwiseCoeff_def, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Order-preserving normalized Gauss–Markov precision matrix
`(σ² (1 - η²) / (1 + η²)) • gmPrec n σSq η` having unit interior diagonal entries. -/
noncomputable def gmNormalizedPrec (n : ℕ) (σSq η : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (σSq * (1 - η ^ 2) / (1 + η ^ 2)) • gmPrec n σSq η

/-- Definitional unfolding lemma for `gmNormalizedPrec`. -/
theorem gmNormalizedPrec_def (n : ℕ) (σSq η : ℝ) :
    gmNormalizedPrec n σSq η = (σSq * (1 - η ^ 2) / (1 + η ^ 2)) • gmPrec n σSq η := by rfl

@[simp]
theorem gmNormalizedPrec_apply (n : ℕ) (σSq η : ℝ) (i j : Fin n) :
    gmNormalizedPrec n σSq η i j =
      (σSq * (1 - η ^ 2) / (1 + η ^ 2)) * gmPrec n σSq η i j := by
  simp [gmNormalizedPrec_def]

/-- Normalized nearest-neighbor Gauss–Markov coupling function `g(η) = η / (1 + η²)`. -/
noncomputable def gmCoupling (η : ℝ) : ℝ := η / (1 + η ^ 2)

/-- Definitional unfolding lemma for `gmCoupling`. -/
theorem gmCoupling_def (η : ℝ) : gmCoupling η = η / (1 + η ^ 2) := by rfl

/-- Order-equivalence between `quadMetric (gmPrec n σSq η) r` and
`quadMetric (gmNormalizedPrec n σSq η) r` for `0 < σSq` and `|η| < 1`. -/
theorem areOrderEquivalent_quadMetric_gmNormalizedPrec {n : ℕ} {σSq η : ℝ}
    (hσ : 0 < σSq) (hη : |η| < 1) (r : EuclideanSpace ℝ (Fin n)) :
    AreOrderEquivalent (quadMetric (gmPrec n σSq η) r)
      (quadMetric (gmNormalizedPrec n σSq η) r) := by
  have h1 : 0 < 1 - η ^ 2 := by
    have hsq : η ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  have hscale : 0 < σSq * (1 - η ^ 2) / (1 + η ^ 2) := by positivity
  rw [areOrderEquivalent_iff]
  refine ⟨σSq * (1 - η ^ 2) / (1 + η ^ 2), hscale, 0, fun z ↦ ?_⟩
  rw [gmNormalizedPrec_def, quadMetric_smul, add_zero]

/-- Interior diagonal entries of `gmNormalizedPrec n σSq η` equal `1` when `0 < σSq` and
`|η| < 1`. -/
theorem gmNormalizedPrec_apply_interior {n : ℕ} {σSq η : ℝ}
    (hσ : 0 < σSq) (hη : |η| < 1) {i : Fin n}
    (hi0 : 0 < (i : ℕ)) (hin : (i : ℕ) < n - 1) :
    gmNormalizedPrec n σSq η i i = 1 := by
  have h1 : 1 - η ^ 2 ≠ 0 := by
    have hsq : η ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  have hplus : 1 + η ^ 2 ≠ 0 := by positivity
  rw [gmNormalizedPrec_apply, gmPrec_apply_interior σSq η hi0 hin]
  field_simp [hσ.ne', h1, hplus]

/-- Endpoint diagonal entries of `gmNormalizedPrec n σSq η` equal `1 / (1 + η²)` for `2 ≤ n`,
`0 < σSq`, and `|η| < 1`. -/
theorem gmNormalizedPrec_apply_endpoint {n : ℕ} (hn : 2 ≤ n) {σSq η : ℝ}
    (hσ : 0 < σSq) (hη : |η| < 1) {i : Fin n}
    (hi : (i : ℕ) = 0 ∨ (i : ℕ) = n - 1) :
    gmNormalizedPrec n σSq η i i = 1 / (1 + η ^ 2) := by
  have h1 : 1 - η ^ 2 ≠ 0 := by
    have hsq : η ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  have hplus : 1 + η ^ 2 ≠ 0 := by positivity
  rw [gmNormalizedPrec_apply]
  rcases hi with hi0 | hin
  · rw [gmPrec_apply_first hn σSq η hi0]
    field_simp [hσ.ne', h1, hplus]
  · rw [gmPrec_apply_last hn σSq η hin]
    field_simp [hσ.ne', h1, hplus]

/-- Magnitude of each nearest-neighbor off-diagonal entry of `gmNormalizedPrec n σSq η` equals
`gmCoupling |η|` (and equals `gmCoupling η` when `0 ≤ η`). -/
theorem abs_gmNormalizedPrec_apply_adj {n : ℕ} {σSq η : ℝ}
    (hσ : 0 < σSq) (hη : |η| < 1) {i j : Fin n}
    (hadj : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1) :
    |gmNormalizedPrec n σSq η i j| = gmCoupling |η| := by
  have h1 : 1 - η ^ 2 ≠ 0 := by
    have hsq : η ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    linarith
  have hplus_pos : 0 < 1 + η ^ 2 := by positivity
  have hentry : gmNormalizedPrec n σSq η i j = -η / (1 + η ^ 2) := by
    rw [gmNormalizedPrec_apply, gmPrec_apply_adj σSq η hadj]
    field_simp [hσ.ne', h1, hplus_pos.ne']
  rw [hentry, abs_div, abs_neg, abs_of_pos hplus_pos, gmCoupling_def, sq_abs]

/-- Exact rational value `g(1/4) = 4/17` of `gmCoupling`. -/
theorem gmCoupling_one_fourth : gmCoupling (1 / 4) = 4 / 17 := by
  norm_num [gmCoupling_def]

/-- Exact rational value `g(1/2) = 2/5` of `gmCoupling`. -/
theorem gmCoupling_one_half : gmCoupling (1 / 2) = 2 / 5 := by
  norm_num [gmCoupling_def]

/-- Exact rational value `g(3/4) = 12/25` of `gmCoupling`. -/
theorem gmCoupling_three_fourths : gmCoupling (3 / 4) = 12 / 25 := by
  norm_num [gmCoupling_def]

/-- Coupling asymmetry around `η = 1 / 2`:
`|g(3/4) - g(1/2)| = 2/25 < 14/85 = |g(1/4) - g(1/2)|`. -/
theorem gmCoupling_asymmetry :
    |gmCoupling (3 / 4) - gmCoupling (1 / 2)| = 2 / 25 ∧
      |gmCoupling (1 / 4) - gmCoupling (1 / 2)| = 14 / 85 ∧
      |gmCoupling (3 / 4) - gmCoupling (1 / 2)| <
        |gmCoupling (1 / 4) - gmCoupling (1 / 2)| := by
  norm_num [gmCoupling_def]

end NominalSNRAndCoupling

section BenchmarkWitness

/-- Non-vacuity benchmark witness instantiating the `3 × 3` stationary Gauss–Markov model at
`σ² = 1` and `ρ = 1 / 2`, verifying positive definiteness, exact inversion, pathwidth `1`, and
distinct interior (`5 / 3`) versus endpoint (`4 / 3`) precision diagonal entries. -/
theorem gm_benchmark_witness :
    (gmCov 3 1 (1 / 2)).PosDef ∧
      (gmPrec 3 1 (1 / 2)).PosDef ∧
      gmCov 3 1 (1 / 2) * gmPrec 3 1 (1 / 2) = 1 ∧
      (precisionGraph (gmPrec 3 1 (1 / 2))).pathwidth = 1 ∧
      (precisionGraph (gmPrec 3 1 (1 / 2))).edgeFinset.card = 2 ∧
      gmPrec 3 1 (1 / 2) 0 0 = 4 / 3 ∧
      gmPrec 3 1 (1 / 2) 1 1 = 5 / 3 ∧
      gmPrec 3 1 (1 / 2) 2 2 = 4 / 3 ∧
      gmPrec 3 1 (1 / 2) 1 1 ≠ gmPrec 3 1 (1 / 2) 0 0 := by
  have hσ : (0 : ℝ) < 1 := one_pos
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hρ0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  refine ⟨gmCov_posDef 3 hσ hρ, gmPrec_posDef 3 hσ hρ,
    gmCov_mul_gmPrec 3 hσ hρ,
    pathwidth_precisionGraph_gmPrec (by omega) hσ hρ hρ0,
    edgeFinset_precisionGraph_gmPrec_card hσ hρ hρ0,
    ?_, ?_, ?_, ?_⟩
  · rw [gmPrec_apply_first (by omega) 1 (1 / 2) (i := 0) rfl]
    norm_num
  · rw [gmPrec_apply_interior 1 (1 / 2) (i := 1) (by decide) (by decide)]
    norm_num
  · rw [gmPrec_apply_last (by omega) 1 (1 / 2) (i := 2) rfl]
    norm_num
  · rw [gmPrec_apply_interior 1 (1 / 2) (i := 1) (by decide) (by decide),
      gmPrec_apply_first (by omega) 1 (1 / 2) (i := 0) rfl]
    norm_num

end BenchmarkWitness

end Papers.arxiv_2607_28363
