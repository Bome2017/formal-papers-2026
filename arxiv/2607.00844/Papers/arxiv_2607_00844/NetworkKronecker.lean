module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00844.Defs

import PaperLib.Analysis.Matrix.SubmatrixNorms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Papers.arxiv_2607_00844.MatrixTools
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Example 2 Models, Minimal Polynomials, and Kronecker SVD Reduction (`arXiv:2607.00844v1`)

This module defines the homogeneous network models and establishes the polynomial and Kronecker
singular-value reductions for Section 6.2 (`examples.tex:226-259`)
of Shakouri, van Waarde, and Camlibel (`arXiv:2607.00844v1`):

- **Models and prior-knowledge sets**: `ex2A`, `ex2B`, `ex2NetworkA`, `ex2NetworkB`,
  `ex2AlphaTrue`, `ex2BetaTrue`, `ex2Eps`, `ex2Rho`, `ex2SingleSigmaPk`, and `ex2NetworkSigmaPk`
  with nonemptiness and boundedness proofs.
- **Exact polynomial invariants**: `charpoly_ex2A`, `minpoly_ex2A`, `natDegree_minpoly_ex2A`,
  `minpoly_one_kronecker`, `natDegree_minpoly_ex2NetworkA`,
  `ex2NetworkSigmaPk_subset_minPolyDegLe`, `annihilatingCoeffs_ex2A`, and
  `annihilatingCoeffs_ex2NetworkA`.
- **Kronecker singular-value invariance (`singularValue_one_kronecker`, `0 < N`)**: proves
  `σ_k(I_N ⊗ M) = σ_{⌊k/N⌋}(M)` for arbitrary finite matrices `M : Matrix p q ℝ`, yielding
  `singularValue_MAB_ex2Network` (correcting `B(α)` to `B(β)` from `examples.tex:258`),
  `singularValue_MA_ex2NetworkA`, `spectralNorm_MA_ex2NetworkA`, `singularValue_DA_ex2NetworkA`,
  `singularValue_DA_ex2NetworkA_last`, and `singularValue_mul_MAB_DA_ex2Network`, together with
  exact index-wise coincidence at `N = 1`.
-/

public section

open scoped ENNReal Kronecker Matrix Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2607_00844

/-! ### 1. Models, Constants, and Prior Knowledge Sets -/

section ModelsAndSets

/-- Single-subsystem state matrix `A(α) ∈ ℝ^{3 × 3}` (`examples.tex:235-239`). -/
noncomputable def ex2A (α : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1 / 100, 0], ![0, 1, 1 / 100], ![α 0, α 1, 1 + α 2]]

theorem ex2A_def (α : Fin 3 → ℝ) :
    ex2A α = Matrix.of ![![1, 1 / 100, 0], ![0, 1, 1 / 100], ![α 0, α 1, 1 + α 2]] := by rfl

/-- Single-subsystem input matrix `B(β) ∈ ℝ^{3 × 2}` (`examples.tex:239-243`). -/
def ex2B (β : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![1, β 0], ![β 1, 1]]

theorem ex2B_def (β : Fin 2 → ℝ) :
    ex2B β = Matrix.of ![![0, 0], ![1, β 0], ![β 1, 1]] := by rfl

/-- Network state matrix `I_N ⊗ A(α)` (`examples.tex:231`). -/
noncomputable def ex2NetworkA (N : ℕ) (α : Fin 3 → ℝ) :
    Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ex2A α

theorem ex2NetworkA_def (N : ℕ) (α : Fin 3 → ℝ) :
    ex2NetworkA N α = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ex2A α := by rfl

/-- Network input matrix `I_N ⊗ B(β)` (`examples.tex:231`). -/
def ex2NetworkB (N : ℕ) (β : Fin 2 → ℝ) : Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ex2B β

theorem ex2NetworkB_def (N : ℕ) (β : Fin 2 → ℝ) :
    ex2NetworkB N β = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ex2B β := by rfl

/-- True parameter vector `α_true = [0.01, -0.2, 0.04]` from `examples.tex:245-247`. -/
noncomputable def ex2AlphaTrue : Fin 3 → ℝ := ![1 / 100, -1 / 5, 1 / 25]

theorem ex2AlphaTrue_def : ex2AlphaTrue = ![1 / 100, -1 / 5, 1 / 25] := by rfl

/-- True parameter vector `β_true = [-0.03, 0.01]` from `examples.tex:247-249`. -/
noncomputable def ex2BetaTrue : Fin 2 → ℝ := ![-3 / 100, 1 / 100]

theorem ex2BetaTrue_def : ex2BetaTrue = ![-3 / 100, 1 / 100] := by rfl

/-- Noise amplitude `ε = 10⁻⁴` from `examples.tex:249`. -/
noncomputable def ex2Eps : ℝ := 1 / 10000

theorem ex2Eps_def : ex2Eps = 1 / 10000 := by rfl

/-- Accuracy target `ρ = 10⁻²` from `examples.tex:253`. -/
noncomputable def ex2Rho : ℝ := 1 / 100

theorem ex2Rho_def : ex2Rho = 1 / 100 := by rfl

/-- Single-subsystem prior knowledge set `{(A(α), B(β)) | ‖α‖, ‖β‖ ≤ 0.1}`. -/
def ex2SingleSigmaPk : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 2) ℝ) :=
  {p | ∃ (α : Fin 3 → ℝ) (β : Fin 2 → ℝ),
    euclidNorm α ≤ 1 / 10 ∧ euclidNorm β ≤ 1 / 10 ∧ p = (ex2A α, ex2B β)}

theorem ex2SingleSigmaPk_def :
    ex2SingleSigmaPk = {p | ∃ (α : Fin 3 → ℝ) (β : Fin 2 → ℝ),
      euclidNorm α ≤ 1 / 10 ∧ euclidNorm β ≤ 1 / 10 ∧ p = (ex2A α, ex2B β)} := by rfl

/-- Homogeneous `N`-node network prior knowledge set `Σ_pk` (`examples.tex:251`). -/
def ex2NetworkSigmaPk (N : ℕ) :
    Set (Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ × Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ) :=
  {p | ∃ (α : Fin 3 → ℝ) (β : Fin 2 → ℝ),
    euclidNorm α ≤ 1 / 10 ∧ euclidNorm β ≤ 1 / 10 ∧
      p = (ex2NetworkA N α, ex2NetworkB N β)}

theorem ex2NetworkSigmaPk_def (N : ℕ) :
    ex2NetworkSigmaPk N = {p | ∃ (α : Fin 3 → ℝ) (β : Fin 2 → ℝ),
      euclidNorm α ≤ 1 / 10 ∧ euclidNorm β ≤ 1 / 10 ∧
        p = (ex2NetworkA N α, ex2NetworkB N β)} := by rfl

theorem ex2SingleSigmaPk_nonempty : ex2SingleSigmaPk.Nonempty :=
  ⟨(ex2A 0, ex2B 0), 0, 0, by simp, by simp, rfl⟩

theorem ex2NetworkSigmaPk_nonempty (N : ℕ) : (ex2NetworkSigmaPk N).Nonempty :=
  ⟨(ex2NetworkA N 0, ex2NetworkB N 0), 0, 0, by simp, by simp, rfl⟩

theorem abs_coord_le_euclidNorm {k : Type*} [Fintype k] {v : k → ℝ} {r : ℝ}
    (hv : euclidNorm v ≤ r) (i : k) : |v i| ≤ r := by
  have h1 : |v i| ≤ euclidNorm v := by
    rw [← Real.sqrt_sq_eq_abs, euclidNorm_def, dotProduct]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact h1.trans hv

private lemma spectralNorm_ex2A_sub_one_le {α : Fin 3 → ℝ} (hα : euclidNorm α ≤ 1 / 10) :
    Matrix.spectralNorm (ex2A α - 1) ≤ 11 / 100 := by
  have ha0 : |α 0| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 0
  have ha1 : |α 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 1
  have ha2 : |α 2| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 2
  have ha_sq : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 ≤ (1 / 10) ^ 2 := by
    have hsq := pow_le_pow_left₀ (euclidNorm_nonneg α) hα 2
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_three] at hsq
    nlinarith
  rw [spectralNorm_le_iff_euclidNorm (by positivity)]
  intro v
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg (by positivity) (euclidNorm_nonneg _))).mp ?_
  rw [mul_pow, euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_three]
  have hr0 : ((ex2A α - 1) *ᵥ v) 0 = (1 / 100) * v 1 := by
    simp [ex2A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hr1 : ((ex2A α - 1) *ᵥ v) 1 = (1 / 100) * v 2 := by
    simp [ex2A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hr2 : ((ex2A α - 1) *ᵥ v) 2 = α 0 * v 0 + α 1 * v 1 + α 2 * v 2 := by
    simp [ex2A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcs : (α 0 * v 0 + α 1 * v 1 + α 2 * v 2) ^ 2 ≤
      (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α v
    simpa only [Fin.sum_univ_three, sq] using hs
  rw [hr0, hr1, hr2]
  nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2), sq_nonneg (α 0), sq_nonneg (α 1),
    sq_nonneg (α 2), ha0, ha1, ha2]

theorem spectralNorm_ex2A_le {α : Fin 3 → ℝ} (hα : euclidNorm α ≤ 1 / 10) :
    Matrix.spectralNorm (ex2A α) ≤ 111 / 100 := by
  have htri : Matrix.spectralNorm (ex2A α) ≤
      Matrix.spectralNorm (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Matrix.spectralNorm (ex2A α - 1) := by
    calc Matrix.spectralNorm (ex2A α)
        = Matrix.spectralNorm ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (ex2A α - 1)) := by
          congr 1; abel
      _ ≤ _ := Matrix.spectralNorm_add_le (1 : Matrix (Fin 3) (Fin 3) ℝ) (ex2A α - 1)
  have h1 : Matrix.spectralNorm (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ 1 := by
    rw [spectralNorm_le_iff_euclidNorm zero_le_one]
    intro v; simp
  linarith [spectralNorm_ex2A_sub_one_le hα]

private lemma spectralNorm_ex2B_le {β : Fin 2 → ℝ} (hβ : euclidNorm β ≤ 1 / 10) :
    Matrix.spectralNorm (ex2B β) ≤ 2 := by
  have hb0 : |β 0| ≤ 1 / 10 := abs_coord_le_euclidNorm hβ 0
  have hb1 : |β 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hβ 1
  rw [spectralNorm_le_iff_euclidNorm (by norm_num)]
  intro v
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg (by norm_num) (euclidNorm_nonneg _))).mp ?_
  rw [mul_pow, euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two]
  have hr0 : (ex2B β *ᵥ v) 0 = 0 := by
    simp [ex2B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hr1 : (ex2B β *ᵥ v) 1 = v 0 + β 0 * v 1 := by
    simp [ex2B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hr2 : (ex2B β *ᵥ v) 2 = β 1 * v 0 + v 1 := by
    simp [ex2B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hr0, hr1, hr2]
  have h1 : (v 0 + β 0 * v 1) ^ 2 ≤ 2 * (v 0 ^ 2 + (β 0 * v 1) ^ 2) := by
    nlinarith [sq_nonneg (v 0 - β 0 * v 1)]
  have h2 : (β 1 * v 0 + v 1) ^ 2 ≤ 2 * ((β 1 * v 0) ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg (β 1 * v 0 - v 1)]
  have hb0sq : β 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hb0]
  have hb1sq : β 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hb1]
  have h3 : (β 0 * v 1) ^ 2 ≤ v 1 ^ 2 := by nlinarith [sq_nonneg (v 1)]
  have h4 : (β 1 * v 0) ^ 2 ≤ v 0 ^ 2 := by nlinarith [sq_nonneg (v 0)]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma spectralNorm_one_kronecker_le {N : ℕ} {p q : Type*} [Fintype p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ) :
    Matrix.spectralNorm ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M) ≤ Matrix.spectralNorm M := by
  rw [spectralNorm_le_iff_euclidNorm (Matrix.spectralNorm_nonneg M)]
  intro v
  refine (sq_le_sq₀ (euclidNorm_nonneg _)
    (mul_nonneg (Matrix.spectralNorm_nonneg M) (euclidNorm_nonneg v))).mp ?_
  rw [mul_pow, euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  have hrow : ∀ (u : Fin N) (i : p),
      (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M) *ᵥ v) (u, i) = (M *ᵥ fun j ↦ v (u, j)) i := by
    intro u i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'; simp [hu'.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hMv := pow_le_pow_left₀ (euclidNorm_nonneg _)
    (euclidNorm_mulVec_le M (fun j ↦ v (u, j))) 2
  rw [mul_pow, euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct] at hMv
  simpa only [hrow] using hMv

theorem ex2SingleSigmaPk_isBounded : Bornology.IsBounded ex2SingleSigmaPk := by
  rw [isBounded_pair_iff_pairSpectralNorm]
  refine ⟨4, ?_⟩
  rintro p ⟨α, β, hα, hβ, rfl⟩
  have h1 := pairSpectralNorm_le_add (ex2A α, ex2B β)
  linarith [spectralNorm_ex2A_le hα, spectralNorm_ex2B_le hβ]

theorem ex2NetworkSigmaPk_isBounded (N : ℕ) : Bornology.IsBounded (ex2NetworkSigmaPk N) := by
  rw [isBounded_pair_iff_pairSpectralNorm]
  refine ⟨4, ?_⟩
  rintro p ⟨α, β, hα, hβ, rfl⟩
  have h1 := pairSpectralNorm_le_add (ex2NetworkA N α, ex2NetworkB N β)
  have hA : Matrix.spectralNorm (ex2NetworkA N α) ≤ 111 / 100 :=
    (spectralNorm_one_kronecker_le (ex2A α)).trans (spectralNorm_ex2A_le hα)
  have hB : Matrix.spectralNorm (ex2NetworkB N β) ≤ 2 :=
    (spectralNorm_one_kronecker_le (ex2B β)).trans (spectralNorm_ex2B_le hβ)
  linarith

end ModelsAndSets

/-! ### 2. Characteristic Polynomial, Minimal Polynomial, and Annihilating Coefficients -/

section PolyAnalysis

private lemma det_fin_three_eq {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  rw [Matrix.det_fin_three]; ring

/-- Exact characteristic polynomial of `ex2A α`. -/
theorem charpoly_ex2A (α : Fin 3 → ℝ) :
    (ex2A α).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (3 + α 2) * Polynomial.X ^ 2 +
        Polynomial.C (3 + 2 * α 2 - (1 / 100) * α 1) * Polynomial.X -
        Polynomial.C (1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0) := by
  rw [Matrix.charpoly, det_fin_three_eq]
  have h100 : (Polynomial.C (1 / 100 : ℝ)) ^ 2 = Polynomial.C (1 / 10000 : ℝ) := by
    rw [← map_pow]; norm_num
  have h2 : (Polynomial.C (2 : ℝ) : Polynomial ℝ) = 2 := map_ofNat Polynomial.C 2
  have h3 : (Polynomial.C (3 : ℝ) : Polynomial ℝ) = 3 := map_ofNat Polynomial.C 3
  simp only [map_sub, map_add, map_mul, map_one, h2, h3]
  simp [ex2A]
  ring_nf
  rw [h100]
  ring

/-- `minpoly ℝ (ex2A α)` coincides with `(ex2A α).charpoly` and has degree `3`. -/
theorem minpoly_ex2A (α : Fin 3 → ℝ) : minpoly ℝ (ex2A α) = (ex2A α).charpoly := by
  refine (minpoly.unique' ℝ (ex2A α) (Matrix.charpoly_monic _)
    (Matrix.aeval_self_charpoly _) ?_).symm
  intro q hq_deg
  rw [or_iff_not_imp_left]
  intro hq0 hqaev
  rw [Polynomial.degree_eq_natDegree hq0,
    Polynomial.degree_eq_natDegree (Matrix.charpoly_monic (ex2A α)).ne_zero,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Nat.cast_lt] at hq_deg
  have hq_le : q.natDegree ≤ 2 := by omega
  have hsum := Polynomial.aeval_eq_sum_range' (p := q) (Nat.lt_succ_of_le hq_le) (ex2A α)
  rw [hqaev, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one] at hsum
  let v₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hv_zero : (q.coeff 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      q.coeff 1 • ex2A α + q.coeff 2 • ex2A α ^ 2) *ᵥ v₀ = 0 := by
    rw [← hsum, Matrix.zero_mulVec]
  have h1v : ex2A α *ᵥ v₀ = ![0, 1 / 100, 1 + α 2] := by
    ext i; fin_cases i <;> simp [ex2A, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2v : (ex2A α ^ 2) *ᵥ v₀ =
      ![1 / 10000, (2 + α 2) / 100, α 1 / 100 + (1 + α 2) ^ 2] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, h1v]
    ext i; fin_cases i <;>
      simp [ex2A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, h1v, h2v] at hv_zero
  have c0 : q.coeff 2 * (1 / 10000) = 0 := by simpa [v₀] using congr_fun hv_zero 0
  have c1 : q.coeff 1 * (1 / 100) + q.coeff 2 * ((2 + α 2) / 100) = 0 := by
    simpa [v₀] using congr_fun hv_zero 1
  have c2 : q.coeff 0 + q.coeff 1 * (1 + α 2) +
      q.coeff 2 * (α 1 / 100 + (1 + α 2) ^ 2) = 0 := by
    simpa [v₀] using congr_fun hv_zero 2
  have hc2 : q.coeff 2 = 0 := by linarith
  rw [hc2] at c1
  have hc1 : q.coeff 1 = 0 := by linarith
  rw [hc1, hc2] at c2
  have hc0 : q.coeff 0 = 0 := by linarith
  apply hq0
  rw [Polynomial.as_sum_range' q 3 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [hc0, hc1, hc2]

theorem natDegree_minpoly_ex2A (α : Fin 3 → ℝ) : (minpoly ℝ (ex2A α)).natDegree = 3 := by
  rw [minpoly_ex2A, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- For `N > 0`, `minpoly ℝ (I_N ⊗ A) = minpoly ℝ A` for every square matrix `A`. -/
theorem minpoly_one_kronecker {N : ℕ} (hN : 0 < N) {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    minpoly ℝ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A) = minpoly ℝ A := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let κ : Matrix n n ℝ →ₐ[ℝ] Matrix (Fin N × n) (Fin N × n) ℝ :=
    { toFun := fun M ↦ (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun M₁ M₂ ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      map_zero' := Matrix.kronecker_zero _
      map_add' := fun M₁ M₂ ↦ Matrix.kronecker_add _ M₁ M₂
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.kronecker_smul, Matrix.one_kronecker_one] }
  have hκ_inj : Function.Injective κ := by
    intro M₁ M₂ hM
    ext i j
    have hij := congr_fun (congr_fun hM (⟨0, hN⟩, i)) (⟨0, hN⟩, j)
    simpa [κ, Matrix.kronecker_apply] using hij
  refine (minpoly.unique ℝ (κ A) (minpoly.monic (Matrix.isIntegral A)) ?_ ?_).symm
  · rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero κ]
  · intro q hqm hq
    rw [Polynomial.aeval_algHom_apply] at hq
    exact minpoly.min ℝ A hqm (hκ_inj (hq.trans (map_zero κ).symm))

theorem natDegree_minpoly_ex2NetworkA {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ) :
    (minpoly ℝ (ex2NetworkA N α)).natDegree = 3 := by
  rw [ex2NetworkA, minpoly_one_kronecker hN, natDegree_minpoly_ex2A]

theorem ex2NetworkSigmaPk_subset_minPolyDegLe {N : ℕ} (hN : 0 < N) :
    ex2NetworkSigmaPk N ⊆ minPolyDegLe (Fin N × Fin 3) (Fin N × Fin 2) 3 := by
  rintro _ ⟨α, _, _, _, rfl⟩
  rw [mem_minPolyDegLe_iff, natDegree_minpoly_ex2NetworkA hN α]

lemma pow_one_kronecker {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A) ^ k =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pow_succ]

theorem annihilatingCoeffs_ex2A (α : Fin 3 → ℝ) :
    annihilatingCoeffs (ex2A α) 3 =
      ![-(1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0),
        3 + 2 * α 2 - (1 / 100) * α 1, -(3 + α 2), 1] := by
  have hdeg : (minpoly ℝ (ex2A α)).natDegree ≤ 3 := (natDegree_minpoly_ex2A α).le
  have hd3 : annihilatingCoeffs (ex2A α) 3 3 = 1 := annihilatingCoeffs_last hdeg
  have haev := annihilatingCoeffs_aeval hdeg
  have hchar := (ex2A α).aeval_self_charpoly
  rw [charpoly_ex2A] at hchar
  have hpol : Polynomial.aeval (ex2A α)
      (Polynomial.X ^ 3 - Polynomial.C (3 + α 2) * Polynomial.X ^ 2 +
        Polynomial.C (3 + 2 * α 2 - (1 / 100) * α 1) * Polynomial.X -
        Polynomial.C (1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0)) =
      ex2A α ^ 3 - (3 + α 2) • ex2A α ^ 2 +
        (3 + 2 * α 2 - (1 / 100) * α 1) • ex2A α -
        (1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, add_mul, sub_mul, smul_mul_assoc, one_mul]
    module
  rw [hpol] at hchar
  let c : Fin 4 → ℝ :=
    ![-(1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0),
      3 + 2 * α 2 - (1 / 100) * α 1, -(3 + α 2), 1]
  have hc0 : c 0 = -(1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0) := rfl
  have hc1 : c 1 = 3 + 2 * α 2 - (1 / 100) * α 1 := rfl
  have hc2 : c 2 = -(3 + α 2) := rfl
  have hc3 : c 3 = 1 := rfl
  have hsub : (∑ i : Fin 4, (annihilatingCoeffs (ex2A α) 3 i - c i) • ex2A α ^ (i : ℕ)) = 0 := by
    have hc_sum : (∑ i : Fin 4, c i • ex2A α ^ (i : ℕ)) = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl,
        pow_zero, pow_one, hc0, hc1, hc2, hc3]
      rw [← hchar]
      module
    simp_rw [sub_smul, Finset.sum_sub_distrib, haev, hc_sum, sub_self]
  let v₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hmv : (∑ i : Fin 4, (annihilatingCoeffs (ex2A α) 3 i - c i) • ex2A α ^ (i : ℕ)) *ᵥ v₀ =
      0 := by
    rw [hsub, Matrix.zero_mulVec]
  have h3_eq : annihilatingCoeffs (ex2A α) 3 3 - c 3 = 0 := by
    rw [hd3, hc3, sub_self]
  have h1v : ex2A α *ᵥ v₀ = ![0, 1 / 100, 1 + α 2] := by
    ext i; fin_cases i <;> simp [ex2A, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2v : (ex2A α ^ 2) *ᵥ v₀ =
      ![1 / 10000, (2 + α 2) / 100, α 1 / 100 + (1 + α 2) ^ 2] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, h1v]
    ext i; fin_cases i <;>
      simp [ex2A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [Matrix.sum_mulVec, Fin.sum_univ_four] at hmv
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl,
    pow_zero, pow_one, Matrix.one_mulVec, Matrix.smul_mulVec, h1v, h2v, h3_eq, zero_smul,
    Matrix.zero_mulVec, add_zero] at hmv
  have e0 : (annihilatingCoeffs (ex2A α) 3 2 - c 2) * (1 / 10000) = 0 := by
    simpa [v₀] using congr_fun hmv 0
  have e1 : (annihilatingCoeffs (ex2A α) 3 1 - c 1) * (1 / 100) +
      (annihilatingCoeffs (ex2A α) 3 2 - c 2) * ((2 + α 2) / 100) = 0 := by
    simpa [v₀] using congr_fun hmv 1
  have e2 : (annihilatingCoeffs (ex2A α) 3 0 - c 0) +
      (annihilatingCoeffs (ex2A α) 3 1 - c 1) * (1 + α 2) +
      (annihilatingCoeffs (ex2A α) 3 2 - c 2) * (α 1 / 100 + (1 + α 2) ^ 2) = 0 := by
    simpa [v₀] using congr_fun hmv 2
  have d2 : annihilatingCoeffs (ex2A α) 3 2 = c 2 := by linarith
  rw [d2, sub_self] at e1
  have d1 : annihilatingCoeffs (ex2A α) 3 1 = c 1 := by linarith
  rw [d1, d2, sub_self] at e2
  have d0 : annihilatingCoeffs (ex2A α) 3 0 = c 0 := by linarith
  have d3 : annihilatingCoeffs (ex2A α) 3 3 = c 3 := by rw [hd3, hc3]
  ext i; fin_cases i <;> simp [c, d0, d1, d2, d3]

theorem annihilatingCoeffs_ex2NetworkA {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ) :
    annihilatingCoeffs (ex2NetworkA N α) 3 = annihilatingCoeffs (ex2A α) 3 := by
  have hdeg : (minpoly ℝ (ex2NetworkA N α)).natDegree ≤ 3 :=
    (natDegree_minpoly_ex2NetworkA hN α).le
  have hd3 : annihilatingCoeffs (ex2NetworkA N α) 3 3 = 1 := annihilatingCoeffs_last hdeg
  have haev := annihilatingCoeffs_aeval hdeg
  let d := annihilatingCoeffs (ex2A α) 3
  have haev_single : (∑ i : Fin 4, d i • ex2NetworkA N α ^ (i : ℕ)) = 0 := by
    have hterm (i : Fin 4) : d i • ex2NetworkA N α ^ (i : ℕ) =
        (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (d i • ex2A α ^ (i : ℕ)) := by
      rw [ex2NetworkA, pow_one_kronecker, Matrix.kronecker_smul]
    rw [Fin.sum_univ_four, hterm 0, hterm 1, hterm 2, hterm 3,
      ← Matrix.kronecker_add, ← Matrix.kronecker_add, ← Matrix.kronecker_add]
    have h0 := annihilatingCoeffs_aeval (natDegree_minpoly_ex2A α).le
    rw [show annihilatingCoeffs (ex2A α) 3 = d from rfl, Fin.sum_univ_four] at h0
    rw [h0, Matrix.kronecker_zero]
  have hsub : (∑ i : Fin 4, (annihilatingCoeffs (ex2NetworkA N α) 3 i - d i) •
      ex2NetworkA N α ^ (i : ℕ)) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, haev, haev_single, sub_self]
  let u0 : Fin N := ⟨0, hN⟩
  let v₀ : Fin N × Fin 3 → ℝ := fun p ↦ if p.1 = u0 then ![0, 0, 1] p.2 else 0
  have hpow_mul : ∀ k : ℕ,
      (ex2NetworkA N α ^ k) *ᵥ v₀ =
        fun p ↦ if p.1 = u0 then ((ex2A α ^ k) *ᵥ ![0, 0, 1]) p.2 else 0 := by
    intro k
    rw [ex2NetworkA, pow_one_kronecker]
    have hmul := Matrix.kronecker_mulVec_mul (1 : Matrix (Fin N) (Fin N) ℝ) (ex2A α ^ k)
      (fun u ↦ if u = u0 then (1 : ℝ) else 0) ![0, 0, 1]
    have hv_eq : (fun p : Fin N × Fin 3 ↦ (if p.1 = u0 then (1 : ℝ) else 0) * ![0, 0, 1] p.2) =
        v₀ := by
      ext ⟨u, i⟩; by_cases hu : u = u0 <;> simp [v₀, hu]
    rw [hv_eq, Matrix.one_mulVec] at hmul
    rw [hmul]
    ext ⟨u, i⟩; by_cases hu : u = u0 <;> simp [hu]
  have hmv := congr_arg (fun M : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ↦ M *ᵥ v₀) hsub
  rw [Matrix.zero_mulVec, Matrix.sum_mulVec] at hmv
  have hd3_single : d 3 = 1 :=
    annihilatingCoeffs_last (natDegree_minpoly_ex2A α).le
  have h3_eq : annihilatingCoeffs (ex2NetworkA N α) 3 3 - d 3 = 0 := by
    rw [hd3, hd3_single, sub_self]
  have h1v : ex2A α *ᵥ ![0, 0, 1] = ![0, 1 / 100, 1 + α 2] := by
    ext i; fin_cases i <;> simp [ex2A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2v : (ex2A α ^ 2) *ᵥ ![0, 0, 1] =
      ![1 / 10000, (2 + α 2) / 100, α 1 / 100 + (1 + α 2) ^ 2] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, h1v]
    ext i; fin_cases i <;> simp [ex2A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [Fin.sum_univ_four] at hmv
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl,
    Matrix.smul_mulVec, h3_eq, zero_smul, Matrix.zero_mulVec, add_zero] at hmv
  simp_rw [hpow_mul] at hmv
  simp only [pow_zero, Matrix.one_mulVec, pow_one, h1v, h2v] at hmv
  have e0 : (annihilatingCoeffs (ex2NetworkA N α) 3 2 - d 2) * (1 / 10000) = 0 := by
    simpa using congr_fun hmv (u0, 0)
  have e1 : (annihilatingCoeffs (ex2NetworkA N α) 3 1 - d 1) * (1 / 100) +
      (annihilatingCoeffs (ex2NetworkA N α) 3 2 - d 2) * ((2 + α 2) / 100) = 0 := by
    simpa using congr_fun hmv (u0, 1)
  have e2 : (annihilatingCoeffs (ex2NetworkA N α) 3 0 - d 0) +
      (annihilatingCoeffs (ex2NetworkA N α) 3 1 - d 1) * (1 + α 2) +
      (annihilatingCoeffs (ex2NetworkA N α) 3 2 - d 2) * (α 1 / 100 + (1 + α 2) ^ 2) = 0 := by
    simpa using congr_fun hmv (u0, 2)
  have c2 : annihilatingCoeffs (ex2NetworkA N α) 3 2 = d 2 := by linarith
  rw [c2, sub_self] at e1
  have c1 : annihilatingCoeffs (ex2NetworkA N α) 3 1 = d 1 := by linarith
  rw [c1, c2, sub_self] at e2
  have c0 : annihilatingCoeffs (ex2NetworkA N α) 3 0 = d 0 := by linarith
  have c3 : annihilatingCoeffs (ex2NetworkA N α) 3 3 = d 3 := by rw [hd3, hd3_single]
  ext i; fin_cases i <;> simp [c0, c1, c2, c3, d]

end PolyAnalysis

/-! ### 3. Kronecker Singular Value Invariance and Network Matrix Reductions -/

section KroneckerSVD

/-- **Kronecker singular-value invariance**: for every `N > 0`, `M : Matrix p q ℝ`, and `k : ℕ`,
`σ_k(I_N ⊗ M) = σ_{⌊k / N⌋}(M)`. -/
theorem singularValue_one_kronecker {N : ℕ} (hN : 0 < N)
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) (k : ℕ) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M).singularValue k = M.singularValue (k / N) := by
  classical
  let Q := Fintype.card q
  by_cases hk : N * Q ≤ k
  · have hq_le : Q ≤ k / N := (Nat.le_div_iff_mul_le hN).mpr (by linarith)
    have hr1 : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M).rank ≤ k :=
      (Matrix.rank_le_card_width _).trans (by
        rw [Fintype.card_prod, Fintype.card_fin]; exact hk)
    have hr2 : M.rank ≤ k / N := (Matrix.rank_le_card_width M).trans hq_le
    rw [Matrix.singularValue_eq_zero_of_rank_le hr1, Matrix.singularValue_eq_zero_of_rank_le hr2]
  · push Not at hk
    have hNQ_pos : 0 < N * Q := lt_of_le_of_lt (Nat.zero_le k) hk
    have : Nonempty (Fin (N * Q)) := ⟨⟨0, hNQ_pos⟩⟩
    have hfinQ : Module.finrank ℝ (EuclideanSpace ℝ q) = Q := finrank_euclideanSpace
    have hfinNQ : Module.finrank ℝ (EuclideanSpace ℝ (Fin N × q)) = N * Q := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
    let b := M.toEuclideanLin.rightSingularBasis
    let bQ : OrthonormalBasis (Fin Q) ℝ (EuclideanSpace ℝ q) := b.reindex (finCongr hfinQ)
    let iqFun (r : Fin (N * Q)) : Fin Q := ⟨(r : ℕ) / N, Nat.div_lt_of_lt_mul r.isLt⟩
    let iuFun (r : Fin (N * Q)) : Fin N := ⟨(r : ℕ) % N, Nat.mod_lt _ hN⟩
    let v : Fin (N * Q) → EuclideanSpace ℝ (Fin N × q) := fun r ↦
      WithLp.toLp 2 fun x ↦ (if x.1 = iuFun r then (1 : ℝ) else 0) * (bQ (iqFun r)).ofLp x.2
    have hv_ortho : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro r₁ r₂
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
      have hfactor : (∑ u : Fin N, ∑ y : q,
          (v r₂).ofLp (u, y) * (v r₁).ofLp (u, y)) =
          (∑ u : Fin N, (if u = iuFun r₂ then (1 : ℝ) else 0) *
            (if u = iuFun r₁ then (1 : ℝ) else 0)) *
          (∑ y : q, (bQ (iqFun r₂)).ofLp y * (bQ (iqFun r₁)).ofLp y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [v]
        ring
      have hU : (∑ u : Fin N, (if u = iuFun r₂ then (1 : ℝ) else 0) *
          (if u = iuFun r₁ then (1 : ℝ) else 0)) = if iuFun r₁ = iuFun r₂ then 1 else 0 := by
        rw [Finset.sum_eq_single (iuFun r₁)]
        · by_cases h1 : iuFun r₁ = iuFun r₂
          · rw [← h1]; simp
          · simp [h1]
        · intro u _ hu; simp [hu]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hB : (∑ y : q, (bQ (iqFun r₂)).ofLp y * (bQ (iqFun r₁)).ofLp y) =
          if iqFun r₁ = iqFun r₂ then 1 else 0 := by
        have hor := (orthonormal_iff_ite.mp bQ.orthonormal) (iqFun r₁) (iqFun r₂)
        rw [PiLp.inner_apply] at hor
        simpa only [RCLike.inner_apply, conj_trivial] using hor
      change (∑ u : Fin N, ∑ y : q, (v r₂).ofLp (u, y) * (v r₁).ofLp (u, y)) = _
      rw [hfactor, hU, hB]
      by_cases h12 : r₁ = r₂
      · subst h12; simp
      · have hne : iuFun r₁ ≠ iuFun r₂ ∨ iqFun r₁ ≠ iqFun r₂ := by
          by_contra hboth
          push Not at hboth
          apply h12; apply Fin.ext
          have hmod := congrArg Fin.val hboth.1
          have hdiv := congrArg Fin.val hboth.2
          dsimp [iuFun, iqFun] at hmod hdiv
          rw [← Nat.div_add_mod (r₁ : ℕ) N, ← Nat.div_add_mod (r₂ : ℕ) N, hdiv, hmod]
        rcases hne with h | h
        · simp [h, h12]
        · simp [h, h12]
    let eBasis := (basisOfLinearIndependentOfCardEqFinrank hv_ortho.linearIndependent
      (by rw [Fintype.card_fin, hfinNQ])).toOrthonormalBasis
      (by
        simpa only [Orthonormal, coe_basisOfLinearIndependentOfCardEqFinrank] using hv_ortho)
    have heBasis_apply (r : Fin (N * Q)) : eBasis r = v r := by
      simp [eBasis, Module.Basis.coe_toOrthonormalBasis,
        coe_basisOfLinearIndependentOfCardEqFinrank]
    let T := ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M).toEuclideanLin
    let μ : Fin (N * Q) → ℝ := fun r ↦ M.singularValue ((r : ℕ) / N) ^ 2
    have hanti : Antitone μ := fun r₁ r₂ hle ↦ by
      have hdiv : (r₁ : ℕ) / N ≤ (r₂ : ℕ) / N := Nat.div_le_div_right hle
      exact M.toEuclideanLin.sq_singularValues_antitone hdiv
    have hadjM : ∀ i : Fin Q,
        (Mᵀ * M) *ᵥ (bQ i).ofLp = (M.singularValue i ^ 2) • (bQ i).ofLp := by
      intro i
      let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ q)) := (finCongr hfinQ).symm i
      have hright := M.toEuclideanLin.adjoint_comp_self_rightSingularBasis idx
      have hleft : (M.toEuclideanLin.adjoint ∘ₗ M.toEuclideanLin) (bQ i) =
          WithLp.toLp 2 ((Mᵀ * M) *ᵥ (bQ i).ofLp) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.toLpLin_mul_same]
        rfl
      have hs : M.toEuclideanLin.singularValues idx = M.singularValue i := by
        rw [Matrix.singularValue_def]
        rfl
      have hbidx : b idx = bQ i := by
        simp [bQ, idx, OrthonormalBasis.reindex_apply]
      rw [hbidx] at hright
      have hright' : WithLp.toLp 2 ((Mᵀ * M) *ᵥ (bQ i).ofLp) =
          (M.singularValue i ^ 2) • bQ i := by
        rw [← hleft, hright, hs]; rfl
      exact congrArg WithLp.ofLp hright'
    have heig : ∀ r : Fin (N * Q),
        (LinearMap.adjoint T ∘ₗ T) (eBasis r) = (μ r : ℝ) • eBasis r := by
      intro r
      rw [heBasis_apply r]
      have hleft : (LinearMap.adjoint T ∘ₗ T) (v r) =
          WithLp.toLp 2 (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (Mᵀ * M)) *ᵥ (v r).ofLp) := by
        have hcomp : LinearMap.adjoint T ∘ₗ T =
            ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (Mᵀ * M)).toEuclideanLin := by
          dsimp only [T]
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.toLpLin_mul_same,
            Matrix.transpose_kronecker, Matrix.transpose_one,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        rw [hcomp]
        rfl
      have hkron := Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul
        (A := (1 : Matrix (Fin N) (Fin N) ℝ)) (B := Mᵀ * M)
        (u := fun u ↦ if u = iuFun r then (1 : ℝ) else 0) (v := (bQ (iqFun r)).ofLp)
        (a := 1) (b := M.singularValue (iqFun r) ^ 2)
        (by rw [Matrix.one_mulVec, one_smul]) (hadjM (iqFun r))
      have hv_ofLp : (fun x : Fin N × q ↦
          (if x.1 = iuFun r then (1 : ℝ) else 0) * (bQ (iqFun r)).ofLp x.2) = (v r).ofLp := rfl
      rw [hv_ofLp, one_mul] at hkron
      rw [hleft, hkron]
      ext x
      simp [μ, iqFun]
    have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis eBasis hanti heig ⟨k, hk⟩
    have hlhs : T.singularValues k = ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M).singularValue k :=
      rfl
    rw [hlhs] at hsq
    exact (sq_eq_sq₀ (Matrix.singularValue_nonneg _ _) (Matrix.singularValue_nonneg _ _)).mp hsq

theorem spectralNorm_one_kronecker {N : ℕ} (hN : 0 < N)
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) :
    Matrix.spectralNorm ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M) = Matrix.spectralNorm M := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.singularValue_zero_eq_spectralNorm,
    singularValue_one_kronecker hN, Nat.zero_div]

private def kronSumEquiv (N : ℕ) (p q : Type*) : (Fin N × p) ⊕ (Fin N × q) ≃ Fin N × (p ⊕ q) where
  toFun
    | Sum.inl (u, i) => (u, Sum.inl i)
    | Sum.inr (u, j) => (u, Sum.inr j)
  invFun
    | (u, Sum.inl i) => Sum.inl (u, i)
    | (u, Sum.inr j) => Sum.inr (u, j)
  left_inv x := by rcases x with ⟨u, i⟩ | ⟨u, j⟩ <;> rfl
  right_inv y := by rcases y with ⟨u, i | j⟩ <;> rfl

private def kronProdEquiv (N k : ℕ) (q : Type*) : Fin k × (Fin N × q) ≃ Fin N × (Fin k × q) where
  toFun c := (c.2.1, (c.1, c.2.2))
  invFun c := (c.2.1, (c.1, c.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private lemma MAB_one_kronecker {N : ℕ} {n m : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) :
    MAB ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A) ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ B) k =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ MAB A B k).submatrix
        (kronSumEquiv N n m) (kronProdEquiv N (k + 1) m) := by
  ext (⟨u, i⟩ | ⟨u, b⟩) ⟨j, ⟨v, a⟩⟩
  · simp only [MAB_inl, Matrix.submatrix_apply, kronSumEquiv, kronProdEquiv, Equiv.coe_fn_mk,
      Matrix.kronecker_apply]
    split_ifs with hj
    · rw [pow_one_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.kronecker_apply]
    · simp
  · simp only [MAB_inr, Matrix.submatrix_apply, kronSumEquiv, kronProdEquiv, Equiv.coe_fn_mk,
      Matrix.kronecker_apply]
    split_ifs with hj
    · by_cases huv : u = v <;> by_cases hba : b = a <;> simp [Matrix.one_apply, huv, hba]
    · simp

/-- Exact singular-value reduction for `MAB` on a homogeneous `N`-subsystem network (repaired
with `B(β)` correcting the `B(α)` typo in `examples.tex:258`). -/
theorem singularValue_MAB_ex2Network {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ) (β : Fin 2 → ℝ)
    (k i : ℕ) :
    (MAB (ex2NetworkA N α) (ex2NetworkB N β) k).singularValue i =
      (MAB (ex2A α) (ex2B β) k).singularValue (i / N) := by
  rw [ex2NetworkA, ex2NetworkB, MAB_one_kronecker, Matrix.singularValue_def,
    Matrix.singularValues_toEuclideanLin_submatrix_equiv, ← Matrix.singularValue_def,
    singularValue_one_kronecker hN]

/-- Exact singular-value reduction for `MA` on a homogeneous `N`-subsystem network
(`examples.tex:258` generalized to arbitrary `N ≥ 1` and index `i`). -/
theorem singularValue_MA_ex2NetworkA {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ) (k i : ℕ) :
    (MA (ex2NetworkA N α) k).singularValue i = (MA (ex2A α) k).singularValue (i / N) := by
  rw [MA_def, MA_def, ex2NetworkA, show (1 : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ) =
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) from
      Matrix.one_kronecker_one.symm,
    MAB_one_kronecker, Matrix.singularValue_def,
    Matrix.singularValues_toEuclideanLin_submatrix_equiv, ← Matrix.singularValue_def,
    singularValue_one_kronecker hN]

theorem spectralNorm_MA_ex2NetworkA {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ) (k : ℕ) :
    Matrix.spectralNorm (MA (ex2NetworkA N α) k) = Matrix.spectralNorm (MA (ex2A α) k) := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.singularValue_zero_eq_spectralNorm,
    singularValue_MA_ex2NetworkA hN, Nat.zero_div]

theorem singularValue_MA_ex2NetworkA_one (α : Fin 3 → ℝ) (k i : ℕ) :
    (MA (ex2NetworkA 1 α) k).singularValue i = (MA (ex2A α) k).singularValue i := by
  rw [singularValue_MA_ex2NetworkA Nat.one_pos, Nat.div_one]

theorem singularValue_MAB_ex2Network_one (α : Fin 3 → ℝ) (β : Fin 2 → ℝ) (k i : ℕ) :
    (MAB (ex2NetworkA 1 α) (ex2NetworkB 1 β) k).singularValue i =
      (MAB (ex2A α) (ex2B β) k).singularValue i := by
  rw [singularValue_MAB_ex2Network Nat.one_pos, Nat.div_one]

private lemma DA_ex2NetworkA_eq {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ) :
    DA (ex2NetworkA N α) (Fin N × Fin 2) 3 =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ DA (ex2A α) (Fin 2) 3).submatrix
        (kronProdEquiv N 4 (Fin 2)) (kronProdEquiv N 4 (Fin 2)) := by
  rw [DA_def, DA_def, annihilatingCoeffs_ex2NetworkA hN]
  ext ⟨i, ⟨u, a⟩⟩ ⟨j, ⟨v, b⟩⟩
  simp only [DAOf_apply, Matrix.submatrix_apply, kronProdEquiv, Equiv.coe_fn_mk,
    Matrix.kronecker_apply, Matrix.one_apply]
  by_cases huv : u = v <;> by_cases hab : a = b <;> simp [huv, hab]

theorem singularValue_DA_ex2NetworkA {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ) (i : ℕ) :
    (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue i =
      (DA (ex2A α) (Fin 2) 3).singularValue (i / N) := by
  rw [DA_ex2NetworkA_eq hN, Matrix.singularValue_def,
    Matrix.singularValues_toEuclideanLin_submatrix_equiv, ← Matrix.singularValue_def,
    singularValue_one_kronecker hN]

theorem singularValue_DA_ex2NetworkA_last {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ) :
    (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) =
      (DA (ex2A α) (Fin 2) 3).singularValue 7 := by
  rw [singularValue_DA_ex2NetworkA hN]
  have hdiv : (8 * N - 1) / N = 7 := by
    have h7 : 7 * N + (N - 1) = 8 * N - 1 := by omega
    rw [← h7, Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hdiv]

theorem singularValue_mul_MAB_DA_ex2Network {N : ℕ} (hN : 0 < N) (α : Fin 3 → ℝ)
    (β : Fin 2 → ℝ) (i : ℕ) :
    (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3 *
        DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue i =
      (MAB (ex2A α) (ex2B β) 3 * DA (ex2A α) (Fin 2) 3).singularValue (i / N) := by
  have hfac : MAB (ex2NetworkA N α) (ex2NetworkB N β) 3 *
        DA (ex2NetworkA N α) (Fin N × Fin 2) 3 =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ
          (MAB (ex2A α) (ex2B β) 3 * DA (ex2A α) (Fin 2) 3)).submatrix
        (kronSumEquiv N (Fin 3) (Fin 2)) (kronProdEquiv N 4 (Fin 2)) := by
    have hMAB : MAB (ex2NetworkA N α) (ex2NetworkB N β) 3 =
        ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ MAB (ex2A α) (ex2B β) 3).submatrix
          (kronSumEquiv N (Fin 3) (Fin 2)) (kronProdEquiv N 4 (Fin 2)) := by
      simpa [ex2NetworkA, ex2NetworkB] using
        MAB_one_kronecker (N := N) (ex2A α) (ex2B β) 3
    rw [hMAB, DA_ex2NetworkA_eq hN]
    ext r c
    rw [Matrix.mul_apply, Matrix.submatrix_apply]
    trans ∑ x : Fin N × (Fin 4 × Fin 2),
        ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ MAB (ex2A α) (ex2B β) 3)
          (kronSumEquiv N (Fin 3) (Fin 2) r) x *
        ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ DA (ex2A α) (Fin 2) 3) x
          (kronProdEquiv N 4 (Fin 2) c)
    · exact Fintype.sum_equiv (kronProdEquiv N 4 (Fin 2)) _ _ fun _ ↦ rfl
    · rw [← Matrix.mul_apply, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hfac, Matrix.singularValue_def, Matrix.singularValues_toEuclideanLin_submatrix_equiv,
    ← Matrix.singularValue_def, singularValue_one_kronecker hN]

end KroneckerSVD

end Papers.arxiv_2607_00844
