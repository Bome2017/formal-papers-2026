module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianMatrixSVD
public import Papers.arxiv_2609_28198.Defs

import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import PaperLib.Probability.RandomMatrix.WishartJointChart
import PaperLib.Probability.RandomMatrix.WishartSecondEigenvalue
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Nonsingular

/-!
# Square Gaussian Hard-Edge Estimates

Complete formalization of Appendix A (Lemma `lem:square-hard-edge-package` and Corollary
`cor:uniform-square-hard-edge-scaling`) together with the two-sided square least-singular-value
estimate (`eq:square-tail`) and the Gamma-ratio asymptotics (`eq:gamma-s-asymptotic`,
`eq:gamma-limit`) from Christian E. Häggblom, "Gaussian Critical-Threshold Instability in Real
Phase Retrieval" (`arXiv:2609.28198`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Gamma-ratio bounds and limit: `gammaCoeff_le_sqrt`, `sqrt_div_le_gammaCoeff`,
  `abs_gammaCoeff_div_sqrt_sub_one_le`, `tendsto_gammaCoeff_div_sqrt`.
* Square Gaussian hard-edge package: `square_hard_edge_haar_svd`, `square_hard_edge_upper`,
  `square_hard_edge_expansion`, `square_second_singular_value_r4`,
  `square_second_singular_value_r3`.
* Uniform square hard-edge scaling and two-sided tail: `singleMinorProb_le`,
  `uniform_square_hard_edge_scaling`, `triangular_square_hard_edge`, `square_tail_two_sided`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix Real Topology

namespace Papers.arxiv_2609_28198

private abbrev SqMat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (SqMat k)

/-! ### 1. Gamma-Ratio Bounds and Limit -/

section GammaRatioBounds

private lemma gamma_add_half_sq_le {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ^ 2 ≤ x * Real.Gamma x ^ 2 := by
  have hx1 : 0 < x + 1 := by linarith
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx hx1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 : ℝ) / 2 * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring] at hconv
  have hGx := Real.Gamma_pos_of_pos hx
  have hGx1 := Real.Gamma_pos_of_pos hx1
  have hsq := pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by linarith)).le hconv 2
  have hrhs : (Real.Gamma x ^ ((1 : ℝ) / 2) * Real.Gamma (x + 1) ^ ((1 : ℝ) / 2)) ^ 2 =
      Real.Gamma x * Real.Gamma (x + 1) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hGx.le,
      ← Real.rpow_mul hGx1.le]
    norm_num
  rw [hrhs, Real.Gamma_add_one hx.ne'] at hsq
  linarith

/-- Sharp upper bound `γ_s ≤ √s` for all `s : ℕ`. -/
theorem gammaCoeff_le_sqrt (s : ℕ) : gammaCoeff s ≤ Real.sqrt (s : ℝ) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [gammaCoeff_def]
  · have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hx : (0 : ℝ) < (s : ℝ) / 2 := by positivity
    have hlog := gamma_add_half_sq_le hx
    rw [show (s : ℝ) / 2 + 1 / 2 = ((s : ℝ) + 1) / 2 by ring] at hlog
    have hstep : Real.Gamma (((s : ℝ) + 2) / 2) = ((s : ℝ) / 2) * Real.Gamma ((s : ℝ) / 2) := by
      rw [show ((s : ℝ) + 2) / 2 = (s : ℝ) / 2 + 1 by ring, Real.Gamma_add_one hx.ne']
    have hG2 : 0 < Real.Gamma (((s : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hsR.le, gammaCoeff_def, mul_pow, div_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_mul_div_comm, div_le_iff₀ (by positivity)]
    have hmul : ((s : ℝ) / 2) * Real.Gamma (((s : ℝ) + 1) / 2) ^ 2 ≤
        Real.Gamma (((s : ℝ) + 2) / 2) ^ 2 := by
      rw [hstep, mul_pow]; nlinarith [hlog]
    nlinarith

/-- Sharp lower bound `s / √(s + 1) ≤ γ_s` for all `1 ≤ s`. -/
theorem sqrt_div_le_gammaCoeff {s : ℕ} (hs : 1 ≤ s) :
    (s : ℝ) / Real.sqrt ((s : ℝ) + 1) ≤ gammaCoeff s := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := gamma_add_half_sq_le (by positivity : (0 : ℝ) < ((s : ℝ) + 1) / 2)
  rw [show ((s : ℝ) + 1) / 2 + 1 / 2 = ((s : ℝ) + 2) / 2 by ring] at hlog
  have hG2 : 0 < Real.Gamma (((s : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  refine le_of_sq_le_sq ?_ (gammaCoeff_nonneg s)
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1), gammaCoeff_def, mul_pow,
    div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hlog]

/-- Quantitative Gamma-ratio asymptotic `|γ_s / √s - 1| ≤ 1 / s` for all `1 ≤ s`. -/
theorem abs_gammaCoeff_div_sqrt_sub_one_le {s : ℕ} (hs : 1 ≤ s) :
    |gammaCoeff s / Real.sqrt (s : ℝ) - 1| ≤ 1 / (s : ℝ) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsR : (0 : ℝ) < (s : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hsR
  have hupper : gammaCoeff s / Real.sqrt (s : ℝ) ≤ 1 :=
    (div_le_one hsq_pos).mpr (gammaCoeff_le_sqrt s)
  have hlower : Real.sqrt (s : ℝ) / Real.sqrt ((s : ℝ) + 1) ≤
      gammaCoeff s / Real.sqrt (s : ℝ) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (sqrt_div_le_gammaCoeff hs) hsq_pos.le)
    rw [div_div, mul_comm (Real.sqrt ((s : ℝ) + 1)), ← div_div, Real.div_sqrt]
  have hstep : 1 - 1 / (s : ℝ) ≤ Real.sqrt (s : ℝ) / Real.sqrt ((s : ℝ) + 1) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, Real.sq_sqrt hsR.le, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (s : ℝ) + 1),
      le_div_iff₀ (by linarith),
      show (1 - 1 / (s : ℝ)) ^ 2 * ((s : ℝ) + 1) =
        ((s : ℝ) - 1) ^ 2 * ((s : ℝ) + 1) / (s : ℝ) ^ 2 by field_simp [hsR.ne'],
      div_le_iff₀ (sq_pos_of_pos hsR)]
    nlinarith
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Limit `γ_s / √s → 1` as `s → ∞`. -/
theorem tendsto_gammaCoeff_div_sqrt :
    Filter.Tendsto (fun s : ℕ ↦ gammaCoeff s / Real.sqrt (s : ℝ)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 1, fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_right N 1) hs
  have hsN : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hs
  have h1 : 1 / (s : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hlt : 1 / ε < (s : ℝ) := lt_of_lt_of_le hN hsN
    rw [div_lt_iff₀ hε] at hlt
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_gammaCoeff_div_sqrt_sub_one_le hs1) h1

end GammaRatioBounds

/-! ### 2. Haar-Orthogonal SVD Structure (Part (a)) -/

section HaarSVD

/-- **Square Gaussian hard-edge package, Part (a).** For `s + 1 ≥ 1`, an `(s + 1) × (s + 1)`
standard Gaussian matrix admits a singular-value decomposition `U * diagonal σ * Vᵀ` where
`U, V` are Haar orthogonal and independent of `σ`, and the left singular direction corresponding
to the least singular value `ρ_1` has law `haarSphereMeasure (s + 1)` and is independent of all
singular values. -/
theorem square_hard_edge_haar_svd (s : ℕ) :
    let P := (haarOrthogonalMeasure (s + 1)).prod
      ((haarOrthogonalMeasure (s + 1)).prod
        (TauCeti.Probability.stdGaussianMatrix (s + 1) (s + 1)))
    let U : Matrix.orthogonalGroup (Fin (s + 1)) ℝ × Matrix.orthogonalGroup (Fin (s + 1)) ℝ ×
        Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ → Matrix.orthogonalGroup (Fin (s + 1)) ℝ :=
      fun ω ↦ ω.1 * svdLeft ω.2.2
    let V : Matrix.orthogonalGroup (Fin (s + 1)) ℝ × Matrix.orthogonalGroup (Fin (s + 1)) ℝ ×
        Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ → Matrix.orthogonalGroup (Fin (s + 1)) ℝ :=
      fun ω ↦ ω.2.1 * svdRight ω.2.2
    let σ : Matrix.orthogonalGroup (Fin (s + 1)) ℝ × Matrix.orthogonalGroup (Fin (s + 1)) ℝ ×
        Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ → (Fin (s + 1) → ℝ) :=
      fun ω ↦ decreasingSingularValues ω.2.2
    HasLaw (fun ω ↦ (U ω : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) * Matrix.diagonal (σ ω) *
        (V ω : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)ᵀ)
      (TauCeti.Probability.stdGaussianMatrix (s + 1) (s + 1)) P ∧
    HasLaw U (haarOrthogonalMeasure (s + 1)) P ∧
    HasLaw V (haarOrthogonalMeasure (s + 1)) P ∧
    HasLaw σ
      ((TauCeti.Probability.stdGaussianMatrix (s + 1) (s + 1)).map decreasingSingularValues) P ∧
    IndepFun (fun ω ↦ (U ω, V ω)) σ P ∧
    IndepFun U V P ∧
    HasLaw (fun ω ↦ (U ω : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) *ᵥ
        Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1)
      (haarSphereMeasure (s + 1)) P ∧
    IndepFun (fun ω ↦ (U ω : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) *ᵥ
        Pi.single (M := fun _ ↦ ℝ) (Fin.last s) 1) σ P := by
  intro P U V σ
  obtain ⟨hrec, hU, hV, hσ, hUVσ, hUV, _, _⟩ := exists_haar_svd_stdGaussianMatrix (s + 1)
  obtain ⟨hcol_law, _, hcol_indep, _⟩ := hasLaw_svd_col_and_indep_singularValues s
  rw [← haarSphereMeasure_eq_map (s + 1)] at hcol_law
  exact ⟨hrec, hU, hV, hσ, hUVσ, hUV, hcol_law, hcol_indep⟩

end HaarSVD

/-! ### 3. Least Singular Value Upper Bound and Uniform Hard-Edge Expansion (Part (b)) -/

section LeastSingularValueExpansion

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy0 : ∀ i ∈ s, 0 ≤ y i) (hy1 : ∀ i ∈ s, y i ≤ 1) :
    1 - ∏ i ∈ s, (1 - y i) ≤ ∑ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hy0 a (Finset.mem_insert_self a s)
    have ha1 := hy1 a (Finset.mem_insert_self a s)
    have hsum0 : 0 ≤ ∑ i ∈ s, y i :=
      Finset.sum_nonneg fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hy1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : 0 ≤ (1 - y a) * (∑ i ∈ s, y i - (1 - ∏ i ∈ s, (1 - y i))) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ y a * ∑ i ∈ s, y i := mul_nonneg ha0 hsum0
    linarith

private lemma trace_inv_eq_sum_inv_eigenvalues {k : ℕ} {B : SymMat k}
    (hB : (B : SqMat k).PosDef) :
    (B : SqMat k)⁻¹.trace = ∑ i : Fin k, ((selfAdjoint.isHermitian_coe B).eigenvalues i)⁻¹ := by
  let hH := selfAdjoint.isHermitian_coe B
  let U : SqMat k := (hH.eigenvectorUnitary : SqMat k)
  let β : Fin k → ℝ := hH.eigenvalues
  have hU_mem := Unitary.mem_iff.mp hH.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using hU_mem.2
  have hUU' : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using hU_mem.1
  have hspec : (B : SqMat k) = U * Matrix.diagonal β * Uᴴ := by
    simpa [U, β, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hmul : (B : SqMat k) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ) = 1 := by
    calc (B : SqMat k) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ)
        = U * Matrix.diagonal β * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal β * Matrix.diagonal (fun i ↦ (β i)⁻¹)) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              exact mul_inv_cancel₀ (by simpa [β] using (hB.eigenvalues_pos i).ne')
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  rw [Matrix.inv_eq_right_inv hmul, Matrix.trace_mul_cycle, hUU', Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma det_sub_smul_div_det_bounds {k : ℕ} {B : SymMat k} {lam : ℝ}
    (hlam : 0 < lam) (hBlam : ((B : SqMat k) - lam • 1).PosDef) :
    0 ≤ ((B : SqMat k) - lam • 1).det / (B : SqMat k).det ∧
    ((B : SqMat k) - lam • 1).det / (B : SqMat k).det ≤ 1 ∧
    1 - ((B : SqMat k) - lam • 1).det / (B : SqMat k).det ≤ lam * (B : SqMat k)⁻¹.trace := by
  let hH := selfAdjoint.isHermitian_coe B
  let U : SqMat k := (hH.eigenvectorUnitary : SqMat k)
  let β : Fin k → ℝ := hH.eigenvalues
  have hU_mem := Unitary.mem_iff.mp hH.eigenvectorUnitary.2
  have hUU' : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using hU_mem.1
  have hdetU : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hUU', Matrix.det_one]
  have hspec : (B : SqMat k) = U * Matrix.diagonal β * Uᴴ := by
    simpa [U, β, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hdiag : Uᴴ * ((B : SqMat k) - lam • 1) * U = Matrix.diagonal (fun i ↦ β i - lam) := by
    have h1 : Uᴴ * (B : SqMat k) * U = Matrix.diagonal β := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdet_sub : ((B : SqMat k) - lam • 1).det = ∏ i : Fin k, (β i - lam) := by
    have h := congrArg Matrix.det hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
    linear_combination h - ((B : SqMat k) - lam • 1).det * hdetU
  have heig : ∀ i : Fin k, lam < β i := fun i ↦ by
    let v : Fin k → ℝ := ⇑(hH.eigenvectorBasis i)
    have hv1 : dotProduct v v = 1 := by
      rw [show dotProduct v v = ∑ j, (hH.eigenvectorBasis i j) ^ 2 by simp [v, dotProduct, sq],
        ← EuclideanSpace.real_norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hpos : 0 < dotProduct v (((B : SqMat k) - lam • 1) *ᵥ v) := by
      simpa [star_trivial] using hBlam.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hv1)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      smul_eq_mul, show (B : SqMat k) *ᵥ v = β i • v from hH.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hpos
    linarith
  have hBpos : (B : SqMat k).PosDef :=
    hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [heig i]
  have hprod : ((B : SqMat k) - lam • 1).det / (B : SqMat k).det =
      ∏ i : Fin k, (1 - lam / β i) := by
    rw [hdet_sub, hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hβi : β i ≠ 0 := (hlam.trans (heig i)).ne'
    change (β i - lam) / β i = 1 - lam / β i
    field_simp [hβi]
  rw [hprod]
  have hy0 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ lam / β i := fun i _ ↦
    div_nonneg hlam.le (hlam.trans (heig i)).le
  have hy1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), lam / β i ≤ 1 := fun i _ ↦
    (div_le_one (hlam.trans (heig i))).mpr (heig i).le
  refine ⟨Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hy1 i hi),
    Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (hy1 i hi)) (fun i hi ↦ by linarith [hy0 i hi]),
    (one_sub_prod_le_sum Finset.univ hy0 hy1).trans_eq ?_⟩
  rw [trace_inv_eq_sum_inv_eigenvalues hBpos, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma isHermitian_sub_smul_one {k : ℕ} (B : SymMat k) (lam : ℝ) :
    ((B : SqMat k) - lam • 1).IsHermitian :=
  (selfAdjoint.isHermitian_coe B).sub (by simp [Matrix.IsHermitian])

private lemma posDef_sub_smul_iff_lt_minEigenvalue {k : ℕ} {B : SymMat (k + 1)} {lam : ℝ} :
    ((B : SqMat (k + 1)) - lam • 1).PosDef ↔ lam < wishartMinEigenvalue B := by
  constructor
  · intro hBlam
    obtain ⟨v, hv1, hBv⟩ := exists_unit_eigenvector_wishartMinEigenvalue B
    have hpos : 0 < dotProduct v (((B : SqMat (k + 1)) - lam • 1) *ᵥ v) := by
      simpa [star_trivial] using hBlam.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hv1)
    rw [Matrix.sub_mulVec, dotProduct_sub, hBv, dotProduct_smul, smul_eq_mul, hv1, mul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos
    linarith
  · intro hlt
    have hHerm := isHermitian_sub_smul_one B lam
    refine hHerm.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
    let v : Fin (k + 1) → ℝ := ⇑(hHerm.eigenvectorBasis i)
    have hv1 : dotProduct v v = 1 := by
      rw [show dotProduct v v = ∑ j, (hHerm.eigenvectorBasis i j) ^ 2 by simp [v, dotProduct, sq],
        ← EuclideanSpace.real_norm_sq_eq, hHerm.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hAv : dotProduct v (((B : SqMat (k + 1)) - lam • 1) *ᵥ v) = hHerm.eigenvalues i := by
      rw [show ((B : SqMat (k + 1)) - lam • 1) *ᵥ v = hHerm.eigenvalues i • v from
        hHerm.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hmin := wishartMinEigenvalue_mul_dotProduct_le B v
    rw [hv1, mul_one] at hmin
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, hv1, mul_one] at hAv
    linarith

private lemma posDef_iff_pos_minEigenvalue {k : ℕ} {B : SymMat (k + 1)} :
    (B : SqMat (k + 1)).PosDef ↔ 0 < wishartMinEigenvalue B := by
  simpa using posDef_sub_smul_iff_lt_minEigenvalue (B := B) (lam := 0)

private lemma prefactor_eq_gammaCoeff_div_two (m : ℕ) :
    2 ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.Gamma ((((m : ℝ) + 1 + (0 : ℕ)) + 1) / 2) /
      (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((0 : ℕ) : ℝ) + 1)) =
      gammaCoeff (m + 1) / 2 := by
  set s : ℝ := ((m + 1 : ℕ) : ℝ)
  have hs : 0 < s := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hs2 : 0 < s / 2 := by positivity
  have h2pow : (2 : ℝ) ^ (((0 : ℝ) - 1) / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show ((0 : ℝ) - 1) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg two_pos.le,
      ← Real.sqrt_eq_rpow]
  have hGs : Real.Gamma ((s + 2) / 2) = (s / 2) * Real.Gamma (s / 2) := by
    rw [show (s + 2) / 2 = s / 2 + 1 by ring, Real.Gamma_add_one hs2.ne']
  have hG1 : Real.Gamma (((0 : ℕ) : ℝ) + 1) = 1 := by simp [Real.Gamma_one]
  rw [gammaCoeff_def, show ((m : ℝ) + 1 + (0 : ℕ)) = s by simp [s],
    show (m : ℝ) + 1 = s by simp [s], hG1, mul_one, Nat.cast_zero, h2pow, hGs]
  have hG_ne : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs2).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hG_ne, hsq2, hs.ne']
  rfl

private lemma lintegral_rpow_Ioc {r p : ℝ} (hr : 0 ≤ r) (hp : -1 < p) :
    ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ p) =
      ENNReal.ofReal ((r ^ 2) ^ (p + 1) / (p + 1)) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · have hint := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r ^ 2) hp
    have hnn : ∀ᵐ lam ∂volume.restrict (Set.Ioc (0 : ℝ) (r ^ 2)), 0 ≤ lam ^ p := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
      exact Real.rpow_nonneg hlam.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
      ← intervalIntegral.integral_of_le (sq_nonneg r), integral_rpow (Or.inl hp),
      Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_rpow_neg_half_Ioc {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) =
      ENNReal.ofReal (2 * r) := by
  rw [lintegral_rpow_Ioc hr (by norm_num), show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]; congr 1; ring

private lemma lintegral_rpow_half_Ioc {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ ((1 : ℝ) / 2)) =
      ENNReal.ofReal ((2 / 3 : ℝ) * r ^ 3) := by
  rw [lintegral_rpow_Ioc hr (by norm_num), show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num]
  congr 1
  rcases hr.eq_or_lt with rfl | hrpos
  · norm_num
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (sq_pos_of_pos hrpos),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]; ring

private lemma measure_sigmaMin_le_eq_householder (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1) {G | sigmaMin G ≤ r} =
      ENNReal.ofReal (gammaCoeff (m + 1) / 2) *
        ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) *
            (ENNReal.ofReal (Real.exp (-lam / 2)) *
              ∫⁻ B in {B : SymMat m | ((B : SqMat m) - lam • 1).PosDef},
                ENNReal.ofReal (((B : SqMat m) - lam • 1).det / (B : SqMat m).det)
                ∂(nonsingularWishartMeasure ((m : ℝ) + 2) (1 : SqMat m))) := by
  have hset : {G : SqMat (m + 1) | sigmaMin G ≤ r} =
      gaussianGram ⁻¹' {W : SymMat (m + 1) | wishartMinEigenvalue W ≤ r ^ 2} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hsq : sigmaMin G ^ 2 = wishartMinEigenvalue (gaussianGram G) := by
      rw [sigmaMin_eq_singularValue (Nat.succ_pos m)]
      simpa using singularValue_last_sq_eq_wishartMinEigenvalue G
    rw [← hsq]
    exact ⟨fun h ↦ pow_le_pow_left₀ (sigmaMin_nonneg G) h 2, fun h ↦ le_of_sq_le_sq h hr⟩
  have hmeas_set : MeasurableSet {W : SymMat (m + 1) | wishartMinEigenvalue W ≤ r ^ 2} :=
    measurableSet_le (measurable_wishartMinEigenvalue (m + 1)) measurable_const
  have hpush : TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1) {G | sigmaMin G ≤ r} =
      nonsingularWishartMeasure ((m : ℝ) + 1 + (0 : ℕ)) (1 : SqMat (m + 1))
        {W | wishartMinEigenvalue W ≤ r ^ 2} := by
    rw [hset, ← Measure.map_apply (measurable_gaussianGram (m + 1) (m + 1)) hmeas_set,
      map_gaussianGram_stdGaussianMatrix_eq_nonsingular (le_refl (m + 1)),
      show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 + (0 : ℕ) by push_cast; ring]
  rw [hpush]
  let g : ℝ → ℝ≥0∞ := (Set.Iic (r ^ 2)).indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator measurableSet_Iic
  have hind : nonsingularWishartMeasure ((m : ℝ) + 1 + (0 : ℕ)) (1 : SqMat (m + 1))
      {W | wishartMinEigenvalue W ≤ r ^ 2} =
      ∫⁻ W : SymMat (m + 1), g (wishartMinEigenvalue W)
        ∂(nonsingularWishartMeasure ((m : ℝ) + 1 + (0 : ℕ)) (1 : SqMat (m + 1))) := by
    rw [← lintegral_indicator_one hmeas_set]
    exact lintegral_congr fun W ↦ by by_cases hW : wishartMinEigenvalue W ≤ r ^ 2 <;> simp [g, hW]
  rw [hind, lintegral_minEigenvalue_nonsingularWishartMeasure_eq (m := m) (p := 0) hg,
    prefactor_eq_gammaCoeff_div_two m]
  congr 1
  rw [show ((m : ℝ) + 1 + (0 : ℕ)) + 1 = (m : ℝ) + 2 by ring,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun lam ↦ ?_
  by_cases h0 : 0 < lam
  · by_cases hr2 : lam ≤ r ^ 2
    · simp only [Set.indicator_of_mem (show lam ∈ Set.Ioi (0 : ℝ) from h0),
        Set.indicator_of_mem (show lam ∈ Set.Ioc (0 : ℝ) (r ^ 2) from ⟨h0, hr2⟩),
        g, Set.indicator_of_mem (show lam ∈ Set.Iic (r ^ 2) from hr2), one_mul]
      rw [show (((0 : ℕ) : ℝ) - 1) / 2 = -(1 : ℝ) / 2 by norm_num,
        ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _), mul_assoc]
    · simp [Set.indicator_of_mem (show lam ∈ Set.Ioi (0 : ℝ) from h0),
        Set.indicator_of_notMem (show lam ∉ Set.Ioc (0 : ℝ) (r ^ 2) from fun h ↦ hr2 h.2),
        g, Set.indicator_of_notMem (show lam ∉ Set.Iic (r ^ 2) from hr2)]
  · simp [Set.indicator_of_notMem (show lam ∉ Set.Ioi (0 : ℝ) from h0),
      Set.indicator_of_notMem (show lam ∉ Set.Ioc (0 : ℝ) (r ^ 2) from fun h ↦ h0 h.1)]

/-- **Global least-singular-value upper bound.** For all `1 ≤ s` and `0 ≤ r`,
`P(σ_min(G_s) ≤ r) ≤ γ_s * r`. -/
theorem square_hard_edge_upper {s : ℕ} (hs : 1 ≤ s) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.stdGaussianMatrix s s).real {G | sigmaMin G ≤ r} ≤
      gammaCoeff s * r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  let ν := nonsingularWishartMeasure ((m : ℝ) + 2) (1 : SqMat m)
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by linarith)
  have hbound : TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1) {G | sigmaMin G ≤ r} ≤
      ENNReal.ofReal (gammaCoeff (m + 1) * r) := by
    rw [measure_sigmaMin_le_eq_householder m hr]
    have hinner : ∀ lam ∈ Set.Ioc (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) *
          (ENNReal.ofReal (Real.exp (-lam / 2)) *
            ∫⁻ B in {B : SymMat m | ((B : SqMat m) - lam • 1).PosDef},
              ENNReal.ofReal (((B : SqMat m) - lam • 1).det / (B : SqMat m).det) ∂ν) ≤
          ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) := by
      intro lam hlam
      have hexp : ENNReal.ofReal (Real.exp (-lam / 2)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith [hlam.1]))
      have hdet : ∫⁻ B in {B : SymMat m | ((B : SqMat m) - lam • 1).PosDef},
          ENNReal.ofReal (((B : SqMat m) - lam • 1).det / (B : SqMat m).det) ∂ν ≤ 1 := by
        calc ∫⁻ B in {B : SymMat m | ((B : SqMat m) - lam • 1).PosDef},
              ENNReal.ofReal (((B : SqMat m) - lam • 1).det / (B : SqMat m).det) ∂ν
            ≤ ∫⁻ _ in {B : SymMat m | ((B : SqMat m) - lam • 1).PosDef}, (1 : ℝ≥0∞) ∂ν :=
              setLIntegral_mono_ae measurable_const.aemeasurable
                (Filter.Eventually.of_forall fun B hB ↦ by
                  rw [← ENNReal.ofReal_one]
                  exact ENNReal.ofReal_le_ofReal (det_sub_smul_div_det_bounds hlam.1 hB).2.1)
          _ ≤ ν Set.univ := by rw [setLIntegral_one]; exact measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      calc ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) * (ENNReal.ofReal (Real.exp (-lam / 2)) * _)
          ≤ ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) * (1 * 1) := by gcongr
        _ = ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) := by simp
    calc ENNReal.ofReal (gammaCoeff (m + 1) / 2) * ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), _
        ≤ ENNReal.ofReal (gammaCoeff (m + 1) / 2) *
          ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hinner) _
      _ = ENNReal.ofReal (gammaCoeff (m + 1) / 2) * ENNReal.ofReal (2 * r) := by
            rw [lintegral_rpow_neg_half_Ioc hr]
      _ = ENNReal.ofReal (gammaCoeff (m + 1) * r) := by
            rw [← ENNReal.ofReal_mul (div_nonneg (gammaCoeff_nonneg (m + 1)) two_pos.le)]
            congr 1; ring
  rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (gammaCoeff_nonneg (m + 1)) hr) hbound

private lemma inner_factor_defect_le (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_le : lam ≤ 1 / ((m + 1 : ℕ) : ℝ)) :
    1 ≤ ENNReal.ofReal (Real.exp (-lam / 2)) *
      (∫⁻ B in {B : SymMat m | ((B : SqMat m) - lam • 1).PosDef},
        ENNReal.ofReal (((B : SqMat m) - lam • 1).det / (B : SqMat m).det)
        ∂(nonsingularWishartMeasure ((m : ℝ) + 2) (1 : SqMat m))) +
      ENNReal.ofReal (10 * ((m + 1 : ℕ) : ℝ) * lam) := by
  cases m with
  | zero =>
    let ν := nonsingularWishartMeasure (((0 : ℕ) : ℝ) + 2) (1 : SqMat 0)
    have hprob : IsProbabilityMeasure ν :=
      isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by norm_num)
    have hset : {B : SymMat 0 | ((B : SqMat 0) - lam • 1).PosDef} = Set.univ :=
      Set.ext fun B ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (isHermitian_sub_smul_one B lam).posDef_iff_eigenvalues_pos.mpr fun i ↦ Fin.elim0 i
    have hInt : ∫⁻ B in {B : SymMat 0 | ((B : SqMat 0) - lam • 1).PosDef},
        ENNReal.ofReal (((B : SqMat 0) - lam • 1).det / (B : SqMat 0).det) ∂ν = 1 := by
      rw [hset, setLIntegral_univ]; simp [Matrix.det_isEmpty]
    rw [show nonsingularWishartMeasure (((0 : ℕ) : ℝ) + 2) (1 : SqMat 0) = ν from rfl, hInt,
      mul_one, ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.add_one_le_exp (-lam / 2); push_cast; linarith
  | succ k =>
    let m : ℕ := k + 1
    let ν := nonsingularWishartMeasure ((m : ℝ) + 2) (1 : SqMat m)
    have hprob : IsProbabilityMeasure ν :=
      isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by linarith)
    set s : ℝ := ((m + 1 : ℕ) : ℝ)
    have hs : 2 ≤ s := by simp only [s, m]; norm_cast; omega
    let E : Set (SymMat m) := {B : SymMat m | ((B : SqMat m) - lam • 1).PosDef}
    have hE_meas : MeasurableSet E := by
      rw [show E = {B : SymMat m | lam < wishartMinEigenvalue B} from
        Set.ext fun _ ↦ posDef_sub_smul_iff_lt_minEigenvalue]
      exact measurableSet_lt measurable_const (measurable_wishartMinEigenvalue m)
    let Sbad : Set (SymMat m) :=
      {B : SymMat m | (B : SqMat m).PosDef ∧ wishartMinEigenvalue B < 2 * lam}
    have hSbad_meas : MeasurableSet Sbad := by
      rw [show Sbad = {B : SymMat m | 0 < wishartMinEigenvalue B ∧ wishartMinEigenvalue B < 2 * lam}
        from Set.ext fun _ ↦ and_congr_left' posDef_iff_pos_minEigenvalue]
      exact (measurableSet_lt measurable_const (measurable_wishartMinEigenvalue m)).inter
        (measurableSet_lt (measurable_wishartMinEigenvalue m) measurable_const)
    let ψ : SymMat m → ℝ := E.indicator (fun B ↦ ((B : SqMat m) - lam • 1).det / (B : SqMat m).det)
    have hψ_nonneg : ∀ B, 0 ≤ ψ B := fun B ↦ by
      by_cases hB : B ∈ E
      · dsimp only [ψ]; rw [Set.indicator_of_mem hB]; exact (det_sub_smul_div_det_bounds hlam hB).1
      · simp [ψ, hB]
    have hψ_le_one : ∀ B, ψ B ≤ 1 := fun B ↦ by
      by_cases hB : B ∈ E
      · dsimp only [ψ]; rw [Set.indicator_of_mem hB]
        exact (det_sub_smul_div_det_bounds hlam hB).2.1
      · simp [ψ, hB]
    have hψ_meas : Measurable ψ := by
      have hdet_m : ∀ f : SymMat m → SqMat m, (∀ i j, Measurable fun B ↦ f B i j) →
          Measurable fun B ↦ (f B).det := fun f hf ↦ by
        simp_rw [Matrix.det_apply]
        exact Finset.measurable_sum _ fun σ _ ↦
          (Finset.measurable_prod _ fun i _ ↦ hf (σ i) i).const_smul _
      have hbij : ∀ i j, Measurable fun B : SymMat m ↦ (B : SqMat m) i j := fun i j ↦
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
      have h1 : Measurable fun B : SymMat m ↦ (B : SqMat m).det := hdet_m _ hbij
      have h2 : Measurable fun B : SymMat m ↦ ((B : SqMat m) - lam • 1).det :=
        hdet_m _ fun i j ↦ by simp_rw [Matrix.sub_apply]; exact (hbij i j).sub measurable_const
      exact (h2.div h1).indicator hE_meas
    have hψ_int : Integrable ψ ν :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun B ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg B)]; exact hψ_le_one B)
    have hlint_eq : ∫⁻ B in E,
        ENNReal.ofReal (((B : SqMat m) - lam • 1).det / (B : SqMat m).det) ∂ν =
        ENNReal.ofReal (∫ B, ψ B ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hψ_int (Filter.Eventually.of_forall hψ_nonneg),
        ← lintegral_indicator hE_meas]
      exact lintegral_congr fun B ↦ by by_cases hB : B ∈ E <;> simp [ψ, hB]
    have htr_eq : ∫ B : SymMat m, (B : SqMat m)⁻¹.trace ∂ν = (m : ℝ) := by
      have h := integral_trace_inv_nonsingularWishartMeasure_one m (p := 2) (by omega)
      rw [show (m : ℝ) + ((2 : ℕ) : ℝ) = (m : ℝ) + 2 by norm_num,
        show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one] at h; exact h
    have htr_int : Integrable (fun B : SymMat m ↦ (B : SqMat m)⁻¹.trace) ν := by
      by_contra hnot; rw [integral_undef hnot] at htr_eq
      linarith [show (0 : ℝ) < (m : ℝ) from Nat.cast_pos.mpr (Nat.succ_pos k)]
    have hSbad_int : Integrable (Sbad.indicator (1 : SymMat m → ℝ)) ν :=
      (integrable_const (1 : ℝ)).indicator hSbad_meas
    have hpos_ae : ∀ᵐ (B : SymMat m) ∂ν, (B : SqMat m).PosDef := by
      rw [ae_iff]; exact nonsingularWishartMeasure_compl_posDef ((m : ℝ) + 2) (1 : SqMat m)
    have hpt : ∀ᵐ B ∂ν,
        1 - ψ B ≤ Sbad.indicator (1 : SymMat m → ℝ) B + lam * (B : SqMat m)⁻¹.trace := by
      filter_upwards [hpos_ae] with B hBpos
      have htr_nn : 0 ≤ (B : SqMat m)⁻¹.trace := by
        rw [trace_inv_eq_sum_inv_eigenvalues hBpos]
        exact Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hBpos.eigenvalues_pos i).le
      by_cases hB : B ∈ E
      · dsimp only [ψ]; rw [Set.indicator_of_mem hB]
        linarith [(det_sub_smul_div_det_bounds hlam hB).2.2,
          Set.indicator_nonneg (s := Sbad) (f := (1 : SymMat m → ℝ)) (fun _ _ ↦ zero_le_one) B]
      · dsimp only [ψ]; rw [Set.indicator_of_notMem hB, sub_zero]
        have hnotlt : ¬ lam < wishartMinEigenvalue B := by
          rwa [← posDef_sub_smul_iff_lt_minEigenvalue]
        rw [Set.indicator_of_mem (⟨hBpos, by linarith⟩ : B ∈ Sbad), Pi.one_apply]
        nlinarith [mul_nonneg hlam.le htr_nn]
    have hdefect_int : 1 - ∫ B, ψ B ∂ν ≤ ν.real Sbad + lam * (m : ℝ) := by
      rw [show 1 - ∫ B, ψ B ∂ν = ∫ B, (1 - ψ B) ∂ν by
        rw [integral_sub (integrable_const 1) hψ_int, integral_const, probReal_univ, one_smul]]
      calc ∫ B, (1 - ψ B) ∂ν
          ≤ ∫ B, (Sbad.indicator (1 : SymMat m → ℝ) B + lam * (B : SqMat m)⁻¹.trace) ∂ν :=
            integral_mono_ae ((integrable_const 1).sub hψ_int) (hSbad_int.add (htr_int.const_mul _))
              hpt
        _ = ν.real Sbad + lam * (m : ℝ) := by
            rw [integral_add hSbad_int (htr_int.const_mul _), integral_indicator_one hSbad_meas,
              integral_const_mul, htr_eq]
    have htail : ν.real Sbad ≤ 8 * s * lam := by
      have hcd := measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
        (k := m) (p := 2) (Nat.succ_pos k) (by linarith : 0 < 2 * lam)
      rw [show (m : ℝ) + ((2 : ℕ) : ℝ) = (m : ℝ) + 2 by norm_num] at hcd
      have hbase_le : Real.exp 1 * Real.sqrt ((m : ℝ) + 2) / (((2 : ℕ) : ℝ) + 1) *
            Real.sqrt (2 * lam) ≤ 2 * Real.sqrt (s * lam) := by
        have hm2 : (m : ℝ) + 2 = s + 1 := by simp only [s]; push_cast; ring
        have hsq : Real.sqrt ((m : ℝ) + 2) * Real.sqrt (2 * lam) ≤ 2 * Real.sqrt (s * lam) := by
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)]
          calc Real.sqrt (((m : ℝ) + 2) * (2 * lam))
              ≤ Real.sqrt (4 * (s * lam)) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * Real.sqrt (s * lam) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show Real.exp 1 * Real.sqrt ((m : ℝ) + 2) / (((2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * lam) =
            (Real.exp 1 / 3) * (Real.sqrt ((m : ℝ) + 2) * Real.sqrt (2 * lam)) by norm_num; ring]
        exact (mul_le_mul (by linarith [Real.exp_one_lt_d9]) hsq (by positivity)
          zero_le_one).trans_eq (one_mul _)
      have hslam_le : s * lam ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hlam_le (by positivity : (0 : ℝ) ≤ s)
        rwa [mul_one_div_cancel (by positivity : s ≠ 0)] at h
      have hsq_le_one : Real.sqrt (s * lam) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hslam_le
      calc ν.real Sbad
          ≤ (2 * Real.sqrt (s * lam)) ^ 3 :=
            hcd.trans (pow_le_pow_left₀ (by positivity) hbase_le 3)
        _ = 8 * (s * lam) * Real.sqrt (s * lam) := by
            rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num,
              show Real.sqrt (s * lam) ^ 3 = Real.sqrt (s * lam) ^ 2 * Real.sqrt (s * lam) by ring,
              Real.sq_sqrt (by positivity : 0 ≤ s * lam)]; ring
        _ ≤ 8 * s * lam := by nlinarith [show 0 ≤ 8 * (s * lam) by positivity]
    have hI_nonneg : 0 ≤ ∫ B, ψ B ∂ν := integral_nonneg hψ_nonneg
    have hI_le_one : ∫ B, ψ B ∂ν ≤ 1 :=
      (integral_mono hψ_int (integrable_const 1) hψ_le_one).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    change 1 ≤ ENNReal.ofReal (Real.exp (-lam / 2)) *
        (∫⁻ B in E, ENNReal.ofReal (((B : SqMat m) - lam • 1).det / (B : SqMat m).det) ∂ν) +
      ENNReal.ofReal (10 * s * lam)
    rw [hlint_eq, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) hI_nonneg) (by positivity),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_ge : 1 - lam / 2 ≤ Real.exp (-lam / 2) := by linarith [Real.add_one_le_exp (-lam / 2)]
    have hexp_le : Real.exp (-lam / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hm_le_s : (m : ℝ) ≤ s := by simp only [s]; push_cast; linarith
    have hterm2 : Real.exp (-lam / 2) * (1 - ∫ B, ψ B ∂ν) ≤ 1 - ∫ B, ψ B ∂ν :=
      mul_le_of_le_one_left (by linarith) hexp_le
    nlinarith [show 1 - Real.exp (-lam / 2) * ∫ B, ψ B ∂ν =
      (1 - Real.exp (-lam / 2)) + Real.exp (-lam / 2) * (1 - ∫ B, ψ B ∂ν) by ring]

/-- **Uniform square hard-edge expansion** (Lemma `lem:square-hard-edge-package`, Part (b)).
There exist absolute constants `C > 0` and `0 < r₀ ≤ 1` such that for every `s ≥ 1` and every
`0 ≤ r ≤ r₀`,
`0 ≤ γ_s * r - P(σ_min(G_s) ≤ r) ≤ C * s * r ^ 2`. -/
theorem square_hard_edge_expansion :
    ∃ C > 0, ∃ r₀ > 0, r₀ ≤ 1 ∧ ∀ s : ℕ, 1 ≤ s → ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
      0 ≤ gammaCoeff s * r -
        (TauCeti.Probability.stdGaussianMatrix s s).real {G | sigmaMin G ≤ r} ∧
      gammaCoeff s * r -
        (TauCeti.Probability.stdGaussianMatrix s s).real {G | sigmaMin G ≤ r} ≤
          C * (s : ℝ) * r ^ 2 := by
  refine ⟨10 / 3, by norm_num, 1, by norm_num, le_rfl, fun s hs r hr hr1 ↦ ?_⟩
  refine ⟨sub_nonneg.mpr (square_hard_edge_upper hs hr), ?_⟩
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hsR
  by_cases hsmall : r ≤ 1 / Real.sqrt (s : ℝ)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    set sR : ℝ := ((m + 1 : ℕ) : ℝ)
    let ν := nonsingularWishartMeasure ((m : ℝ) + 2) (1 : SqMat m)
    let φ : ℝ → ℝ≥0∞ := fun lam ↦ ENNReal.ofReal (Real.exp (-lam / 2)) *
      ∫⁻ B in {B : SymMat m | ((B : SqMat m) - lam • 1).PosDef},
        ENNReal.ofReal (((B : SqMat m) - lam • 1).det / (B : SqMat m).det) ∂ν
    have hr2_le : r ^ 2 ≤ 1 / sR := by
      have h := pow_le_pow_left₀ hr hsmall 2; rwa [div_pow, one_pow, Real.sq_sqrt hsR.le] at h
    have hpt_enn : ∀ lam ∈ Set.Ioc (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) ≤
          ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) * φ lam +
            ENNReal.ofReal (10 * sR) * ENNReal.ofReal (lam ^ ((1 : ℝ) / 2)) := by
      intro lam hlam
      have hmul := mul_le_mul_right (inner_factor_defect_le m hlam.1 (hlam.2.trans hr2_le))
        (ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)))
      rw [mul_one, mul_add] at hmul; refine hmul.trans_eq ?_; congr 1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.1.le _),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 10 * sR)]
      congr 1
      have hpow : lam ^ (-(1 : ℝ) / 2) * lam = lam ^ ((1 : ℝ) / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one lam]
        rw [← Real.rpow_add hlam.1]; congr 1; ring
      linear_combination (10 * sR) * hpow
    have hlint_ineq :
        ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) ≤
          (∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) * φ lam) +
            ENNReal.ofReal (10 * sR) *
              ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ ((1 : ℝ) / 2)) := by
      have hmeas_pow : Measurable fun lam : ℝ ↦ ENNReal.ofReal (lam ^ ((1 : ℝ) / 2)) :=
        (measurable_id.pow_const _).ennreal_ofReal
      calc ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2))
          ≤ ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2),
              (ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) * φ lam +
                ENNReal.ofReal (10 * sR) * ENNReal.ofReal (lam ^ ((1 : ℝ) / 2))) :=
            setLIntegral_mono' measurableSet_Ioc hpt_enn
        _ = (∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) * φ lam) +
              ENNReal.ofReal (10 * sR) *
                ∫⁻ lam in Set.Ioc (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ ((1 : ℝ) / 2)) :=
            (lintegral_add_right _ (hmeas_pow.const_mul _)).trans
              (by rw [lintegral_const_mul _ hmeas_pow])
    have hmul_c := mul_le_mul_right hlint_ineq (ENNReal.ofReal (gammaCoeff (m + 1) / 2))
    rw [mul_add, lintegral_rpow_neg_half_Ioc hr, lintegral_rpow_half_Ioc hr,
      ← measure_sigmaMin_le_eq_householder m hr,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _)] at hmul_c
    have hrem_nn : 0 ≤ gammaCoeff (m + 1) / 2 * (10 * sR * ((2 / 3 : ℝ) * r ^ 3)) :=
      mul_nonneg (div_nonneg (gammaCoeff_nonneg (m + 1)) two_pos.le) (by positivity)
    rw [← ENNReal.ofReal_mul (div_nonneg (gammaCoeff_nonneg (m + 1)) two_pos.le),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 10 * sR),
      ← ENNReal.ofReal_mul (div_nonneg (gammaCoeff_nonneg (m + 1)) two_pos.le),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hrem_nn] at hmul_c
    have hreal :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hrem_nn)).mp hmul_c
    have hsr : Real.sqrt sR * r ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hsmall hsq_pos.le
      rwa [mul_one_div_cancel hsq_pos.ne'] at h
    have h1 : gammaCoeff (m + 1) * r ≤ 1 :=
      (mul_le_mul_of_nonneg_right (gammaCoeff_le_sqrt (m + 1)) hr).trans hsr
    have hrem : gammaCoeff (m + 1) / 2 * (10 * sR * ((2 / 3 : ℝ) * r ^ 3)) ≤
        (10 / 3 : ℝ) * sR * r ^ 2 := by
      rw [show gammaCoeff (m + 1) / 2 * (10 * sR * ((2 / 3 : ℝ) * r ^ 3)) =
        (10 / 3 : ℝ) * sR * r ^ 2 * (gammaCoeff (m + 1) * r) by ring]
      nlinarith [show 0 ≤ (10 / 3 : ℝ) * sR * r ^ 2 by positivity]
    rw [Measure.real_def]; linarith
  · push Not at hsmall
    have hsr : 1 ≤ Real.sqrt (s : ℝ) * r := by
      have h := mul_le_mul_of_nonneg_left hsmall.le hsq_pos.le
      rwa [mul_one_div_cancel hsq_pos.ne'] at h
    nlinarith [gammaCoeff_le_sqrt s,
      show (Real.sqrt (s : ℝ) * r) ^ 2 = (s : ℝ) * r ^ 2 by rw [mul_pow, Real.sq_sqrt hsR.le],
      show 0 ≤ (TauCeti.Probability.stdGaussianMatrix s s).real {G | sigmaMin G ≤ r} from
        measureReal_nonneg]

end LeastSingularValueExpansion

/-! ### 4. Second-Smallest Singular Value Tail Bounds (Part (c)) -/

section SecondSingularValue

private lemma orderedSingularValues_one_sq_eq_wishartSecondMinEigenvalue {s : ℕ} (hs : 2 ≤ s)
    (G : SqMat s) :
    ProbabilityTheory.orderedSingularValues G ⟨1, by omega⟩ ^ 2 =
      wishartSecondMinEigenvalue (gaussianGram G) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [orderedSingularValues_apply, wishartSecondMinEigenvalue_add_two,
    show m + 2 - 1 - 1 = m by omega]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    singularValue_sq_eq_eigenvalues₀_mul_transpose G ⟨m, by omega⟩

/-- **Quartic tail bound for the second-smallest singular value**
(Lemma `lem:square-hard-edge-package`, Part (c)). For `2 ≤ s` and `0 ≤ r`,
`P(ρ_2(G_s) ≤ r) ≤ s(s - 1) / 12 * r ^ 4`. -/
theorem square_second_singular_value_r4 {s : ℕ} (hs : 2 ≤ s) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.stdGaussianMatrix s s).real
        {G | ProbabilityTheory.orderedSingularValues G ⟨1, by omega⟩ ≤ r} ≤
      (s : ℝ) * ((s : ℝ) - 1) / 12 * r ^ 4 := by
  have hset : {G : SqMat s | ProbabilityTheory.orderedSingularValues G ⟨1, by omega⟩ ≤ r} =
      gaussianGram ⁻¹' {W : SymMat s | wishartSecondMinEigenvalue W ≤ r ^ 2} :=
    Set.ext fun G ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [← orderedSingularValues_one_sq_eq_wishartSecondMinEigenvalue hs G]
      have hnn : 0 ≤ ProbabilityTheory.orderedSingularValues G ⟨1, by omega⟩ := by
        rw [orderedSingularValues_apply]; exact Matrix.singularValue_nonneg G _
      exact ⟨fun h ↦ pow_le_pow_left₀ hnn h 2, fun h ↦ le_of_sq_le_sq h hr⟩
  have hmeas_set : MeasurableSet {W : SymMat s | wishartSecondMinEigenvalue W ≤ r ^ 2} :=
    measurableSet_le (measurable_wishartSecondMinEigenvalue s) measurable_const
  rw [hset, Measure.real_def, ← Measure.map_apply (measurable_gaussianGram s s) hmeas_set,
    map_gaussianGram_stdGaussianMatrix_eq_nonsingular (le_refl s), ← Measure.real_def]
  exact measureReal_secondMinEigenvalue_le_nonsingularWishartMeasure_le hs hr

/-- **Cubic tail bound for the second-smallest singular value**
(Lemma `lem:square-hard-edge-package`, Part (c)). For `2 ≤ s` and `0 ≤ r ≤ 1`,
`P(ρ_2(G_s) ≤ r) ≤ (1 / 12) * s ^ 2 * r ^ 3`. -/
theorem square_second_singular_value_r3 {s : ℕ} (hs : 2 ≤ s) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (TauCeti.Probability.stdGaussianMatrix s s).real
        {G | ProbabilityTheory.orderedSingularValues G ⟨1, by omega⟩ ≤ r} ≤
      (1 / 12 : ℝ) * (s : ℝ) ^ 2 * r ^ 3 := by
  refine (square_second_singular_value_r4 hs hr).trans ?_
  have hr4 : r ^ 4 ≤ r ^ 3 := by nlinarith [pow_nonneg hr 3, show r ^ 4 = r ^ 3 * r by ring]
  have hs_le : (s : ℝ) * ((s : ℝ) - 1) ≤ (s : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  linarith [mul_le_mul hs_le hr4 (pow_nonneg hr 4) (sq_nonneg (s : ℝ))]

end SecondSingularValue

/-! ### 5. Uniform Square Hard-Edge Scaling and Two-Sided Tail -/

section UniformScalingAndTail

/-- Global linear upper bound `singleMinorProb M t ≤ t` for all `1 ≤ M` and `0 ≤ t`. -/
theorem singleMinorProb_le {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    singleMinorProb M t ≤ t := by
  rw [singleMinorProb_def]
  have hsq : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  calc (TauCeti.Probability.stdGaussianMatrix M M).real {G | sigmaMin G ≤ t / Real.sqrt (M : ℝ)}
      ≤ gammaCoeff M * (t / Real.sqrt (M : ℝ)) := square_hard_edge_upper hM (div_nonneg ht hsq.le)
    _ ≤ Real.sqrt (M : ℝ) * (t / Real.sqrt (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (gammaCoeff_le_sqrt M) (div_nonneg ht hsq.le)
    _ = t := mul_div_cancel₀ t hsq.ne'

/-- **Uniform square hard-edge scaling** (Corollary `cor:uniform-square-hard-edge-scaling`).
There exist absolute constants `C, r₀ > 0` such that for all `s ≥ 1` and `0 ≤ t ≤ r₀ * √s`,
`|singleMinorProb s t - t| ≤ C * (t / s + t ^ 2)`. -/
theorem uniform_square_hard_edge_scaling :
    ∃ C > 0, ∃ r₀ > 0, ∀ s : ℕ, 1 ≤ s → ∀ t : ℝ, 0 ≤ t → t ≤ r₀ * Real.sqrt (s : ℝ) →
      |singleMinorProb s t - t| ≤ C * (t / (s : ℝ) + t ^ 2) := by
  obtain ⟨C₀, _, r₀, hr₀, _, hexp⟩ := square_hard_edge_expansion
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1), r₀, hr₀,
    fun s hs t ht htr ↦ ?_⟩
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hsR
  set r : ℝ := t / Real.sqrt (s : ℝ)
  have ⟨hlo, hhi⟩ := hexp s hs r (div_nonneg ht hsq.le) ((div_le_iff₀ hsq).mpr htr)
  have h1 : |singleMinorProb s t - gammaCoeff s * r| ≤ C₀ * t ^ 2 := by
    rw [singleMinorProb_def, abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.trans_eq (by simp only [r, div_pow, Real.sq_sqrt hsR.le]; field_simp [hsR.ne'])
  have h2 : |gammaCoeff s * r - t| ≤ t / (s : ℝ) := by
    rw [show gammaCoeff s * r - t = (gammaCoeff s / Real.sqrt (s : ℝ) - 1) * t by
        simp only [r]; ring, abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_right (abs_gammaCoeff_div_sqrt_sub_one_le hs) ht).trans_eq (by ring)
  have htri : |singleMinorProb s t - t| ≤
      |singleMinorProb s t - gammaCoeff s * r| + |gammaCoeff s * r - t| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (singleMinorProb s t - gammaCoeff s * r) (gammaCoeff s * r - t)
  nlinarith [le_max_left C₀ 1, le_max_right C₀ 1, div_nonneg ht hsR.le, sq_nonneg t]

/-- **Triangular-array square hard-edge asymptotic** (`eq:triangular-square-hard-edge`).
If `t_s > 0` eventually and `t_s → 0`, then `singleMinorProb s (t_s) / t_s → 1`. -/
theorem triangular_square_hard_edge {t : ℕ → ℝ}
    (ht_pos : ∀ᶠ s in Filter.atTop, 0 < t s)
    (ht_zero : Filter.Tendsto t Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun s : ℕ ↦ singleMinorProb s (t s) / t s) Filter.atTop (nhds 1) := by
  obtain ⟨C, _, r₀, hr₀, hscale⟩ := uniform_square_hard_edge_scaling
  have herr_tendsto :
      Filter.Tendsto (fun s : ℕ ↦ C * (1 / (s : ℝ) + t s)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun s : ℕ ↦ (1 : ℝ) / (s : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun s ↦ by simp [one_div]
    simpa using (hinv.add ht_zero).const_mul C
  rw [Metric.tendsto_atTop]; intro ε hε
  have hall := ht_pos.and ((ht_zero.eventually (Iic_mem_nhds hr₀)).and
    ((herr_tendsto.eventually (Iio_mem_nhds hε)).and (Filter.eventually_ge_atTop 1)))
  rw [Filter.eventually_atTop] at hall; obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun s hs ↦ ?_⟩
  obtain ⟨htpos, htle, herr, hs1⟩ := hN s hs
  have hsq1 : 1 ≤ Real.sqrt (s : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs1)
  have hbound := hscale s hs1 (t s) htpos.le (by nlinarith)
  rw [Real.dist_eq, show singleMinorProb s (t s) / t s - 1 = (singleMinorProb s (t s) - t s) / t s
      by field_simp [htpos.ne'], abs_div, abs_of_pos htpos]
  calc |singleMinorProb s (t s) - t s| / t s
      ≤ C * (t s / (s : ℝ) + t s ^ 2) / t s := div_le_div_of_nonneg_right hbound htpos.le
    _ = C * (1 / (s : ℝ) + t s) := by field_simp [htpos.ne']
    _ < ε := herr

/-- **Two-sided square least-singular-value tail estimate** (`eq:square-tail`).
There exist absolute constants `c₀, C₀, t₀ > 0` such that for all `M ≥ 1` and `0 < t < t₀`,
`c₀ * t ≤ singleMinorProb M t ≤ C₀ * t`. -/
theorem square_tail_two_sided :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ t₀ > 0, ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 < t → t < t₀ →
      c₀ * t ≤ singleMinorProb M t ∧ singleMinorProb M t ≤ C₀ * t := by
  obtain ⟨C, hC, r₀, hr₀, _, hexp⟩ := square_hard_edge_expansion
  refine ⟨1 / (2 * Real.sqrt 2), by positivity, 1, by norm_num,
    min r₀ (1 / (2 * Real.sqrt 2 * C)), lt_min hr₀ (by positivity), fun M hM t ht htt0 ↦ ?_⟩
  refine ⟨?_, by simpa using singleMinorProb_le hM ht.le⟩
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMR
  have hsq1 : 1 ≤ Real.sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  set r : ℝ := t / Real.sqrt (M : ℝ)
  have hr_le : r ≤ r₀ :=
    (div_le_div_of_nonneg_left ht.le zero_lt_one hsq1).trans
      (by rw [div_one]; exact (lt_of_lt_of_le htt0 (min_le_left _ _)).le)
  have hhi := (hexp M hM r (div_nonneg ht.le hsqM.le) hr_le).2
  rw [show (TauCeti.Probability.stdGaussianMatrix M M).real {G | sigmaMin G ≤ r} =
      singleMinorProb M t from (singleMinorProb_def M t).symm] at hhi
  have hγ_lo : 1 / Real.sqrt 2 ≤ gammaCoeff M / Real.sqrt (M : ℝ) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (sqrt_div_le_gammaCoeff hM) hsqM.le)
    rw [div_div, mul_comm (Real.sqrt ((M : ℝ) + 1)), ← div_div, Real.div_sqrt]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt hMR.le, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (M : ℝ) + 1),
      div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
  have hCt : C * t ≤ 1 / (2 * Real.sqrt 2) :=
    (mul_le_mul_of_nonneg_left (lt_of_lt_of_le htt0 (min_le_right _ _)).le hC.le).trans_eq
      (by field_simp [hC.ne'])
  rw [show C * (M : ℝ) * r ^ 2 = C * t ^ 2 by
      simp only [r, div_pow, Real.sq_sqrt hMR.le]; field_simp [hMR.ne'],
    show gammaCoeff M * r = (gammaCoeff M / Real.sqrt (M : ℝ)) * t by simp only [r]; ring] at hhi
  nlinarith [show 1 / Real.sqrt 2 - 1 / (2 * Real.sqrt 2) = 1 / (2 * Real.sqrt 2) by ring]

end UniformScalingAndTail

end Papers.arxiv_2609_28198
