module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.ExampleModels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Concrete Models, Real-Data Estimators, and Non-Simplicity Examples

Formalization of concrete model instances (re-exported from `ExampleModels`), Section 6 real-data
estimator formulas (`eq: P_real`, `eq:GrumpySax`), and Appendix C non-simplicity calculation
(`eq:plus_cond`–`eq:plus_cond2`, `eq:AngryLeaf`) for Avrachenkov, Sibemberg, and Van Werde,
*Spectral graph clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`),
proved under standard Lean axioms:

* Section 6 real-data matrix `realDataTildeP` (`eq: P_real`), its trace, determinant, and
  characteristic polynomial, and the estimator `idealEigenvalueEstimate` (`eq:GrumpySax`).
* Appendix C unnormalized sinc function `unnormSinc`, 1D and 2D Fourier cosine/sine integrals on
  `[-1/2, 1/2]` and `𝕋²`, and reduction of `eq:plus_cond1` at `k = (0, 1)` to `eq:plus_cond2` /
  `eq:AngryLeaf`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Section 6 Real-Data Estimator Equations (`eq: P_real`, `eq:GrumpySax`) -/

/-- Empirical 2-cluster weighted block matrix `P̃` (`main.tex:796-800`, `eq: P_real`). -/
noncomputable def realDataTildeP (n1 n2 n : ℕ) (a1 a2 b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(n1 : ℝ) * a1 / n, (n2 : ℝ) * b / n; (n1 : ℝ) * b / n, (n2 : ℝ) * a2 / n]

lemma realDataTildeP_def (n1 n2 n : ℕ) (a1 a2 b : ℝ) :
    realDataTildeP n1 n2 n a1 a2 b =
      !![(n1 : ℝ) * a1 / n, (n2 : ℝ) * b / n; (n1 : ℝ) * b / n, (n2 : ℝ) * a2 / n] := by rfl

@[simp]
lemma realDataTildeP_zero_zero (n1 n2 n : ℕ) (a1 a2 b : ℝ) :
    realDataTildeP n1 n2 n a1 a2 b 0 0 = (n1 : ℝ) * a1 / n := by rfl

@[simp]
lemma realDataTildeP_zero_one (n1 n2 n : ℕ) (a1 a2 b : ℝ) :
    realDataTildeP n1 n2 n a1 a2 b 0 1 = (n2 : ℝ) * b / n := by rfl

@[simp]
lemma realDataTildeP_one_zero (n1 n2 n : ℕ) (a1 a2 b : ℝ) :
    realDataTildeP n1 n2 n a1 a2 b 1 0 = (n1 : ℝ) * b / n := by rfl

@[simp]
lemma realDataTildeP_one_one (n1 n2 n : ℕ) (a1 a2 b : ℝ) :
    realDataTildeP n1 n2 n a1 a2 b 1 1 = (n2 : ℝ) * a2 / n := by rfl

/-- Any 2-cluster `MultiClusterModel` with block probabilities `!![a1, b; b, a2]` and cluster
proportions `![n1/n, n2/n]` has weighted block matrix `realDataTildeP n1 n2 n a1 a2 b`. -/
theorem tildeP_eq_realDataTildeP {d : ℕ} (M : MultiClusterModel d 2) (n1 n2 n : ℕ)
    (a1 a2 b : ℝ) (hP : M.P = !![a1, b; b, a2])
    (hq : M.q = ![(n1 : ℝ) / n, (n2 : ℝ) / n]) :
    M.tildeP = realDataTildeP n1 n2 n a1 a2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MultiClusterModel.tildeP_apply, hP, hq] <;> ring

/-- General unbalanced 2-cluster model matching the empirical parameters of Section 6
(`eq: P_real`). -/
noncomputable def realDataMultiClusterModel {d : ℕ} (M0 : LatentSpaceModel d) (n1 n2 n : ℕ)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hn : n1 + n2 = n) (a1 a2 b : ℝ)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) 1) (ha2 : a2 ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : MultiClusterModel d 2 where
  toLatentSpaceModel := M0
  hk := le_rfl
  P := !![a1, b; b, a2]
  hP_symm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  hP_mem i j := by fin_cases i <;> fin_cases j <;> simp [ha1, ha2, hb]
  q := ![(n1 : ℝ) / n, (n2 : ℝ) / n]
  hq_pos i := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    fin_cases i
    · exact div_pos (by exact_mod_cast hn1) hn_pos
    · exact div_pos (by exact_mod_cast hn2) hn_pos
  hq_sum := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hadd : (n1 : ℝ) + n2 = n := by exact_mod_cast hn
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; exact hadd

lemma realDataMultiClusterModel_tildeP {d : ℕ} (M0 : LatentSpaceModel d) (n1 n2 n : ℕ)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hn : n1 + n2 = n) (a1 a2 b : ℝ)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) 1) (ha2 : a2 ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (realDataMultiClusterModel M0 n1 n2 n hn1 hn2 hn a1 a2 b ha1 ha2 hb).tildeP =
      realDataTildeP n1 n2 n a1 a2 b :=
  tildeP_eq_realDataTildeP _ n1 n2 n a1 a2 b rfl rfl

theorem realDataTildeP_trace (n1 n2 n : ℕ) (a1 a2 b : ℝ) :
    (realDataTildeP n1 n2 n a1 a2 b).trace = (n1 : ℝ) * a1 / n + (n2 : ℝ) * a2 / n := by
  simp [Matrix.trace, Fin.sum_univ_two]

theorem realDataTildeP_det (n1 n2 n : ℕ) (a1 a2 b : ℝ) :
    (realDataTildeP n1 n2 n a1 a2 b).det =
      ((n1 : ℝ) * n2 / (n : ℝ) ^ 2) * (a1 * a2 - b ^ 2) := by
  simp [Matrix.det_fin_two]; ring

theorem realDataTildeP_charpoly (n1 n2 n : ℕ) (a1 a2 b : ℝ) :
    (realDataTildeP n1 n2 n a1 a2 b).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C ((n1 : ℝ) * a1 / n + (n2 : ℝ) * a2 / n) * Polynomial.X +
        Polynomial.C (((n1 : ℝ) * n2 / (n : ℝ) ^ 2) * (a1 * a2 - b ^ 2)) := by
  rw [Matrix.charpoly_fin_two, realDataTildeP_trace, realDataTildeP_det]

private lemma realDataMultiClusterModel_trace_det {d : ℕ} (M0 : LatentSpaceModel d)
    (n1 n2 n : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2) (hn : n1 + n2 = n) (a1 a2 b : ℝ)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) 1) (ha2 : a2 ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    let M := realDataMultiClusterModel M0 n1 n2 n hn1 hn2 hn a1 a2 b ha1 ha2 hb
    M.blockEigenvalues 0 + M.blockEigenvalues 1 = (n1 : ℝ) * a1 / n + (n2 : ℝ) * a2 / n ∧
      M.blockEigenvalues 0 * M.blockEigenvalues 1 =
        ((n1 : ℝ) * n2 / (n : ℝ) ^ 2) * (a1 * a2 - b ^ 2) := by
  intro M
  have hq0 : √(M.q 0) * √(M.q 0) = M.q 0 := Real.mul_self_sqrt (M.q_nonneg 0)
  have hq1 : √(M.q 1) * √(M.q 1) = M.q 1 := Real.mul_self_sqrt (M.q_nonneg 1)
  have hP00 : M.P 0 0 = a1 := rfl
  have hP01 : M.P 0 1 = b := rfl
  have hP10 : M.P 1 0 = b := rfl
  have hP11 : M.P 1 1 = a2 := rfl
  have hq0' : M.q 0 = (n1 : ℝ) / n := rfl
  have hq1' : M.q 1 = (n2 : ℝ) / n := rfl
  constructor
  · have h := M.symmBlockMatrix_isHermitian.trace_eq_sum_eigenvalues
    simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      MultiClusterModel.symmBlockMatrix_apply, RCLike.ofReal_real_eq_id, id_eq,
      ← MultiClusterModel.blockEigenvalues_apply] at h
    have h0 : √(M.q 0) * M.P 0 0 * √(M.q 0) = (n1 : ℝ) * a1 / n := by
      calc √(M.q 0) * M.P 0 0 * √(M.q 0) = M.P 0 0 * (√(M.q 0) * √(M.q 0)) := by ring
        _ = a1 * ((n1 : ℝ) / n) := by rw [hq0, hP00, hq0']
        _ = (n1 : ℝ) * a1 / n := by ring
    have h1 : √(M.q 1) * M.P 1 1 * √(M.q 1) = (n2 : ℝ) * a2 / n := by
      calc √(M.q 1) * M.P 1 1 * √(M.q 1) = M.P 1 1 * (√(M.q 1) * √(M.q 1)) := by ring
        _ = a2 * ((n2 : ℝ) / n) := by rw [hq1, hP11, hq1']
        _ = (n2 : ℝ) * a2 / n := by ring
    linarith
  · have h := M.symmBlockMatrix_isHermitian.det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_two, Matrix.det_fin_two, MultiClusterModel.symmBlockMatrix_apply,
      RCLike.ofReal_real_eq_id, id_eq, ← MultiClusterModel.blockEigenvalues_apply] at h
    have hdetS : (√(M.q 0) * M.P 0 0 * √(M.q 0)) * (√(M.q 1) * M.P 1 1 * √(M.q 1)) -
        (√(M.q 0) * M.P 0 1 * √(M.q 1)) * (√(M.q 1) * M.P 1 0 * √(M.q 0)) =
        ((n1 : ℝ) * n2 / (n : ℝ) ^ 2) * (a1 * a2 - b ^ 2) := by
      calc _ = (M.P 0 0 * M.P 1 1 - M.P 0 1 * M.P 1 0) *
              ((√(M.q 0) * √(M.q 0)) * (√(M.q 1) * √(M.q 1))) := by ring
        _ = (a1 * a2 - b * b) * (((n1 : ℝ) / n) * ((n2 : ℝ) / n)) := by
              rw [hq0, hq1, hP00, hP01, hP10, hP11, hq0', hq1']
        _ = ((n1 : ℝ) * n2 / (n : ℝ) ^ 2) * (a1 * a2 - b ^ 2) := by ring
    linarith

theorem realData_blockEigenvalues_quadratic {d : ℕ} (M0 : LatentSpaceModel d) (n1 n2 n : ℕ)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hn : n1 + n2 = n) (a1 a2 b : ℝ)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) 1) (ha2 : a2 ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (j : Fin 2) :
    let M := realDataMultiClusterModel M0 n1 n2 n hn1 hn2 hn a1 a2 b ha1 ha2 hb
    let τ := M.blockEigenvalues j
    τ ^ 2 - ((n1 : ℝ) * a1 / n + (n2 : ℝ) * a2 / n) * τ +
      ((n1 : ℝ) * n2 / (n : ℝ) ^ 2) * (a1 * a2 - b ^ 2) = 0 := by
  intro M τ
  obtain ⟨htr, hdet⟩ :=
    realDataMultiClusterModel_trace_det M0 n1 n2 n hn1 hn2 hn a1 a2 b ha1 ha2 hb
  by_cases hj : j = 0
  · subst hj; dsimp only [τ]; linear_combination M.blockEigenvalues 0 * htr - hdet
  · have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1; dsimp only [τ]; linear_combination M.blockEigenvalues 1 * htr - hdet

/-- Ideal eigenvalue estimator `λ̂_* = λ̂_max · (τ_min / τ_max)` (`main.tex:803-805`,
`eq:GrumpySax`). -/
noncomputable def idealEigenvalueEstimate (lambdaHatMax tauMin tauMax : ℝ) : ℝ :=
  lambdaHatMax * (tauMin / tauMax)

lemma idealEigenvalueEstimate_def (lambdaHatMax tauMin tauMax : ℝ) :
    idealEigenvalueEstimate lambdaHatMax tauMin tauMax = lambdaHatMax * (tauMin / tauMax) := by
  rfl

@[simp]
lemma idealEigenvalueEstimate_apply (lambdaHatMax tauMin tauMax : ℝ) :
    idealEigenvalueEstimate lambdaHatMax tauMin tauMax = lambdaHatMax * (tauMin / tauMax) := by
  rfl

private lemma idealEigenvalueEstimate_of_pair {τ₀ τ₁ a b lambdaHatMax : ℝ}
    (hb : 0 ≤ b) (hab : a + b ≠ 0)
    (hcases : (τ₀ = (a + b) / 2 ∧ τ₁ = (a - b) / 2) ∨
      (τ₀ = (a - b) / 2 ∧ τ₁ = (a + b) / 2)) :
    idealEigenvalueEstimate lambdaHatMax (min τ₀ τ₁) (max τ₀ τ₁) =
      ((a - b) / (a + b)) * lambdaHatMax := by
  have hord : (a - b) / 2 ≤ (a + b) / 2 := by linarith
  have hmax : max τ₀ τ₁ = (a + b) / 2 := by
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, max_eq_left hord]
    · rw [h0, h1, max_eq_right hord]
  have hmin : min τ₀ τ₁ = (a - b) / 2 := by
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, min_eq_right hord]
    · rw [h0, h1, min_eq_left hord]
  rw [idealEigenvalueEstimate_apply, hmin, hmax]
  field_simp

theorem idealEigenvalueEstimate_twoCluster {d : ℕ} (M : TwoClusterModel d) (lambdaHatMax : ℝ) :
    let τ₀ := M.toMultiCluster.blockEigenvalues 0
    let τ₁ := M.toMultiCluster.blockEigenvalues 1
    idealEigenvalueEstimate lambdaHatMax (min τ₀ τ₁) (max τ₀ τ₁) =
      ((M.a - M.b) / (M.a + M.b)) * lambdaHatMax :=
  idealEigenvalueEstimate_of_pair M.hb.1 M.hab_pos.ne' M.blockEigenvalues_cases

theorem idealEigenvalueEstimate_balanced_realData {d : ℕ} (M0 : LatentSpaceModel d) (n1 : ℕ)
    (hn1 : 0 < n1) (a b lambdaHatMax : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab_pos : 0 < a + b) :
    let M := realDataMultiClusterModel M0 n1 n1 (n1 + n1) hn1 hn1 rfl a a b ha ha hb
    let τ₀ := M.blockEigenvalues 0
    let τ₁ := M.blockEigenvalues 1
    idealEigenvalueEstimate lambdaHatMax (min τ₀ τ₁) (max τ₀ τ₁) =
      ((a - b) / (a + b)) * lambdaHatMax := by
  intro M τ₀ τ₁
  obtain ⟨htr, hdet⟩ :=
    realDataMultiClusterModel_trace_det M0 n1 n1 (n1 + n1) hn1 hn1 rfl a a b ha ha hb
  have hn1_ne : (n1 : ℝ) ≠ 0 := by exact_mod_cast hn1.ne'
  have h2n1_ne : (n1 : ℝ) + n1 ≠ 0 := by positivity
  have htr' : τ₀ + τ₁ = a := by
    dsimp only [τ₀, τ₁]; rw [htr]; push_cast; field_simp
  have hdet' : τ₀ * τ₁ = ((a + b) / 2) * ((a - b) / 2) := by
    dsimp only [τ₀, τ₁]; rw [hdet]; push_cast; field_simp; ring
  have hfac : (τ₀ - (a + b) / 2) * (τ₀ - (a - b) / 2) = 0 := by
    linear_combination τ₀ * htr' - hdet'
  have hcases : (τ₀ = (a + b) / 2 ∧ τ₁ = (a - b) / 2) ∨
      (τ₀ = (a - b) / 2 ∧ τ₁ = (a + b) / 2) := by
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  exact idealEigenvalueEstimate_of_pair hb.1 hab_pos.ne' hcases

/-! ### 2. Appendix C Non-Simplicity Formulas (`eq:plus_cond`–`eq:plus_cond2`, `eq:AngryLeaf`) -/

/-- Unnormalized sinc function `sinc(x) = sin(x) / x` for `x ≠ 0` and `1` at `x = 0`
(`main.tex:1453-1456`). -/
noncomputable def unnormSinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

lemma unnormSinc_def (x : ℝ) :
    unnormSinc x = if x = 0 then 1 else Real.sin x / x := by rfl

@[simp]
lemma unnormSinc_zero : unnormSinc 0 = 1 := by
  rw [unnormSinc_def, ite_eq_left_iff]; exact fun h ↦ (h rfl).elim

lemma unnormSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : unnormSinc x = Real.sin x / x := by
  rw [unnormSinc_def, ite_eq_right_iff]; exact fun h ↦ (hx h).elim

lemma unnormSinc_neg (x : ℝ) : unnormSinc (-x) = unnormSinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [unnormSinc_of_ne_zero hx, unnormSinc_of_ne_zero (neg_ne_zero.mpr hx), Real.sin_neg]

private lemma intervalIntegral_indicator_Icc {R : ℝ} (hR : 0 < R) (hR_half : R ≤ 1 / 2)
    (f : ℝ → ℝ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (if |x| ≤ R then (1 : ℝ) else 0) * f x) =
      ∫ x in (-R)..R, f x := by
  have heq : (fun x : ℝ ↦ (if |x| ≤ R then (1 : ℝ) else 0) * f x) =
      (Set.Icc (-R) R).indicator f := by
    ext x
    by_cases hx : |x| ≤ R
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), one_mul,
        Set.indicator_of_mem (abs_le.mp hx)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim), zero_mul,
        Set.indicator_of_notMem (fun h ↦ hx (abs_le.mpr h))]
  rw [heq, intervalIntegral.integral_of_le (by norm_num),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by linarith) hR_half),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

private lemma intervalIntegrable_abs_le_mul (R : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun y : ℝ ↦ (if |y| ≤ R then (1 : ℝ) else 0) * g y)
      volume (-1 / 2) (1 / 2) := by
  have heq : (fun y : ℝ ↦ (if |y| ≤ R then (1 : ℝ) else 0) * g y) =
      (Set.Icc (-R) R).indicator g := by
    ext y
    by_cases hy : |y| ≤ R
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim), one_mul,
        Set.indicator_of_mem (abs_le.mp hy)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), zero_mul,
        Set.indicator_of_notMem (fun h ↦ hy (abs_le.mpr h))]
  rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact ((hg.continuousOn (s := Set.Icc (-1 / 2) (1 / 2))).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).indicator measurableSet_Icc

theorem integral_indicator_Icc_abs_mul_cos {R : ℝ} (hR : 0 < R) (hR_half : R ≤ 1 / 2)
    (ξ : ℝ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (if |x| ≤ R then (1 : ℝ) else 0) * Real.cos (ξ * x)) =
      2 * R * unnormSinc (ξ * R) := by
  rw [intervalIntegral_indicator_Icc hR hR_half]
  by_cases hξ : ξ = 0
  · simp [hξ]; ring
  · rw [intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) hξ, integral_cos,
      smul_eq_mul, mul_neg, Real.sin_neg, unnormSinc_of_ne_zero (mul_ne_zero hξ hR.ne')]
    field_simp; ring

theorem integral_indicator_Icc_abs_mul_sin {R : ℝ} (hR : 0 < R) (hR_half : R ≤ 1 / 2)
    (ξ : ℝ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (if |x| ≤ R then (1 : ℝ) else 0) * Real.sin (ξ * x)) = 0 := by
  rw [intervalIntegral_indicator_Icc hR hR_half]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t) hξ, integral_sin,
      smul_eq_mul, mul_neg, Real.cos_neg, sub_self, mul_zero]

private lemma indicator_max_abs_eq (R a b x y : ℝ) :
    (if max |x| |y| ≤ R then a + b else 0) =
      (a + b) * (if |x| ≤ R then (1 : ℝ) else 0) * (if |y| ≤ R then (1 : ℝ) else 0) := by
  by_cases hx : |x| ≤ R <;> by_cases hy : |y| ≤ R <;> simp [max_le_iff, hx, hy]

theorem torus2_fourier_cos_integral {R : ℝ} (hR : 0 < R) (hR_half : R ≤ 1 / 2)
    (a b : ℝ) (k₁ k₂ : ℤ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (if max |x| |y| ≤ R then a + b else 0) *
        Real.cos (2 * Real.pi * ((k₁ : ℝ) * x + (k₂ : ℝ) * y))) =
      (2 * R) ^ 2 * (a + b) * unnormSinc (2 * Real.pi * (k₁ : ℝ) * R) *
        unnormSinc (2 * Real.pi * (k₂ : ℝ) * R) := by
  have hinner : ∀ x : ℝ,
      (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (if max |x| |y| ≤ R then a + b else 0) *
          Real.cos (2 * Real.pi * ((k₁ : ℝ) * x + (k₂ : ℝ) * y))) =
        (a + b) * (2 * R * unnormSinc (2 * Real.pi * (k₂ : ℝ) * R)) *
          ((if |x| ≤ R then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * (k₁ : ℝ) * x)) := by
    intro x
    have hsplit : ∀ y : ℝ,
        (if max |x| |y| ≤ R then a + b else 0) *
            Real.cos (2 * Real.pi * ((k₁ : ℝ) * x + (k₂ : ℝ) * y)) =
          ((a + b) * (if |x| ≤ R then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * (k₁ : ℝ) * x)) *
            ((if |y| ≤ R then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * (k₂ : ℝ) * y)) -
          ((a + b) * (if |x| ≤ R then (1 : ℝ) else 0) * Real.sin (2 * Real.pi * (k₁ : ℝ) * x)) *
            ((if |y| ≤ R then (1 : ℝ) else 0) * Real.sin (2 * Real.pi * (k₂ : ℝ) * y)) := by
      intro y
      rw [indicator_max_abs_eq,
        show 2 * Real.pi * ((k₁ : ℝ) * x + (k₂ : ℝ) * y) =
          2 * Real.pi * (k₁ : ℝ) * x + 2 * Real.pi * (k₂ : ℝ) * y by ring, Real.cos_add]
      ring
    simp_rw [hsplit]
    have hint1 := intervalIntegrable_abs_le_mul R
      (g := fun y ↦ Real.cos (2 * Real.pi * (k₂ : ℝ) * y)) (by fun_prop)
    have hint2 := intervalIntegrable_abs_le_mul R
      (g := fun y ↦ Real.sin (2 * Real.pi * (k₂ : ℝ) * y)) (by fun_prop)
    rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_indicator_Icc_abs_mul_cos hR hR_half (2 * Real.pi * (k₂ : ℝ)),
      integral_indicator_Icc_abs_mul_sin hR hR_half (2 * Real.pi * (k₂ : ℝ))]
    ring
  simp_rw [hinner, intervalIntegral.integral_const_mul,
    integral_indicator_Icc_abs_mul_cos hR hR_half (2 * Real.pi * (k₁ : ℝ))]
  ring

theorem torus2_fourier_sin_integral {R : ℝ} (hR : 0 < R) (hR_half : R ≤ 1 / 2)
    (a b : ℝ) (k₁ k₂ : ℤ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (if max |x| |y| ≤ R then a + b else 0) *
        Real.sin (2 * Real.pi * ((k₁ : ℝ) * x + (k₂ : ℝ) * y))) = 0 := by
  have hinner : ∀ x : ℝ,
      (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (if max |x| |y| ≤ R then a + b else 0) *
          Real.sin (2 * Real.pi * ((k₁ : ℝ) * x + (k₂ : ℝ) * y))) =
        (a + b) * (2 * R * unnormSinc (2 * Real.pi * (k₂ : ℝ) * R)) *
          ((if |x| ≤ R then (1 : ℝ) else 0) * Real.sin (2 * Real.pi * (k₁ : ℝ) * x)) := by
    intro x
    have hsplit : ∀ y : ℝ,
        (if max |x| |y| ≤ R then a + b else 0) *
            Real.sin (2 * Real.pi * ((k₁ : ℝ) * x + (k₂ : ℝ) * y)) =
          ((a + b) * (if |x| ≤ R then (1 : ℝ) else 0) * Real.sin (2 * Real.pi * (k₁ : ℝ) * x)) *
            ((if |y| ≤ R then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * (k₂ : ℝ) * y)) +
          ((a + b) * (if |x| ≤ R then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * (k₁ : ℝ) * x)) *
            ((if |y| ≤ R then (1 : ℝ) else 0) * Real.sin (2 * Real.pi * (k₂ : ℝ) * y)) := by
      intro y
      rw [indicator_max_abs_eq,
        show 2 * Real.pi * ((k₁ : ℝ) * x + (k₂ : ℝ) * y) =
          2 * Real.pi * (k₁ : ℝ) * x + 2 * Real.pi * (k₂ : ℝ) * y by ring, Real.sin_add]
      ring
    simp_rw [hsplit]
    have hint1 := intervalIntegrable_abs_le_mul R
      (g := fun y ↦ Real.cos (2 * Real.pi * (k₂ : ℝ) * y)) (by fun_prop)
    have hint2 := intervalIntegrable_abs_le_mul R
      (g := fun y ↦ Real.sin (2 * Real.pi * (k₂ : ℝ) * y)) (by fun_prop)
    rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_indicator_Icc_abs_mul_cos hR hR_half (2 * Real.pi * (k₂ : ℝ)),
      integral_indicator_Icc_abs_mul_sin hR hR_half (2 * Real.pi * (k₂ : ℝ))]
    ring
  simp_rw [hinner, intervalIntegral.integral_const_mul,
    integral_indicator_Icc_abs_mul_sin hR hR_half (2 * Real.pi * (k₁ : ℝ)), mul_zero]

theorem torus2_mu_in_integral {R : ℝ} (hR : 0 < R) (hR_half : R ≤ 1 / 2) (a : ℝ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      if max |x| |y| ≤ R then a else 0) = a * (2 * R) ^ 2 := by
  have h := torus2_fourier_cos_integral hR hR_half a 0 0 0
  simpa [mul_comm] using h

/-- Reduction of `eq:plus_cond1` (for `d = 2` at `k = (0, 1)`) to `eq:plus_cond2` /
`eq:AngryLeaf` (`main.tex:1449-1462`, `1391`). -/
theorem eq_plus_cond1_iff_eq_plus_cond2 {R a b : ℝ} (hR : 0 < R)
    (hsinc : 1 + unnormSinc (2 * Real.pi * R) ≠ 0) :
    (2 * R) ^ 2 * (a + b) * unnormSinc (2 * Real.pi * (0 : ℤ) * R) *
        unnormSinc (2 * Real.pi * (1 : ℤ) * R) = (2 * R) ^ 2 * (a - b) ↔
      b = a * (1 - unnormSinc (2 * Real.pi * R)) / (1 + unnormSinc (2 * Real.pi * R)) := by
  simp only [Int.cast_zero, mul_zero, zero_mul, unnormSinc_zero, mul_one, Int.cast_one]
  have hR2 : (2 * R) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  rw [eq_div_iff hsinc]
  constructor
  · intro h
    have h1 : (a + b) * unnormSinc (2 * Real.pi * R) = a - b := mul_left_cancel₀ hR2 (by linarith)
    linarith
  · intro h
    have h1 : (a + b) * unnormSinc (2 * Real.pi * R) = a - b := by linarith
    calc (2 * R) ^ 2 * (a + b) * unnormSinc (2 * Real.pi * R)
        = (2 * R) ^ 2 * ((a + b) * unnormSinc (2 * Real.pi * R)) := by ring
      _ = (2 * R) ^ 2 * (a - b) := by rw [h1]

theorem one_add_unnormSinc_two_pi_mul_inv_ne_zero :
    1 + unnormSinc (2 * Real.pi * (1 / (2 * Real.pi))) ≠ 0 := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have h1 : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp
  rw [h1, unnormSinc_of_ne_zero one_ne_zero, div_one]
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

end Papers.arxiv_2608_11321
