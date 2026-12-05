module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "An RDT based approach to
   large deviations of Wishart and Wigner matrices spectral edges", arXiv:2606.25501,
   https://arxiv.org/abs/2606.25501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25501.Ensembles
public import PaperLib.Probability.RandomMatrix.GordonComparison
public import PaperLib.Probability.RandomMatrix.GaussianNormLaplace
public import Mathlib.Topology.MetricSpace.Cover

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Matrix-Net Comparisons, Slepian–Gordon Theorems, and Chi-Norm Bounds

Under standard Lean axioms, this module establishes the entry second-moment identities for
`stdGaussianMatrix`, the compiled Slepian and Gordon Gaussian comparison theorems (together with
the `2 × 2` diagonal-variance counterexample for the diagonal-only Gordon hypothesis typo), the
shared symmetric `η`-net Slepian and Gordon comparison bridges on `Matrix (Fin m) (Fin n) ℝ`,
and exact non-asymptotic and asymptotic Euclidean-norm bounds for standard Gaussian vectors
(including the finite-`(m, n)` Davidson–Szarek lower bound `√m - √n ≤ 𝔼[‖g_m‖₂] - 𝔼[‖g_n‖₂]`).

## Main declarations

* `Papers.arxiv_2606_25501.integral_sq_apply_stdGaussianMatrix`,
  `Papers.arxiv_2606_25501.integral_mul_apply_stdGaussianMatrix_of_ne`:
  entry second-moment and orthogonality identities (`(eq:amat1)`).
* `Papers.arxiv_2606_25501.slepian_min_le_and_max_ge`,
  `Papers.arxiv_2606_25501.slepian_comp_min_le_and_max_ge`,
  `Papers.arxiv_2606_25501.gordon_min_max_le_and_max_min_ge`,
  `Papers.arxiv_2606_25501.slepian_from_gordon_remark`,
  `Papers.arxiv_2606_25501.counterexample_thm_minGordonpos1_diag_only`,
  `Papers.arxiv_2606_25501.gordon_comp_min_max_le`,
  `Papers.arxiv_2606_25501.gordon_comp_max_min_ge`:
  Slepian and Gordon comparison theorems in the paper's compiled formulations and the square
  `2 × 2` counterexample for the diagonal-only typo in `\label{thm:minGordonpos1}`.
* `Papers.arxiv_2606_25501.matrixNetSlepian_integral_le`,
  `Papers.arxiv_2606_25501.matrixNetSlepian_exp_le`,
  `Papers.arxiv_2606_25501.matrixNetGordon_integral_ge`,
  `Papers.arxiv_2606_25501.matrixNetGordon_exp_neg_le`:
  reusable Gaussian matrix-net Slepian and Gordon comparison bridges.
* `Papers.arxiv_2606_25501.integral_norm_chi_eq_gamma`,
  `Papers.arxiv_2606_25501.integral_norm_chi_le_sqrt`,
  `Papers.arxiv_2606_25501.tendsto_inv_sqrt_mul_integral_norm_chi`,
  `Papers.arxiv_2606_25501.sqrt_sub_sqrt_le_integral_norm_chi_sub`:
  Gamma moment identity, Jensen upper bound, proportional-regime limit, and finite-`(m, n)`
  Davidson–Szarek lower bound for Gaussian Euclidean norms.

## Source correspondence

* Stojnic, M. (2026), *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, `arXiv:2606.25501`:
  - Section 2 (`(eq:amat1)`): `integral_sq_apply_stdGaussianMatrix`,
    `integral_mul_apply_stdGaussianMatrix_of_ne`.
  - Section 2.1:
    `slepian_min_le_and_max_ge`, `slepian_comp_min_le_and_max_ge`.
  - Section 2.2 (`\label{thm:minGordonpos1}`, Remark in Section 2.2):
    `gordon_min_max_le_and_max_min_ge`, `slepian_from_gordon_remark`,
    `gordon_comp_min_max_le`, `gordon_comp_max_min_ge`.

## Formalization Notes

* Theorem 5 writes item 1 as `𝔼(X_{ii}²) = 𝔼(Y_{ii}²)` rather than
  `𝔼(X_{ij}²) = 𝔼(Y_{ij}²)` for all `1 ≤ i ≤ n, 1 ≤ j ≤ m`. Even on a square `2 × 2` index set,
  weakening item 1 to diagonal indices `i = j` refutes both inequalities
  (`counterexample_thm_minGordonpos1_diag_only`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_25501

/-! ### 1. Standard Gaussian matrix entry moments and 1D tail helpers -/

section EntryMoments

/-- Measurable equivalence identifying `Matrix (Fin m) (Fin n) ℝ` with `Fin m × Fin n → ℝ`. -/
def entryMeasurableEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ᵐ (Fin m × Fin n → ℝ) where
  toFun G p := G p.1 p.2
  invFun x := Matrix.of fun i j ↦ x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  measurable_invFun := by
    change Measurable fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j); fun_prop

/-- Every entry of `stdGaussianMatrix m n` has pushforward law `gaussianReal 0 1`. -/
theorem map_apply_stdGaussianMatrix (m n : ℕ) (i : Fin m) (j : Fin n) :
    (stdGaussianMatrix m n).map (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) = gaussianReal 0 1 := by
  simpa [stdGaussianMatrix_def] using map_apply_matrixNormalMeasure
    (0 : Matrix (Fin m) (Fin n) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one i j

/-- Diagonal second-moment identity (`(eq:amat1)`): `𝔼[A_{ij}²] = 1` under `stdGaussianMatrix`. -/
theorem integral_sq_apply_stdGaussianMatrix (m n : ℕ) (i : Fin m) (j : Fin n) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ, (A i j) ^ 2 ∂(stdGaussianMatrix m n) = 1 := by
  have h : ∫ x : ℝ, x ^ 2 ∂((stdGaussianMatrix m n).map fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) =
      ∫ A : Matrix (Fin m) (Fin n) ℝ, (A i j) ^ 2 ∂(stdGaussianMatrix m n) :=
    integral_map (Matrix.measurable_apply.aemeasurable) (by fun_prop)
  rw [map_apply_stdGaussianMatrix m n i j] at h
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  have hid : ∫ x : ℝ, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hsq : ∫ x : ℝ, (id ^ 2) x ∂gaussianReal 0 1 = 1 := by
    rw [hid] at hvar; simpa using hvar
  exact h.symm.trans hsq

/-- Off-diagonal entry orthogonality (`(eq:amat1)`): `𝔼[A_{ij} A_{kl}] = 0` for
`(i, j) ≠ (k, l)`. -/
theorem integral_mul_apply_stdGaussianMatrix_of_ne (m n : ℕ) {i k : Fin m} {j l : Fin n}
    (hne : (i, j) ≠ (k, l)) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ, A i j * A k l ∂(stdGaussianMatrix m n) = 0 := by
  have hmp := measurePreserving_entry_stdGaussianMatrix m n
  let p : Fin m × Fin n := (i, j)
  let q : Fin m × Fin n := (k, l)
  have hcomp : ∫ x : Fin m × Fin n → ℝ, x p * x q ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ A : Matrix (Fin m) (Fin n) ℝ, A i j * A k l ∂(stdGaussianMatrix m n) := by
    have heq := hmp.integral_comp (entryMeasurableEquiv m n).measurableEmbedding
      (fun x : Fin m × Fin n → ℝ ↦ x p * x q)
    simpa [entryMeasurableEquiv, p, q] using heq.symm
  rw [← hcomp]
  have hindep : IndepFun (fun x : Fin m × Fin n → ℝ ↦ x p) (fun x : Fin m × Fin n → ℝ ↦ x q)
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hne
  have hint_p : AEStronglyMeasurable (fun x : Fin m × Fin n → ℝ ↦ x p)
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) :=
    (measurable_pi_apply p).aestronglyMeasurable
  have hint_q : AEStronglyMeasurable (fun x : Fin m × Fin n → ℝ ↦ x q)
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) :=
    (measurable_pi_apply q).aestronglyMeasurable
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hindep hint_p hint_q]
  have hp0 : ∫ x : Fin m × Fin n → ℝ, x p ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = 0 := by
    have hmp_p := measurePreserving_eval (fun _ : Fin m × Fin n ↦ gaussianReal 0 1) p
    have h : ∫ z : ℝ, z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).map (fun x ↦ x p)) =
        ∫ x : Fin m × Fin n → ℝ, x p ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
      integral_map hmp_p.measurable.aemeasurable (by fun_prop)
    rw [hmp_p.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  rw [hp0, zero_mul]

/-- Every open nonempty interval has strictly positive `gaussianReal 0 1` measure. -/
theorem gaussianReal_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Ioo a b) := by
  have h := gaussianReal_preimage_Ioo_pos 0 one_ne_zero (EReal.coe_lt_coe_iff.mpr hab)
  rwa [EReal.preimage_coe_Ioo] at h

/-- Quantitative exponential lower bound on the upper tail `gaussianReal 0 1 (Ici t)`. -/
theorem gaussianReal_real_Ici_ge_exp (t : ℝ) :
    Real.exp (-((|t| + 1) ^ 2 / 2 + 2)) ≤ (gaussianReal 0 1).real (Ici t) := by
  let a : ℝ := |t|
  have hsub : Icc a (a + 1) ⊆ Ici t := fun x hx ↦ (le_abs_self t).trans hx.1
  have hpi_le : √(2 * π) ≤ Real.exp 2 := by
    have h1 : 2 * π ≤ 9 := by linarith [Real.pi_le_four]
    have h9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : √(2 * π) ≤ 3 := (Real.sqrt_le_sqrt h1).trans_eq h9
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 1
      have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact h2.trans h3
  have hpdf_ge : ∀ x ∈ Icc a (a + 1),
      Real.exp (-((a + 1) ^ 2 / 2 + 2)) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hx_sq : x ^ 2 ≤ (a + 1) ^ 2 := by nlinarith [hx.1, hx.2, abs_nonneg t]
    have hexp_le : Real.exp (-(a + 1) ^ 2 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv_ge : Real.exp (-2) ≤ (√(2 * π))⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos 2) (by positivity)]
      exact hpi_le
    calc Real.exp (-((a + 1) ^ 2 / 2 + 2))
        = Real.exp (-2) * Real.exp (-(a + 1) ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul hinv_ge hexp_le (Real.exp_pos _).le (by positivity)
  have hint : IntegrableOn (gaussianPDFReal 0 1) (Icc a (a + 1)) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hvol : ∫ x in Icc a (a + 1), gaussianPDFReal 0 1 x =
      (gaussianReal 0 1).real (Icc a (a + 1)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, measureReal_def,
      withDensity_apply _ measurableSet_Icc, gaussianPDF_def,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x)]
  have hconst : ∫ _ in Icc a (a + 1), Real.exp (-((a + 1) ^ 2 / 2 + 2)) =
      Real.exp (-((a + 1) ^ 2 + 4) / 2) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
      one_smul]
    congr 1; ring
  have hmono : Real.exp (-((a + 1) ^ 2 + 4) / 2) ≤
      ∫ x in Icc a (a + 1), gaussianPDFReal 0 1 x := by
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Icc hpdf_ge
  have hrew : -((a + 1) ^ 2 / 2 + 2) = -((a + 1) ^ 2 + 4) / 2 := by ring
  rw [hrew]
  exact (hmono.trans_eq hvol).trans (measureReal_mono hsub (measure_ne_top _ _))

end EntryMoments

/-! ### 2. Compiled Slepian and Gordon Gaussian comparison theorems and counterexample -/

section SlepianGordonTheorems

/-- Slepian's inequality for centered finite Gaussian families: under equal diagonal variances
`𝔼[X_i²] = 𝔼[Y_i²]` and off-diagonal covariance domination `𝔼[X_i X_l] ≤ 𝔼[Y_i Y_l]` for `i ≠ l`,
both `𝔼[min_i X_i] ≤ 𝔼[min_i Y_i]` and `𝔼[max_i Y_i] ≤ 𝔼[max_i X_i]` hold. -/
theorem slepian_min_le_and_max_ge {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I]
    [Fintype ι₁] [Fintype ι₂] (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i l, i ≠ l → ∑ a : ι₁, A i a * A l a ≤ ∑ b : ι₂, B i b * B l b) :
    (∫ x : ι₁ → ℝ, (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ∑ a : ι₁, A i a * x a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ y : ι₂ → ℝ, (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ∑ b : ι₂, B i b * y b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) ∧
    (∫ y : ι₂ → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ b : ι₂, B i b * y b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ x : ι₁ → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ a : ι₁, A i a * x a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)) := by
  have hcov_all : ∀ i l, ∑ a : ι₁, A i a * A l a ≤ ∑ b : ι₂, B i b * B l b := fun i l ↦ by
    by_cases hil : i = l
    · subst hil; simp_rw [← sq]; exact (hdiag i).le
    · exact hcov i l hil
  exact ⟨integral_inf_le_of_slepian A B hdiag hcov_all,
    integral_sup_ge_of_slepian A B hdiag hcov_all⟩

/-- Slepian's monotone-composition corollary: under the covariance hypotheses of
`slepian_min_le_and_max_ge` and `Monotone ψ`, both `𝔼[min_i ψ(X_i)] ≤ 𝔼[min_i ψ(Y_i)]` and
`𝔼[max_i ψ(Y_i)] ≤ 𝔼[max_i ψ(X_i)]` hold. -/
theorem slepian_comp_min_le_and_max_ge {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I]
    [Fintype ι₁] [Fintype ι₂] (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i l, i ≠ l → ∑ a : ι₁, A i a * A l a ≤ ∑ b : ι₂, B i b * B l b)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hX_inf : Integrable (fun x : ι₁ → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ψ (∑ a : ι₁, A i a * x a))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1))
    (hY_inf : Integrable (fun y : ι₂ → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ψ (∑ b : ι₂, B i b * y b))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1))
    (hX_sup : Integrable (fun x : ι₁ → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ψ (∑ a : ι₁, A i a * x a))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1))
    (hY_sup : Integrable (fun y : ι₂ → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ψ (∑ b : ι₂, B i b * y b))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) :
    (∫ x : ι₁ → ℝ, (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ψ (∑ a : ι₁, A i a * x a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ y : ι₂ → ℝ, (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ψ (∑ b : ι₂, B i b * y b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) ∧
    (∫ y : ι₂ → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ψ (∑ b : ι₂, B i b * y b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ x : ι₁ → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ψ (∑ a : ι₁, A i a * x a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)) := by
  have hcov_all : ∀ i l, ∑ a : ι₁, A i a * A l a ≤ ∑ b : ι₂, B i b * B l b := fun i l ↦ by
    by_cases hil : i = l
    · subst hil; simp_rw [← sq]; exact (hdiag i).le
    · exact hcov i l hil
  exact ⟨integral_inf_comp_le_of_slepian A B hdiag hcov_all hψ hX_inf hY_inf,
    integral_sup_comp_ge_of_slepian A B hdiag hcov_all hψ hX_sup hY_sup⟩

/-- Gordon's min-max Gaussian comparison theorem with full entrywise variance equality
`𝔼[X_{ij}²] = 𝔼[Y_{ij}²]`: both `𝔼[min_i max_j X_{ij}] ≤ 𝔼[min_i max_j Y_{ij}]` and
`𝔼[max_i min_j Y_{ij}] ≤ 𝔼[max_i min_j X_{ij}]` hold. -/
theorem gordon_min_max_le_and_max_min_ge {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b) :
    (∫ x : ι₁ → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, A i j a * x a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ y : ι₂ → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, B i j b * y b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) ∧
    (∫ y : ι₂ → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, B i j b * y b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ x : ι₁ → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, A i j a * x a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)) :=
  ⟨integral_inf_sup_le_of_gordon A B hdiag hsame hdiff,
    integral_sup_inf_ge_of_gordon A B hdiag hsame hdiff⟩

/-- Slepian's inequality for `max_j` is the singleton-row (`I = Unit`) specialization of
Gordon's `min_i max_j` inequality with `(Y, X)` swapped. -/
theorem slepian_from_gordon_remark {J ι₁ ι₂ : Type*} [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂] (A : J → ι₁ → ℝ) (B : J → ι₂ → ℝ)
    (hdiag : ∀ j, ∑ a : ι₁, A j a ^ 2 = ∑ b : ι₂, B j b ^ 2)
    (hcov : ∀ j l, j ≠ l → ∑ a : ι₁, A j a * A l a ≤ ∑ b : ι₂, B j b * B l b) :
    ∫ y : ι₂ → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, B j b * y b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ x : ι₁ → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, A j a * x a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  have hsame : ∀ (_ : Unit) (j l : J), ∑ a : ι₁, A j a * A l a ≤ ∑ b : ι₂, B j b * B l b :=
    fun _ j l ↦ by
      by_cases hjl : j = l
      · subst hjl; simp_rw [← sq]; exact (hdiag j).le
      · exact hcov j l hjl
  have hg := (gordon_min_max_le_and_max_min_ge (I := Unit) (J := J)
    (fun _ ↦ B) (fun _ ↦ A) (fun _ j ↦ (hdiag j).symm) hsame
    (fun i l _ _ hil ↦ absurd (Subsingleton.elim i l) hil)).1
  simpa using hg

/-- Gordon's monotone-composition corollary: for `Monotone ψ`,
`𝔼[min_i max_j ψ(X_{ij})] ≤ 𝔼[min_i max_j ψ(Y_{ij})]`. -/
theorem gordon_comp_min_max_le {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hX : Integrable (fun x : ι₁ → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ψ (∑ a : ι₁, A i j a * x a))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1))
    (hY : Integrable (fun y : ι₂ → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ψ (∑ b : ι₂, B i j b * y b))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) :
    ∫ x : ι₁ → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ψ (∑ a : ι₁, A i j a * x a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ y : ι₂ → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ψ (∑ b : ι₂, B i j b * y b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
  integral_inf_sup_comp_le_of_gordon A B hdiag hsame hdiff hψ hX hY

/-- Gordon's antitone-composition corollary: for `Antitone ψ`,
`𝔼[max_i min_j ψ(Y_{ij})] ≤ 𝔼[max_i min_j ψ(X_{ij})]`. -/
theorem gordon_comp_max_min_ge {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    {ψ : ℝ → ℝ} (hψ : Antitone ψ)
    (hY : Integrable (fun y : ι₂ → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (∑ b : ι₂, B i j b * y b))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1))
    (hX : Integrable (fun x : ι₁ → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (∑ a : ι₁, A i j a * x a))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)) :
    ∫ y : ι₂ → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (∑ b : ι₂, B i j b * y b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ x : ι₁ → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (∑ a : ι₁, A i j a * x a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) :=
  integral_sup_inf_comp_ge_of_gordon_antitone A B hdiag hsame hdiff hψ hX hY

/-- Square `2 × 2` counterexample showing that the full entrywise variance equality hypothesis
in Gordon's min-max comparison theorem cannot be weakened to diagonal indices `i = j`:
there exist `2 × 2` centered Gaussian arrays `X` and `Y` satisfying `𝔼[X_{ii}²] = 𝔼[Y_{ii}²]`
for all `i ∈ Fin 2`, `𝔼[Y_{ij} Y_{il}] ≤ 𝔼[X_{ij} X_{il}]` for all `i, j, l`, and
`𝔼[X_{ij} X_{lk}] ≤ 𝔼[Y_{ij} Y_{lk}]` for all `i ≠ l` and `j, k`, yet
`𝔼[min_i max_j Y_{ij}] < 𝔼[min_i max_j X_{ij}]`. -/
theorem counterexample_thm_minGordonpos1_diag_only :
    ∃ (A B : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ i : Fin 2, ∑ a : Fin 2, A i i a ^ 2 = ∑ b : Fin 2, B i i b ^ 2) ∧
      (∀ i j l : Fin 2, ∑ b : Fin 2, B i j b * B i l b ≤ ∑ a : Fin 2, A i j a * A i l a) ∧
      (∀ i l j k : Fin 2, i ≠ l →
        ∑ a : Fin 2, A i j a * A l k a ≤ ∑ b : Fin 2, B i j b * B l k b) ∧
      (∫ y : Fin 2 → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ b : Fin 2, B i j b * y b)
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) <
        ∫ x : Fin 2 → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 2, A i j a * x a)
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) := by
  let A : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j a ↦ if i ≠ j ∧ a = i then 1 else 0
  let B : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [A, B]
  · intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [A, B]
  · intro i l j k hil
    fin_cases i <;> fin_cases l <;> simp_all [A, B]
  · have hB0 : (fun y : Fin 2 → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ b : Fin 2, B i j b * y b) =
        fun _ ↦ 0 := funext fun y ↦ by
      simp [B]
    let fA : (Fin 2 → ℝ) → ℝ := fun x ↦
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 2, A i j a * x a
    have hfA_eq : ∀ x : Fin 2 → ℝ, fA x = min (max 0 (x 0)) (max (x 1) 0) := fun x ↦ by
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      simp [fA, huniv, A]
    have hfA_nn : ∀ x : Fin 2 → ℝ, 0 ≤ fA x := fun x ↦ by
      rw [hfA_eq]; exact le_min (le_max_left 0 _) (le_max_right _ 0)
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    have hfA_int : Integrable fA μ := by
      have hdom : Integrable (fun x : Fin 2 → ℝ ↦ |x 0| + |x 1|) μ :=
        (((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).integrable_comp
          (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
            (integrable_abs_gaussianReal 0 1)).add
        (((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1).integrable_comp
          (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
            (integrable_abs_gaussianReal 0 1))
      refine hdom.mono' (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
        Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by
          fun_prop).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hfA_nn x), hfA_eq]
      exact (min_le_left _ _).trans
        ((max_le (abs_nonneg _) (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _)))
    let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Ioo (1 : ℝ) 2
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hS_pos : 0 < μ.real S := by
      rw [measureReal_def]
      refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
      rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
      exact fun _ _ ↦ (gaussianReal_Ioo_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hge_one : ∀ x ∈ S, (1 : ℝ) ≤ fA x := fun x hx ↦ by
      simp only [S, mem_univ_pi, mem_Ioo] at hx
      rw [hfA_eq]
      exact le_min (le_trans (hx 0).1.le (le_max_right 0 (x 0)))
        (le_trans (hx 1).1.le (le_max_left (x 1) 0))
    have hint_pos : 0 < ∫ x, fA x ∂μ := by
      calc (0 : ℝ) < 1 * μ.real S := by positivity
        _ = ∫ _ in S, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in S, fA x ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              hfA_int.integrableOn hS_meas hge_one
        _ ≤ ∫ x, fA x ∂μ := setIntegral_le_integral hfA_int (ae_of_all _ hfA_nn)
    rw [hB0, integral_zero]
    exact hint_pos

end SlepianGordonTheorems

/-! ### 3. Sphere nets and Gaussian matrix-net Slepian and Gordon bridges -/

section MatrixNetBridges

/-- Symmetric `η`-cover of the Euclidean unit sphere `Metric.sphere 0 1 ⊆ ℝ^d` (`0 < d`,
`0 < η`). -/
theorem exists_symm_finset_isCover_sphere {d : ℕ} (hd : 0 < d) {η : ℝ≥0} (hη0 : 0 < η) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin d)),
      (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) U ∧
      U.Nonempty ∧ ∀ u ∈ U, -u ∈ U := by
  classical
  obtain ⟨U₀, hsub, hcov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) hη0.ne'
  refine ⟨U₀ ∪ U₀.image (-·), ?_, hcov.mono fun u hu ↦ Finset.mem_coe.mpr
      (Finset.mem_union_left _ hu), ?_, ?_⟩
  · intro u hu
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hu
    rcases hu with hu | ⟨u', hu', rfl⟩
    · exact hsub hu
    · simpa [Metric.mem_sphere] using hsub hu'
  · obtain ⟨u, hu, _⟩ := hcov.exists_norm_sub_le
      (by simp : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ Metric.sphere 0 1)
    exact ⟨u, Finset.mem_union_left _ hu⟩
  · intro u hu
    simp only [Finset.mem_union, Finset.mem_image] at hu ⊢
    rcases hu with hu | ⟨u', hu', rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
    · exact Or.inl (by simpa using hu')

/-- Entrywise expansion of `⟪y, A.toEuclideanLin x⟫` over `Fin m × Fin n`. -/
theorem inner_toEuclideanLin_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, A.toEuclideanLin x⟫ = ∑ q : Fin m × Fin n, (y q.1 * x q.2) * A q.1 q.2 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate expansion of the real inner product on `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_euclideanSpace_eq_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ = ∑ i : Fin d, u i * v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Euclidean norm of `WithLp.toLp 2 g`. -/
private lemma norm_toLp_eq_sqrt_sum_sq {d : ℕ} (g : Fin d → ℝ) :
    ‖WithLp.toLp 2 g‖ = √(∑ i : Fin d, g i ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma sqrt_sum_sq_le_sum_abs {d : Type*} [Fintype d] (v : d → ℝ) :
    √(∑ i : d, v i ^ 2) ≤ ∑ i : d, |v i| := by
  calc √(∑ i : d, v i ^ 2) = √(∑ i : d, |v i| ^ 2) := by simp [sq_abs]
    _ ≤ ∑ i : d, |v i| :=
      (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Cauchy–Schwarz bound `|∑ v_i g_i| ≤ √(∑ g_i²)` for unit vectors `‖v‖ = 1`. -/
theorem abs_sum_mul_le_sqrt_sum_sq {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (g : Fin d → ℝ) : |∑ i : Fin d, v i * g i| ≤ √(∑ i : Fin d, g i ^ 2) := by
  rw [← inner_euclideanSpace_eq_sum v (WithLp.toLp 2 g), ← norm_toLp_eq_sqrt_sum_sq g]
  simpa [hv] using abs_real_inner_le_norm v (WithLp.toLp 2 g)

/-- Bilinear bound `|⟪y, A x⟫| ≤ ‖A‖_op` on unit vectors. -/
theorem abs_inner_toEuclideanLin_le_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪y, A.toEuclideanLin x⟫| ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
  (abs_real_inner_le_norm y (A.toEuclideanLin x)).trans
    (by simpa [hx, hy] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x)

/-- Continuity of `A ↦ ‖A.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem continuous_opNorm_toEuclideanLin (m n : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A.toEuclideanLin.toContinuousLinearMap‖) := by
  let φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

/-- Entrywise `ℓ¹` upper bound on the Euclidean operator norm of `A`. -/
theorem opNorm_toEuclideanLin_le_sum_abs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  calc ‖A.toEuclideanLin.toContinuousLinearMap v‖
      = √(∑ i : Fin m, ((A *ᵥ v.ofLp) i) ^ 2) := by
        change ‖A.toEuclideanLin v‖ = _
        rw [EuclideanSpace.norm_eq]
        simp [Matrix.toLpLin_apply, sq_abs]
    _ ≤ ∑ i : Fin m, |(A *ᵥ v.ofLp) i| := sqrt_sum_sq_le_sum_abs _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j) (abs_nonneg _)
    _ = (∑ i : Fin m, ∑ j : Fin n, |A i j|) * ‖v‖ := by simp_rw [← Finset.sum_mul]

private lemma integrable_exp_mul_abs_gaussianReal (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-t * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * x)]

/-- Integrability of `exp (t * ∑_{i,j} |A_{ij}|)` under `stdGaussianMatrix m n`. -/
theorem integrable_exp_mul_sum_abs_stdGaussianMatrix (m n : ℕ) (t : ℝ) :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℝ ↦
        Real.exp (t * ∑ i : Fin m, ∑ j : Fin n, |A i j|))
      (stdGaussianMatrix m n) := by
  have hmp := measurePreserving_entry_stdGaussianMatrix m n
  have hprod : Integrable (fun x : Fin m × Fin n → ℝ ↦ ∏ p : Fin m × Fin n, Real.exp (t * |x p|))
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun _ x ↦ Real.exp (t * |x|))
      (fun _ ↦ integrable_exp_mul_abs_gaussianReal t)
  have hcont : Continuous (fun x : Fin m × Fin n → ℝ ↦
      ∏ p : Fin m × Fin n, Real.exp (t * |x p|)) :=
    continuous_finsetProd _ fun p _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_apply p)))
  refine ((hmp.integrable_comp hcont.aestronglyMeasurable).mpr hprod).congr
    (ae_of_all _ fun A ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← Real.exp_sum, Finset.mul_sum, Fintype.sum_prod_type]
  exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum])

/-- Integrability of `‖A‖_op` under `stdGaussianMatrix m n` for all `m, n`. -/
theorem integrable_opNorm_stdGaussianMatrix (m n : ℕ) :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℝ ↦
      ‖A.toEuclideanLin.toContinuousLinearMap‖) (stdGaussianMatrix m n) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
      rw [stdGaussianMatrix_def]
      exact ((memLp_apply_matrixNormalMeasure 0 1 1 i j 1).integrable le_rfl).abs).mono'
    (continuous_opNorm_toEuclideanLin m n).aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact opNorm_toEuclideanLin_le_sum_abs A

/-- Integrability of the Euclidean norm `√(∑_{i < k} g_i²)` under standard Gaussian product
measure. -/
theorem integrable_norm_chi (k : ℕ) :
    Integrable (fun g : Fin k → ℝ ↦ √(∑ i : Fin k, g i ^ 2))
      (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
  refine (integrable_exp_mul_sqrt_sum_sq_pi_gaussianReal k 1).mono'
    (Real.continuous_sqrt.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
  linarith [Real.add_one_le_exp (√(∑ i : Fin k, g i ^ 2))]

private lemma integral_exp_mul_pi_unit (t : ℝ) :
    ∫ u : Unit → ℝ, Real.exp (t * u ()) ∂(Measure.pi fun _ : Unit ↦ gaussianReal 0 1) =
      Real.exp (t ^ 2 / 2) := by
  have hmp := measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()
  have h := (integral_map (μ := Measure.pi fun _ : Unit ↦ gaussianReal 0 1)
    hmp.measurable.aemeasurable (f := fun z : ℝ ↦ Real.exp (t * z)) (by fun_prop)).symm
  rw [hmp.map_eq] at h; rw [h]
  change mgf (fun z : ℝ ↦ z) (gaussianReal 0 1) t = _
  rw [mgf_fun_id_gaussianReal]; simp

private lemma integral_eval_pi_unit :
    ∫ u : Unit → ℝ, u () ∂(Measure.pi fun _ : Unit ↦ gaussianReal 0 1) = 0 := by
  have hmp := measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()
  have h := (integral_map (μ := Measure.pi fun _ : Unit ↦ gaussianReal 0 1)
    hmp.measurable.aemeasurable (f := fun z : ℝ ↦ z) (by fun_prop)).symm
  rwa [hmp.map_eq, integral_id_gaussianReal] at h

private lemma sup'_comp_mono {I : Type*} (s : Finset I) (hs : s.Nonempty) {φ : ℝ → ℝ}
    (hφ : Monotone φ) (f : I → ℝ) : s.sup' hs (fun i ↦ φ (f i)) = φ (s.sup' hs f) := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ hφ (Finset.le_sup' f hi)) ?_
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
  exact heq ▸ Finset.le_sup' (fun i ↦ φ (f i)) hi₀

private lemma inf'_comp_mono {I : Type*} (s : Finset I) (hs : s.Nonempty) {φ : ℝ → ℝ}
    (hφ : Monotone φ) (f : I → ℝ) : s.inf' hs (fun i ↦ φ (f i)) = φ (s.inf' hs f) := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun i hi ↦ hφ (Finset.inf'_le f hi))
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs f
  exact heq ▸ Finset.inf'_le (fun i ↦ φ (f i)) hi₀

private lemma inf'_comp_anti {I : Type*} (s : Finset I) (hs : s.Nonempty) {φ : ℝ → ℝ}
    (hφ : Antitone φ) (f : I → ℝ) : s.inf' hs (fun i ↦ φ (f i)) = φ (s.sup' hs f) := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun i hi ↦ hφ (Finset.le_sup' f hi))
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
  exact heq ▸ Finset.inf'_le (fun i ↦ φ (f i)) hi₀

private lemma sup'_comp_anti {I : Type*} (s : Finset I) (hs : s.Nonempty) {φ : ℝ → ℝ}
    (hφ : Antitone φ) (f : I → ℝ) : s.sup' hs (fun i ↦ φ (f i)) = φ (s.inf' hs f) := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ hφ (Finset.inf'_le f hi)) ?_
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs f
  exact heq ▸ Finset.le_sup' (fun i ↦ φ (f i)) hi₀

/-- Every `η`-cover of the Euclidean unit sphere norms `g` up to a `(1 - η)` factor. -/
theorem exists_inner_ge_one_sub_mul_norm {d : ℕ} {η : ℝ≥0}
    {V : Finset (EuclideanSpace ℝ (Fin d))} (hV_ne : V.Nonempty)
    (hV_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) V)
    (g : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ V, (1 - (η : ℝ)) * ‖g‖ ≤ ⟪y, g⟫ := by
  by_cases hg : g = 0
  · obtain ⟨y, hy⟩ := hV_ne; exact ⟨y, hy, by simp [hg]⟩
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let y₀ : EuclideanSpace ℝ (Fin d) := ‖g‖⁻¹ • g
    have hy₀ : y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
    obtain ⟨y, hyV, hy_dist⟩ := hV_cov.exists_norm_sub_le hy₀
    have hy₀g : ⟪y₀, g⟫ = ‖g‖ := by
      dsimp only [y₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp [hg_pos.ne']
    have herr : ⟪y₀ - y, g⟫ ≤ (η : ℝ) * ‖g‖ :=
      (real_inner_le_norm (y₀ - y) g).trans (mul_le_mul_of_nonneg_right hy_dist hg_pos.le)
    rw [inner_sub_left, hy₀g] at herr
    exact ⟨y, hyV, by linarith⟩

/-- Additive splitting of integrals under standard Gaussian product measure on `ι₁ ⊕ ι₂`. -/
theorem integral_pi_sum_add {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : (ι₁ → ℝ) → ℝ) (g : (ι₂ → ℝ) → ℝ)
    (hf : Integrable f (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1))
    (hg : Integrable g (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) :
    ∫ z : ι₁ ⊕ ι₂ → ℝ, (f (fun i ↦ z (.inl i)) + g (fun j ↦ z (.inr j)))
        ∂(Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ gaussianReal 0 1) =
      (∫ x : ι₁ → ℝ, f x ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)) +
        ∫ y : ι₂ → ℝ, g y ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  let μ : Measure (ι₁ ⊕ ι₂ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hmp₁ : MeasurePreserving (fun z : ι₁ ⊕ ι₂ → ℝ ↦ fun i ↦ z (.inl i)) μ
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi _)
  have hmp₂ : MeasurePreserving (fun z : ι₁ ⊕ ι₂ → ℝ ↦ fun j ↦ z (.inr j)) μ
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
    measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi _)
  have h1 : Integrable (fun z : ι₁ ⊕ ι₂ → ℝ ↦ f (fun i ↦ z (.inl i))) μ :=
    hmp₁.integrable_comp_of_integrable hf
  have h2 : Integrable (fun z : ι₁ ⊕ ι₂ → ℝ ↦ g (fun j ↦ z (.inr j))) μ :=
    hmp₂.integrable_comp_of_integrable hg
  have hi1 : ∫ z : ι₁ ⊕ ι₂ → ℝ, f (fun i ↦ z (.inl i)) ∂μ =
      ∫ x : ι₁ → ℝ, f x ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
    have hae : AEStronglyMeasurable f
        (Measure.map (fun z : ι₁ ⊕ ι₂ → ℝ ↦ fun i ↦ z (.inl i)) μ) := by
      rw [hmp₁.map_eq]; exact hf.aestronglyMeasurable
    have h := (integral_map hmp₁.measurable.aemeasurable hae).symm
    rwa [hmp₁.map_eq] at h
  have hi2 : ∫ z : ι₁ ⊕ ι₂ → ℝ, g (fun j ↦ z (.inr j)) ∂μ =
      ∫ y : ι₂ → ℝ, g y ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
    have hae : AEStronglyMeasurable g
        (Measure.map (fun z : ι₁ ⊕ ι₂ → ℝ ↦ fun j ↦ z (.inr j)) μ) := by
      rw [hmp₂.map_eq]; exact hg.aestronglyMeasurable
    have h := (integral_map hmp₂.measurable.aemeasurable hae).symm
    rwa [hmp₂.map_eq] at h
  exact (integral_add h1 h2).trans (by rw [hi1, hi2])

/-- Integrability of `exp(a ‖g₁‖₂) * exp(b ‖g₂‖₂)` on `ι₁ ⊕ ι₂` for `0 ≤ a, b`. -/
theorem integrable_exp_mul_sqrt_sum_sq_pi_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun z : ι₁ ⊕ ι₂ → ℝ ↦
        Real.exp (a * √(∑ i : ι₁, z (.inl i) ^ 2)) *
          Real.exp (b * √(∑ j : ι₂, z (.inr j) ^ 2)))
      (Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ gaussianReal 0 1) := by
  let t : ℝ := max a b
  have hdom : Integrable (fun z : ι₁ ⊕ ι₂ → ℝ ↦ ∏ s : ι₁ ⊕ ι₂, Real.exp (t * |z s|))
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun _ x ↦ Real.exp (t * |x|))
      (fun _ ↦ integrable_exp_mul_abs_gaussianReal t)
  have hcont : Continuous (fun z : ι₁ ⊕ ι₂ → ℝ ↦
      Real.exp (a * √(∑ i : ι₁, z (.inl i) ^ 2)) *
        Real.exp (b * √(∑ j : ι₂, z (.inr j) ^ 2))) :=
    (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop)))).mul
      (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    ← Real.exp_add, ← Real.exp_sum, Fintype.sum_sum_type]
  refine Real.exp_le_exp.mpr ?_
  have hL1 : a * √(∑ i : ι₁, z (.inl i) ^ 2) ≤ ∑ i : ι₁, t * |z (.inl i)| := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs _) ha).trans
      (mul_le_mul_of_nonneg_right (le_max_left a b) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hL2 : b * √(∑ j : ι₂, z (.inr j) ^ 2) ≤ ∑ j : ι₂, t * |z (.inr j)| := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs _) hb).trans
      (mul_le_mul_of_nonneg_right (le_max_right a b) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  exact add_le_add hL1 hL2

/-- Integrability of any continuous functional dominated by `‖g₁‖₂ + ‖g₂‖₂`. -/
theorem integrable_sum_chi_add {m n : ℕ} (f : (Fin m ⊕ Fin n → ℝ) → ℝ)
    (hf_cont : Continuous f)
    (hf_bnd : ∀ z, |f z| ≤ √(∑ i : Fin m, z (.inl i) ^ 2) + √(∑ j : Fin n, z (.inr j) ^ 2)) :
    Integrable f (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hmp₁ : MeasurePreserving (fun z : Fin m ⊕ Fin n → ℝ ↦ fun i ↦ z (.inl i))
      (Measure.pi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi _)
  have hmp₂ : MeasurePreserving (fun z : Fin m ⊕ Fin n → ℝ ↦ fun j ↦ z (.inr j))
      (Measure.pi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi _)
  have hdom : Integrable (fun z : Fin m ⊕ Fin n → ℝ ↦
      √(∑ i : Fin m, z (.inl i) ^ 2) + √(∑ j : Fin n, z (.inr j) ^ 2))
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (hmp₁.integrable_comp_of_integrable (integrable_norm_chi m)).add
      (hmp₂.integrable_comp_of_integrable (integrable_norm_chi n))
  exact hdom.mono' hf_cont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf_bnd z)

private lemma integral_pi_sum_unit_add_matrix {m n : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → ℝ) (F_mat : (Fin m × Fin n → ℝ) → ℝ)
    (hF : ∀ A, F A = F_mat (fun q ↦ A q.1 q.2))
    (hF_int : Integrable F (stdGaussianMatrix m n)) :
    ∫ z : (Fin m × Fin n) ⊕ Unit → ℝ, (F_mat (fun q ↦ z (.inl q)) + z (.inr ()))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ A, F A ∂(stdGaussianMatrix m n) := by
  have hF_mat_int : Integrable F_mat (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) :=
    ((measurePreserving_of_pi_stdGaussianMatrix m n).integrable_comp_of_integrable hF_int).congr
      (ae_of_all _ fun w ↦ by dsimp only [Function.comp_apply]; rw [hF]; rfl)
  have hu_int : Integrable (fun u : Unit → ℝ ↦ u ())
      (Measure.pi fun _ : Unit ↦ gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()).integrable_comp
      continuous_id.aestronglyMeasurable).mpr ((memLp_id_gaussianReal 1).integrable le_rfl)
  rw [integral_pi_sum_add F_mat (fun u ↦ u ()) hF_mat_int hu_int, integral_eval_pi_unit, add_zero,
    ← (measurePreserving_entry_stdGaussianMatrix m n).integral_comp
      (entryMeasurableEquiv m n).measurableEmbedding F_mat]
  exact integral_congr_ae (ae_of_all _ fun A ↦ (hF A).symm)

private lemma integral_pi_sum_unit_exp_matrix {m n : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → ℝ) (F_mat : (Fin m × Fin n → ℝ) → ℝ) (s : ℝ)
    (hF : ∀ A, F A = F_mat (fun q ↦ A q.1 q.2)) :
    ∫ z : (Fin m × Fin n) ⊕ Unit → ℝ,
        Real.exp (s * F_mat (fun q ↦ z (.inl q))) * Real.exp (s * z (.inr ()))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∫ A, Real.exp (s * F A) ∂(stdGaussianMatrix m n)) * Real.exp (s ^ 2 / 2) := by
  rw [integral_pi_sum_mul (fun _ : (Fin m × Fin n) ⊕ Unit ↦ gaussianReal 0 1)
    (fun w ↦ Real.exp (s * F_mat w)) (fun u : Unit → ℝ ↦ Real.exp (s * u ())),
    integral_exp_mul_pi_unit s]
  congr 1
  rw [← (measurePreserving_entry_stdGaussianMatrix m n).integral_comp
    (entryMeasurableEquiv m n).measurableEmbedding (fun w ↦ Real.exp (s * F_mat w))]
  exact integral_congr_ae (ae_of_all _ fun A ↦ by dsimp only [entryMeasurableEquiv]; rw [hF A])

/-- Slepian expectation upper bound on `stdGaussianMatrix m n` with auxiliary scalar normal `g`. -/
theorem matrixNetSlepian_integral_le {m n : ℕ} {I ι : Type*} [Fintype I] [Nonempty I]
    [Fintype ι] (c : I → Fin m × Fin n → ℝ) (u : I → ι → ℝ)
    (hdiag : ∀ p : I, ∑ a : ι, u p a ^ 2 = ∑ q : Fin m × Fin n, c p q ^ 2 + 1)
    (hcov : ∀ p q : I, ∑ a : ι, u p a * u q a ≤ ∑ r : Fin m × Fin n, c p r * c q r + 1)
    (M : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (hM_eq : ∀ A, M A = Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q, c p q * A q.1 q.2)
    (hM_int : Integrable M (stdGaussianMatrix m n))
    {Φ : (ι → ℝ) → ℝ} (hΦ_int : Integrable Φ (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hU_int : Integrable (fun g : ι → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ a : ι, u p a * g a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hΦ_ge : ∀ g : ι → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ a : ι, u p a * g a) ≤ Φ g) :
    ∫ A, M A ∂(stdGaussianMatrix m n) ≤ ∫ g, Φ g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let C_G : I → (Fin m × Fin n) ⊕ Unit → ℝ := fun p ↦ Sum.elim (c p) (fun _ ↦ 1)
  have hdiag' (p : I) : ∑ a, u p a ^ 2 = ∑ b, C_G p b ^ 2 := by
    rw [hdiag p, Fintype.sum_sum_type]; simp [C_G]
  have hcov' (p q : I) : ∑ a, u p a * u q a ≤ ∑ b, C_G p b * C_G q b := by
    refine (hcov p q).trans_eq ?_; rw [Fintype.sum_sum_type]; simp [C_G]
  have hslep := integral_sup_ge_of_slepian u C_G hdiag' hcov'
  let M_mat : (Fin m × Fin n → ℝ) → ℝ := fun w ↦
    Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q, c p q * w q
  have hLHS_eq : ∫ z : (Fin m × Fin n) ⊕ Unit → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ b, C_G p b * z b)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = ∫ A, M A ∂(stdGaussianMatrix m n) := by
    have hrew : (fun z : (Fin m × Fin n) ⊕ Unit → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ b, C_G p b * z b) =
        fun z ↦ M_mat (fun q ↦ z (.inl q)) + z (.inr ()) := funext fun z ↦ by
      have h1 (p : I) : ∑ b, C_G p b * z b = (∑ q, c p q * z (.inl q)) + z (.inr ()) := by
        rw [Fintype.sum_sum_type]; simp [C_G]
      simp_rw [h1]
      exact sup'_comp_mono Finset.univ Finset.univ_nonempty
        (fun _ _ h ↦ add_le_add_left h _) _
    rw [hrew]; exact integral_pi_sum_unit_add_matrix M M_mat hM_eq hM_int
  exact (hLHS_eq.symm.trans_le hslep).trans (integral_mono hU_int hΦ_int hΦ_ge)

/-- Slepian exponential-moment upper bound on `stdGaussianMatrix m n` with `exp(-t²/2)` factor. -/
theorem matrixNetSlepian_exp_le {m n : ℕ} {I ι : Type*} [Fintype I] [Nonempty I]
    [Fintype ι] (c : I → Fin m × Fin n → ℝ) (u : I → ι → ℝ)
    (hdiag : ∀ p : I, ∑ a : ι, u p a ^ 2 = ∑ q : Fin m × Fin n, c p q ^ 2 + 1)
    (hcov : ∀ p q : I, ∑ a : ι, u p a * u q a ≤ ∑ r : Fin m × Fin n, c p r * c q r + 1)
    (M : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (hM_eq : ∀ A, M A = Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q, c p q * A q.1 q.2)
    {t : ℝ} (ht : 0 ≤ t)
    {Φ : (ι → ℝ) → ℝ} (hΦ_int : Integrable Φ (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hU_int : Integrable (fun g : ι → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ Real.exp (t * ∑ a : ι, u p a * g a))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hΦ_ge : ∀ g : ι → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ Real.exp (t * ∑ a : ι, u p a * g a)) ≤
        Φ g) :
    ∫ A, Real.exp (t * M A) ∂(stdGaussianMatrix m n) ≤
      Real.exp (-(t ^ 2 / 2)) * ∫ g, Φ g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let C_G : I → (Fin m × Fin n) ⊕ Unit → ℝ := fun p ↦ Sum.elim (c p) (fun _ ↦ 1)
  have hdiag' (p : I) : ∑ a, u p a ^ 2 = ∑ b, C_G p b ^ 2 := by
    rw [hdiag p, Fintype.sum_sum_type]; simp [C_G]
  have hcov' (p q : I) : ∑ a, u p a * u q a ≤ ∑ b, C_G p b * C_G q b := by
    refine (hcov p q).trans_eq ?_; rw [Fintype.sum_sum_type]; simp [C_G]
  have hslep := integral_sup_exp_ge_of_slepian u C_G hdiag' hcov' ht
  let M_mat : (Fin m × Fin n → ℝ) → ℝ := fun w ↦
    Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q, c p q * w q
  have hLHS_eq : ∫ z : (Fin m × Fin n) ⊕ Unit → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ Real.exp (t * ∑ b, C_G p b * z b))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∫ A, Real.exp (t * M A) ∂(stdGaussianMatrix m n)) * Real.exp (t ^ 2 / 2) := by
    have hrew : (fun z : (Fin m × Fin n) ⊕ Unit → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ Real.exp (t * ∑ b, C_G p b * z b)) =
        fun z ↦ Real.exp (t * M_mat (fun q ↦ z (.inl q))) * Real.exp (t * z (.inr ())) :=
      funext fun z ↦ by
        have h1 (p : I) : Real.exp (t * ∑ b, C_G p b * z b) =
            Real.exp (t * z (.inr ())) * Real.exp (t * ∑ q, c p q * z (.inl q)) := by
          rw [← Real.exp_add, Fintype.sum_sum_type]; congr 1; simp [C_G]; ring
        simp_rw [h1]
        rw [sup'_comp_mono Finset.univ Finset.univ_nonempty
          (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (Real.exp_pos _).le),
          sup'_comp_mono Finset.univ Finset.univ_nonempty
            (fun _ _ h ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)), mul_comm]
    rw [hrew]; exact integral_pi_sum_unit_exp_matrix M M_mat t hM_eq
  have hmul := mul_le_mul_of_nonneg_left
    ((hLHS_eq.symm.trans_le hslep).trans (integral_mono hU_int hΦ_int hΦ_ge))
    (Real.exp_pos (-(t ^ 2 / 2))).le
  rwa [show Real.exp (-(t ^ 2 / 2)) *
      ((∫ A, Real.exp (t * M A) ∂(stdGaussianMatrix m n)) * Real.exp (t ^ 2 / 2)) =
      ∫ A, Real.exp (t * M A) ∂(stdGaussianMatrix m n) by
    rw [← mul_assoc, mul_comm (Real.exp (-(t ^ 2 / 2))), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]] at hmul

/-- Gordon expectation lower bound on `stdGaussianMatrix m n` with auxiliary scalar normal `g`. -/
theorem matrixNetGordon_integral_ge {m n : ℕ} {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι]
    (c : I → J → Fin m × Fin n → ℝ) (u : I → J → ι → ℝ)
    (hdiag : ∀ i j, ∑ a : ι, u i j a ^ 2 = ∑ q : Fin m × Fin n, c i j q ^ 2 + 1)
    (hsame : ∀ i j l, ∑ q : Fin m × Fin n, c i j q * c i l q + 1 ≤ ∑ a : ι, u i j a * u i l a)
    (hdiff : ∀ i l j k, i ≠ l →
      ∑ a : ι, u i j a * u l k a ≤ ∑ q : Fin m × Fin n, c i j q * c l k q + 1)
    (F : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (hF_eq : ∀ A, F A = Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ q, c i j q * A q.1 q.2)
    (hF_int : Integrable F (stdGaussianMatrix m n))
    {Φ : (ι → ℝ) → ℝ} (hΦ_int : Integrable Φ (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hU_int : Integrable (fun g : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, u i j a * g a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hΦ_le : ∀ g : ι → ℝ, Φ g ≤ Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, u i j a * g a) :
    ∫ g, Φ g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤ ∫ A, F A ∂(stdGaussianMatrix m n) := by
  let C_G : I → J → (Fin m × Fin n) ⊕ Unit → ℝ := fun i j ↦ Sum.elim (c i j) (fun _ ↦ 1)
  have hdiag' (i : I) (j : J) : ∑ a, u i j a ^ 2 = ∑ b, C_G i j b ^ 2 := by
    rw [hdiag i j, Fintype.sum_sum_type]; simp [C_G]
  have hsame' (i : I) (j l : J) : ∑ b, C_G i j b * C_G i l b ≤ ∑ a, u i j a * u i l a := by
    refine le_trans (le_of_eq ?_) (hsame i j l); rw [Fintype.sum_sum_type]; simp [C_G]
  have hdiff' (i l : I) (j k : J) (hil : i ≠ l) :
      ∑ a, u i j a * u l k a ≤ ∑ b, C_G i j b * C_G l k b := by
    refine (hdiff i l j k hil).trans_eq ?_; rw [Fintype.sum_sum_type]; simp [C_G]
  have hgordon := integral_inf_sup_le_of_gordon u C_G hdiag' hsame' hdiff'
  let F_mat : (Fin m × Fin n → ℝ) → ℝ := fun w ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ q, c i j q * w q
  have hRHS_eq : ∫ z : (Fin m × Fin n) ⊕ Unit → ℝ,
      (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ b, C_G i j b * z b)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = ∫ A, F A ∂(stdGaussianMatrix m n) := by
    have hrew : (fun z : (Fin m × Fin n) ⊕ Unit → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ b, C_G i j b * z b) =
        fun z ↦ F_mat (fun q ↦ z (.inl q)) + z (.inr ()) := funext fun z ↦ by
      have h1 (i : I) (j : J) :
          ∑ b, C_G i j b * z b = (∑ q, c i j q * z (.inl q)) + z (.inr ()) := by
        rw [Fintype.sum_sum_type]; simp [C_G]
      have hrow (i : I) : (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦
          (∑ q, c i j q * z (.inl q)) + z (.inr ())) =
          (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ q, c i j q * z (.inl q)) +
            z (.inr ()) :=
        sup'_comp_mono Finset.univ Finset.univ_nonempty (fun _ _ h ↦ add_le_add_left h _) _
      simp_rw [h1, hrow]
      exact inf'_comp_mono Finset.univ Finset.univ_nonempty (fun _ _ h ↦ add_le_add_left h _) _
    rw [hrew]; exact integral_pi_sum_unit_add_matrix F F_mat hF_eq hF_int
  exact (integral_mono hΦ_int hU_int hΦ_le).trans (hgordon.trans_eq hRHS_eq)

/-- Gordon negative-exponential moment upper bound on `stdGaussianMatrix m n` with `exp(-t²/2)`
factor. -/
theorem matrixNetGordon_exp_neg_le {m n : ℕ} {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι]
    (c : I → J → Fin m × Fin n → ℝ) (u : I → J → ι → ℝ)
    (hdiag : ∀ i j, ∑ a : ι, u i j a ^ 2 = ∑ q : Fin m × Fin n, c i j q ^ 2 + 1)
    (hsame : ∀ i j l, ∑ q : Fin m × Fin n, c i j q * c i l q + 1 ≤ ∑ a : ι, u i j a * u i l a)
    (hdiff : ∀ i l j k, i ≠ l →
      ∑ a : ι, u i j a * u l k a ≤ ∑ q : Fin m × Fin n, c i j q * c l k q + 1)
    (F : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (hF_eq : ∀ A, F A = Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ q, c i j q * A q.1 q.2)
    {t : ℝ} (ht : 0 ≤ t)
    {Φ : (ι → ℝ) → ℝ} (hΦ_int : Integrable Φ (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hU_int : Integrable (fun g : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ Real.exp (-t * ∑ a : ι, u i j a * g a))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hΦ_ge : ∀ g : ι → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦
          Real.exp (-t * ∑ a : ι, u i j a * g a)) ≤ Φ g) :
    ∫ A, Real.exp (-t * F A) ∂(stdGaussianMatrix m n) ≤
      Real.exp (-(t ^ 2 / 2)) * ∫ g, Φ g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let C_G : I → J → (Fin m × Fin n) ⊕ Unit → ℝ := fun i j ↦ Sum.elim (c i j) (fun _ ↦ 1)
  have hdiag' (i : I) (j : J) : ∑ a, u i j a ^ 2 = ∑ b, C_G i j b ^ 2 := by
    rw [hdiag i j, Fintype.sum_sum_type]; simp [C_G]
  have hsame' (i : I) (j l : J) : ∑ b, C_G i j b * C_G i l b ≤ ∑ a, u i j a * u i l a := by
    refine le_trans (le_of_eq ?_) (hsame i j l); rw [Fintype.sum_sum_type]; simp [C_G]
  have hdiff' (i l : I) (j k : J) (hil : i ≠ l) :
      ∑ a, u i j a * u l k a ≤ ∑ b, C_G i j b * C_G l k b := by
    refine (hdiff i l j k hil).trans_eq ?_; rw [Fintype.sum_sum_type]; simp [C_G]
  have hgordon := integral_sup_inf_exp_neg_ge_of_gordon u C_G hdiag' hsame' hdiff' ht
  let F_mat : (Fin m × Fin n → ℝ) → ℝ := fun w ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ q, c i j q * w q
  have hLHS_eq : ∫ z : (Fin m × Fin n) ⊕ Unit → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ Real.exp (-t * ∑ b, C_G i j b * z b))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∫ A, Real.exp (-t * F A) ∂(stdGaussianMatrix m n)) * Real.exp (t ^ 2 / 2) := by
    have hanti : Antitone (fun u : ℝ ↦ Real.exp (-t * u)) :=
      fun a b hab ↦ Real.exp_le_exp.mpr (by nlinarith)
    have hrew : (fun z : (Fin m × Fin n) ⊕ Unit → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ Real.exp (-t * ∑ b, C_G i j b * z b)) =
        fun z ↦ Real.exp (-t * F_mat (fun q ↦ z (.inl q))) * Real.exp (-t * z (.inr ())) :=
      funext fun z ↦ by
        have h1 (i : I) (j : J) : Real.exp (-t * ∑ b, C_G i j b * z b) =
            Real.exp (-t * z (.inr ())) * Real.exp (-t * ∑ q, c i j q * z (.inl q)) := by
          rw [← Real.exp_add, Fintype.sum_sum_type]; congr 1; simp [C_G]; ring
        have hrow (i : I) : (Finset.univ.inf' Finset.univ_nonempty fun j : J ↦
            Real.exp (-t * z (.inr ())) * Real.exp (-t * ∑ q, c i j q * z (.inl q))) =
            Real.exp (-t * z (.inr ())) *
              Real.exp (-t * Finset.univ.sup' Finset.univ_nonempty fun j : J ↦
                ∑ q, c i j q * z (.inl q)) := by
          rw [inf'_comp_mono Finset.univ Finset.univ_nonempty
            (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (Real.exp_pos _).le),
            inf'_comp_anti Finset.univ Finset.univ_nonempty hanti]
        simp_rw [h1, hrow]
        rw [sup'_comp_mono Finset.univ Finset.univ_nonempty
          (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (Real.exp_pos _).le),
          sup'_comp_anti Finset.univ Finset.univ_nonempty hanti, mul_comm]
    rw [hrew]; simpa [neg_sq] using integral_pi_sum_unit_exp_matrix F F_mat (-t) hF_eq
  have hmul := mul_le_mul_of_nonneg_left
    ((hLHS_eq.symm.trans_le hgordon).trans (integral_mono hU_int hΦ_int hΦ_ge))
    (Real.exp_pos (-(t ^ 2 / 2))).le
  rwa [show Real.exp (-(t ^ 2 / 2)) *
      ((∫ A, Real.exp (-t * F A) ∂(stdGaussianMatrix m n)) * Real.exp (t ^ 2 / 2)) =
      ∫ A, Real.exp (-t * F A) ∂(stdGaussianMatrix m n) by
    rw [← mul_assoc, mul_comm (Real.exp (-(t ^ 2 / 2))), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]] at hmul

end MatrixNetBridges

/-! ### 4. Chi-norm Gamma formula, Jensen bound, limit, and Davidson–Szarek lower bound -/

section ChiNormBounds

/-- Exact Gamma formula for the expected Euclidean norm of a `k`-dimensional standard Gaussian
vector (`0 < k`): `𝔼[‖g‖₂] = √2 * Γ((k + 1) / 2) / Γ(k / 2)`. -/
theorem integral_norm_chi_eq_gamma {k : ℕ} (hk : 0 < k) :
    ∫ g : Fin k → ℝ, √(∑ i : Fin k, g i ^ 2) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) =
      √2 * Real.Gamma (((k : ℝ) + 1) / 2) / Real.Gamma ((k : ℝ) / 2) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmeas : Measurable (fun g : Fin k → ℝ ↦ ∑ i : Fin k, g i ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  have himap : ∫ x : ℝ, √x ∂((Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).map
      fun g : Fin k → ℝ ↦ ∑ i : Fin k, g i ^ 2) =
      ∫ g : Fin k → ℝ, √(∑ i : Fin k, g i ^ 2)
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
    integral_map hmeas.aemeasurable Real.continuous_sqrt.aestronglyMeasurable
  rw [← himap, map_sum_sq_pi_gaussianReal_one k, chiSquaredMeasure_eq_gammaMeasure hkR]
  have hcongr : ∫ x : ℝ, √x ∂gammaMeasure ((k : ℝ) / 2) (1 / 2) =
      ∫ x : ℝ, x ^ (1 / 2 : ℝ) ∂gammaMeasure ((k : ℝ) / 2) (1 / 2) :=
    integral_congr_ae ((ae_pos_gammaMeasure ((k : ℝ) / 2) (1 / 2)).mono fun x hx ↦
      Real.sqrt_eq_rpow x)
  rw [hcongr, integral_rpow_gammaMeasure (half_pos hkR) (by norm_num) (by linarith)]
  have hpow : ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) = √2 := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
      Real.sqrt_eq_rpow, one_div]
  rw [hpow, show (k : ℝ) / 2 + 1 / 2 = ((k : ℝ) + 1) / 2 by ring]

/-- The expected Euclidean norm of a `k`-dimensional standard Gaussian vector is at most `√k`. -/
theorem integral_norm_chi_le_sqrt (k : ℕ) :
    ∫ g : Fin k → ℝ, √(∑ i : Fin k, g i ^ 2) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) ≤
      √(k : ℝ) := by
  have h := integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace
    (1 : Matrix (Fin k) (Fin k) ℝ)
  have htr : ((1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1).trace = (k : ℝ) := by simp [Matrix.trace]
  have hfn : (fun g : Fin k → ℝ ↦
      ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin (WithLp.toLp 2 g)‖) =
      fun g : Fin k → ℝ ↦ √(∑ i : Fin k, g i ^ 2) := by
    funext g; rw [← norm_toLp_eq_sqrt_sum_sq g]; congr 1
    exact PiLp.ext fun i ↦ by simp
  rwa [htr, hfn] at h

/-- If `m n / n → α > 0`, then `n^{-1/2} * 𝔼[‖g‖₂] → √α` for `g ~ N(0, I_{m n})`. -/
theorem tendsto_inv_sqrt_mul_integral_norm_chi {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ *
        ∫ g : Fin (m n) → ℝ, √(∑ i : Fin (m n), g i ^ 2)
          ∂(Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1))
      atTop (𝓝 (√α)) := by
  let I_norm : ℕ → ℝ := fun k ↦
    ∫ g : Fin k → ℝ, √(∑ i : Fin k, g i ^ 2) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
  have hratio_tend : Tendsto (fun n : ℕ ↦ √((m n : ℝ) / n)) atTop (𝓝 (√α)) :=
    (Real.continuous_sqrt.tendsto α).comp hm
  have hm_top : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := by
    refine (hm.pos_mul_atTop hα tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp [hnR]
  rw [Metric.tendsto_atTop]; intro ε hε
  have hup_ev : ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ * I_norm (m n) < √α + ε := by
    filter_upwards [eventually_gt_atTop 0,
      hratio_tend (Iio_mem_nhds (by linarith : √α < √α + ε))] with n _ hlt
    have h1 := mul_le_mul_of_nonneg_left (integral_norm_chi_le_sqrt (m n))
      (by positivity : 0 ≤ (√(n : ℝ))⁻¹)
    have h2 : (√(n : ℝ))⁻¹ * √(m n : ℝ) = √((m n : ℝ) / n) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), inv_mul_eq_div]
    exact (h1.trans_eq h2).trans_lt hlt
  have hcont_delta : ContinuousAt (fun δ : ℝ ↦ √(1 - δ) * √α) 0 :=
    (Real.continuous_sqrt.comp
      (continuous_const.sub continuous_id)).continuousAt.mul continuousAt_const
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp (hcont_delta.preimage_mem_nhds
    (Ioi_mem_nhds (show √α - ε / 2 < √(1 - 0) * √α by simp; linarith)))
  let δ : ℝ := min (η / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_gt : √α - ε / 2 < √(1 - δ) * √α := hη (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (by linarith))
  let r : ℝ := -δ - Real.log (1 - δ)
  have hr_pos : 0 < r := by
    have hlog := Real.log_lt_sub_one_of_pos (sub_pos.mpr hδ1) (by linarith : 1 - δ ≠ 1)
    dsimp only [r]; linarith
  have hlo_tend : Tendsto (fun n : ℕ ↦
      √((1 - δ) * ((m n : ℝ) / n)) * (1 - Real.exp (-(m n : ℝ) * r / 2))) atTop
      (𝓝 (√((1 - δ) * α) * 1)) := by
    have h1 := (Real.continuous_sqrt.tendsto _).comp (hm.const_mul (1 - δ))
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(m n : ℝ) * r / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (hm_top.atTop_mul_const (half_pos hr_pos))).congr fun n ↦ by
          change -((m n : ℝ) * (r / 2)) = -(m n : ℝ) * r / 2; ring)
    exact h1.mul (by simpa using tendsto_const_nhds.sub hexp)
  have hlim_gt : √α - ε < √((1 - δ) * α) * 1 := by
    rw [mul_one, Real.sqrt_mul (sub_nonneg.mpr hδ1.le)]; linarith
  have hlo_ev : ∀ᶠ n : ℕ in atTop, √α - ε < (√(n : ℝ))⁻¹ * I_norm (m n) := by
    filter_upwards [eventually_gt_atTop 0, hm_top.eventually_gt_atTop 1,
      hlo_tend (Ioi_mem_nhds hlim_gt)] with n _ hm1 hlo_lt
    have hmR : (0 : ℝ) < m n := zero_lt_one.trans hm1
    let _ : IsProbabilityMeasure (chiSquaredMeasure (m n)) :=
      isProbabilityMeasure_chiSquaredMeasure hmR.le
    have hmeas : Measurable (fun g : Fin (m n) → ℝ ↦ ∑ i : Fin (m n), g i ^ 2) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
    have hchi_eq : I_norm (m n) = ∫ x : ℝ, √x ∂(chiSquaredMeasure (m n)) := by
      rw [← map_sum_sq_pi_gaussianReal_one (m n),
        integral_map hmeas.aemeasurable Real.continuous_sqrt.aestronglyMeasurable]
    have hchi_int : Integrable (fun x : ℝ ↦ √x) (chiSquaredMeasure (m n)) := by
      rw [← map_sum_sq_pi_gaussianReal_one (m n),
        integrable_map_measure Real.continuous_sqrt.aestronglyMeasurable hmeas.aemeasurable]
      exact integrable_norm_chi (m n)
    have htail := measureReal_chiSquaredMeasure_Iic_le_exp hmR hδ0 hδ1
    have hcompl : (chiSquaredMeasure (m n)).real (Ioi ((1 - δ) * (m n : ℝ))) =
        1 - (chiSquaredMeasure (m n)).real (Iic ((1 - δ) * (m n : ℝ))) := by
      rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    have hprob_ge : 1 - Real.exp (-(m n : ℝ) * r / 2) ≤
        (chiSquaredMeasure (m n)).real (Ioi ((1 - δ) * (m n : ℝ))) := by
      dsimp only [r] at *; linarith
    have hint_ge : √((1 - δ) * (m n : ℝ)) *
        (chiSquaredMeasure (m n)).real (Ioi ((1 - δ) * (m n : ℝ))) ≤ I_norm (m n) := by
      rw [hchi_eq]
      calc √((1 - δ) * (m n : ℝ)) *
            (chiSquaredMeasure (m n)).real (Ioi ((1 - δ) * (m n : ℝ)))
          = ∫ _ in Ioi ((1 - δ) * (m n : ℝ)), √((1 - δ) * (m n : ℝ))
              ∂(chiSquaredMeasure (m n)) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Ioi ((1 - δ) * (m n : ℝ)), √x ∂(chiSquaredMeasure (m n)) :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hchi_int.integrableOn
              measurableSet_Ioi fun x hx ↦ Real.sqrt_le_sqrt (le_of_lt hx)
        _ ≤ ∫ x : ℝ, √x ∂(chiSquaredMeasure (m n)) :=
            setIntegral_le_integral hchi_int (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
    have hsqrt_eq : (√(n : ℝ))⁻¹ * √((1 - δ) * (m n : ℝ)) = √((1 - δ) * ((m n : ℝ) / n)) := by
      rw [Real.sqrt_mul (sub_nonneg.mpr hδ1.le), Real.sqrt_mul (sub_nonneg.mpr hδ1.le),
        Real.sqrt_div (Nat.cast_nonneg _)]; ring
    have h_mul : (√(n : ℝ))⁻¹ * (√((1 - δ) * (m n : ℝ)) * (1 - Real.exp (-(m n : ℝ) * r / 2))) ≤
        (√(n : ℝ))⁻¹ * (√((1 - δ) * (m n : ℝ)) *
          (chiSquaredMeasure (m n)).real (Ioi ((1 - δ) * (m n : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hprob_ge (Real.sqrt_nonneg _))
        (inv_nonneg.mpr (Real.sqrt_nonneg n))
    rw [← mul_assoc, hsqrt_eq] at h_mul
    exact hlo_lt.trans_le
      (h_mul.trans (mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr (Real.sqrt_nonneg n))))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hup_ev.and hlo_ev)
  exact ⟨N, fun n hn ↦ by
    obtain ⟨h1, h2⟩ := hN n hn; rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

private lemma chi_norm_mul_succ {k : ℕ} (hk : 0 < k) :
    (∫ g : Fin k → ℝ, √(∑ i : Fin k, g i ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) *
      (∫ g : Fin (k + 1) → ℝ, √(∑ i : Fin (k + 1), g i ^ 2)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) = (k : ℝ) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 := integral_norm_chi_eq_gamma hk
  have h2 := integral_norm_chi_eq_gamma (Nat.succ_pos k)
  rw [h1, h2]
  have hG1 : Real.Gamma ((k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hkR)).ne'
  have hG2 : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk1_cast : (((k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) / 2 + 1 := by push_cast; ring
  have hstep : Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / 2) =
      ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) := by
    rw [hk1_cast, Real.Gamma_add_one (half_pos hkR).ne']
  rw [hstep, show ((k + 1 : ℕ) : ℝ) / 2 = ((k : ℝ) + 1) / 2 by push_cast; rfl]
  have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hG1, hG2]
  rw [hsq2]

private lemma chi_norm_add_two {k : ℕ} (hk : 0 < k) :
    ∫ g : Fin (k + 2) → ℝ, √(∑ i : Fin (k + 2), g i ^ 2)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (((k : ℝ) + 1) / k) *
        ∫ g : Fin k → ℝ, √(∑ i : Fin k, g i ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hkR : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hp1 := chi_norm_mul_succ hk
  have hp2 := chi_norm_mul_succ (Nat.succ_pos k)
  have hr1_pos : 0 < ∫ g : Fin (k + 1) → ℝ, √(∑ i : Fin (k + 1), g i ^ 2)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    rw [integral_norm_chi_eq_gamma (Nat.succ_pos k)]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.Gamma_pos_of_pos (by positivity)))
      (Real.Gamma_pos_of_pos (by positivity))
  apply mul_left_cancel₀ hr1_pos.ne'
  rw [hp2]; push_cast
  field_simp [hkR]
  linarith [hp1]

private lemma chi_norm_gt_barrier {m : ℕ} (hm : 0 < m) :
    √((m : ℝ) - 1 / 2 + 1 / (8 * (m : ℝ))) <
      ∫ g : Fin m → ℝ, √(∑ i : Fin m, g i ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  let r : ℕ → ℝ := fun d ↦
    ∫ g : Fin d → ℝ, √(∑ i : Fin d, g i ^ 2) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
  let b : ℕ → ℝ := fun d ↦ √((d : ℝ) - 1 / 2 + 1 / (8 * (d : ℝ)))
  have hb_pos : ∀ {d : ℕ}, 0 < d → 0 < b d := fun {d} hd ↦ by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    exact Real.sqrt_pos.mpr (by linarith [show (0 : ℝ) < 1 / (8 * (d : ℝ)) by positivity])
  have hstep : ∀ {d : ℕ}, 0 < d → r (d + 2) / b (d + 2) < r d / b d := fun {d} hd ↦ by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < d := by linarith
    have hr_pos : 0 < r d := by
      rw [show r d = _ from integral_norm_chi_eq_gamma hd]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.Gamma_pos_of_pos (by positivity)))
        (Real.Gamma_pos_of_pos (by positivity))
    have hb1 := hb_pos hd
    have hb2 := hb_pos (Nat.add_pos_left hd 2)
    rw [show r (d + 2) = (((d : ℝ) + 1) / d) * r d from chi_norm_add_two hd,
      div_lt_div_iff₀ hb2 hb1]
    have hlt_b : ((d : ℝ) + 1) / d * b d < b (d + 2) := by
      have hsq_lt : (((d : ℝ) + 1) / d * b d) ^ 2 < b (d + 2) ^ 2 := by
        dsimp only [b]
        have harg1 : 0 ≤ (d : ℝ) - 1 / 2 + 1 / (8 * (d : ℝ)) := by
          linarith [show (0 : ℝ) ≤ 1 / (8 * (d : ℝ)) by positivity]
        have harg2 : 0 ≤ ((d + 2 : ℕ) : ℝ) - 1 / 2 + 1 / (8 * ((d + 2 : ℕ) : ℝ)) := by
          push_cast; linarith [show (0 : ℝ) ≤ 1 / (8 * ((d : ℝ) + 2)) by positivity]
        rw [mul_pow, Real.sq_sqrt harg1, Real.sq_sqrt harg2, Nat.cast_add, Nat.cast_ofNat]
        have hdiff : ((d : ℝ) + 2 - 1 / 2 + 1 / (8 * ((d : ℝ) + 2))) -
            (((d : ℝ) + 1) / d) ^ 2 * ((d : ℝ) - 1 / 2 + 1 / (8 * (d : ℝ))) =
            (3 * (d : ℝ) - 2) / (8 * (d : ℝ) ^ 3 * ((d : ℝ) + 2)) := by
          field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 ≠ 0)]; ring
        have hpos : 0 < (3 * (d : ℝ) - 2) / (8 * (d : ℝ) ^ 3 * ((d : ℝ) + 2)) :=
          div_pos (by linarith) (by positivity)
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hb2.le hsq_lt
    nlinarith
  let q : ℕ → ℝ := fun j ↦ r (m + 2 * j) / b (m + 2 * j)
  have hq_anti : StrictAnti q := strictAnti_nat_of_succ_lt fun j ↦ by
    simpa [q, Nat.mul_succ, ← Nat.add_assoc] using hstep (Nat.add_pos_left hm (2 * j))
  have hq_tend : Tendsto q atTop (𝓝 1) := by
    have hm_tend : Tendsto (fun n : ℕ ↦ ((m + 2 * n : ℕ) : ℝ) / n) atTop (𝓝 2) := by
      have h1 : Tendsto (fun n : ℕ ↦ (m : ℝ) / n + 2) atTop (𝓝 (0 + 2)) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      push_cast; field_simp [hnR]
    have hr_lim := tendsto_inv_sqrt_mul_integral_norm_chi (m := fun n ↦ m + 2 * n) two_pos hm_tend
    have hb_lim : Tendsto (fun j : ℕ ↦ (√(j : ℝ))⁻¹ * b (m + 2 * j)) atTop (𝓝 (√2)) := by
      have h_in : Tendsto (fun j : ℕ ↦ (((m + 2 * j : ℕ) : ℝ) - 1 / 2 +
          1 / (8 * ((m + 2 * j : ℕ) : ℝ))) / j) atTop (𝓝 2) := by
        have hsub : Tendsto (fun j : ℕ ↦ ((m + 2 * j : ℕ) : ℝ) / j - (1 / 2 : ℝ) / j +
            1 / (8 * ((m + 2 * j : ℕ) : ℝ) * j)) atTop (𝓝 (2 - 0 + 0)) := by
          refine (hm_tend.sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).add ?_
          have htop : Tendsto (fun j : ℕ ↦ 8 * ((m + 2 * j : ℕ) : ℝ) * j) atTop atTop := by
            have hlin : Tendsto (fun j : ℕ ↦ ((m + 2 * j : ℕ) : ℝ)) atTop atTop :=
              tendsto_atTop_mono (fun j ↦ by push_cast; linarith)
                (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
            exact (hlin.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).atTop_mul_atTop₀
              tendsto_natCast_atTop_atTop
          exact tendsto_const_nhds.div_atTop htop
        rw [sub_zero, add_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with j hj
        have hjR : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
        ring
      have hsqrt_comp : Tendsto (fun j : ℕ ↦ √((((m + 2 * j : ℕ) : ℝ) - 1 / 2 +
          1 / (8 * ((m + 2 * j : ℕ) : ℝ))) / j)) atTop (𝓝 (√2)) :=
        (Real.continuous_sqrt.tendsto 2).comp h_in
      refine hsqrt_comp.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j _
      have hm_pos : 0 < m + 2 * j := Nat.add_pos_left hm (2 * j)
      have hnum_nn : 0 ≤ ((m + 2 * j : ℕ) : ℝ) - 1 / 2 + 1 / (8 * ((m + 2 * j : ℕ) : ℝ)) := by
        have : (1 : ℝ) ≤ (m + 2 * j : ℕ) := Nat.one_le_cast.mpr hm_pos
        linarith [show (0 : ℝ) ≤ 1 / (8 * ((m + 2 * j : ℕ) : ℝ)) by positivity]
      dsimp only [b]
      rw [Real.sqrt_div hnum_nn, div_eq_inv_mul]
    have hdiv := hr_lim.div hb_lim (Real.sqrt_pos.mpr two_pos).ne'
    rw [div_self (Real.sqrt_pos.mpr two_pos).ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hj_sq : (√(j : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)).ne'
    dsimp only [q, r]
    exact mul_div_mul_left _ _ hj_sq
  have h1_lt_q0 : 1 < q 0 := by
    by_contra hle
    push Not at hle
    have hlt1 : q 1 < 1 := (hq_anti Nat.zero_lt_one).trans_le hle
    have hev : ∀ᶠ j : ℕ in atTop, q 1 < q j :=
      hq_tend (Ioi_mem_nhds hlt1)
    obtain ⟨j, hj1, hj_gt⟩ := (eventually_gt_atTop 1 |>.and hev).exists
    exact lt_irrefl _ ((hq_anti hj1).trans hj_gt)
  have hb0_pos := hb_pos hm
  have hq0 : q 0 = r m / b m := by simp [q]
  rw [hq0, one_lt_div hb0_pos] at h1_lt_q0
  exact h1_lt_q0

/-- Finite-`(m, n)` Davidson–Szarek / Gordon lower bound (`1 ≤ n ≤ m`):
`√m - √n ≤ 𝔼[‖g_m‖₂] - 𝔼[‖g_n‖₂]`. -/
theorem sqrt_sub_sqrt_le_integral_norm_chi_sub {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    √(m : ℝ) - √(n : ℝ) ≤
      (∫ g₁ : Fin m → ℝ, √(∑ i : Fin m, g₁ i ^ 2)
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) -
        ∫ g₂ : Fin n → ℝ, √(∑ j : Fin n, g₂ j ^ 2)
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let r : ℕ → ℝ := fun k ↦
    ∫ g : Fin k → ℝ, √(∑ i : Fin k, g i ^ 2) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
  have hstep : ∀ {k : ℕ}, 0 < k → √((k + 1 : ℕ) : ℝ) - √(k : ℝ) ≤ r (k + 1) - r k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk_pos : (0 : ℝ) < k := by linarith
    have hprod : r k * r (k + 1) = (k : ℝ) := chi_norm_mul_succ hk
    let L : ℝ := √((k : ℝ) + 1 / 2 + 1 / (8 * ((k : ℝ) + 1)))
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
    have hr_gt : L < r (k + 1) := by
      have h := chi_norm_gt_barrier (Nat.succ_pos k)
      rwa [show √(((k + 1 : ℕ) : ℝ) - 1 / 2 + 1 / (8 * ((k + 1 : ℕ) : ℝ))) = L by
        dsimp only [L]; push_cast; ring_nf] at h
    have hrk : r k = (k : ℝ) / r (k + 1) := eq_div_of_mul_eq (hL_pos.trans hr_gt).ne' hprod
    have hdiv_le : (k : ℝ) / r (k + 1) ≤ (k : ℝ) / L :=
      div_le_div_of_nonneg_left hk_pos.le hL_pos hr_gt.le
    have hL_sq : L ^ 2 = (k : ℝ) + 1 / 2 + 1 / (8 * ((k : ℝ) + 1)) :=
      Real.sq_sqrt (by positivity)
    have hdiff_L : √((k : ℝ) + 1) - √(k : ℝ) ≤ L - (k : ℝ) / L := by
      have hsum_pos : 0 < √((k : ℝ) + 1) + √(k : ℝ) := by positivity
      have hrat : √((k : ℝ) + 1) - √(k : ℝ) = 1 / (√((k : ℝ) + 1) + √(k : ℝ)) := by
        rw [eq_div_iff hsum_pos.ne']
        calc (√((k : ℝ) + 1) - √(k : ℝ)) * (√((k : ℝ) + 1) + √(k : ℝ))
            = √((k : ℝ) + 1) ^ 2 - √(k : ℝ) ^ 2 := by ring
          _ = 1 := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le]; ring
      rw [hrat, div_le_iff₀ hsum_pos]
      have hnum : L - (k : ℝ) / L = (4 * (k : ℝ) + 5) / (8 * ((k : ℝ) + 1) * L) := by
        rw [eq_div_iff (by positivity : 8 * ((k : ℝ) + 1) * L ≠ 0)]
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        calc (L - (k : ℝ) / L) * (8 * ((k : ℝ) + 1) * L)
            = 8 * ((k : ℝ) + 1) * (L ^ 2 - (k : ℝ)) := by field_simp [hL_pos.ne']
          _ = 8 * ((k : ℝ) + 1) * (1 / 2 + 1 / (8 * ((k : ℝ) + 1))) := by rw [hL_sq]; ring_nf
          _ = 4 * (k : ℝ) + 5 := by field_simp [hk1_ne]; ring
      rw [hnum, div_mul_eq_mul_div, one_le_div (by positivity)]
      have hsq_k : (k : ℝ) + 1 / 2 - 1 / (8 * (k : ℝ)) < √((k : ℝ) + 1) * √(k : ℝ) := by
        have hk_prod : √((k : ℝ) + 1) * √(k : ℝ) = √(((k : ℝ) + 1) * k) :=
          (Real.sqrt_mul (by positivity) _).symm
        rw [hk_prod]
        refine Real.lt_sqrt_of_sq_lt ?_
        have hpoly : (((k : ℝ) + 1) * k) - ((k : ℝ) + 1 / 2 - 1 / (8 * (k : ℝ))) ^ 2 =
            (8 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 2) := by field_simp [hk_pos.ne']; ring
        have : 0 < (8 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 2) := div_pos (by linarith) (by positivity)
        linarith
      have hsum_sq : 4 * (k : ℝ) + 2 - 1 / (4 * (k : ℝ)) ≤
          (√((k : ℝ) + 1) + √(k : ℝ)) ^ 2 := by
        have expand : (√((k : ℝ) + 1) + √(k : ℝ)) ^ 2 =
            2 * (k : ℝ) + 1 + 2 * (√((k : ℝ) + 1) * √(k : ℝ)) := by
          calc (√((k : ℝ) + 1) + √(k : ℝ)) ^ 2
              = √((k : ℝ) + 1) ^ 2 + √(k : ℝ) ^ 2 + 2 * (√((k : ℝ) + 1) * √(k : ℝ)) := by ring
            _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le]; ring
        linear_combination 2 * hsq_k + expand.symm
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      have hcalc : 64 * ((k : ℝ) + 1) ^ 2 * L ^ 2 ≤
          (4 * (k : ℝ) + 5) ^ 2 * (√((k : ℝ) + 1) + √(k : ℝ)) ^ 2 := by
        calc 64 * ((k : ℝ) + 1) ^ 2 * L ^ 2
            = 64 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1 / 2 + 1 / (8 * ((k : ℝ) + 1))) := by
              rw [hL_sq]
          _ ≤ (4 * (k : ℝ) + 5) ^ 2 * (4 * (k : ℝ) + 2 - 1 / (4 * (k : ℝ))) := by
              have hdiff2 : (4 * (k : ℝ) + 5) ^ 2 * (4 * (k : ℝ) + 2 - 1 / (4 * (k : ℝ))) -
                  64 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1 / 2 + 1 / (8 * ((k : ℝ) + 1))) =
                  (128 * (k : ℝ) ^ 3 + 160 * (k : ℝ) ^ 2 - 25) / (4 * (k : ℝ)) := by
                field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
              have hpos2 : 0 ≤ (128 * (k : ℝ) ^ 3 + 160 * (k : ℝ) ^ 2 - 25) / (4 * (k : ℝ)) :=
                div_nonneg (by nlinarith [hk1]) (by positivity)
              linarith
          _ ≤ (4 * (k : ℝ) + 5) ^ 2 * (√((k : ℝ) + 1) + √(k : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      simpa only [mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num] using hcalc
    rw [Nat.cast_add, Nat.cast_one, hrk]
    linarith [hr_gt]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := hstep (Nat.add_pos_left hn d)
    have hadd : n + (d + 1) = (n + d) + 1 := (Nat.add_assoc n d 1).symm
    change √((n + (d + 1) : ℕ) : ℝ) - √(n : ℝ) ≤ r (n + (d + 1)) - r n
    have ih' : √((n + d : ℕ) : ℝ) - √(n : ℝ) ≤ r (n + d) - r n := ih (Nat.le_add_right n d)
    rw [hadd]
    linarith

end ChiNormBounds

/-! ### 5. Exponential integrability, tail positivity, and bilinear net sandwich -/

section WishartTailHelpers

/-- Exponential integrability of `exp (t * xiPlusSph m n A)` under `stdGaussianMatrix m n`. -/
theorem integrable_exp_mul_xiPlusSph (m n : ℕ) (t : ℝ) :
    Integrable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ Real.exp (t * xiPlusSph m n A))
      (stdGaussianMatrix m n) := by
  have hcont : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ Real.exp (t * xiPlusSph m n A)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_xiPlusSph m n))
  rcases le_total t 0 with ht | ht
  · refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (xiPlusSph_nonneg m n A))
  · refine (integrable_exp_mul_sum_abs_stdGaussianMatrix m n (t * (√(n : ℝ))⁻¹)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    rw [xiPlusSph_def, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (opNorm_toEuclideanLin_le_sum_abs A) (by positivity)

/-- Quantitative Gaussian tail lower bound on `P(u ≤ xiPlusSph m n A)` for `0 < m, 0 < n`. -/
theorem exp_neg_le_stdGaussianMatrix_xiPlusSph_Ici {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ℝ) :
    Real.exp (-((|u * √(n : ℝ)| + 1) ^ 2 / 2 + 2)) ≤
      (stdGaussianMatrix m n).real {A : Matrix (Fin m) (Fin n) ℝ | u ≤ xiPlusSph m n A} := by
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  let y₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  have hy₀ : ‖y₀‖ = 1 := by simp [y₀]
  have hsub : {A : Matrix (Fin m) (Fin n) ℝ | u * √(n : ℝ) ≤ A ⟨0, hm⟩ ⟨0, hn⟩} ⊆
      {A : Matrix (Fin m) (Fin n) ℝ | u ≤ xiPlusSph m n A} := by
    intro A hA
    have hinner : ⟪y₀, A.toEuclideanLin x₀⟫ = A ⟨0, hm⟩ ⟨0, hn⟩ := by
      rw [inner_toEuclideanLin_eq_sum]; simp [x₀, y₀, Fintype.sum_prod_type]
    have hle : A ⟨0, hm⟩ ⟨0, hn⟩ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
      rw [← hinner]; exact (le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm A hx₀ hy₀)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    change u ≤ (√(n : ℝ))⁻¹ * ‖A.toEuclideanLin.toContinuousLinearMap‖
    rw [← div_eq_inv_mul, le_div_iff₀ hsqrt_pos]
    exact hA.trans hle
  have hmeas_entry : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A ⟨0, hm⟩ ⟨0, hn⟩) := by
    fun_prop
  have hmeas : (stdGaussianMatrix m n)
      {A : Matrix (Fin m) (Fin n) ℝ | u * √(n : ℝ) ≤ A ⟨0, hm⟩ ⟨0, hn⟩} =
      (gaussianReal 0 1) (Set.Ici (u * √(n : ℝ))) := by
    rw [← map_apply_stdGaussianMatrix m n ⟨0, hm⟩ ⟨0, hn⟩,
      Measure.map_apply hmeas_entry measurableSet_Ici]
    rfl
  exact (gaussianReal_real_Ici_ge_exp (u * √(n : ℝ))).trans_eq
    (by simp only [measureReal_def, hmeas]) |>.trans
    (measureReal_mono hsub (measure_ne_top _ _))

/-- Positivity of `P(u ≤ xiPlusSph m n A)` for all `0 < m, 0 < n` and all `u : ℝ`. -/
theorem stdGaussianMatrix_xiPlusSph_Ici_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ℝ) :
    0 < (stdGaussianMatrix m n).real {A : Matrix (Fin m) (Fin n) ℝ | u ≤ xiPlusSph m n A} :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_le_stdGaussianMatrix_xiPlusSph_Ici hm hn u)

/-- Bilinear symmetric `η`-net sandwich for `√n * xiPlusSph m n A` when `η < 1/2`. -/
theorem xiPlusSph_net_sandwich {m n : ℕ} {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {U : Finset (EuclideanSpace ℝ (Fin n))} {V : Finset (EuclideanSpace ℝ (Fin m))}
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1)
    (hU_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) U)
    (hU_ne : U.Nonempty)
    (hV_sub : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1)
    (hV_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) V)
    (hV_ne : V.Nonempty) (hV_sym : ∀ y ∈ V, -y ∈ V)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    let M := (U ×ˢ V).sup' (hU_ne.product hV_ne) fun p ↦ ⟪p.2, A.toEuclideanLin p.1⟫
    (1 - 2 * (η : ℝ)) * ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ M ∧
      M ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p ↦ ⟪p.2, A.toEuclideanLin p.1⟫
  have hM_up : (U ×ˢ V).sup' (hU_ne.product hV_ne) f ≤ ‖T‖ :=
    Finset.sup'_le (hU_ne.product hV_ne) f fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact (le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm A
        (by simpa using hU_sub hp1) (by simpa using hV_sub hp2))
  have hM_abs : ∀ u ∈ (U : Set (EuclideanSpace ℝ (Fin n))),
      ∀ v ∈ (V : Set (EuclideanSpace ℝ (Fin m))),
      |Inner.inner ℝ v (T u)| ≤ (U ×ˢ V).sup' (hU_ne.product hV_ne) f := by
    intro u hu v hv
    have hu' : u ∈ U := Finset.mem_coe.mp hu
    have hv' : v ∈ V := Finset.mem_coe.mp hv
    dsimp only [T]; rw [LinearMap.coe_toContinuousLinearMap']
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hneg : f (u, -v) ≤ (U ×ˢ V).sup' (hU_ne.product hV_ne) f :=
        Finset.le_sup' f (Finset.mem_product.mpr ⟨hu', hV_sym v hv'⟩)
      dsimp only [f] at hneg; rw [inner_neg_left] at hneg; exact neg_le.mp hneg
    · have hpos : f (u, v) ≤ (U ×ˢ V).sup' (hU_ne.product hV_ne) f :=
        Finset.le_sup' f (Finset.mem_product.mpr ⟨hu', hv'⟩)
      exact hpos
  have hM0 : 0 ≤ (U ×ˢ V).sup' (hU_ne.product hV_ne) f := by
    obtain ⟨u, hu⟩ := hU_ne; obtain ⟨v, hv⟩ := hV_ne
    exact (abs_nonneg _).trans (hM_abs u (Finset.mem_coe.mpr hu) v (Finset.mem_coe.mpr hv))
  have hV_ball : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    hV_sub.trans Metric.sphere_subset_closedBall
  have hop := T.opNorm_le_of_isCover_sphere hη hM0 hV_ball hM_abs hU_cov hV_cov
  have hden : 0 < 1 - 2 * (η : ℝ) := by
    have : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
    linarith
  have hmul := mul_le_mul_of_nonneg_left hop hden.le
  rw [← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul] at hmul
  exact ⟨hmul, hM_up⟩

end WishartTailHelpers
end Papers.arxiv_2606_25501
