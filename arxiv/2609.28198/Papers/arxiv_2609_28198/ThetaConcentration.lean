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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_28198.Defs

import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
import PaperLib.Probability.RandomMatrix.QuadraticForm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2609_28198.Combinatorics
import Papers.arxiv_2609_28198.SquareHardEdge
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Coefficient Concentration for Conditional Linearization (Section 9.3)

Formalization of Lemma `lem:theta-concentration` from Section 9.3 of Christian E. Häggblom,
"Gaussian Critical-Threshold Instability in Real Phase Retrieval" (`arXiv:2609.28198`).

All proofs use standard Lean axioms.

## Main declarations

* Gaussian quadratic form moments: `integral_quadForm_stdGaussian`,
  `variance_quadForm_stdGaussian`, `integral_quadForm_sub_sq_stdGaussian`.
* Lipschitz contraction and Jensen bound: `abs_sqrt_one_add_sub_le`,
  `sq_integral_sqrt_one_add_quadForm_sub_le`.
* Measurability: `measurable_thetaCoeff`.
* Uniform `L²` concentration and vanishing variance of `thetaCoeff`:
  `theta_concentration_quantitative`, `theta_concentration`, `theta_variance_tendsto_zero`.
-/

public section

open scoped ENNReal Matrix ProbabilityTheory Real
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2609_28198

/-! ### 1. Gaussian Quadratic Form Moments -/

section GaussianQuadFormMoments

private noncomputable abbrev piStdGaussian (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ gaussianReal 0 1

private lemma memLp_four_eval_piStdGaussian (m : ℕ) (i : Fin m) :
    MemLp (fun x : Fin m → ℝ ↦ x i) 4 (piStdGaussian m) := by
  have hmp : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) (piStdGaussian m) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  simpa [Function.comp_def] using (memLp_id_gaussianReal 4).comp_measurePreserving hmp

private lemma integral_eval_piStdGaussian (m : ℕ) (i : Fin m) :
    ∫ x : Fin m → ℝ, x i ∂(piStdGaussian m) = 0 := by
  have hmp : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) (piStdGaussian m) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  have h := integral_map (μ := piStdGaussian m) (φ := fun x : Fin m → ℝ ↦ x i)
    (f := fun t : ℝ ↦ t) hmp.measurable.aemeasurable continuous_id.aestronglyMeasurable
  rw [hmp.map_eq] at h
  rw [← h]
  exact integral_id_gaussianReal

private lemma integral_eval_sq_piStdGaussian (m : ℕ) (i : Fin m) :
    ∫ x : Fin m → ℝ, x i ^ 2 ∂(piStdGaussian m) = 1 := by
  have hmp : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) (piStdGaussian m) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  have h := integral_map (μ := piStdGaussian m) (φ := fun x : Fin m → ℝ ↦ x i)
    (f := fun t : ℝ ↦ t ^ 2) hmp.measurable.aemeasurable
    (continuous_pow 2).aestronglyMeasurable
  rw [hmp.map_eq] at h
  rw [← h]
  simpa using integral_sq_gaussianReal (0 : ℝ) (1 : NNReal)

private lemma integral_eval_pow_four_piStdGaussian (m : ℕ) (i : Fin m) :
    ∫ x : Fin m → ℝ, x i ^ 4 ∂(piStdGaussian m) = 3 := by
  have hmp : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) (piStdGaussian m) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  have h := integral_map (μ := piStdGaussian m) (φ := fun x : Fin m → ℝ ↦ x i)
    (f := fun t : ℝ ↦ t ^ 4) hmp.measurable.aemeasurable
    (continuous_pow 4).aestronglyMeasurable
  rw [hmp.map_eq] at h
  rw [← h]
  simpa using integral_sub_pow_four_gaussianReal (0 : ℝ) (1 : NNReal)

private lemma continuous_quadForm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (B *ᵥ z.ofLp)) := by
  have hcoord : ∀ i : Fin m, Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) :=
    fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

private lemma memLp_two_quadForm_piStdGaussian {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    MemLp (fun x : Fin m → ℝ ↦ x ⬝ᵥ (B *ᵥ x)) 2 (piStdGaussian m) := by
  have hprod : ∀ i j : Fin m, MemLp (fun x : Fin m → ℝ ↦ B i j * (x i * x j)) 2
      (piStdGaussian m) := by
    intro i j
    have hi : MemLp (fun x : Fin m → ℝ ↦ x i) 4 (piStdGaussian m) :=
      memLp_four_eval_piStdGaussian m i
    have hj : MemLp (fun x : Fin m → ℝ ↦ x j) 4 (piStdGaussian m) :=
      memLp_four_eval_piStdGaussian m j
    have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
    have hmul : MemLp (fun x : Fin m → ℝ ↦ x i * x j) 2 (piStdGaussian m) :=
      hi.fun_mul hj
    exact hmul.const_mul (B i j)
  have hsum : MemLp (fun x : Fin m → ℝ ↦ ∑ i : Fin m, ∑ j : Fin m, B i j * (x i * x j)) 2
      (piStdGaussian m) :=
    memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ hprod i j
  refine hsum.ae_eq (.of_forall fun x ↦ ?_)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma memLp_two_quadForm_stdGaussian {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (B *ᵥ z.ofLp)) 2
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  rw [← map_pi_eq_stdGaussian, memLp_map_measure_iff
    (continuous_quadForm B).aestronglyMeasurable
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable]
  exact memLp_two_quadForm_piStdGaussian B

/-- Expectation of a quadratic form under the standard Gaussian measure on `ℝ^m`:
`E_z[zᵀ B z] = tr(B)`. -/
theorem integral_quadForm_stdGaussian {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin m), z.ofLp ⬝ᵥ (B *ᵥ z.ofLp)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) = B.trace := by
  rw [← map_pi_eq_stdGaussian, integral_map
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable
    (continuous_quadForm B).aestronglyMeasurable]
  change ∫ x : Fin m → ℝ, x ⬝ᵥ (B *ᵥ x) ∂(piStdGaussian m) = B.trace
  have hindep : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) ↦ x i) (piStdGaussian m) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmem2 : ∀ i : Fin m, MemLp (fun x : Fin m → ℝ ↦ x i) 2 (piStdGaussian m) :=
    fun i ↦ (memLp_four_eval_piStdGaussian m i).mono_exponent (by norm_num)
  have hint_prod : ∀ i j : Fin m,
      Integrable (fun x : Fin m → ℝ ↦ x i * x j) (piStdGaussian m) :=
    fun i j ↦ (hmem2 i).integrable_mul (hmem2 j)
  have hEq : (fun x : Fin m → ℝ ↦ x ⬝ᵥ (B *ᵥ x)) =
      fun x ↦ ∑ i : Fin m, ∑ j : Fin m, B i j * (x i * x j) := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hEq, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint_prod i j).const_mul (B i j)]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint_prod i j).const_mul (B i j),
    Finset.sum_eq_single i]
  · rw [integral_const_mul]
    simp_rw [← sq]
    rw [integral_eval_sq_piStdGaussian m i, mul_one]
  · intro j _ hji
    rw [integral_const_mul,
      (hindep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
        (hmem2 i).aestronglyMeasurable (hmem2 j).aestronglyMeasurable,
      integral_eval_piStdGaussian m i, zero_mul, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Variance of a symmetric quadratic form under the standard Gaussian measure on `ℝ^m`:
`Var_z(zᵀ B z) = 2 tr(B²)`. -/
theorem variance_quadForm_stdGaussian {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm) :
    Var[fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (B *ᵥ z.ofLp);
      stdGaussian (EuclideanSpace ℝ (Fin m))] = 2 * (B * B).trace := by
  rw [← map_pi_eq_stdGaussian, variance_map
    (continuous_quadForm B).measurable.aemeasurable
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable]
  change Var[fun x : Fin m → ℝ ↦ x ⬝ᵥ (B *ᵥ x); piStdGaussian m] = 2 * (B * B).trace
  have hindep : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) ↦ x i) (piStdGaussian m) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hvar := variance_dotProduct_mulVec_eq
    (Y := fun (i : Fin m) (x : Fin m → ℝ) ↦ x i) (s := 1) (m4 := 3)
    hindep (memLp_four_eval_piStdGaussian m) (integral_eval_piStdGaussian m)
    (integral_eval_sq_piStdGaussian m) (integral_eval_pow_four_piStdGaussian m) hB
  rw [hvar]
  have htr : (B * B).trace = ∑ i : Fin m, ∑ j : Fin m, B i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : B j i = B i j := by
      have := congrFun (congrFun hB.eq i) j
      simpa [Matrix.transpose_apply] using this
    rw [hji, sq]
  rw [htr]
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, B i j ^ 2 =
      (∑ i : Fin m, B i i ^ 2) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, B i j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ B i j ^ 2) (Finset.mem_univ i)).symm
  rw [hsplit]
  ring

/-- Second moment of a shifted symmetric Gaussian quadratic form:
`E_z[(zᵀ B z - a)²] = 2 tr(B²) + (tr(B) - a)²`. -/
theorem integral_quadForm_sub_sq_stdGaussian {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) (a : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin m), (z.ofLp ⬝ᵥ (B *ᵥ z.ofLp) - a) ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      2 * (B * B).trace + (B.trace - a) ^ 2 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin m))
  let Q : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ z.ofLp ⬝ᵥ (B *ᵥ z.ofLp)
  have hQ2 : MemLp Q 2 μ := memLp_two_quadForm_stdGaussian B
  have hQ_int : Integrable Q μ := hQ2.integrable one_le_two
  have hQsq_int : Integrable (fun z ↦ Q z ^ 2) μ := hQ2.integrable_sq
  have hvar : Var[Q; μ] = (∫ z, Q z ^ 2 ∂μ) - (∫ z, Q z ∂μ) ^ 2 := variance_eq_sub hQ2
  have hmean : ∫ z, Q z ∂μ = B.trace := integral_quadForm_stdGaussian B
  have hV : Var[Q; μ] = 2 * (B * B).trace := variance_quadForm_stdGaussian hB
  rw [hV, hmean] at hvar
  have hsq : ∫ z, Q z ^ 2 ∂μ = 2 * (B * B).trace + B.trace ^ 2 := by linarith
  have hexpand : (fun z ↦ (Q z - a) ^ 2) = fun z ↦ (Q z ^ 2 - (2 * a) * Q z) + a ^ 2 := by
    ext z; ring
  have h1 : Integrable (fun z ↦ Q z ^ 2 - (2 * a) * Q z) μ :=
    hQsq_int.sub (hQ_int.const_mul (2 * a))
  change ∫ z, (Q z - a) ^ 2 ∂μ = _
  rw [hexpand, integral_add h1 (integrable_const _),
    integral_sub hQsq_int (hQ_int.const_mul (2 * a)), integral_const_mul, integral_const,
    probReal_univ, one_smul, hsq, hmean]
  ring

end GaussianQuadFormMoments

/-! ### 2. Lipschitz Contraction of `√(1 + x)` and Jensen Bound -/

section LipschitzAndJensen

/-- The map `x ↦ √(1 + x)` is `1/2`-Lipschitz on `[0, ∞)`. -/
theorem abs_sqrt_one_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt (1 + x) - Real.sqrt (1 + y)| ≤ (1 / 2 : ℝ) * |x - y| := by
  have hx1 : 1 ≤ Real.sqrt (1 + x) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
  have hy1 : 1 ≤ Real.sqrt (1 + y) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + y) := Real.sqrt_le_sqrt (by linarith)
  have hsum : 2 ≤ Real.sqrt (1 + x) + Real.sqrt (1 + y) := by linarith
  have hdiff : (Real.sqrt (1 + x) - Real.sqrt (1 + y)) *
      (Real.sqrt (1 + x) + Real.sqrt (1 + y)) = x - y := by
    have hsqx : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
    have hsqy : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
    nlinarith
  have habs : |Real.sqrt (1 + x) - Real.sqrt (1 + y)| *
      (Real.sqrt (1 + x) + Real.sqrt (1 + y)) = |x - y| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (1 + x) + Real.sqrt (1 + y) by linarith),
      ← abs_mul, hdiff]
  nlinarith [abs_nonneg (Real.sqrt (1 + x) - Real.sqrt (1 + y))]

/-- Conditional Jensen plus `1/2`-Lipschitz bound for `E_z[√(1 + zᵀ B z)]` when `B` is
positive semidefinite and `0 ≤ a`. -/
theorem sq_integral_sqrt_one_add_quadForm_sub_le {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    ((∫ z : EuclideanSpace ℝ (Fin m), Real.sqrt (1 + z.ofLp ⬝ᵥ (B *ᵥ z.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) - Real.sqrt (1 + a)) ^ 2 ≤
      (1 / 4 : ℝ) * (2 * (B * B).trace + (B.trace - a) ^ 2) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin m))
  let Q : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ z.ofLp ⬝ᵥ (B *ᵥ z.ofLp)
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ Real.sqrt (1 + Q z) - Real.sqrt (1 + a)
  have hB_symm : B.IsSymm := hB.isHermitian
  have hQ_nonneg : ∀ z : EuclideanSpace ℝ (Fin m), 0 ≤ Q z := fun z ↦ by
    simpa [Q, star_trivial] using hB.dotProduct_mulVec_nonneg z.ofLp
  have hlip : ∀ z : EuclideanSpace ℝ (Fin m), |f z| ≤ (1 / 2 : ℝ) * |Q z - a| :=
    fun z ↦ abs_sqrt_one_add_sub_le (hQ_nonneg z) ha
  have hf_cont : Continuous f :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_quadForm B))).sub continuous_const
  have hQsub_mem2 : MemLp (fun z ↦ Q z - a) 2 μ :=
    (memLp_two_quadForm_stdGaussian B).sub (memLp_const a)
  have hf_mem2 : MemLp f 2 μ := by
    refine (hQsub_mem2.const_mul (1 / 2 : ℝ)).mono hf_cont.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hlip z
  have hsqrt_int : Integrable (fun z ↦ Real.sqrt (1 + Q z)) μ := by
    have h := (hf_mem2.integrable one_le_two).add (integrable_const (Real.sqrt (1 + a)))
    have heq : (fun z ↦ f z + Real.sqrt (1 + a)) = fun z ↦ Real.sqrt (1 + Q z) := by
      ext z; simp [f]
    exact heq ▸ h
  have hint_f : ∫ z, f z ∂μ = (∫ z, Real.sqrt (1 + Q z) ∂μ) - Real.sqrt (1 + a) := by
    simp only [f]
    rw [integral_sub hsqrt_int (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have hjensen : (∫ z, f z ∂μ) ^ 2 ≤ ∫ z, f z ^ 2 ∂μ := by
    have hvar_eq : Var[f; μ] = (∫ z, f z ^ 2 ∂μ) - (∫ z, f z ∂μ) ^ 2 := variance_eq_sub hf_mem2
    linarith [variance_nonneg f μ]
  have hpt_sq : ∀ z, f z ^ 2 ≤ (1 / 4 : ℝ) * (Q z - a) ^ 2 := fun z ↦ by
    have h1 := hlip z
    have h2 : f z ^ 2 = |f z| ^ 2 := (sq_abs (f z)).symm
    have h3 : (Q z - a) ^ 2 = |Q z - a| ^ 2 := (sq_abs (Q z - a)).symm
    nlinarith [abs_nonneg (f z), abs_nonneg (Q z - a)]
  have hint_mono : ∫ z, f z ^ 2 ∂μ ≤ ∫ z, (1 / 4 : ℝ) * (Q z - a) ^ 2 ∂μ :=
    integral_mono hf_mem2.integrable_sq (hQsub_mem2.integrable_sq.const_mul (1 / 4 : ℝ)) hpt_sq
  rw [integral_const_mul, integral_quadForm_sub_sq_stdGaussian hB_symm a] at hint_mono
  rw [← hint_f]
  exact hjensen.trans hint_mono

end LipschitzAndJensen

/-! ### 3. Measurability of `thetaCoeff` -/

section Measurability

private lemma measurable_matrix_inv (m : ℕ) :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) := by
  have hdef : (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hdef]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

/-- `thetaCoeff M s` is Borel measurable on `Matrix (Fin (M - s)) (Fin M) ℝ`. -/
theorem measurable_thetaCoeff (M s : ℕ) : Measurable (thetaCoeff M s) := by
  have hdef : thetaCoeff M s = fun C ↦
      (gammaCoeff s / Real.sqrt (M : ℝ)) *
        ∫ z : EuclideanSpace ℝ (Fin (M - s)),
          Real.sqrt (1 + z.ofLp ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ z.ofLp))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin (M - s)))) := by
    ext C
    exact thetaCoeff_def M s C
  rw [hdef]
  have hgram : Measurable (fun C : Matrix (Fin (M - s)) (Fin M) ℝ ↦ (C * Cᵀ)⁻¹) :=
    (measurable_matrix_inv (M - s)).comp
      (continuous_id.matrix_mul continuous_id.matrix_transpose).measurable
  have hpair : Measurable
      (fun p : Matrix (Fin (M - s)) (Fin M) ℝ × EuclideanSpace ℝ (Fin (M - s)) ↦
        Real.sqrt (1 + p.2.ofLp ⬝ᵥ ((p.1 * p.1ᵀ)⁻¹ *ᵥ p.2.ofLp))) := by
    have hB : Measurable (fun p : Matrix (Fin (M - s)) (Fin M) ℝ ×
        EuclideanSpace ℝ (Fin (M - s)) ↦ (p.1 * p.1ᵀ)⁻¹) := hgram.comp measurable_fst
    have hz : ∀ i : Fin (M - s),
        Measurable (fun p : Matrix (Fin (M - s)) (Fin M) ℝ ×
          EuclideanSpace ℝ (Fin (M - s)) ↦ p.2.ofLp i) :=
      fun i ↦ ((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin (M - s) ↦ ℝ))).measurable.comp measurable_snd
    have hB_entry : ∀ i j : Fin (M - s),
        Measurable (fun p : Matrix (Fin (M - s)) (Fin M) ℝ ×
          EuclideanSpace ℝ (Fin (M - s)) ↦ (p.1 * p.1ᵀ)⁻¹ i j) := fun i j ↦
      (Continuous.measurable (f := fun A : Matrix (Fin (M - s)) (Fin (M - s)) ℝ ↦ A i j)
        ((continuous_apply j).comp (continuous_apply i))).comp hB
    have hquad : Measurable
        (fun p : Matrix (Fin (M - s)) (Fin M) ℝ × EuclideanSpace ℝ (Fin (M - s)) ↦
          p.2.ofLp ⬝ᵥ ((p.1 * p.1ᵀ)⁻¹ *ᵥ p.2.ofLp)) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact (hz i).mul (Finset.measurable_sum Finset.univ fun j _ ↦ (hB_entry i j).mul (hz j))
    exact Real.continuous_sqrt.measurable.comp (measurable_const.add hquad)
  have hint : Measurable (fun C : Matrix (Fin (M - s)) (Fin M) ℝ ↦
      ∫ z : EuclideanSpace ℝ (Fin (M - s)),
        Real.sqrt (1 + z.ofLp ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ z.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin (M - s))))) :=
    hpair.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.mul hint

end Measurability

/-! ### 4. Uniform `L²` Concentration and Vanishing Variance of `thetaCoeff` -/

section ThetaConcentrationMain

/-- Quantitative uniform `L²` concentration of `thetaCoeff M s` around `1` for `s ∈ C_{η, M}`
(Section 9.3, Lemma `lem:theta-concentration`). -/
theorem theta_concentration_quantitative {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ M₀ : ℕ, ∃ C > 0, ∀ M s : ℕ, M₀ ≤ M → s ∈ centralOverlapSet η M →
      MemLp (thetaCoeff M s) 2 (stdGaussianMatrix (M - s) M) ∧
      Integrable (fun Cmat ↦ (thetaCoeff M s Cmat - 1) ^ 2) (stdGaussianMatrix (M - s) M) ∧
      ∫ Cmat, (thetaCoeff M s Cmat - 1) ^ 2 ∂(stdGaussianMatrix (M - s) M) ≤ C / (M : ℝ) := by
  obtain ⟨M₁, C₁, hC₁pos, hIW⟩ := inverse_wishart_trace_concentration hη0 hη1
  let M₀ : ℕ := max M₁ (max (Nat.ceil (1 / η)) 1)
  let C : ℝ := (3 / 2 : ℝ) * C₁ + 2 / η ^ 2
  refine ⟨M₀, C, by positivity, fun M s hM hs ↦ ?_⟩
  have hM₁ : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hηM_ge1 : (1 : ℝ) ≤ η * (M : ℝ) := by
    have hceil : 1 / η ≤ (M : ℝ) :=
      (Nat.le_ceil (1 / η)).trans
        (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM))
    linarith [(div_le_iff₀ hη0).mp hceil]
  rcases mem_centralOverlapSet.mp hs with ⟨hs_lo, hs_hi⟩
  have hs_ge1_real : (1 : ℝ) ≤ (s : ℝ) := hηM_ge1.trans hs_lo
  have hs1 : 1 ≤ s := Nat.one_le_cast.mp hs_ge1_real
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_le_M : s ≤ M := by exact_mod_cast (show (s : ℝ) ≤ (M : ℝ) by nlinarith)
  have hm_le_M : M - s ≤ M := Nat.sub_le M s
  set β : ℝ := (s : ℝ) / (M : ℝ)
  set a : ℝ := (1 - β) / β
  set μC := stdGaussianMatrix (M - s) M
  have hβ_pos : 0 < β := div_pos hs_pos hM_pos
  have hβ_le_one : β ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hs_le_M)
  have ha_nonneg : 0 ≤ a := div_nonneg (by linarith) hβ_pos.le
  have h1a : 1 + a = 1 / β := by
    dsimp only [a]
    field_simp [hβ_pos.ne']
    ring
  have hsqrt_1a : Real.sqrt (1 + a) = 1 / Real.sqrt β := by
    rw [h1a, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsqrt_β : Real.sqrt β = Real.sqrt (s : ℝ) / Real.sqrt (M : ℝ) :=
    Real.sqrt_div hs_pos.le (M : ℝ)
  have hγ_ratio_nonneg : 0 ≤ gammaCoeff s / Real.sqrt (s : ℝ) :=
    div_nonneg (gammaCoeff_nonneg s) (Real.sqrt_nonneg _)
  have hγ_ratio_le_one : gammaCoeff s / Real.sqrt (s : ℝ) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hs_pos)).mpr (gammaCoeff_le_sqrt s)
  have hγ_err : (gammaCoeff s / Real.sqrt (s : ℝ) - 1) ^ 2 ≤ 1 / (η ^ 2 * (M : ℝ) ^ 2) := by
    have h1 : |gammaCoeff s / Real.sqrt (s : ℝ) - 1| ≤ 1 / (s : ℝ) :=
      abs_gammaCoeff_div_sqrt_sub_one_le hs1
    have h2 : 1 / (s : ℝ) ≤ 1 / (η * (M : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hη0 hM_pos) hs_lo
    have h3 : |gammaCoeff s / Real.sqrt (s : ℝ) - 1| ≤ 1 / (η * (M : ℝ)) := h1.trans h2
    calc (gammaCoeff s / Real.sqrt (s : ℝ) - 1) ^ 2
        = |gammaCoeff s / Real.sqrt (s : ℝ) - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / (η * (M : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = 1 / (η ^ 2 * (M : ℝ) ^ 2) := by ring
  obtain ⟨hint_tr_sub, hbd_tr_sub, hint_tr2, hbd_tr2⟩ := hIW M s hM₁ hs
  change Integrable (fun X ↦ ((X * Xᵀ)⁻¹.trace - a) ^ 2) μC at hint_tr_sub
  change ∫ X, ((X * Xᵀ)⁻¹.trace - a) ^ 2 ∂μC ≤ C₁ / (M : ℝ) ^ 2 at hbd_tr_sub
  change Integrable (fun X ↦ ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace) μC at hint_tr2
  change ∫ X, ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace ∂μC ≤ C₁ / (M : ℝ) at hbd_tr2
  let g : Matrix (Fin (M - s)) (Fin M) ℝ → ℝ := fun X ↦
    (((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace + (1 / 2 : ℝ) * ((X * Xᵀ)⁻¹.trace - a) ^ 2) +
      2 / (η ^ 2 * (M : ℝ) ^ 2)
  have hg12_int : Integrable (fun X ↦ ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace +
      (1 / 2 : ℝ) * ((X * Xᵀ)⁻¹.trace - a) ^ 2) μC :=
    hint_tr2.add (hint_tr_sub.const_mul (1 / 2 : ℝ))
  have hg_int : Integrable g μC := hg12_int.add (integrable_const _)
  have hdom_ae : ∀ᵐ Cmat ∂μC, (thetaCoeff M s Cmat - 1) ^ 2 ≤ g Cmat := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hm_le_M] with Cmat hPD
    have hPSD : (Cmat * Cmatᵀ)⁻¹.PosSemidef := hPD.inv.posSemidef
    let I : ℝ := ∫ z : EuclideanSpace ℝ (Fin (M - s)),
      Real.sqrt (1 + z.ofLp ⬝ᵥ ((Cmat * Cmatᵀ)⁻¹ *ᵥ z.ofLp))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin (M - s))))
    have hdecomp : thetaCoeff M s Cmat - 1 =
        (gammaCoeff s / Real.sqrt (s : ℝ)) * Real.sqrt β * (I - Real.sqrt (1 + a)) +
          (gammaCoeff s / Real.sqrt (s : ℝ) - 1) := by
      rw [thetaCoeff_def, hsqrt_1a, hsqrt_β]
      have hsqM : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      have hsqs : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp [hsqM, hsqs]
      ring
    have hsq_add : (thetaCoeff M s Cmat - 1) ^ 2 ≤
        2 * ((gammaCoeff s / Real.sqrt (s : ℝ)) * Real.sqrt β * (I - Real.sqrt (1 + a))) ^ 2 +
          2 * (gammaCoeff s / Real.sqrt (s : ℝ) - 1) ^ 2 := by
      rw [hdecomp]
      nlinarith [sq_nonneg ((gammaCoeff s / Real.sqrt (s : ℝ)) * Real.sqrt β *
        (I - Real.sqrt (1 + a)) - (gammaCoeff s / Real.sqrt (s : ℝ) - 1))]
    have hterm1 : ((gammaCoeff s / Real.sqrt (s : ℝ)) * Real.sqrt β *
        (I - Real.sqrt (1 + a))) ^ 2 ≤ (I - Real.sqrt (1 + a)) ^ 2 := by
      have hfac : ((gammaCoeff s / Real.sqrt (s : ℝ)) * Real.sqrt β) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt hβ_pos.le]
        have hsqγ : (gammaCoeff s / Real.sqrt (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (gammaCoeff s / Real.sqrt (s : ℝ))]
      rw [mul_pow]
      nlinarith [sq_nonneg (I - Real.sqrt (1 + a))]
    have hjensen : (I - Real.sqrt (1 + a)) ^ 2 ≤
        (1 / 4 : ℝ) * (2 * ((Cmat * Cmatᵀ)⁻¹ * (Cmat * Cmatᵀ)⁻¹).trace +
          ((Cmat * Cmatᵀ)⁻¹.trace - a) ^ 2) :=
      sq_integral_sqrt_one_add_quadForm_sub_le hPSD ha_nonneg
    have hγ_err2 : 2 * (gammaCoeff s / Real.sqrt (s : ℝ) - 1) ^ 2 ≤
        2 / (η ^ 2 * (M : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hγ_err (by norm_num : (0 : ℝ) ≤ 2)
      have hring : 2 * (1 / (η ^ 2 * (M : ℝ) ^ 2)) = 2 / (η ^ 2 * (M : ℝ) ^ 2) := by ring
      linarith
    dsimp only [g]
    linarith
  have hmeas_sub : Measurable (fun Cmat ↦ thetaCoeff M s Cmat - 1) :=
    (measurable_thetaCoeff M s).sub measurable_const
  have hint_sq : Integrable (fun Cmat ↦ (thetaCoeff M s Cmat - 1) ^ 2) μC := by
    refine hg_int.mono' (hmeas_sub.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hdom_ae] with Cmat hle
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle
  have hmem2 : MemLp (thetaCoeff M s) 2 μC := by
    have hsub2 : MemLp (fun Cmat ↦ thetaCoeff M s Cmat - 1) 2 μC :=
      (memLp_two_iff_integrable_sq hmeas_sub.aestronglyMeasurable).mpr hint_sq
    exact (hsub2.add (memLp_const (1 : ℝ))).ae_eq
      (.of_forall fun Cmat ↦ sub_add_cancel (thetaCoeff M s Cmat) 1)
  have hint_le : ∫ Cmat, (thetaCoeff M s Cmat - 1) ^ 2 ∂μC ≤ C / (M : ℝ) := by
    have h1 : ∫ Cmat, (thetaCoeff M s Cmat - 1) ^ 2 ∂μC ≤ ∫ Cmat, g Cmat ∂μC :=
      integral_mono_ae hint_sq hg_int hdom_ae
    have hg_eval : ∫ Cmat, g Cmat ∂μC =
        (∫ X, ((X * Xᵀ)⁻¹ * (X * Xᵀ)⁻¹).trace ∂μC) +
          (1 / 2 : ℝ) * (∫ X, ((X * Xᵀ)⁻¹.trace - a) ^ 2 ∂μC) +
          2 / (η ^ 2 * (M : ℝ) ^ 2) := by
      simp only [g]
      rw [integral_add hg12_int (integrable_const _),
        integral_add hint_tr2 (hint_tr_sub.const_mul (1 / 2 : ℝ)), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    have hM2_le : 1 / (M : ℝ) ^ 2 ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le hM_pos (by nlinarith)
    have hC1_M2 : C₁ / (M : ℝ) ^ 2 ≤ C₁ / (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hM2_le hC₁pos.le
      simpa [div_eq_mul_inv] using this
    have hη_M2 : 2 / (η ^ 2 * (M : ℝ) ^ 2) ≤ (2 / η ^ 2) / (M : ℝ) := by
      have hpos : (0 : ℝ) ≤ 2 / η ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hM2_le hpos
      have hl : 2 / η ^ 2 * (1 / (M : ℝ) ^ 2) = 2 / (η ^ 2 * (M : ℝ) ^ 2) := by ring
      have hr : 2 / η ^ 2 * (1 / (M : ℝ)) = (2 / η ^ 2) / (M : ℝ) := by ring
      linarith
    have hC_eq : C / (M : ℝ) = C₁ / (M : ℝ) + (1 / 2 : ℝ) * (C₁ / (M : ℝ)) +
        (2 / η ^ 2) / (M : ℝ) := by
      dsimp only [C]
      ring
    linarith
  exact ⟨hmem2, hint_sq, hint_le⟩

/-- Uniform `L²` concentration of `thetaCoeff M s` around `1` for `s ∈ C_{η, M}`
(Section 9.3, equation `eq:theta-conc`). -/
theorem theta_concentration {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ M s : ℕ, M₀ ≤ M → s ∈ centralOverlapSet η M →
      ∫ Cmat, (thetaCoeff M s Cmat - 1) ^ 2 ∂(stdGaussianMatrix (M - s) M) ≤ ε := by
  obtain ⟨M₁, C, hCpos, hquant⟩ := theta_concentration_quantitative hη0 hη1
  intro ε hε
  refine ⟨max M₁ (max (Nat.ceil (C / ε)) 1), fun M s hM hs ↦ ?_⟩
  have hM₁ : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound := (hquant M s hM₁ hs).2.2
  have hM_ge : C / ε ≤ (M : ℝ) :=
    (Nat.le_ceil (C / ε)).trans
      (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM))
  have hdiv : C / (M : ℝ) ≤ ε := (div_le_iff₀ hMpos).mpr (by
    have := (div_le_iff₀ hε).mp hM_ge
    linarith)
  exact hbound.trans hdiv

/-- Uniformly vanishing variance of `thetaCoeff M s` for `s ∈ C_{η, M}`
(Section 9.3, equation `eq:theta-var-zero`). -/
theorem theta_variance_tendsto_zero {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ M s : ℕ, M₀ ≤ M → s ∈ centralOverlapSet η M →
      Var[thetaCoeff M s; stdGaussianMatrix (M - s) M] ≤ ε := by
  intro ε hε
  obtain ⟨M₀, hconc⟩ := theta_concentration hη0 hη1 ε hε
  refine ⟨M₀, fun M s hM hs ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (thetaCoeff M s) (stdGaussianMatrix (M - s) M) :=
    (measurable_thetaCoeff M s).aestronglyMeasurable
  have hvar_eq : Var[thetaCoeff M s; stdGaussianMatrix (M - s) M] =
      Var[fun Cmat ↦ thetaCoeff M s Cmat - 1; stdGaussianMatrix (M - s) M] :=
    (variance_sub_const hmeas 1).symm
  have hvar_le : Var[fun Cmat ↦ thetaCoeff M s Cmat - 1; stdGaussianMatrix (M - s) M] ≤
      ∫ Cmat, (thetaCoeff M s Cmat - 1) ^ 2 ∂(stdGaussianMatrix (M - s) M) :=
    variance_le_expectation_sq (hmeas.sub aestronglyMeasurable_const)
  rw [hvar_eq]
  exact hvar_le.trans (hconc M s hM hs)

end ThetaConcentrationMain

end Papers.arxiv_2609_28198
