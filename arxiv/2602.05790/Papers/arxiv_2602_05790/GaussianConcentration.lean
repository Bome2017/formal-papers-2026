module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v2), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.RateDistortionCurves
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hanson–Wright Concentration, Scaling Bounds, and Gaussian Tail Estimates

This module formalizes the Gaussian concentration inequalities, optimal scaling parameter bounds,
and $\tau$-quantization perturbation bounds from `arXiv:2602.05790v2` under standard Lean axioms:

* Hanson–Wright concentration for $X \sim \mathcal{N}(0, I_n)$ (`hanson_wright_stdGaussian`,
  `exists_hanson_wright_constants`).
* Admissible scaling bounds (`tauVec_le_norm`, `tauMatrix_bounds_of_isAdmissibleWSigma`).
* Weighted $\chi^2$ and quadratic-form Gaussian tail bounds (`measureReal_weighted_chiSq_ge_le`,
  `measureReal_quadDistortion_zero_gt_le`), $\tau$-quantization distortion bounds
  (`tau_quantization_distortion_bound`, `tau_quantization_distortion_bound_of_rate`), and
  standard Gaussian norm tail/moment bounds
  (`measureReal_mulVec_pi_norm_gt_le`, `measureReal_norm_gt_stdGaussian_le`,
  `integral_norm_sq_indicator_gt_stdGaussian_le`, `integral_norm_pow_four_stdGaussian_le`).

## Main declarations

* `Papers.arxiv_2602_05790.orthogonalGroup_transpose_mul`
* `Papers.arxiv_2602_05790.map_orthogonal_pi_gaussianReal_eq_stdGaussian`
* `Papers.arxiv_2602_05790.map_mulVec_transpose_stdGaussian`
* `Papers.arxiv_2602_05790.hanson_wright_stdGaussian`
* `Papers.arxiv_2602_05790.exists_hanson_wright_constants`
* `Papers.arxiv_2602_05790.tauVec_le_norm`
* `Papers.arxiv_2602_05790.tauMatrix_bounds_of_isAdmissibleWSigma`
* `Papers.arxiv_2602_05790.measureReal_weighted_chiSq_ge_le`
* `Papers.arxiv_2602_05790.measureReal_quadDistortion_zero_gt_le`
* `Papers.arxiv_2602_05790.tau_quantization_distortion_bound`
* `Papers.arxiv_2602_05790.tau_quantization_distortion_bound_of_rate`
* `Papers.arxiv_2602_05790.measureReal_mulVec_pi_norm_gt_le`
* `Papers.arxiv_2602_05790.measureReal_norm_gt_stdGaussian_le`
* `Papers.arxiv_2602_05790.integral_norm_sq_indicator_gt_stdGaussian_le`
* `Papers.arxiv_2602_05790.integral_norm_pow_four_stdGaussian_le`

## Source correspondence

* `prelim.tex`.
* `random_coding_general.tex`.
* `random_coding_gaussian.tex` (lines 101–103, 150–153,
  281–295).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal Matrix.Norms.L2Operator

/-! ### Orthogonal Invariance and Integration Helpers -/

/-- Orthogonal matrices satisfy $U^\top U = I_n$. -/
theorem orthogonalGroup_transpose_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Uᵀ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hU

private noncomputable def orthEuclideanEquiv_gc {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hU₁ := orthogonalGroup_transpose_mul hU
  have hU₂ : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hU
  refine
    { toFun := fun x ↦ WithLp.toLp 2 (U *ᵥ x.ofLp),
      invFun := fun x ↦ WithLp.toLp 2 (Uᵀ *ᵥ x.ofLp),
      map_add' := fun x y ↦ by ext i; simp [mulVec_add],
      map_smul' := fun r x ↦ by ext i; simp [mulVec_smul],
      left_inv := fun x ↦ by ext i; exact congr_fun (by simp [mulVec_mulVec, hU₁]) i,
      right_inv := fun x ↦ by ext i; exact congr_fun (by simp [mulVec_mulVec, hU₂]) i,
      norm_map' := fun x ↦ ?_ }
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  simpa [dotProduct, sq] using
    (by rw [dotProduct_mulVec, vecMul_mulVec, hU₁, vecMul_one] :
      dotProduct (U *ᵥ x.ofLp) (U *ᵥ x.ofLp) = dotProduct x.ofLp x.ofLp)

/-- Pushing forward $\mathcal{N}(0, 1)^{\otimes n}$ by an orthogonal matrix $U \in \mathcal{O}_n$
yields the standard Gaussian measure on $\mathbb{R}^n$. -/
theorem map_orthogonal_pi_gaussianReal_eq_stdGaussian {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun y ↦ WithLp.toLp 2 (U *ᵥ y)) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [show (fun y : Fin n → ℝ ↦ WithLp.toLp 2 (U *ᵥ y)) =
      (orthEuclideanEquiv_gc hU) ∘ WithLp.toLp 2 from rfl,
    ← Measure.map_map (orthEuclideanEquiv_gc hU).continuous.measurable
      (PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian, stdGaussian_map]

/-- If $W \sim \mathcal{N}(0, I_n)$ and $U \in \mathcal{O}_n$, then $U^\top W$ has i.i.d.
$\mathcal{N}(0, 1)$ coordinates. -/
theorem map_mulVec_transpose_stdGaussian {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun w ↦ Uᵀ *ᵥ w.ofLp) =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
  have hm : Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦ Uᵀ *ᵥ w.ofLp) := by fun_prop
  have hm₂ : Measurable (fun y : Fin n → ℝ ↦ WithLp.toLp 2 (U *ᵥ y)) := by fun_prop
  rw [← map_orthogonal_pi_gaussianReal_eq_stdGaussian hU, Measure.map_map hm hm₂]
  have hid : (fun y : Fin n → ℝ ↦ Uᵀ *ᵥ (WithLp.toLp 2 (U *ᵥ y)).ofLp) = id := by
    ext y i
    change (Uᵀ *ᵥ (U *ᵥ y)) i = y i
    rw [mulVec_mulVec, orthogonalGroup_transpose_mul hU, one_mulVec]
  rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ Uᵀ *ᵥ w.ofLp) ∘ (fun y ↦ WithLp.toLp 2 (U *ᵥ y)) =
      id from hid, Measure.map_id]

private lemma integrable_sum_and_integral_sum_gc {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]; exact ⟨ha'.add h1, by rw [integral_add ha' h1, h2]⟩

private lemma prod_le_prod_real_gc {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod₀ hf hfg

private lemma integrable_pow_gaussianReal_gc (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact ((memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow hk).mono'
      (by fun_prop) (.of_forall fun _ ↦ by simp)

private lemma integral_eval_pi_gaussianReal_gc {n : ℕ} (j : Fin n) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ y : Fin n → ℝ, f (y j) ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      ∫ x : ℝ, f x ∂gaussianReal 0 1 := by
  have h := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable
  rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq] at h; exact h.symm

private lemma mul_measureReal_ge_le_integral_gc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f P) (a : ℝ) : a * P.real {ω | a ≤ f ω} ≤ ∫ ω, f ω ∂P := by
  calc
    a * P.real {ω | a ≤ f ω} = ∫ _ω in {ω | a ≤ f ω}, a ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in {ω | a ≤ f ω}, f ω ∂P := setIntegral_mono_on
      (integrableOn_const (measure_ne_top _ _)) hf_int.integrableOn
      (measurableSet_le measurable_const hf_meas) fun _ hω ↦ hω
    _ ≤ ∫ ω, f ω ∂P := setIntegral_le_integral hf_int (.of_forall hf_nn)

private lemma continuous_quadDistortion_smul_gc {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Continuous fun c : EuclideanSpace ℝ (Fin n) ↦ quadDistortion SigmaX W (r • c) := by
  have heq : (fun c : EuclideanSpace ℝ (Fin n) ↦ quadDistortion SigmaX W (r • c)) =
      fun c ↦ ⟪W - r • c,
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin SigmaX) (W - r • c)⟫ := by
    ext c; rw [quadDistortion_apply, LinearMap.coe_toContinuousLinearMap']
  rw [heq]; fun_prop

/-! ### Proposition A.1: Hanson–Wright Concentration -/

private lemma rpow_neg_half_one_sub_le_exp {u : ℝ} (hu₁ : u ≤ 1 / 2) :
    (1 - u) ^ (-1 / 2 : ℝ) ≤ Real.exp (u / 2 + u ^ 2) := by
  have h1u : 0 < 1 - u := by linarith
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow,
    inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.mpr h1u)]
  have hsq : 1 ≤ (Real.exp (u / 2 + u ^ 2) * √(1 - u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1u.le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (u / 2 + u ^ 2) = u + 2 * u ^ 2 by push_cast; ring]
    nlinarith [mul_le_mul_of_nonneg_right
      (show 1 + u + 2 * u ^ 2 ≤ Real.exp (u + 2 * u ^ 2) by
        linarith [Real.add_one_le_exp (u + 2 * u ^ 2)]) h1u.le, sq_nonneg u]
  nlinarith [show 0 ≤ Real.exp (u / 2 + u ^ 2) * √(1 - u) by positivity]

/-- **Proposition A.1** (`\label{prop:hanson_wright}`, `prelim.tex`): Hanson–Wright concentration
for $X \sim \mathcal{N}(0, I_n)$ with explicit universal constants $K = 1$ and $c = 1 / 128$. -/
theorem hanson_wright_stdGaussian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x | t < |dotProduct x.ofLp (A *ᵥ x.ofLp) - A.trace|} ≤
      2 * Real.exp (-(1 / 128 : ℝ) *
        min (t ^ 2 / (∑ i : Fin n, ∑ j : Fin n, A i j ^ 2)) (t / ‖A‖)) := by
  by_cases hA : A = 0
  · subst hA
    have hempty : {x : EuclideanSpace ℝ (Fin n) |
        t < |dotProduct x.ofLp ((0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) -
          (0 : Matrix (Fin n) (Fin n) ℝ).trace|} = ∅ := by ext x; simp [ht]
    rw [hempty, measureReal_empty]; positivity
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hle1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {x | (0 : ℝ) < |dotProduct x.ofLp (A *ᵥ x.ofLp) - A.trace|} ≤ 1 := by
        simp
      rw [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_div, min_self, mul_zero, Real.exp_zero,
        mul_one]
      linarith
    · set F : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2
      have hF_pos : 0 < F := by
        obtain ⟨i₀, j₀, hij⟩ : ∃ i j : Fin n, A i j ≠ 0 := by
          by_contra! hall; exact hA (Matrix.ext hall)
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hij)
          ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)).trans
            (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i₀)))
      have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
      set B : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
      have hB : B.IsHermitian := by
        ext i j
        simp [B, Matrix.conjTranspose_apply, add_comm]
      have hB_trace : B.trace = A.trace := by
        simp only [B, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]
        ring
      have hB_quad : ∀ x : EuclideanSpace ℝ (Fin n),
          dotProduct x.ofLp (A *ᵥ x.ofLp) = ⟪x, B.toEuclideanLin x⟫ := fun x ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct_comm ((B.toEuclideanLin x).ofLp)]
        change dotProduct x.ofLp (A *ᵥ x.ofLp) = dotProduct x.ofLp (B *ᵥ x.ofLp)
        have hAT : dotProduct x.ofLp (Aᵀ *ᵥ x.ofLp) = dotProduct x.ofLp (A *ᵥ x.ofLp) := by
          simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        simp only [B, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, hAT]
        ring
      have hB_sum_eig : ∑ j : Fin n, hB.eigenvalues j = B.trace := by
        simpa using (hB.trace_pow_eq_sum_eigenvalues_pow 1).symm
      have hB_sum_eig_sq : ∑ j : Fin n, hB.eigenvalues j ^ 2 ≤ F := by
        have htr2 : ∑ j : Fin n, hB.eigenvalues j ^ 2 = (B ^ 2).trace := by
          simpa using (hB.trace_pow_eq_sum_eigenvalues_pow 2).symm
        rw [htr2, sq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        have hsym : ∀ i j : Fin n, B j i = B i j := fun i j ↦ by
          have := congr_fun (congr_fun hB.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        have hpt : ∀ i j : Fin n, B i j * B j i ≤ (A i j ^ 2 + A j i ^ 2) / 2 := fun i j ↦ by
          rw [hsym i j]
          have hBij : B i j = (A i j + A j i) / 2 := by
            simp only [B, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
            ring
          rw [hBij]
          nlinarith [sq_nonneg (A i j - A j i)]
        calc
          ∑ i : Fin n, ∑ j : Fin n, B i j * B j i
            ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j ^ 2 + A j i ^ 2) / 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
          _ = (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, A i j ^ 2) +
                ∑ i : Fin n, ∑ j : Fin n, A j i ^ 2) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = F := by
              rw [Finset.sum_comm (f := fun i j ↦ A j i ^ 2)]; dsimp only [F]; ring
      have hB_norm_le : ‖B‖ ≤ ‖A‖ := by
        have hAT_norm : ‖Aᵀ‖ = ‖A‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
        calc
          ‖B‖ = ‖(1 / 2 : ℝ)‖ * ‖A + Aᵀ‖ := norm_smul (1 / 2 : ℝ) (A + Aᵀ)
          _ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖Aᵀ‖) := by
              rw [Real.norm_of_nonneg (by norm_num)]
              exact mul_le_mul_of_nonneg_left (norm_add_le A Aᵀ) (by norm_num)
          _ = ‖A‖ := by rw [hAT_norm]; ring
      have hB_eig_le : ∀ j : Fin n, |hB.eigenvalues j| ≤ ‖A‖ := fun j ↦
        calc
          |hB.eigenvalues j| = ‖hB.eigenvalues j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖hB.eigenvalues‖ := norm_le_pi_norm hB.eigenvalues j
          _ = ‖B‖ := hB.l2_opNorm_eq_norm_eigenvalues.symm
          _ ≤ ‖A‖ := hB_norm_le
      set P : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
      set Q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪x, B.toEuclideanLin x⟫
      have hcont_Q : Continuous Q := by
        have heq : Q = fun x ↦ ⟪x, LinearMap.toContinuousLinearMap B.toEuclideanLin x⟫ := by
          ext x; simp [Q]
        rw [heq]; fun_prop
      have hmgf_bound : ∀ {r : ℝ}, |r| ≤ 1 / (4 * ‖A‖) →
          Integrable (fun x ↦ Real.exp (r * (Q x - B.trace))) P ∧
            (∫ x, Real.exp (r * (Q x - B.trace)) ∂P) ≤ Real.exp (4 * r ^ 2 * F) := by
        intro r hr
        have hu_le : ∀ j : Fin n, 2 * r * hB.eigenvalues j ≤ 1 / 2 := fun j ↦ by
          have h1 : 2 * r * hB.eigenvalues j ≤ 2 * |r| * |hB.eigenvalues j| := by
            calc
              2 * r * hB.eigenvalues j ≤ |2 * r * hB.eigenvalues j| := le_abs_self _
              _ = 2 * |r| * |hB.eigenvalues j| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h2 : 2 * |r| * |hB.eigenvalues j| ≤ 2 * (1 / (4 * ‖A‖)) * ‖A‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) (hB_eig_le j) (abs_nonneg _)
              (by positivity)
          have h3 : 2 * (1 / (4 * ‖A‖)) * ‖A‖ = 1 / 2 := by field_simp [hnorm_pos.ne']; ring
          linarith
        have hu_lt : ∀ j : Fin n, 2 * r * hB.eigenvalues j < 1 := fun j ↦ by linarith [hu_le j]
        have hint_Q : Integrable (fun x ↦ Real.exp (r * Q x)) P :=
          (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
            (hB := hB) r).mpr hu_lt
        have hmgf_Q : ∫ x, Real.exp (r * Q x) ∂P =
            ∏ j : Fin n, (1 - 2 * r * hB.eigenvalues j) ^ (-1 / 2 : ℝ) :=
          TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian (hB := hB) hu_lt
        have hfun_eq : (fun x ↦ Real.exp (r * (Q x - B.trace))) =
            fun x ↦ Real.exp (-r * B.trace) * Real.exp (r * Q x) := by
          ext x; rw [← Real.exp_add]; congr 1; ring
        refine ⟨by rw [hfun_eq]; exact hint_Q.const_mul _, ?_⟩
        rw [hfun_eq, integral_const_mul, hmgf_Q]
        have hprod_le : ∏ j : Fin n, (1 - 2 * r * hB.eigenvalues j) ^ (-1 / 2 : ℝ) ≤
            Real.exp (r * B.trace + 4 * r ^ 2 * F) := by
          refine (prod_le_prod_real_gc _ (fun j _ ↦ Real.rpow_nonneg (by linarith [hu_lt j]) _)
            fun j _ ↦ rpow_neg_half_one_sub_le_exp (hu_le j)).trans ?_
          rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
          have hrew : ∑ j : Fin n,
              (2 * r * hB.eigenvalues j / 2 + (2 * r * hB.eigenvalues j) ^ 2) =
              r * (∑ j : Fin n, hB.eigenvalues j) +
                4 * r ^ 2 * (∑ j : Fin n, hB.eigenvalues j ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hrew, hB_sum_eig]
          nlinarith [sq_nonneg r, hB_sum_eig_sq]
        calc
          Real.exp (-r * B.trace) * ∏ j : Fin n, (1 - 2 * r * hB.eigenvalues j) ^ (-1 / 2 : ℝ)
            ≤ Real.exp (-r * B.trace) * Real.exp (r * B.trace + 4 * r ^ 2 * F) :=
              mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
          _ = Real.exp (4 * r ^ 2 * F) := by rw [← Real.exp_add]; congr 1; ring
      set s : ℝ := min (t / (8 * F)) (1 / (4 * ‖A‖))
      have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
      have hs_F : s ≤ t / (8 * F) := min_le_left _ _
      have hs_norm : s ≤ 1 / (4 * ‖A‖) := min_le_right _ _
      have htail : ∀ {σ : ℝ}, |σ| = 1 →
          P.real {x | t ≤ σ * (Q x - B.trace)} ≤ Real.exp (4 * s ^ 2 * F - s * t) := by
        intro σ hσ
        have hr_abs : |σ * s| ≤ 1 / (4 * ‖A‖) := by
          rw [abs_mul, hσ, one_mul, abs_of_pos hs_pos]; exact hs_norm
        obtain ⟨hint_r, hmgf_r⟩ := hmgf_bound hr_abs
        have hsub : {x : EuclideanSpace ℝ (Fin n) | t ≤ σ * (Q x - B.trace)} ⊆
            {x | Real.exp (s * t) ≤ Real.exp ((σ * s) * (Q x - B.trace))} := fun x hx ↦ by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          exact Real.exp_le_exp.mpr (by
            have h := mul_le_mul_of_nonneg_left hx hs_pos.le
            linarith)
        have hmark := (mul_measureReal_ge_le_integral_gc (by fun_prop)
          (fun _ ↦ (Real.exp_pos _).le) hint_r (Real.exp (s * t))).trans hmgf_r
        have hsq_r : (σ * s) ^ 2 = s ^ 2 := by
          have : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
          calc (σ * s) ^ 2 = σ ^ 2 * s ^ 2 := mul_pow σ s 2
            _ = s ^ 2 := by rw [this, one_mul]
        rw [hsq_r] at hmark
        have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _))
          (Real.exp_pos _).le).trans hmark
        rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact h1
      have hpos_tail := htail (σ := 1) (by norm_num)
      have hneg_tail := htail (σ := -1) (by norm_num)
      have hunion : {x : EuclideanSpace ℝ (Fin n) |
            t < |dotProduct x.ofLp (A *ᵥ x.ofLp) - A.trace|} ⊆
          {x | t ≤ 1 * (Q x - B.trace)} ∪ {x | t ≤ (-1) * (Q x - B.trace)} := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
        rw [hB_quad x, ← hB_trace] at hx
        rcases le_abs.mp hx.le with h | h <;> [left; right] <;> linarith
      have hsum_le : P.real {x | t < |dotProduct x.ofLp (A *ᵥ x.ofLp) - A.trace|} ≤
          2 * Real.exp (4 * s ^ 2 * F - s * t) :=
        ((measureReal_mono hunion (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans
          (by linarith)
      refine hsum_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hquad_le : 4 * s ^ 2 * F ≤ s * t / 2 := by
        have h1 : 8 * F * s ≤ t := by
          have := (le_div_iff₀ (show 0 < 8 * F by positivity)).mp hs_F
          linarith
        nlinarith [hs_pos]
      have hmin_le : (1 / 64 : ℝ) * min (t ^ 2 / F) (t / ‖A‖) ≤ s * t := by
        have h1 : (1 / 64 : ℝ) * min (t ^ 2 / F) (t / ‖A‖) ≤ (t / (8 * F)) * t := by
          calc
            (1 / 64 : ℝ) * min (t ^ 2 / F) (t / ‖A‖) ≤ (1 / 64 : ℝ) * (t ^ 2 / F) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
            _ ≤ (t / (8 * F)) * t := by
              rw [show (t / (8 * F)) * t = (1 / 8 : ℝ) * (t ^ 2 / F) by ring]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have h2 : (1 / 64 : ℝ) * min (t ^ 2 / F) (t / ‖A‖) ≤ (1 / (4 * ‖A‖)) * t := by
          calc
            (1 / 64 : ℝ) * min (t ^ 2 / F) (t / ‖A‖) ≤ (1 / 64 : ℝ) * (t / ‖A‖) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
            _ ≤ (1 / (4 * ‖A‖)) * t := by
              rw [show (1 / (4 * ‖A‖)) * t = (1 / 4 : ℝ) * (t / ‖A‖) by ring]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        rw [show s * t = min ((t / (8 * F)) * t) ((1 / (4 * ‖A‖)) * t) from
          min_mul_of_nonneg _ _ ht_pos.le]
        exact le_min h1 h2
      linarith

/-- Universal-constant form of Proposition A.1 (`\label{prop:hanson_wright}`, `prelim.tex`). -/
theorem exists_hanson_wright_constants :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
            {x | t < |dotProduct x.ofLp (A *ᵥ x.ofLp) - A.trace|} ≤
          2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
            (t / (K ^ 2 * ‖A‖))) :=
  ⟨1 / 128, 1, by norm_num, by norm_num,
    fun _ A _ ht ↦ by simpa using hanson_wright_stdGaussian A ht⟩

/-! ### Claim B.1: Bound on $\tau$ -/

/-- **Claim B.1** (vector form, `random_coding_general.tex`): for any
nonnegative spectrum $\lambda \ge 0$, $\tau(V, \lambda) \le \|V\|_\infty$. -/
theorem tauVec_le_norm {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ j : Fin n, 0 ≤ lam j)
    (V : Fin n → ℝ) (Rstar : ℝ) : tauVec lam V Rstar ≤ ‖V‖ := by
  rw [tauVec_def]; set T := rcParamOfRate lam Rstar
  have hT : 0 ≤ T := rcParamOfRate_nonneg lam Rstar
  set D := ∑ j : Fin n, lam j / (1 + lam j * T)
  rcases eq_or_lt_of_le (show 0 ≤ D from
    Finset.sum_nonneg fun j _ ↦ div_nonneg (hlam j) (by nlinarith [hlam j])) with hD0 | hD_pos
  · rw [← hD0, Real.sqrt_zero, div_zero]; exact norm_nonneg V
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hD_pos), ← Real.sqrt_sq (norm_nonneg V),
      ← Real.sqrt_mul (sq_nonneg ‖V‖)]
    refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hVj : V j ^ 2 ≤ ‖V‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm V j)
    have hden_pos : 0 < 1 + lam j * T := by nlinarith [hlam j]
    rw [show T * (V j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) =
      (V j ^ 2 * (T * lam j / (1 + lam j * T))) * (lam j / (1 + lam j * T)) by
      field_simp [hden_pos.ne']]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr (by linarith)) (sq_nonneg _)).trans
        (by linarith)) (div_nonneg (hlam j) hden_pos.le)

/-- **Claim B.1** (admissible matrix form,
`random_coding_general.tex`): for admissible $(W, \Sigma_X)$, $0 \le \tau(W, \Sigma_X) \le
\|U^\top W\|_\infty \le n^\alpha$, and `tauClamped` coincides with `tauMatrix`. -/
theorem tauMatrix_bounds_of_isAdmissibleWSigma {n : ℕ} {α : ℝ} {W : EuclideanSpace ℝ (Fin n)}
    {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hAdm : IsAdmissibleWSigma α W SigmaX U lam) (Rstar : ℝ) :
    0 ≤ tauMatrix W SigmaX Rstar ∧ tauMatrix W SigmaX Rstar ≤ ‖Uᵀ *ᵥ W.ofLp‖ ∧
      ‖Uᵀ *ᵥ W.ofLp‖ ≤ (n : ℝ) ^ α ∧ tauClamped α W SigmaX Rstar = tauMatrix W SigmaX Rstar := by
  rcases (isAdmissibleWSigma_iff α W SigmaX U lam).mp hAdm with ⟨hU, hlam, _, rfl, hnorm⟩
  have hle : tauMatrix W (U * Matrix.diagonal lam * Uᵀ) Rstar ≤ ‖Uᵀ *ᵥ W.ofLp‖ := by
    rw [tauMatrix_eq_tauVec_of_orthogonal_diagonal W hU hlam Rstar]
    exact tauVec_le_norm hlam (Uᵀ *ᵥ W.ofLp) Rstar
  exact ⟨tauMatrix_nonneg W _ Rstar, hle, hnorm,
    by rw [tauClamped_def]; exact min_eq_left (hle.trans hnorm)⟩

/-!
### Claim B.2: Bound on Distortion from $\tau$ Quantization
-/

/-- Weighted $\chi^2$ tail bound for i.i.d. $\mathcal{N}(0, 1)$ coordinates with nonnegative
weights summing to $n$. -/
theorem measureReal_weighted_chiSq_ge_le {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {y | (n : ℝ) * (1 + t) ≤ ∑ j : Fin n, lam j * y j ^ 2} ≤
      Real.exp (-(1 / 8 : ℝ) * t) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have : IsProbabilityMeasure P₀ := inferInstance
  set S : (Fin n → ℝ) → ℝ := fun y ↦ ∑ j : Fin n, lam j * y j ^ 2
  rcases le_or_gt t 2 with ht2 | ht2
  · obtain ⟨hint_S, hint_eq_sum⟩ := integrable_sum_and_integral_sum_gc Finset.univ
      (fun j (y : Fin n → ℝ) ↦ lam j * y j ^ 2) fun j _ ↦
        ((measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1)
          j).integrable_comp_of_integrable (integrable_pow_gaussianReal_gc 2)).const_mul (lam j)
    have hint_eq : ∫ y, S y ∂P₀ = (n : ℝ) := by
      rw [hint_eq_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
      rw [integral_const_mul,
        integral_eval_pi_gaussianReal_gc j (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
        TauCeti.Probability.integral_sq_gaussianReal 0 1]; simp only [NNReal.coe_one]; ring
    have hmarkov := (mul_measureReal_ge_le_integral_gc (by fun_prop)
      (fun _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (sq_nonneg _))
      hint_S ((n : ℝ) * (1 + t))).trans_eq hint_eq
    have hdiv : P₀.real {y | (n : ℝ) * (1 + t) ≤ S y} ≤ 1 / (1 + t) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    refine hdiv.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right
      (show 1 - t / 8 ≤ Real.exp (-(1 / 8 : ℝ) * t) by
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ) * t)]) (by linarith : 0 ≤ 1 + t)]
  · set θ : ℝ := 1 / (4 * (n : ℝ))
    have hθ_pos : 0 < θ := by positivity
    have hlam_le_n : ∀ j : Fin n, lam j ≤ (n : ℝ) := fun j ↦
      hsum ▸ Finset.single_le_sum (fun i _ ↦ hlam i) (Finset.mem_univ j)
    have hu_le : ∀ j : Fin n, 2 * θ * lam j ≤ 1 / 2 := fun j ↦ by
      have hmul := mul_le_mul_of_nonneg_left (hlam_le_n j) (show 0 ≤ 2 * θ by positivity)
      have hsimp : 2 * θ * (n : ℝ) = 1 / 2 := by simp only [θ]; field_simp [hn_pos.ne']; ring
      linarith
    have hu_lt : ∀ j : Fin n, 2 * θ * lam j < 1 := fun j ↦ by linarith [hu_le j]
    have hint_exp : Integrable (fun y ↦ Real.exp (θ * S y)) P₀ :=
      (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff lam θ).mpr hu_lt
    have hmgf : ∫ y, Real.exp (θ * S y) ∂P₀ = ∏ j : Fin n, (1 - 2 * θ * lam j) ^ (-1 / 2 : ℝ) :=
      TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hu_lt
    have hprod_le : ∏ j : Fin n, (1 - 2 * θ * lam j) ^ (-1 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      refine (prod_le_prod_real_gc _ (fun i _ ↦ Real.rpow_nonneg (by linarith [hu_lt i]) _)
        fun i _ ↦ rpow_neg_half_one_sub_le_exp (hu_le i)).trans ?_
      rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
      have hsq_sum : ∑ j : Fin n, lam j ^ 2 ≤ (n : ℝ) ^ 2 := by
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, hsum, sq])
        simpa [sq] using mul_le_mul_of_nonneg_right (hlam_le_n j) (hlam j)
      have hrew : ∑ j : Fin n, (2 * θ * lam j / 2 + (2 * θ * lam j) ^ 2) =
          θ * ∑ j : Fin n, lam j + 4 * θ ^ 2 * ∑ j : Fin n, lam j ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hθn : θ * (n : ℝ) = 1 / 4 := by simp only [θ]; field_simp [hn_pos.ne']
      have hθ2 : 4 * θ ^ 2 * (n : ℝ) ^ 2 = 1 / 4 := by
        rw [show 4 * θ ^ 2 * (n : ℝ) ^ 2 = 4 * (θ * (n : ℝ)) ^ 2 by ring, hθn]; norm_num
      rw [hrew, hsum]; nlinarith [sq_nonneg θ]
    have hchernoff : Real.exp (θ * ((n : ℝ) * (1 + t))) *
        P₀.real {y | (n : ℝ) * (1 + t) ≤ S y} ≤ Real.exp (1 / 2) :=
      ((mul_le_mul_of_nonneg_left (measureReal_mono
        (show {y : Fin n → ℝ | (n : ℝ) * (1 + t) ≤ S y} ⊆
            {y | Real.exp (θ * ((n : ℝ) * (1 + t))) ≤ Real.exp (θ * S y)} from
          fun _ hy ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hθ_pos.le))
        (measure_ne_top _ _)) (Real.exp_pos _).le).trans
        (mul_measureReal_ge_le_integral_gc (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
          hint_exp _)).trans (hmgf.trans_le hprod_le)
    rw [show θ * ((n : ℝ) * (1 + t)) = (1 + t) / 4 by simp only [θ]; field_simp [hn_pos.ne']]
      at hchernoff
    have hbound : P₀.real {y | (n : ℝ) * (1 + t) ≤ S y} ≤ Real.exp (1 / 2 - (1 + t) / 4) := by
      rw [Real.exp_sub, div_eq_mul_inv, mul_comm (Real.exp (1 / 2)),
        ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]; exact hchernoff
    exact hbound.trans (Real.exp_le_exp.mpr (by linarith))

/-- Universal Gaussian quadratic-form tail bound: for $\Sigma_X \succeq 0$ with
$\mathrm{tr}(\Sigma_X) = n$ ($n > 0$) and any $t > 0$,
$\Pr_{c \sim \mathcal{N}(0, I_n)}[c^\top \Sigma_X c > n(1 + t)] \le \exp(-t / 8)$. -/
theorem measureReal_quadDistortion_zero_gt_le {n : ℕ} (hn : 0 < n)
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    (htr : SigmaX.trace = (n : ℝ)) {t : ℝ} (ht : 0 < t) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {c | (n : ℝ) * (1 + t) < quadDistortion SigmaX 0 c} ≤
      Real.exp (-(1 / 8 : ℝ) * t) := by
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam := symmSpectrum SigmaX
  have hcont_qd0 : Continuous fun c : EuclideanSpace ℝ (Fin n) ↦ quadDistortion SigmaX 0 c := by
    simpa using continuous_quadDistortion_smul_gc SigmaX 0 1
  have hpull : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {c | (n : ℝ) * (1 + t) ≤ quadDistortion SigmaX 0 c} =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {y | (n : ℝ) * (1 + t) ≤ ∑ j : Fin n, lam j * y j ^ 2} := by
    rw [← map_orthogonal_pi_gaussianReal_eq_stdGaussian hU,
      map_measureReal_apply (by fun_prop)
        (measurableSet_le measurable_const hcont_qd0.measurable)]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hSigma_eq, quadDistortion_orthogonal_diagonal]
    have hy : Uᵀ *ᵥ (WithLp.toLp 2 (U *ᵥ y)).ofLp = y := by
      change Uᵀ *ᵥ (U *ᵥ y) = y; rw [mulVec_mulVec, orthogonalGroup_transpose_mul hU, one_mulVec]
    rw [hy, show Uᵀ *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp = 0 from mulVec_zero Uᵀ]; simp
  have hsub_lt : {c : EuclideanSpace ℝ (Fin n) | (n : ℝ) * (1 + t) < quadDistortion SigmaX 0 c} ⊆
      {c | (n : ℝ) * (1 + t) ≤ quadDistortion SigmaX 0 c} :=
    fun _ hc ↦ show (n : ℝ) * (1 + t) ≤ _ from le_of_lt hc
  exact ((measureReal_mono hsub_lt (measure_ne_top _ _)).trans_eq hpull).trans
    (measureReal_weighted_chiSq_ge_le hn (symmSpectrum_nonneg hSigma)
      ((sum_symmSpectrum_eq_trace hSigma.isHermitian).trans htr) ht)

private lemma quadDistortion_smul_sub_eq {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX (a • c) (b • c) = (b - a) ^ 2 * quadDistortion SigmaX 0 c := by
  have h1 : quadDistortion SigmaX (a • c) (b • c) =
      quadDistortion SigmaX ((b - a) • 0) ((b - a) • c) := by
    rw [quadDistortion_eq_dotProduct, quadDistortion_eq_dotProduct]
    congr 1; · ext i; simp; ring
    · congr 1; ext i; simp; ring
  rw [h1, quadDistortion_smul_vectors]

/-- **Claim B.2** (general codebook size $M$,
`random_coding_general.tex`): under i.i.d. $C_1, \dots, C_M \sim \mathcal{N}(0, I_n)$, with
probability at least $1 - M \exp(-t / 8)$, all $i \in [M]$ satisfy
$d_{\Sigma_X}(W, q_\tau C_i) \le (\sqrt{d_{\Sigma_X}(W, \tau C_i)} +
\delta n^\alpha \sqrt{n(1 + t)})^2$. -/
theorem tau_quantization_distortion_bound {n M : ℕ} (hn : 0 < n) (α : ℝ)
    (W : EuclideanSpace ℝ (Fin n)) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (htr : SigmaX.trace = (n : ℝ))
    {tau q_tau δ t : ℝ} (hδ : 0 ≤ δ) (hq : |q_tau - tau| ≤ δ * (n : ℝ) ^ α) (ht : 0 < t) :
    1 - (M : ℝ) * Real.exp (-(1 / 8 : ℝ) * t) ≤
      (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {C | ∀ i : Fin M, quadDistortion SigmaX W (q_tau • C i) ≤
          (√(quadDistortion SigmaX W (tau • C i)) +
            δ * (n : ℝ) ^ α * √((n : ℝ) * (1 + t))) ^ 2} := by
  set μM := Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
  set Good : Set (Fin M → EuclideanSpace ℝ (Fin n)) :=
    {C | ∀ i : Fin M, quadDistortion SigmaX 0 (C i) ≤ (n : ℝ) * (1 + t)}
  have hsub : Good ⊆ {C | ∀ i : Fin M, quadDistortion SigmaX W (q_tau • C i) ≤
      (√(quadDistortion SigmaX W (tau • C i)) +
        δ * (n : ℝ) ^ α * √((n : ℝ) * (1 + t))) ^ 2} := fun C hC i ↦ by
    have htri := sqrt_quadDistortion_triangle hSigma W (tau • C i) (q_tau • C i)
    have hdiff : √(quadDistortion SigmaX (tau • C i) (q_tau • C i)) ≤
        δ * (n : ℝ) ^ α * √((n : ℝ) * (1 + t)) := by
      rw [quadDistortion_smul_sub_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      exact mul_le_mul hq (Real.sqrt_le_sqrt (hC i)) (Real.sqrt_nonneg _)
        (mul_nonneg hδ (Real.rpow_nonneg (Nat.cast_nonneg n) α))
    rw [← Real.sq_sqrt (quadDistortion_nonneg hSigma W (q_tau • C i))]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (quadDistortion SigmaX W (q_tau • C i))])
      (htri.trans (by linarith))
  refine le_trans ?_ (measureReal_mono hsub (measure_ne_top _ _))
  have hcont_qd0 : Continuous fun c : EuclideanSpace ℝ (Fin n) ↦ quadDistortion SigmaX 0 c := by
    simpa using continuous_quadDistortion_smul_gc SigmaX 0 1
  have hGood_meas : MeasurableSet Good := by
    rw [show Good = ⋂ i : Fin M, {C | quadDistortion SigmaX 0 (C i) ≤ (n : ℝ) * (1 + t)} by
      ext C; simp [Good]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hcont_qd0.comp (continuous_apply i)).measurable measurable_const
  have hcompl_le : μM.real Goodᶜ ≤ (M : ℝ) * Real.exp (-(1 / 8 : ℝ) * t) := by
    rw [show Goodᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin M)),
      {C : Fin M → EuclideanSpace ℝ (Fin n) |
        (n : ℝ) * (1 + t) < quadDistortion SigmaX 0 (C i)} by ext C; simp [Good]]
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]))
    have hev := (measurePreserving_eval
      (fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) i).map_eq
    have heq_prob : μM.real {C | (n : ℝ) * (1 + t) < quadDistortion SigmaX 0 (C i)} =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {c | (n : ℝ) * (1 + t) < quadDistortion SigmaX 0 c} := by
      rw [← hev, map_measureReal_apply (measurable_pi_apply i)
        (measurableSet_lt measurable_const hcont_qd0.measurable)]; rfl
    rw [heq_prob]; exact measureReal_quadDistortion_zero_gt_le hn hSigma htr ht
  have hprob : μM.real Good = 1 - μM.real Goodᶜ := by rw [measureReal_compl hGood_meas]; simp [μM]
  linarith

/-- **Claim B.2** (rate-bounded form,
`random_coding_general.tex`): when $M \le 2^{n(R_\star + \varepsilon)}$, the $\tau$-quantization
bound holds with probability at least $1 - 2^{n(R_\star + \varepsilon)} \exp(-t / 8)$. -/
theorem tau_quantization_distortion_bound_of_rate {n M : ℕ} (hn : 0 < n) (α Rstar ε : ℝ)
    (hM : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + ε)))
    (W : EuclideanSpace ℝ (Fin n)) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (htr : SigmaX.trace = (n : ℝ))
    {tau q_tau δ t : ℝ} (hδ : 0 ≤ δ) (hq : |q_tau - tau| ≤ δ * (n : ℝ) ^ α) (ht : 0 < t) :
    1 - (2 : ℝ) ^ ((n : ℝ) * (Rstar + ε)) * Real.exp (-(1 / 8 : ℝ) * t) ≤
      (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {C | ∀ i : Fin M, quadDistortion SigmaX W (q_tau • C i) ≤
          (√(quadDistortion SigmaX W (tau • C i)) +
            δ * (n : ℝ) ^ α * √((n : ℝ) * (1 + t))) ^ 2} := by
  have hmul := mul_le_mul_of_nonneg_right hM (Real.exp_pos (-(1 / 8 : ℝ) * t)).le
  linarith [tau_quantization_distortion_bound (M := M) hn α W hSigma htr hδ hq ht]

/-! ### Standard Gaussian $\ell_\infty$ and $\ell_2$ Tail and Moment Estimates -/

private lemma measureReal_abs_gt_gaussianReal_le {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {x : ℝ | r < |x|} ≤ 2 * Real.exp (-r ^ 2 / 2) := by
  set γ := gaussianReal (0 : ℝ) 1
  have hmgf_pos : ∫ x : ℝ, Real.exp (r * x) ∂γ = Real.exp (r ^ 2 / 2) := by
    change mgf id γ r = _
    rw [mgf_id_gaussianReal]; simp
  have hpos_ge : γ.real {x : ℝ | r ≤ x} ≤ Real.exp (-r ^ 2 / 2) := by
    have hmark := (mul_measureReal_ge_le_integral_gc (by fun_prop)
      (fun _ ↦ (Real.exp_pos _).le) (integrable_exp_mul_gaussianReal r) (Real.exp (r ^ 2))).trans_eq
      hmgf_pos
    have hsub : {x : ℝ | r ≤ x} ⊆ {x : ℝ | Real.exp (r ^ 2) ≤ Real.exp (r * x)} :=
      fun x hx ↦ Real.exp_le_exp.mpr (by
        simp only [Set.mem_ofPred_eq] at hx; rw [sq]; exact mul_le_mul_of_nonneg_left hx hr)
    have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top γ _))
      (Real.exp_pos _).le).trans hmark
    rw [show -r ^ 2 / 2 = r ^ 2 / 2 - r ^ 2 by ring, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hneg_ge : γ.real {x : ℝ | r ≤ -x} ≤ Real.exp (-r ^ 2 / 2) := by
    have hmap : γ.map (fun x : ℝ ↦ -x) = γ := by
      simpa [γ] using gaussianReal_map_neg (μ := 0) (v := 1)
    have hm : MeasurableSet (Set.Ici r) := measurableSet_Ici
    have hpre : {x : ℝ | r ≤ -x} = (fun x : ℝ ↦ -x) ⁻¹' Set.Ici r := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop) hm, hmap]
    exact hpos_ge
  have hunion : {x : ℝ | r < |x|} ⊆ {x : ℝ | r ≤ x} ∪ {x : ℝ | r ≤ -x} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs.mp hx.le with h | h <;> [left; right] <;> exact h
  exact ((measureReal_mono hunion (measure_ne_top γ _)).trans
    (measureReal_union_le _ _)).trans (by linarith)

/-- Rotated standard Gaussian $\ell_\infty$ tail bound (`random_coding_gaussian.tex`, line 152):
for any orthogonal matrix $U \in \mathcal{O}_n$ and $r \ge 0$,
$\Pr_{W \sim \mathcal{N}(0, I_n)}[\|U^\top W\|_\infty > r] \le 2 n \exp(-r^2 / 2)$. -/
theorem measureReal_mulVec_pi_norm_gt_le {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {w | r < ‖Uᵀ *ᵥ w.ofLp‖} ≤
      2 * (n : ℝ) * Real.exp (-r ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · have hemp : {w : EuclideanSpace ℝ (Fin 0) | r < ‖(Uᵀ *ᵥ w.ofLp : Fin 0 → ℝ)‖} = ∅ := by
      ext w
      have hz : (Uᵀ *ᵥ w.ofLp : Fin 0 → ℝ) = 0 := Subsingleton.elim _ _
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hz, norm_zero]
      exact hr
    rw [hemp, measureReal_empty]; simp
  · set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    have hpull : (stdGaussian (EuclideanSpace ℝ (Fin n))).real {w | r < ‖Uᵀ *ᵥ w.ofLp‖} =
        P₀.real {y | r < ‖y‖} := by
      rw [← map_orthogonal_pi_gaussianReal_eq_stdGaussian hU,
        map_measureReal_apply (by fun_prop)
          (measurableSet_lt measurable_const (by fun_prop))]
      congr 1; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hy : Uᵀ *ᵥ (WithLp.toLp 2 (U *ᵥ y)).ofLp = y := by
        change Uᵀ *ᵥ (U *ᵥ y) = y; rw [mulVec_mulVec, orthogonalGroup_transpose_mul hU, one_mulVec]
      rw [hy]
    rw [hpull]
    have hcov : {y : Fin n → ℝ | r < ‖y‖} =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)), {y : Fin n → ℝ | r < |y j|} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ]
      constructor
      · intro hy
        by_contra! hall
        have hle : ‖y‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr fun j ↦
          by simpa [Real.norm_eq_abs] using hall j
        linarith
      · rintro ⟨j, _, hj⟩
        exact lt_of_lt_of_le hj (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y j)
    rw [hcov]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hcoord : ∀ j : Fin n, P₀.real {y | r < |y j|} ≤ 2 * Real.exp (-r ^ 2 / 2) := fun j ↦ by
      have hev := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq
      have heq : P₀.real {y | r < |y j|} = (gaussianReal 0 1).real {x : ℝ | r < |x|} := by
        change P₀.real ((fun y : Fin n → ℝ ↦ y j) ⁻¹' {x : ℝ | r < |x|}) = _
        rw [← map_measureReal_apply (measurable_pi_apply j)
          (measurableSet_lt measurable_const continuous_abs.measurable), hev]
      rw [heq]; exact measureReal_abs_gt_gaussianReal_le hr
    refine (Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Standard Gaussian Euclidean-norm tail bound (`random_coding_gaussian.tex`, lines 101–103):
for $r \ge 0$, $\Pr_{x \sim \mathcal{N}(0, I_n)}[\|x\|_2 > r] \le 2^{n/2} \exp(-r^2 / 4)$. -/
theorem measureReal_norm_gt_stdGaussian_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | r < ‖x‖} ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-r ^ 2 / 4) := by
  set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hpull : (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | r < ‖x‖} =
      P₀.real {y | r ^ 2 < ∑ j : Fin n, y j ^ 2} := by
    rw [← map_pi_eq_stdGaussian, map_measureReal_apply (PiLp.continuous_toLp 2 _).measurable
      (measurableSet_lt measurable_const continuous_norm.measurable)]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ j : Fin n, y j ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    constructor
    · intro h; rw [← hsq]; exact sq_lt_sq' (by linarith) h
    · intro h; rw [← hsq] at h
      exact (sq_lt_sq₀ hr (norm_nonneg _)).mp h
  rw [hpull]
  have hlt : ∀ j : Fin n, 2 * (1 / 4 : ℝ) * (1 : ℝ) < 1 := fun _ ↦ by norm_num
  have hint : Integrable (fun y : Fin n → ℝ ↦ Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, 1 * y j ^ 2))
      P₀ :=
    (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
      (fun _ : Fin n ↦ (1 : ℝ)) (1 / 4 : ℝ)).mpr hlt
  have hmgf : ∫ y : Fin n → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, 1 * y j ^ 2) ∂P₀ =
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
    change mgf (fun y : Fin n → ℝ ↦ ∑ j : Fin n, 1 * y j ^ 2) P₀ (1 / 4) = _
    rw [TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hlt]
    simp only [mul_one, show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 2⁻¹ by norm_num, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [show (2⁻¹ : ℝ) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) by
        rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num,
      ← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hint' : Integrable (fun y : Fin n → ℝ ↦ Real.exp ((1 / 4 : ℝ) * ∑ j, y j ^ 2)) P₀ := by
    simpa only [one_mul] using hint
  have hmgf' : ∫ y : Fin n → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ j, y j ^ 2) ∂P₀ =
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
    simpa only [one_mul] using hmgf
  have hsub : {y : Fin n → ℝ | r ^ 2 < ∑ j : Fin n, y j ^ 2} ⊆
      {y | Real.exp (r ^ 2 / 4) ≤ Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, y j ^ 2)} :=
    fun y hy ↦ by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      exact Real.exp_le_exp.mpr (by linarith)
  have hmark := (mul_measureReal_ge_le_integral_gc (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
    hint' (Real.exp (r ^ 2 / 4))).trans_eq hmgf'
  have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P₀ _))
    (Real.exp_pos _).le).trans hmark
  rw [show -r ^ 2 / 4 = -(r ^ 2 / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

/-- Truncated second-moment Gaussian tail bound (`random_coding_gaussian.tex`, line 292): for
$r \ge 0$, $\mathbb{E}_{W \sim \mathcal{N}(0, I_n)}[\|W\|_2^2 \mathbf{1}_{\{\|W\|_2 > r\}}]
\le 8 \cdot 2^{n/2} \exp(-r^2 / 8)$. -/
theorem integral_norm_sq_indicator_gt_stdGaussian_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ∫ w, Set.indicator {x : EuclideanSpace ℝ (Fin n) | r < ‖x‖} (fun x ↦ ‖x‖ ^ 2) w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-r ^ 2 / 8) := by
  set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hlt : ∀ j : Fin n, 2 * (1 / 4 : ℝ) * (1 : ℝ) < 1 := fun _ ↦ by norm_num
  have hint_pi0 :
      Integrable (fun y : Fin n → ℝ ↦ Real.exp ((1 / 4 : ℝ) * ∑ j, 1 * y j ^ 2)) P₀ :=
    (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
      (fun _ : Fin n ↦ (1 : ℝ)) (1 / 4 : ℝ)).mpr hlt
  have hint_pi : Integrable (fun y : Fin n → ℝ ↦ Real.exp ((1 / 4 : ℝ) * ∑ j, y j ^ 2)) P₀ := by
    simpa only [one_mul] using hint_pi0
  have hmgf_pi : ∫ y : Fin n → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ j, y j ^ 2) ∂P₀ =
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
    have hm := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal
      (w := fun _ : Fin n ↦ (1 : ℝ)) (t := 1 / 4) hlt
    change (∫ y : Fin n → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ j, 1 * y j ^ 2) ∂P₀) = _ at hm
    simp only [one_mul, mul_one, show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 2⁻¹ by norm_num,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
    rw [hm, show (2⁻¹ : ℝ) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) by
        rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num,
      ← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have heq_f : ∀ y : Fin n → ℝ,
      Real.exp ((1 / 4 : ℝ) * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
        Real.exp ((1 / 4 : ℝ) * ∑ j, y j ^ 2) := fun y ↦ by
    congr 2; rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hint_exp_std : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← map_pi_eq_stdGaussian]
    exact (integrable_map_measure (by fun_prop) hmeas_toLp.aemeasurable).mpr
      (by simpa only [Function.comp_def, heq_f] using hint_pi)
  have hint_exp_val : ∫ x : EuclideanSpace ℝ (Fin n), Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← map_pi_eq_stdGaussian, integral_map hmeas_toLp.aemeasurable (by fun_prop)]
    simpa only [Function.comp_def, heq_f] using hmgf_pi
  have hpw : ∀ x : EuclideanSpace ℝ (Fin n),
      Set.indicator {x | r < ‖x‖} (fun x ↦ ‖x‖ ^ 2) x ≤
        8 * Real.exp (-r ^ 2 / 8) * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) := fun x ↦ by
    by_cases hx : r < ‖x‖
    · rw [Set.indicator_of_mem hx]
      have hsq_lt : r ^ 2 < ‖x‖ ^ 2 := sq_lt_sq' (by linarith) hx
      have h1 : ‖x‖ ^ 2 ≤ 8 * Real.exp (‖x‖ ^ 2 / 8) := by
        linarith [Real.add_one_le_exp (‖x‖ ^ 2 / 8)]
      have h2 : Real.exp (‖x‖ ^ 2 / 8) =
          Real.exp (-‖x‖ ^ 2 / 8) * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-‖x‖ ^ 2 / 8) ≤ Real.exp (-r ^ 2 / 8) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [h2] at h1
      nlinarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos ((1 / 4 : ℝ) * ‖x‖ ^ 2)).le]
    · rw [Set.indicator_of_notMem hx]; positivity
  have hset_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | r < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hle_exp : Integrable (Set.indicator {x : EuclideanSpace ℝ (Fin n) | r < ‖x‖}
      (fun x ↦ ‖x‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (hint_exp_std.const_mul (8 * Real.exp (-r ^ 2 / 8))).mono'
      ((continuous_norm.pow 2).measurable.indicator hset_meas).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
        exact hpw x)
  calc
    ∫ w, Set.indicator {x : EuclideanSpace ℝ (Fin n) | r < ‖x‖} (fun x ↦ ‖x‖ ^ 2) w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
      ≤ ∫ x, 8 * Real.exp (-r ^ 2 / 8) * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        integral_mono_ae hle_exp (hint_exp_std.const_mul _) (.of_forall hpw)
    _ = 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-r ^ 2 / 8) := by
        rw [integral_const_mul, hint_exp_val]; ring

/-- Fourth-moment bound for the standard Gaussian vector:
$\mathbb{E}_{W \sim \mathcal{N}(0, I_n)}[\|W\|_2^4] \le 3 n^2$. -/
theorem integral_norm_pow_four_stdGaussian_le {n : ℕ} :
    ∫ w : EuclideanSpace ℝ (Fin n), ‖w‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      3 * (n : ℝ) ^ 2 := by
  set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hpull : ∫ w : EuclideanSpace ℝ (Fin n), ‖w‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ y : Fin n → ℝ, (∑ j : Fin n, y j ^ 2) ^ 2 ∂P₀ := by
    rw [← map_pi_eq_stdGaussian, integral_map hmeas_toLp.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ j : Fin n, y j ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    change ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 4 = (∑ j : Fin n, y j ^ 2) ^ 2
    rw [← hsq]; ring
  rw [hpull]
  obtain ⟨hint_sum, hint_eq⟩ := integrable_sum_and_integral_sum_gc (P := P₀) Finset.univ
    (fun j (y : Fin n → ℝ) ↦ y j ^ 4) fun j _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1)
        j).integrable_comp_of_integrable (integrable_pow_gaussianReal_gc 4)
  have hpt : ∀ y : Fin n → ℝ, (∑ j : Fin n, y j ^ 2) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, y j ^ 4 := by
    intro y
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ↦ (1 : ℝ)) (fun j ↦ y j ^ 2)
    simpa [← pow_mul] using hcs
  have hmeas_lhs : Measurable (fun y : Fin n → ℝ ↦ (∑ j : Fin n, y j ^ 2) ^ 2) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const 2).pow_const 2
  have hint_lhs : Integrable (fun y : Fin n → ℝ ↦ (∑ j : Fin n, y j ^ 2) ^ 2) P₀ :=
    (hint_sum.const_mul (n : ℝ)).mono' hmeas_lhs.aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt y)
  have hm4 : (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  calc
    ∫ y : Fin n → ℝ, (∑ j : Fin n, y j ^ 2) ^ 2 ∂P₀
      ≤ ∫ y : Fin n → ℝ, (n : ℝ) * ∑ j : Fin n, y j ^ 4 ∂P₀ :=
        integral_mono_ae hint_lhs (hint_sum.const_mul _) (.of_forall hpt)
    _ = (n : ℝ) * ∑ j : Fin n, ∫ y : Fin n → ℝ, y j ^ 4 ∂P₀ := by
        rw [integral_const_mul, hint_eq]
    _ = 3 * (n : ℝ) ^ 2 := by
        have heval : ∀ j : Fin n, ∫ y : Fin n → ℝ, y j ^ 4 ∂P₀ = 3 := fun j ↦ by
          dsimp only [P₀]
          rw [integral_eval_pi_gaussianReal_gc (f := fun x : ℝ ↦ x ^ 4) j (by fun_prop), hm4]
        simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Papers.arxiv_2602_05790
