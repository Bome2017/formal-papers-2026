module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinzhe Yuan, Zhuo Chen, Jianshu Zhang, Huan
   Xiong, Nanyang Ye, Yuqiang Li, Qinying Gu, "Unleashing LLMs in Bayesian Optimization:
   Preference-Guided Framework for Scientific Discovery", arXiv:2605.17976 (v1),
   https://arxiv.org/abs/2605.17976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Concentration
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_17976.Defs
public import Papers.arxiv_2605_17976.GaussianLift

import PaperLib.NumericalAnalysis.Approximation.Kernel
import PaperLib.Statistics.Bayesian.TiltedChannel
import Mathlib.Probability.Independence.InfinitePi

/-!
# Discrepancy Counterexamples and Stochastic Joint Non-Vacuity Witness

Genuine-carrier counterexamples for verified discrepancies in `arXiv:2605.17976v1`, plus a
non-degenerate stochastic joint non-vacuity witness on `ℕ → ℝ`, under standard Lean axioms.

## Main declarations

* `paperBetaParam_lt_ucbBetaParam_of_sigma_le_one`, `paperBetaParam_lt_ucbBetaParam`,
  `exists_small_sigma_rkhs_ucb_counterexample`: RKHS GP-UCB cross-term and small-$\sigma$ gaps.
* `exists_compact_squaredExp_width_sum_counterexample`,
  `lt_sum_gpPostStd_one_of_one_div_sqrt_exp_sub_one_lt`: unscaled variance/width-sum failures.
* `exists_postLift_alignment_quadratic_counterexample`,
  `exists_arbitrary_lift_aligned_regret_counterexample`,
  `exists_neg_lift_unabsoluted_radius_regret_counterexample`,
  `exists_unshifted_residual_ucb_regret_counterexample`: post-lift alignment, arbitrary-$\lambda$,
  negative-$\lambda$ radius, and unshifted residual UCB counterexamples.
* `not_iff_exists_expectedLift_zero_multivariateGaussian`: non-Dirac 2D Gaussian at $\Delta = 0$.
* `exists_liftedGPUCB_joint_nonvacuity_witness`: non-degenerate stochastic witness on `Bool`.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2605.17976v1`:
Section 3.4 Theorem 1 at `iclr2026_conference.tex:340--376`; Appendix A, Theorem 2 at
`iclr2026_conference.tex:618`; Lemma 1 at `iclr2026_conference.tex:673--684`;
Lemma 2 at `iclr2026_conference.tex:696--705`; Theorem 3 at `iclr2026_conference.tex:717--776`)
and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_17976

open Filter Finset Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

private noncomputable abbrev iidStdGaussianMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

private lemma iIndepFun_coord_iidStdGaussianMeasure :
    iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) iidStdGaussianMeasure := by
  simpa using ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ (u : ℝ) ↦ u) (fun _ ↦ measurable_id)

private lemma hasLaw_coord_iidStdGaussianMeasure (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1) iidStdGaussianMeasure :=
  ⟨(measurable_pi_apply n).aemeasurable,
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal 0 1) n⟩

private lemma hasSubgaussianMGF_coord_iidStdGaussianMeasure (n : ℕ) :
    HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ ω n) ((1 : ℝ) ^ 2).toNNReal iidStdGaussianMeasure := by
  rw [show ((1 : ℝ) ^ 2).toNNReal = 1 by norm_num,
    ← HasSubgaussianMGF.id_map_iff (measurable_pi_apply n).aemeasurable,
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal 0 1) n]
  exact hasSubgaussianMGF_id_gaussianReal 1

private lemma measureReal_coord_zero_mem_Icc_quarter_le :
    iidStdGaussianMeasure.real {ω : ℕ → ℝ | ω 0 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)} ≤ 1 / 4 := by
  let J : Set ℝ := Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
  have hint : (∫ u in J, gaussianPDFReal 0 1 u) ≤ ∫ _u in J, (1 / 2 : ℝ) :=
    setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp [J, Real.volume_Icc])) fun u ↦ by
        rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, one_div]
        exact (mul_le_mul
          (inv_anti₀ zero_lt_two (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])))
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])) (Real.exp_pos _).le
          (by norm_num)).trans_eq (mul_one _)
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul] at hint
  have hmap : iidStdGaussianMeasure {ω : ℕ → ℝ | ω 0 ∈ J} = (gaussianReal 0 1) J := by
    rw [show {ω : ℕ → ℝ | ω 0 ∈ J} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' J from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal 0 1) 0]
  rw [measureReal_def, hmap, gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero J,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun u _ ↦
      gaussianPDFReal_nonneg 0 1 u)]
  linarith

private lemma gpMaxInfoGain_one_of_unit_diag {X : Type*} [Nonempty X] {k : X → X → ℝ}
    (hk₁ : ∀ z, k z z = 1) (σ : ℝ) : gpMaxInfoGain k σ 1 = 2⁻¹ * Real.log (1 + σ⁻¹ ^ 2) := by
  have hs : ∀ y : Fin 1 → X, gpSampleInfoGain k σ y = 2⁻¹ * Real.log (1 + σ⁻¹ ^ 2) := fun y ↦ by
    rw [gpSampleInfoGain_def, show 1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k y =
      Matrix.of fun (_ _ : Fin 1) ↦ 1 + σ⁻¹ ^ 2 by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [hk₁ (y 0)],
      Matrix.det_fin_one, Matrix.of_apply]
  rw [gpMaxInfoGain_def, show Set.range (fun y : Fin 1 → X ↦ gpSampleInfoGain k σ y) =
      {2⁻¹ * Real.log (1 + σ⁻¹ ^ 2)} by
    ext r; simp only [Set.mem_range, hs, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨fun _ ↦ Classical.arbitrary X, hr.symm⟩⟩,
    csSup_singleton]

/-! ### 1. Counterexamples for uniform RKHS GP-UCB confidence bounds -/

/-- For `σ ∈ (0, 1]`, `0 < R`, `δ ∈ (0, 1)`, and `0 < B`, `paperBetaParam < ucbBetaParam`. -/
theorem paperBetaParam_lt_ucbBetaParam_of_sigma_le_one {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {C : ℝ} (hC : ∀ z, k z z ≤ C) {σ R δ B : ℝ}
    (hσ : σ ∈ Set.Ioc 0 1) (hR : 0 < R) (hδ : δ ∈ Set.Ioo 0 1) (hB : 0 < B) (n : ℕ) :
    paperBetaParam k σ R δ n B < ucbBetaParam k σ R δ n B := by
  have hγ := gpMaxInfoGain_nonneg hk hσ.1.ne' hC n
  have hlog := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  set G := gpMaxInfoGain k σ n + 1 + Real.log (1 / δ)
  have hS := Real.sqrt_pos.mpr (by linarith : 0 < 2 * G)
  have hinv : 1 ≤ |σ|⁻¹ := by rw [abs_of_pos hσ.1]; exact (one_le_inv₀ hσ.1).mpr hσ.2
  have hsq : (B + R * Real.sqrt (2 * G)) ^ 2 ≤ (B + |σ|⁻¹ * R * Real.sqrt (2 * G)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [mul_pos hR hS]) 2
  rw [paperBetaParam_def, ucbBetaParam_def]
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2 * G), mul_pos (by positivity : 0 < 2 * B) hR, hS]

/-- At `σ = 1`, `paperBetaParam < ucbBetaParam` due to the omitted `2 B R √(...)` cross term. -/
theorem paperBetaParam_lt_ucbBetaParam {X : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {C : ℝ} (hC : ∀ z, k z z ≤ C) {R δ B : ℝ} (hR : 0 < R) (hδ : δ ∈ Set.Ioo 0 1) (hB : 0 < B)
    (n : ℕ) : paperBetaParam k 1 R δ n B < ucbBetaParam k 1 R δ n B :=
  paperBetaParam_lt_ucbBetaParam_of_sigma_le_one hk hC ⟨zero_lt_one, le_rfl⟩ hR hδ hB n

/-- **Small-`σ` RKHS confidence counterexample**: on `Set.Icc (0 : ℝ) 1` with `k _ _ = 1`, its
genuine RKHS `H`, `f : H` (`‖f‖ = 1`), i.i.d. `N(0, 1)` noise (`R = 1`), `δ = 1 / 2`, and
`σ = 1 / 100`, the unscaled linear and `paperBetaParam` bounds hold with probability `< 1 - δ`. -/
theorem exists_small_sigma_rkhs_ucb_counterexample :
    let k : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := fun _ _ ↦ 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ)
      (f : H) (x : ℕ → Set.Icc (0 : ℝ) 1) (σ : ℝ),
      (∀ a b, RKHS.kernel H a b 1 = k a b) ∧
      Continuous (Function.uncurry k) ∧ (∀ z, k z z ≤ 1) ∧
      ‖f‖ = 1 ∧ σ ∈ Set.Ioo 0 1 ∧
      iIndepFun ε P ∧ (∀ n, HasSubgaussianMGF (ε n) ((1 : ℝ) ^ 2).toNNReal P) ∧
      P.real {ω | ∀ (n : ℕ) (z : Set.Icc (0 : ℝ) 1),
        |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ f (x i) + ε i ω) z| ≤
          (1 + 1 * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / (1 / 2))))) *
            gpPostStd k σ (fun i : Fin n ↦ x i) z} < 1 - 1 / 2 ∧
      P.real {ω | ∀ (n : ℕ) (z : Set.Icc (0 : ℝ) 1),
        |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ f (x i) + ε i ω) z| ≤
          Real.sqrt (paperBetaParam k σ 1 (1 / 2) n 1) *
            gpPostStd k σ (fun i : Fin n ↦ x i) z} < 1 - 1 / 2 := by
  intro k P ε
  have hk : Matrix.PosSemidef k := by
    rw [posSemidef_iff_isPsdKernel, RKHS.isPsdKernel_iff]
    refine ⟨fun _ _ ↦ rfl, fun T z ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; simp [k], fun c ↦ by
        simp only [star_trivial, show c ⬝ᵥ (RKHS.gramMatrix k z *ᵥ c) = (∑ i, c i) ^ 2 by
          simp [dotProduct, Matrix.mulVec, RKHS.gramMatrix_apply, k, ← Finset.sum_mul, sq]]
        exact sq_nonneg _⟩⟩
  let H := hk.KolmogorovSpace; let _ : RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ := hk.rkhs
  have hker := hk.rkhs_kernel_one; let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let f : H := RKHS.kerFun H x₀ 1; let x : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ x₀
  let σ : ℝ := 1 / 100
  have hf_eval : ∀ z : Set.Icc (0 : ℝ) 1, f z = 1 := fun z ↦ by
    change RKHS.kerFun H x₀ 1 z = 1; rw [RKHS.kerFun_apply, hker]
  have hf_norm : ‖f‖ = 1 := (sq_eq_one_iff.mp (by
    rw [← real_inner_self_eq_norm_sq, show f = RKHS.kerFun H x₀ 1 from rfl,
      ← RKHS.kernel_inner, hker]; simp [k])).resolve_right (by linarith [norm_nonneg f])
  have hσ_pos : 0 < σ := by norm_num [σ]
  have hden_pos : 0 < 1 + σ ^ 2 := by positivity
  have hinv_mat : (nuggetMatrix (RKHS.gramMatrix k (fun i : Fin 1 ↦ x i)) (σ ^ 2))⁻¹ 0 0 =
      (1 + σ ^ 2)⁻¹ := by
    have hmul : (Matrix.of fun (_ _ : Fin 1) ↦ 1 + σ ^ 2) *
        (Matrix.of fun (_ _ : Fin 1) ↦ (1 + σ ^ 2)⁻¹) = 1 := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.mul_apply, hden_pos.ne']
    rw [show nuggetMatrix (RKHS.gramMatrix k (fun i : Fin 1 ↦ x i)) (σ ^ 2) =
      Matrix.of fun (_ _ : Fin 1) ↦ 1 + σ ^ 2 by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [k],
      Matrix.inv_eq_right_inv hmul]; rfl
  have hmean : ∀ ω : ℕ → ℝ, gpPostMean k σ (fun i : Fin 1 ↦ x i)
      (fun i : Fin 1 ↦ f (x i) + ε i ω) x₀ = (1 + σ ^ 2)⁻¹ * (1 + ω 0) := fun ω ↦ by
    simp only [gpPostMean_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
      Fin.val_zero, RKHS.kernelVec_apply, hinv_mat, k, hf_eval, ε, one_mul]
  have hstd : gpPostStd k σ (fun i : Fin 1 ↦ x i) x₀ = σ / Real.sqrt (1 + σ ^ 2) := by
    rw [gpPostStd_def, show gpPostVar k σ (fun i : Fin 1 ↦ x i) x₀ = σ ^ 2 / (1 + σ ^ 2) by
        simp only [gpPostVar_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
          RKHS.kernelVec_apply, hinv_mat, k]; field_simp [hden_pos.ne']; ring,
      Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ_pos.le]
  have _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨x₀⟩
  set S : ℝ := Real.sqrt (2 * (gpMaxInfoGain k σ 1 + 1 + Real.log (1 / (1 / 2))))
  have hS_le : S ≤ 15 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    have hlog_sig : Real.log (1 + σ⁻¹ ^ 2) ≤ 200 :=
      (Real.log_le_log (by positivity) (by norm_num [σ] : 1 + σ⁻¹ ^ 2 ≤ (101 : ℝ) ^ 2)).trans
        (by rw [Real.log_pow]; norm_num
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101)])
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      norm_num; linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    rw [gpMaxInfoGain_one_of_unit_diag (fun _ ↦ rfl) σ]; linarith⟩
  let E_lin : Set (ℕ → ℝ) := {ω | ∀ (n : ℕ) (z : Set.Icc (0 : ℝ) 1),
    |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ f (x i) + ε i ω) z| ≤
      (1 + 1 * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / (1 / 2))))) *
        gpPostStd k σ (fun i : Fin n ↦ x i) z}
  let E_beta : Set (ℕ → ℝ) := {ω | ∀ (n : ℕ) (z : Set.Icc (0 : ℝ) 1),
    |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ f (x i) + ε i ω) z| ≤
      Real.sqrt (paperBetaParam k σ 1 (1 / 2) n 1) * gpPostStd k σ (fun i : Fin n ↦ x i) z}
  have hsub : E_lin ⊆ {ω : ℕ → ℝ | ω 0 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)} := fun ω hω ↦ by
    have h1 := hω 1 x₀; have hrt_pos := Real.sqrt_pos.mpr hden_pos
    rw [hf_eval x₀, hmean ω, hstd, one_mul,
      show 1 - (1 + σ ^ 2)⁻¹ * (1 + ω 0) = (σ ^ 2 - ω 0) / (1 + σ ^ 2) by
        field_simp [hden_pos.ne']; ring,
      abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos,
      show (1 + S) * (σ / Real.sqrt (1 + σ ^ 2)) * (1 + σ ^ 2) =
        (1 + S) * (σ * Real.sqrt (1 + σ ^ 2)) by
          field_simp [hrt_pos.ne']; rw [Real.sq_sqrt hden_pos.le]] at h1
    have habs := abs_le.mp (h1.trans ((mul_le_mul (by linarith : 1 + S ≤ 16)
      (by have : Real.sqrt (1 + σ ^ 2) ≤ 101 / 100 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [σ]⟩
          rw [show σ = 1 / 100 from rfl]; linarith)
      (by positivity) (by norm_num)).trans (by norm_num : 16 * (101 / 10000 : ℝ) ≤ 1616 / 10000)))
    exact ⟨by linarith [show σ ^ 2 = 1 / 10000 by norm_num [σ]],
      by linarith [show σ ^ 2 = 1 / 10000 by norm_num [σ]]⟩
  have hbeta_sub : E_beta ⊆ E_lin := fun ω hω n z ↦ by
    refine (hω n z).trans (mul_le_mul_of_nonneg_right ?_ (gpPostStd_nonneg k σ _ z))
    have hγ := gpMaxInfoGain_nonneg hk hσ_pos.ne' (fun _ ↦ le_rfl) n
    have hlog : 0 ≤ Real.log (1 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
    have hG : 0 ≤ 2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / (1 / 2))) := by linarith
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [paperBetaParam_def, one_mul]
    nlinarith [Real.sq_sqrt hG,
      Real.sqrt_nonneg (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / (1 / 2))))]
  have hlin_le : P.real E_lin ≤ 1 / 4 :=
    (measureReal_mono hsub).trans measureReal_coord_zero_mem_Icc_quarter_le
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, f, x, σ, hker,
    continuous_const, fun _ ↦ le_rfl, hf_norm, ⟨by norm_num [σ], by norm_num [σ]⟩,
    iIndepFun_coord_iidStdGaussianMeasure, hasSubgaussianMGF_coord_iidStdGaussianMeasure,
    by change P.real E_lin < 1 - 1 / 2; linarith,
    by change P.real E_beta < 1 - 1 / 2
       linarith [(measureReal_mono hbeta_sub).trans hlin_le]⟩

/-! ### 2. Counterexamples for capped variance and cumulative predictive width bounds -/

/-- Scaled squared-exponential (Gaussian RBF) kernel $\sigma \exp(-\|x - y\|^2 / \ell^2)$. -/
noncomputable def squaredExpKernel {V : Type*} [NormedAddCommGroup V] (σ ℓ : ℝ) (x y : V) : ℝ :=
  σ * RKHS.gaussianKernel ℓ x y

private lemma squaredExpKernel_apply {V : Type*} [NormedAddCommGroup V] (σ ℓ : ℝ) (x y : V) :
    squaredExpKernel σ ℓ x y = σ * Real.exp (-(1 / ℓ ^ 2) * ‖x - y‖ ^ 2) := by
  simp [squaredExpKernel, RKHS.gaussianKernel_def]

private lemma squaredExpKernel_self {V : Type*} [NormedAddCommGroup V] (σ ℓ : ℝ) (x : V) :
    squaredExpKernel σ ℓ x x = σ := by
  simp [squaredExpKernel, RKHS.gaussianKernel_self]

private lemma continuous_squaredExpKernel_uncurry {V : Type*} [NormedAddCommGroup V]
    (σ ℓ : ℝ) : Continuous (Function.uncurry (squaredExpKernel (V := V) σ ℓ)) := by
  have heq : Function.uncurry (squaredExpKernel (V := V) σ ℓ) =
      fun p : V × V ↦ σ * Real.exp (-(1 / ℓ ^ 2) * ‖p.1 - p.2‖ ^ 2) := by
    ext ⟨x, y⟩; simp [squaredExpKernel, RKHS.gaussianKernel_def]
  rw [heq]
  exact continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2)))

private lemma posSemidef_squaredExpKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {σ ℓ : ℝ} (hσ : 0 ≤ σ) (_hℓ : ℓ ≠ 0) :
    Matrix.PosSemidef (squaredExpKernel (V := V) σ ℓ) := by
  rw [posSemidef_iff_isPsdKernel, RKHS.isPsdKernel_iff]
  refine ⟨fun x y ↦ by simp [squaredExpKernel, RKHS.gaussianKernel_symm], fun T z ↦ ?_⟩
  have hM := (RKHS.isPsdKernel_gaussianKernel (E := V) ℓ).posSemidef_gramMatrix z
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by ext i j; simp [RKHS.gramMatrix_apply, squaredExpKernel, RKHS.gaussianKernel_symm],
    fun c ↦ ?_⟩
  have hmul : star c ⬝ᵥ (RKHS.gramMatrix (squaredExpKernel σ ℓ) z *ᵥ c) =
      σ * (star c ⬝ᵥ (RKHS.gramMatrix (RKHS.gaussianKernel ℓ) z *ᵥ c)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, RKHS.gramMatrix_apply, squaredExpKernel,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul]
  exact mul_nonneg hσ (hM.2 c)

/-- **Compact squared-exponential counterexample for variance and width sums**: on
`Set.Icc (0 : ℝ) 1` with `k a b = squaredExpKernel 1 1 a b`, both `2 * γ_1` and `√(2 * 1 * γ_1)`
strictly underestimate the `T = 1`, `σ = 1` capped-variance and width sums for every `x`. -/
theorem exists_compact_squaredExp_width_sum_counterexample :
    let k : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ :=
      fun a b ↦ squaredExpKernel 1 1 (a : ℝ) (b : ℝ)
    Continuous (Function.uncurry k) ∧ Matrix.PosSemidef k ∧ (∀ z, k z z = 1) ∧
      k ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ < 1 ∧
      ∀ x : ℕ → Set.Icc (0 : ℝ) 1,
        2 * gpMaxInfoGain k 1 1 < ∑ t ∈ Finset.range 1,
          min 1 ((1 : ℝ)⁻¹ ^ 2 * gpPostVar k 1 (fun i : Fin t ↦ x i) (x t)) ∧
        Real.sqrt (2 * (1 : ℝ) * gpMaxInfoGain k 1 1) <
          ∑ t ∈ Finset.range 1, gpPostStd k 1 (fun i : Fin t ↦ x i) (x t) := by
  intro k
  have hk : Matrix.PosSemidef k :=
    (posSemidef_squaredExpKernel (V := ℝ) zero_le_one one_ne_zero).submatrix Subtype.val
  have hk₁ : ∀ z : Set.Icc (0 : ℝ) 1, k z z = 1 := fun z ↦ squaredExpKernel_self 1 1 (z : ℝ)
  exact ⟨(continuous_squaredExpKernel_uncurry (V := ℝ) 1 1).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)),
    hk, hk₁, by
      change squaredExpKernel 1 1 (0 : ℝ) 1 < 1
      rw [squaredExpKernel_apply, one_mul]; exact Real.exp_lt_one_iff.mpr (by norm_num),
    fun x ↦ let h := gpMaxInfoGain_unit_diag_one_sharp hk hk₁ x; ⟨h.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- **General-`σ` width-sum counterexample (`σ > (e - 1)^{-1/2}`)**: for nonempty `X` and
unit-diagonal `k`, `1 / √(exp 1 - 1) < σ` implies `√(2 * 1 * γ_1) < ∑_{t < 1} s_t(x_t)`. -/
theorem lt_sum_gpPostStd_one_of_one_div_sqrt_exp_sub_one_lt {X : Type*} [Nonempty X]
    {k : X → X → ℝ} (hk₁ : ∀ z, k z z = 1) {σ : ℝ}
    (hσ : 1 / Real.sqrt (Real.exp 1 - 1) < σ) (x : ℕ → X) :
    Real.sqrt (2 * (1 : ℝ) * gpMaxInfoGain k σ 1) <
      ∑ t ∈ Finset.range 1, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) := by
  have hexp : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hrt_pos := Real.sqrt_pos.mpr hexp; have hσ_pos := (one_div_pos.mpr hrt_pos).trans hσ
  have hinv_lt : σ⁻¹ ^ 2 < Real.exp 1 - 1 := by
    have h := pow_lt_pow_left₀ hσ (one_div_pos.mpr hrt_pos).le two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt hexp.le] at h
    rw [inv_pow, inv_lt_comm₀ (sq_pos_of_pos hσ_pos) hexp]; simpa [one_div] using h
  rw [show (∑ t ∈ Finset.range 1, gpPostStd k σ (fun i : Fin t ↦ x i) (x t)) = 1 by
        simp [hk₁ (x 0)],
    gpMaxInfoGain_one_of_unit_diag hk₁ σ,
    show 2 * (1 : ℝ) * (2⁻¹ * Real.log (1 + σ⁻¹ ^ 2)) = Real.log (1 + σ⁻¹ ^ 2) by ring,
    Real.sqrt_lt' zero_lt_one, one_pow]
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith)

/-! ### 3. Counterexamples for Lifted-GP-UCB alignment, sign, and mean restoration -/

private def kBool (b₁ b₂ : Bool) : ℝ := if b₁ = b₂ then 1 else 0
private lemma hkBool : Matrix.PosSemidef kBool :=
  (show kBool = (1 : Matrix Bool Bool ℝ) by
    ext i j; cases i <;> cases j <;> simp [kBool]) ▸ Matrix.PosDef.one.posSemidef
private abbrev HBool : Type := hkBool.KolmogorovSpace
private noncomputable local instance instRKHSHBool : RKHS ℝ HBool Bool ℝ := hkBool.rkhs
private noncomputable def vecBool (w : Bool → ℝ) : HBool := rkhsPrefDir HBool id w

private lemma vecBool_apply (w : Bool → ℝ) (b : Bool) : vecBool w b = w b := by
  rw [vecBool, rkhsPrefDir_apply_kernel hkBool.rkhs_kernel_one]; cases b <;> simp [kBool]

private lemma inner_vecBool (u w : Bool → ℝ) :
    ⟪vecBool u, vecBool w⟫_ℝ = u false * w false + u true * w true := by
  have hk_in : ∀ b₁ b₂ : Bool, ⟪RKHS.kerFun HBool b₁ 1, RKHS.kerFun HBool b₂ 1⟫_ℝ = kBool b₂ b₁ :=
    fun b₁ b₂ ↦ by rw [← RKHS.kernel_inner, hkBool.rkhs_kernel_one]; simp
  rw [vecBool, vecBool, rkhsPrefDir_def, rkhsPrefDir_def, sum_inner]
  simp only [Fintype.sum_bool, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    id_eq, hk_in, kBool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring

private lemma norm_vecBool_sq (w : Bool → ℝ) : ‖vecBool w‖ ^ 2 = w false ^ 2 + w true ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vecBool]; ring

private lemma norm_vecBool_eq {w : Bool → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : w false ^ 2 + w true ^ 2 = r ^ 2) : ‖vecBool w‖ = r := by
  nlinarith [norm_nonneg (vecBool w), (norm_vecBool_sq w).trans hsq]

private lemma vecBool_sub_smul (u w : Bool → ℝ) (lam : ℝ) :
    vecBool u - lam • vecBool w = vecBool (fun b ↦ u b - lam * w b) := by
  rw [vecBool, vecBool, vecBool, rkhsPrefDir_def, rkhsPrefDir_def, rkhsPrefDir_def]
  simp only [Fintype.sum_bool, id_eq, smul_add, smul_smul, sub_smul]; abel

private lemma isLiftedGPSelection_kBool_false_zero_beta {f μ τ : Bool → ℝ}
    (hres_nn : 0 ≤ f false - μ false - τ false) (hdom : μ true + τ true ≤ μ false + τ false) :
    IsLiftedGPSelection kBool 1 μ τ (fun _ ↦ 0) (fun _ ↦ false) (fun _ ↦ f false) := by
  rw [isLiftedGPSelection_iff]; intro t z; cases z with
  | false => exact le_rfl
  | true =>
    have hmean_nn : 0 ≤ gpPostMean kBool 1 (fun _ : Fin t ↦ false)
        (fun _ : Fin t ↦ f false - μ false - τ false) false := by
      let oneVec : Fin t → ℝ := fun _ ↦ 1
      rw [show (fun _ : Fin t ↦ f false - μ false - τ false) =
          (f false - μ false - τ false) • oneVec by ext i; simp [oneVec], gpPostMean_smul,
        gpPostMean_def, show RKHS.kernelVec kBool (fun _ : Fin t ↦ false) false = oneVec by
          ext i; simp [oneVec, RKHS.kernelVec_apply, kBool]]
      have hgram : (RKHS.gramMatrix kBool (fun _ : Fin t ↦ false)).PosSemidef := by
        rw [show RKHS.gramMatrix kBool (fun _ : Fin t ↦ false) =
          (Matrix.of kBool).submatrix (fun _ : Fin t ↦ false) (fun _ : Fin t ↦ false) by
            ext; simp]
        exact hkBool.submatrix _
      exact mul_nonneg hres_nn (by
        simpa using (posDef_nuggetMatrix_of_posSemidef
          hgram one_pos).inv.posSemidef.dotProduct_mulVec_nonneg oneVec)
    have ht0 : gpPostMean kBool 1 (fun _ : Fin t ↦ false)
        (fun _ : Fin t ↦ f false - μ false - τ false) true = 0 := by
      rw [gpPostMean_def, show RKHS.kernelVec kBool (fun _ : Fin t ↦ false) true = 0 by
        ext i; simp [RKHS.kernelVec_apply, kBool], zero_dotProduct]
    rw [liftedUCBScore_def, liftedUCBScore_def,
      show residualLabels (fun _ ↦ f false) μ τ (fun _ ↦ false) t =
        fun _ : Fin t ↦ f false - μ false - τ false by ext i; rw [residualLabels_apply], ht0]
    simp only [zero_mul, add_zero]; linarith

private lemma ucbBeta_eq_zero (k : Bool → Bool → ℝ) (t : ℕ) :
    ucbBetaParam k 1 0 (1 / 2) t 0 = 0 := by rw [ucbBetaParam_def]; norm_num
private lemma paperBeta_eq_zero (k : Bool → Bool → ℝ) (t : ℕ) :
    paperBetaParam k 1 0 (1 / 2) t 0 = 0 := by rw [paperBetaParam_def]; norm_num
private lemma cumRegret_const_false (f : Bool → ℝ) (T : ℕ) :
    cumRegret f true (fun _ ↦ false) T = (T : ℝ) * (f true - f false) := by
  simp [cumRegret_def, instRegret_def, mul_sub]

private lemma zero_radius_regret_package {f : Bool → ℝ} (μ τ : Bool → ℝ) {B : ℝ} (hB : B = 0)
    (hres_nn : 0 ≤ f false - μ false - τ false) (hdom : μ true + τ true ≤ μ false + τ false)
    (hdiff : 0 < f true - f false) :
    IsLiftedGPSelection kBool 1 μ τ (fun t ↦ Real.sqrt (ucbBetaParam kBool 1 0 (1 / 2) t B))
        (fun _ ↦ false) (fun _ ↦ f false) ∧
      IsLiftedGPSelection kBool 1 μ τ (fun t ↦ Real.sqrt (paperBetaParam kBool 1 0 (1 / 2) t B))
        (fun _ ↦ false) (fun _ ↦ f false) ∧
      ∀ T : ℕ, 1 ≤ T →
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam kBool 1 0 (1 / 2) T B * gpMaxInfoGain kBool 1 T) <
            cumRegret f true (fun _ ↦ false) T ∧
          Real.sqrt (8 * (T : ℝ) * paperBetaParam kBool 1 0 (1 / 2) T B *
              gpMaxInfoGain kBool 1 T) < cumRegret f true (fun _ ↦ false) T := by
  subst hB; have hsel := isLiftedGPSelection_kBool_false_zero_beta hres_nn hdom
  refine ⟨?_, ?_, fun T hT ↦ ?_⟩
  · rwa [show (fun t ↦ Real.sqrt (ucbBetaParam kBool 1 0 (1 / 2) t 0)) = fun _ ↦ 0 from
      funext fun t ↦ by rw [ucbBeta_eq_zero, Real.sqrt_zero]]
  · rwa [show (fun t ↦ Real.sqrt (paperBetaParam kBool 1 0 (1 / 2) t 0)) = fun _ ↦ 0 from
      funext fun t ↦ by rw [paperBeta_eq_zero, Real.sqrt_zero]]
  rw [ucbBeta_eq_zero, paperBeta_eq_zero, cumRegret_const_false]
  simp only [mul_zero, zero_mul, Real.sqrt_zero]
  have hpos := mul_pos (Nat.cast_pos.mpr hT) hdiff; exact ⟨hpos, hpos⟩

private lemma kBool_ker_diag (b : Bool) : kBool b b ≤ 1 := by cases b <;> simp [kBool]

/-- **Post-lift alignment circularity and quadratic-completion counterexample**: on a compact 2D
RKHS over `Bool` with `a ≥ 0`, at `lam₁ = ⟪f₁, g⟫_ℝ / ‖g‖ ^ 2 = 3 / 5` (`‖f₁‖ = 1`),
`inRegionRadius` contracts to `4 / 5 < 1` while post-lift `c_post₁ = 0` misses contraction; and
at fixed point `lam₂ = c_post₂ * B₂ / ‖g‖ > 0` (`c_post₂ > 0`), the quadratic identity fails. -/
theorem exists_postLift_alignment_quadratic_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H Bool ℝ)
      (k : Bool → Bool → ℝ) (a : Bool → ℝ) (f₁ f₂ : H) (B₁ lam₁ B₂ lam₂ : ℝ),
      (∀ b₁ b₂, RKHS.kernel H b₁ b₂ 1 = k b₁ b₂) ∧
      Continuous (Function.uncurry k) ∧ (∀ b, k b b ≤ 1) ∧ (∀ b, 0 ≤ a b) ∧
      let g := rkhsPrefDir H id a
      let τ₁ := rkhsLift H id a lam₁
      let c_post₁ := rkhsCosineAlignment (f₁ - τ₁) g
      let τ₂ := rkhsLift H id a lam₂
      let c_post₂ := rkhsCosineAlignment (f₂ - τ₂) g
      ‖g‖ = 1 ∧ ‖f₁‖ = B₁ ∧ B₁ = 1 ∧ lam₁ = ⟪f₁, g⟫_ℝ / ‖g‖ ^ 2 ∧ 0 < lam₁ ∧
      0 < rkhsCosineAlignment f₁ g ∧ inRegionRadius f₁ τ₁ < B₁ ∧
      c_post₁ = 0 ∧ inRegionRadius f₁ τ₁ < alignedRadiusBound B₁ c_post₁ ∧
      ‖f₁ - τ₁‖ ^ 2 ≠ (lam₁ * ‖g‖ - c_post₁ * B₁) ^ 2 + B₁ ^ 2 * (1 - c_post₁ ^ 2) ∧
      ‖f₂‖ ≤ B₂ ∧ 0 < lam₂ ∧ 0 < c_post₂ ∧ lam₂ = c_post₂ * B₂ / ‖g‖ ∧
      ‖f₂ - τ₂‖ ^ 2 ≠ (lam₂ * ‖g‖ - c_post₂ * B₂) ^ 2 + B₂ ^ 2 * (1 - c_post₂ ^ 2) := by
  let a : Bool → ℝ := fun b ↦ if b then 0 else 1
  let w₁ : Bool → ℝ := fun b ↦ if b then 4 / 5 else 3 / 5
  let w₂ : Bool → ℝ := fun b ↦ if b then 4 else 9
  let f₁ : HBool := vecBool w₁; let f₂ : HBool := vecBool w₂
  refine ⟨HBool, inferInstance, inferInstance, inferInstance, inferInstance, kBool, a, f₁, f₂,
    1, 3 / 5, 10, 6, hkBool.rkhs_kernel_one, continuous_of_discreteTopology, kBool_ker_diag,
    fun b ↦ by cases b <;> norm_num [a], ?_⟩
  dsimp only; set g := rkhsPrefDir HBool id a
  have hg_norm : ‖g‖ = 1 := norm_vecBool_eq zero_le_one (by norm_num [a])
  have hf₁_norm : ‖f₁‖ = 1 := norm_vecBool_eq zero_le_one (by norm_num [w₁])
  have hfg₁ : ⟪f₁, g⟫_ℝ = 3 / 5 := by
    change ⟪vecBool w₁, vecBool a⟫_ℝ = 3 / 5; rw [inner_vecBool]; norm_num [w₁, a]
  have hres₁ : f₁ - rkhsLift HBool id a (3 / 5) = vecBool (fun b ↦ if b then 4 / 5 else 0) := by
    rw [rkhsLift_def]; change vecBool w₁ - (3 / 5 : ℝ) • vecBool a = _
    rw [vecBool_sub_smul]; congr 1; ext b; cases b <;> norm_num [w₁, a]
  have hres₁_n : ‖f₁ - rkhsLift HBool id a (3 / 5)‖ = 4 / 5 :=
    hres₁ ▸ norm_vecBool_eq (by norm_num) (by norm_num)
  have hc_post₁ : rkhsCosineAlignment (f₁ - rkhsLift HBool id a (3 / 5)) g = 0 := by
    rw [rkhsCosineAlignment_def, hres₁]
    change ⟪vecBool (fun b ↦ if b then 4 / 5 else 0), vecBool a⟫_ℝ / _ = 0
    rw [inner_vecBool]; norm_num [a]
  have hres₂ : f₂ - rkhsLift HBool id a 6 = vecBool (fun b ↦ if b then 4 else 3) := by
    rw [rkhsLift_def]; change vecBool w₂ - (6 : ℝ) • vecBool a = _
    rw [vecBool_sub_smul]; congr 1; ext b; cases b <;> norm_num [w₂, a]
  have hres₂_n : ‖f₂ - rkhsLift HBool id a 6‖ = 5 :=
    hres₂ ▸ norm_vecBool_eq (by norm_num) (by norm_num)
  have hc_post₂ : rkhsCosineAlignment (f₂ - rkhsLift HBool id a 6) g = 3 / 5 := by
    rw [rkhsCosineAlignment_def, hres₂_n, hg_norm, hres₂]
    change ⟪vecBool (fun b ↦ if b then 4 else 3), vecBool a⟫_ℝ / (5 * 1) = 3 / 5
    rw [inner_vecBool]; norm_num [a]
  exact ⟨hg_norm, hf₁_norm, rfl, by rw [hfg₁, hg_norm]; norm_num, by norm_num,
    by rw [rkhsCosineAlignment_def, hfg₁, hf₁_norm, hg_norm]; norm_num,
    by rw [inRegionRadius_def, hres₁_n]; norm_num, hc_post₁,
    by rw [inRegionRadius_def, hres₁_n, hc_post₁, alignedRadiusBound_zero_align]; norm_num,
    by rw [hres₁_n, hg_norm, hc_post₁]; norm_num,
    by have hsq : ‖f₂‖ ^ 2 ≤ 10 ^ 2 := by rw [norm_vecBool_sq]; norm_num [w₂]
       nlinarith [norm_nonneg f₂],
    by norm_num, by rw [hc_post₂]; norm_num, by rw [hc_post₂, hg_norm]; norm_num,
    by rw [hres₂_n, hg_norm, hc_post₂]; norm_num⟩

/-- **Arbitrary-`λ` aligned regret counterexample**: for uncalibrated `lam = 1 / 2` on `Bool`
with `a ≥ 0`, `‖f₀‖ = B₀ = 1` (`f = μ + f₀`), and `R = 0`, both pre- and post-lift cosines equal
`1 > 0` (`alignedRadiusBound 1 c = 0`), causing greedy `IsLiftedGPSelection` linear regret. -/
theorem exists_arbitrary_lift_aligned_regret_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H Bool ℝ)
      (k : Bool → Bool → ℝ) (μ a : Bool → ℝ) (f₀ : H) (x : ℕ → Bool),
      (∀ b₁ b₂, RKHS.kernel H b₁ b₂ 1 = k b₁ b₂) ∧
      Continuous (Function.uncurry k) ∧ (∀ b, k b b ≤ 1) ∧ (∀ b, 0 ≤ a b) ∧
      let g := rkhsPrefDir H id a
      let τ := rkhsLift H id a (1 / 2)
      let f : Bool → ℝ := fun z ↦ μ z + f₀ z
      let y : ℕ → ℝ := fun t ↦ f (x t)
      let c_pre := rkhsCosineAlignment f₀ g
      let c_post := rkhsCosineAlignment (f₀ - τ) g
      ‖f₀‖ = 1 ∧ ‖g‖ = 1 ∧ 0 < (1 / 2 : ℝ) ∧ c_pre = 1 ∧ c_post = 1 ∧
      IsLiftedGPSelection k 1 μ τ
        (fun t ↦ Real.sqrt (ucbBetaParam k 1 0 (1 / 2) t (alignedRadiusBound 1 c_post))) x y ∧
      IsLiftedGPSelection k 1 μ τ
        (fun t ↦ Real.sqrt (paperBetaParam k 1 0 (1 / 2) t (alignedRadiusBound 1 c_post))) x y ∧
      ∀ T : ℕ, 1 ≤ T →
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam k 1 0 (1 / 2) T (alignedRadiusBound 1 c_post) *
          gpMaxInfoGain k 1 T) < cumRegret f true x T ∧
        Real.sqrt (8 * (T : ℝ) * paperBetaParam k 1 0 (1 / 2) T (alignedRadiusBound 1 c_post) *
          gpMaxInfoGain k 1 T) < cumRegret f true x T := by
  let μ : Bool → ℝ := fun b ↦ if b then 0 else 3 / 20
  let a : Bool → ℝ := fun b ↦ if b then 4 / 5 else 3 / 5
  let f₀ : HBool := vecBool a; let x : ℕ → Bool := fun _ ↦ false
  refine ⟨HBool, inferInstance, inferInstance, inferInstance, inferInstance, kBool, μ, a, f₀, x,
    hkBool.rkhs_kernel_one, continuous_of_discreteTopology, kBool_ker_diag,
    fun b ↦ by cases b <;> norm_num [a], ?_⟩
  dsimp only; set g := rkhsPrefDir HBool id a; set τ := rkhsLift HBool id a (1 / 2)
  set f : Bool → ℝ := fun z ↦ μ z + f₀ z
  have hf₀_apply : ∀ b, f₀ b = a b := vecBool_apply a
  have hf₀_norm : ‖f₀‖ = 1 := norm_vecBool_eq zero_le_one (by norm_num [a])
  have hres : f₀ - τ = vecBool (fun b ↦ (1 / 2) * a b) := by
    rw [show τ = (1 / 2 : ℝ) • f₀ from rkhsLift_def HBool id a (1 / 2), vecBool_sub_smul]
    congr 1; ext b; ring
  have hc_post : rkhsCosineAlignment (f₀ - τ) g = 1 := by
    have hrn : ‖f₀ - τ‖ = 1 / 2 := hres ▸ norm_vecBool_eq (by norm_num) (by norm_num [a])
    rw [rkhsCosineAlignment_def, hrn, show ‖g‖ = 1 from hf₀_norm, hres]
    change ⟪vecBool (fun b ↦ (1 / 2) * a b), vecBool a⟫_ℝ / ((1 / 2) * 1) = 1
    rw [inner_vecBool]; norm_num [a]
  have hτ_apply : ∀ b, τ b = (1 / 2) * a b := fun b ↦ by
    rw [rkhsLift_apply_eq_mul_rkhsPrefDir, show rkhsPrefDir HBool id a = f₀ from rfl, hf₀_apply]
  have hpkg := zero_radius_regret_package (f := f) μ τ
    (B := alignedRadiusBound 1 (rkhsCosineAlignment (f₀ - τ) g))
    (by rw [hc_post, alignedRadiusBound_def]; norm_num)
    (by change 0 ≤ μ false + f₀ false - μ false - τ false
        rw [hf₀_apply, hτ_apply]; norm_num [μ, a])
    (by rw [hτ_apply, hτ_apply]; norm_num [μ, a])
    (by change 0 < (μ true + f₀ true) - (μ false + f₀ false)
        rw [hf₀_apply, hf₀_apply]; norm_num [μ, a])
  exact ⟨hf₀_norm, hf₀_norm, by norm_num, by
    change rkhsCosineAlignment f₀ f₀ = 1
    rw [rkhsCosineAlignment_def, real_inner_self_eq_norm_sq, hf₀_norm]; norm_num,
    hc_post, hpkg.1, hpkg.2.1, hpkg.2.2⟩

/-- **Negative-`λ` conservative-radius counterexample**: with `μ = 0`, `B₀ = 1`, `‖f‖ = 1`,
`a ≥ 0` (`‖g‖ = 1`), and `lam = -1 < 0`, `B_0 + lam * ‖g‖ = 0`, causing linear regret. -/
theorem exists_neg_lift_unabsoluted_radius_regret_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H Bool ℝ)
      (k : Bool → Bool → ℝ) (a : Bool → ℝ) (f : H) (x : ℕ → Bool) (lam : ℝ),
      (∀ b₁ b₂, RKHS.kernel H b₁ b₂ 1 = k b₁ b₂) ∧
      Continuous (Function.uncurry k) ∧ (∀ b, k b b ≤ 1) ∧ (∀ b, 0 ≤ a b) ∧
      let g := rkhsPrefDir H id a
      let τ := rkhsLift H id a lam
      let y : ℕ → ℝ := fun t ↦ f (x t)
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ lam < 0 ∧
      IsLiftedGPSelection k 1 0 τ
        (fun t ↦ Real.sqrt (ucbBetaParam k 1 0 (1 / 2) t (1 + lam * ‖g‖))) x y ∧
      IsLiftedGPSelection k 1 0 τ
        (fun t ↦ Real.sqrt (paperBetaParam k 1 0 (1 / 2) t (1 + lam * ‖g‖))) x y ∧
      ∀ T : ℕ, 1 ≤ T →
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam k 1 0 (1 / 2) T (1 + lam * ‖g‖) *
          gpMaxInfoGain k 1 T) < cumRegret f true x T ∧
        Real.sqrt (8 * (T : ℝ) * paperBetaParam k 1 0 (1 / 2) T (1 + lam * ‖g‖) *
          gpMaxInfoGain k 1 T) < cumRegret f true x T := by
  let a : Bool → ℝ := fun b ↦ if b then 1 else 0
  let w : Bool → ℝ := fun b ↦ if b then 4 / 5 else 3 / 5
  let f : HBool := vecBool w; let x : ℕ → Bool := fun _ ↦ false
  refine ⟨HBool, inferInstance, inferInstance, inferInstance, inferInstance, kBool, a, f, x, -1,
    hkBool.rkhs_kernel_one, continuous_of_discreteTopology, kBool_ker_diag,
    fun b ↦ by cases b <;> norm_num [a], ?_⟩
  dsimp only; set g := rkhsPrefDir HBool id a; set τ := rkhsLift HBool id a (-1)
  have hf_apply : ∀ b, f b = w b := vecBool_apply w
  have hg_norm : ‖g‖ = 1 := norm_vecBool_eq zero_le_one (by norm_num [a])
  have hf_norm : ‖f‖ = 1 := norm_vecBool_eq zero_le_one (by norm_num [w])
  have hτ_apply : ∀ b, τ b = -a b := fun b ↦ by
    rw [rkhsLift_apply_eq_mul_rkhsPrefDir, show rkhsPrefDir HBool id a = vecBool a from rfl,
      vecBool_apply]; ring
  have hpkg := zero_radius_regret_package (f := f) 0 τ (B := 1 + (-1 : ℝ) * ‖g‖)
    (by rw [hg_norm]; ring) (by rw [hf_apply, hτ_apply]; norm_num [w, a])
    (by rw [hτ_apply, hτ_apply]; norm_num [a]) (by rw [hf_apply, hf_apply]; norm_num [w])
  exact ⟨hf_norm, hg_norm, by norm_num, hpkg.1, hpkg.2.1, hpkg.2.2⟩

/-- **Unshifted residual acquisition counterexample**: at `lam = radiusAlignment f g 1 / ‖g‖ = 1`
with `μ = 0`, `‖f‖ = ‖g‖ = 1`, `R = 0`, omitting `+ τ(x)` falsifies
`f(x^\star) - f(x_t) = (f - τ)(x^\star) - (f - τ)(x_t)` and allows linear regret `T > 0`. -/
theorem exists_unshifted_residual_ucb_regret_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H Bool ℝ)
      (k : Bool → Bool → ℝ) (a : Bool → ℝ) (f : H) (x : ℕ → Bool) (lam : ℝ),
      (∀ b₁ b₂, RKHS.kernel H b₁ b₂ 1 = k b₁ b₂) ∧
      Continuous (Function.uncurry k) ∧ (∀ b, k b b ≤ 1) ∧ (∀ b, 0 ≤ a b) ∧
      let g := rkhsPrefDir H id a
      let τ := rkhsLift H id a lam
      let fRes := residualElement f τ
      let y : ℕ → ℝ := fun t ↦ f (x t)
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ lam = radiusAlignment f g 1 * 1 / ‖g‖ ∧ 0 < lam ∧
      f true - f false ≠ fRes true - fRes false ∧
      (∀ t z, unshiftedResidualUCBScore k 1 0 τ x y t
          (Real.sqrt (ucbBetaParam k 1 0 (1 / 2) t (inRegionRadius f τ))) z ≤
        unshiftedResidualUCBScore k 1 0 τ x y t
          (Real.sqrt (ucbBetaParam k 1 0 (1 / 2) t (inRegionRadius f τ))) (x t)) ∧
      (∀ t z, unshiftedResidualUCBScore k 1 0 τ x y t
          (Real.sqrt (paperBetaParam k 1 0 (1 / 2) t (inRegionRadius f τ))) z ≤
        unshiftedResidualUCBScore k 1 0 τ x y t
          (Real.sqrt (paperBetaParam k 1 0 (1 / 2) t (inRegionRadius f τ))) (x t)) ∧
      ∀ T : ℕ, 1 ≤ T →
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam k 1 0 (1 / 2) T (inRegionRadius f τ) *
          gpMaxInfoGain k 1 T) < cumRegret f true x T ∧
        Real.sqrt (8 * (T : ℝ) * paperBetaParam k 1 0 (1 / 2) T (inRegionRadius f τ) *
          gpMaxInfoGain k 1 T) < cumRegret f true x T := by
  let a : Bool → ℝ := fun b ↦ if b then 1 else 0
  let f : HBool := vecBool a; let x : ℕ → Bool := fun _ ↦ false
  refine ⟨HBool, inferInstance, inferInstance, inferInstance, inferInstance, kBool, a, f, x, 1,
    hkBool.rkhs_kernel_one, continuous_of_discreteTopology, kBool_ker_diag,
    fun b ↦ by cases b <;> norm_num [a], ?_⟩
  dsimp only; set g := rkhsPrefDir HBool id a; set τ := rkhsLift HBool id a 1
  set fRes := residualElement f τ; set y : ℕ → ℝ := fun t ↦ f (x t)
  have hf_apply : ∀ b, f b = a b := vecBool_apply a
  have hf_norm : ‖f‖ = 1 := norm_vecBool_eq zero_le_one (by norm_num [a])
  have hτ_eq : τ = f := by rw [show τ = (1 : ℝ) • f from rkhsLift_def HBool id a 1, one_smul]
  have hbin : inRegionRadius f τ = 0 := by rw [inRegionRadius_def, hτ_eq, sub_self, norm_zero]
  have hun0 : ∀ t z, unshiftedResidualUCBScore kBool 1 0 τ x y t 0 z = 0 := fun t z ↦ by
    rw [unshiftedResidualUCBScore_def, show residualLabels y 0 τ x t = 0 by
      ext i; simp [residualLabels_apply, y, hτ_eq], gpPostMean_zero_obs, zero_mul, add_zero]
  refine ⟨hf_norm, hf_norm, by
    change (1 : ℝ) = radiusAlignment f f 1 * 1 / ‖f‖
    rw [radiusAlignment_def, real_inner_self_eq_norm_sq, hf_norm]; norm_num, zero_lt_one, by
    rw [show fRes = residualElement f τ from rfl, residualElement_apply, residualElement_apply,
      hτ_eq, sub_self, sub_self, hf_apply, hf_apply]; norm_num [a],
    fun t z ↦ by rw [hbin, ucbBeta_eq_zero, Real.sqrt_zero, hun0, hun0],
    fun t z ↦ by rw [hbin, paperBeta_eq_zero, Real.sqrt_zero, hun0, hun0], fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiff : (f : Bool → ℝ) true - f false = 1 := by rw [hf_apply, hf_apply]; norm_num [a]
  rw [hbin, ucbBeta_eq_zero, paperBeta_eq_zero, cumRegret_const_false, hdiff]
  simp only [mul_zero, zero_mul, Real.sqrt_zero, mul_one]; exact ⟨hT_pos, hT_pos⟩

/-! ### 4. Non-Dirac bivariate Gaussian counterexample for zero-increment lift achievability -/

/-- **Non-Dirac 2D Gaussian zero-increment counterexample**: on `EuclideanSpace ℝ (Fin 2)` with
`P = multivariateGaussian 0 (Matrix.diagonal ![1, 0])` (`Var[proj 0; P] = 1`), `ℓ₁ = proj 1 ≠ 0`
has `Var[ℓ₁; P] = 0` and zero lift increment for every `lam : ℝ`, refuting the `Δ = 0` iff. -/
theorem not_iff_exists_expectedLift_zero_multivariateGaussian :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (Matrix.diagonal ![1, 0])
    let ℓ₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
    let ℓ₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
    IsGaussian P ∧ ℓ₁ ≠ 0 ∧ 0 < Var[ℓ₀; P] ∧ (∀ m, P ≠ Measure.dirac m) ∧
      Var[ℓ₁; P] = 0 ∧
      (∀ lam : ℝ, ∫ f, ℓ₁ f ∂(expLinearLift P ℓ₁ lam) - ∫ f, ℓ₁ f ∂P = 0) ∧
      ¬ ((∃ lam : ℝ, ∫ f, ℓ₁ f ∂(expLinearLift P ℓ₁ lam) - ∫ f, ℓ₁ f ∂P = 0) ↔
        0 < Var[ℓ₁; P]) := by
  intro P ℓ₀ ℓ₁
  have hS : (Matrix.diagonal ![(1 : ℝ), 0]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hvar₀ : Var[ℓ₀; P] = 1 := by
    rw [show (⇑ℓ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) = fun x ↦ x 0 from rfl,
      variance_eval_multivariateGaussian hS 0]; simp
  have hvar₁ : Var[ℓ₁; P] = 0 := by
    rw [show (⇑ℓ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) = fun x ↦ x 1 from rfl,
      variance_eval_multivariateGaussian hS 1]; simp
  have hlift₀ : ∀ lam : ℝ, ∫ f, ℓ₁ f ∂(expLinearLift P ℓ₁ lam) - ∫ f, ℓ₁ f ∂P = 0 := fun lam ↦ by
    rw [expectedLift_expLinearLift_eq_mul_variance P ℓ₁ lam, hvar₁, mul_zero]
  exact ⟨inferInstance, fun h0 ↦ by
      have h1 : ℓ₁ (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by rw [h0]; rfl
      linarith [show ℓ₁ (EuclideanSpace.single 1 (1 : ℝ)) = 1 by simp [ℓ₁]],
    by linarith, fun m hm ↦ by linarith [hm ▸ variance_dirac m (X := ℓ₀)],
    hvar₁, hlift₀, fun hiff ↦ by linarith [hiff.mp ⟨0, hlift₀ 0⟩]⟩

/-! ### 5. Non-degenerate stochastic intended-domain joint non-vacuity witness -/

private noncomputable def boolPrefixScore {Ω : Type*} (k : Bool → Bool → ℝ) (σ : ℝ)
    (f μ τ : Bool → ℝ) (βSqrt : ℝ) {t : ℕ} (p : Fin t → Bool) (ε : ℕ → Ω → ℝ)
    (ω : Ω) (z : Bool) : ℝ :=
  μ z + τ z + gpPostMean k σ p (fun i : Fin t ↦ f (p i) + ε i ω - μ (p i) - τ (p i)) z +
    βSqrt * gpPostStd k σ p z

private noncomputable def boolGreedyPrefix {Ω : Type*} (k : Bool → Bool → ℝ) (σ : ℝ)
    (f μ τ : Bool → ℝ) (βSqrt : ℕ → ℝ) (ε : ℕ → Ω → ℝ) : (t : ℕ) → Ω → (Fin t → Bool)
  | 0, _ => Fin.elim0
  | t + 1, ω => let p := boolGreedyPrefix k σ f μ τ βSqrt ε t ω
      Fin.snoc p (decide (boolPrefixScore k σ f μ τ (βSqrt t) p ε ω false <
        boolPrefixScore k σ f μ τ (βSqrt t) p ε ω true))

private noncomputable def boolGreedyTraj {Ω : Type*} (k : Bool → Bool → ℝ) (σ : ℝ)
    (f μ τ : Bool → ℝ) (βSqrt : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Bool :=
  let p := boolGreedyPrefix k σ f μ τ βSqrt ε t ω
  decide (boolPrefixScore k σ f μ τ (βSqrt t) p ε ω false <
    boolPrefixScore k σ f μ τ (βSqrt t) p ε ω true)

private lemma boolGreedyPrefix_apply {Ω : Type*} (k : Bool → Bool → ℝ) (σ : ℝ)
    (f μ τ : Bool → ℝ) (βSqrt : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (i : Fin t) :
    boolGreedyPrefix k σ f μ τ βSqrt ε t ω i = boolGreedyTraj k σ f μ τ βSqrt ε i ω := by
  induction t with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases (by simp [boolGreedyPrefix, boolGreedyTraj])
      (fun j ↦ by simpa [boolGreedyPrefix] using ih j) i

private lemma isLiftedGPSelection_boolGreedyTraj {Ω : Type*} (k : Bool → Bool → ℝ) (σ : ℝ)
    (f μ τ : Bool → ℝ) (βSqrt : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    IsLiftedGPSelection k σ μ τ βSqrt (fun t ↦ boolGreedyTraj k σ f μ τ βSqrt ε t ω)
      (fun t ↦ f (boolGreedyTraj k σ f μ τ βSqrt ε t ω) + ε t ω) := by
  rw [isLiftedGPSelection_iff]; intro t z
  let p := boolGreedyPrefix k σ f μ τ βSqrt ε t ω
  have hsc : ∀ b, liftedUCBScore k σ μ τ (fun n ↦ boolGreedyTraj k σ f μ τ βSqrt ε n ω)
      (fun n ↦ f (boolGreedyTraj k σ f μ τ βSqrt ε n ω) + ε n ω) t (βSqrt t) b =
      boolPrefixScore k σ f μ τ (βSqrt t) p ε ω b := fun b ↦ by
    rw [liftedUCBScore_def, boolPrefixScore,
      show residualLabels (fun n ↦ f (boolGreedyTraj k σ f μ τ βSqrt ε n ω) + ε n ω) μ τ
          (fun n ↦ boolGreedyTraj k σ f μ τ βSqrt ε n ω) t =
          fun i : Fin t ↦ f (p i) + ε i ω - μ (p i) - τ (p i) from funext fun i ↦ by
        rw [residualLabels_apply, ← boolGreedyPrefix_apply k σ f μ τ βSqrt ε t ω i],
      show (fun i : Fin t ↦ boolGreedyTraj k σ f μ τ βSqrt ε i ω) = p from
        funext fun i ↦ (boolGreedyPrefix_apply k σ f μ τ βSqrt ε t ω i).symm]
  rw [hsc z, hsc]; change _ ≤ boolPrefixScore k σ f μ τ (βSqrt t) p ε ω (decide _)
  by_cases hlt : boolPrefixScore k σ f μ τ (βSqrt t) p ε ω false <
      boolPrefixScore k σ f μ τ (βSqrt t) p ε ω true
  · rw [decide_eq_true hlt]; cases z <;> [exact hlt.le; exact le_rfl]
  · rw [decide_eq_false hlt]; cases z <;> [exact le_rfl; exact le_of_not_gt hlt]

private lemma measurable_boolGreedyPrefix_and_traj {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (k : Bool → Bool → ℝ) (σ : ℝ) (f μ τ : Bool → ℝ) (βSqrt : ℕ → ℝ)
    {ε : ℕ → Ω → ℝ} (hε : ∀ n, Measurable[ℱ (n + 1)] (ε n)) (t : ℕ) :
    (∀ i : Fin t, Measurable[ℱ t] (fun ω ↦ boolGreedyPrefix k σ f μ τ βSqrt ε t ω i)) ∧
      Measurable[ℱ t] (boolGreedyTraj k σ f μ τ βSqrt ε t) := by
  have mScore : ∀ {t' : ℕ} (b : ℝ) (p₀ : Fin t' → Bool) (z : Bool),
      Measurable[ℱ t'] (fun ω ↦ boolPrefixScore k σ f μ τ b p₀ ε ω z) := fun {t'} b p₀ z ↦ by
    have hε_i : ∀ i : Fin t', Measurable[ℱ t'] (ε i) := fun i ↦ (hε i).mono (ℱ.mono i.isLt) le_rfl
    simp_rw [boolPrefixScore, gpPostMean_def, dotProduct, Matrix.mulVec, dotProduct]
    exact (measurable_const.add (Finset.measurable_fun_sum _ fun _ _ ↦ measurable_const.mul
      (Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul
        (((measurable_const.add (hε_i j)).sub measurable_const).sub measurable_const)))).add
      measurable_const
  have mDec : ∀ {m : MeasurableSpace Ω} {P : Ω → Prop} [DecidablePred P],
      MeasurableSet[m] {ω | P ω} → Measurable[m] (fun ω ↦ decide (P ω)) := fun {m P _} hP ↦ by
    rw [show (fun ω ↦ decide (P ω)) = fun ω ↦ if P ω then true else false by
      ext ω; by_cases h : P ω <;> simp [h]]
    exact Measurable.ite hP measurable_const measurable_const
  induction t with
  | zero => exact ⟨fun i ↦ i.elim0, mDec (measurableSet_lt
      (mScore (βSqrt 0) Fin.elim0 false) (mScore (βSqrt 0) Fin.elim0 true))⟩
  | succ t ih =>
    have hp : ∀ i : Fin (t + 1),
        Measurable[ℱ (t + 1)] (fun ω ↦ boolGreedyPrefix k σ f μ τ βSqrt ε (t + 1) ω i) :=
      Fin.lastCases (by simp only [boolGreedyPrefix, Fin.snoc_last]
                        exact ih.2.mono (ℱ.mono (Nat.le_succ t)) le_rfl)
        fun j ↦ by simpa [boolGreedyPrefix] using (ih.1 j).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hsc : ∀ z, Measurable[ℱ (t + 1)] (fun ω ↦ boolPrefixScore k σ f μ τ (βSqrt (t + 1))
        (boolGreedyPrefix k σ f μ τ βSqrt ε (t + 1) ω) ε ω z) := fun z ↦ by
      let S : (Fin (t + 1) → Bool) → Set Ω := fun p₀ ↦
        ⋂ i, (fun ω ↦ boolGreedyPrefix k σ f μ τ βSqrt ε (t + 1) ω i) ⁻¹' {p₀ i}
      rw [show (fun ω ↦ boolPrefixScore k σ f μ τ (βSqrt (t + 1))
            (boolGreedyPrefix k σ f μ τ βSqrt ε (t + 1) ω) ε ω z) =
          fun ω ↦ ∑ p₀ : Fin (t + 1) → Bool, (S p₀).indicator
            (fun ω' ↦ boolPrefixScore k σ f μ τ (βSqrt (t + 1)) p₀ ε ω' z) ω by
        ext ω; let pω := boolGreedyPrefix k σ f μ τ βSqrt ε (t + 1) ω
        rw [Finset.sum_eq_single pω]
        · exact (Set.indicator_of_mem (by simp [S, pω])
            (fun ω' ↦ boolPrefixScore k σ f μ τ (βSqrt (t + 1)) pω ε ω' z)).symm
        · exact fun p₀ _ hp₀ ↦ Set.indicator_of_notMem
            (fun h ↦ hp₀ (funext fun i ↦ Eq.symm (by simpa [S] using Set.mem_iInter.mp h i))) _
        · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot]
      exact Finset.measurable_fun_sum _ fun p₀ _ ↦ (mScore (βSqrt (t + 1)) p₀ z).indicator
        (MeasurableSet.iInter fun i ↦ hp i (measurableSet_singleton (p₀ i)))
    exact ⟨hp, mDec (measurableSet_lt (hsc false) (hsc true))⟩

/-- **Intended-domain stochastic joint non-vacuity witness**: on `Bool` with non-diagonal
strictly PD kernel `k b₁ b₂ = if b₁ = b₂ then 1 else 1 / 2`, genuine RKHS `H`, `f₀ : H`,
`a ≥ 0` (`0 < c < 1`), `lam = c / ‖g‖`, and `N(0, 1)` noise on `Ω = ℕ → ℝ`, all measurability,
conditional sub-Gaussianity, selection, and `(1 - δ)` bounds hold jointly. -/
theorem exists_liftedGPUCB_joint_nonvacuity_witness :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    ∃ (k : Bool → Bool → ℝ) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H Bool ℝ)
      (f₀ : H) (a : Bool → ℝ) (ℱ : Filtration ℕ inferInstance) (x : ℕ → (ℕ → ℝ) → Bool),
      (∀ b₁ b₂, RKHS.kernel H b₁ b₂ 1 = k b₁ b₂) ∧
      Continuous (Function.uncurry k) ∧ Matrix.PosDef k ∧ (∀ b, k b b = 1) ∧
      0 < k false true ∧ k false true < 1 ∧
      f₀ false ≠ f₀ true ∧ ‖f₀‖ = 1 ∧ (∀ b, 0 ≤ a b) ∧
      let g := rkhsPrefDir H id a
      let c := radiusAlignment f₀ g 1
      let lam := c * 1 / ‖g‖
      let τ := rkhsLift H id a lam
      let B_in := alignedRadiusBound 1 c
      let βSqrt : ℕ → ℝ := fun t ↦ Real.sqrt (ucbBetaParam k 1 1 (1 / 2) t B_in)
      let y : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ f₀ (x n ω) + ε n ω
      g ≠ 0 ∧ 0 < c ∧ c < 1 ∧ B_in < 1 ∧ 0 < lam ∧
      0 < inRegionRadius f₀ τ ∧ inRegionRadius f₀ τ ≤ B_in ∧
      iIndepFun ε P ∧ (∀ n, HasLaw (ε n) (gaussianReal 0 1) P) ∧
      (∀ n, Measurable[ℱ n] (x n)) ∧
      (∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω))) ∧
      (∀ n, Measurable[ℱ (n + 1)] (ε n)) ∧
      (∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) ((1 : ℝ) ^ 2).toNNReal P) ∧
      (∀ ω, IsLiftedGPSelection k 1 0 τ βSqrt (fun t ↦ x t ω) (fun t ↦ y t ω)) ∧
      1 - 1 / 2 ≤ P.real {ω | ∀ (n : ℕ) (z : Bool),
        |residualElement f₀ τ z -
            gpPostMean k 1 (fun i : Fin n ↦ x i ω)
              (residualLabels (fun t ↦ y t ω) 0 τ (fun t ↦ x t ω) n) z| ≤
          βSqrt n * gpPostStd k 1 (fun i : Fin n ↦ x i ω) z} := by
  intro P ε
  let k : Bool → Bool → ℝ := fun b₁ b₂ ↦ if b₁ = b₂ then 1 else 1 / 2
  have hk_posDef : Matrix.PosDef k := by
    change Matrix.PosDef (Matrix.of k); rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; cases i <;> cases j <;> rfl, fun v hv ↦ ?_⟩
    rw [show star v ⬝ᵥ ((Matrix.of k) *ᵥ v) = (v false + v true / 2) ^ 2 + 3 / 4 * v true ^ 2 by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_bool, Matrix.of_apply, k,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring]
    by_cases hvt : v true = 0
    · rw [hvt]
      simpa using sq_pos_of_ne_zero fun hvf ↦ hv (funext fun b ↦ by cases b <;> assumption)
    · linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (sq_pos_of_ne_zero hvt),
        sq_nonneg (v false + v true / 2)]
  have hk : Matrix.PosSemidef k := hk_posDef.posSemidef
  let H := hk.KolmogorovSpace; let _ : RKHS ℝ H Bool ℝ := hk.rkhs
  have hker := hk.rkhs_kernel_one
  let f₀ : H := RKHS.kerFun H true 1; let a : Bool → ℝ := fun b ↦ if b then 0 else 1
  let g : H := rkhsPrefDir H id a
  have hg_eq : g = RKHS.kerFun H false 1 := by dsimp only [g]; rw [rkhsPrefDir_def]; simp [a]
  have hf₀_eval : f₀ false = 1 / 2 ∧ f₀ true = 1 :=
    ⟨by change RKHS.kerFun H true 1 false = 1 / 2; rw [RKHS.kerFun_apply, hker]; simp [k],
      by change RKHS.kerFun H true 1 true = 1; rw [RKHS.kerFun_apply, hker]; simp [k]⟩
  have hnorm_ker : ∀ b, ‖RKHS.kerFun H b 1‖ = 1 := fun b ↦ (sq_eq_one_iff.mp (by
    rw [← real_inner_self_eq_norm_sq, ← RKHS.kernel_inner, hker]; simp [k])).resolve_right
    (by linarith [norm_nonneg (RKHS.kerFun H b 1)])
  have hf₀_norm : ‖f₀‖ = 1 := hnorm_ker true
  have hg_norm : ‖g‖ = 1 := hg_eq ▸ hnorm_ker false
  have hc_eq : radiusAlignment f₀ g 1 = 1 / 2 := by
    rw [radiusAlignment_def, hg_norm, hg_eq, show ⟪f₀, RKHS.kerFun H false 1⟫_ℝ = 1 / 2 by
      rw [show f₀ = RKHS.kerFun H true 1 from rfl, ← RKHS.kernel_inner, hker]; simp [k]]; norm_num
  set c := radiusAlignment f₀ g 1; set lam := c * 1 / ‖g‖
  have hlam_eq : lam = 1 / 2 := by rw [show lam = c * 1 / ‖g‖ from rfl, hc_eq, hg_norm]; norm_num
  set τ := rkhsLift H id a lam; set B_in := alignedRadiusBound 1 c
  have hBin_lt : B_in < 1 :=
    alignedRadiusBound_lt zero_lt_one (by rw [hc_eq]; norm_num) (by rw [hc_eq]; norm_num)
  have hBin_ge : inRegionRadius f₀ τ ≤ B_in := by
    rw [inRegionRadius_def, show τ = lam • g from rkhsLift_def H id a lam]
    change ‖f₀ - lam • g‖ ≤ alignedRadiusBound 1 c
    rw [alignedRadiusBound_def]; exact norm_sub_smul_le_aligned_of_step hf₀_norm.le rfl
  let ℱ : Filtration ℕ inferInstance := noiseFiltration ε measurable_pi_apply
  have hε_succ := measurable_noiseFiltration_succ ε measurable_pi_apply
  have hcond := hasCondSubgaussianMGF_noiseFiltration measurable_pi_apply
    iIndepFun_coord_iidStdGaussianMeasure hasSubgaussianMGF_coord_iidStdGaussianMeasure
  let βSqrt : ℕ → ℝ := fun t ↦ Real.sqrt (ucbBetaParam k 1 1 (1 / 2) t B_in)
  let x : ℕ → (ℕ → ℝ) → Bool := boolGreedyTraj k 1 f₀ 0 τ βSqrt ε
  let y : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ f₀ (x n ω) + ε n ω
  have hx_meas : ∀ n, Measurable[ℱ n] (x n) := fun n ↦
    (measurable_boolGreedyPrefix_and_traj k 1 f₀ 0 τ βSqrt hε_succ n).2
  have hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)) :=
    measurable_kernel_of_compactSpace continuous_of_discreteTopology hx_meas
  let yRes : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ residualElement f₀ τ (x n ω) + ε n ω
  have hres_norm : ‖residualElement f₀ τ‖ ≤ B_in := by
    rw [residualElement_def, ← inRegionRadius_def]; exact hBin_ge
  have hk_le : ∀ b, k b b ≤ 1 := fun b ↦ by cases b <;> simp [k]
  have hconf := measureReal_forall_abs_sub_gpPostMean_le_max_add_one hker hk_le hres_norm
    zero_lt_one zero_le_one
    (fun _ _ ↦ rfl : ∀ n ω, yRes n ω = residualElement f₀ τ (x n ω) + ε n ω)
    hk_meas hε_succ hcond (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  refine ⟨k, H, inferInstance, inferInstance, inferInstance, inferInstance, f₀, a, ℱ, x, hker,
    continuous_of_discreteTopology, hk_posDef, fun b ↦ by cases b <;> simp [k], by simp [k],
    by simp [k]; norm_num, by rw [hf₀_eval.1, hf₀_eval.2]; norm_num, hf₀_norm,
    fun b ↦ by cases b <;> norm_num [a],
    fun h0 ↦ by have hg0 : g = 0 := h0; rw [hg0, norm_zero] at hg_norm; norm_num at hg_norm,
    by change 0 < c; rw [hc_eq]; norm_num, by change c < 1; rw [hc_eq]; norm_num, hBin_lt,
    by change 0 < lam; rw [hlam_eq]; norm_num, by
      rw [inRegionRadius_def, norm_pos_iff]; intro h0
      have htrue : (f₀ - τ) true = 3 / 4 := by
        rw [← residualElement_def, residualElement_apply, hf₀_eval.2, rkhsLift_apply_kernel hker,
          hlam_eq, Fintype.sum_bool]; norm_num [a, k]
      linarith [show (f₀ - τ) true = 0 by rw [h0]; simp], hBin_ge,
    iIndepFun_coord_iidStdGaussianMeasure, hasLaw_coord_iidStdGaussianMeasure, hx_meas, hk_meas,
    hε_succ, hcond, isLiftedGPSelection_boolGreedyTraj k 1 f₀ 0 τ βSqrt ε, ?_⟩
  refine hconf.trans_eq (congrArg P.real (Set.ext fun ω ↦ forall_congr' fun n ↦
    forall_congr' fun z ↦ by
      rw [show (fun i : Fin n ↦ yRes i ω) =
          residualLabels (fun t ↦ y t ω) 0 τ (fun t ↦ x t ω) n by
            ext i; simp [yRes, y, residualLabels_apply, residualElement_apply]; ring,
        show B_in + 1⁻¹ * 1 * Real.sqrt (2 * (gpMaxInfoGain k 1 n + 1 + Real.log (1 / (1 / 2)))) =
          βSqrt n by dsimp only [βSqrt]; rw [sqrt_ucbBetaParam k 1 zero_le_one (1 / 2) n
            (alignedRadiusBound_nonneg zero_le_one c), abs_one]]))

end Papers.arxiv_2605_17976
