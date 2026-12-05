module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Kei Hirose, "Consistency
   of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis",
   arXiv:2604.07998, https://arxiv.org/abs/2604.07998. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07998.Defs
public import Papers.arxiv_2604_07998.CovarianceCompactness

import PaperLib.Probability.Concentration.IntegrableLil
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Empirical-Process and Iterated-Logarithm Bounds

This module formalizes Lemma `lem:lil` (almost-sure law-of-the-iterated-logarithm rates
`‖X̄_n - μ_0‖ = O(√(log log n / n))` and `‖S_n - Σ_0‖_F = O(√(log log n / n))` under assumption
`(M1)`) and Lemma `lem:uniform` (uniform approximation of the profiled log-likelihood
`ℓ̃_n(Σ)` by `n Q(Σ)` on compact subsets `𝒮 ⊆ 𝕊_{++}^p`) from Appendix A.2.2 of Nguyen and
Hirose (`arXiv:2604.07998`).

## Main declarations

- `Papers.arxiv_2604_07998.centeredSampleCov`,
  `Papers.arxiv_2604_07998.centeredSampleCov_def`,
  `Papers.arxiv_2604_07998.sampleCov_eq_centeredSampleCov_sub_vecMulVec`,
  `Papers.arxiv_2604_07998.frobenius_norm_vecMulVec_self`,
  `Papers.arxiv_2604_07998.frobenius_norm_vecMulVec_ofLp_self`: algebraic decomposition of the
  sample covariance matrix and Frobenius norm of rank-one outer products.
- `Papers.arxiv_2604_07998.sampleMean_sub_mean_ae_eventually_le`,
  `Papers.arxiv_2604_07998.sampleCov_sub_cov_ae_eventually_le`: Lemma `lem:lil`.
- `Papers.arxiv_2604_07998.profiledLogLik_sub_mul_popCriterion_eq`,
  `Papers.arxiv_2604_07998.abs_trace_mul_le_frobenius`,
  `Papers.arxiv_2604_07998.abs_profiledLogLik_sub_mul_popCriterion_le`,
  `Papers.arxiv_2604_07998.sup_abs_profiledLogLik_sub_mul_popCriterion_ae_eventually_le`,
  `Papers.arxiv_2604_07998.tendsto_uniform_div_n_profiledLogLik_sub_popCriterion`:
  Lemma `lem:uniform`.

## Source correspondence

- Appendix A.2.2 (`lem:lil`): `centeredSampleCov`, `centeredSampleCov_def`,
  `sampleCov_eq_centeredSampleCov_sub_vecMulVec`, `frobenius_norm_vecMulVec_self`,
  `frobenius_norm_vecMulVec_ofLp_self`, `sampleMean_sub_mean_ae_eventually_le`,
  `sampleCov_sub_cov_ae_eventually_le`.
- Appendix A.2.2 (`lem:uniform`): `profiledLogLik_sub_mul_popCriterion_eq`,
  `abs_trace_mul_le_frobenius`, `abs_profiledLogLik_sub_mul_popCriterion_le`,
  `sup_abs_profiledLogLik_sub_mul_popCriterion_ae_eventually_le`,
  `tendsto_uniform_div_n_profiledLogLik_sub_popCriterion`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2604_07998

/-! ### 1. Algebraic Sample-Covariance Decomposition and Rank-One Frobenius Norm -/

section SampleCovAlgebra

variable {Ω : Type*} {p : ℕ}

/-- Oracle second-moment matrix around the true mean `μ₀`:
`S̃_n = n⁻¹ ∑_{t < n} (X_t - μ_0)(X_t - μ_0)ᵀ`. -/
noncomputable def centeredSampleCov (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (μ₀ : EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n,
    Matrix.vecMulVec (X t ω - μ₀).ofLp (X t ω - μ₀).ofLp

/-- Definitional unfolding of `centeredSampleCov`. -/
lemma centeredSampleCov_def (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (μ₀ : EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω) :
    centeredSampleCov X μ₀ n ω = ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n,
      Matrix.vecMulVec (X t ω - μ₀).ofLp (X t ω - μ₀).ofLp := by
  unfold centeredSampleCov
  rfl

/-- Algebraic sample-covariance identity for `n ≠ 0`:
`S_n = S̃_n - (X̄_n - μ_0)(X̄_n - μ_0)ᵀ`. -/
theorem sampleCov_eq_centeredSampleCov_sub_vecMulVec
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (μ₀ : EuclideanSpace ℝ (Fin p))
    {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    sampleCov X n ω = centeredSampleCov X μ₀ n ω -
      Matrix.vecMulVec (sampleMean X n ω - μ₀).ofLp (sampleMean X n ω - μ₀).ofLp := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsum_coord : ∀ i : Fin p,
      ∑ t ∈ Finset.range n, (X t ω i - μ₀ i) = (n : ℝ) * (sampleMean X n ω i - μ₀ i) := by
    intro i
    have hmean_i : sampleMean X n ω i = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, X t ω i := by
      rw [sampleMean_def]
      simp [smul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hmean_i]
    field_simp [hnr]
  ext i j
  rw [sampleCov_def, centeredSampleCov_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    PiLp.sub_apply, smul_eq_mul]
  have hexpand : ∀ t ∈ Finset.range n,
      (X t ω i - sampleMean X n ω i) * (X t ω j - sampleMean X n ω j) =
        (X t ω i - μ₀ i) * (X t ω j - μ₀ j) -
        (X t ω i - μ₀ i) * (sampleMean X n ω j - μ₀ j) -
        (sampleMean X n ω i - μ₀ i) * (X t ω j - μ₀ j) +
        (sampleMean X n ω i - μ₀ i) * (sampleMean X n ω j - μ₀ j) := by
    intro t _
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, hsum_coord i, hsum_coord j]
  field_simp [hnr]
  ring

/-- The Frobenius norm of a symmetric rank-one outer product `v vᵀ` equals `vᵀ v`. -/
theorem frobenius_norm_vecMulVec_self (v : Fin p → ℝ) :
    ‖Matrix.vecMulVec v v‖ = dotProduct v v := by
  have hdot_nn : 0 ≤ dotProduct v v := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsq : ‖Matrix.vecMulVec v v‖ ^ 2 = (dotProduct v v) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, Real.rpow_two, ← sq, sq_abs,
        dotProduct]
      calc
        ∑ i : Fin p, ∑ j : Fin p, (v i * v j) ^ 2
            = ∑ i : Fin p, (v i ^ 2) * ∑ j : Fin p, v j ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin p, v i ^ 2) * ∑ j : Fin p, v j ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = (∑ i : Fin p, v i ^ 2) ^ 2 := (sq _).symm
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hdot_nn).mp hsq

/-- The Frobenius norm of the rank-one outer product `x xᵀ` for `x : EuclideanSpace ℝ (Fin p)`
equals `‖x‖ ^ 2`. -/
theorem frobenius_norm_vecMulVec_ofLp_self (x : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.vecMulVec x.ofLp x.ofLp‖ = ‖x‖ ^ 2 := by
  rw [frobenius_norm_vecMulVec_self, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

end SampleCovAlgebra

/-! ### 2. Iterated-Logarithm Bounds (`lem:lil`) -/

section IteratedLogarithmBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
  [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]

private lemma integrable_of_integrable_norm_pow_four [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hmeas : Measurable X)
    (hfourth : Integrable (fun ω ↦ ‖X ω‖ ^ 4) P) :
    Integrable X P := by
  refine (hfourth.add (integrable_const (1 : ℝ))).mono'
    (hmeas.aestronglyMeasurable (μ := P)) (ae_of_all _ fun ω ↦ ?_)
  rw [Pi.add_apply]
  have hx_nn : 0 ≤ ‖X ω‖ := norm_nonneg _
  rcases le_total ‖X ω‖ 1 with hle | hge
  · have : 0 ≤ ‖X ω‖ ^ 4 := by positivity
    linarith
  · have h1 : ‖X ω‖ ≤ ‖X ω‖ ^ 2 := by nlinarith
    have h2 : ‖X ω‖ ^ 2 ≤ ‖X ω‖ ^ 4 := by nlinarith [sq_nonneg (‖X ω‖ ^ 2 - 1)]
    linarith

private lemma memLp_two_norm_of_integrable_norm_pow_four [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hmeas : Measurable X)
    (hfourth : Integrable (fun ω ↦ ‖X ω‖ ^ 4) P) :
    MemLp (fun ω ↦ ‖X ω‖) 2 P := by
  refine (memLp_two_iff_integrable_sq (hmeas.norm.aestronglyMeasurable (μ := P))).mpr ?_
  refine (hfourth.add (integrable_const (1 : ℝ))).mono
    ((hmeas.norm.pow_const 2).aestronglyMeasurable (μ := P)) (ae_of_all _ fun ω ↦ ?_)
  have h1 : 0 ≤ (‖X ω‖ ^ 2 - 1) ^ 2 := sq_nonneg _
  have h4_nn : 0 ≤ ‖X ω‖ ^ 4 := by positivity
  rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  nlinarith

private lemma one_lt_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    1 < Real.log (n : ℝ) := by
  have hexp1 : Real.exp 1 < (16 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn16)

private lemma zero_lt_log_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) :=
  Real.log_pos (one_lt_log_of_sixteen_le hn)

private lemma log_log_div_le_one_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    Real.log (Real.log (n : ℝ)) / (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le hn)
  have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have h2 : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  rw [div_le_one hn_pos]
  exact h1.trans h2

private lemma inv_mul_sqrt_mul_log_log_eq {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) =
      Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := (zero_lt_log_log_of_sixteen_le hn).le
  calc
    (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
        = Real.sqrt (((n : ℝ)⁻¹) ^ 2) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          rw [Real.sqrt_sq (inv_nonneg.mpr hn_pos.le)]
    _ = Real.sqrt (((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
          congr 1
          field_simp [hn_pos.ne']

/-- **Lemma `lem:lil` (sample mean rate)**: under assumption `(M1)`, there exists a deterministic
constant `C > 0` such that almost surely eventually
`‖X̄_n - μ_0‖ ≤ C √(log log n / n)`. -/
theorem sampleMean_sub_mean_ae_eventually_le [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    (hmeas : ∀ t : ℕ, Measurable (X t))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (X t) (X 0) P P)
    (hfourth : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 4) P)
    (hmean : ∫ ω, X 0 ω ∂P = μ₀) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      ‖sampleMean X n ω - μ₀‖ ≤
        C * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  have hX0_int : Integrable (X 0) P := integrable_of_integrable_norm_pow_four (hmeas 0) hfourth
  have hX0_norm : MemLp (fun ω ↦ ‖X 0 ω‖) 2 P :=
    memLp_two_norm_of_integrable_norm_pow_four (hmeas 0) hfourth
  have hcoord : ∀ j : Fin p, Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ x j) := fun j ↦
    (continuous_apply j).comp (EuclideanSpace.equiv (Fin p) ℝ).continuous
  have h_coord_lil : ∀ j : Fin p,
      ∃ Cj > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
        |∑ t ∈ Finset.range n, (X t ω j - μ₀ j)| ≤
          Cj * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    intro j
    let φ : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦ x j - μ₀ j
    have hφ : Continuous φ := (hcoord j).sub continuous_const
    have hind_j : ProbabilityTheory.iIndepFun (fun t ω ↦ X t ω j - μ₀ j) P :=
      hindep.comp (fun _ ↦ φ) fun _ ↦ hφ.measurable
    have hident_j : ∀ t : ℕ,
        ProbabilityTheory.IdentDistrib (fun ω ↦ X t ω j - μ₀ j)
          (fun ω ↦ X 0 ω j - μ₀ j) P P := fun t ↦
      (hident t).comp hφ.measurable
    have hX0_coord : MemLp (fun ω ↦ X 0 ω j) 2 P := by
      refine hX0_norm.mono' ((hcoord j).measurable.comp (hmeas 0)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X 0 ω) j
    have hX0_j : MemLp (fun ω ↦ X 0 ω j - μ₀ j) 2 P := hX0_coord.sub (memLp_const (μ₀ j))
    have hmean_coord : ∫ ω, X 0 ω j ∂P = μ₀ j := by
      have hproj := ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) j) hX0_int
      simpa [hmean] using hproj
    have hmean_j : ∫ ω, (X 0 ω j - μ₀ j) ∂P = 0 := by
      rw [integral_sub (hX0_coord.integrable one_le_two) (integrable_const (μ₀ j)),
        hmean_coord, integral_const, probReal_univ, one_smul, sub_self]
    exact hind_j.exists_ae_eventually_abs_sum_range_le_of_memLp_two hident_j hX0_j hmean_j
  choose Cj hCj_pos hCj_ae using h_coord_lil
  let Ccoord : ℝ := 1 + ∑ j : Fin p, Cj j
  have hCcoord_pos : 0 < Ccoord := by
    dsimp only [Ccoord]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hCj_pos j).le]
  have hCj_le : ∀ j : Fin p, Cj j ≤ Ccoord := fun j ↦ by
    have hle : Cj j ≤ ∑ k : Fin p, Cj k :=
      Finset.single_le_sum (fun k _ ↦ (hCj_pos k).le) (Finset.mem_univ j)
    dsimp only [Ccoord]; linarith
  let C : ℝ := (Real.sqrt (p : ℝ) + 1) * Ccoord
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [ae_all_iff.mpr hCj_ae] with ω hω
  rw [← eventually_all] at hω
  filter_upwards [hω, eventually_ge_atTop 16] with n hn hn16
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set r : ℝ := Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  let M : ℝ := Ccoord * r
  have hM_nn : 0 ≤ M := mul_nonneg hCcoord_pos.le hr_nn
  have hcoord_bound : ∀ j : Fin p, |sampleMean X n ω j - μ₀ j| ≤ M := by
    intro j
    have heq : sampleMean X n ω j - μ₀ j = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (X t ω j - μ₀ j) := by
      rw [sampleMean_def]
      simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hnr]
    rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc
      (n : ℝ)⁻¹ * |∑ t ∈ Finset.range n, (X t ω j - μ₀ j)|
          ≤ (n : ℝ)⁻¹ * (Cj j * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hn j) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = Cj j * r := by
            dsimp only [r]
            rw [← inv_mul_sqrt_mul_log_log_eq hn16]
            ring
      _ ≤ M := mul_le_mul_of_nonneg_right (hCj_le j) hr_nn
  have hnorm_sq : ‖sampleMean X n ω - μ₀‖ ^ 2 ≤ (p : ℝ) * M ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin p, ‖(sampleMean X n ω - μ₀) j‖ ^ 2
          = ∑ j : Fin p, |sampleMean X n ω j - μ₀ j| ^ 2 := by
            simp only [Real.norm_eq_abs, PiLp.sub_apply]
      _ ≤ ∑ _j : Fin p, M ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord_bound j) 2
      _ = (p : ℝ) * M ^ 2 := by simp
  calc
    ‖sampleMean X n ω - μ₀‖
        ≤ Real.sqrt ((p : ℝ) * M ^ 2) := Real.le_sqrt_of_sq_le hnorm_sq
    _ = Real.sqrt (p : ℝ) * M := by
          rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq hM_nn]
    _ ≤ (Real.sqrt (p : ℝ) + 1) * M := by gcongr; linarith
    _ = C * r := by dsimp only [C, M]; ring

private lemma memLp_two_centered_entry_prod [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hmeas : Measurable X)
    (hfourth : Integrable (fun ω ↦ ‖X ω‖ ^ 4) P)
    (μ₀ : EuclideanSpace ℝ (Fin p)) (S₀ : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    MemLp (fun ω ↦ (X ω i - μ₀ i) * (X ω j - μ₀ j) - S₀ i j) 2 P := by
  have hcoord : ∀ k : Fin p, Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ x k) := fun k ↦
    (continuous_apply k).comp (EuclideanSpace.equiv (Fin p) ℝ).continuous
  have hcont : Continuous
      (fun x : EuclideanSpace ℝ (Fin p) ↦ (x i - μ₀ i) * (x j - μ₀ j)) :=
    ((hcoord i).sub continuous_const).mul ((hcoord j).sub continuous_const)
  have hprod_mem : MemLp (fun ω ↦ (X ω i - μ₀ i) * (X ω j - μ₀ j)) 2 P := by
    refine (memLp_two_iff_integrable_sq (hcont.measurable.comp hmeas).aestronglyMeasurable).mpr ?_
    have hdom : Integrable (fun ω ↦ 8 * (‖X ω‖ ^ 4 + ‖μ₀‖ ^ 4)) P :=
      (hfourth.add (integrable_const _)).const_mul 8
    refine hdom.mono (((hcont.measurable.comp hmeas).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    have hi_le : |X ω i - μ₀ i| ≤ ‖X ω - μ₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω - μ₀) i
    have hj_le : |X ω j - μ₀ j| ≤ ‖X ω - μ₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω - μ₀) j
    have hprod_le : |(X ω i - μ₀ i) * (X ω j - μ₀ j)| ≤ ‖X ω - μ₀‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hi_le hj_le (abs_nonneg _) (norm_nonneg _)
    have htri : ‖X ω - μ₀‖ ≤ ‖X ω‖ + ‖μ₀‖ := norm_sub_le _ _
    have hpow2 : (‖X ω‖ + ‖μ₀‖) ^ 2 ≤ 2 * (‖X ω‖ ^ 2 + ‖μ₀‖ ^ 2) := by
      nlinarith [sq_nonneg (‖X ω‖ - ‖μ₀‖)]
    have hpow4 : (‖X ω‖ + ‖μ₀‖) ^ 4 ≤ 8 * (‖X ω‖ ^ 4 + ‖μ₀‖ ^ 4) := by
      have hsq : ((‖X ω‖ + ‖μ₀‖) ^ 2) ^ 2 ≤ (2 * (‖X ω‖ ^ 2 + ‖μ₀‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hpow2 2
      have hsq2 : (‖X ω‖ ^ 2 + ‖μ₀‖ ^ 2) ^ 2 ≤ 2 * (‖X ω‖ ^ 4 + ‖μ₀‖ ^ 4) := by
        nlinarith [sq_nonneg (‖X ω‖ ^ 2 - ‖μ₀‖ ^ 2)]
      linarith [show (‖X ω‖ + ‖μ₀‖) ^ 4 = ((‖X ω‖ + ‖μ₀‖) ^ 2) ^ 2 by ring]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← sq_abs]
    calc
      |(X ω i - μ₀ i) * (X ω j - μ₀ j)| ^ 2
          ≤ (‖X ω - μ₀‖ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hprod_le 2
      _ = ‖X ω - μ₀‖ ^ 4 := by ring
      _ ≤ (‖X ω‖ + ‖μ₀‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
      _ ≤ 8 * (‖X ω‖ ^ 4 + ‖μ₀‖ ^ 4) := hpow4
  exact hprod_mem.sub (memLp_const (S₀ i j))

/-- **Lemma `lem:lil` (sample covariance Frobenius rate)**: under assumption `(M1)`, there exists a
deterministic constant `C > 0` such that almost surely eventually
`‖S_n - Σ_0‖_F ≤ C √(log log n / n)`. -/
theorem sampleCov_sub_cov_ae_eventually_le [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (hmeas : ∀ t : ℕ, Measurable (X t))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (X t) (X 0) P P)
    (hfourth : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 4) P)
    (hmean : ∫ ω, X 0 ω ∂P = μ₀)
    (hcov : ∀ i j : Fin p, ∫ ω, (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j) ∂P = S₀ i j) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      ‖sampleCov X n ω - S₀‖ ≤
        C * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  let Z : Fin p × Fin p → ℕ → Ω → ℝ := fun ij t ω ↦
    (X t ω ij.1 - μ₀ ij.1) * (X t ω ij.2 - μ₀ ij.2) - S₀ ij.1 ij.2
  have hcoord : ∀ k : Fin p, Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ x k) := fun k ↦
    (continuous_apply k).comp (EuclideanSpace.equiv (Fin p) ℝ).continuous
  have h_entry : ∀ ij : Fin p × Fin p,
      ∃ Cij > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
        |∑ t ∈ Finset.range n, Z ij t ω| ≤
          Cij * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    intro ij
    let φ : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦
      (x ij.1 - μ₀ ij.1) * (x ij.2 - μ₀ ij.2) - S₀ ij.1 ij.2
    have hφ : Continuous φ :=
      (((hcoord ij.1).sub continuous_const).mul ((hcoord ij.2).sub continuous_const)).sub
        continuous_const
    have hindZ : ProbabilityTheory.iIndepFun (Z ij) P :=
      hindep.comp (fun _ ↦ φ) fun _ ↦ hφ.measurable
    have hidentZ : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (Z ij t) (Z ij 0) P P := fun t ↦
      (hident t).comp hφ.measurable
    have hZ0_mem : MemLp (Z ij 0) 2 P :=
      memLp_two_centered_entry_prod (hmeas 0) hfourth μ₀ S₀ ij.1 ij.2
    have hmeanZ : ∫ ω, Z ij 0 ω ∂P = 0 := by
      dsimp only [Z]
      have hprod_int : Integrable (fun ω ↦ (X 0 ω ij.1 - μ₀ ij.1) * (X 0 ω ij.2 - μ₀ ij.2)) P := by
        have h1 : (fun ω ↦ (X 0 ω ij.1 - μ₀ ij.1) * (X 0 ω ij.2 - μ₀ ij.2)) =
            fun ω ↦ Z ij 0 ω + S₀ ij.1 ij.2 := by
          ext ω; dsimp only [Z]; ring
        rw [h1]
        exact (hZ0_mem.integrable one_le_two).add (integrable_const _)
      rw [integral_sub hprod_int (integrable_const _), hcov ij.1 ij.2, integral_const,
        probReal_univ, one_smul, sub_self]
    exact hindZ.exists_ae_eventually_abs_sum_range_le_of_memLp_two hidentZ hZ0_mem hmeanZ
  choose Cij hCij_pos hCij_ae using h_entry
  let C₁ : ℝ := 1 + ∑ ij : Fin p × Fin p, Cij ij
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    linarith [Finset.sum_nonneg fun ij (_ : ij ∈ Finset.univ) ↦ (hCij_pos ij).le]
  have hCij_le : ∀ ij : Fin p × Fin p, Cij ij ≤ C₁ := fun ij ↦ by
    have hle : Cij ij ≤ ∑ kl : Fin p × Fin p, Cij kl :=
      Finset.single_le_sum (fun kl _ ↦ (hCij_pos kl).le) (Finset.mem_univ ij)
    dsimp only [C₁]; linarith
  obtain ⟨C₂, hC₂_pos, hae_mean⟩ :=
    sampleMean_sub_mean_ae_eventually_le hmeas hindep hident hfourth hmean
  let C : ℝ := (p : ℝ) * C₁ + C₂ ^ 2
  have hC_pos : 0 < C := by
    dsimp only [C]
    have h1 : 0 ≤ (p : ℝ) * C₁ := mul_nonneg (Nat.cast_nonneg p) hC₁_pos.le
    have h2 : 0 < C₂ ^ 2 := sq_pos_of_pos hC₂_pos
    linarith
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [ae_all_iff.mpr hCij_ae, hae_mean] with ω hω_cov hω_mean
  rw [← eventually_all] at hω_cov
  filter_upwards [hω_cov, hω_mean, eventually_ge_atTop 16] with n hn_cov hn_mean hn16
  have hn_ne : n ≠ 0 := by omega
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  set r : ℝ := Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le_one : r ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (log_log_div_le_one_of_sixteen_le hn16)
  have hentry_bound : ∀ i j : Fin p, |(centeredSampleCov X μ₀ n ω - S₀) i j| ≤ C₁ * r := by
    intro i j
    have heq : (centeredSampleCov X μ₀ n ω - S₀) i j =
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Z (i, j) t ω := by
      rw [centeredSampleCov_def]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
        PiLp.sub_apply, smul_eq_mul, Z, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp [hnr]
    rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc
      (n : ℝ)⁻¹ * |∑ t ∈ Finset.range n, Z (i, j) t ω|
          ≤ (n : ℝ)⁻¹ * (Cij (i, j) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hn_cov (i, j)) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = Cij (i, j) * r := by
            dsimp only [r]
            rw [← inv_mul_sqrt_mul_log_log_eq hn16]
            ring
      _ ≤ C₁ * r := mul_le_mul_of_nonneg_right (hCij_le (i, j)) hr_nn
  have hcentered_norm : ‖centeredSampleCov X μ₀ n ω - S₀‖ ≤ (p : ℝ) * C₁ * r := by
    have hsq : ‖centeredSampleCov X μ₀ n ω - S₀‖ ^ 2 ≤ ((p : ℝ) * C₁ * r) ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
      · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
        calc
          ∑ i : Fin p, ∑ j : Fin p, ((centeredSampleCov X μ₀ n ω - S₀) i j) ^ 2
              ≤ ∑ _i : Fin p, ∑ _j : Fin p, (C₁ * r) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hentry_bound i j) 2
          _ = ((p : ℝ) * C₁ * r) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hdecomp : sampleCov X n ω - S₀ = (centeredSampleCov X μ₀ n ω - S₀) -
      Matrix.vecMulVec (sampleMean X n ω - μ₀).ofLp (sampleMean X n ω - μ₀).ofLp := by
    rw [sampleCov_eq_centeredSampleCov_sub_vecMulVec X μ₀ hn_ne ω, sub_right_comm]
  calc
    ‖sampleCov X n ω - S₀‖
        ≤ ‖centeredSampleCov X μ₀ n ω - S₀‖ +
            ‖Matrix.vecMulVec (sampleMean X n ω - μ₀).ofLp (sampleMean X n ω - μ₀).ofLp‖ := by
          rw [hdecomp]; exact norm_sub_le _ _
    _ = ‖centeredSampleCov X μ₀ n ω - S₀‖ + ‖sampleMean X n ω - μ₀‖ ^ 2 := by
          rw [frobenius_norm_vecMulVec_ofLp_self]
    _ ≤ (p : ℝ) * C₁ * r + (C₂ * r) ^ 2 := by
          gcongr
    _ = ((p : ℝ) * C₁ + C₂ ^ 2 * r) * r := by ring
    _ ≤ ((p : ℝ) * C₁ + C₂ ^ 2 * 1) * r := by
          gcongr
    _ = C * r := by dsimp only [C]; ring

end IteratedLogarithmBounds

/-! ### 3. Uniform Approximation on Compact Covariance Sets (`lem:uniform`) -/

section UniformApproximation

variable {Ω : Type*} {p : ℕ}

/-- Exact algebraic difference between the profiled Gaussian log-likelihood `ℓ̃_n(Σ)` and
`n Q(Σ)`: `ℓ̃_n(Σ) - n Q(Σ) = -(n / 2) tr((S_n - Σ_0) Σ⁻¹)`. -/
theorem profiledLogLik_sub_mul_popCriterion_eq
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω)
    (S₀ S : Matrix (Fin p) (Fin p) ℝ) :
    profiledLogLik X n ω S - (n : ℝ) * popCriterion S₀ S =
      -((n : ℝ) / 2) * ((sampleCov X n ω - S₀) * S⁻¹).trace := by
  rw [profiledLogLik_def, popCriterion_def, Matrix.sub_mul, Matrix.trace_sub]
  ring

/-- Frobenius Cauchy–Schwarz inequality for matrix trace: `|tr(A B)| ≤ ‖A‖_F ‖B‖_F`. -/
theorem abs_trace_mul_le_frobenius (A B : Matrix (Fin p) (Fin p) ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have htr : (A * B).trace = ∑ ij : Fin p × Fin p, A ij.1 ij.2 * B ij.2 ij.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
  have hA_sq : ‖A‖ ^ 2 = ∑ ij : Fin p × Fin p, A ij.1 ij.2 ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
      rw [Fintype.sum_prod_type]
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  have hB_sq : ‖B‖ ^ 2 = ∑ ij : Fin p × Fin p, B ij.2 ij.1 ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  have hsq : |(A * B).trace| ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [sq_abs, htr, mul_pow, hA_sq, hB_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ij : Fin p × Fin p ↦ A ij.1 ij.2) (fun ij : Fin p × Fin p ↦ B ij.2 ij.1)
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- **Lemma `lem:uniform` (deterministic uniform bound on compact `𝒮 ⊆ 𝕊_{++}^p`)**:
there exists `C > 0` depending only on `𝒮` such that for all `n`, `ω`, and `Σ ∈ 𝒮`,
`|ℓ̃_n(Σ) - n Q(Σ)| ≤ C n ‖S_n - Σ_0‖_F`. -/
theorem abs_profiledLogLik_sub_mul_popCriterion_le
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (S₀ : Matrix (Fin p) (Fin p) ℝ)
    {𝒮 : Set (Matrix (Fin p) (Fin p) ℝ)} (h𝒮_comp : IsCompact 𝒮)
    (h𝒮_pos : ∀ S ∈ 𝒮, S.PosDef) :
    ∃ C > 0, ∀ (n : ℕ) (ω : Ω), ∀ S ∈ 𝒮,
      |profiledLogLik X n ω S - (n : ℝ) * popCriterion S₀ S| ≤
        C * (n : ℝ) * ‖sampleCov X n ω - S₀‖ := by
  have hcont_norm : ContinuousOn (fun S : Matrix (Fin p) (Fin p) ℝ ↦ ‖S⁻¹‖) 𝒮 :=
    continuous_norm.comp_continuousOn ((continuousOn_inv_of_posDef p).mono h𝒮_pos)
  obtain ⟨M, hM⟩ := h𝒮_comp.bddAbove_image hcont_norm
  let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let C : ℝ := (1 / 2) * B
  refine ⟨C, by positivity, fun n ω S hS ↦ ?_⟩
  have hinv_le : ‖S⁻¹‖ ≤ B :=
    (hM (Set.mem_image_of_mem _ hS)).trans (le_max_left M 1)
  have hn_nn : 0 ≤ (n : ℝ) / 2 := div_nonneg (Nat.cast_nonneg n) (by norm_num)
  rw [profiledLogLik_sub_mul_popCriterion_eq, abs_mul, abs_neg, abs_of_nonneg hn_nn]
  calc
    (n : ℝ) / 2 * |((sampleCov X n ω - S₀) * S⁻¹).trace|
        ≤ (n : ℝ) / 2 * (‖sampleCov X n ω - S₀‖ * ‖S⁻¹‖) :=
          mul_le_mul_of_nonneg_left (abs_trace_mul_le_frobenius _ _) hn_nn
    _ ≤ (n : ℝ) / 2 * (‖sampleCov X n ω - S₀‖ * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)) hn_nn
    _ = C * (n : ℝ) * ‖sampleCov X n ω - S₀‖ := by
          dsimp only [C]; ring

/-- **Lemma `lem:uniform` (almost-sure `O(√(n log log n))` uniform deviation)**:
under `(M1)` and compact `𝒮 ⊆ 𝕊_{++}^p`, there exists `C > 0` such that almost surely eventually
`sup_{Σ ∈ 𝒮} |ℓ̃_n(Σ) - n Q(Σ)| ≤ C √(n log log n)`. -/
theorem sup_abs_profiledLogLik_sub_mul_popCriterion_ae_eventually_le
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (hmeas : ∀ t : ℕ, Measurable (X t))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (X t) (X 0) P P)
    (hfourth : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 4) P)
    (hmean : ∫ ω, X 0 ω ∂P = μ₀)
    (hcov : ∀ i j : Fin p, ∫ ω, (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j) ∂P = S₀ i j)
    {𝒮 : Set (Matrix (Fin p) (Fin p) ℝ)} (h𝒮_comp : IsCompact 𝒮)
    (h𝒮_pos : ∀ S ∈ 𝒮, S.PosDef) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, ∀ S ∈ 𝒮,
      |profiledLogLik X n ω S - (n : ℝ) * popCriterion S₀ S| ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C₁, hC₁, hdet⟩ :=
    abs_profiledLogLik_sub_mul_popCriterion_le X S₀ h𝒮_comp h𝒮_pos
  obtain ⟨C₂, hC₂, hae⟩ :=
    sampleCov_sub_cov_ae_eventually_le hmeas hindep hident hfourth hmean hcov
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hae] with ω hω
  filter_upwards [hω, eventually_ge_atTop 16] with n hn hn16 S hS
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := (zero_lt_log_log_of_sixteen_le hn16).le
  have hsqrt_eq :
      (n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) =
        Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    calc
      (n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))
          = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
            rw [Real.sqrt_sq hn_nn]
      _ = Real.sqrt ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
            congr 1; field_simp [hn_pos.ne']
  calc
    |profiledLogLik X n ω S - (n : ℝ) * popCriterion S₀ S|
        ≤ C₁ * (n : ℝ) * ‖sampleCov X n ω - S₀‖ := hdet n ω S hS
    _ ≤ C₁ * (n : ℝ) * (C₂ * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
          gcongr
    _ = (C₁ * C₂) * ((n : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by ring
    _ = (C₁ * C₂) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by rw [hsqrt_eq]

private lemma tendsto_sqrt_log_log_div_nat :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)))
      atTop (nhds 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  have hll_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 16] with n hn16
      exact div_nonneg (zero_lt_log_log_of_sixteen_le hn16).le (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 16] with n hn16
      have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le hn16)
      exact div_le_div_of_nonneg_right
        ((Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)) (Nat.cast_nonneg n)
  have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
  exact h0 ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp hll_div)

/-- **Lemma `lem:uniform` (almost-sure uniform law of large numbers for `n⁻¹ ℓ̃_n(Σ)`)**:
under `(M1)` and compact `𝒮 ⊆ 𝕊_{++}^p`, `sup_{Σ ∈ 𝒮} |n⁻¹ ℓ̃_n(Σ) - Q(Σ)| → 0` almost surely. -/
theorem tendsto_uniform_div_n_profiledLogLik_sub_popCriterion
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (hmeas : ∀ t : ℕ, Measurable (X t))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (X t) (X 0) P P)
    (hfourth : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 4) P)
    (hmean : ∫ ω, X 0 ω ∂P = μ₀)
    (hcov : ∀ i j : Fin p, ∫ ω, (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j) ∂P = S₀ i j)
    {𝒮 : Set (Matrix (Fin p) (Fin p) ℝ)} (h𝒮_comp : IsCompact 𝒮)
    (h𝒮_pos : ∀ S ∈ 𝒮, S.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in Filter.atTop, ∀ S ∈ 𝒮,
      |(1 / (n : ℝ)) * profiledLogLik X n ω S - popCriterion S₀ S| < ε := by
  obtain ⟨C, hC, hae⟩ := sup_abs_profiledLogLik_sub_mul_popCriterion_ae_eventually_le
    hmeas hindep hident hfourth hmean hcov h𝒮_comp h𝒮_pos
  have htend : Tendsto
      (fun n : ℕ ↦ C * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_sqrt_log_log_div_nat.const_mul C
  have hev_lt : ∀ᶠ (n : ℕ) in Filter.atTop,
      C * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) < ε :=
    htend.eventually (gt_mem_nhds hε)
  filter_upwards [hae] with ω hω
  filter_upwards [hω, hev_lt, eventually_ge_atTop 16] with n hn hlt hn16 S hS
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : (1 / (n : ℝ)) * profiledLogLik X n ω S - popCriterion S₀ S =
      (n : ℝ)⁻¹ * (profiledLogLik X n ω S - (n : ℝ) * popCriterion S₀ S) := by
    field_simp [hnr]
  calc
    |(1 / (n : ℝ)) * profiledLogLik X n ω S - popCriterion S₀ S|
        = (n : ℝ)⁻¹ * |profiledLogLik X n ω S - (n : ℝ) * popCriterion S₀ S| := by
          rw [hscale, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    _ ≤ (n : ℝ)⁻¹ * (C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hn S hS) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = C * ((n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring
    _ = C * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
          rw [inv_mul_sqrt_mul_log_log_eq hn16]
    _ < ε := hlt

end UniformApproximation

end Papers.arxiv_2604_07998
