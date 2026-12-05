module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yaiza Bermudez, Samir M. Perlaza, and
Iñaki Esnaola, "Equivalence Between Nested Gibbs Measures and Log-Linear Combinations of Gibbs
Measures", arXiv:2609.19988 (v1), https://arxiv.org/abs/2609.19988v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_19988.LogLinear

/-!
# Real-Line Witnesses and Statement Counterexamples for Section 3.2 (`arXiv:2609.19988v1`)

Concrete real-line positive witnesses, negative exponent-domain checks, and compiling
counterexamples documenting the two statement discrepancies following
`\label{EqApril15at22h01in2026Antibes}` on line 364 of
`ArXiv_BERMUDEZ_ITW2026.tex`:

1. **Reference measure notation (`Q₁` vs. `Q`)**:
   `Papers.arxiv_2609_19988.counterexample_theorem2_refMeasure_Q1_vs_Q` ($\mathbb{R}$) and
   `Papers.arxiv_2609_19988.counterexample_theorem2_refMeasure_Q1_vs_Q_bool` (`Bool`).
2. **Pointwise vs. global conditional extension**:
   `Papers.arxiv_2609_19988.counterexample_theorem2_global_conditional_fails` ($\mathbb{R}$).

## Main declarations

- `Papers.arxiv_2609_19988.exists_theorem2_real_restrict_Ici`: real-line global conditional
  log-linear witness with `volume` and `volume.restrict (Set.Ici 0)`.
- `Papers.arxiv_2609_19988.counterexample_theorem2_refMeasure_Q1_vs_Q`,
  `Papers.arxiv_2609_19988.counterexample_theorem2_refMeasure_Q1_vs_Q_bool`: refutation of
  claiming reference measure `Q₁` instead of `Q` at line 364.
- `Papers.arxiv_2609_19988.counterexample_theorem2_global_conditional_fails`: Gaussian
  counterexample on $\mathbb{R}$ showing global combined exponential integrability is needed for a
  global conditional kernel on $\mathbb{R} \times \mathbb{R}$.
- `Papers.arxiv_2609_19988.not_isLogLinearCombination_neg_alpha_real`,
  `Papers.arxiv_2609_19988.not_isLogLinearCombination_neg_alpha_bool`: negative checks for
  negative exponents ($\alpha_1 < 0$) on zero-density sets.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2609_19988/LogLinear.lean` for details.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2609_19988

open MeasureTheory

section WitnessesAndCounterexamples

private lemma neZero_volume_Ici_zero : NeZero ((volume : Measure ℝ).restrict (Set.Ici 0)) := by
  refine ⟨fun h ↦ ?_⟩
  have h01 : ((volume : Measure ℝ).restrict (Set.Ici 0)) (Set.Ioo 0 1) = 0 := by simp [h]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub] at h01
  simp at h01

private lemma neZero_volume_real : NeZero (volume : Measure ℝ) :=
  ⟨fun h ↦ by
    have h01 : (volume : Measure ℝ) (Set.Ioo 0 1) = 0 := by simp [h]
    simp at h01⟩

private lemma integrable_exp_neg_half_sq_sub (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * (y - x) ^ 2))) volume := by
  simpa only [neg_mul] using
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).comp_sub_right x

private lemma integrable_exp_neg_combined_sq (x₁ x₂ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * (y - x₁) ^ 2 + (2 : ℝ)⁻¹ * (y - x₂) ^ 2)))
      volume := by
  refine (integrable_exp_neg_half_sq_sub x₁).mono'
    (by fun_prop) (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hnonneg : 0 ≤ (2 : ℝ)⁻¹ * (y - x₂) ^ 2 := by positivity
  linarith

private lemma integrable_combined_sq_mul_exp (x₁ x₂ : ℝ) :
    Integrable (fun y : ℝ ↦
      Real.exp (-((2 : ℝ)⁻¹ * (y - x₁) ^ 2 + (2 : ℝ)⁻¹ * (y - x₂) ^ 2)) *
        ((2 : ℝ)⁻¹ * (y - x₁) ^ 2 + (2 : ℝ)⁻¹ * (y - x₂) ^ 2)) volume := by
  have hdom : Integrable (fun y : ℝ ↦ 2 * Real.exp (-((4 : ℝ)⁻¹ * (y - x₁) ^ 2))) volume := by
    simpa only [neg_mul] using
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)).comp_sub_right x₁).const_mul
        2
  refine hdom.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
  set t : ℝ := (2 : ℝ)⁻¹ * (y - x₁) ^ 2 + (2 : ℝ)⁻¹ * (y - x₂) ^ 2
  have ht0 : 0 ≤ t := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ht0)]
  have h_lin : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h_mul : Real.exp (-t) * t ≤ 2 * Real.exp (-(t / 2)) := by
    have h1 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(t / 2)) * (t / 2) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
      exact h_lin
    nlinarith [Real.exp_pos (-(t / 2))]
  refine h_mul.trans ?_
  have hexp_le : Real.exp (-(t / 2)) ≤ Real.exp (-((4 : ℝ)⁻¹ * (y - x₁) ^ 2)) := by
    rw [Real.exp_le_exp]
    have hnonneg : 0 ≤ (2 : ℝ)⁻¹ * (y - x₂) ^ 2 := by positivity
    dsimp only [t]
    linarith
  linarith

/-- Intended-domain positive witness on `ℝ`: with `Q₁ = Q₂ = volume` (infinite $\sigma$-finite
measures), `Q = volume.restrict (Set.Ici 0)` (`Q ≪ Q₁`, `Q ≪ Q₂`, `Q ≠ Q₁`), quadratic
objectives, and non-unit parameters $(\lambda_1, \lambda_2, \alpha_1, \alpha_2) = (2, 3, 1, 3/2)$,
both constituent Gibbs conditional measures exist globally, the global conditional log-linear
extension exists on $\mathbb{R} \times \mathbb{R}$, and every fiber satisfies
`IsLogLinearCombination` and `IsGibbsMinimizer`. -/
theorem exists_theorem2_real_restrict_Ici :
    ∃ (Q₁ Q₂ Q : Measure ℝ) (h₁ h₂ : ℝ × ℝ → ℝ) (lam₁ lam₂ α₁ α₂ : ℝ)
      (P₁ P₂ : ProbabilityTheory.Kernel ℝ ℝ) (R : ProbabilityTheory.Kernel (ℝ × ℝ) ℝ),
      Q ≪ Q₁ ∧ Q ≪ Q₂ ∧ Q ≠ Q₁ ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      IsGibbsCondProbMeasure h₁ Q₁ lam₁ P₁ ∧
      IsGibbsCondProbMeasure h₂ Q₂ lam₂ P₂ ∧
      IsGibbsCondProbMeasure (effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂)) Q 1 R ∧
      ∀ p : ℝ × ℝ,
        R p = logLinearCombination α₁ α₂ Q₁ Q₂ Q (P₁ p.1) (P₂ p.2) ∧
        IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q (P₁ p.1) (P₂ p.2) (R p) ∧
        IsGibbsMinimizer Q 1
          (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) (p, y)) (R p) := by
  let Q₁ : Measure ℝ := volume
  let Q : Measure ℝ := volume.restrict (Set.Ici 0)
  let h₁ : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2
  let h₂ : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2
  have hh₁ : Measurable h₁ := by fun_prop
  have hh₂ : Measurable h₂ := by fun_prop
  have hne_vol : NeZero Q₁ := neZero_volume_real
  have hne_Q : NeZero Q := neZero_volume_Ici_zero
  let P₁ := gibbsCondProbKernel h₁ hh₁ Q₁ 2
  let P₂ := gibbsCondProbKernel h₂ hh₂ Q₁ 3
  have hP₁ : IsGibbsCondProbMeasure h₁ Q₁ 2 P₁ :=
    isGibbsCondProbMeasure_gibbsCondProbKernel hh₁ (by norm_num) integrable_exp_neg_half_sq_sub
  have hP₂ : IsGibbsCondProbMeasure h₂ Q₁ 3 P₂ := by
    refine isGibbsCondProbMeasure_gibbsCondProbKernel hh₂ (by norm_num) fun x ↦ ?_
    simpa [h₂] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)).comp_sub_right x
  have hQQ₁ : Q ≪ Q₁ := Measure.restrict_le_self.absolutelyContinuous
  have hQ_ne : Q ≠ Q₁ := by
    intro heq
    have hlt := congrArg (· (Set.Iio (0 : ℝ))) heq
    have h0 : Q (Set.Iio 0) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ici, Set.Ico_self, measure_empty]
    have hinf : Q₁ (Set.Iio 0) = ∞ := by simp [Q₁]
    simp [h0, hinf] at hlt
  have hZ : ∀ p : ℝ × ℝ, Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (1 / 2) ((3 / 2) / 3) (p, y)))) Q := by
    intro p
    have h_eq : (fun y : ℝ ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (1 / 2) ((3 / 2) / 3) (p, y)))) =
        fun y : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * (y - p.1) ^ 2 + (2 : ℝ)⁻¹ * (y - p.2) ^ 2)) := by
      ext y
      simp only [effectiveObjective_apply, h₁, h₂, inv_one, one_mul]
      congr 2
      ring
    rw [h_eq]
    exact (integrable_exp_neg_combined_sq p.1 p.2).integrableOn
  obtain ⟨hR_cond, hR_fib⟩ := isGibbsCondProbMeasure_logLinearCombination hh₁ hh₂ hP₁ hP₂
    hQQ₁ hQQ₁ (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0) hZ
  refine ⟨Q₁, Q₁, Q, h₁, h₂, 2, 3, 1, 3 / 2, P₁, P₂, _, hQQ₁, hQQ₁, hQ_ne,
    one_ne_zero, by norm_num, hP₁, hP₂, hR_cond, fun p ↦ ?_⟩
  obtain ⟨hp_eq, hp_ll⟩ := hR_fib p
  refine ⟨hp_eq, hp_ll, ?_⟩
  rw [hp_eq]
  refine isGibbsMinimizer_logLinearCombination 1 (3 / 2) (hP₁.apply p.1) (hP₂.apply p.2)
    hQQ₁ hQQ₁ (hZ p) ?_
  rw [logLinearCombination_gibbsProbMeasure 1 (3 / 2) (hP₁.apply p.1) (hP₂.apply p.2) hQQ₁ hQQ₁]
  rw [integrable_gibbsMeasure_iff (by simpa only [inv_one] using hZ p)]
  have h_eq_prod :
      (fun y : ℝ ↦ Real.exp (-(1 * effectiveObjective h₁ h₂ (1 / 2) ((3 / 2) / 3) (p, y))) •
        effectiveObjective h₁ h₂ (1 / 2) ((3 / 2) / 3) (p, y)) =
      fun y : ℝ ↦
        Real.exp (-((2 : ℝ)⁻¹ * (y - p.1) ^ 2 + (2 : ℝ)⁻¹ * (y - p.2) ^ 2)) *
          ((2 : ℝ)⁻¹ * (y - p.1) ^ 2 + (2 : ℝ)⁻¹ * (y - p.2) ^ 2) := by
    ext y
    simp only [effectiveObjective_apply, h₁, h₂, one_mul, smul_eq_mul]
    have hcoeff1 : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
    have hcoeff2 : ((3 : ℝ) / 2) / 3 = 2⁻¹ := by norm_num
    rw [hcoeff1, hcoeff2]
  rw [h_eq_prod]
  exact (integrable_combined_sq_mul_exp p.1 p.2).integrableOn

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **Counterexample on $\mathbb{R}$ (`Q₁` vs. `Q`)**: with $Q_1 = Q_2 = \mathrm{volume}$,
$Q = \mathrm{volume}|_{[0, \infty)}$ ($Q \ll Q_1$, $Q \ll Q_2$, $Q \neq Q_1$), quadratic
objectives $h_1(x, y) = h_2(x, y) = (y - x)^2$, and $\lambda_1 = \lambda_2 = \alpha_1 =
\alpha_2 = 1$, the normalized log-linear combination $S_1$ at $(0, 0)$ is an $(\hat{h}_{1,1}, Q,
1)$-Gibbs probability measure but is not an $(\hat{h}_{1,1}, Q_1, 1)$-Gibbs probability measure
(since $S_1((-\infty, 0)) = 0$ whereas the $Q_1$-Gibbs measure assigns positive mass to
$(-\infty, 0)$). -/
theorem counterexample_theorem2_refMeasure_Q1_vs_Q :
    ∃ (Q₁ Q₂ Q P₁ P₂ S₁ : Measure ℝ) (h₁ h₂ : ℝ × ℝ → ℝ),
      SigmaFinite Q₁ ∧ SigmaFinite Q₂ ∧ SigmaFinite Q ∧
      Q ≪ Q₁ ∧ Q ≪ Q₂ ∧
      IsGibbsProbMeasure h₁ Q₁ 1 0 P₁ ∧
      IsGibbsProbMeasure h₂ Q₂ 1 0 P₂ ∧
      IsLogLinearCombination 1 1 Q₁ Q₂ Q P₁ P₂ S₁ ∧
      IsGibbsProbMeasure (effectiveObjective h₁ h₂ (1 / 1) (1 / 1)) Q 1 (0, 0) S₁ ∧
      ¬ IsGibbsProbMeasure (effectiveObjective h₁ h₂ (1 / 1) (1 / 1)) Q₁ 1 (0, 0) S₁ := by
  let Q₁ : Measure ℝ := volume
  let Q : Measure ℝ := volume.restrict (Set.Ici 0)
  let h : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2
  have hne_Q₁ : NeZero Q₁ := neZero_volume_real
  have hne_Q : NeZero Q := neZero_volume_Ici_zero
  have hQQ₁ : Q ≪ Q₁ := Measure.restrict_le_self.absolutelyContinuous
  have hZ₁ : Integrable (fun y : ℝ ↦ Real.exp (-(1⁻¹ * h (0, y)))) Q₁ := by
    simpa [h, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1⁻¹)
  let P₁ := gibbsMeasure Q₁ 1 (fun y ↦ h (0, y))
  have hP₁ : IsGibbsProbMeasure h Q₁ 1 0 P₁ := by
    simpa only [inv_one] using isGibbsProbMeasure_gibbsMeasure one_ne_zero hZ₁
  have hP₁_prob : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  let S₁ := logLinearCombination 1 1 Q₁ Q₁ Q P₁ P₁
  have hZ_comb : Integrable
      (fun y : ℝ ↦ Real.exp (-(1⁻¹ * effectiveObjective h h (1 / 1) (1 / 1) ((0, 0), y)))) Q := by
    have heq :
        (fun y : ℝ ↦ Real.exp (-(1⁻¹ * effectiveObjective h h (1 / 1) (1 / 1) ((0, 0), y)))) =
          fun y : ℝ ↦ Real.exp (-((2 : ℝ) * y ^ 2)) := by
      ext y; simp only [effectiveObjective_apply, h, sub_zero, inv_one, div_one, one_mul]
      congr 1; ring
    rw [heq]
    have hg : Integrable (fun y : ℝ ↦ Real.exp (-((2 : ℝ) * y ^ 2))) volume := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    exact hg.integrableOn
  have hZ_int := (integrable_rnDeriv_mul_rpow_iff_integrable_exp 1 1 hP₁ hP₁ hQQ₁ hQQ₁).mpr hZ_comb
  have hZ_pos := (logLinearPartition_pos_iff 1 1 hP₁ hP₁ hQQ₁ hQQ₁).mpr hZ_comb
  have hS_ll : IsLogLinearCombination 1 1 Q₁ Q₁ Q P₁ P₁ S₁ :=
    isLogLinearCombination_logLinearCombination one_ne_zero one_ne_zero
      hP₁.absolutelyContinuous hQQ₁ hP₁.absolutelyContinuous hQQ₁
      (fun hlt ↦ by linarith) (fun hlt ↦ by linarith) hZ_pos hZ_int
  have hS_gibbs_Q : IsGibbsProbMeasure (effectiveObjective h h (1 / 1) (1 / 1)) Q 1 (0, 0) S₁ :=
    isGibbsProbMeasure_logLinearCombination 1 1 hP₁ hP₁ hQQ₁ hQQ₁ hZ_comb
  have hS_not_Q₁ :
      ¬ IsGibbsProbMeasure (effectiveObjective h h (1 / 1) (1 / 1)) Q₁ 1 (0, 0) S₁ := by
    intro hbad
    have hQ₁S₁ : Q₁ ≪ S₁ := by
      rw [hbad.eq_gibbsMeasure]
      exact absolutelyContinuous_gibbsMeasure hbad.integrable_exp
    have hIio_S : S₁ (Set.Iio 0) = 0 := by
      apply logLinearCombination_absolutelyContinuous 1 1 Q₁ Q₁ Q P₁ P₁
      rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ici, Set.Ico_self, measure_empty]
    have hIio_Q₁ : Q₁ (Set.Iio 0) = 0 := hQ₁S₁ hIio_S
    have htop : Q₁ (Set.Iio 0) = ∞ := by simp [Q₁]
    simp [htop] at hIio_Q₁
  exact ⟨Q₁, Q₁, Q, P₁, P₁, S₁, h, h, inferInstance, inferInstance, inferInstance,
    hQQ₁, hQQ₁, hP₁, hP₁, hS_ll, hS_gibbs_Q, hS_not_Q₁⟩

/-- Finite-type companion counterexample on `Bool` (`Q₁` vs. `Q`): with
`Q₁ = Q₂ = uniformBoolMeasure`, `Q = Measure.dirac false` (so `Q ≪ Q₁` and `Q ≪ Q₂`),
nonconstant objective $h_1$, and $\lambda_1 = \lambda_2 = \alpha_1 = \alpha_2 = 1$, $S_1$ is an
$(\hat{h}, Q, 1)$-Gibbs probability measure but not an $(\hat{h}, Q_1, 1)$-Gibbs probability
measure. -/
theorem counterexample_theorem2_refMeasure_Q1_vs_Q_bool :
    ∃ (Q₁ Q₂ Q P₁ P₂ S₁ : Measure Bool) (h₁ h₂ : Unit × Bool → ℝ),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧ IsProbabilityMeasure Q ∧
      Q ≪ Q₁ ∧ Q ≪ Q₂ ∧
      (∃ y₁ y₂, h₁ ((), y₁) ≠ h₁ ((), y₂)) ∧
      IsGibbsProbMeasure h₁ Q₁ 1 () P₁ ∧
      IsGibbsProbMeasure h₂ Q₂ 1 () P₂ ∧
      IsLogLinearCombination 1 1 Q₁ Q₂ Q P₁ P₂ S₁ ∧
      IsGibbsProbMeasure (effectiveObjective h₁ h₂ (1 / 1) (1 / 1)) Q 1 ((), ()) S₁ ∧
      ¬ IsGibbsProbMeasure (effectiveObjective h₁ h₂ (1 / 1) (1 / 1)) Q₁ 1 ((), ()) S₁ := by
  let Q₁ : Measure Bool := uniformBoolMeasure
  let Q : Measure Bool := Measure.dirac false
  let h₁ : Unit × Bool → ℝ := fun p ↦ if p.2 then 1 else 0
  have hQ₁ : IsProbabilityMeasure Q₁ := isProbabilityMeasure_uniformBoolMeasure
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hQQ₁ : Q ≪ Q₁ := by
    intro s hs
    simp only [Q₁, uniformBoolMeasure, smul_apply, add_apply, smul_eq_mul, mul_eq_zero,
      ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
    exact hs.1
  let P₁ := gibbsMeasure Q₁ 1 (fun y ↦ h₁ ((), y))
  have hZ₁ : Integrable (fun y ↦ Real.exp (-(1⁻¹ * h₁ ((), y)))) Q₁ :=
    .of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (.of_forall fun b ↦ by cases b <;> simp [h₁])
  have hP₁ : IsGibbsProbMeasure h₁ Q₁ 1 () P₁ := by
    simpa only [inv_one] using isGibbsProbMeasure_gibbsMeasure one_ne_zero hZ₁
  have hP₁_prob : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  let S₁ := logLinearCombination 1 1 Q₁ Q₁ Q P₁ P₁
  have hZ_comb : Integrable
      (fun y ↦ Real.exp (-(1⁻¹ * effectiveObjective h₁ h₁ (1 / 1) (1 / 1) (((), ()), y)))) Q :=
    .of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (.of_forall fun b ↦ by cases b <;> simp [effectiveObjective_apply, h₁])
  have hZ_int := (integrable_rnDeriv_mul_rpow_iff_integrable_exp 1 1 hP₁ hP₁ hQQ₁ hQQ₁).mpr hZ_comb
  have hZ_pos := (logLinearPartition_pos_iff 1 1 hP₁ hP₁ hQQ₁ hQQ₁).mpr hZ_comb
  have hS_ll : IsLogLinearCombination 1 1 Q₁ Q₁ Q P₁ P₁ S₁ :=
    isLogLinearCombination_logLinearCombination one_ne_zero one_ne_zero
      hP₁.absolutelyContinuous hQQ₁ hP₁.absolutelyContinuous hQQ₁
      (fun hlt ↦ by linarith) (fun hlt ↦ by linarith) hZ_pos hZ_int
  have hS_gibbs_Q : IsGibbsProbMeasure (effectiveObjective h₁ h₁ (1 / 1) (1 / 1)) Q 1 ((), ()) S₁ :=
    isGibbsProbMeasure_logLinearCombination 1 1 hP₁ hP₁ hQQ₁ hQQ₁ hZ_comb
  have hS_not_Q₁ :
      ¬ IsGibbsProbMeasure (effectiveObjective h₁ h₁ (1 / 1) (1 / 1)) Q₁ 1 ((), ()) S₁ := by
    intro hbad
    have heq := hbad.eq_gibbsMeasure
    have h_eval := congrArg (· ({true} : Set Bool)) heq
    have hS_true : S₁ {true} = 0 := by
      apply logLinearCombination_absolutelyContinuous 1 1 Q₁ Q₁ Q P₁ P₁
      simp [Q]
    have hZ_eff : Integrable
        (fun y ↦ Real.exp (-(1⁻¹ * effectiveObjective h₁ h₁ (1 / 1) (1 / 1) (((), ()), y)))) Q₁ :=
      .of_bound (measurable_of_finite _).aestronglyMeasurable 1
        (.of_forall fun b ↦ by cases b <;> simp [effectiveObjective_apply, h₁])
    have h_part_pos : 0 < gibbsPartition Q₁ 1⁻¹
        (fun y ↦ effectiveObjective h₁ h₁ (1 / 1) (1 / 1) (((), ()), y)) :=
      gibbsPartition_pos hZ_eff
    have hQ₁_true : Q₁ {true} ≠ 0 := by
      simp [Q₁, uniformBoolMeasure]
    have hG_true :
        gibbsMeasure Q₁ 1⁻¹ (fun y ↦ effectiveObjective h₁ h₁ (1 / 1) (1 / 1) (((), ()), y))
          {true} ≠ 0 := by
      rw [gibbsMeasure_singleton]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) h_part_pos)).ne' hQ₁_true
    exact hG_true (hS_true ▸ h_eval.symm)
  exact ⟨Q₁, Q₁, Q, P₁, P₁, S₁, h₁, h₁, hQ₁, hQ₁, hQ, hQQ₁, hQQ₁,
    ⟨false, true, by simp [h₁]⟩, hP₁, hP₁, hS_ll, hS_gibbs_Q, hS_not_Q₁⟩

private lemma integrable_gaussianReal_std_iff {g : ℝ → ℝ} :
    Integrable g (ProbabilityTheory.gaussianReal 0 1) ↔
      Integrable (fun y ↦ g y * Real.exp (-(2⁻¹ * y ^ 2))) volume := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
  simp_rw [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal_def]
  have hc : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
  have h_eq : (fun y : ℝ ↦ g y * ((√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))))) =
      fun y ↦ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * (g y * Real.exp (-(2⁻¹ * y ^ 2))) := by
    ext y
    rw [mul_left_comm]
    congr 3
    simp only [NNReal.coe_one]
    ring
  rw [h_eq, integrable_const_mul_iff hc.isUnit]

/-- Counterexample showing that pointwise existence of log-linear combinations of global Gibbs
conditional probability measures does not yield a global Gibbs conditional probability measure on
$X \times X$ without a global combined exponential integrability hypothesis: on $X = Y =
\mathbb{R}$ with $Q = Q_1 = Q_2 = \mathcal{N}(0, 1)$, $h_1(x, y) = h_2(x, y) =
-\frac{x^2}{1 + x^2}\frac{y^2}{3}$, and $\lambda_1 = \lambda_2 = \alpha_1 = \alpha_2 = 1$,
both constituent Markov kernels are global Gibbs conditional probability measures and the
log-linear combination exists at $(0, 0)$, yet no global $(\hat{h}_{1,1}, Q, 1)$-Gibbs
conditional probability measure exists on $\mathbb{R} \times \mathbb{R}$ (integrability fails at
$(2, 2)$). -/
theorem counterexample_theorem2_global_conditional_fails :
    ∃ (h : ℝ × ℝ → ℝ) (P₁ P₂ : ProbabilityTheory.Kernel ℝ ℝ) (S₀ : Measure ℝ),
      h = (fun p : ℝ × ℝ ↦ -(p.1 ^ 2 / (1 + p.1 ^ 2)) * (p.2 ^ 2 / 3)) ∧
      IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) ∧
      IsGibbsCondProbMeasure h (ProbabilityTheory.gaussianReal 0 1) 1 P₁ ∧
      IsGibbsCondProbMeasure h (ProbabilityTheory.gaussianReal 0 1) 1 P₂ ∧
      IsLogLinearCombination 1 1 (ProbabilityTheory.gaussianReal 0 1)
        (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 1)
        (P₁ 0) (P₂ 0) S₀ ∧
      IsGibbsProbMeasure (effectiveObjective h h (1 / 1) (1 / 1))
        (ProbabilityTheory.gaussianReal 0 1) 1 (0, 0) S₀ ∧
      ¬ ∃ R : ProbabilityTheory.Kernel (ℝ × ℝ) ℝ,
        IsGibbsCondProbMeasure (effectiveObjective h h (1 / 1) (1 / 1))
          (ProbabilityTheory.gaussianReal 0 1) 1 R := by
  let Q : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let h : ℝ × ℝ → ℝ := fun p ↦ -(p.1 ^ 2 / (1 + p.1 ^ 2)) * (p.2 ^ 2 / 3)
  have hh : Measurable h := by fun_prop
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hZ_each : ∀ x : ℝ, Integrable (fun y ↦ Real.exp (-(1⁻¹ * h (x, y)))) Q := by
    intro x
    rw [integrable_gaussianReal_std_iff]
    let b : ℝ := 2⁻¹ - x ^ 2 / (1 + x ^ 2) / 3
    have hx_lt : x ^ 2 / (1 + x ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hb_pos : 0 < b := by
      dsimp only [b]
      linarith
    have h_eq : (fun y : ℝ ↦ Real.exp (-(1⁻¹ * h (x, y))) * Real.exp (-(2⁻¹ * y ^ 2))) =
        fun y : ℝ ↦ Real.exp (-b * y ^ 2) := by
      ext y
      rw [← Real.exp_add]
      congr 1
      dsimp only [h, b]
      ring
    rw [h_eq]
    exact integrable_exp_neg_mul_sq hb_pos
  let P := gibbsCondProbKernel h hh Q 1
  have hP_cond : IsGibbsCondProbMeasure h Q 1 P :=
    isGibbsCondProbMeasure_gibbsCondProbKernel hh one_ne_zero hZ_each
  have hP0_prob : IsProbabilityMeasure (P 0) := (hP_cond.apply 0).isProbabilityMeasure
  let S₀ := logLinearCombination 1 1 Q Q Q (P 0) (P 0)
  have hZ₀ : Integrable
      (fun y ↦ Real.exp (-(1⁻¹ * effectiveObjective h h (1 / 1) (1 / 1) ((0, 0), y)))) Q := by
    have h_zero :
        (fun y : ℝ ↦ Real.exp (-(1⁻¹ * effectiveObjective h h (1 / 1) (1 / 1) ((0, 0), y)))) =
          fun _ ↦ (1 : ℝ) := by
      ext y
      simp [effectiveObjective_apply, h]
    rw [h_zero]
    exact integrable_const 1
  have hZ₀_int := (integrable_rnDeriv_mul_rpow_iff_integrable_exp 1 1
    (hP_cond.apply 0) (hP_cond.apply 0) Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl).mpr hZ₀
  have hZ₀_pos := (logLinearPartition_pos_iff 1 1
    (hP_cond.apply 0) (hP_cond.apply 0) Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl).mpr hZ₀
  have hS₀_ll : IsLogLinearCombination 1 1 Q Q Q (P 0) (P 0) S₀ :=
    isLogLinearCombination_logLinearCombination one_ne_zero one_ne_zero
      (hP_cond.apply 0).absolutelyContinuous Measure.AbsolutelyContinuous.rfl
      (hP_cond.apply 0).absolutelyContinuous Measure.AbsolutelyContinuous.rfl
      (fun hlt ↦ by linarith) (fun hlt ↦ by linarith) hZ₀_pos hZ₀_int
  have hS₀_gibbs : IsGibbsProbMeasure (effectiveObjective h h (1 / 1) (1 / 1)) Q 1 (0, 0) S₀ :=
    isGibbsProbMeasure_logLinearCombination 1 1 (hP_cond.apply 0) (hP_cond.apply 0)
      Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl hZ₀
  have h_no_global : ¬ ∃ R : ProbabilityTheory.Kernel (ℝ × ℝ) ℝ,
      IsGibbsCondProbMeasure (effectiveObjective h h (1 / 1) (1 / 1)) Q 1 R := by
    rintro ⟨R, hR⟩
    have h_int_22 := (hR.apply (2, 2)).integrable_exp
    rw [integrable_gaussianReal_std_iff] at h_int_22
    have h_eq_22 :
        (fun y : ℝ ↦ Real.exp (-(1⁻¹ * effectiveObjective h h (1 / 1) (1 / 1) ((2, 2), y))) *
          Real.exp (-(2⁻¹ * y ^ 2))) =
        fun y : ℝ ↦ Real.exp (-((-1 / 30 : ℝ)) * y ^ 2) := by
      ext y
      rw [← Real.exp_add]
      congr 1
      simp only [effectiveObjective_apply, h]
      ring
    rw [h_eq_22, integrable_exp_neg_mul_sq_iff] at h_int_22
    norm_num at h_int_22
  exact ⟨h, P, P, S₀, rfl, hQ_prob, hP_cond, hP_cond, hS₀_ll, hS₀_gibbs, h_no_global⟩

/-- Negative check on `ℝ` for negative exponents ($\alpha_1 = -1 < 0$): when
$Q_1 = Q_2 = Q = \mathrm{volume}|_{[0, 2]}$, $P_1 = \mathrm{volume}|_{[0, 1]}$, and
$P_2 = \frac{1}{2}\mathrm{volume}|_{[0, 2]}$, `IsLogLinearCombination (-1) 1 Q₁ Q₂ Q P₁ P₂ S` is
false and `logLinearCombination (-1) 1 Q₁ Q₂ Q P₁ P₂ = 0`. -/
theorem not_isLogLinearCombination_neg_alpha_real (S : Measure ℝ) :
    let Q₁ : Measure ℝ := volume.restrict (Set.Icc 0 2)
    let P₁ : Measure ℝ := volume.restrict (Set.Icc 0 1)
    let P₂ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc 0 2)
    ¬ IsLogLinearCombination (-1) 1 Q₁ Q₁ Q₁ P₁ P₂ S ∧
      logLinearPartition (-1) 1 Q₁ Q₁ Q₁ P₁ P₂ = 0 := by
  intro Q₁ P₁ P₂
  have hpos_set : P₁ (Set.Ioo (1 : ℝ) 2) = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have hdisj : Set.Ioo (1 : ℝ) 2 ∩ Set.Icc 0 1 = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hy1 _ hy2; linarith [hy1.1, hy2]
    simp [hdisj]
  have hQ₁_pos : Q₁ (Set.Ioo (1 : ℝ) 2) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Icc 0 2 := fun y hy ↦ ⟨by linarith [hy.1], hy.2.le⟩
    rw [Set.inter_eq_left.mpr hsub]
    simp
  have hnot_ac : ¬ Q₁ ≪ P₁ := fun h ↦ hQ₁_pos (h hpos_set)
  refine ⟨fun hS ↦ hnot_ac (hS.ref_absolutelyContinuous_base₁_of_neg (by norm_num)), ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt.not_ge (logLinearPartition_nonneg _ _ _ _ _ _ _)
  · have hpos := ae_pos_rnDeriv₁_of_logLinearPartition_pos hgt (by norm_num)
    have hPQ₁ : P₁ ≪ Q₁ :=
      (Measure.restrict_mono_set (volume : Measure ℝ)
        (Set.Icc_subset_Icc_right (by norm_num : (1 : ℝ) ≤ 2))).absolutelyContinuous
    have : SigmaFinite Q₁ := inferInstance
    have : IsProbabilityMeasure P₁ := ⟨by rw [Measure.restrict_apply MeasurableSet.univ]; simp⟩
    have hIoo_ae : ∀ᵐ y ∂Q₁.restrict (Set.Ioo 1 2), P₁.rnDeriv Q₁ y = 0 := by
      have h0 : Q₁.withDensity (P₁.rnDeriv Q₁) (Set.Ioo 1 2) = 0 := by
        rw [Measure.withDensity_rnDeriv_eq P₁ Q₁ hPQ₁, hpos_set]
      rw [withDensity_apply _ measurableSet_Ioo,
        lintegral_eq_zero_iff (Measure.measurable_rnDeriv P₁ Q₁)] at h0
      exact h0
    have hfalse : ∀ᵐ y ∂Q₁.restrict (Set.Ioo 1 2), False := by
      filter_upwards [hIoo_ae, ae_restrict_of_ae hpos] with y hy0 hypos
      exact hypos.ne' hy0
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hQ₁_pos hfalse

/-- Negative check on `Bool` for negative exponents ($\alpha_1 = -1 < 0$): taking
`uBool = 2⁻¹ • (dirac false + dirac true)`, `P₁ = Measure.dirac false`, and `P₂ = uBool`,
`IsLogLinearCombination (-1) 1 uBool uBool uBool P₁ P₂ S` is false and
`logLinearCombination (-1) 1 uBool uBool uBool P₁ P₂ = 0`. -/
theorem not_isLogLinearCombination_neg_alpha_bool (S : Measure Bool) :
    let uBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    ¬ IsLogLinearCombination (-1) 1 uBool uBool uBool (Measure.dirac false) uBool S ∧
      logLinearCombination (-1) 1 uBool uBool uBool (Measure.dirac false) uBool = 0 := by
  intro uBool
  have hu_true : uBool {true} ≠ 0 := by simp [uBool]
  have hp_true : (Measure.dirac false : Measure Bool) {true} = 0 := by simp
  have hnot_ac : ¬ uBool ≪ Measure.dirac false := fun h ↦ hu_true (h hp_true)
  have hu_prob : IsProbabilityMeasure uBool := by
    refine ⟨?_⟩
    simp only [uBool, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hnot_ae : ¬ ∀ᵐ y ∂uBool,
      0 < ((Measure.dirac false : Measure Bool).rnDeriv uBool y) := by
    intro hpos
    have hPQ₁ : (Measure.dirac false : Measure Bool) ≪ uBool := by
      intro s hs
      simp only [uBool, smul_apply, add_apply, smul_eq_mul, mul_eq_zero,
        ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
      simpa using hs.1
    have h0 : uBool.withDensity
        ((Measure.dirac false : Measure Bool).rnDeriv uBool) {true} = 0 := by
      rw [Measure.withDensity_rnDeriv_eq _ _ hPQ₁, hp_true]
    rw [withDensity_apply _ (measurableSet_singleton true),
      lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)] at h0
    have hfalse : ∀ᵐ y ∂uBool.restrict {true}, False := by
      filter_upwards [h0, ae_restrict_of_ae hpos] with y hy0 hypos
      exact hypos.ne' hy0
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hu_true hfalse
  exact ⟨fun hS ↦ hnot_ac (hS.ref_absolutelyContinuous_base₁_of_neg (by norm_num)),
    logLinearCombination_of_not_ae_pos₁ (by norm_num) hnot_ae⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2609_19988
