/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cortild, Mathias Staudigl, Juan
   Peypouquet, Coralia Cartis, "Stochastic Nonconvex Bilevel Optimization: Improved Rates
   Without Rare-Visit Assumption", arXiv:2609.06580 (v1), https://arxiv.org/abs/2609.06580v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2609_06580.Stochastic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Descent Lemmas, Combined Energy Bound, Summation by Parts, and Residual Bounds

Formalization of the upper-level descent lemma (`lem:upper`), lower-level descent lemma
(`lem:lower`), combined Lyapunov/energy descent lemma (`lem:combined`), summation by parts for
nonincreasing weights, and the main expected residual bounds (`thm:main`) in weighted-sum,
product-measure, and independent randomized-stopping (`\eqref{eq:def_P}`) forms.

## Main declarations

- `Papers.arxiv_2609_06580.sdbgdDeltaStep`: expected one-step decrease
  `\delta_{h, k} = h(x_k) - \mathbb{E}_k[h(x_{k+1})]`.
- `Papers.arxiv_2609_06580.upper_descent_le`: upper-level descent.
- `Papers.arxiv_2609_06580.lower_descent_le`: lower-level descent.
- `Papers.arxiv_2609_06580.combined_descent_le`: combined descent.
- `Papers.arxiv_2609_06580.sum_weighted_deltaStep_le`: summation by parts for expected one-step
  decreases with nonnegative nonincreasing weights.
- `Papers.arxiv_2609_06580.sdbgdStepCg`, `Papers.arxiv_2609_06580.sdbgdStepR`:
  per-iteration error shorthands `C_{g,k}` and `R_k` evaluated along a parameter schedule.
- `Papers.arxiv_2609_06580.sum_weighted_norm_sq_grad_g_le`,
  `Papers.arxiv_2609_06580.sum_weighted_norm_sq_dir_le_of_ratio_antitone`,
  `Papers.arxiv_2609_06580.sum_weighted_norm_sq_dir_le_of_ratio_monotone`: weighted-sum forms
  of `\label{thm:main}`.
- `Papers.arxiv_2609_06580.expected_norm_sq_grad_g_prod_le`,
  `Papers.arxiv_2609_06580.expected_norm_sq_dir_prod_le_of_ratio_antitone`,
  `Papers.arxiv_2609_06580.expected_norm_sq_dir_prod_le_of_ratio_monotone`: product-measure
  forms of `\label{thm:main}` on `P.prod (stepWeightedMeasure ...)`.
- `Papers.arxiv_2609_06580.expected_norm_sq_grad_g_stopping_le`,
  `Papers.arxiv_2609_06580.expected_norm_sq_dir_stopping_le_of_ratio_antitone`,
  `Papers.arxiv_2609_06580.expected_norm_sq_dir_stopping_le_of_ratio_monotone`:
  randomized-iterate forms of `\label{thm:main}` for an independent index `N_K` distributed
  according to `\eqref{eq:def_P}`.

## Source correspondence

From `arXiv:2609.06580v1`:

- `SA_Proofs.tex`: `\delta_{f,k}, \delta_{g,k}` (`sdbgdDeltaStep`), `\label{lem:upper}`
  (`upper_descent_le`), `\label{lem:lower}` (`lower_descent_le`), `\label{lem:combined}`
  (`combined_descent_le`), and `\label{thm:main}` (`expected_norm_sq_*`).
- `S3_Algorithm.tex`: randomized iterate distribution `\eqref{eq:def_P}`
  (`expected_norm_sq_*_stopping_le`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2609_06580

/-! ### Conditional one-step decrease and upper/lower/combined descent lemmas -/

section OneStepDescent

variable {H Ω Ξ Ζ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Expected one-step decrease `\delta_{h, k} = h(x_k) - \mathbb{E}[h(x_{k+1}) \mid \mathcal{F}_k]`
for an objective `h : H → ℝ`. -/
def sdbgdDeltaStep (h : H → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (x : ℕ → Ω → H)
    (k : ℕ) (ω : Ω) : ℝ :=
  h (x k ω) - P[fun ω' ↦ h (x (k + 1) ω') | ℱ k] ω

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] in
/-- Definitional formula for `Papers.arxiv_2609_06580.sdbgdDeltaStep`. -/
theorem sdbgdDeltaStep_def (h : H → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (x : ℕ → Ω → H)
    (k : ℕ) (ω : Ω) :
    sdbgdDeltaStep h ℱ P x k ω = h (x k ω) - P[fun ω' ↦ h (x (k + 1) ω') | ℱ k] ω :=
  rfl

omit [MeasurableSpace H] [BorelSpace H] in
private lemma memLp_grad_comp {P : Measure Ω} [IsFiniteMeasure P] {L : ℝ} {W : H → ℝ}
    (hW : TauCeti.HasLipschitzGrad L W (∇ W)) {X : Ω → H} (hX_sm : StronglyMeasurable X)
    (hX_L2 : MemLp X 2 P) :
    MemLp (fun ω ↦ ∇ W (X ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖∇ W 0‖ + L * ‖X ω‖) 2 P :=
    (memLp_const ‖∇ W 0‖).add (hX_L2.norm.const_mul L)
  refine hbd.mono' (hW.continuous_grad.comp_stronglyMeasurable hX_sm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := hW.lipschitz (X ω) 0
  rw [sub_zero] at hlip
  linarith [norm_le_insert' (∇ W (X ω)) (∇ W 0)]

omit [MeasurableSpace H] [BorelSpace H] in
private lemma integrable_comp_of_lipschitzGrad {P : Measure Ω} [IsFiniteMeasure P] {L : ℝ}
    {W : H → ℝ} (hW : TauCeti.HasLipschitzGrad L W (∇ W)) {X : Ω → H} (hX_L2 : MemLp X 2 P) :
    Integrable (fun ω ↦ W (X ω)) P := by
  have hdom : Integrable (fun ω ↦ |W 0| + ‖∇ W 0‖ * ‖X ω‖ + (L / 2) * ‖X ω‖ ^ 2) P :=
    ((integrable_const |W 0|).add ((hX_L2.integrable one_le_two).norm.const_mul ‖∇ W 0‖)).add
      ((hX_L2.integrable_norm_pow (by norm_num)).const_mul (L / 2))
  refine hdom.mono' (hW.continuous.comp_aestronglyMeasurable hX_L2.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hW.abs_sub_sub_inner_le 0 (X ω)
  rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (∇ W 0) (X ω)
  have h1 : |W (X ω)| ≤ |W (X ω) - W 0 - ⟪∇ W 0, X ω⟫| + |W 0 + ⟪∇ W 0, X ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (W (X ω) - W 0 - ⟪∇ W 0, X ω⟫) (W 0 + ⟪∇ W 0, X ω⟫)
  linarith [abs_add_le (W 0) ⟪∇ W 0, X ω⟫]

private lemma condExp_smooth_sdbgd_aux {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 ≤ η k) (hβ : ∀ k, 0 ≤ β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) (k : ℕ)
    {L : ℝ} {W : H → ℝ} (hW : TauCeti.HasLipschitzGrad L W (∇ W)) :
    let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
    let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
    let d := sdbgdAnalysisDir f g β ρ x k
    let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
    P[fun ω ↦ W (x (k + 1) ω) | ℱ k] ≤ᵐ[P]
      fun ω ↦ W (x k ω) + η k * ‖∇ W (x k ω)‖ * τ - η k * ⟪∇ W (x k ω), d ω⟫ +
        L * (η k) ^ 2 * τ ^ 2 + L * (η k) ^ 2 * ‖d ω‖ ^ 2 := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  let d := sdbgdAnalysisDir f g β ρ x k
  let dHat := sdbgdHatDir β ρ (sdbgdHatGradF fStoc Bf ξ x) (sdbgdHatGradG gStoc Bg ζ x) k
  let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
  have hx_sm := stronglyMeasurable_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hx_L2 := memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hx1_L2 := memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ (k + 1)
  obtain ⟨hd_sm, hd_L2⟩ := stronglyMeasurable_and_memLp_sdbgdAnalysisDir hsmooth hβ hρ
    hξ_meas hζ_meas k hx_sm hx_L2
  have hdHat_L2 := (stronglyMeasurable_and_memLp_sdbgdHatDir hsmooth hf_meas
    hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep k hx_sm hx_L2).2
  have hgrad_sm : StronglyMeasurable[ℱ k] (fun ω ↦ ∇ W (x k ω)) :=
    hW.continuous_grad.comp_stronglyMeasurable hx_sm
  have hgrad_L2 : MemLp (fun ω ↦ ∇ W (x k ω)) 2 P :=
    memLp_grad_comp hW (hx_sm.mono (ℱ.le k)) hx_L2
  have hdiff_L2 : MemLp (fun ω ↦ d ω - dHat ω) 2 P := hd_L2.sub hdHat_L2
  have hWx1_int : Integrable (fun ω ↦ W (x (k + 1) ω)) P :=
    integrable_comp_of_lipschitzGrad hW hx1_L2
  have hWx_int : Integrable (fun ω ↦ W (x k ω)) P :=
    integrable_comp_of_lipschitzGrad hW hx_L2
  have hndiff_int : Integrable (fun ω ↦ ‖∇ W (x k ω)‖ * ‖d ω - dHat ω‖) P :=
    memLp_one_iff_integrable.1 (hgrad_L2.norm.mul hdiff_L2.norm)
  have hgd_int : Integrable (fun ω ↦ ⟪∇ W (x k ω), d ω⟫) P :=
    (memLp_one_iff_integrable.1 (hgrad_L2.norm.mul hd_L2.norm)).mono'
      ((hgrad_sm.mono (ℱ.le k)).inner (hd_sm.mono (ℱ.le k))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _)
  have hdiff_sq_int : Integrable (fun ω ↦ ‖d ω - dHat ω‖ ^ 2) P :=
    hdiff_L2.integrable_norm_pow (by norm_num)
  have hd_sq_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) P :=
    hd_L2.integrable_norm_pow (by norm_num)
  let t1 : Ω → ℝ := fun ω ↦ W (x k ω)
  let t2 : Ω → ℝ := fun ω ↦ η k * (‖∇ W (x k ω)‖ * ‖d ω - dHat ω‖)
  let t3 : Ω → ℝ := fun ω ↦ (-η k) * ⟪∇ W (x k ω), d ω⟫
  let t4 : Ω → ℝ := fun ω ↦ (L * (η k) ^ 2) * ‖d ω - dHat ω‖ ^ 2
  let t5 : Ω → ℝ := fun ω ↦ (L * (η k) ^ 2) * ‖d ω‖ ^ 2
  let rhs : Ω → ℝ := (((t1 + t2) + t3) + t4) + t5
  have hrhs_int : Integrable rhs P :=
    (((hWx_int.add (hndiff_int.const_mul (η k))).add (hgd_int.const_mul (-η k))).add
      (hdiff_sq_int.const_mul (L * (η k) ^ 2))).add (hd_sq_int.const_mul (L * (η k) ^ 2))
  have hae_le : (fun ω ↦ W (x (k + 1) ω)) ≤ᵐ[P] rhs := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hstep : x (k + 1) ω = x k ω - η k • dHat ω := sdbgdIterates_succ ..
    have hdesc := hW.apply_le_add_inner_add_div_norm_sq (x k ω) (x (k + 1) ω)
    have hsub : x (k + 1) ω - x k ω = -(η k • dHat ω) := by rw [hstep]; abel
    rw [hsub] at hdesc
    have hlin : ⟪∇ W (x k ω), -(η k • dHat ω)⟫ =
        η k * ⟪∇ W (x k ω), d ω - dHat ω⟫ - η k * ⟪∇ W (x k ω), d ω⟫ := by
      rw [inner_neg_right, real_inner_smul_right, inner_sub_right]
      ring
    have hcs : η k * ⟪∇ W (x k ω), d ω - dHat ω⟫ ≤ η k * (‖∇ W (x k ω)‖ * ‖d ω - dHat ω‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hη k)
    have hsq1 : ‖-(η k • dHat ω)‖ ^ 2 = (η k) ^ 2 * ‖d ω + (dHat ω - d ω)‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη k), mul_pow]
      congr 2
      abel_nf
    have hsq2 : ‖d ω + (dHat ω - d ω)‖ ^ 2 ≤ 2 * ‖d ω‖ ^ 2 + 2 * ‖d ω - dHat ω‖ ^ 2 := by
      have htri : ‖d ω + (dHat ω - d ω)‖ ≤ ‖d ω‖ + ‖d ω - dHat ω‖ := by
        rw [norm_sub_rev (d ω) (dHat ω)]
        exact norm_add_le _ _
      have hsq' : ‖d ω + (dHat ω - d ω)‖ ^ 2 ≤ (‖d ω‖ + ‖d ω - dHat ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖d ω‖ - ‖d ω - dHat ω‖)]
    have hquad : L / 2 * ‖-(η k • dHat ω)‖ ^ 2 ≤
        L * (η k) ^ 2 * ‖d ω - dHat ω‖ ^ 2 + L * (η k) ^ 2 * ‖d ω‖ ^ 2 := by
      have hL := hW.nonneg
      rw [hsq1]
      have hmul := mul_le_mul_of_nonneg_left hsq2 (by positivity : 0 ≤ L / 2 * (η k) ^ 2)
      linarith
    change W (x (k + 1) ω) ≤ W (x k ω) + η k * (‖∇ W (x k ω)‖ * ‖d ω - dHat ω‖) +
      (-η k) * ⟪∇ W (x k ω), d ω⟫ + (L * (η k) ^ 2) * ‖d ω - dHat ω‖ ^ 2 +
      (L * (η k) ^ 2) * ‖d ω‖ ^ 2
    linarith
  have hcond_t1 : P[t1 | ℱ k] = t1 :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hW.continuous.comp_stronglyMeasurable hx_sm) hWx_int
  have hcond_t3 : P[t3 | ℱ k] = t3 :=
    condExp_of_stronglyMeasurable (ℱ.le k)
      ((hgrad_sm.inner hd_sm).const_mul (-η k)) (hgd_int.const_mul (-η k))
  have hcond_t5 : P[t5 | ℱ k] = t5 :=
    condExp_of_stronglyMeasurable (ℱ.le k)
      ((hd_sm.norm.pow 2).const_mul (L * (η k) ^ 2)) (hd_sq_int.const_mul (L * (η k) ^ 2))
  have hpull_norm : P[fun ω ↦ ‖∇ W (x k ω)‖ * ‖d ω - dHat ω‖ | ℱ k] =ᵐ[P]
      fun ω ↦ ‖∇ W (x k ω)‖ * P[fun ω' ↦ ‖d ω' - dHat ω'‖ | ℱ k] ω :=
    condExp_mul_of_stronglyMeasurable_left hgrad_sm.norm hndiff_int
      (hdiff_L2.norm.integrable one_le_two)
  have hnorm_bd := condExp_norm_dir_sub_hatDir_le hprob hsmooth hf_meas hg_meas
    hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep k hx_sm hx_L2
  have hsq_bd := condExp_norm_sq_dir_sub_hatDir_le hprob hsmooth hf_meas hg_meas
    hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep k hx_sm hx_L2
  have hmono := condExp_mono hWx1_int hrhs_int hae_le (m := ℱ k)
  have hadd1 := condExp_add (((hWx_int.add (hndiff_int.const_mul (η k))).add
    (hgd_int.const_mul (-η k))).add (hdiff_sq_int.const_mul (L * (η k) ^ 2)))
    (hd_sq_int.const_mul (L * (η k) ^ 2)) (ℱ k)
  have hadd2 := condExp_add ((hWx_int.add (hndiff_int.const_mul (η k))).add
    (hgd_int.const_mul (-η k))) (hdiff_sq_int.const_mul (L * (η k) ^ 2)) (ℱ k)
  have hadd3 := condExp_add (hWx_int.add (hndiff_int.const_mul (η k)))
    (hgd_int.const_mul (-η k)) (ℱ k)
  have hadd4 := condExp_add hWx_int (hndiff_int.const_mul (η k)) (ℱ k)
  have hsm2 := condExp_smul (μ := P) (η k) (fun ω ↦ ‖∇ W (x k ω)‖ * ‖d ω - dHat ω‖) (ℱ k)
  have hsm4 := condExp_smul (μ := P) (L * (η k) ^ 2) (fun ω ↦ ‖d ω - dHat ω‖ ^ 2) (ℱ k)
  filter_upwards [hmono, hadd1, hadd2, hadd3, hadd4, hsm2, hsm4, hpull_norm, hnorm_bd,
    hsq_bd] with ω hm ha1 ha2 ha3 ha4 hs2 hs4 hp hnb hsb
  change P[(((t1 + t2) + t3) + t4) + t5 | ℱ k] ω = P[((t1 + t2) + t3) + t4 | ℱ k] ω +
    P[t5 | ℱ k] ω at ha1
  change P[((t1 + t2) + t3) + t4 | ℱ k] ω = P[(t1 + t2) + t3 | ℱ k] ω + P[t4 | ℱ k] ω at ha2
  change P[(t1 + t2) + t3 | ℱ k] ω = P[t1 + t2 | ℱ k] ω + P[t3 | ℱ k] ω at ha3
  change P[t1 + t2 | ℱ k] ω = P[t1 | ℱ k] ω + P[t2 | ℱ k] ω at ha4
  change P[t2 | ℱ k] ω = η k * P[fun ω' ↦ ‖∇ W (x k ω')‖ * ‖d ω' - dHat ω'‖ | ℱ k] ω at hs2
  change P[t4 | ℱ k] ω = (L * (η k) ^ 2) * P[fun ω' ↦ ‖d ω' - dHat ω'‖ ^ 2 | ℱ k] ω at hs4
  rw [ha1, ha2, ha3, ha4, hs2, hs4, hp, hcond_t1, hcond_t3, hcond_t5] at hm
  have h1 : η k * (‖∇ W (x k ω)‖ * P[fun ω' ↦ ‖d ω' - dHat ω'‖ | ℱ k] ω) ≤
      η k * (‖∇ W (x k ω)‖ * τ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnb (norm_nonneg _)) (hη k)
  have h2 : L * (η k) ^ 2 * P[fun ω' ↦ ‖d ω' - dHat ω'‖ ^ 2 | ℱ k] ω ≤ L * (η k) ^ 2 * τ ^ 2 := by
    have hτsq : τ ^ 2 = tauSq (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k) :=
      tauConst_sq (β k) (ρ k) Gf hsmooth.σfSq_nonneg hsmooth.σgSq_nonneg (Bf k) (Bg k)
    rw [hτsq]
    exact mul_le_mul_of_nonneg_left hsb (mul_nonneg hW.nonneg (sq_nonneg _))
  dsimp only [t1, t3, t5] at hm
  linarith

/-- **Upper-Level Descent:** for every `k ≥ 0`, almost surely,
`(1 - L_f \eta_k)\|d_k\|^2 \le \delta_{f,k}/\eta_k + \beta_k^2\|\nabla g(x_k)\|^2 +`
`\beta_k G_f\|\nabla g(x_k)\| + C_{f,k}`. -/
theorem upper_descent_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 ≤ β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) (k : ℕ) :
    ∀ᵐ ω ∂P,
      let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
      let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
      let d := sdbgdAnalysisDir f g β ρ x k
      let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
      (1 - Lf * η k) * ‖d ω‖ ^ 2 ≤
        sdbgdDeltaStep f ℱ P x k ω / η k + (β k) ^ 2 * ‖∇ g (x k ω)‖ ^ 2 +
          β k * Gf * ‖∇ g (x k ω)‖ + upperErrConst Lf Gf (η k) τ := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  let d := sdbgdAnalysisDir f g β ρ x k
  let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
  have hcond := condExp_smooth_sdbgd_aux hprob hsmooth hf_meas hg_meas
    (fun j ↦ (hη j).le) hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
    hsmooth.hasLipschitzGrad_f
  filter_upwards [hcond] with ω hω
  have hηk := hη k
  have hGf : ‖∇ f (x k ω)‖ ≤ Gf := hsmooth.norm_grad_f_le (x k ω)
  have hτ_nn : 0 ≤ τ := tauConst_nonneg ..
  have hterm_g : η k * ‖∇ f (x k ω)‖ * τ ≤ η k * Gf * τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGf hηk.le) hτ_nn
  let lam : ℝ := sdbgdAnalysisMultiplier f g β ρ x k ω
  have hd_eq : d ω = ∇ f (x k ω) + lam • ∇ g (x k ω) := by
    dsimp only [d, lam]
    rw [sdbgdAnalysisDir_def, sdbgdAnalysisMultiplier_def, sdbgdDir_def]
  have hmult_id : lam * ⟪∇ g (x k ω), d ω⟫ =
      β k * lam * ‖∇ g (x k ω)‖ ^ 2 - ρ k * lam ^ 2 := by
    dsimp only [d, lam]
    rw [sdbgdAnalysisDir_def, sdbgdAnalysisMultiplier_def]
    exact sdbgdMultiplier_mul_inner_sdbgdDir (β k) (hρ k) (∇ f (x k ω)) (∇ g (x k ω))
  have hmult_bd : lam * ‖∇ g (x k ω)‖ ^ 2 ≤
      β k * ‖∇ g (x k ω)‖ ^ 2 + ‖∇ f (x k ω)‖ * ‖∇ g (x k ω)‖ := by
    dsimp only [lam]
    rw [sdbgdAnalysisMultiplier_def]
    exact sdbgdMultiplier_mul_norm_sq_le (hβ k) (hρ k) (∇ f (x k ω)) (∇ g (x k ω))
  have hinner_ge :
      ‖d ω‖ ^ 2 - (β k) ^ 2 * ‖∇ g (x k ω)‖ ^ 2 - β k * Gf * ‖∇ g (x k ω)‖ ≤
        ⟪∇ f (x k ω), d ω⟫ := by
    have hsplit : ⟪∇ f (x k ω), d ω⟫ = ‖d ω‖ ^ 2 - lam * ⟪∇ g (x k ω), d ω⟫ := by
      have hf_eq : ∇ f (x k ω) = d ω - lam • ∇ g (x k ω) := by rw [hd_eq]; abel
      rw [hf_eq, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hρ_nn : 0 ≤ ρ k * lam ^ 2 := mul_nonneg (hρ k).le (sq_nonneg _)
    have hβ_mul := mul_le_mul_of_nonneg_left hmult_bd (hβ k)
    have hgf_mul : β k * (‖∇ f (x k ω)‖ * ‖∇ g (x k ω)‖) ≤ β k * (Gf * ‖∇ g (x k ω)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGf (norm_nonneg _)) (hβ k)
    linarith
  have hmul_le :
      η k * ((1 - Lf * η k) * ‖d ω‖ ^ 2) ≤
        sdbgdDeltaStep f ℱ P x k ω +
          η k * ((β k) ^ 2 * ‖∇ g (x k ω)‖ ^ 2 + β k * Gf * ‖∇ g (x k ω)‖ +
            upperErrConst Lf Gf (η k) τ) := by
    rw [sdbgdDeltaStep_def, upperErrConst_def]
    have hlin : η k * (‖d ω‖ ^ 2 - (β k) ^ 2 * ‖∇ g (x k ω)‖ ^ 2 - β k * Gf * ‖∇ g (x k ω)‖) ≤
        η k * ⟪∇ f (x k ω), d ω⟫ :=
      mul_le_mul_of_nonneg_left hinner_ge hηk.le
    dsimp only [ℱ, x, d, τ] at hω hterm_g ⊢
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul_le hηk.le
  rw [mul_div_cancel_left₀ _ hηk.ne', add_div, mul_div_cancel_left₀ _ hηk.ne'] at hdiv
  dsimp only [ℱ, x, d, τ] at hdiv ⊢
  linarith

/-- **Lower-Level Descent:** for every `k ≥ 0`, almost surely,
`(\beta_k / 2)\|\nabla g(x_k)\|^2 \le \delta_{g,k}/\eta_k + L_g\eta_k\|d_k\|^2 + C_{g,k}`. -/
theorem lower_descent_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) (k : ℕ) :
    ∀ᵐ ω ∂P,
      let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
      let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
      let d := sdbgdAnalysisDir f g β ρ x k
      let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
      (β k / 2) * ‖∇ g (x k ω)‖ ^ 2 ≤
        sdbgdDeltaStep g ℱ P x k ω / η k + Lg * η k * ‖d ω‖ ^ 2 +
          lowerErrConst Lg Gf (η k) (β k) (ρ k) τ := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  let d := sdbgdAnalysisDir f g β ρ x k
  let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
  have hcond := condExp_smooth_sdbgd_aux hprob hsmooth hf_meas hg_meas
    (fun j ↦ (hη j).le) (fun j ↦ (hβ j).le) hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
    hsmooth.hasLipschitzGrad_g
  filter_upwards [hcond] with ω hω
  have hηk := hη k
  have hβk := hβ k
  have hρk := hρ k
  have hGf : ‖∇ f (x k ω)‖ ≤ Gf := hsmooth.norm_grad_f_le (x k ω)
  have hyoung : ‖∇ g (x k ω)‖ * τ ≤ (β k / 2) * ‖∇ g (x k ω)‖ ^ 2 + τ ^ 2 / (2 * β k) := by
    have h2β : 0 < 2 * β k := by positivity
    have hmul : (‖∇ g (x k ω)‖ * τ) * (2 * β k) ≤
        ((β k / 2) * ‖∇ g (x k ω)‖ ^ 2) * (2 * β k) + τ ^ 2 := by
      have h1 : (‖∇ g (x k ω)‖ * τ) * (2 * β k) = 2 * (β k * ‖∇ g (x k ω)‖) * τ := by ring
      have h2 : ((β k / 2) * ‖∇ g (x k ω)‖ ^ 2) * (2 * β k) + τ ^ 2 =
          (β k * ‖∇ g (x k ω)‖) ^ 2 + τ ^ 2 := by ring
      nlinarith [sq_nonneg (β k * ‖∇ g (x k ω)‖ - τ)]
    have hdiv := div_le_div_of_nonneg_right hmul h2β.le
    rw [mul_div_cancel_right₀ _ h2β.ne', add_div, mul_div_cancel_right₀ _ h2β.ne'] at hdiv
    exact hdiv
  have hinner_ge :
      β k * ‖∇ g (x k ω)‖ ^ 2 - β k * ρ k - Gf / 2 * Real.sqrt (ρ k) ≤
        ⟪∇ g (x k ω), d ω⟫ := by
    have h1 : β k * ‖∇ g (x k ω)‖ ^ 2 - ρ k * sdbgdAnalysisMultiplier f g β ρ x k ω ≤
        ⟪∇ g (x k ω), d ω⟫ := by
      dsimp only [d]
      rw [sdbgdAnalysisDir_def, sdbgdAnalysisMultiplier_def]
      exact inner_sdbgdDir_ge (β k) hρk (∇ f (x k ω)) (∇ g (x k ω))
    have h2 : sdbgdAnalysisMultiplier f g β ρ x k ω ≤
        β k + ‖∇ f (x k ω)‖ / (2 * Real.sqrt (ρ k)) := by
      rw [sdbgdAnalysisMultiplier_def]
      exact sdbgdMultiplier_le (hβk.le) hρk (∇ f (x k ω)) (∇ g (x k ω))
    have hsqrt_pos : 0 < Real.sqrt (ρ k) := Real.sqrt_pos.2 hρk
    have hρ_div : ρ k / (2 * Real.sqrt (ρ k)) = Real.sqrt (ρ k) / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      have hsq : Real.sqrt (ρ k) * Real.sqrt (ρ k) = ρ k := Real.mul_self_sqrt hρk.le
      linarith
    have h3 : ρ k * (β k + ‖∇ f (x k ω)‖ / (2 * Real.sqrt (ρ k))) ≤
        β k * ρ k + Gf / 2 * Real.sqrt (ρ k) := by
      calc
        ρ k * (β k + ‖∇ f (x k ω)‖ / (2 * Real.sqrt (ρ k)))
            = β k * ρ k + ‖∇ f (x k ω)‖ * (ρ k / (2 * Real.sqrt (ρ k))) := by ring
        _ = β k * ρ k + ‖∇ f (x k ω)‖ / 2 * Real.sqrt (ρ k) := by rw [hρ_div]; ring
        _ ≤ β k * ρ k + Gf / 2 * Real.sqrt (ρ k) := by
            gcongr
    linarith [mul_le_mul_of_nonneg_left h2 hρk.le]
  have hmul_le :
      η k * ((β k / 2) * ‖∇ g (x k ω)‖ ^ 2) ≤
        sdbgdDeltaStep g ℱ P x k ω +
          η k * (Lg * η k * ‖d ω‖ ^ 2 + lowerErrConst Lg Gf (η k) (β k) (ρ k) τ) := by
    rw [sdbgdDeltaStep_def, lowerErrConst_def]
    have h1 : η k * (‖∇ g (x k ω)‖ * τ) ≤
        η k * ((β k / 2) * ‖∇ g (x k ω)‖ ^ 2 + τ ^ 2 / (2 * β k)) :=
      mul_le_mul_of_nonneg_left hyoung hηk.le
    have h2 : η k * (β k * ‖∇ g (x k ω)‖ ^ 2 - β k * ρ k - Gf / 2 * Real.sqrt (ρ k)) ≤
        η k * ⟪∇ g (x k ω), d ω⟫ :=
      mul_le_mul_of_nonneg_left hinner_ge hηk.le
    dsimp only [ℱ, x, d, τ] at hω ⊢
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul_le hηk.le
  rw [mul_div_cancel_left₀ _ hηk.ne', add_div, mul_div_cancel_left₀ _ hηk.ne'] at hdiv
  dsimp only [ℱ, x, d, τ] at hdiv ⊢
  linarith

/-- **Combined Descent:** assuming `\eta_k \le \frac{1}{2(L_f + 2L_g)}` and `0 < \beta_k \le 1`,
for every `k ≥ 0`, almost surely, both the analysis direction squared norm and the lower-level
squared gradient norm are bounded linearly by `\delta_{f,k}`, `\delta_{g,k}`, and `R_k` /
`C_{g,k}`. -/
theorem combined_descent_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) (k : ℕ)
    (hη_le : η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : β k ≤ 1) :
    ∀ᵐ ω ∂P,
      let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
      let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
      let d := sdbgdAnalysisDir f g β ρ x k
      let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
      let Cf := upperErrConst Lf Gf (η k) τ
      let Cg := lowerErrConst Lg Gf (η k) (β k) (ρ k) τ
      let R := combinedErrConst Lg Gf (η k) (β k) Cf Cg
      (‖d ω‖ ^ 2 ≤
        (4 / η k) * sdbgdDeltaStep f ℱ P x k ω +
          (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * sdbgdDeltaStep g ℱ P x k ω + R) ∧
      ((β k / 2) * ‖∇ g (x k ω)‖ ^ 2 ≤
        4 * Lg * sdbgdDeltaStep f ℱ P x k ω +
          (8 * Lg * β k * η k + 2) / η k * sdbgdDeltaStep g ℱ P x k ω +
          η k * Lg * R + Cg) := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  let d := sdbgdAnalysisDir f g β ρ x k
  let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
  let Cf := upperErrConst Lf Gf (η k) τ
  let Cg := lowerErrConst Lg Gf (η k) (β k) (ρ k) τ
  let R := combinedErrConst Lg Gf (η k) (β k) Cf Cg
  have hup := upper_descent_le hprob hsmooth hf_meas hg_meas
    hη (fun j ↦ (hβ j).le) hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hlo := lower_descent_le hprob hsmooth hf_meas hg_meas
    hη hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  filter_upwards [hup, hlo] with ω hω_up hω_lo
  have hηk := hη k
  have hβk := hβ k
  have hLg := hsmooth.lg_pos
  have hLf := hsmooth.lf_pos
  have hGf := hsmooth.gf_pos
  set δf : ℝ := sdbgdDeltaStep f ℱ P x k ω
  set δg : ℝ := sdbgdDeltaStep g ℱ P x k ω
  set Hk : ℝ := δg / η k + Lg * η k * ‖d ω‖ ^ 2 + Cg
  have hHk_ge : (β k / 2) * ‖∇ g (x k ω)‖ ^ 2 ≤ Hk := hω_lo
  have hHk_nn : 0 ≤ Hk :=
    (mul_nonneg (div_nonneg hβk.le zero_le_two) (sq_nonneg _)).trans hHk_ge
  have hterm1 : (β k) ^ 2 * ‖∇ g (x k ω)‖ ^ 2 ≤ 2 * β k * Hk := by
    have hmul := mul_le_mul_of_nonneg_left hHk_ge (by positivity : 0 ≤ 2 * β k)
    have hid : 2 * β k * (β k / 2 * ‖∇ g (x k ω)‖ ^ 2) = (β k) ^ 2 * ‖∇ g (x k ω)‖ ^ 2 := by ring
    linarith
  have hterm2 : β k * Gf * ‖∇ g (x k ω)‖ ≤ Real.sqrt (2 * β k) * Gf * Real.sqrt Hk := by
    have hnorm_le : Real.sqrt (β k / 2) * ‖∇ g (x k ω)‖ ≤ Real.sqrt Hk := by
      have hsq : Real.sqrt (β k / 2 * ‖∇ g (x k ω)‖ ^ 2) ≤ Real.sqrt Hk :=
        Real.sqrt_le_sqrt hHk_ge
      rwa [Real.sqrt_mul (div_nonneg hβk.le zero_le_two), Real.sqrt_sq (norm_nonneg _)] at hsq
    have hsqrt_id : Real.sqrt (2 * β k) * Real.sqrt (β k / 2) = β k := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * β k),
        show (2 * β k) * (β k / 2) = (β k) ^ 2 by ring, Real.sqrt_sq hβk.le]
    calc
      β k * Gf * ‖∇ g (x k ω)‖
          = (Real.sqrt (2 * β k) * Real.sqrt (β k / 2)) * Gf * ‖∇ g (x k ω)‖ := by
            rw [hsqrt_id]
      _ = Real.sqrt (2 * β k) * Gf * (Real.sqrt (β k / 2) * ‖∇ g (x k ω)‖) := by ring
      _ ≤ Real.sqrt (2 * β k) * Gf * Real.sqrt Hk :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
  have hhalf : 1 / 2 ≤ 1 - Lf * η k - 2 * β k * Lg * η k := by
    have hstep1 : 2 * β k * Lg * η k ≤ 2 * Lg * η k := by
      have : 2 * β k * Lg ≤ 2 * Lg := by nlinarith
      exact mul_le_mul_of_nonneg_right this hηk.le
    have hsum_pos : 0 < Lf + 2 * Lg := by positivity
    have hstep2 : (Lf + 2 * Lg) * η k ≤ 1 / 2 := by
      calc
        (Lf + 2 * Lg) * η k ≤ (Lf + 2 * Lg) * (1 / (2 * (Lf + 2 * Lg))) :=
            mul_le_mul_of_nonneg_left hη_le hsum_pos.le
        _ = 1 / 2 := by field_simp [hsum_pos.ne']
    linarith
  have hd_half : (1 / 2 : ℝ) * ‖d ω‖ ^ 2 ≤
      δf / η k + 2 * β k * δg / η k + Real.sqrt (2 * β k) * Gf * Real.sqrt Hk + Cf +
        2 * β k * Cg := by
    have hmul : (1 / 2 : ℝ) * ‖d ω‖ ^ 2 ≤ (1 - Lf * η k - 2 * β k * Lg * η k) * ‖d ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)
    have hup' : (1 - Lf * η k) * ‖d ω‖ ^ 2 ≤
        δf / η k + 2 * β k * Hk + Real.sqrt (2 * β k) * Gf * Real.sqrt Hk + Cf := by
      dsimp only [ℱ, x, d, τ, Cf] at hω_up ⊢
      linarith
    have hHk_expand : 2 * β k * Hk =
        2 * β k * δg / η k + 2 * β k * Lg * η k * ‖d ω‖ ^ 2 + 2 * β k * Cg := by
      dsimp only [Hk]
      ring
    linarith
  have hd_le_sqrt : ‖d ω‖ ^ 2 ≤
      2 * δf / η k + 4 * β k * δg / η k + 2 * Real.sqrt (2 * β k) * Gf * Real.sqrt Hk +
        2 * Cf + 4 * β k * Cg := by
    have hmul := mul_le_mul_of_nonneg_left hd_half (by norm_num : (0 : ℝ) ≤ 2)
    have hr : 2 * (δf / η k + 2 * β k * δg / η k + Real.sqrt (2 * β k) * Gf * Real.sqrt Hk +
        Cf + 2 * β k * Cg) =
        2 * δf / η k + 4 * β k * δg / η k + 2 * Real.sqrt (2 * β k) * Gf * Real.sqrt Hk +
          2 * Cf + 4 * β k * Cg := by ring
    linarith
  have hLη_pos : 0 < Lg * η k := by positivity
  have hsqrt_Hk : Real.sqrt Hk = Real.sqrt (Lg * η k) * Real.sqrt (Hk / (Lg * η k)) := by
    rw [← Real.sqrt_mul hLη_pos.le, mul_div_cancel₀ _ hLη_pos.ne']
  have hquad_hyp : Hk / (Lg * η k) ≤
      (2 * δf / η k + 4 * β k * δg / η k + δg / (Lg * (η k) ^ 2) + 2 * Cf + 4 * β k * Cg +
        Cg / (Lg * η k)) +
        (2 * Real.sqrt (2 * β k) * Gf * Real.sqrt (Lg * η k)) * Real.sqrt (Hk / (Lg * η k)) := by
    have hHk_div : Hk / (Lg * η k) = δg / (Lg * (η k) ^ 2) + ‖d ω‖ ^ 2 + Cg / (Lg * η k) := by
      dsimp only [Hk]
      field_simp [hηk.ne', hLg.ne']
    have hd_le' : ‖d ω‖ ^ 2 ≤
        2 * δf / η k + 4 * β k * δg / η k +
          (2 * Real.sqrt (2 * β k) * Gf * Real.sqrt (Lg * η k)) * Real.sqrt (Hk / (Lg * η k)) +
          2 * Cf + 4 * β k * Cg := by
      have hre : 2 * Real.sqrt (2 * β k) * Gf * Real.sqrt Hk =
          (2 * Real.sqrt (2 * β k) * Gf * Real.sqrt (Lg * η k)) * Real.sqrt (Hk / (Lg * η k)) := by
        rw [hsqrt_Hk]
        ring
      linarith
    linarith
  have hquad_out := le_two_mul_add_sq_of_le_add_mul_sqrt
    (div_nonneg hHk_nn hLη_pos.le) hquad_hyp
  have hD_sq : (2 * Real.sqrt (2 * β k) * Gf * Real.sqrt (Lg * η k)) ^ 2 =
      8 * β k * Lg * η k * Gf ^ 2 := by
    calc
      (2 * Real.sqrt (2 * β k) * Gf * Real.sqrt (Lg * η k)) ^ 2
          = 4 * (Real.sqrt (2 * β k)) ^ 2 * Gf ^ 2 * (Real.sqrt (Lg * η k)) ^ 2 := by ring
      _ = 4 * (2 * β k) * Gf ^ 2 * (Lg * η k) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hLη_pos.le]
      _ = 8 * β k * Lg * η k * Gf ^ 2 := by ring
  rw [hD_sq] at hquad_out
  have hfirst : ‖d ω‖ ^ 2 ≤
      (4 / η k) * δf + (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * δg + R := by
    have hHk_div : Hk / (Lg * η k) = δg / (Lg * (η k) ^ 2) + ‖d ω‖ ^ 2 + Cg / (Lg * η k) := by
      dsimp only [Hk]
      field_simp [hηk.ne', hLg.ne']
    have hrew : 2 * (2 * δf / η k + 4 * β k * δg / η k + δg / (Lg * (η k) ^ 2) + 2 * Cf +
        4 * β k * Cg + Cg / (Lg * η k)) + 8 * β k * Lg * η k * Gf ^ 2 -
        (δg / (Lg * (η k) ^ 2) + Cg / (Lg * η k)) =
        (4 / η k) * δf + (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * δg + R := by
      dsimp only [R]
      rw [combinedErrConst_def]
      field_simp [hηk.ne', hLg.ne']
      ring
    linarith
  refine ⟨hfirst, ?_⟩
  have hmul_first := mul_le_mul_of_nonneg_left hfirst hLη_pos.le
  have hsub_rew : δg / η k + Lg * η k *
      ((4 / η k) * δf + (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * δg + R) + Cg =
      4 * Lg * δf + (8 * Lg * β k * η k + 2) / η k * δg + η k * Lg * R + Cg := by
    field_simp [hηk.ne', hLg.ne']
    ring
  dsimp only [Hk] at hHk_ge
  linarith

end OneStepDescent

/-! ### Summation by parts and `thm:main` residual bounds -/

section MainTheorem

variable {H Ω Ξ Ζ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] [MeasurableSpace Ζ]

private lemma sum_by_parts_nonincreasing_aux {w e : ℕ → ℝ} :
    ∀ {K : ℕ}, 1 ≤ K →
      ∑ k ∈ Finset.range K, w k * (e k - e (k + 1)) =
        w 0 * e 0 - w (K - 1) * e K +
          ∑ k ∈ Finset.range (K - 1), (w (k + 1) - w k) * e (k + 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_one, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
    ring
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_sub_one]
    have hke : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hsplit :
        ∑ i ∈ Finset.range k, (w (i + 1) - w i) * e (i + 1) =
          ∑ i ∈ Finset.range (k - 1), (w (i + 1) - w i) * e (i + 1) +
            (w k - w (k - 1)) * e k := by
      conv_lhs => rw [← hke]
      rw [Finset.sum_range_succ, hke]
    rw [hsplit]
    ring

omit [MeasurableSpace H] [BorelSpace H] in
/-- **Summation by parts for expected one-step decreases:** for any `L`-smooth objective `h`
bounded below (`BddBelow (Set.range h)`), any `x : ℕ → Ω → H` with `x 0 = fun _ ↦ x₀` and
`x k ∈ L^2(P; H)`, and any nonnegative nonincreasing weights `w` on `0, ..., K - 1` (`K ≥ 1`),
`∑ k < K, w k * ∫ ω, sdbgdDeltaStep h ℱ P x k ω ∂P ≤ w 0 * (h x₀ - sInf (Set.range h))`. -/
theorem sum_weighted_deltaStep_le {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {L : ℝ} {h : H → ℝ} (hL : TauCeti.HasLipschitzGrad L h (∇ h))
    (hbdd : BddBelow (Set.range h)) {x : ℕ → Ω → H} {x₀ : H} (hx0 : ∀ ω, x 0 ω = x₀)
    (hx_L2 : ∀ k, MemLp (x k) 2 P) {w : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hw_nn : ∀ k < K, 0 ≤ w k) (hw_anti : ∀ k, k + 1 < K → w (k + 1) ≤ w k) :
    ∑ k ∈ Finset.range K, w k * ∫ ω, sdbgdDeltaStep h ℱ P x k ω ∂P ≤
      w 0 * (h x₀ - sInf (Set.range h)) := by
  let hmin : ℝ := sInf (Set.range h)
  let e : ℕ → ℝ := fun k ↦ ∫ ω, h (x k ω) ∂P - hmin
  have he_nn : ∀ k, 0 ≤ e k := fun k ↦ by
    dsimp only [e]
    rw [sub_nonneg]
    have hint := integrable_comp_of_lipschitzGrad hL (hx_L2 k)
    have hle := integral_mono (integrable_const hmin) hint fun ω ↦
      csInf_le hbdd (Set.mem_range_self (x k ω))
    simpa only [integral_const, probReal_univ, one_smul] using hle
  have he_diff : ∀ k, ∫ ω, sdbgdDeltaStep h ℱ P x k ω ∂P = e k - e (k + 1) := fun k ↦ by
    have hk := integrable_comp_of_lipschitzGrad hL (hx_L2 k)
    have hce : Integrable (fun ω ↦ P[fun ω' ↦ h (x (k + 1) ω') | ℱ k] ω) P := integrable_condExp
    simp_rw [sdbgdDeltaStep_def]
    rw [integral_sub hk hce, integral_condExp (ℱ.le k)]
    dsimp only [e]
    ring
  simp_rw [he_diff]
  rw [sum_by_parts_nonincreasing_aux hK]
  have he0 : e 0 = h x₀ - sInf (Set.range h) := by
    dsimp only [e, hmin]
    simp_rw [hx0]
    simp
  have hlast_nn : 0 ≤ w (K - 1) * e K := mul_nonneg (hw_nn (K - 1) (by omega)) (he_nn K)
  have hsum_nonpos : ∑ k ∈ Finset.range (K - 1), (w (k + 1) - w k) * e (k + 1) ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ by
      have hk_lt : k + 1 < K := by
        rw [Finset.mem_range] at hk
        omega
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hw_anti k hk_lt)) (he_nn (k + 1))
  rw [he0]
  linarith

private lemma stronglyMeasurable_and_integrable_norm_sq_grad_g {P : Measure Ω}
    [IsProbabilityMeasure P] {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ]
    [IsProbabilityMeasure μζ] {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) (k : ℕ) :
    let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
    let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
    StronglyMeasurable[ℱ k] (fun ω ↦ ‖∇ g (x k ω)‖ ^ 2) ∧
      Integrable (fun ω ↦ ‖∇ g (x k ω)‖ ^ 2) P := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  have hx_sm := stronglyMeasurable_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hx_L2 := memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  refine ⟨((hsmooth.hasLipschitzGrad_g.continuous_grad.comp_stronglyMeasurable hx_sm).norm).pow 2,
    (memLp_grad_comp hsmooth.hasLipschitzGrad_g (hx_sm.mono (ℱ.le k))
      hx_L2).integrable_norm_pow (by norm_num)⟩

private lemma stronglyMeasurable_and_integrable_norm_sq_dir {P : Measure Ω}
    [IsProbabilityMeasure P] {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ]
    [IsProbabilityMeasure μζ] {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) (k : ℕ) :
    let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
    let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
    StronglyMeasurable[ℱ k] (fun ω ↦ ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2) ∧
      Integrable (fun ω ↦ ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2) P := by
  have hx_sm := stronglyMeasurable_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hx_L2 := memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  obtain ⟨hd_sm, hd_L2⟩ := stronglyMeasurable_and_memLp_sdbgdAnalysisDir hsmooth
    (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas k hx_sm hx_L2
  exact ⟨hd_sm.norm.pow 2, hd_L2.integrable_norm_pow (by norm_num)⟩

private lemma step_expected_grad_g_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) (k : ℕ)
    (hη_le : η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : β k ≤ 1) :
    let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
    let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
    let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
    let Cf := upperErrConst Lf Gf (η k) τ
    let Cg := lowerErrConst Lg Gf (η k) (β k) (ρ k) τ
    let R := combinedErrConst Lg Gf (η k) (β k) Cf Cg
    η k * β k * ∫ ω, ‖∇ g (x k ω)‖ ^ 2 ∂P ≤
      8 * Lg * (η k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P) +
        (16 * η k * β k * Lg + 4) * ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P +
        2 * ((η k) ^ 2 * Lg * R + η k * Cg) := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
  let Cf := upperErrConst Lf Gf (η k) τ
  let Cg := lowerErrConst Lg Gf (η k) (β k) (ρ k) τ
  let R := combinedErrConst Lg Gf (η k) (β k) Cf Cg
  have hx_L2 := memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hcomb := combined_descent_le hprob hsmooth hf_meas hg_meas hη hβ hρ
    hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k hη_le hβ_le
  have hgrad_sq_int : Integrable (fun ω ↦ ‖∇ g (x k ω)‖ ^ 2) P :=
    (stronglyMeasurable_and_integrable_norm_sq_grad_g (η := η) hsmooth hf_meas
      hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k).2
  have hδf_int : Integrable (fun ω ↦ sdbgdDeltaStep f ℱ P x k ω) P :=
    (integrable_comp_of_lipschitzGrad hsmooth.hasLipschitzGrad_f hx_L2).sub integrable_condExp
  have hδg_int : Integrable (fun ω ↦ sdbgdDeltaStep g ℱ P x k ω) P :=
    (integrable_comp_of_lipschitzGrad hsmooth.hasLipschitzGrad_g hx_L2).sub integrable_condExp
  have hLg := hsmooth.lg_pos
  have hae_mul : (fun ω ↦ η k * β k * ‖∇ g (x k ω)‖ ^ 2) ≤ᵐ[P] fun ω ↦
      8 * Lg * η k * sdbgdDeltaStep f ℱ P x k ω +
        (16 * Lg * β k * η k + 4) * sdbgdDeltaStep g ℱ P x k ω +
        2 * ((η k) ^ 2 * Lg * R + η k * Cg) := by
    filter_upwards [hcomb] with ω ⟨_, hω⟩
    have hmul := mul_le_mul_of_nonneg_left hω (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hη k).le)
    have hrew_l : 2 * η k * (β k / 2 * ‖∇ g (x k ω)‖ ^ 2) = η k * β k * ‖∇ g (x k ω)‖ ^ 2 := by
      ring
    have hrew_r :
        2 * η k * (4 * Lg * sdbgdDeltaStep f ℱ P x k ω +
            (8 * Lg * β k * η k + 2) / η k * sdbgdDeltaStep g ℱ P x k ω +
            η k * Lg * R + Cg) =
          8 * Lg * η k * sdbgdDeltaStep f ℱ P x k ω +
            (16 * Lg * β k * η k + 4) * sdbgdDeltaStep g ℱ P x k ω +
            2 * ((η k) ^ 2 * Lg * R + η k * Cg) := by
      field_simp [(hη k).ne']
      ring
    linarith
  have hrhs_int : Integrable (fun ω ↦
      8 * Lg * η k * sdbgdDeltaStep f ℱ P x k ω +
        (16 * Lg * β k * η k + 4) * sdbgdDeltaStep g ℱ P x k ω +
        2 * ((η k) ^ 2 * Lg * R + η k * Cg)) P :=
    ((hδf_int.const_mul _).add (hδg_int.const_mul _)).add (integrable_const _)
  have hint := integral_mono_ae (hgrad_sq_int.const_mul _) hrhs_int hae_mul
  have hint_rhs :
      ∫ ω, (8 * Lg * η k * sdbgdDeltaStep f ℱ P x k ω +
          (16 * Lg * β k * η k + 4) * sdbgdDeltaStep g ℱ P x k ω +
          2 * ((η k) ^ 2 * Lg * R + η k * Cg)) ∂P =
        8 * Lg * η k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P +
          (16 * Lg * β k * η k + 4) * ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P +
          2 * ((η k) ^ 2 * Lg * R + η k * Cg) := by
    have h1 := integral_add (μ := P)
      (f := fun ω ↦ 8 * Lg * η k * sdbgdDeltaStep f ℱ P x k ω +
        (16 * Lg * β k * η k + 4) * sdbgdDeltaStep g ℱ P x k ω)
      (g := fun _ ↦ 2 * ((η k) ^ 2 * Lg * R + η k * Cg))
      ((hδf_int.const_mul _).add (hδg_int.const_mul _)) (integrable_const _)
    have h2 := integral_add (μ := P)
      (f := fun ω ↦ 8 * Lg * η k * sdbgdDeltaStep f ℱ P x k ω)
      (g := fun ω ↦ (16 * Lg * β k * η k + 4) * sdbgdDeltaStep g ℱ P x k ω)
      (hδf_int.const_mul _) (hδg_int.const_mul _)
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, hint_rhs] at hint
  linarith

private lemma step_expected_dir_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) (k : ℕ)
    (hη_le : η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : β k ≤ 1) :
    let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
    let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
    let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
    let Cf := upperErrConst Lf Gf (η k) τ
    let Cg := lowerErrConst Lg Gf (η k) (β k) (ρ k) τ
    let R := combinedErrConst Lg Gf (η k) (β k) Cf Cg
    ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P ≤
      (4 / η k) * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P +
        (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P + R := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
  let Cf := upperErrConst Lf Gf (η k) τ
  let Cg := lowerErrConst Lg Gf (η k) (β k) (ρ k) τ
  let R := combinedErrConst Lg Gf (η k) (β k) Cf Cg
  have hx_L2 := memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
    (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hcomb := combined_descent_le hprob hsmooth hf_meas hg_meas hη hβ hρ
    hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k hη_le hβ_le
  have hd_sq_int : Integrable (fun ω ↦ ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2) P :=
    (stronglyMeasurable_and_integrable_norm_sq_dir (η := η) hsmooth hf_meas
      hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k).2
  have hδf_int : Integrable (fun ω ↦ sdbgdDeltaStep f ℱ P x k ω) P :=
    (integrable_comp_of_lipschitzGrad hsmooth.hasLipschitzGrad_f hx_L2).sub integrable_condExp
  have hδg_int : Integrable (fun ω ↦ sdbgdDeltaStep g ℱ P x k ω) P :=
    (integrable_comp_of_lipschitzGrad hsmooth.hasLipschitzGrad_g hx_L2).sub integrable_condExp
  have hrhs_int : Integrable (fun ω ↦
      (4 / η k) * sdbgdDeltaStep f ℱ P x k ω +
        (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * sdbgdDeltaStep g ℱ P x k ω + R) P :=
    ((hδf_int.const_mul _).add (hδg_int.const_mul _)).add (integrable_const _)
  have hae : (fun ω ↦ ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2) ≤ᵐ[P] fun ω ↦
      (4 / η k) * sdbgdDeltaStep f ℱ P x k ω +
        (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * sdbgdDeltaStep g ℱ P x k ω + R := by
    filter_upwards [hcomb] with ω ⟨hω, _⟩
    exact hω
  have hint := integral_mono_ae hd_sq_int hrhs_int hae
  have hint_rhs :
      ∫ ω, ((4 / η k) * sdbgdDeltaStep f ℱ P x k ω +
          (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * sdbgdDeltaStep g ℱ P x k ω + R) ∂P =
        (4 / η k) * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P +
          (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P + R := by
    have h1 := integral_add (μ := P)
      (f := fun ω ↦ (4 / η k) * sdbgdDeltaStep f ℱ P x k ω +
        (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * sdbgdDeltaStep g ℱ P x k ω)
      (g := fun _ ↦ R)
      ((hδf_int.const_mul _).add (hδg_int.const_mul _)) (integrable_const _)
    have h2 := integral_add (μ := P)
      (f := fun ω ↦ (4 / η k) * sdbgdDeltaStep f ℱ P x k ω)
      (g := fun ω ↦ (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) * sdbgdDeltaStep g ℱ P x k ω)
      (hδf_int.const_mul _) (hδg_int.const_mul _)
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hint_rhs] at hint
  exact hint

/-- Lower-level error constant `C_{g, k}` at iteration `k` of SDBGD. -/
def sdbgdStepCg (Lg Gf σfSq σgSq : ℝ) (η β ρ : ℕ → ℝ) (Bf Bg : ℕ → ℕ) (k : ℕ) : ℝ :=
  lowerErrConst Lg Gf (η k) (β k) (ρ k) (tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k))

/-- Definitional formula for `Papers.arxiv_2609_06580.sdbgdStepCg`. -/
theorem sdbgdStepCg_def (Lg Gf σfSq σgSq : ℝ) (η β ρ : ℕ → ℝ) (Bf Bg : ℕ → ℕ) (k : ℕ) :
    sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k =
      lowerErrConst Lg Gf (η k) (β k) (ρ k) (tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)) :=
  rfl

/-- Combined error constant `R_k` at iteration `k` of SDBGD. -/
def sdbgdStepR (Lf Lg Gf σfSq σgSq : ℝ) (η β ρ : ℕ → ℝ) (Bf Bg : ℕ → ℕ) (k : ℕ) : ℝ :=
  let τ := tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)
  combinedErrConst Lg Gf (η k) (β k) (upperErrConst Lf Gf (η k) τ)
    (lowerErrConst Lg Gf (η k) (β k) (ρ k) τ)

/-- Definitional formula for `Papers.arxiv_2609_06580.sdbgdStepR`. -/
theorem sdbgdStepR_def (Lf Lg Gf σfSq σgSq : ℝ) (η β ρ : ℕ → ℝ) (Bf Bg : ℕ → ℕ) (k : ℕ) :
    sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k =
      combinedErrConst Lg Gf (η k) (β k)
        (upperErrConst Lf Gf (η k) (tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k)))
        (lowerErrConst Lg Gf (η k) (β k) (ρ k)
          (tauConst (β k) (ρ k) Gf σfSq σgSq (Bf k) (Bg k))) :=
  rfl

/-- **Main Residual Bound (Part 1 — Weighted-Sum Form):**
for `K ≥ 1`, `\eta_k \le \frac{1}{2(L_f + 2L_g)}`, `0 < \beta_k \le 1`, and nonincreasing
`(\eta_k)` and `(\beta_k)`,
`\sum_{k=0}^{K-1} \eta_k \beta_k \mathbb{E}[\|\nabla g(x_k)\|^2] \le`
`8 \eta_0 L_g \Delta_f + (16 \eta_0 \beta_0 L_g + 4)\Delta_g +`
`2 \sum_{k=0}^{K-1} (\eta_k^2 L_g R_k + \eta_k C_{g,k})`. -/
theorem sum_weighted_norm_sq_grad_g_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hη_anti : ∀ k, k + 1 < K → η (k + 1) ≤ η k)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k) :
    ∑ k ∈ Finset.range K,
        η k * β k * ∫ ω, ‖∇ g (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀ k ω)‖ ^ 2 ∂P ≤
      8 * η 0 * Lg * deltaF f x₀ + (16 * η 0 * β 0 * Lg + 4) * deltaG g x₀ +
        2 * ∑ k ∈ Finset.range K,
          ((η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k +
            η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k) := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  have hx_L2 : ∀ k, MemLp (x k) 2 P := fun k ↦
    memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
      (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hLg := hsmooth.lg_pos
  have hsum_le := Finset.sum_le_sum fun k hk ↦
    step_expected_grad_g_le hprob hsmooth hf_meas hg_meas hη hβ hρ hBf hBg
      hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k (hη_le k (Finset.mem_range.1 hk))
      (hβ_le k (Finset.mem_range.1 hk))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    at hsum_le
  have hsbp_f := sum_weighted_deltaStep_le ℱ hsmooth.hasLipschitzGrad_f hprob.bddBelow_range_f
    (fun ω ↦ sdbgdIterates_zero ..) hx_L2 (w := η) hK (fun k _ ↦ (hη k).le) hη_anti
  have hsbp_g := sum_weighted_deltaStep_le ℱ hsmooth.hasLipschitzGrad_g hprob.bddBelow_range_g
    (fun ω ↦ sdbgdIterates_zero ..) hx_L2 (w := fun k ↦ 16 * η k * β k * Lg + 4) hK
    (fun k _ ↦ by have := hη k; have := hβ k; positivity)
    (fun k hk ↦ by
      have hmul : η (k + 1) * β (k + 1) ≤ η k * β k :=
        mul_le_mul (hη_anti k hk) (hβ_anti k hk) (hβ (k + 1)).le (hη k).le
      nlinarith)
  have hmul_f : 8 * Lg * ∑ k ∈ Finset.range K, η k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P ≤
      8 * η 0 * Lg * deltaF f x₀ := by
    have := mul_le_mul_of_nonneg_left hsbp_f (by positivity : 0 ≤ 8 * Lg)
    rw [deltaF_def]
    linarith
  have heq_g : (16 * η 0 * β 0 * Lg + 4) * deltaG g x₀ =
      (16 * η 0 * β 0 * Lg + 4) * (g x₀ - sInf (Set.range g)) := by rw [deltaG_def]
  simp only [sdbgdStepR_def, sdbgdStepCg_def]
  linarith

/-- **Main Residual Bound (Part 2 — Weighted-Sum Form, Nonincreasing `β/η`):**
for `K ≥ 1`, `\eta_k \le \frac{1}{2(L_f + 2L_g)}`, `0 < \beta_k \le 1`, and nonincreasing
`(\beta_k)` and `(\beta_k / \eta_k)`,
`\sum_{k=0}^{K-1} \eta_k \beta_k \mathbb{E}[\|d_k\|^2] \le`
`4 \beta_0 \Delta_f + \frac{8 \beta_0^2 L_g + \beta_0 / \eta_0}{L_g}\Delta_g +`
`\sum_{k=0}^{K-1} \eta_k \beta_k R_k`. -/
theorem sum_weighted_norm_sq_dir_le_of_ratio_antitone {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k)
    (hratio_anti : ∀ k, k + 1 < K → β (k + 1) / η (k + 1) ≤ β k / η k) :
    ∑ k ∈ Finset.range K, η k * β k *
        ∫ ω, ‖sdbgdAnalysisDir f g β ρ (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) k ω‖ ^ 2 ∂P ≤
      4 * β 0 * deltaF f x₀ +
        (8 * (β 0) ^ 2 * Lg + β 0 / η 0) / Lg * deltaG g x₀ +
        ∑ k ∈ Finset.range K, η k * β k * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  let R := sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg
  have hx_L2 : ∀ k, MemLp (x k) 2 P := fun k ↦
    memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
      (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hLg := hsmooth.lg_pos
  have hstep : ∀ k < K,
      η k * β k * ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P ≤
        4 * (β k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P) +
          ((8 * (β k) ^ 2 * Lg + β k / η k) / Lg) * ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P +
          η k * β k * R k := by
    intro k hk
    have hdir := step_expected_dir_le hprob hsmooth hf_meas hg_meas hη hβ hρ
      hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k (hη_le k hk) (hβ_le k hk)
    have hmul := mul_le_mul_of_nonneg_left hdir (mul_nonneg (hη k).le (hβ k).le)
    have hrew :
        η k * β k * ((4 / η k) * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P +
            (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) *
              ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P + R k) =
          4 * (β k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P) +
            ((8 * (β k) ^ 2 * Lg + β k / η k) / Lg) * ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P +
            η k * β k * R k := by
      field_simp [(hη k).ne', hLg.ne']
    dsimp only [R, sdbgdStepR] at hrew ⊢
    linarith
  have hsum_le := Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.1 hk)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hsbp_f := sum_weighted_deltaStep_le ℱ hsmooth.hasLipschitzGrad_f hprob.bddBelow_range_f
    (fun ω ↦ sdbgdIterates_zero ..) hx_L2 (w := β) hK (fun k _ ↦ (hβ k).le) hβ_anti
  have hsbp_g := sum_weighted_deltaStep_le ℱ hsmooth.hasLipschitzGrad_g hprob.bddBelow_range_g
    (fun ω ↦ sdbgdIterates_zero ..) hx_L2
    (w := fun k ↦ (8 * (β k) ^ 2 * Lg + β k / η k) / Lg) hK
    (fun k _ ↦ by have := hη k; have := hβ k; positivity)
    (fun k hk ↦ by
      have h1 := hβ_anti k hk
      have h2 := hratio_anti k hk
      have hsq : (β (k + 1)) ^ 2 ≤ (β k) ^ 2 := by nlinarith [hβ (k + 1), hβ k]
      exact div_le_div_of_nonneg_right (by nlinarith) hLg.le)
  rw [← deltaF_def] at hsbp_f
  rw [← deltaG_def] at hsbp_g
  have h4f : 4 * ∑ k ∈ Finset.range K, β k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P ≤
      4 * β 0 * deltaF f x₀ := by
    have := mul_le_mul_of_nonneg_left hsbp_f (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  dsimp only [x, R] at hsum_le h4f hsbp_g ⊢
  linarith

/-- **Main Residual Bound (Part 3 — Weighted-Sum Form, Nondecreasing `β/η`):**
for `K ≥ 1`, `\eta_k \le \frac{1}{2(L_f + 2L_g)}`, `0 < \beta_k \le 1`, nonincreasing
`(\eta_k)` and `(\beta_k)`, and nondecreasing `(\beta_k / \eta_k)`,
`\sum_{k=0}^{K-1} \eta_k \beta_k \mathbb{E}[\|d_k\|^2] \le`
`\frac{\beta_{K-1}}{\eta_{K-1}}\left(4 \eta_0 \Delta_f +`
`\frac{8 L_g \beta_0 \eta_0 + 1}{L_g}\Delta_g + \sum_{k=0}^{K-1} \eta_k^2 R_k\right)`. -/
theorem sum_weighted_norm_sq_dir_le_of_ratio_monotone {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hη_anti : ∀ k, k + 1 < K → η (k + 1) ≤ η k)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k)
    (hratio_mono : ∀ k, k + 1 < K → β k / η k ≤ β (k + 1) / η (k + 1)) :
    ∑ k ∈ Finset.range K, η k * β k *
        ∫ ω, ‖sdbgdAnalysisDir f g β ρ (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) k ω‖ ^ 2 ∂P ≤
      (β (K - 1) / η (K - 1)) * (4 * η 0 * deltaF f x₀ +
        (8 * Lg * β 0 * η 0 + 1) / Lg * deltaG g x₀ +
        ∑ k ∈ Finset.range K, (η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) := by
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  let R := sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg
  have hx_L2 : ∀ k, MemLp (x k) 2 P := fun k ↦
    memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
      (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hLg := hsmooth.lg_pos
  have hratio_step : ∀ d k : ℕ, k + d = K - 1 → β k / η k ≤ β (K - 1) / η (K - 1) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [Nat.add_zero] at hk
      rw [hk]
    | succ d ih =>
      intro k hk
      have hk1 : k + 1 < K := by omega
      exact (hratio_mono k hk1).trans (ih (k + 1) (by omega))
  have hratio_le : ∀ k < K, β k / η k ≤ β (K - 1) / η (K - 1) := fun k hk ↦
    hratio_step (K - 1 - k) k (by omega)
  have hstep_sq : ∀ k < K,
      (η k) ^ 2 * ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P ≤
        4 * (η k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P) +
          ((8 * Lg * β k * η k + 1) / Lg) * ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P +
          (η k) ^ 2 * R k := by
    intro k hk
    have hdir := step_expected_dir_le hprob hsmooth hf_meas hg_meas hη hβ hρ
      hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k (hη_le k hk) (hβ_le k hk)
    have hmul := mul_le_mul_of_nonneg_left hdir (sq_nonneg (η k))
    have hrew :
        (η k) ^ 2 * ((4 / η k) * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P +
            (8 * β k * η k * Lg + 1) / ((η k) ^ 2 * Lg) *
              ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P + R k) =
          4 * (η k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P) +
            ((8 * Lg * β k * η k + 1) / Lg) * ∫ ω, sdbgdDeltaStep g ℱ P x k ω ∂P +
            (η k) ^ 2 * R k := by
      field_simp [(hη k).ne', hLg.ne']
    dsimp only [R, sdbgdStepR] at hrew ⊢
    linarith
  have hsum_sq :
      ∑ k ∈ Finset.range K, (η k) ^ 2 * ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P ≤
        4 * η 0 * deltaF f x₀ + (8 * Lg * β 0 * η 0 + 1) / Lg * deltaG g x₀ +
          ∑ k ∈ Finset.range K, (η k) ^ 2 * R k := by
    have hle := Finset.sum_le_sum fun k hk ↦ hstep_sq k (Finset.mem_range.1 hk)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    have hsbp_f := sum_weighted_deltaStep_le ℱ hsmooth.hasLipschitzGrad_f hprob.bddBelow_range_f
      (fun ω ↦ sdbgdIterates_zero ..) hx_L2 (w := η) hK (fun k _ ↦ (hη k).le) hη_anti
    have hsbp_g := sum_weighted_deltaStep_le ℱ hsmooth.hasLipschitzGrad_g hprob.bddBelow_range_g
      (fun ω ↦ sdbgdIterates_zero ..) hx_L2
      (w := fun k ↦ (8 * Lg * β k * η k + 1) / Lg) hK
      (fun k _ ↦ by have := hη k; have := hβ k; positivity)
      (fun k hk ↦ by
        have hmul : β (k + 1) * η (k + 1) ≤ β k * η k :=
          mul_le_mul (hβ_anti k hk) (hη_anti k hk) (hη (k + 1)).le (hβ k).le
        exact div_le_div_of_nonneg_right (by nlinarith) hLg.le)
    rw [← deltaF_def] at hsbp_f
    rw [← deltaG_def] at hsbp_g
    have h4f : 4 * ∑ k ∈ Finset.range K, η k * ∫ ω, sdbgdDeltaStep f ℱ P x k ω ∂P ≤
        4 * η 0 * deltaF f x₀ := by
      have := mul_le_mul_of_nonneg_left hsbp_f (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    dsimp only [x] at hle h4f hsbp_g ⊢
    linarith
  have hsum_ratio :
      ∑ k ∈ Finset.range K, η k * β k * ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P ≤
        (β (K - 1) / η (K - 1)) *
          ∑ k ∈ Finset.range K, (η k) ^ 2 * ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.1 hk
    have hterm : η k * β k = (β k / η k) * (η k) ^ 2 := by
      field_simp [(hη k).ne']
    have hint_nn : 0 ≤ ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc
      η k * β k * ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P
          = (β k / η k) * ((η k) ^ 2 * ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P) := by
            rw [hterm, mul_assoc]
      _ ≤ (β (K - 1) / η (K - 1)) *
            ((η k) ^ 2 * ∫ ω, ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_right (hratio_le k hk_lt) (mul_nonneg (sq_nonneg _) hint_nn)
  have hr_nn : 0 ≤ β (K - 1) / η (K - 1) :=
    div_nonneg (hβ (K - 1)).le (hη (K - 1)).le
  exact hsum_ratio.trans (mul_le_mul_of_nonneg_left hsum_sq hr_nn)

private lemma indepFun_measurable_of_filtration {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {N_K : Ω → Fin K}
    (hind : Indep (MeasurableSpace.comap N_K inferInstance) (ℱ K) P)
    {k : Fin K} {V : Ω → ℝ} (hV : StronglyMeasurable[ℱ k] V) :
    IndepFun N_K V P := by
  have hle : MeasurableSpace.comap V inferInstance ≤ ℱ K :=
    (hV.measurable.mono (ℱ.mono (Fin.isLt k).le) le_rfl).comap_le
  exact indep_of_indep_of_le_right hind hle

private lemma integral_stopping_weighted_div_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {η β : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k)
    {K : ℕ} (hK : 1 ≤ K) {N_K : Ω → Fin K} (hNK : Measurable N_K)
    (hNK_law : ∀ k : Fin K, P {ω | N_K ω = k} =
      ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j))
    (hNK_indep : Indep (MeasurableSpace.comap N_K inferInstance) (ℱ K) P)
    {V : ℕ → Ω → ℝ} (hV : ∀ k, StronglyMeasurable[ℱ k] (V k) ∧ Integrable (V k) P) :
    ∫ ω, V (N_K ω) ω ∂P =
      (∑ k ∈ Finset.range K, η k * β k * ∫ ω, V k ω ∂P) /
        ∑ j ∈ Finset.range K, η j * β j := by
  have hw_pos : 0 < ∑ j ∈ Finset.range K, η j * β j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hη j) (hβ j)) (Finset.nonempty_range_iff.2 (by omega))
  have hstop := integral_stopping_eq_weighted_avg hNK
    (fun k _ ↦ div_nonneg (mul_nonneg (hη k).le (hβ k).le) hw_pos.le) hNK_law
    (fun k _ ↦ (hV k).2) (fun k ↦ indepFun_measurable_of_filtration hNK_indep (hV k).1)
  rw [hstop, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Main Residual Bound (Part 1 — Product-Measure Form):**
expected lower-level residual under `P.prod (stepWeightedMeasure (fun k ↦ η k * β k) K ...)`. -/
theorem expected_norm_sq_grad_g_prod_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hη_anti : ∀ k, k + 1 < K → η (k + 1) ≤ η k)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k)
    (hw_nn : ∀ k < K, 0 ≤ η k * β k) (hw_pos : 0 < ∑ j ∈ Finset.range K, η j * β j) :
    ∫ p, ‖∇ g (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀ p.2 p.1)‖ ^ 2
        ∂(P.prod (stepWeightedMeasure (fun k ↦ η k * β k) K hw_nn hw_pos)) ≤
      (8 * η 0 * Lg / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
        ((16 * η 0 * β 0 * Lg + 4) / ∑ k ∈ Finset.range K, η k * β k) * deltaG g x₀ +
        (2 * ∑ k ∈ Finset.range K,
          ((η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k +
            η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k)) /
          ∑ k ∈ Finset.range K, η k * β k := by
  have hV_int : ∀ k < K,
      Integrable (fun ω ↦ ‖∇ g (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀ k ω)‖ ^ 2) P :=
    fun k _ ↦ (stronglyMeasurable_and_integrable_norm_sq_grad_g (η := η) hsmooth hf_meas
      hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k).2
  rw [integral_prod_stepWeightedMeasure hw_nn hw_pos hV_int]
  have hsum := sum_weighted_norm_sq_grad_g_le hprob hsmooth hf_meas hg_meas
    hη hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK hη_le hβ_le hη_anti hβ_anti
  refine (div_le_div_of_nonneg_right hsum hw_pos.le).trans_eq ?_
  ring

/-- **Main Residual Bound (Part 2 — Product-Measure, Nonincreasing `β/η`):**
expected analysis-direction residual under
`P.prod (stepWeightedMeasure (fun k ↦ η k * β k) K ...)`. -/
theorem expected_norm_sq_dir_prod_le_of_ratio_antitone {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k)
    (hratio_anti : ∀ k, k + 1 < K → β (k + 1) / η (k + 1) ≤ β k / η k)
    (hw_nn : ∀ k < K, 0 ≤ η k * β k) (hw_pos : 0 < ∑ j ∈ Finset.range K, η j * β j) :
    ∫ p, ‖sdbgdAnalysisDir f g β ρ (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) p.2 p.1‖ ^ 2
        ∂(P.prod (stepWeightedMeasure (fun k ↦ η k * β k) K hw_nn hw_pos)) ≤
      (4 * β 0 / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
        ((8 * (β 0) ^ 2 * Lg + β 0 / η 0) / (Lg * ∑ k ∈ Finset.range K, η k * β k)) *
          deltaG g x₀ +
        (∑ k ∈ Finset.range K, η k * β k * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) /
          ∑ k ∈ Finset.range K, η k * β k := by
  have hV_int : ∀ k < K,
      Integrable (fun ω ↦ ‖sdbgdAnalysisDir f g β ρ
        (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) k ω‖ ^ 2) P :=
    fun k _ ↦ (stronglyMeasurable_and_integrable_norm_sq_dir (η := η) hsmooth hf_meas
      hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k).2
  rw [integral_prod_stepWeightedMeasure hw_nn hw_pos hV_int]
  have hsum := sum_weighted_norm_sq_dir_le_of_ratio_antitone hprob hsmooth hf_meas
    hg_meas hη hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK hη_le hβ_le hβ_anti
    hratio_anti
  refine (div_le_div_of_nonneg_right hsum hw_pos.le).trans_eq ?_
  ring

/-- **Main Residual Bound (Part 3 — Product-Measure, Nondecreasing `β/η`):**
expected analysis-direction residual under
`P.prod (stepWeightedMeasure (fun k ↦ η k * β k) K ...)`. -/
theorem expected_norm_sq_dir_prod_le_of_ratio_monotone {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hη_anti : ∀ k, k + 1 < K → η (k + 1) ≤ η k)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k)
    (hratio_mono : ∀ k, k + 1 < K → β k / η k ≤ β (k + 1) / η (k + 1))
    (hw_nn : ∀ k < K, 0 ≤ η k * β k) (hw_pos : 0 < ∑ j ∈ Finset.range K, η j * β j) :
    ∫ p, ‖sdbgdAnalysisDir f g β ρ (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) p.2 p.1‖ ^ 2
        ∂(P.prod (stepWeightedMeasure (fun k ↦ η k * β k) K hw_nn hw_pos)) ≤
      (β (K - 1) / η (K - 1)) *
        ((4 * η 0 / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
          ((8 * Lg * β 0 * η 0 + 1) / (Lg * ∑ k ∈ Finset.range K, η k * β k)) *
            deltaG g x₀ +
          (∑ k ∈ Finset.range K, (η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) /
            ∑ k ∈ Finset.range K, η k * β k) := by
  have hV_int : ∀ k < K,
      Integrable (fun ω ↦ ‖sdbgdAnalysisDir f g β ρ
        (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) k ω‖ ^ 2) P :=
    fun k _ ↦ (stronglyMeasurable_and_integrable_norm_sq_dir (η := η) hsmooth hf_meas
      hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k).2
  rw [integral_prod_stepWeightedMeasure hw_nn hw_pos hV_int]
  have hsum := sum_weighted_norm_sq_dir_le_of_ratio_monotone hprob hsmooth hf_meas
    hg_meas hη hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK hη_le hβ_le hη_anti
    hβ_anti hratio_mono
  refine (div_le_div_of_nonneg_right hsum hw_pos.le).trans_eq ?_
  ring

/-- **Main Residual Bound (Part 1 — Randomized-Iterate Form):**
for an independent random index `N_K : Ω → Fin K` distributed proportionally to `\eta_k \beta_k`. -/
theorem expected_norm_sq_grad_g_stopping_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hη_anti : ∀ k, k + 1 < K → η (k + 1) ≤ η k)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k)
    {N_K : Ω → Fin K} (hNK : Measurable N_K)
    (hNK_law : ∀ k : Fin K, P {ω | N_K ω = k} =
      ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j))
    (hNK_indep : Indep (MeasurableSpace.comap N_K inferInstance)
      (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P) :
    ∫ ω, ‖∇ g (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀ (N_K ω) ω)‖ ^ 2 ∂P ≤
      (8 * η 0 * Lg / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
        ((16 * η 0 * β 0 * Lg + 4) / ∑ k ∈ Finset.range K, η k * β k) * deltaG g x₀ +
        (2 * ∑ k ∈ Finset.range K,
          ((η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k +
            η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k)) /
          ∑ k ∈ Finset.range K, η k * β k := by
  have hw_pos : 0 < ∑ j ∈ Finset.range K, η j * β j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hη j) (hβ j)) (Finset.nonempty_range_iff.2 (by omega))
  rw [integral_stopping_weighted_div_eq hη hβ hK hNK hNK_law hNK_indep
    (fun k ↦ stronglyMeasurable_and_integrable_norm_sq_grad_g (η := η) hsmooth hf_meas
      hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k)]
  have hsum := sum_weighted_norm_sq_grad_g_le hprob hsmooth hf_meas hg_meas
    hη hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK hη_le hβ_le hη_anti hβ_anti
  refine (div_le_div_of_nonneg_right hsum hw_pos.le).trans_eq ?_
  ring

/-- **Main Residual Bound (Part 2 — Randomized-Iterate Form):**
expected analysis-direction residual when `(\beta_k / \eta_k)` is nonincreasing, for an independent
random index `N_K` distributed proportionally to `\eta_k \beta_k`. -/
theorem expected_norm_sq_dir_stopping_le_of_ratio_antitone {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k)
    (hratio_anti : ∀ k, k + 1 < K → β (k + 1) / η (k + 1) ≤ β k / η k)
    {N_K : Ω → Fin K} (hNK : Measurable N_K)
    (hNK_law : ∀ k : Fin K, P {ω | N_K ω = k} =
      ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j))
    (hNK_indep : Indep (MeasurableSpace.comap N_K inferInstance)
      (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P) :
    ∫ ω, ‖sdbgdAnalysisDir f g β ρ (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀)
        (N_K ω) ω‖ ^ 2 ∂P ≤
      (4 * β 0 / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
        ((8 * (β 0) ^ 2 * Lg + β 0 / η 0) / (Lg * ∑ k ∈ Finset.range K, η k * β k)) *
          deltaG g x₀ +
        (∑ k ∈ Finset.range K, η k * β k * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) /
          ∑ k ∈ Finset.range K, η k * β k := by
  have hw_pos : 0 < ∑ j ∈ Finset.range K, η j * β j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hη j) (hβ j)) (Finset.nonempty_range_iff.2 (by omega))
  rw [integral_stopping_weighted_div_eq hη hβ hK hNK hNK_law hNK_indep
    (fun k ↦ stronglyMeasurable_and_integrable_norm_sq_dir (η := η) hsmooth hf_meas
      hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k)]
  have hsum := sum_weighted_norm_sq_dir_le_of_ratio_antitone hprob hsmooth hf_meas
    hg_meas hη hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK hη_le hβ_le hβ_anti
    hratio_anti
  refine (div_le_div_of_nonneg_right hsum hw_pos.le).trans_eq ?_
  ring

/-- **Main Residual Bound (Part 3 — Randomized-Iterate Form):**
expected analysis-direction residual when `(\beta_k / \eta_k)` is nondecreasing, for an independent
random index `N_K` distributed proportionally to `\eta_k \beta_k`. -/
theorem expected_norm_sq_dir_stopping_le_of_ratio_monotone {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    (hBf : ∀ k, 1 ≤ Bf k) (hBg : ∀ k, 1 ≤ Bg k)
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} (hK : 1 ≤ K)
    (hη_le : ∀ k < K, η k ≤ 1 / (2 * (Lf + 2 * Lg))) (hβ_le : ∀ k < K, β k ≤ 1)
    (hη_anti : ∀ k, k + 1 < K → η (k + 1) ≤ η k)
    (hβ_anti : ∀ k, k + 1 < K → β (k + 1) ≤ β k)
    (hratio_mono : ∀ k, k + 1 < K → β k / η k ≤ β (k + 1) / η (k + 1))
    {N_K : Ω → Fin K} (hNK : Measurable N_K)
    (hNK_law : ∀ k : Fin K, P {ω | N_K ω = k} =
      ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j))
    (hNK_indep : Indep (MeasurableSpace.comap N_K inferInstance)
      (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P) :
    ∫ ω, ‖sdbgdAnalysisDir f g β ρ (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀)
        (N_K ω) ω‖ ^ 2 ∂P ≤
      (β (K - 1) / η (K - 1)) *
        ((4 * η 0 / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
          ((8 * Lg * β 0 * η 0 + 1) / (Lg * ∑ k ∈ Finset.range K, η k * β k)) *
            deltaG g x₀ +
          (∑ k ∈ Finset.range K, (η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) /
            ∑ k ∈ Finset.range K, η k * β k) := by
  have hw_pos : 0 < ∑ j ∈ Finset.range K, η j * β j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hη j) (hβ j)) (Finset.nonempty_range_iff.2 (by omega))
  rw [integral_stopping_weighted_div_eq hη hβ hK hNK hNK_law hNK_indep
    (fun k ↦ stronglyMeasurable_and_integrable_norm_sq_dir (η := η) hsmooth hf_meas
      hg_meas hβ hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k)]
  have hsum := sum_weighted_norm_sq_dir_le_of_ratio_monotone hprob hsmooth hf_meas
    hg_meas hη hβ hρ hBf hBg hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK hη_le hβ_le hη_anti
    hβ_anti hratio_mono
  refine (div_le_div_of_nonneg_right hsum hw_pos.le).trans_eq ?_
  ring

end MainTheorem

end Papers.arxiv_2609_06580

end
