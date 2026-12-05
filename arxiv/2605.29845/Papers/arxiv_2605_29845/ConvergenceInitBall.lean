module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import Papers.arxiv_2605_29845.StochasticSequences
public import Papers.arxiv_2605_29845.GraphConsensus
public import Papers.arxiv_2605_29845.QuantizerMoments
public import Papers.arxiv_2605_29845.ConsensusNorms
public import Papers.arxiv_2605_29845.ConsensusCondExp
public import Papers.arxiv_2605_29845.ConvergenceSteps
public import Papers.arxiv_2605_29845.GradientNet
public import Papers.arxiv_2605_29845.GradientConcentration
public import Papers.arxiv_2605_29845.ConvergenceDescent

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Step III–IV Initial-Ball Conditional Supermartingale Analysis

Formalizes the pointwise Step III descent inequality, the Row-0 conditional expectation bound on
the initial ball $E_K$, and the vector Robbins–Siegmund conditioning step `theorem1_on_init_ball`
for Theorem 1 of `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `theorem1_on_init_ball`: almost-sure convergence of $F(\bar{\theta}_t)$ and summability of
  $\lambda_t \|\nabla F(\bar{\theta}_t)\|^2$ and $\lambda_t \|\bar{g}_t\|^2$ on every bounded
  initialization event $\| \theta_0^i \|, \| \psi_0^i \| \le K$.

## Source correspondence

- `...tex`: Appendix Steps III–IV (`step3_E`,
  `step3_conculsion`, `lemma_2_form`).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

section Step3InitBallHelpers

private lemma measurableSet_initBall {m d : ℕ} {Ω : Type*} (m0 : MeasurableSpace Ω)
    {θ ψ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i, StronglyMeasurable[m0] (θ i)) (hψ : ∀ i, StronglyMeasurable[m0] (ψ i))
    (K : ℕ) :
    MeasurableSet[m0]
      {ω : Ω | (∀ i : Fin m, ‖θ i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ i ω‖ ≤ (K : ℝ))} := by
  let _ : MeasurableSpace Ω := m0
  have heq :
      {ω : Ω | (∀ i : Fin m, ‖θ i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ i ω‖ ≤ (K : ℝ))} =
        (⋂ i : Fin m, {ω : Ω | ‖θ i ω‖ ≤ (K : ℝ)}) ∩
          (⋂ i : Fin m, {ω : Ω | ‖ψ i ω‖ ≤ (K : ℝ)}) := by
    ext ω; simp
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le (hθ i).measurable.norm measurable_const)
    |>.inter
      (MeasurableSet.iInter fun i ↦ measurableSet_le (hψ i).measurable.norm measurable_const)

private lemma measurable_pi_of_stronglyMeasurable {m d : ℕ} {Ω : Type*} (m0 : MeasurableSpace Ω)
    {θ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (hθ : ∀ i, StronglyMeasurable[m0] (θ i)) :
    Measurable[m0] (fun ω i ↦ θ i ω) := by
  let _ : MeasurableSpace Ω := m0
  exact Measurable.of_eval fun i ↦ (hθ i).measurable

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrable_sub_min_objective {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R C : Matrix (Fin m) (Fin m) ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L : ℝ}
    (hm_pos : 0 < m)
    (hAssump1 : HasOptimalAndBoundedLevelSets F θStar)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hRC : HasSpanningTreeWeights R C)
    {θ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ i : Fin m, Measurable (θ i))
    (hθ_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ i ω‖ ^ 2) μ) :
    let u := leftPerronVec R C hRC
    Integrable (fun ω ↦ F (agentAvgTheta u (fun i ↦ θ i ω)) - F θStar) μ := by
  intro u
  obtain ⟨_, hL, hgradF_at, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hasBoundedVarianceLipschitzGrad_iff.mp hAssump2
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun z ↦
    (hgradF_at z).differentiableAt.continuousAt
  let barθ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ agentAvgTheta u (fun i ↦ θ i ω)
  have hbarθ_meas : Measurable barθ := by
    have hcont : Continuous (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦ agentAvgTheta u y) := by
      simp only [agentAvgTheta_apply]; fun_prop
    exact hcont.measurable.comp (Measurable.of_eval hθ_meas)
  have hdom_int : Integrable (fun ω ↦ (L / 2) * ‖barθ ω - θStar‖ ^ 2) μ := by
    have hsq : ∀ ω, ‖barθ ω - θStar‖ ^ 2 ≤ 2 * ‖barθ ω‖ ^ 2 + 2 * ‖θStar‖ ^ 2 := fun ω ↦ by
      have htri : ‖barθ ω - θStar‖ ≤ ‖barθ ω‖ + ‖θStar‖ := norm_sub_le _ _
      have hsq1 : ‖barθ ω - θStar‖ ^ 2 ≤ (‖barθ ω‖ + ‖θStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖barθ ω‖ - ‖θStar‖)]
    have hbar_sq : Integrable (fun ω ↦ ‖barθ ω‖ ^ 2) μ := by
      have hdom2 : Integrable (fun ω ↦
          (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * ∑ i : Fin m, (u i) ^ 2 * ‖θ i ω‖ ^ 2)) μ :=
        ((integrable_finset_sum_real Finset.univ fun i _ ↦
          (hθ_int i).const_mul _).const_mul _).const_mul _
      refine hdom2.mono' (hbarθ_meas.norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [barθ]
      rw [agentAvgTheta_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1 : ‖∑ i : Fin m, u i • θ i ω‖ ≤ ∑ i : Fin m, 1 * (|u i| * ‖θ i ω‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, one_mul]
      calc ‖∑ i : Fin m, u i • θ i ω‖ ^ 2
          ≤ (∑ i : Fin m, 1 * (|u i| * ‖θ i ω‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ _i : Fin m, (1 : ℝ) ^ 2) * ∑ i : Fin m, (|u i| * ‖θ i ω‖) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (m : ℝ) * ∑ i : Fin m, u i ^ 2 * ‖θ i ω‖ ^ 2 := by
            simp [mul_pow, sq_abs]
    refine (((hbar_sq.const_mul 2).add (integrable_const (2 * ‖θStar‖ ^ 2))).const_mul
      (L / 2)).mono' (((hbarθ_meas.sub measurable_const).norm.pow_const 2 |>.const_mul (L / 2)
        |>.aestronglyMeasurable)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hsq ω) (by positivity)
  refine hdom_int.mono' ((hF_cont.measurable.comp hbarθ_meas).sub
    measurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hb := sub_min_objective_le_norm_sq hm_pos hAssump1 hAssump2 (barθ ω)
  rw [Real.norm_of_nonneg hb.1]; exact hb.2

private lemma abs_inner_errVec_le {d : ℕ} {cz delta2C psiE : ℝ}
    {g errVec : EuclideanSpace ℝ (Fin d)} (hcz : 0 < cz)
    (herr_sq : ‖errVec‖ ^ 2 ≤ cz ^ 2 * delta2C ^ 2 * psiE) :
    |⟪g, errVec⟫_ℝ| ≤ (cz / 2) * ‖g‖ ^ 2 + (cz / 2 * delta2C ^ 2) * psiE := by
  have h1 := abs_real_inner_le_norm g errVec
  have h2 := real_inner_le_half_sq_of_pos (a := ‖g‖) (b := ‖errVec‖) hcz
  have hdiv_eq : (1 / (2 * cz)) * (cz ^ 2 * delta2C ^ 2 * psiE) =
      (cz / 2 * delta2C ^ 2) * psiE := by field_simp [hcz.ne']
  calc |⟪g, errVec⟫_ℝ| ≤ ‖g‖ * ‖errVec‖ := h1
    _ ≤ (cz / 2) * ‖g‖ ^ 2 + (1 / (2 * cz)) * ‖errVec‖ ^ 2 := h2
    _ ≤ (cz / 2) * ‖g‖ ^ 2 + (1 / (2 * cz)) * (cz ^ 2 * delta2C ^ 2 * psiE) := by gcongr
    _ = (cz / 2) * ‖g‖ ^ 2 + (cz / 2 * delta2C ^ 2) * psiE := by rw [hdiv_eq]

private lemma step3_row0_pointwise_bound
    {d : ℕ} {F_s F_t F_star L m_r delta2R delta2C lam sErr cz c_θ c_ψ_base
      thetaE psiE psiE_next err : ℝ}
    {gradFt gbar barθt barθs barζ barξ errVec1 errVec0 : EuclideanSpace ℝ (Fin d)}
    (hdesc : F_s ≤ F_t + ⟪gradFt, barθs - barθt⟫_ℝ + (L / 2) * ‖barθs - barθt‖ ^ 2)
    (hdecomp : barθs - barθt =
      barζ - (1 + sErr) • barξ - ((1 + sErr) * lam) • gbar - errVec1 + errVec0)
    (hinner1_le : -⟪gradFt, errVec1⟫_ℝ ≤
      (cz / 2) * ‖gradFt‖ ^ 2 + (cz / 2 * delta2C ^ 2) * psiE_next)
    (hinner0_le : ⟪gradFt, errVec0⟫_ℝ ≤
      (cz / 2) * ‖gradFt‖ ^ 2 + (cz / 2 * delta2C ^ 2) * psiE)
    (herr1_sq : ‖errVec1‖ ^ 2 ≤ cz ^ 2 * delta2C ^ 2 * psiE_next)
    (herr0_sq : ‖errVec0‖ ^ 2 ≤ cz ^ 2 * delta2C ^ 2 * psiE)
    (hgrad_err : ‖gradFt - gbar‖ ^ 2 ≤ (2 * L ^ 2 * delta2R ^ 2 / m_r) * thetaE + err)
    (hL : 0 ≤ L) (hlam : 0 ≤ lam) (hm_pos : 0 < m_r)
    (h1pi_ge : 1 / 2 ≤ 1 + sErr) (h1pi_le : 1 + sErr ≤ 3 / 2)
    (hstep_kill : 5 * L * (3 / 2) * lam ≤ 1) (hcz_lam : cz ≤ lam / 8)
    (hthetaE : 0 ≤ thetaE) (herr : 0 ≤ err)
    (hcθ_eq : c_θ = (3 / 2 : ℝ) * L ^ 2 * delta2R ^ 2 / m_r)
    (hcψ_eq : c_ψ_base = (cz / 2 + (5 * L / 2) * cz ^ 2) * delta2C ^ 2) :
    F_s - F_star ≤
      (F_t - F_star) + c_θ * lam * thetaE + c_ψ_base * psiE - (lam / 8) * ‖gradFt‖ ^ 2 +
        ⟪gradFt, barζ⟫_ℝ - (1 + sErr) * ⟪gradFt, barξ⟫_ℝ + c_ψ_base * psiE_next +
        ((3 / 4 : ℝ) * lam * err + (5 * L / 2) * ‖barζ‖ ^ 2 +
          (5 * L / 2) * (9 / 4 : ℝ) * ‖barξ‖ ^ 2) := by
  have h1pi_nn : 0 ≤ 1 + sErr := by linarith
  have hpiuv_abs : (1 + sErr) ^ 2 ≤ 9 / 4 := by nlinarith
  let c_g : ℝ := (1 + sErr) * lam / 2
  have hinner_id : -((1 + sErr) * lam) * ⟪gradFt, gbar⟫_ℝ =
      c_g * ‖gradFt - gbar‖ ^ 2 - c_g * ‖gradFt‖ ^ 2 - c_g * ‖gbar‖ ^ 2 := by
    dsimp [c_g]; rw [norm_sub_sq_real]; ring
  have hnorm5 : (L / 2) * ‖barθs - barθt‖ ^ 2 ≤
      (5 * L / 2) * ‖barζ‖ ^ 2 + (5 * L / 2) * (9 / 4 : ℝ) * ‖barξ‖ ^ 2 +
        (5 * L / 2) * ((1 + sErr) * lam) ^ 2 * ‖gbar‖ ^ 2 +
        (5 * L / 2) * cz ^ 2 * delta2C ^ 2 * psiE_next +
        (5 * L / 2) * cz ^ 2 * delta2C ^ 2 * psiE := by
    rw [hdecomp]
    have hn5 := norm_add5_sq_le barζ (-(1 + sErr) • barξ) (-((1 + sErr) * lam) • gbar)
      (-errVec1) errVec0
    have heq_sub : barζ - (1 + sErr) • barξ - ((1 + sErr) * lam) • gbar - errVec1 + errVec0 =
        barζ + (-(1 + sErr) • barξ) + (-((1 + sErr) * lam) • gbar) + (-errVec1) + errVec0 := by
      simp only [sub_eq_add_neg, neg_smul]
    rw [heq_sub]
    have hb_xi : ‖-(1 + sErr) • barξ‖ ^ 2 ≤ (9 / 4 : ℝ) * ‖barξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h1pi_nn, mul_pow]
      exact mul_le_mul_of_nonneg_right hpiuv_abs (sq_nonneg _)
    have hb_g : ‖-((1 + sErr) * lam) • gbar‖ ^ 2 = ((1 + sErr) * lam) ^ 2 * ‖gbar‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg h1pi_nn hlam), mul_pow]
    have hb_p1 : ‖-errVec1‖ ^ 2 ≤ cz ^ 2 * delta2C ^ 2 * psiE_next := by
      rw [norm_neg]; exact herr1_sq
    have hsum_le :
        ‖barζ‖ ^ 2 + ‖-(1 + sErr) • barξ‖ ^ 2 + ‖-((1 + sErr) * lam) • gbar‖ ^ 2 +
            ‖-errVec1‖ ^ 2 + ‖errVec0‖ ^ 2 ≤
          ‖barζ‖ ^ 2 + (9 / 4 : ℝ) * ‖barξ‖ ^ 2 + ((1 + sErr) * lam) ^ 2 * ‖gbar‖ ^ 2 +
            cz ^ 2 * delta2C ^ 2 * psiE_next + cz ^ 2 * delta2C ^ 2 * psiE := by
      linarith only [hb_xi, hb_g, hb_p1, herr0_sq]
    calc (L / 2) * ‖barζ + (-(1 + sErr) • barξ) + (-((1 + sErr) * lam) • gbar) +
            (-errVec1) + errVec0‖ ^ 2
        ≤ (L / 2) * (5 * (‖barζ‖ ^ 2 + ‖-(1 + sErr) • barξ‖ ^ 2 +
            ‖-((1 + sErr) * lam) • gbar‖ ^ 2 + ‖-errVec1‖ ^ 2 + ‖errVec0‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hn5 (div_nonneg hL zero_le_two)
      _ ≤ (L / 2) * (5 * (‖barζ‖ ^ 2 + (9 / 4 : ℝ) * ‖barξ‖ ^ 2 +
            ((1 + sErr) * lam) ^ 2 * ‖gbar‖ ^ 2 + cz ^ 2 * delta2C ^ 2 * psiE_next +
            cz ^ 2 * delta2C ^ 2 * psiE)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            (div_nonneg hL zero_le_two)
      _ = _ := by ring
  have hgbar_kill : (5 * L / 2) * ((1 + sErr) * lam) ^ 2 * ‖gbar‖ ^ 2 - c_g * ‖gbar‖ ^ 2 ≤ 0 := by
    have hprod : 5 * L * (1 + sErr) * lam ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1pi_le (by positivity)) hlam).trans
        hstep_kill
    have hmul := mul_le_mul_of_nonneg_right hprod (mul_nonneg h1pi_nn hlam)
    have heq : (5 * L / 2) * ((1 + sErr) * lam) ^ 2 =
        (5 * L * (1 + sErr) * lam * ((1 + sErr) * lam)) / 2 := by ring
    have hcoef : (5 * L / 2) * ((1 + sErr) * lam) ^ 2 ≤ c_g := by
      dsimp [c_g]; linarith only [hmul, heq]
    have hfac : (5 * L / 2) * ((1 + sErr) * lam) ^ 2 * ‖gbar‖ ^ 2 - c_g * ‖gbar‖ ^ 2 =
        ((5 * L / 2) * ((1 + sErr) * lam) ^ 2 - c_g) * ‖gbar‖ ^ 2 := by ring
    rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoef) (sq_nonneg _)
  have hgrad_coeff1 : c_g ≤ (3 / 4 : ℝ) * lam := by
    dsimp [c_g]; linarith only [mul_le_mul_of_nonneg_right h1pi_le hlam]
  have hgrad_coeff2 : cz - c_g ≤ -(lam / 8) := by
    have hcg_ge : (1 / 4 : ℝ) * lam ≤ c_g := by
      dsimp [c_g]; linarith only [mul_le_mul_of_nonneg_right h1pi_ge hlam]
    linarith only [hcz_lam, hcg_ge]
  have hgrad_err_mul : c_g * ‖gradFt - gbar‖ ^ 2 ≤
      (c_θ * lam) * thetaE + (3 / 4 : ℝ) * lam * err := by
    have hcg_nn : 0 ≤ c_g := by dsimp [c_g]; positivity
    have hrhs_nn : 0 ≤ (2 * L ^ 2 * delta2R ^ 2 / m_r) * thetaE + err :=
      add_nonneg (mul_nonneg (div_nonneg (by positivity) hm_pos.le) hthetaE) herr
    calc c_g * ‖gradFt - gbar‖ ^ 2
        ≤ c_g * ((2 * L ^ 2 * delta2R ^ 2 / m_r) * thetaE + err) :=
          mul_le_mul_of_nonneg_left hgrad_err hcg_nn
      _ ≤ ((3 / 4 : ℝ) * lam) * ((2 * L ^ 2 * delta2R ^ 2 / m_r) * thetaE + err) :=
          mul_le_mul_of_nonneg_right hgrad_coeff1 hrhs_nn
      _ = (c_θ * lam) * thetaE + (3 / 4 : ℝ) * lam * err := by rw [hcθ_eq]; ring
  have hlin_inner : ⟪gradFt, barθs - barθt⟫_ℝ =
      ⟪gradFt, barζ⟫_ℝ - (1 + sErr) * ⟪gradFt, barξ⟫_ℝ -
        ((1 + sErr) * lam) * ⟪gradFt, gbar⟫_ℝ -
        ⟪gradFt, errVec1⟫_ℝ + ⟪gradFt, errVec0⟫_ℝ := by
    rw [hdecomp, inner_add_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right]
  have hgradF_combine : (cz / 2) * ‖gradFt‖ ^ 2 + (cz / 2) * ‖gradFt‖ ^ 2 -
      c_g * ‖gradFt‖ ^ 2 ≤ -(lam / 8) * ‖gradFt‖ ^ 2 := by
    calc (cz / 2) * ‖gradFt‖ ^ 2 + (cz / 2) * ‖gradFt‖ ^ 2 - c_g * ‖gradFt‖ ^ 2
        = (cz - c_g) * ‖gradFt‖ ^ 2 := by ring
      _ ≤ -(lam / 8) * ‖gradFt‖ ^ 2 := mul_le_mul_of_nonneg_right hgrad_coeff2 (sq_nonneg _)
  have hpsi1_combine : (cz / 2 * delta2C ^ 2) * psiE_next +
      (5 * L / 2) * cz ^ 2 * delta2C ^ 2 * psiE_next = c_ψ_base * psiE_next := by
    rw [hcψ_eq]; ring
  have hpsi0_combine : (cz / 2 * delta2C ^ 2) * psiE +
      (5 * L / 2) * cz ^ 2 * delta2C ^ 2 * psiE = c_ψ_base * psiE := by
    rw [hcψ_eq]; ring
  linarith only [hdesc, hlin_inner, hinner_id, hinner1_le, hinner0_le, hnorm5, hgbar_kill,
    hgrad_err_mul, hgradF_combine, hpsi1_combine, hpsi0_combine]

private def row0CTheta {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (L : ℝ) : ℝ :=
  (3 / 2 : ℝ) * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)

private def row0CPsiBase {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (L C_z P_z : ℝ) (t : ℕ) : ℝ :=
  (C_z * P_z ^ t / 2 + (5 * L / 2) * (C_z * P_z ^ t) ^ 2) * delta2C R C hRC ^ 2

private def row0CPsiStep {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (L C_z P_z : ℝ) (t : ℕ) : ℝ :=
  row0CPsiBase R C hRC L C_z P_z t * (2 - rhoC R C hRC)

private def row0CZeta {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (j : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, (leftPerronVec R C hRC i * R i j) / (m : ℝ)

private def row0CXi {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, C i j / (m : ℝ)

private def row0BDet {m : ℕ} (d : ℕ) (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (L lam0 nu : ℝ) (d0 sigma : Fin m → ℝ)
    (C_z P_z K1_lam K1_d : ℝ) (t : ℕ) : ℝ :=
  let c_ψ := row0CPsiBase R C hRC L C_z P_z t
  let p₁ := K1_lam * algoStepSize lam0 nu t ^ 2 +
    K1_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2
  let cζ_var := ∑ j : Fin m, row0CZeta R C hRC j ^ 2 *
    ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
  let cξ_var := ∑ j : Fin m, row0CXi C j ^ 2 *
    ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
  c_ψ * p₁ + (5 * L / 2) * cζ_var + (5 * L / 2) * (9 / 4 : ℝ) * cξ_var

private lemma row0CTheta_nonneg {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (L : ℝ) :
    0 ≤ row0CTheta R C hRC L := by
  dsimp [row0CTheta]; positivity

private lemma row0CPsiBase_nonneg {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) {L C_z P_z : ℝ} (hL : 0 ≤ L) (hCz : 0 ≤ C_z)
    (hPz : 0 ≤ P_z) (t : ℕ) :
    0 ≤ row0CPsiBase R C hRC L C_z P_z t := by
  dsimp [row0CPsiBase]; positivity

private lemma row0CPsiStep_nonneg {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) {L C_z P_z : ℝ} (hL : 0 ≤ L) (hCz : 0 ≤ C_z)
    (hPz : 0 ≤ P_z) (t : ℕ) :
    0 ≤ row0CPsiStep R C hRC L C_z P_z t :=
  mul_nonneg (row0CPsiBase_nonneg R C hRC hL hCz hPz t) (by linarith [(rhoC_mem_Ioo hRC).2])

private lemma algoStepSize_mul_gbar_sq_le {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l lam0 nu C_K : ℝ}
    (hm_pos : 0 < m)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hRC : HasSpanningTreeWeights R C)
    (hlam0 : 0 < lam0) (hnu0 : 0 ≤ nu)
    (θ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (hball : ∀ t (i : Fin m), ‖θ t i ω‖ ≤ C_K * ((t : ℝ) + 1) ^ 2) (t : ℕ) :
    let u := leftPerronVec R C hRC
    let barθ := agentAvgTheta u (fun j ↦ θ t j ω)
    let gbar := ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m,
      onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω)
    let errMaj := (2 / (m : ℝ)) * ∑ i : Fin m,
      ballGradErrorMajorant gradf gradL X i t (C_K * ((t : ℝ) + 1) ^ 2) ω
    algoStepSize lam0 nu t * ‖gbar‖ ^ 2 ≤
      2 * (algoStepSize lam0 nu t * ‖gradF barθ‖ ^ 2) +
        (4 * L ^ 2 * delta2R R C hRC ^ 2 * lam0 / (m : ℝ)) *
          thetaLyapError R C hRC u (fun j ↦ θ t j ω) +
        2 * (algoStepSize lam0 nu t * errMaj) := by
  intro u barθ gbar errMaj
  have hlam_nn : 0 ≤ algoStepSize lam0 nu t := by
    rw [algoStepSize_apply]; exact div_nonneg hlam0.le (by positivity)
  have hlam_le : algoStepSize lam0 nu t ≤ lam0 := by
    rw [algoStepSize_apply]
    exact div_le_self hlam0.le (Real.one_le_rpow (by linarith) hnu0)
  have h2sq : ‖gbar‖ ^ 2 ≤ 2 * ‖gradF barθ‖ ^ 2 + 2 * ‖gradF barθ - gbar‖ ^ 2 := by
    have htri : ‖gbar‖ ≤ ‖gradF barθ‖ + ‖gradF barθ - gbar‖ := by
      calc ‖gbar‖ = ‖gradF barθ - (gradF barθ - gbar)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖gradF barθ‖ + ‖gradF barθ - gbar‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖gradF barθ‖ - ‖gradF barθ - gbar‖)]
  have hge : ‖gradF barθ - gbar‖ ^ 2 ≤
      (2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) *
        thetaLyapError R C hRC u (fun j ↦ θ t j ω) + errMaj := by
    simpa [errMaj, gbar, barθ] using step3_pathwise_grad_error_bound hm_pos hAssump2 hAssump3 hRC
      (fun j ↦ θ t j ω) (fun j k ↦ X j k ω) t u (C_K * ((t : ℝ) + 1) ^ 2) (hball t) ω
      (fun _ _ ↦ rfl)
  have hL_nn : 0 ≤ L := (hasBoundedVarianceLipschitzGrad_iff.mp hAssump2).2.1.le
  have hth_lam : algoStepSize lam0 nu t *
      ((2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) *
        thetaLyapError R C hRC u (fun j ↦ θ t j ω)) ≤
      (2 * L ^ 2 * delta2R R C hRC ^ 2 * lam0 / (m : ℝ)) *
        thetaLyapError R C hRC u (fun j ↦ θ t j ω) := by
    have h1 : algoStepSize lam0 nu t *
        ((2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) *
          thetaLyapError R C hRC u (fun j ↦ θ t j ω)) ≤
        lam0 * ((2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) *
          thetaLyapError R C hRC u (fun j ↦ θ t j ω)) :=
      mul_le_mul_of_nonneg_right hlam_le
        (mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg m))
          (thetaLyapError_nonneg R C hRC u (fun j ↦ θ t j ω)))
    exact h1.trans_eq (by ring)
  have h3 : algoStepSize lam0 nu t * ‖gbar‖ ^ 2 ≤
      algoStepSize lam0 nu t * (2 * ‖gradF barθ‖ ^ 2 +
        2 * ((2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) *
          thetaLyapError R C hRC u (fun j ↦ θ t j ω) + errMaj)) :=
    mul_le_mul_of_nonneg_left
      (h2sq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hge two_pos.le))) hlam_nn
  calc algoStepSize lam0 nu t * ‖gbar‖ ^ 2
      ≤ 2 * (algoStepSize lam0 nu t * ‖gradF barθ‖ ^ 2) +
          2 * (algoStepSize lam0 nu t * ((2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) *
            thetaLyapError R C hRC u (fun j ↦ θ t j ω))) +
          2 * (algoStepSize lam0 nu t * errMaj) := by
        linarith only [h3]
    _ ≤ 2 * (algoStepSize lam0 nu t * ‖gradF barθ‖ ^ 2) +
          2 * ((2 * L ^ 2 * delta2R R C hRC ^ 2 * lam0 / (m : ℝ)) *
            thetaLyapError R C hRC u (fun j ↦ θ t j ω)) +
          2 * (algoStepSize lam0 nu t * errMaj) := by
        linarith only [hth_lam]
    _ = 2 * (algoStepSize lam0 nu t * ‖gradF barθ‖ ^ 2) +
          (4 * L ^ 2 * delta2R R C hRC ^ 2 * lam0 / (m : ℝ)) *
            thetaLyapError R C hRC u (fun j ↦ θ t j ω) +
          2 * (algoStepSize lam0 nu t * errMaj) := by ring

private lemma step3_init_ball_row0 {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hAssump1 : HasOptimalAndBoundedLevelSets F θStar)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hθ_int : ∀ (t : ℕ) (i : Fin m), Integrable (fun ω ↦ ‖θ t i ω‖ ^ 2) μ)
    (hψ_int : ∀ (t : ℕ) (i : Fin m), Integrable (fun ω ↦ ‖ψ t i ω‖ ^ 2) μ)
    (K t : ℕ) {K1_lam K1_d : ℝ} (hK1_lam : 0 ≤ K1_lam) (hK1_d : 0 ≤ K1_d)
    (hstep1 : μ[fun ω ↦ psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω) | ℱ t] ≤ᵐ[μ] fun ω ↦
      ((1 - rhoC R C hRC) * psiLyapError R C hRC (fun j ↦ ψ t j ω)) +
        K1_lam * algoStepSize lam0 nu t ^ 2 +
        K1_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2)
    {C_z P_z : ℝ} (hCz_pos : 0 < C_z) (hPz_mem : P_z ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff_z : ∀ (i : Fin m) (s : ℕ),
      |((m : ℝ) * eigenvectorTracker R s i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤ C_z * P_z ^ s)
    {C_K : ℝ} (hCK_nn : 0 ≤ C_K)
    (hae_ball : ∀ᵐ ω ∂μ,
      ((∀ i : Fin m, ‖θ 0 i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ 0 i ω‖ ≤ (K : ℝ))) →
      ∀ s (i : Fin m), ‖θ s i ω‖ ≤ C_K * ((s : ℝ) + 1) ^ 2)
    (ht_spec :
      (m : ℝ) * C_z * P_z ^ t ≤ 1 / 2 ∧
      5 * L * (3 / 2) * algoStepSize lam0 nu t ≤ 1 ∧
      C_z * P_z ^ t ≤ algoStepSize lam0 nu t / 8) :
    let u := leftPerronVec R C hRC
    let barθ := fun s ω ↦ agentAvgTheta u (fun j ↦ θ s j ω)
    let E_K : Set Ω :=
      {ω : Ω | (∀ i : Fin m, ‖θ 0 i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ 0 i ω‖ ≤ (K : ℝ))}
    let indK : Ω → ℝ := E_K.indicator (1 : Ω → ℝ)
    let errMaj : Ω → ℝ := fun ω ↦
      (2 / (m : ℝ)) * ∑ i : Fin m,
        ballGradErrorMajorant gradf gradL X i t (C_K * ((t : ℝ) + 1) ^ 2) ω
    μ[fun ω ↦ indK ω * (F (barθ (t + 1) ω) - F θStar) | ℱ t] ≤ᵐ[μ] fun ω ↦
      indK ω * (F (barθ t ω) - F θStar) +
        row0CTheta R C hRC L * algoStepSize lam0 nu t *
          (indK ω * thetaLyapError R C hRC u (fun j ↦ θ t j ω)) +
        row0CPsiStep R C hRC L C_z P_z t *
          (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) +
        (row0BDet d R C hRC L lam0 nu d0 sigma C_z P_z K1_lam K1_d t +
          (3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj | ℱ t] ω) -
        (algoStepSize lam0 nu t / 8) * (indK ω * ‖gradF (barθ t ω)‖ ^ 2) := by
  intro u barθ E_K indK errMaj
  have hm_pos : 0 < m := hRC.pos_card
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  obtain ⟨hlam0, hnu1, hnu2, hd0, _, _, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨_, hL, hgradF_at, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hasBoundedVarianceLipschitzGrad_iff.mp hAssump2
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hAssump3
  let v := rightPerronVec R C hRC
  let barψ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ agentAvgPsi (fun i ↦ ψ s i ω)
  let RK : ℝ := C_K * ((t : ℝ) + 1) ^ 2
  have hRK_nn : 0 ≤ RK := mul_nonneg hCK_nn (by positivity)
  have herrMaj_int : Integrable errMaj μ :=
    (integrable_finset_sum_real Finset.univ fun i _ ↦
      integrable_ballGradErrorMajorant hAssump2 hAssump3 i t hRK_nn).const_mul _
  have herrMaj_nn : ∀ ω, 0 ≤ errMaj ω := fun ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      (ballGradErrorMajorant_le hAssump2 hAssump3 i t hRK_nn ω).1)
  have hE_meas0 : MeasurableSet[ℱ 0] E_K :=
    measurableSet_initBall (ℱ 0) (hp.1 0) (hp.2.1 0) K
  have hE_meas : MeasurableSet[ℱ t] E_K := ℱ.mono (Nat.zero_le t) E_K hE_meas0
  have hindK_meas : StronglyMeasurable[ℱ t] indK :=
    stronglyMeasurable_const.indicator hE_meas
  have hindK_measΩ : Measurable indK :=
    (stronglyMeasurable_const.indicator hE_meas0).measurable.mono (ℱ.le 0) le_rfl
  have hindK_range : ∀ ω, 0 ≤ indK ω ∧ indK ω ≤ 1 := fun ω ↦ by
    dsimp [indK]; by_cases h : ω ∈ E_K <;> simp [h]
  have hθ_meas : ∀ s i, Measurable (θ s i) :=
    fun s i ↦ (hp.1 s i).measurable.mono (ℱ.le s) le_rfl
  have hψ_meas : ∀ s i, Measurable (ψ s i) :=
    fun s i ↦ (hp.2.1 s i).measurable.mono (ℱ.le s) le_rfl
  have hbarθ_adp : StronglyMeasurable[ℱ t] (barθ t) := by
    let _ : MeasurableSpace Ω := ℱ t
    have hcont : Continuous (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦ agentAvgTheta u y) := by
      simp only [agentAvgTheta_apply]; fun_prop
    exact hcont.comp_stronglyMeasurable
      (measurable_pi_of_stronglyMeasurable (ℱ t) (hp.1 t)).stronglyMeasurable
  have hbarθ_meas : Measurable (barθ t) := (hbarθ_adp).measurable.mono (ℱ.le t) le_rfl
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun z ↦
    (hgradF_at z).differentiableAt.continuousAt
  have hgradF_cont : Continuous gradF := Metric.continuous_iff.mpr fun z ε hε ↦
    ⟨ε / L, div_pos hε hL, fun z' hz' ↦ by
      rw [dist_eq_norm] at hz' ⊢
      exact (norm_gradF_sub_le hm_pos hAssump2 z' z).trans_lt
        ((mul_lt_mul_of_pos_left hz' hL).trans_eq (mul_div_cancel₀ ε hL.ne'))⟩
  have hF_int : ∀ s, Integrable (fun ω ↦ F (barθ s ω) - F θStar) μ := fun s ↦
    integrable_sub_min_objective hm_pos hAssump1 hAssump2 hRC (hθ_meas s) (hθ_int s)
  have hv0_int : Integrable (fun ω ↦ indK ω * (F (barθ (t + 1) ω) - F θStar)) μ :=
    (hF_int (t + 1)).bdd_mul hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2)
  have hv0t_int : Integrable (fun ω ↦ indK ω * (F (barθ t ω) - F θStar)) μ :=
    (hF_int t).bdd_mul hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2)
  have hv1t_int : Integrable (fun ω ↦ indK ω * thetaLyapError R C hRC u (fun j ↦ θ t j ω)) μ :=
    (integrable_thetaLyapError hRC u (hθ_meas t) (hθ_int t)).bdd_mul
      hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2)
  have hv2t_int : Integrable (fun ω ↦ indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) μ :=
    (integrable_psiLyapError hRC (hψ_meas t) (hψ_int t)).bdd_mul
      hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2)
  have hv0t_adp : StronglyMeasurable[ℱ t] (fun ω ↦ indK ω * (F (barθ t ω) - F θStar)) :=
    let _ : MeasurableSpace Ω := ℱ t
    hindK_meas.mul ((hF_cont.comp_stronglyMeasurable hbarθ_adp).sub stronglyMeasurable_const)
  have hv1t_adp : StronglyMeasurable[ℱ t]
      (fun ω ↦ indK ω * thetaLyapError R C hRC u (fun j ↦ θ t j ω)) :=
    let _ : MeasurableSpace Ω := ℱ t
    hindK_meas.mul
      (measurable_thetaLyapError hRC u fun j ↦ (hp.1 t j).measurable).stronglyMeasurable
  have hv2t_adp : StronglyMeasurable[ℱ t]
      (fun ω ↦ indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) :=
    let _ : MeasurableSpace Ω := ℱ t
    hindK_meas.mul
      (measurable_psiLyapError hRC fun j ↦ (hp.2.1 t j).measurable).stronglyMeasurable
  have hu0t_adp : StronglyMeasurable[ℱ t] (fun ω ↦ indK ω * ‖gradF (barθ t ω)‖ ^ 2) :=
    let _ : MeasurableSpace Ω := ℱ t
    hindK_meas.mul
      ((continuous_norm.pow 2).comp_stronglyMeasurable
        (hgradF_cont.comp_stronglyMeasurable hbarθ_adp))
  obtain ⟨hπ_half, hstep_kill, hcz_lam⟩ := ht_spec
  have hpi_le : |trackerScalarErr R C hRC t| ≤ 1 / 2 :=
    (abs_trackerScalarErr_le hRC hCz_pos.le hPz_mem.1.le hdiff_z t).trans hπ_half
  have h1pi_ge : 1 / 2 ≤ 1 + trackerScalarErr R C hRC t := by linarith [(abs_le.mp hpi_le).1]
  have h1pi_le : 1 + trackerScalarErr R C hRC t ≤ 3 / 2 := by linarith [(abs_le.mp hpi_le).2]
  have hlam_nn : 0 ≤ algoStepSize lam0 nu t := by rw [algoStepSize_apply]; positivity
  let cζ := fun j ↦ row0CZeta R C hRC j
  let cξ := fun j ↦ row0CXi C j
  let c_θ := row0CTheta R C hRC L
  let c_ψ_base := row0CPsiBase R C hRC L C_z P_z t
  let c_ψ_step := row0CPsiStep R C hRC L C_z P_z t
  have hcψ_base_nn : 0 ≤ c_ψ_base := row0CPsiBase_nonneg R C hRC hL.le hCz_pos.le hPz_mem.1.le t
  let p₁ : ℝ := K1_lam * algoStepSize lam0 nu t ^ 2 +
    K1_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2
  have hp1_nn : 0 ≤ p₁ := add_nonneg (mul_nonneg hK1_lam (sq_nonneg _))
    (mul_nonneg hK1_d (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let cζ_var_t : ℝ := ∑ j : Fin m, cζ j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
  let cξ_var_t : ℝ := ∑ j : Fin m, cξ j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
  let barζ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ((1 / (m : ℝ)) : ℝ) •
    ∑ r : Fin m, u r • ∑ j ∈ Finset.univ.erase r, R r j • (qθ t j ω - θ t j ω)
  let barξ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ((1 / (m : ℝ)) : ℝ) •
    ∑ r : Fin m, ∑ j ∈ Finset.univ.erase r, C r j • (qψ t j ω - ψ t j ω)
  let gbar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ((1 / (m : ℝ)) : ℝ) •
    ∑ r : Fin m, onlineLocalGrad gradL (fun a k ↦ X a k ω) r t (θ t r ω)
  have hbarζ_eq : ∀ ω, barζ ω = ∑ j : Fin m, cζ j • (qθ t j ω - θ t j ω) := by
    intro ω; dsimp [barζ, cζ, row0CZeta]; rw [Finset.smul_sum]
    have h1 : ∀ r : Fin m, ((1 / (m : ℝ)) : ℝ) • (u r •
        ∑ j ∈ Finset.univ.erase r, R r j • (qθ t j ω - θ t j ω)) =
        ∑ j : Fin m, (if j = r then (0 : ℝ) else (u r * R r j) / (m : ℝ)) •
          (qθ t j ω - θ t j ω) := fun r ↦ by
      rw [smul_smul, Finset.smul_sum]
      have heq : ∑ j : Fin m,
          (if j = r then (0 : ℝ) else (u r * R r j) / (m : ℝ)) • (qθ t j ω - θ t j ω) =
          ∑ j ∈ Finset.univ.erase r, ((u r * R r j) / (m : ℝ)) • (qθ t j ω - θ t j ω) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        simp only [ite_true, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [heq]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; congr 1; ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [ite_true, zero_add]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [u, (Finset.mem_erase.mp hr).1.symm]
  have hbarξ_eq : ∀ ω, barξ ω = ∑ j : Fin m, cξ j • (qψ t j ω - ψ t j ω) := by
    intro ω; dsimp [barξ, cξ, row0CXi]; rw [Finset.smul_sum]
    have h1 : ∀ r : Fin m, ((1 / (m : ℝ)) : ℝ) •
        ∑ j ∈ Finset.univ.erase r, C r j • (qψ t j ω - ψ t j ω) =
        ∑ j : Fin m, (if j = r then (0 : ℝ) else C r j / (m : ℝ)) •
          (qψ t j ω - ψ t j ω) := fun r ↦ by
      rw [Finset.smul_sum]
      have heq : ∑ j : Fin m,
          (if j = r then (0 : ℝ) else C r j / (m : ℝ)) • (qψ t j ω - ψ t j ω) =
          ∑ j ∈ Finset.univ.erase r, (C r j / (m : ℝ)) • (qψ t j ω - ψ t j ω) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        simp only [ite_true, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [heq]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; congr 1; ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [ite_true, zero_add]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1.symm]
  have hbarζ_meas : Measurable barζ := by
    rw [show barζ = fun ω ↦ ∑ j : Fin m, cζ j • (qθ t j ω - θ t j ω) from funext hbarζ_eq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((hp.2.2.1 t j).sub (hθ_meas t j)).const_smul (cζ j)
  have hbarξ_meas : Measurable barξ := by
    rw [show barξ = fun ω ↦ ∑ j : Fin m, cξ j • (qψ t j ω - ψ t j ω) from funext hbarξ_eq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((hp.2.2.2.1 t j).sub (hψ_meas t j)).const_smul (cξ j)
  have hbarζ_norm_ae : ∀ᵐ ω ∂μ, ‖barζ ω‖ ≤
      ∑ j : Fin m, |cζ j| * (Real.sqrt (d : ℝ) * quantStepsize (d0 j) (sigma j) t) := by
    filter_upwards [ae_quantizer_theta_coord_sub_le hProc hParams t] with ω hω
    rw [hbarζ_eq]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_le_sqrt_dim_mul_quantStepsize (hd0 j).le t (hω j)) (abs_nonneg _)
  have hbarξ_norm_ae : ∀ᵐ ω ∂μ, ‖barξ ω‖ ≤
      ∑ j : Fin m, |cξ j| * (Real.sqrt (d : ℝ) * quantStepsize (d0 j) (sigma j) t) := by
    filter_upwards [ae_quantizer_psi_coord_sub_le hProc hParams t] with ω hω
    rw [hbarξ_eq]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_le_sqrt_dim_mul_quantStepsize (hd0 j).le t (hω j)) (abs_nonneg _)
  have hbarζ_sq_int : Integrable (fun ω ↦ ‖barζ ω‖ ^ 2) μ :=
    Integrable.of_bound (hbarζ_meas.norm.pow_const 2).aestronglyMeasurable
      ((∑ j : Fin m, |cζ j| * (Real.sqrt (d : ℝ) * quantStepsize (d0 j) (sigma j) t)) ^ 2)
      (by filter_upwards [hbarζ_norm_ae] with ω hω
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hbarξ_sq_int : Integrable (fun ω ↦ ‖barξ ω‖ ^ 2) μ :=
    Integrable.of_bound (hbarξ_meas.norm.pow_const 2).aestronglyMeasurable
      ((∑ j : Fin m, |cξ j| * (Real.sqrt (d : ℝ) * quantStepsize (d0 j) (sigma j) t)) ^ 2)
      (by filter_upwards [hbarξ_norm_ae] with ω hω
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hcrossζ_int : Integrable (fun ω ↦ indK ω * ⟪gradF (barθ t ω), barζ ω⟫_ℝ) μ := by
    let Bζ := ∑ j : Fin m, |cζ j| * (Real.sqrt (d : ℝ) * quantStepsize (d0 j) (sigma j) t)
    have hBζ_nn : 0 ≤ Bζ := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by
        rw [quantStepsize_apply]; exact div_nonneg (hd0 j).le (by positivity)))
    have hmeas : Measurable (fun ω ↦ indK ω * ⟪gradF (barθ t ω), barζ ω⟫_ℝ) :=
      hindK_measΩ.mul ((continuous_fst.inner continuous_snd).measurable.comp
        ((hgradF_cont.measurable.comp hbarθ_meas).prodMk hbarζ_meas))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (d_l * Bζ) ?_
    filter_upwards [hbarζ_norm_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hindK_range ω).1]
    have h1 : |⟪gradF (barθ t ω), barζ ω⟫_ℝ| ≤ d_l * Bζ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (norm_gradF_le_dl hm_pos hAssump2 hAssump3 _) hω (norm_nonneg _) hdl.le)
    exact mul_le_of_le_one_left (mul_nonneg hdl.le hBζ_nn) (hindK_range ω).2 |>.trans'
      (mul_le_mul_of_nonneg_left h1 (hindK_range ω).1)
  have hcrossξ_int : Integrable (fun ω ↦
      -(1 + trackerScalarErr R C hRC t) * (indK ω * ⟪gradF (barθ t ω), barξ ω⟫_ℝ)) μ := by
    let Bξ := ∑ j : Fin m, |cξ j| * (Real.sqrt (d : ℝ) * quantStepsize (d0 j) (sigma j) t)
    have hBξ_nn : 0 ≤ Bξ := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by
        rw [quantStepsize_apply]; exact div_nonneg (hd0 j).le (by positivity)))
    have hmeas : Measurable (fun ω ↦ indK ω * ⟪gradF (barθ t ω), barξ ω⟫_ℝ) :=
      hindK_measΩ.mul ((continuous_fst.inner continuous_snd).measurable.comp
        ((hgradF_cont.measurable.comp hbarθ_meas).prodMk hbarξ_meas))
    refine (Integrable.of_bound hmeas.aestronglyMeasurable (d_l * Bξ) ?_).const_mul _
    filter_upwards [hbarξ_norm_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hindK_range ω).1]
    have h1 : |⟪gradF (barθ t ω), barξ ω⟫_ℝ| ≤ d_l * Bξ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (norm_gradF_le_dl hm_pos hAssump2 hAssump3 _) hω (norm_nonneg _) hdl.le)
    exact mul_le_of_le_one_left (mul_nonneg hdl.le hBξ_nn) (hindK_range ω).2 |>.trans'
      (mul_le_mul_of_nonneg_left h1 (hindK_range ω).1)
  let T_meas : Ω → ℝ := fun ω ↦
    indK ω * (F (barθ t ω) - F θStar) +
      (c_θ * algoStepSize lam0 nu t) * (indK ω * thetaLyapError R C hRC u (fun j ↦ θ t j ω)) +
      c_ψ_base * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) -
      (algoStepSize lam0 nu t / 8) * (indK ω * ‖gradF (barθ t ω)‖ ^ 2)
  let T_crossζ : Ω → ℝ := fun ω ↦ indK ω * ⟪gradF (barθ t ω), barζ ω⟫_ℝ
  let T_crossξ : Ω → ℝ := fun ω ↦
    -(1 + trackerScalarErr R C hRC t) * (indK ω * ⟪gradF (barθ t ω), barξ ω⟫_ℝ)
  let T_psinext : Ω → ℝ := fun ω ↦
    c_ψ_base * (indK ω * psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω))
  let T_noise : Ω → ℝ := fun ω ↦
    (3 / 4 : ℝ) * algoStepSize lam0 nu t * errMaj ω +
      (5 * L / 2) * ‖barζ ω‖ ^ 2 + (5 * L / 2) * (9 / 4 : ℝ) * ‖barξ ω‖ ^ 2
  have hTmeas_adp : StronglyMeasurable[ℱ t] T_meas :=
    ((hv0t_adp.add (hv1t_adp.const_mul (c_θ * algoStepSize lam0 nu t))).add
      (hv2t_adp.const_mul c_ψ_base)).sub (hu0t_adp.const_mul (algoStepSize lam0 nu t / 8))
  have hTmeas_int : Integrable T_meas μ := by
    have h4 : Integrable (fun ω ↦ (algoStepSize lam0 nu t / 8) *
        (indK ω * ‖gradF (barθ t ω)‖ ^ 2)) μ := by
      have hm0 : Measurable (fun ω ↦ (algoStepSize lam0 nu t / 8) *
          (indK ω * ‖gradF (barθ t ω)‖ ^ 2)) :=
        measurable_const.mul (hindK_measΩ.mul
          ((hgradF_cont.measurable.comp hbarθ_meas).norm.pow_const 2))
      have hlam8 : 0 ≤ algoStepSize lam0 nu t / 8 := by rw [algoStepSize_apply]; positivity
      refine Integrable.of_bound hm0.aestronglyMeasurable
        ((algoStepSize lam0 nu t / 8) * d_l ^ 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hlam8 (mul_nonneg (hindK_range ω).1 (sq_nonneg _)))]
      have hg := pow_le_pow_left₀ (norm_nonneg _) (norm_gradF_le_dl hm_pos hAssump2 hAssump3
        (barθ t ω)) 2
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (sq_nonneg _) (hindK_range ω).2).trans hg) hlam8
    exact ((hv0t_int.add (hv1t_int.const_mul (c_θ * algoStepSize lam0 nu t))).add
      (hv2t_int.const_mul c_ψ_base)).sub h4
  have hTpsinext_int : Integrable T_psinext μ :=
    ((integrable_psiLyapError hRC (hψ_meas (t + 1)) (hψ_int (t + 1))).bdd_mul
      hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2)).const_mul _
  have hTnoise_int : Integrable T_noise μ :=
    ((herrMaj_int.const_mul _).add (hbarζ_sq_int.const_mul _)).add (hbarξ_sq_int.const_mul _)
  have hpwise_ae : (fun ω ↦ indK ω * (F (barθ (t + 1) ω) - F θStar)) ≤ᵐ[μ]
      fun ω ↦ T_meas ω + T_crossζ ω + T_crossξ ω + T_psinext ω + T_noise ω := by
    filter_upwards [hae_ball] with ω hball
    by_cases hωE : ω ∈ E_K
    · have hind1 : indK ω = 1 := Set.indicator_of_mem hωE 1
      have hball_t : ∀ i : Fin m, ‖θ t i ω‖ ≤ RK := fun i ↦ hball hωE t i
      have hdesc := descent_global_sub_le hm_pos hAssump2 (barθ t ω) (barθ (t + 1) ω)
      have hdecomp := agentAvgTheta_succ_decomp hRC hPos (hp.2.2.2.2.1 ω) t
      let errVec1 : EuclideanSpace ℝ (Fin d) :=
        trackerVecErr R C hRC t (fun j ↦ ψ (t + 1) j ω - v j • barψ (t + 1) ω)
      let errVec0 : EuclideanSpace ℝ (Fin d) :=
        trackerVecErr R C hRC t (fun j ↦ ψ t j ω - v j • barψ t ω)
      change barθ (t + 1) ω - barθ t ω =
          barζ ω - (1 + trackerScalarErr R C hRC t) • barξ ω -
            ((1 + trackerScalarErr R C hRC t) * algoStepSize lam0 nu t) • gbar ω -
            errVec1 + errVec0 at hdecomp
      have hcz_pos : 0 < C_z * P_z ^ t := mul_pos hCz_pos (pow_pos hPz_mem.1 t)
      have herr1_sq : ‖errVec1‖ ^ 2 ≤
          (C_z * P_z ^ t) ^ 2 * delta2C R C hRC ^ 2 *
            psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω) := by
        have hsum1 :=
          sum_psi_sub_sq_le_delta2C_sq_mul_psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω)
        change ∑ i : Fin m, ‖ψ (t + 1) i ω - v i • barψ (t + 1) ω‖ ^ 2 ≤ _ at hsum1
        exact ((norm_trackerVecErr_sq_le hRC hCz_pos.le hPz_mem.1.le hdiff_z t _).trans
          (mul_le_mul_of_nonneg_left hsum1 (sq_nonneg _))).trans_eq (mul_assoc _ _ _).symm
      have herr0_sq : ‖errVec0‖ ^ 2 ≤
          (C_z * P_z ^ t) ^ 2 * delta2C R C hRC ^ 2 *
            psiLyapError R C hRC (fun j ↦ ψ t j ω) := by
        have hsum0 :=
          sum_psi_sub_sq_le_delta2C_sq_mul_psiLyapError R C hRC (fun j ↦ ψ t j ω)
        change ∑ i : Fin m, ‖ψ t i ω - v i • barψ t ω‖ ^ 2 ≤ _ at hsum0
        exact ((norm_trackerVecErr_sq_le hRC hCz_pos.le hPz_mem.1.le hdiff_z t _).trans
          (mul_le_mul_of_nonneg_left hsum0 (sq_nonneg _))).trans_eq (mul_assoc _ _ _).symm
      have hinner1_le := (neg_le_abs _).trans
        (abs_inner_errVec_le (g := gradF (barθ t ω)) hcz_pos herr1_sq)
      have hinner0_le := (le_abs_self _).trans
        (abs_inner_errVec_le (g := gradF (barθ t ω)) hcz_pos herr0_sq)
      have hgrad_err : ‖gradF (barθ t ω) - gbar ω‖ ^ 2 ≤
          (2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) *
            thetaLyapError R C hRC u (fun j ↦ θ t j ω) + errMaj ω := by
        simpa [errMaj, gbar, barθ, RK] using step3_pathwise_grad_error_bound hm_pos hAssump2
          hAssump3 hRC (fun j ↦ θ t j ω) (fun j k ↦ X j k ω) t u RK hball_t ω
          (fun _ _ ↦ rfl)
      have hbound := step3_row0_pointwise_bound (F_star := F θStar) hdesc hdecomp hinner1_le
        hinner0_le herr1_sq herr0_sq hgrad_err hL.le hlam_nn hm_pos_r h1pi_ge h1pi_le hstep_kill
        hcz_lam (thetaLyapError_nonneg _ _ _ _ _) (herrMaj_nn ω) rfl rfl
      dsimp [T_meas, T_crossζ, T_crossξ, T_psinext, T_noise, c_θ, row0CTheta, c_ψ_base,
        row0CPsiBase]
      simp only [hind1, one_mul]
      linarith only [hbound]
    · have hind0 : indK ω = 0 := Set.indicator_of_notMem hωE 1
      have hn_nn : 0 ≤ (3 / 4 : ℝ) * algoStepSize lam0 nu t * errMaj ω +
          (5 * L / 2) * ‖barζ ω‖ ^ 2 + (5 * L / 2) * (9 / 4 : ℝ) * ‖barξ ω‖ ^ 2 :=
        add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam_nn) (herrMaj_nn ω))
          (mul_nonneg (by positivity) (sq_nonneg _)))
          (mul_nonneg (by positivity) (sq_nonneg _))
      simpa [T_meas, T_crossζ, T_crossξ, T_psinext, T_noise, hind0] using hn_nn
  have hce_mono := condExp_mono (m := ℱ t) hv0_int
    ((((hTmeas_int.add hcrossζ_int).add hcrossξ_int).add hTpsinext_int).add hTnoise_int)
    hpwise_ae
  have hce_add1 := condExp_add
    (((hTmeas_int.add hcrossζ_int).add hcrossξ_int).add hTpsinext_int) hTnoise_int (ℱ t)
  have hce_add2 := condExp_add
    ((hTmeas_int.add hcrossζ_int).add hcrossξ_int) hTpsinext_int (ℱ t)
  have hce_add3 := condExp_add (hTmeas_int.add hcrossζ_int) hcrossξ_int (ℱ t)
  have hce_add4 := condExp_add hTmeas_int hcrossζ_int (ℱ t)
  have hce_Tmeas : μ[T_meas | ℱ t] =ᵐ[μ] T_meas :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) hTmeas_adp hTmeas_int)
  have hce_crossζ : μ[T_crossζ | ℱ t] =ᵐ[μ] 0 := by
    let gζ : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
        Fin m → EuclideanSpace ℝ (Fin d) :=
      fun a _ j ↦ cζ j • gradF (agentAvgTheta u a)
    have hgζ_meas : Measurable (fun x :
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        gζ x.1 x.2) := by
      refine Measurable.of_eval fun j ↦ ?_
      have havg_cont : Continuous (fun a : Fin m → EuclideanSpace ℝ (Fin d) ↦
          agentAvgTheta u a) := by simp only [agentAvgTheta_apply]; fun_prop
      exact ((hgradF_cont.comp havg_cont).measurable.comp measurable_fst).const_smul (cζ j)
    have hgζ_int : ∀ j : Fin m,
        Integrable (fun ω ↦ ‖gζ (fun k ↦ θ t k ω) (fun k ↦ ψ t k ω) j‖) μ := fun j ↦ by
      refine Integrable.of_bound
        (((measurable_pi_apply j).comp (hgζ_meas.comp ((Measurable.of_eval (hθ_meas t)).prodMk
          (Measurable.of_eval (hψ_meas t))))).norm.aestronglyMeasurable)
        (|cζ j| * d_l) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (norm_gradF_le_dl hm_pos hAssump2 hAssump3 _) (abs_nonneg _)
    have hinner0 := condExp_quantizer_theta_inner_eq_zero hProc hParams t gζ hgζ_meas hgζ_int
    have heq_dot : (fun ω ↦ ⟪gradF (barθ t ω), barζ ω⟫_ℝ) = fun ω ↦ ∑ j : Fin m,
        ⟪gζ (fun k ↦ θ t k ω) (fun k ↦ ψ t k ω) j, qθ t j ω - θ t j ω⟫_ℝ := by
      ext ω; rw [hbarζ_eq, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [gζ, barθ]; rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    have hbase_int : Integrable (fun ω ↦ ⟪gradF (barθ t ω), barζ ω⟫_ℝ) μ := by
      let Bζ := ∑ j : Fin m, |cζ j| * (Real.sqrt (d : ℝ) * quantStepsize (d0 j) (sigma j) t)
      refine Integrable.of_bound (((continuous_fst.inner continuous_snd).measurable.comp
        ((hgradF_cont.measurable.comp hbarθ_meas).prodMk hbarζ_meas)).aestronglyMeasurable)
        (d_l * Bζ) ?_
      filter_upwards [hbarζ_norm_ae] with ω hω
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (norm_gradF_le_dl hm_pos hAssump2 hAssump3 _) hω (norm_nonneg _) hdl.le)
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hindK_meas
      (hcrossζ_int : Integrable (indK * fun ω ↦ ⟪gradF (barθ t ω), barζ ω⟫_ℝ) μ) hbase_int
    have hT_eq : T_crossζ = indK * fun ω ↦ ∑ j : Fin m,
        ⟪gζ (fun k ↦ θ t k ω) (fun k ↦ ψ t k ω) j, qθ t j ω - θ t j ω⟫_ℝ := by
      rw [← heq_dot]; rfl
    rw [heq_dot] at hpull
    filter_upwards [hpull, hinner0] with ω hp0 hi0
    change μ[T_crossζ | ℱ t] ω = 0
    rw [hT_eq, hp0, Pi.mul_apply, hi0, Pi.zero_apply, mul_zero]
  have hce_crossξ : μ[T_crossξ | ℱ t] =ᵐ[μ] 0 := by
    let gξ : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
        Fin m → EuclideanSpace ℝ (Fin d) :=
      fun a _ j ↦ cξ j • gradF (agentAvgTheta u a)
    have hgξ_meas : Measurable (fun x :
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        gξ x.1 x.2) := by
      refine Measurable.of_eval fun j ↦ ?_
      have havg_cont : Continuous (fun a : Fin m → EuclideanSpace ℝ (Fin d) ↦
          agentAvgTheta u a) := by simp only [agentAvgTheta_apply]; fun_prop
      exact ((hgradF_cont.comp havg_cont).measurable.comp measurable_fst).const_smul (cξ j)
    have hgξ_int : ∀ j : Fin m,
        Integrable (fun ω ↦ ‖gξ (fun k ↦ θ t k ω) (fun k ↦ ψ t k ω) j‖) μ := fun j ↦ by
      refine Integrable.of_bound
        (((measurable_pi_apply j).comp (hgξ_meas.comp ((Measurable.of_eval (hθ_meas t)).prodMk
          (Measurable.of_eval (hψ_meas t))))).norm.aestronglyMeasurable)
        (|cξ j| * d_l) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (norm_gradF_le_dl hm_pos hAssump2 hAssump3 _) (abs_nonneg _)
    have hinner0 := condExp_quantizer_psi_inner_eq_zero hProc hParams t gξ hgξ_meas hgξ_int
    have heq_dot : (fun ω ↦ ⟪gradF (barθ t ω), barξ ω⟫_ℝ) = fun ω ↦ ∑ j : Fin m,
        ⟪gξ (fun k ↦ θ t k ω) (fun k ↦ ψ t k ω) j, qψ t j ω - ψ t j ω⟫_ℝ := by
      ext ω; rw [hbarξ_eq, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [gξ, barθ]; rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    have hbase_int : Integrable (fun ω ↦ ⟪gradF (barθ t ω), barξ ω⟫_ℝ) μ := by
      let Bξ := ∑ j : Fin m, |cξ j| * (Real.sqrt (d : ℝ) * quantStepsize (d0 j) (sigma j) t)
      refine Integrable.of_bound (((continuous_fst.inner continuous_snd).measurable.comp
        ((hgradF_cont.measurable.comp hbarθ_meas).prodMk hbarξ_meas)).aestronglyMeasurable)
        (d_l * Bξ) ?_
      filter_upwards [hbarξ_norm_ae] with ω hω
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (norm_gradF_le_dl hm_pos hAssump2 hAssump3 _) hω (norm_nonneg _) hdl.le)
    have hinner_prod_int : Integrable (indK * fun ω ↦ ⟪gradF (barθ t ω), barξ ω⟫_ℝ) μ :=
      hbase_int.bdd_mul hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2)
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hindK_meas
      hinner_prod_int hbase_int
    have hsmul := MeasureTheory.condExp_smul (μ := μ) (-(1 + trackerScalarErr R C hRC t))
      (indK * fun ω ↦ ⟪gradF (barθ t ω), barξ ω⟫_ℝ) (ℱ t)
    have hT_eq : T_crossξ = -(1 + trackerScalarErr R C hRC t) •
        (indK * fun ω ↦ ⟪gradF (barθ t ω), barξ ω⟫_ℝ) := rfl
    rw [heq_dot] at hpull hsmul
    filter_upwards [hsmul, hpull, hinner0] with ω hs hp0 hi0
    change μ[T_crossξ | ℱ t] ω = 0
    rw [hT_eq, heq_dot, hs, Pi.smul_apply, smul_eq_mul, hp0, Pi.mul_apply, hi0,
      Pi.zero_apply, mul_zero, mul_zero]
  have hce_psinext : μ[T_psinext | ℱ t] ≤ᵐ[μ] fun ω ↦
      c_ψ_base * ((1 - rhoC R C hRC) * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) +
        p₁) := by
    have hbase_int := integrable_psiLyapError hRC (hψ_meas (t + 1)) (hψ_int (t + 1))
    have hprod_int : Integrable (fun ω ↦
        indK ω * psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω)) μ :=
      hbase_int.bdd_mul hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2)
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hindK_meas
      hprod_int hbase_int
    have hsmul := MeasureTheory.condExp_smul (μ := μ) c_ψ_base
      (indK * fun ω ↦ psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω)) (ℱ t)
    filter_upwards [hsmul, hpull, hstep1] with ω hs hp0 hs1
    rw [show T_psinext = c_ψ_base •
      (indK * fun ω ↦ psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω)) from rfl, hs,
      Pi.smul_apply, smul_eq_mul, hp0, Pi.mul_apply]
    refine mul_le_mul_of_nonneg_left ?_ hcψ_base_nn
    have hmul := mul_le_mul_of_nonneg_left hs1 (hindK_range ω).1
    have h2 : indK ω * p₁ ≤ p₁ := mul_le_of_le_one_left hp1_nn (hindK_range ω).2
    have hexp : indK ω * ((1 - rhoC R C hRC) *
        psiLyapError R C hRC (fun j ↦ ψ t j ω) + p₁) =
        (1 - rhoC R C hRC) * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) +
          indK ω * p₁ := by ring
    linarith only [hmul, h2, hexp]
  have hce_noise : μ[T_noise | ℱ t] ≤ᵐ[μ] fun ω ↦
      (3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj | ℱ t] ω +
        (5 * L / 2) * cζ_var_t + (5 * L / 2) * (9 / 4 : ℝ) * cξ_var_t := by
    have h1_int : Integrable (((3 / 4 : ℝ) * algoStepSize lam0 nu t) • errMaj) μ :=
      herrMaj_int.smul _
    have h2_int : Integrable ((5 * L / 2 : ℝ) • fun ω ↦ ‖barζ ω‖ ^ 2) μ := hbarζ_sq_int.smul _
    have h3_int : Integrable (((5 * L / 2) * (9 / 4 : ℝ)) • fun ω ↦ ‖barξ ω‖ ^ 2) μ :=
      hbarξ_sq_int.smul _
    have ha1 := condExp_add (h1_int.add h2_int) h3_int (ℱ t)
    have ha2 := condExp_add h1_int h2_int (ℱ t)
    have hs1 := MeasureTheory.condExp_smul (μ := μ)
      ((3 / 4 : ℝ) * algoStepSize lam0 nu t) errMaj (ℱ t)
    have hs2 := MeasureTheory.condExp_smul (μ := μ) (5 * L / 2) (fun ω ↦ ‖barζ ω‖ ^ 2) (ℱ t)
    have hs3 := MeasureTheory.condExp_smul (μ := μ) ((5 * L / 2) * (9 / 4 : ℝ))
      (fun ω ↦ ‖barξ ω‖ ^ 2) (ℱ t)
    have hqζ := condExp_quantizer_theta_sum_smul_norm_sq_le hProc hParams t cζ
    have hqξ := condExp_quantizer_psi_sum_smul_norm_sq_le hProc hParams t cξ
    rw [show (fun ω ↦ ‖∑ j : Fin m, cζ j • (qθ t j ω - θ t j ω)‖ ^ 2) =
        fun ω ↦ ‖barζ ω‖ ^ 2 from funext fun ω ↦ by rw [hbarζ_eq ω]] at hqζ
    rw [show (fun ω ↦ ‖∑ j : Fin m, cξ j • (qψ t j ω - ψ t j ω)‖ ^ 2) =
        fun ω ↦ ‖barξ ω‖ ^ 2 from funext fun ω ↦ by rw [hbarξ_eq ω]] at hqξ
    filter_upwards [ha1, ha2, hs1, hs2, hs3, hqζ, hqξ] with ω h1 h2 h3 h4 h5 h6 h7
    rw [show T_noise = (((3 / 4 : ℝ) * algoStepSize lam0 nu t) • errMaj +
        (5 * L / 2 : ℝ) • fun ω ↦ ‖barζ ω‖ ^ 2) +
        ((5 * L / 2) * (9 / 4 : ℝ)) • fun ω ↦ ‖barξ ω‖ ^ 2 from rfl,
      h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]
    simp only [Pi.smul_apply, smul_eq_mul]
    have htermζ : (5 * L / 2) * μ[fun ω' ↦ ‖barζ ω'‖ ^ 2 | ℱ t] ω ≤
        (5 * L / 2) * cζ_var_t := mul_le_mul_of_nonneg_left h6 (by positivity)
    have htermξ : ((5 * L / 2) * (9 / 4 : ℝ)) * μ[fun ω' ↦ ‖barξ ω'‖ ^ 2 | ℱ t] ω ≤
        (5 * L / 2) * (9 / 4 : ℝ) * cξ_var_t :=
      (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq (by ring)
    linarith only [htermζ, htermξ]
  filter_upwards [hce_mono, hce_add1, hce_add2, hce_add3, hce_add4,
    hce_Tmeas, hce_crossζ, hce_crossξ, hce_psinext, hce_noise]
    with ω hm0 ha1 ha2 ha3 ha4 htm hcz hcxi hps hn
  simp only [Pi.zero_apply, Pi.add_apply] at hm0 ha1 ha2 ha3 ha4 hcz hcxi
  have hstep_comb : μ[fun ω' ↦ indK ω' * (F (barθ (t + 1) ω') - F θStar) | ℱ t] ω ≤
      T_meas ω +
        c_ψ_base * ((1 - rhoC R C hRC) * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) + p₁) +
        ((3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj | ℱ t] ω +
          (5 * L / 2) * cζ_var_t + (5 * L / 2) * (9 / 4 : ℝ) * cξ_var_t) := by
    have hadd : μ[(T_meas + T_crossζ + T_crossξ + T_psinext) + T_noise | ℱ t] ω =
        μ[T_meas | ℱ t] ω + μ[T_crossζ | ℱ t] ω + μ[T_crossξ | ℱ t] ω +
          μ[T_psinext | ℱ t] ω + μ[T_noise | ℱ t] ω := by
      rw [ha1, ha2, ha3, ha4]
    have h1 : μ[fun ω' ↦ indK ω' * (F (barθ (t + 1) ω') - F θStar) | ℱ t] ω ≤
        μ[T_meas | ℱ t] ω + μ[T_crossζ | ℱ t] ω + μ[T_crossξ | ℱ t] ω +
          μ[T_psinext | ℱ t] ω + μ[T_noise | ℱ t] ω :=
      hm0.trans_eq hadd
    linarith only [h1, htm, hcz, hcxi, hps, hn]
  have hcpsi_exp : c_ψ_base * ((1 - rhoC R C hRC) *
        (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) + p₁) =
      c_ψ_base * ((1 - rhoC R C hRC) * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω))) +
        c_ψ_base * p₁ := by ring
  have hcpsi_comb : c_ψ_base * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) +
      c_ψ_base * ((1 - rhoC R C hRC) * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω))) =
      c_ψ_step * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) := by
    dsimp [c_ψ_step, row0CPsiStep]; ring
  rw [hcpsi_exp] at hstep_comb
  have hb_eq : row0BDet d R C hRC L lam0 nu d0 sigma C_z P_z K1_lam K1_d t =
      c_ψ_base * p₁ + (5 * L / 2) * cζ_var_t + (5 * L / 2) * (9 / 4 : ℝ) * cξ_var_t := rfl
  dsimp only [T_meas] at hstep_comb
  rw [hb_eq]
  linarith only [hstep_comb, hcpsi_comb]

end Step3InitBallHelpers

section InitBallTheorem

/-- Conditioning Theorem 1 on the bounded initialization ball `‖θ 0 i ω‖ ≤ K, ‖ψ 0 i ω‖ ≤ K`:
almost surely on `E_K`, $F(\bar{\theta}_t)$ converges to $F(\theta^*) + c$ for some $c \ge 0$,
and both $\sum_t \lambda_t \|\nabla F(\bar{\theta}_t)\|^2 < \infty$ and
$\sum_t \lambda_t \|\bar{g}_t\|^2 < \infty$. -/
theorem theorem1_on_init_ball {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hAssump1 : HasOptimalAndBoundedLevelSets F θStar)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hθ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ)
    (K : ℕ) :
    ∀ᵐ ω ∂μ,
      ((∀ i : Fin m, ‖θ 0 i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ 0 i ω‖ ≤ (K : ℝ))) →
        (∃ c ≥ 0, Tendsto (fun t ↦
            F (agentAvgTheta (leftPerronVec R C hRC) (fun j ↦ θ t j ω))) atTop
            (𝓝 (F θStar + c))) ∧
          Summable (fun t ↦ algoStepSize lam0 nu t *
            ‖gradF (agentAvgTheta (leftPerronVec R C hRC) (fun j ↦ θ t j ω))‖ ^ 2) ∧
          Summable (fun t ↦ algoStepSize lam0 nu t *
            ‖((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m,
              onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω)‖ ^ 2) := by
  have hm_pos : 0 < m := hRC.pos_card
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  obtain ⟨hlam0, hnu1, hnu2, hd0, _, _, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨_, hL, hgradF_at, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hasBoundedVarianceLipschitzGrad_iff.mp hAssump2
  let u := leftPerronVec R C hRC
  have hθ_int := integrable_theta_norm_sq_of_init hRC hPos hProc hParams hAssump3 hθ0_int hψ0_int
  have hψ_int := integrable_psi_norm_sq_of_init hProc hParams hAssump3 hψ0_int
  obtain ⟨K1_lam, hK1_lam, K1_d, hK1_d, hstep1⟩ :=
    step1_psi_consensus_condExp hRC hProc hParams hAssump3 hψ0_int
  obtain ⟨K2_psi, hK2_psi, K2_err, hK2_err, P_z2, hPz2_mem, K2_lam, hK2_lam, K2_d, hK2_d, hstep2⟩ :=
    step2_theta_consensus_condExp hRC hPos hProc hParams hAssump3 hθ0_int hψ0_int
  obtain ⟨_, C_z, hCz_pos, P_z, hPz_mem, hdiff_z⟩ := lemma4_eigenvectorTracker_inv_bound hRC hPos
  obtain ⟨C_K, hCK_nn, hae_ball⟩ :=
    exists_norm_theta_le_on_init_ball hRC hPos hProc hParams hAssump3 K
  let RK : ℕ → ℝ := fun t ↦ C_K * ((t : ℝ) + 1) ^ 2
  have hRK_nn : ∀ t, 0 ≤ RK t := fun t ↦ mul_nonneg hCK_nn (by positivity)
  let errMaj : ℕ → Ω → ℝ := fun t ω ↦
    (2 / (m : ℝ)) * ∑ i : Fin m, ballGradErrorMajorant gradf gradL X i t (RK t) ω
  have herrMaj_int : ∀ t, Integrable (errMaj t) μ := fun t ↦
    (integrable_finset_sum_real Finset.univ fun i _ ↦
      integrable_ballGradErrorMajorant hAssump2 hAssump3 i t (hRK_nn t)).const_mul _
  have herrMaj_nn : ∀ t ω, 0 ≤ errMaj t ω := fun t ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      (ballGradErrorMajorant_le hAssump2 hAssump3 i t (hRK_nn t) ω).1)
  have herrMaj_sum_base :
      Summable (fun t ↦ algoStepSize lam0 nu t * ∫ ω, errMaj t ω ∂μ) := by
    have hsum_i : ∀ i : Fin m, Summable (fun t ↦
        algoStepSize lam0 nu t *
          ∫ ω, ballGradErrorMajorant gradf gradL X i t (RK t) ω ∂μ) := fun i ↦
      summable_algoStepSize_mul_integral_ballGradErrorMajorant hAssump2 hAssump3 i hRK_nn
        ⟨C_K, hCK_nn, 2, fun _ ↦ le_rfl⟩ lam0 hnu1
    have hsum_tot : Summable (fun t ↦ (2 / (m : ℝ)) * ∑ i : Fin m,
        algoStepSize lam0 nu t *
          ∫ ω, ballGradErrorMajorant gradf gradL X i t (RK t) ω ∂μ) :=
      (summable_sum (s := Finset.univ) fun i _ ↦ hsum_i i).mul_left (2 / (m : ℝ))
    refine hsum_tot.congr fun t ↦ ?_
    dsimp [errMaj]
    rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun i _ ↦
      integrable_ballGradErrorMajorant hAssump2 hAssump3 i t (hRK_nn t)]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have herrMaj_sum_int : Summable (fun t ↦
      (3 / 4 : ℝ) * algoStepSize lam0 nu t * ∫ ω, errMaj t ω ∂μ) :=
    (herrMaj_sum_base.mul_left (3 / 4 : ℝ)).congr fun t ↦ by ring
  let E_K : Set Ω :=
    {ω : Ω | (∀ i : Fin m, ‖θ 0 i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ 0 i ω‖ ≤ (K : ℝ))}
  have hE_meas0 : MeasurableSet[ℱ 0] E_K :=
    measurableSet_initBall (ℱ 0) (hp.1 0) (hp.2.1 0) K
  have hE_meas : ∀ t : ℕ, MeasurableSet[ℱ t] E_K :=
    fun t ↦ ℱ.mono (Nat.zero_le t) E_K hE_meas0
  have hindK_meas : ∀ t, StronglyMeasurable[ℱ t] (E_K.indicator (1 : Ω → ℝ)) :=
    fun t ↦ stronglyMeasurable_const.indicator (hE_meas t)
  let indK : Ω → ℝ := E_K.indicator (1 : Ω → ℝ)
  have hindK_measΩ : Measurable indK := (hindK_meas 0).measurable.mono (ℱ.le 0) le_rfl
  have hindK_range : ∀ ω, 0 ≤ indK ω ∧ indK ω ≤ 1 := fun ω ↦ by
    dsimp [indK]; by_cases h : ω ∈ E_K <;> simp [h]
  have hT₀ : ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (m : ℝ) * C_z * P_z ^ t ≤ 1 / 2 ∧
      5 * L * (3 / 2) * algoStepSize lam0 nu t ≤ 1 ∧
      C_z * P_z ^ t ≤ algoStepSize lam0 nu t / 8 := by
    have hlim1 : Tendsto (fun t : ℕ ↦ (m : ℝ) * C_z * P_z ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hPz_mem.1.le hPz_mem.2).const_mul
        ((m : ℝ) * C_z)
    have hlim2 : Tendsto (fun t : ℕ ↦ 5 * L * (3 / 2) * algoStepSize lam0 nu t) atTop (𝓝 0) := by
      simpa using (tendsto_algoStepSize_zero (by linarith : 0 < nu)).const_mul (5 * L * (3 / 2))
    have hlim3 : Tendsto (fun t : ℕ ↦ C_z * (((t : ℝ) + 1) ^ nu * P_z ^ t)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_pow_zero hPz_mem).const_mul C_z
    obtain ⟨N1, hN1⟩ :=
      (hlim1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    obtain ⟨N2, hN2⟩ := (hlim2.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
    obtain ⟨N3, hN3⟩ :=
      (hlim3.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < lam0 / 8))).exists_forall_of_atTop
    refine ⟨max N1 (max N2 N3), fun t ht ↦ ⟨(hN1 t ((le_max_left _ _).trans ht)).le,
      (hN2 t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)).le, ?_⟩⟩
    have h3 := (hN3 t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)).le
    have ht_pow : 0 < ((t : ℝ) + 1) ^ nu := Real.rpow_pos_of_pos (by positivity) nu
    rw [algoStepSize_apply, div_div, mul_comm _ (8 : ℝ), ← div_div]
    exact (le_div_iff₀ ht_pow).mpr (by linarith)
  obtain ⟨T₀, hT₀_spec⟩ := hT₀
  let barθ : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ agentAvgTheta u (fun i ↦ θ t i ω)
  let c_θ : ℝ := row0CTheta R C hRC L
  have hcθ_nn : 0 ≤ c_θ := row0CTheta_nonneg R C hRC L
  let π₂ : ℝ := (c_θ * lam0) / rhoR R C hRC + 1
  have hπ₂_pos : 0 < π₂ := by have := (rhoR_mem_Ioo hRC).1; dsimp [π₂]; positivity
  let π₃ : ℝ := (π₂ * K2_psi) / rhoC R C hRC + 1
  have hπ₃_pos : 0 < π₃ := by have := (rhoC_mem_Ioo hRC).1; dsimp [π₃]; positivity
  let π : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then π₂ else π₃
  have hπ_pos : ∀ i : Fin 3, 0 < π i := fun i ↦ by fin_cases i <;> simp [π, hπ₂_pos, hπ₃_pos]
  let c_ψ_step : ℕ → ℝ := row0CPsiStep R C hRC L C_z P_z
  have hcψ_step_nn : ∀ t, 0 ≤ c_ψ_step t :=
    row0CPsiStep_nonneg R C hRC hL.le hCz_pos.le hPz_mem.1.le
  let p₁ : ℕ → ℝ := fun t ↦
    K1_lam * algoStepSize lam0 nu t ^ 2 + K1_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2
  let p₂ : ℕ → ℝ := fun t ↦
    K2_lam * algoStepSize lam0 nu t ^ 2 + K2_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2
  let b_row0_det : ℕ → ℝ := row0BDet d R C hRC L lam0 nu d0 sigma C_z P_z K1_lam K1_d
  have hp1_nn : ∀ t, 0 ≤ p₁ t := fun t ↦ add_nonneg (mul_nonneg hK1_lam (sq_nonneg _))
    (mul_nonneg hK1_d (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hp2_nn : ∀ t, 0 ≤ p₂ t := fun t ↦ add_nonneg (mul_nonneg hK2_lam (sq_nonneg _))
    (mul_nonneg hK2_d (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hb0_nn : ∀ t, 0 ≤ b_row0_det t := fun t ↦ by
    dsimp [b_row0_det, row0BDet]
    exact add_nonneg (add_nonneg
      (mul_nonneg (row0CPsiBase_nonneg R C hRC hL.le hCz_pos.le hPz_mem.1.le t) (hp1_nn t))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  let vK : ℕ → Ω → (Fin 3 → ℝ) := fun t ω ↦
    ![indK ω * (F (barθ t ω) - F θStar),
      indK ω * thetaLyapError R C hRC u (fun j ↦ θ t j ω),
      indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)]
  let uK : ℕ → Ω → (Fin 1 → ℝ) := fun t ω ↦ ![indK ω * ‖gradF (barθ t ω)‖ ^ 2]
  let a : ℕ → Ω → ℝ := fun t _ ↦ max (K2_err * P_z2 ^ (2 * t)) (c_ψ_step t)
  let b : ℕ → Ω → ℝ := fun t ω ↦
    b_row0_det t + (3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj t | ℱ t] ω + p₂ t + p₁ t
  let V : ℕ → Ω → Matrix (Fin 3) (Fin 3) ℝ := fun t _ ↦ Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then c_θ * algoStepSize lam0 nu t else 0)
    else if i = 1 then (if j = 1 then 1 - rhoR R C hRC else if j = 2 then K2_psi else 0)
    else if j = 2 then 1 - rhoC R C hRC else 0
  let H : ℕ → Ω → Matrix (Fin 3) (Fin 1) ℝ := fun t _ ↦
    Matrix.of fun i _ ↦ if i = 0 then algoStepSize lam0 nu t / 8 else 0
  have hθ_meas : ∀ t i, Measurable (θ t i) :=
    fun t i ↦ (hp.1 t i).measurable.mono (ℱ.le t) le_rfl
  have hψ_meas : ∀ t i, Measurable (ψ t i) :=
    fun t i ↦ (hp.2.1 t i).measurable.mono (ℱ.le t) le_rfl
  have hbarθ_adp : ∀ t, StronglyMeasurable[ℱ t] (barθ t) := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    have hcont : Continuous (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦ agentAvgTheta u y) := by
      simp only [agentAvgTheta_apply]; fun_prop
    exact hcont.comp_stronglyMeasurable
      (measurable_pi_of_stronglyMeasurable (ℱ t) (hp.1 t)).stronglyMeasurable
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun z ↦
    (hgradF_at z).differentiableAt.continuousAt
  have hgradF_cont : Continuous gradF := Metric.continuous_iff.mpr fun z ε hε ↦
    ⟨ε / L, div_pos hε hL, fun z' hz' ↦ by
      rw [dist_eq_norm] at hz' ⊢
      exact (norm_gradF_sub_le hm_pos hAssump2 z' z).trans_lt
        ((mul_lt_mul_of_pos_left hz' hL).trans_eq (mul_div_cancel₀ ε hL.ne'))⟩
  have hF_int : ∀ t, Integrable (fun ω ↦ F (barθ t ω) - F θStar) μ := fun t ↦
    integrable_sub_min_objective hm_pos hAssump1 hAssump2 hRC (hθ_meas t) (hθ_int t)
  have hv_adp : ∀ t ≥ T₀, ∀ i, StronglyMeasurable[ℱ t] (fun ω ↦ vK t ω i) := by
    intro t _ i; let _ : MeasurableSpace Ω := ℱ t; fin_cases i
    · exact (hindK_meas t).mul
        ((hF_cont.comp_stronglyMeasurable (hbarθ_adp t)).sub stronglyMeasurable_const)
    · exact (hindK_meas t).mul
        (measurable_thetaLyapError hRC u fun j ↦ (hp.1 t j).measurable).stronglyMeasurable
    · exact (hindK_meas t).mul
        (measurable_psiLyapError hRC fun j ↦ (hp.2.1 t j).measurable).stronglyMeasurable
  have hu_adp : ∀ t ≥ T₀, ∀ j, StronglyMeasurable[ℱ t] (fun ω ↦ uK t ω j) := by
    intro t _ j; fin_cases j
    exact (hindK_meas t).mul
      ((continuous_norm.pow 2).comp_stronglyMeasurable
        (hgradF_cont.comp_stronglyMeasurable (hbarθ_adp t)))
  have hv_int : ∀ t ≥ T₀, ∀ i, Integrable (fun ω ↦ vK t ω i) μ := by
    intro t _ i; fin_cases i
    · exact ((hF_int t).bdd_mul hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2))
    · exact ((integrable_thetaLyapError hRC u (hθ_meas t) (hθ_int t)).bdd_mul
        hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2))
    · exact ((integrable_psiLyapError hRC (hψ_meas t) (hψ_int t)).bdd_mul
        hindK_measΩ.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hindK_range ω).1]; exact (hindK_range ω).2))
  have hv_nn : ∀ t ≥ T₀, ∀ i, 0 ≤ᵐ[μ] fun ω ↦ vK t ω i := by
    intro t _ i; refine ae_of_all _ fun ω ↦ ?_; fin_cases i
    · exact mul_nonneg (hindK_range ω).1
        (sub_min_objective_le_norm_sq hm_pos hAssump1 hAssump2 (barθ t ω)).1
    · exact mul_nonneg (hindK_range ω).1 (thetaLyapError_nonneg _ _ _ _ _)
    · exact mul_nonneg (hindK_range ω).1 (psiLyapError_nonneg _ _ _ _)
  have hu_nn : ∀ t ≥ T₀, ∀ j, 0 ≤ᵐ[μ] fun ω ↦ uK t ω j := by
    intro t _ j; refine ae_of_all _ fun ω ↦ ?_; fin_cases j
    exact mul_nonneg (hindK_range ω).1 (sq_nonneg _)
  have ha_nn : ∀ t ≥ T₀, 0 ≤ᵐ[μ] a t := fun t _ ↦ ae_of_all _ fun _ ↦
    le_trans (mul_nonneg hK2_err (pow_nonneg hPz2_mem.1.le _)) (le_max_left _ _)
  have hce_err_nn : ∀ t, 0 ≤ᵐ[μ] μ[errMaj t | ℱ t] :=
    fun t ↦ condExp_nonneg (ae_of_all _ (herrMaj_nn t))
  have hb_nn : ∀ t ≥ T₀, 0 ≤ᵐ[μ] b t := fun t _ ↦ by
    have hlam_nn : 0 ≤ algoStepSize lam0 nu t := by rw [algoStepSize_apply]; positivity
    filter_upwards [hce_err_nn t] with ω hω
    dsimp [b]
    exact add_nonneg (add_nonneg (add_nonneg (hb0_nn t)
      (mul_nonneg (mul_nonneg (by norm_num) hlam_nn) hω)) (hp2_nn t)) (hp1_nn t)
  have hV_le : ∀ t ≥ T₀, ∀ᵐ ω ∂μ, π ᵥ* V t ω ≤ π := fun t _ ↦ ae_of_all _ fun _ j ↦ by
    have hlam_le : algoStepSize lam0 nu t ≤ lam0 := by
      rw [algoStepSize_apply]
      exact div_le_self hlam0.le (Real.one_le_rpow (by linarith) (by linarith))
    fin_cases j
    · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      change π 0 * 1 + π 1 * 0 + π 2 * 0 ≤ π 0
      simp only [mul_one, mul_zero, add_zero, le_refl]
    · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      change π 0 * (c_θ * algoStepSize lam0 nu t) + π 1 * (1 - rhoR R C hRC) + π 2 * 0 ≤ π 1
      have hπ0 : π 0 = 1 := rfl
      have hπ1 : π 1 = π₂ := rfl
      rw [hπ0, hπ1, one_mul, mul_zero, add_zero]
      have hr_pos := (rhoR_mem_Ioo hRC).1
      have h1 : c_θ * algoStepSize lam0 nu t ≤ rhoR R C hRC * π₂ := by
        calc c_θ * algoStepSize lam0 nu t ≤ c_θ * lam0 := mul_le_mul_of_nonneg_left hlam_le hcθ_nn
          _ ≤ rhoR R C hRC * ((c_θ * lam0) / rhoR R C hRC + 1) := by
              field_simp [hr_pos.ne']; linarith [hr_pos]
      linarith [h1]
    · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      change π 0 * 0 + π 1 * K2_psi + π 2 * (1 - rhoC R C hRC) ≤ π 2
      have hπ1 : π 1 = π₂ := rfl
      have hπ2 : π 2 = π₃ := rfl
      rw [hπ1, hπ2, mul_zero, zero_add]
      have hc_pos := (rhoC_mem_Ioo hRC).1
      have h1 : π₂ * K2_psi ≤ rhoC R C hRC * π₃ := by
        dsimp [π₃]; field_simp [hc_pos.ne']; linarith [hc_pos]
      linarith [h1]
  have hH_nn : ∀ t ≥ T₀, ∀ᵐ ω ∂μ, 0 ≤ π ᵥ* H t ω := fun t _ ↦ ae_of_all _ fun _ j ↦ by
    fin_cases j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    change 0 ≤ π 0 * (algoStepSize lam0 nu t / 8) + π 1 * 0 + π 2 * 0
    have hπ0 : π 0 = 1 := rfl
    simp only [hπ0, one_mul, mul_zero, add_zero, algoStepSize_apply]
    positivity
  have ha_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ a t ω) := ae_of_all _ fun _ ↦ by
    have h1 : Summable (fun t : ℕ ↦ K2_err * P_z2 ^ (2 * t)) :=
      ((summable_geometric_of_lt_one (pow_nonneg hPz2_mem.1.le 2)
        (by nlinarith [hPz2_mem.1, hPz2_mem.2] : P_z2 ^ 2 < 1)).congr fun t ↦ by
        rw [pow_mul]).mul_left K2_err
    have h2 : Summable c_ψ_step := by
      have hPz_ge : Summable (fun t : ℕ ↦ ((C_z / 2 + (5 * L / 2) * C_z ^ 2) *
          delta2C R C hRC ^ 2 * (2 - rhoC R C hRC)) * P_z ^ t) :=
        (summable_geometric_of_lt_one hPz_mem.1.le hPz_mem.2).mul_left _
      refine Summable.of_nonneg_of_le hcψ_step_nn (fun t ↦ ?_) hPz_ge
      have hPz_le : P_z ^ t ≤ 1 := pow_le_one₀ hPz_mem.1.le hPz_mem.2.le
      dsimp [c_ψ_step, row0CPsiStep, row0CPsiBase]
      have h1_le : (C_z * P_z ^ t) ^ 2 ≤ C_z ^ 2 * P_z ^ t := by
        rw [mul_pow]
        have : P_z ^ t * P_z ^ t ≤ 1 * P_z ^ t :=
          mul_le_mul_of_nonneg_right hPz_le (pow_nonneg hPz_mem.1.le t)
        nlinarith [sq_nonneg C_z]
      have h2rc : 0 ≤ 2 - rhoC R C hRC := by linarith [(rhoC_mem_Ioo hRC).2]
      calc ((C_z * P_z ^ t / 2 + (5 * L / 2) * (C_z * P_z ^ t) ^ 2) *
              delta2C R C hRC ^ 2) * (2 - rhoC R C hRC)
          ≤ ((C_z * P_z ^ t / 2 + (5 * L / 2) * (C_z ^ 2 * P_z ^ t)) *
              delta2C R C hRC ^ 2) * (2 - rhoC R C hRC) := by gcongr
        _ = ((C_z / 2 + (5 * L / 2) * C_z ^ 2) * delta2C R C hRC ^ 2 *
              (2 - rhoC R C hRC)) * P_z ^ t := by ring
    exact Summable.of_nonneg_of_le (fun t ↦ le_trans (mul_nonneg hK2_err
      (pow_nonneg hPz2_mem.1.le _)) (le_max_left _ _))
      (fun t ↦ max_le (le_add_of_nonneg_right (hcψ_step_nn t))
        (le_add_of_nonneg_left (mul_nonneg hK2_err (pow_nonneg hPz2_mem.1.le _)))) (h1.add h2)
  have herrMaj_ae_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ algoStepSize lam0 nu t * errMaj t ω) := by
    refine ae_summable_of_nonneg_of_summable_integral
      (g := fun t ω ↦ algoStepSize lam0 nu t * errMaj t ω)
      (fun t ↦ (herrMaj_int t).const_mul _)
      (fun t ↦ ae_of_all _ fun ω ↦ by
        have hlam_nn : 0 ≤ algoStepSize lam0 nu t := by rw [algoStepSize_apply]; positivity
        exact mul_nonneg hlam_nn (herrMaj_nn t ω))
      ?_
    exact herrMaj_sum_base.congr fun t ↦
      (integral_const_mul (algoStepSize lam0 nu t) (errMaj t)).symm
  have hb_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ b t ω) := by
    have hae_maj : ∀ᵐ ω ∂μ,
        Summable (fun t ↦ (3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj t | ℱ t] ω) := by
      refine ae_summable_of_nonneg_of_summable_integral
        (g := fun t ω ↦ (3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj t | ℱ t] ω)
        (fun t ↦ integrable_condExp.const_mul _)
        (fun t ↦ by
          have hlam_nn : 0 ≤ algoStepSize lam0 nu t := by rw [algoStepSize_apply]; positivity
          filter_upwards [hce_err_nn t] with ω hω
          exact mul_nonneg (mul_nonneg (by norm_num) hlam_nn) hω)
        ?_
      refine herrMaj_sum_int.congr fun t ↦ ?_
      calc (3 / 4 : ℝ) * algoStepSize lam0 nu t * ∫ ω, errMaj t ω ∂μ
          = (3 / 4 : ℝ) * algoStepSize lam0 nu t * ∫ ω, μ[errMaj t | ℱ t] ω ∂μ := by
              rw [integral_condExp (ℱ.le t)]
        _ = ∫ ω, (3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj t | ℱ t] ω ∂μ :=
              (integral_const_mul ((3 / 4 : ℝ) * algoStepSize lam0 nu t) (μ[errMaj t | ℱ t])).symm
    have hp1_sum : Summable p₁ :=
      (hParams.summable_algoStepSize_sq.mul_left K1_lam).add
        (hParams.summable_sum_quantStepsize_sq.mul_left K1_d)
    have hp2_sum : Summable p₂ :=
      (hParams.summable_algoStepSize_sq.mul_left K2_lam).add
        (hParams.summable_sum_quantStepsize_sq.mul_left K2_d)
    have hb0_sum : Summable b_row0_det := by
      have hcψ_bdd : ∀ t, row0CPsiBase R C hRC L C_z P_z t ≤
          (C_z / 2 + (5 * L / 2) * C_z ^ 2) * delta2C R C hRC ^ 2 := fun t ↦ by
        have hPz1 : P_z ^ t ≤ 1 := pow_le_one₀ hPz_mem.1.le hPz_mem.2.le
        have hcz1 : C_z * P_z ^ t ≤ C_z := by simpa using mul_le_mul_of_nonneg_left hPz1 hCz_pos.le
        dsimp [row0CPsiBase]; gcongr; exact mul_nonneg hCz_pos.le (pow_nonneg hPz_mem.1.le t)
      have hs1 : Summable (fun t ↦ row0CPsiBase R C hRC L C_z P_z t * p₁ t) :=
        Summable.of_nonneg_of_le
          (fun t ↦ mul_nonneg (row0CPsiBase_nonneg R C hRC hL.le hCz_pos.le hPz_mem.1.le t)
            (hp1_nn t))
          (fun t ↦ mul_le_mul_of_nonneg_right (hcψ_bdd t) (hp1_nn t))
          (hp1_sum.mul_left ((C_z / 2 + (5 * L / 2) * C_z ^ 2) * delta2C R C hRC ^ 2))
      have hs2 : Summable (fun t ↦ ∑ j : Fin m, row0CZeta R C hRC j ^ 2 *
          ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))) :=
        summable_sum fun j _ ↦ ((hParams.summable_quantStepsize_sq j).mul_left ((d : ℝ) / 4)
          |>.mul_left (row0CZeta R C hRC j ^ 2)).congr fun t ↦ by ring
      have hs3 : Summable (fun t ↦ ∑ j : Fin m, row0CXi C j ^ 2 *
          ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))) :=
        summable_sum fun j _ ↦ ((hParams.summable_quantStepsize_sq j).mul_left ((d : ℝ) / 4)
          |>.mul_left (row0CXi C j ^ 2)).congr fun t ↦ by ring
      exact (hs1.add (hs2.mul_left _)).add (hs3.mul_left _)
    filter_upwards [hae_maj] with ω hω
    exact ((hb0_sum.add hω).add hp2_sum).add hp1_sum
  have hcond : ∀ t ≥ T₀, ∀ i, μ[fun ω ↦ vK (t + 1) ω i | ℱ t] ≤ᵐ[μ] fun ω ↦
      (V t ω *ᵥ vK t ω) i + a t ω * (∑ j, vK t ω j) + b t ω - (H t ω *ᵥ uK t ω) i := by
    intro t ht i
    have hsum_ge : ∀ ω, ∑ j : Fin 3, vK t ω j = vK t ω 0 + vK t ω 1 + vK t ω 2 := fun _ ↦ by
      simp [Fin.sum_univ_three]
    have ha_ge1 : ∀ ω, K2_err * P_z2 ^ (2 * t) ≤ a t ω := fun _ ↦ le_max_left _ _
    have ha_ge2 : ∀ ω, c_ψ_step t ≤ a t ω := fun _ ↦ le_max_right _ _
    have hlam_nn : 0 ≤ algoStepSize lam0 nu t := by rw [algoStepSize_apply]; positivity
    fin_cases i
    · have hrow0 := step3_init_ball_row0 hAssump1 hAssump2 hAssump3 hRC hPos hParams hProc
        hθ_int hψ_int K t hK1_lam hK1_d (hstep1 t) hCz_pos hPz_mem hdiff_z hCK_nn hae_ball
        (hT₀_spec t ht)
      filter_upwards [hrow0, hce_err_nn t, hv_nn t ht 0, hv_nn t ht 1, hv_nn t ht 2]
        with ω hr0 _ hv0 hv1 hv2
      simp only [Pi.zero_apply] at hv0 hv1 hv2
      have hV_eq : (V t ω *ᵥ vK t ω) 0 =
          vK t ω 0 + c_θ * algoStepSize lam0 nu t * vK t ω 1 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change 1 * vK t ω 0 + (c_θ * algoStepSize lam0 nu t) * vK t ω 1 + 0 * vK t ω 2 = _; ring
      have hH_eq : (H t ω *ᵥ uK t ω) 0 = (algoStepSize lam0 nu t / 8) * uK t ω 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        change (algoStepSize lam0 nu t / 8) * uK t ω 0 = _; ring
      have hv0_eq : vK t ω 0 = indK ω * (F (barθ t ω) - F θStar) := rfl
      have hv1_eq : vK t ω 1 = indK ω * thetaLyapError R C hRC u (fun j ↦ θ t j ω) := rfl
      have hv2_eq : vK t ω 2 = indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω) := rfl
      have hu0_eq : uK t ω 0 = indK ω * ‖gradF (barθ t ω)‖ ^ 2 := rfl
      rw [hv0_eq, hv1_eq] at hV_eq
      rw [hu0_eq] at hH_eq
      have ha_psi_le : c_ψ_step t * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) ≤
          a t ω * ∑ j : Fin 3, vK t ω j :=
        (mul_le_mul_of_nonneg_right (ha_ge2 ω) hv2).trans (mul_le_mul_of_nonneg_left
          (by rw [hsum_ge]; linarith only [hv0, hv1]) (le_trans (hcψ_step_nn t) (ha_ge2 ω)))
      change μ[fun ω' ↦ vK (t + 1) ω' 0 | ℱ t] ω ≤
        (V t ω *ᵥ vK t ω) 0 + a t ω * ∑ j, vK t ω j + b t ω - (H t ω *ᵥ uK t ω) 0
      rw [hV_eq, hH_eq]
      dsimp [b]
      exact (hr0.trans (by linarith only [ha_psi_le, hp1_nn t, hp2_nn t]))
    · have hbase_int := integrable_thetaLyapError hRC u (hθ_meas (t + 1)) (hθ_int (t + 1))
      have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left (hindK_meas t)
        (hv_int (t + 1) (by omega) 1) hbase_int
      filter_upwards [hpull, hstep2 t, hce_err_nn t, hv_nn t ht 0, hv_nn t ht 1, hv_nn t ht 2]
        with ω hp0 hs2 herr_nn hv0 hv1 hv2
      simp only [Pi.zero_apply] at herr_nn hv0 hv1 hv2
      have hV_eq : (V t ω *ᵥ vK t ω) 1 =
          (1 - rhoR R C hRC) * vK t ω 1 + K2_psi * vK t ω 2 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change 0 * vK t ω 0 + (1 - rhoR R C hRC) * vK t ω 1 + K2_psi * vK t ω 2 = _; ring
      have hH_eq : (H t ω *ᵥ uK t ω) 1 = 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]; change 0 * uK t ω 0 = 0; ring
      have hv1_eq : vK t ω 1 = indK ω * thetaLyapError R C hRC u (fun j ↦ θ t j ω) := rfl
      have hv2_eq : vK t ω 2 = indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω) := rfl
      rw [hv1_eq, hv2_eq] at hV_eq
      have ha_psi_le : (K2_err * P_z2 ^ (2 * t)) *
            (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) ≤
          a t ω * ∑ j : Fin 3, vK t ω j :=
        (mul_le_mul_of_nonneg_right (ha_ge1 ω) hv2).trans (mul_le_mul_of_nonneg_left
          (by rw [hsum_ge]; linarith only [hv0, hv1])
          (le_trans (mul_nonneg hK2_err (pow_nonneg hPz2_mem.1.le _)) (ha_ge1 ω)))
      have hb_ge_p2 : p₂ t ≤ b t ω := by
        have hce_term : 0 ≤ (3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj t | ℱ t] ω :=
          mul_nonneg (mul_nonneg (by norm_num) hlam_nn) herr_nn
        dsimp [b]; linarith only [hb0_nn t, hp1_nn t, hce_term]
      have hs2' : μ[fun ω' ↦ thetaLyapError R C hRC u (fun j ↦ θ (t + 1) j ω') | ℱ t] ω ≤
          (1 - rhoR R C hRC) * thetaLyapError R C hRC u (fun j ↦ θ t j ω) +
            (K2_psi + K2_err * P_z2 ^ (2 * t)) * psiLyapError R C hRC (fun j ↦ ψ t j ω) +
            p₂ t := hs2.trans_eq (by dsimp [p₂]; ring)
      change μ[indK * fun ω' ↦ thetaLyapError R C hRC u (fun j ↦ θ (t + 1) j ω') | ℱ t] ω ≤
        (V t ω *ᵥ vK t ω) 1 + a t ω * ∑ j, vK t ω j + b t ω - (H t ω *ᵥ uK t ω) 1
      rw [hp0, Pi.mul_apply, hV_eq, hH_eq, sub_zero]
      have hmul := mul_le_mul_of_nonneg_left hs2' (hindK_range ω).1
      have hp2_le : indK ω * p₂ t ≤ p₂ t := mul_le_of_le_one_left (hp2_nn t) (hindK_range ω).2
      have hexp : indK ω * ((1 - rhoR R C hRC) * thetaLyapError R C hRC u (fun j ↦ θ t j ω) +
            (K2_psi + K2_err * P_z2 ^ (2 * t)) * psiLyapError R C hRC (fun j ↦ ψ t j ω) +
            p₂ t) =
          (1 - rhoR R C hRC) * (indK ω * thetaLyapError R C hRC u (fun j ↦ θ t j ω)) +
            K2_psi * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) +
            (K2_err * P_z2 ^ (2 * t)) * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) +
            indK ω * p₂ t := by ring
      linarith only [hmul, hexp, ha_psi_le, hp2_le, hb_ge_p2]
    · have hbase_int := integrable_psiLyapError hRC (hψ_meas (t + 1)) (hψ_int (t + 1))
      have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left (hindK_meas t)
        (hv_int (t + 1) (by omega) 2) hbase_int
      filter_upwards [hpull, hstep1 t, hce_err_nn t, hv_nn t ht 0, hv_nn t ht 1, hv_nn t ht 2]
        with ω hp0 hs1 herr_nn hv0 hv1 hv2
      simp only [Pi.zero_apply] at herr_nn hv0 hv1 hv2
      have hV_eq : (V t ω *ᵥ vK t ω) 2 = (1 - rhoC R C hRC) * vK t ω 2 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change 0 * vK t ω 0 + 0 * vK t ω 1 + (1 - rhoC R C hRC) * vK t ω 2 = _; ring
      have hH_eq : (H t ω *ᵥ uK t ω) 2 = 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]; change 0 * uK t ω 0 = 0; ring
      have hv2_eq : vK t ω 2 = indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω) := rfl
      rw [hv2_eq] at hV_eq
      have hp1_le_b : p₁ t ≤ b t ω := by
        have hce_term : 0 ≤ (3 / 4 : ℝ) * algoStepSize lam0 nu t * μ[errMaj t | ℱ t] ω :=
          mul_nonneg (mul_nonneg (by norm_num) hlam_nn) herr_nn
        dsimp [b]; linarith only [hb0_nn t, hp2_nn t, hce_term]
      have hs1' : μ[fun ω' ↦ psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω') | ℱ t] ω ≤
          (1 - rhoC R C hRC) * psiLyapError R C hRC (fun j ↦ ψ t j ω) + p₁ t :=
        hs1.trans_eq (by dsimp [p₁]; ring)
      change μ[indK * fun ω' ↦ psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω') | ℱ t] ω ≤
        (V t ω *ᵥ vK t ω) 2 + a t ω * ∑ j, vK t ω j + b t ω - (H t ω *ᵥ uK t ω) 2
      rw [hp0, Pi.mul_apply, hV_eq, hH_eq, sub_zero]
      have hmul := mul_le_mul_of_nonneg_left hs1' (hindK_range ω).1
      have hp1_le : indK ω * p₁ t ≤ p₁ t := mul_le_of_le_one_left (hp1_nn t) (hindK_range ω).2
      have ha_sum_nn : 0 ≤ a t ω * ∑ j : Fin 3, vK t ω j :=
        mul_nonneg (le_trans (mul_nonneg hK2_err (pow_nonneg hPz2_mem.1.le _)) (ha_ge1 ω))
          (by rw [hsum_ge]; linarith only [hv0, hv1, hv2])
      have hexp : indK ω * ((1 - rhoC R C hRC) * psiLyapError R C hRC (fun j ↦ ψ t j ω) + p₁ t) =
          (1 - rhoC R C hRC) * (indK ω * psiLyapError R C hRC (fun j ↦ ψ t j ω)) +
            indK ω * p₁ t := by ring
      linarith only [hmul, hexp, hp1_le, hp1_le_b, ha_sum_nn]
  have hadp_a : ∀ t ≥ T₀, StronglyMeasurable[ℱ t] (a t) := fun _ _ ↦ stronglyMeasurable_const
  have hadp_b : ∀ t ≥ T₀, StronglyMeasurable[ℱ t] (b t) := fun t _ ↦
    ((stronglyMeasurable_const.add ((stronglyMeasurable_condExp).const_mul _)).add
      stronglyMeasurable_const).add stronglyMeasurable_const
  have hadp_V : ∀ t ≥ T₀, ∀ i j, StronglyMeasurable[ℱ t] (fun ω ↦ V t ω i j) :=
    fun _ _ _ _ ↦ stronglyMeasurable_const
  have hadp_H : ∀ t ≥ T₀, ∀ i j, StronglyMeasurable[ℱ t] (fun ω ↦ H t ω i j) :=
    fun _ _ _ _ ↦ stronglyMeasurable_const
  obtain ⟨hlim, _, hHsum⟩ := lemma2_vec_almostSupermartingale_from_T T₀
    hv_adp hu_adp hadp_a hadp_b hadp_V hadp_H hv_int hv_nn hu_nn ha_nn hb_nn
    hπ_pos hV_le hH_nn ha_sum hb_sum hcond
  obtain ⟨_, hstep1_tend, _⟩ := step1_psi_consensus_tendsto_zero hRC hProc hParams hAssump3 hψ0_int
  obtain ⟨hstep2_sum, hstep2_tend, _⟩ :=
    step2_theta_consensus_tendsto_zero hRC hPos hProc hParams hAssump3 hθ0_int hψ0_int
  filter_upwards [hlim, hHsum, hstep1_tend, hstep2_sum, hstep2_tend, herrMaj_ae_sum, hae_ball]
    with ω ⟨c, hc0, hc_lim⟩ hHω hψ_lim hθ_sum hθ_lim herr_sum hball hωE
  have hind1 : indK ω = 1 := Set.indicator_of_mem hωE 1
  have hpi_sum_eq : ∀ t : ℕ, (∑ i : Fin 3, π i * vK t ω i) =
      (F (barθ t ω) - F θStar) + π₂ * thetaLyapError R C hRC u (fun j ↦ θ t j ω) +
        π₃ * psiLyapError R C hRC (fun j ↦ ψ t j ω) := fun t ↦ by
    simp [Fin.sum_univ_three, π, vK, hind1]
  have hcons_zero : Tendsto (fun t ↦
      π₂ * thetaLyapError R C hRC u (fun j ↦ θ t j ω) +
        π₃ * psiLyapError R C hRC (fun j ↦ ψ t j ω)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hθ_lim.const_mul π₂).add (hψ_lim.const_mul π₃)
  have hF_sub_lim : Tendsto (fun t ↦ F (barθ t ω) - F θStar) atTop (𝓝 c) := by
    have h1 := hc_lim.sub hcons_zero
    simp only [sub_zero] at h1
    exact h1.congr fun t ↦ by rw [hpi_sum_eq t]; ring
  have hF_lim : Tendsto (fun t ↦ F (barθ t ω)) atTop (𝓝 (F θStar + c)) :=
    ((tendsto_const_nhds (x := F θStar)).add hF_sub_lim).congr fun t ↦ by ring
  have hgrad_sum : Summable (fun t ↦ algoStepSize lam0 nu t * ‖gradF (barθ t ω)‖ ^ 2) := by
    have hH_eq : ∀ t, (π ᵥ* H t ω) ⬝ᵥ uK t ω =
        (1 / 8 : ℝ) * (algoStepSize lam0 nu t * ‖gradF (barθ t ω)‖ ^ 2) := fun t ↦ by
      rw [dotProduct, Fin.sum_univ_one, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      change (1 * (algoStepSize lam0 nu t / 8) + π₂ * 0 + π₃ * 0) *
          (indK ω * ‖gradF (barθ t ω)‖ ^ 2) = _
      rw [hind1]; ring
    exact ((hHω.congr hH_eq).mul_left 8).congr fun t ↦ by ring
  refine ⟨⟨c, hc0, hF_lim⟩, hgrad_sum, ?_⟩
  exact Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (by rw [algoStepSize_apply]; positivity) (sq_nonneg _))
    (fun t ↦ algoStepSize_mul_gbar_sq_le hm_pos hAssump2 hAssump3 hRC hlam0 (by linarith)
      θ ω (hball hωE) t)
    (((hgrad_sum.mul_left 2).add (hθ_sum.mul_left _)).add (herr_sum.mul_left 2))

end InitBallTheorem

end

end Papers.arxiv_2605_29845
