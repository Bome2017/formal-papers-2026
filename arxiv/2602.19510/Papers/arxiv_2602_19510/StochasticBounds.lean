module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs
public import Papers.arxiv_2602_19510.RecursionAndIFT
public import Papers.arxiv_2602_19510.StochasticOracles
public import Papers.arxiv_2602_19510.StochasticTrajectories
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Hypergradient Term Bounds, Distance Stability, and Second Moment

Lemma D.3, Lemma D.4, and uniform second
moment bounds for `stocHypergrad` at round $k$ of Algorithm 3 from
Appendix D of `arXiv:2602.19510v1`.

## Main declarations
* `Papers.arxiv_2602_19510.lem3_ii_first_bound`, `lem3_ii_second_bound` — **Lemma D.3**.
* `Papers.arxiv_2602_19510.lem_bounded_dist_stoc` — **Lemma D.4**.
* `Papers.arxiv_2602_19510.round_stocHypergrad_sq_le`,
  `Papers.arxiv_2602_19510.integral_norm_stocHypergrad_sq_le` — round and unconditional
  second-moment bounds on `stocHypergrad`.
-/

public section
namespace Papers.arxiv_2602_19510

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped Gradient BigOperators InnerProductSpace Topology Ring NNReal ENNReal

section OracleAccessors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {Z : Type*} [MeasurableSpace Z]

private lemma oracle_nonneg {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) : 0 ≤ σ :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).1
private lemma oracle_meas {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) : StronglyMeasurable (Function.uncurry g) :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.1
private lemma oracle_int {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) : Integrable (g θ) ν :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.1 θ
private lemma oracle_var_le {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) :
    ∫ ζ, ‖g θ ζ - ∇ f θ‖ ^ 2 ∂ν ≤ σ ^ 2 :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.2.2 θ
end OracleAccessors

section Bounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : Type*} [MeasurableSpace Z]

/-- **Lemma D.3, first bound** (`\label{lem3-ii}`, `main.tex:1618-1620`). -/
theorem lem3_ii_first_bound [Nontrivial E] {m : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L μ_hat L_hat δ G G_V σ η : ℝ} {T i : ℕ} {S : Set E}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    {gradEst : Fin m → E → Z → E} (hcurv : HasDomainCurvature μ L ℓ)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (horacle : ∀ j', IsUnbiasedBoundedVarOracle ν σ (ℓ j') (gradEst j'))
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) (hθStar_mem : thetaStar ℓ w ∈ S)
    {θ₀ : E} (hae_mem : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin T ↦ ν),
      stocInnerTraj gradEst η T θ₀ w ζ (T - 1 - i) ∈ S)
    {j : Fin m} (hG : HasGradNormBoundOn S G (ℓ j)) (hGV : HasGradNormBoundOn S G_V valLoss)
    (hη0 : 0 ≤ η) (hη_hat : η ≤ 1 / L_hat) (hη_curv : η ≤ μ / L ^ 2) (hi : i < T) :
    ∫ s, |⟪∇ valLoss (thetaStar ℓ w),
        ((ContinuousLinearMap.id ℝ E - η • H_approx w) ^ i)
            (∇ (ℓ j) (stocInnerTraj gradEst η T θ₀ w s.1 (T - 1 - i))) -
          ((ContinuousLinearMap.id ℝ E - η • exactOptHessian ℓ w) ^ i)
            (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ| ∂(roundMeasure ν T) ≤
      η * δ * G_V * G * (i : ℝ) * (1 - η * min μ μ_hat) ^ (i - 1) +
        L * G_V * (1 - η * μ / 2) ^ (T - 1) * ‖θ₀ - thetaStar ℓ w‖ +
        Real.sqrt η * σ * L * G_V / Real.sqrt μ * (1 - η * μ) ^ i := by
  obtain ⟨hμ, hL, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨_, hL_hat, hδ0, hH_spec⟩ := isHessianApproximator_iff.mp hhess
  obtain ⟨_, hG_on⟩ := hasGradNormBoundOn_iff.mp hG
  obtain ⟨hGV0, hGV_on⟩ := hasGradNormBoundOn_iff.mp hGV
  obtain ⟨h1_μ, hηL⟩ := one_sub_mul_mu_nonneg hcurv hw hη0 hη_curv
  set P : E →L[ℝ] E := 1 - η • H_approx w; set Q : E →L[ℝ] E := 1 - η • exactOptHessian ℓ w
  have hP_norm :=
    norm_one_sub_smul_le_of_nontrivial (hH_spec w hw).1 (hH_spec w hw).2.1 hL_hat hη0 hη_hat
  have hQ_norm := norm_one_sub_smul_le_of_nontrivial (smul_one_le_exactOptHessian hcurv hw)
    (exactOptHessian_le_smul_one hcurv hw) hL hη0 hηL
  have hPQ_norm : ‖P - Q‖ ≤ η * δ := by
    rw [show P - Q = -(η • (H_approx w - exactOptHessian ℓ w)) by
      ext v; simp only [P, Q, sub_apply, smul_apply, neg_apply]; rw [smul_sub]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hη0]
    exact mul_le_mul_of_nonneg_left (hH_spec w hw).2.2 hη0
  have hpow_diff := norm_pow_sub_pow_le_of_bounds hη0 hδ0 hP_norm hQ_norm hPQ_norm i
  have hQi_norm : ‖Q ^ i‖ ≤ (1 - η * μ) ^ i :=
    (norm_pow_le Q i).trans (pow_le_pow_left₀ (norm_nonneg Q) hQ_norm i)
  set r := T - 1 - i; have hr : r ≤ T := by omega
  set μ_pi := Measure.pi fun _ : Fin T ↦ ν
  let f_lhs : (Fin T → Z) → ℝ := fun ζ ↦ |⟪∇ valLoss (thetaStar ℓ w),
    (P ^ i) (∇ (ℓ j) (stocInnerTraj gradEst η T θ₀ w ζ r)) - (Q ^ i) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ|
  have hθr_meas := measurable_stocInnerTraj (fun j' ↦ oracle_meas (horacle j')) η θ₀ w hr
  have hf_meas : Measurable f_lhs := continuous_abs.measurable.comp
    (continuous_inner.measurable.comp (measurable_const.prodMk
      (((P ^ i).continuous.measurable.comp
        ((continuous_of_hasLipschitzGrad (hdom j).2.2).measurable.comp hθr_meas)).sub
        measurable_const)))
  obtain ⟨hsq_int, _⟩ := integrable_and_sq_stocInnerTraj hcurv horacle hw hη0 hη_curv θ₀ hr
  have hdist_int := (integral_le_sqrt_integral_sq (fun _ ↦ norm_nonneg _)
    (hθr_meas.sub measurable_const).norm.aestronglyMeasurable hsq_int).1
  set C1 := η * δ * G_V * G * (i : ℝ) * (1 - η * min μ μ_hat) ^ (i - 1)
  set C2 := L * G_V * (1 - η * μ) ^ i
  have hae_bound : ∀ᵐ ζ ∂μ_pi,
      f_lhs ζ ≤ C1 + C2 * ‖stocInnerTraj gradEst η T θ₀ w ζ r - thetaStar ℓ w‖ :=
    hae_mem.mono fun ζ hζ ↦ by
      set θr := stocInnerTraj gradEst η T θ₀ w ζ r
      have hcs : f_lhs ζ ≤ ‖∇ valLoss (thetaStar ℓ w)‖ *
          (‖P ^ i - Q ^ i‖ * ‖∇ (ℓ j) θr‖ + ‖Q ^ i‖ * ‖∇ (ℓ j) θr - ∇ (ℓ j) (thetaStar ℓ w)‖) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (by
          rw [show (P ^ i) (∇ (ℓ j) θr) - (Q ^ i) (∇ (ℓ j) (thetaStar ℓ w)) =
            (P ^ i - Q ^ i) (∇ (ℓ j) θr) + (Q ^ i) (∇ (ℓ j) θr - ∇ (ℓ j) (thetaStar ℓ w)) by
              rw [sub_apply, map_sub]; abel]
          exact (norm_add_le _ _).trans (add_le_add (le_opNorm _ _) (le_opNorm _ _)))
          (norm_nonneg _))
      have hinner_le := add_le_add (mul_le_mul hpow_diff (hG_on _ hζ) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hη0 hδ0) (Nat.cast_nonneg i))
          (pow_nonneg ((norm_nonneg P).trans (hP_norm.trans
            (by linarith [mul_le_mul_of_nonneg_left (min_le_right μ μ_hat) hη0]))) _)))
        (mul_le_mul hQi_norm ((hdom j).2.2.lipschitz θr (thetaStar ℓ w)) (norm_nonneg _)
          (pow_nonneg h1_μ i))
      have htot := hcs.trans (mul_le_mul (hGV_on _ hθStar_mem) hinner_le (by positivity) hGV0)
      dsimp only [C1, C2]; nlinarith
  have hf_int : Integrable f_lhs μ_pi := ((integrable_const C1).add (hdist_int.const_mul C2)).mono'
    hf_meas.aestronglyMeasurable (hae_bound.mono fun _ hζ ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hζ)
  change ∫ s, f_lhs s.1 ∂(roundMeasure ν T) ≤ _; rw [integral_fst_roundMeasure hf_int]
  have hint_le := integral_mono_ae hf_int ((integrable_const C1).add (hdist_int.const_mul C2))
    hae_bound
  rw [integral_add' (integrable_const C1) (hdist_int.const_mul C2), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul] at hint_le
  have hsgd := integral_norm_stocInnerTraj_sub_thetaStar_le hcurv horacle hw hη0 hη_curv θ₀ hr
  have hpow_merge : (1 - η * μ) ^ i * (1 - η * μ / 2) ^ r ≤ (1 - η * μ / 2) ^ (T - 1) := by
    have hle : 1 - η * μ ≤ 1 - η * μ / 2 := by linarith [mul_nonneg hη0 hμ.le]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1_μ hle i)
      (pow_nonneg (h1_μ.trans hle) r)).trans_eq (by rw [← pow_add]; congr 1; omega)
  have hmul_sgd := mul_le_mul_of_nonneg_left hsgd (by dsimp only [C2]; positivity : 0 ≤ C2)
  dsimp only [C1, C2, μ_pi, Pi.sub_apply] at hint_le hmul_sgd
  have hterm1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_merge (by positivity : 0 ≤ L * G_V))
    (norm_nonneg (θ₀ - thetaStar ℓ w))
  linarith [show L * G_V * (1 - η * μ) ^ i * ((1 - η * μ / 2) ^ r * ‖θ₀ - thetaStar ℓ w‖ +
      Real.sqrt η * σ / Real.sqrt μ) = L * G_V * ((1 - η * μ) ^ i * (1 - η * μ / 2) ^ r) *
      ‖θ₀ - thetaStar ℓ w‖ + Real.sqrt η * σ * L * G_V / Real.sqrt μ * (1 - η * μ) ^ i by ring]

/-- **Lemma D.3, second bound** (`\label{lem3-ii}`, `main.tex:1624-1626`). -/
theorem lem3_ii_second_bound [Nontrivial E] {m : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L μ_hat L_hat δ L_V G σ η : ℝ} {T i : ℕ} {S : Set E}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    {gradEst : Fin m → E → Z → E} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (horacle : ∀ j', IsUnbiasedBoundedVarOracle ν σ (ℓ j') (gradEst j'))
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {θ₀ : E}
    (hae_mem : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin T ↦ ν),
      stocInnerTraj gradEst η T θ₀ w ζ (T - 1 - i) ∈ S)
    {j : Fin m} (hG : HasGradNormBoundOn S G (ℓ j))
    (hη0 : 0 ≤ η) (hη_hat : η ≤ 1 / L_hat) (hη_curv : η ≤ μ / L ^ 2) (hi : i < T) :
    ∫ s, |⟪∇ valLoss (stocInnerTraj gradEst η T θ₀ w s.1 T) - ∇ valLoss (thetaStar ℓ w),
        ((ContinuousLinearMap.id ℝ E - η • H_approx w) ^ i)
          (gradEst j (stocInnerTraj gradEst η T θ₀ w s.1 (T - 1 - i))
            (s.1 ⟨T - 1 - i, by omega⟩))⟫_ℝ| ∂(roundMeasure ν T) ≤
      L_V * Real.sqrt (G ^ 2 + σ ^ 2) * (1 - η * μ_hat) ^ i *
          (1 - η * μ / 2) ^ T * ‖θ₀ - thetaStar ℓ w‖ +
        Real.sqrt η * σ * L_V * Real.sqrt (G ^ 2 + σ ^ 2) / Real.sqrt μ *
          (1 - η * μ_hat) ^ i := by
  obtain ⟨hμ, _, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨hLV0, _, hLV_lip⟩ := hasValLossSmoothness_iff.mp hval
  obtain ⟨_, hL_hat, _, hH_spec⟩ := isHessianApproximator_iff.mp hhess
  obtain ⟨_, hG_on⟩ := hasGradNormBoundOn_iff.mp hG; have hσ0 := oracle_nonneg (horacle j)
  set P : E →L[ℝ] E := 1 - η • H_approx w
  have hP_norm :=
    norm_one_sub_smul_le_of_nontrivial (hH_spec w hw).1 (hH_spec w hw).2.1 hL_hat hη0 hη_hat
  have h1_μhat : 0 ≤ 1 - η * μ_hat := (norm_nonneg P).trans hP_norm
  have hPi_norm : ‖P ^ i‖ ≤ (1 - η * μ_hat) ^ i :=
    (norm_pow_le P i).trans (pow_le_pow_left₀ (norm_nonneg P) hP_norm i)
  set r : ℕ := T - 1 - i; have hr_lt : r < T := by omega
  set μ_pi := Measure.pi fun _ : Fin T ↦ ν
  have hg_meas := fun j' ↦ oracle_meas (horacle j')
  have hθT_meas := measurable_stocInnerTraj hg_meas η θ₀ w (le_rfl : T ≤ T)
  have hθr_meas := measurable_stocInnerTraj hg_meas η θ₀ w hr_lt.le
  let g_est : (Fin T → Z) → E :=
    fun ζ ↦ gradEst j (stocInnerTraj gradEst η T θ₀ w ζ r) (ζ ⟨r, hr_lt⟩)
  have hgest_meas : Measurable g_est :=
    (hg_meas j).measurable.comp (hθr_meas.prodMk (measurable_pi_apply (⟨r, hr_lt⟩ : Fin T)))
  let f_lhs : (Fin T → Z) → ℝ := fun ζ ↦
    |⟪∇ valLoss (stocInnerTraj gradEst η T θ₀ w ζ T) - ∇ valLoss (thetaStar ℓ w),
      (P ^ i) (g_est ζ)⟫_ℝ|
  have hf_meas : Measurable f_lhs := continuous_abs.measurable.comp
    (continuous_inner.measurable.comp
      ((((continuous_of_hasLipschitzGrad hLV_lip).measurable.comp hθT_meas).sub
        measurable_const).prodMk ((P ^ i).continuous.measurable.comp hgest_meas)))
  obtain ⟨hsqT_int, hsqT_le⟩ :=
    integrable_and_sq_stocInnerTraj hcurv horacle hw hη0 hη_curv θ₀ (le_rfl : T ≤ T)
  obtain ⟨hgest2_int, hgest2_eq⟩ := integrable_gradEst_comp_sq hcurv horacle (hdom j).2.2
    (horacle j) hw hη0 hη_curv θ₀ hr_lt
  have hgest2_le : ∫ ζ, ‖g_est ζ‖ ^ 2 ∂μ_pi ≤ G ^ 2 + σ ^ 2 := by
    dsimp only [g_est]; rw [hgest2_eq]
    have hsqr_int := (integrable_and_sq_stocInnerTraj hcurv horacle hw hη0 hη_curv θ₀ hr_lt.le).1
    have hint_in : Integrable
        (fun ζ ↦ ∫ y, ‖gradEst j (stocInnerTraj gradEst η T θ₀ w ζ r) y‖ ^ 2 ∂ν) μ_pi := by
      refine ((integrable_const (σ ^ 2 + 2 * ‖∇ (ℓ j) (thetaStar ℓ w)‖ ^ 2)).add
        (hsqr_int.const_mul (2 * L ^ 2))).mono'
        (((((hg_meas j).measurable.norm).pow_const 2).stronglyMeasurable.integral_prod_right')
          |>.comp_measurable hθr_meas).aestronglyMeasurable (Eventually.of_forall fun ζ ↦ ?_)
      simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
        integral_norm_gradEst_sq_eq (horacle j)]
      set θ := stocInnerTraj gradEst η T θ₀ w ζ r
      have hl := (hdom j).2.2.lipschitz θ (thetaStar ℓ w)
      have hgn : ‖∇ (ℓ j) θ‖ ≤ ‖∇ (ℓ j) (thetaStar ℓ w)‖ + L * ‖θ - thetaStar ℓ w‖ := by
        linarith [norm_sub_norm_le (∇ (ℓ j) θ) (∇ (ℓ j) (thetaStar ℓ w))]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hgn 2, oracle_var_le (horacle j) θ,
        sq_nonneg (‖∇ (ℓ j) (thetaStar ℓ w)‖ - L * ‖θ - thetaStar ℓ w‖)]
    exact (integral_mono_ae hint_in (integrable_const _) (hae_mem.mono fun _ hζ ↦
      (integral_norm_gradEst_sq_le (horacle j) (hG_on _ hζ)).1)).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hpoint : ∀ ζ : Fin T → Z, f_lhs ζ ≤ L_V * (1 - η * μ_hat) ^ i *
      (‖stocInnerTraj gradEst η T θ₀ w ζ T - thetaStar ℓ w‖ * ‖g_est ζ‖) := fun ζ ↦
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul
      (hLV_lip.lipschitz (stocInnerTraj gradEst η T θ₀ w ζ T) (thetaStar ℓ w))
      ((le_opNorm (P ^ i) (g_est ζ)).trans (mul_le_mul_of_nonneg_right hPi_norm (norm_nonneg _)))
      (norm_nonneg _) (mul_nonneg hLV0 (norm_nonneg _))).trans_eq (by ring))
  obtain ⟨hprod_int, hprod_le⟩ := cs_integral_mul_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (hθT_meas.sub measurable_const).norm.aestronglyMeasurable
    hgest_meas.norm.aestronglyMeasurable hsqT_int hgest2_int
  have hf_int := (hprod_int.const_mul (L_V * (1 - η * μ_hat) ^ i)).mono'
    hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun ζ ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpoint ζ)
  change ∫ s, f_lhs s.1 ∂(roundMeasure ν T) ≤ _; rw [integral_fst_roundMeasure hf_int]
  have hint_le := (integral_mono hf_int (hprod_int.const_mul _) hpoint).trans_eq
    (integral_const_mul _ _)
  have hfac_nn : 0 ≤ 1 - η * μ / 2 := by
    linarith [(one_sub_mul_mu_nonneg hcurv hw hη0 hη_curv).1, mul_nonneg hη0 hμ.le]
  have hsqrtT := sqrt_le_add_of_le_sq_add_sq (mul_nonneg (pow_nonneg hfac_nn T) (norm_nonneg _))
    (by positivity : 0 ≤ Real.sqrt η * σ / Real.sqrt μ) (hsqT_le.trans_eq (by
      rw [mul_pow, ← pow_mul, mul_comm T 2, div_pow, mul_pow,
        Real.sq_sqrt hη0, Real.sq_sqrt hμ.le]))
  have hcs_tot := hprod_le.trans (mul_le_mul hsqrtT (Real.sqrt_le_sqrt hgest2_le)
    (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg (pow_nonneg hfac_nn T) (norm_nonneg _)) (by positivity)))
  have hmul_tot := mul_le_mul_of_nonneg_left hcs_tot (mul_nonneg hLV0 (pow_nonneg h1_μhat i))
  linarith [show L_V * (1 - η * μ_hat) ^ i *
      (((1 - η * μ / 2) ^ T * ‖θ₀ - thetaStar ℓ w‖ + Real.sqrt η * σ / Real.sqrt μ) *
        Real.sqrt (G ^ 2 + σ ^ 2)) = L_V * Real.sqrt (G ^ 2 + σ ^ 2) * (1 - η * μ_hat) ^ i *
        (1 - η * μ / 2) ^ T * ‖θ₀ - thetaStar ℓ w‖ +
        Real.sqrt η * σ * L_V * Real.sqrt (G ^ 2 + σ ^ 2) / Real.sqrt μ *
          (1 - η * μ_hat) ^ i by ring]

/-- **Lemma D.4** (`\label{lem-bounded-dist-stoc}`, `main.tex:1716-1721`): under
$\frac{\log 9}{\mu T} \le \eta \le \frac{\mu}{L^2}$ and $9 \sigma^2 \eta \le \mu \overline{R}^2$,
$\mathbb{E}[\|\theta_{k,0} - \theta^*(w_k)\|] \le \overline{R}$ for every round $k \ge 0$. -/
theorem lem_bounded_dist_stoc {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L D σ R_bar η α : ℝ} {T : ℕ} {ℓ : Fin m → E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    {gradEst : Fin m → E → Z → E} {valGradEst : E → Z → E} {ξ : ℕ → Ω → (Fin T → Z) × Z}
    (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (hv_meas : StronglyMeasurable (Function.uncurry valGradEst))
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (hiid : IsIIDRoundSeq ν T P ξ) (hm : 0 < m) (hT : 0 < T) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) (θ₀ : E)
    (hR : 3 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D) ≤ R_bar)
    (hη_low : Real.log 9 / (μ * (T : ℝ)) ≤ η) (hη_curv : η ≤ μ / L ^ 2)
    (hη_var : 9 * σ ^ 2 * η ≤ μ * R_bar ^ 2) (k : ℕ) :
    Integrable (fun ω ↦
        ‖alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k 0 ω -
          thetaStar ℓ (alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω)‖)
        P ∧
      ∫ ω, ‖alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k 0 ω -
          thetaStar ℓ (alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω)‖
        ∂P ≤ R_bar := by
  obtain ⟨hμ, _, _⟩ := hasDomainCurvature_iff.mp hcurv; have hσ0 := oracle_nonneg (horacle ⟨0, hm⟩)
  have hη0 : 0 ≤ η :=
    (div_pos (Real.log_pos (by norm_num)) (mul_pos hμ (Nat.cast_pos.mpr hT))).le.trans hη_low
  set w₀ := uniformWeights m; have hw₀ := uniformWeights_mem_simplexSet hm
  have hR0 : 0 ≤ R_bar :=
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans (le_max_left _ _))).trans hR
  have hinit : ‖θ₀ - thetaStar ℓ w₀‖ ≤ R_bar / 3 := by
    linarith [le_max_left ‖θ₀ - thetaStar ℓ w₀‖ ((2 * L / μ + 1) * D)]
  have hB : (2 * L / μ + 1) * D ≤ R_bar / 3 := by
    linarith [le_max_right ‖θ₀ - thetaStar ℓ w₀‖ ((2 * L / μ + 1) * D)]
  have hvar_third : Real.sqrt η * σ / Real.sqrt μ ≤ R_bar / 3 := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hη0, Real.sq_sqrt hμ.le, div_pow,
      div_le_div_iff₀ hμ (by positivity)]; linarith
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hz : ∀ ω, ‖alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ k 0 ω -
        thetaStar ℓ (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω)‖ = 0 :=
      fun _ ↦ by rw [Subsingleton.elim (_ - _) (0 : E), norm_zero]
    simp_rw [hz]; exact ⟨integrable_zero _ _ _, by rw [integral_zero]; exact hR0⟩
  · have hg_meas := fun j ↦ oracle_meas (horacle j)
    have hθStar_m : Measurable (fun w : simplexSet m ↦ thetaStar ℓ w.1) :=
      (continuousOn_iff_continuous_domRestrict.mp fun w hw ↦
        (differentiableAt_thetaStar hcurv hw).continuousAt.continuousWithinAt).measurable
    induction k with
    | zero =>
      simp only [alg3Theta_zero_zero, alg3Weights_zero]
      exact ⟨integrable_const _,
        by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith⟩
    | succ r ih =>
      obtain ⟨ih_int, ih_le⟩ := ih
      let Φ : (E × simplexSet m) × ((Fin T → Z) × Z) → ℝ := fun p ↦
        ‖stocInnerTraj gradEst η T p.1.1 p.1.2.1 p.2.1 T - thetaStar ℓ p.1.2.1‖
      have hΦ_meas : StronglyMeasurable Φ :=
        (((measurable_stocInnerTraj_uncurry hg_meas η (le_rfl : T ≤ T)).comp
          (((measurable_fst.comp measurable_fst).prodMk
            (measurable_simplex_val.comp (measurable_snd.comp measurable_fst))).prodMk
            (measurable_fst.comp measurable_snd))).sub
          (hθStar_m.comp (measurable_snd.comp measurable_fst))).norm.stronglyMeasurable
      let M : E × simplexSet m → ℝ := fun st ↦
        (1 - η * μ / 2) ^ T * ‖st.1 - thetaStar ℓ st.2.1‖ + Real.sqrt η * σ / Real.sqrt μ
      have hM_meas : Measurable M :=
        (measurable_const.mul (measurable_fst.sub (hθStar_m.comp measurable_snd)).norm).add
          measurable_const
      have hΦ_pi : ∀ st : E × simplexSet m, Integrable (fun ζ : Fin T → Z ↦
          ‖stocInnerTraj gradEst η T st.1 st.2.1 ζ T - thetaStar ℓ st.2.1‖)
          (Measure.pi fun _ : Fin T ↦ ν) :=
        fun st ↦ (integral_le_sqrt_integral_sq (fun _ ↦ norm_nonneg _)
          ((measurable_stocInnerTraj hg_meas η st.1 st.2.1 (le_rfl : T ≤ T)).sub
            measurable_const).norm.aestronglyMeasurable
          (integrable_and_sq_stocInnerTraj hcurv horacle st.2.2 hη0 hη_curv st.1
            (le_rfl : T ≤ T)).1).1
      have hΦ_y : ∀ st ∈ (univ : Set (E × simplexSet m)),
          Integrable (fun s ↦ Φ (st, s)) (roundMeasure ν T) := fun st _ ↦ by
        rw [roundMeasure_def]
        exact (measurePreserving_fst (μ := Measure.pi fun _ : Fin T ↦ ν)
          (ν := ν)).integrable_comp_of_integrable (hΦ_pi st)
      have hΦ_le : ∀ st ∈ (univ : Set (E × simplexSet m)),
          ∫ s, Φ (st, s) ∂(roundMeasure ν T) ≤ M st := fun st _ ↦ by
        dsimp only [Φ]; rw [integral_fst_roundMeasure (hΦ_pi st)]
        exact integral_norm_stocInnerTraj_sub_thetaStar_le hcurv horacle st.2.2 hη0 hη_curv st.1
          (le_rfl : T ≤ T)
      have hM_int_r : Integrable
          (fun ω ↦ M (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ r ω)) P :=
        ((ih_int.const_mul ((1 - η * μ / 2) ^ T)).add
          (integrable_const (Real.sqrt η * σ / Real.sqrt μ))).congr
          (Eventually.of_forall fun ω ↦ by simp only [M, Pi.add_apply, alg3State_def, w₀])
      obtain ⟨hΦ_comp_int, hΦ_comp_le⟩ := integral_alg3_round_ae_le horacle hv_meas hH_meas hiid
        hm θ₀ r MeasurableSet.univ (Eventually.of_forall fun _ ↦ trivial) hΦ_meas hΦ_y hM_meas
        hM_int_r hM_int_r (fun st hst ↦ by
          simpa only [show (fun s ↦ |Φ (st, s)|) = fun s ↦ Φ (st, s) by
            ext; exact abs_of_nonneg (norm_nonneg _)] using hΦ_le st hst) hΦ_le
      obtain ⟨hst_r1, _⟩ := alg3State_meas_and_indep hH_meas hg_meas hv_meas η α θ₀ hm hiid (r + 1)
      have hnext_meas : Measurable (fun ω ↦
          ‖(alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ (r + 1) ω).1 -
            thetaStar ℓ (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ (r + 1) ω).2.1‖) :=
        ((measurable_fst.comp hst_r1).sub (hθStar_m.comp (measurable_snd.comp hst_r1))).norm
      simp only [alg3State_def] at hnext_meas
      have hpoint_next : ∀ ω, ‖alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ (r + 1) 0 ω -
          thetaStar ℓ (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ (r + 1) ω)‖ ≤
          Φ (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ r ω, ξ r ω) + R_bar / 3 :=
        fun ω ↦ by
          have hwr := alg3Weights_mem_simplexSet H_approx gradEst valGradEst η α T θ₀ hw₀ ξ r ω
          have hwr1 :=
            alg3Weights_mem_simplexSet H_approx gradEst valGradEst η α T θ₀ hw₀ ξ (r + 1) ω
          rw [alg3Theta_succ_zero, alg3Theta_eq_stocInnerTraj]
          have htri := norm_sub_le
            (stocInnerTraj gradEst η T (alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ r 0 ω)
              (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ r ω) (ξ r ω).1 T -
              thetaStar ℓ (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ r ω))
            (thetaStar ℓ (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ (r + 1) ω) -
              thetaStar ℓ (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ r ω))
          rw [sub_sub_sub_cancel_right, norm_sub_rev (thetaStar ℓ _)] at htri
          dsimp only [Φ] at htri ⊢; simp only [alg3State_def, w₀]
          linarith [norm_thetaStar_sub_thetaStar_le hcurv hD hdist hwr hwr1]
      have hnext_int : Integrable (fun ω ↦
          ‖alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ (r + 1) 0 ω -
            thetaStar ℓ (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ (r + 1) ω)‖) P :=
        (hΦ_comp_int.add (integrable_const (R_bar / 3))).mono' hnext_meas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpoint_next ω)
      refine ⟨hnext_int, ?_⟩
      have hint1 := integral_mono hnext_int (hΦ_comp_int.add (integrable_const _)) hpoint_next
      rw [integral_add' hΦ_comp_int (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul] at hint1
      simp only [alg3State_def] at hint1
      simp only [M, alg3State_def] at hΦ_comp_le
      rw [integral_add (ih_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hΦ_comp_le
      have hq0 : 0 ≤ 1 - η * μ / 2 := by
        linarith [(one_sub_mul_mu_nonneg hcurv hw₀ hη0 hη_curv).1, mul_nonneg hη0 hμ.le]
      have hqT := pow_one_sub_half_le_third hμ hT hq0 hη_low
      dsimp only [w₀] at hint1 hΦ_comp_le ih_le ⊢
      linarith [mul_le_mul hqT ih_le (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)]

/-- Single-round second-moment bound on `stocHypergrad` given initial state inside the
$(2/3)$-radius tube. -/
lemma round_stocHypergrad_sq_le [Nontrivial E] {m : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L D μ_hat L_hat δ G G_V σ η : ℝ} {T : ℕ} {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ}
    {H_approx : (Fin m → ℝ) → E →L[ℝ] E} {gradEst : Fin m → E → Z → E} {valGradEst : E → Z → E}
    (hcurv : HasDomainCurvature μ L ℓ) (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hval_oracle : IsUnbiasedBoundedVarOracle ν σ valLoss valGradEst) (hD : 0 ≤ D) (θ₀ : E)
    (hG : ∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V valLoss)
    (hη0 : 0 ≤ η) (hη_hat : η ≤ 1 / L_hat) (hη_curv : η ≤ μ / L ^ 2)
    {θ_start : E} {w : Fin m → ℝ} (hw : w ∈ simplexSet m)
    (hst : ‖θ_start - thetaStar ℓ w‖ ≤ 2 / 3 * stocTubeRadius ℓ μ L D σ θ₀) :
    Integrable (fun s ↦ ‖stocHypergrad H_approx gradEst valGradEst η T θ_start w s‖ ^ 2)
        (roundMeasure ν T) ∧
      ∫ s, ‖stocHypergrad H_approx gradEst valGradEst η T θ_start w s‖ ^ 2 ∂(roundMeasure ν T) ≤
        2 * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2) / μ_hat ^ 2 := by
  obtain ⟨hμ, _, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨hμ_hat, hL_hat, _, hH_spec⟩ := isHessianApproximator_iff.mp hhess
  obtain ⟨hGV0, hGV_on⟩ := hasGradNormBoundOn_iff.mp hGV
  have hm : 0 < m := by
    by_contra hm0; obtain rfl := Nat.eq_zero_of_not_pos hm0
    have := (mem_simplexSet_iff.mp hw).2; simp at this
  have hG0 := (hasGradNormBoundOn_iff.mp (hG ⟨0, hm⟩)).1
  have hσ0 := oracle_nonneg (horacle ⟨0, hm⟩)
  set R := stocTubeRadius ℓ μ L D σ θ₀
  have hR_Bσ : (2 * L / μ + 1) * D + 2 * σ / μ ≤ R / 3 := by
    dsimp only [R]; rw [stocTubeRadius_def]
    linarith [le_max_right ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D + 2 * σ / μ)]
  have hP_norm :=
    norm_one_sub_smul_le_of_nontrivial (hH_spec w hw).1 (hH_spec w hw).2.1 hL_hat hη0 hη_hat
  have h1_μhat : 0 ≤ 1 - η * μ_hat := (norm_nonneg _).trans hP_norm
  have hg_meas := fun j ↦ oracle_meas (horacle j)
  let E_good : Set (Fin T → Z) := {ζ | ∀ (t : Fin T) (j : Fin m),
    ‖gradEst j (stocInnerTraj gradEst η T θ_start w ζ t) (ζ t) -
      ∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ t)‖ ≤ σ}
  have hE_meas : MeasurableSet E_good := by
    rw [show E_good = ⋂ (t : Fin T) (j : Fin m),
        {ζ | ‖gradEst j (stocInnerTraj gradEst η T θ_start w ζ t) (ζ t) -
          ∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ t)‖ ≤ σ} by ext; simp [E_good]]
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun j ↦ ?_
    have hθt := measurable_stocInnerTraj hg_meas η θ_start w t.isLt.le
    exact (((hg_meas j).measurable.comp (hθt.prodMk (measurable_pi_apply t))).sub
      ((continuous_of_hasLipschitzGrad (hdom j).2.2).measurable.comp hθt)).norm measurableSet_Iic
  have hE_ae : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin T ↦ ν), ζ ∈ E_good :=
    ae_round_noise_le hcurv horacle has_noise η T θ_start w
  have hmem_of_good : ∀ {ζ : Fin T → Z}, ζ ∈ E_good → ∀ {t : ℕ}, t ≤ T →
      stocInnerTraj gradEst η T θ_start w ζ t ∈ trajectoryTube ℓ R := fun {ζ} hζ {t} ht ↦ by
    rw [mem_trajectoryTube_iff]; refine ⟨w, hw, ?_⟩
    have hq0 : 0 ≤ 1 - η * μ / 2 := by
      linarith [(one_sub_mul_mu_nonneg hcurv hw hη0 hη_curv).1, mul_nonneg hη0 hμ.le]
    have hstep : ‖stocInnerTraj gradEst η T θ_start w ζ t - thetaStar ℓ w‖ ≤
        (1 - η * μ / 2) ^ t * ‖θ_start - thetaStar ℓ w‖ + 2 * σ / μ := by
      rcases subsingleton_or_nontrivial E with hsub | _
      · rw [Subsingleton.elim (_ - _) (0 : E), norm_zero]; positivity
      · obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
        suffices htight : ‖stocInnerTraj gradEst η T θ_start w ζ t - thetaStar ℓ w‖ ≤
            (1 - η * μ / 2) ^ t * ‖θ_start - thetaStar ℓ w‖ +
              2 * σ / μ * (1 - (1 - η * μ / 2) ^ t) from
          htight.trans (by nlinarith [pow_nonneg hq0 t, show 0 ≤ 2 * σ / μ by positivity])
        induction t with
        | zero => simp
        | succ s ihs =>
          have hs : s < T := Nat.lt_of_succ_le ht
          set θs := stocInnerTraj gradEst η T θ_start w ζ s
          have hdet : ‖(θs - η • ∇ (trainLoss ℓ w) θs) - thetaStar ℓ w‖ ≤
              (1 - η * μ / 2) * ‖θs - thetaStar ℓ w‖ := by
            simpa only [innerTraj_succ, innerTraj_zero, pow_one] using
              norm_innerTraj_sub_thetaStar_le hcurv hw hη0 hη_curv θs 1
          have hdiff_eq : stocInnerTraj gradEst η T θ_start w ζ (s + 1) - thetaStar ℓ w =
              ((θs - η • ∇ (trainLoss ℓ w) θs) - thetaStar ℓ w) -
                η • ∑ j : Fin m, w j • (gradEst j θs (ζ ⟨s, hs⟩) - ∇ (ℓ j) θs) := by
            rw [stocInnerTraj_succ_of_lt gradEst η θ_start w ζ hs, gradient_trainLoss hcurv w θs]
            dsimp only [θs]; simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]; abel
          have herr :
              ‖η • ∑ j : Fin m, w j • (gradEst j θs (ζ ⟨s, hs⟩) - ∇ (ℓ j) θs)‖ ≤ η * σ := by
            rw [norm_smul, Real.norm_of_nonneg hη0]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans ?_) hη0
            refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
              (by rw [← Finset.sum_mul, hw_sum, one_mul])
            rw [norm_smul, Real.norm_of_nonneg (hw_nn j)]
            exact mul_le_mul_of_nonneg_left (hζ ⟨s, hs⟩ j) (hw_nn j)
          have htri : ‖stocInnerTraj gradEst η T θ_start w ζ (s + 1) - thetaStar ℓ w‖ ≤
              (1 - η * μ / 2) * ‖θs - thetaStar ℓ w‖ + η * σ :=
            hdiff_eq ▸ (norm_sub_le _ _).trans (add_le_add hdet herr)
          have halg : (1 - η * μ / 2) * ((1 - η * μ / 2) ^ s * ‖θ_start - thetaStar ℓ w‖ +
                2 * σ / μ * (1 - (1 - η * μ / 2) ^ s)) + η * σ =
              (1 - η * μ / 2) ^ (s + 1) * ‖θ_start - thetaStar ℓ w‖ +
                2 * σ / μ * (1 - (1 - η * μ / 2) ^ (s + 1)) := by
            have := hμ.ne'; rw [pow_succ']; field_simp; ring
          linarith [mul_le_mul_of_nonneg_left (ihs hs.le) hq0]
    have hqt : (1 - η * μ / 2) ^ t ≤ 1 := pow_le_one₀ hq0 (by linarith [mul_nonneg hη0 hμ.le])
    nlinarith [norm_nonneg (θ_start - thetaStar ℓ w), show 0 ≤ (2 * L / μ + 1) * D by positivity]
  have hu_le : ∀ {ζ : Fin T → Z}, ζ ∈ E_good → ∀ {t : ℕ}, t ≤ T → ∀ j : Fin m,
      η * ‖stocSensitivity H_approx gradEst η T θ_start w ζ t j‖ ≤ (G + σ) / μ_hat := by
    intro ζ hζ t ht j; induction t with
    | zero => simp only [stocSensitivity_zero, norm_zero, mul_zero]; positivity
    | succ r ih =>
      have hr : r < T := Nat.lt_of_succ_le ht; rw [stocSensitivity_succ_of_lt _ _ _ _ _ _ hr]
      have hgr : ‖gradEst j (stocInnerTraj gradEst η T θ_start w ζ r) (ζ ⟨r, hr⟩)‖ ≤ G + σ := by
        have h1 := (hasGradNormBoundOn_iff.mp (hG j)).2 _ (hmem_of_good hζ hr.le)
        linarith [hζ ⟨r, hr⟩ j,
          norm_sub_norm_le (gradEst j (stocInnerTraj gradEst η T θ_start w ζ r) (ζ ⟨r, hr⟩))
            (∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ r))]
      have hstep : ‖(ContinuousLinearMap.id ℝ E - η • H_approx w)
          (stocSensitivity H_approx gradEst η T θ_start w ζ r j) +
          gradEst j (stocInnerTraj gradEst η T θ_start w ζ r) (ζ ⟨r, hr⟩)‖ ≤
          (1 - η * μ_hat) * ‖stocSensitivity H_approx gradEst η T θ_start w ζ r j‖ + (G + σ) :=
        (norm_add_le _ _).trans (add_le_add
          ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _))) hgr)
      have hmul := mul_le_mul_of_nonneg_left hstep hη0
      have halg : (1 - η * μ_hat) * ((G + σ) / μ_hat) + η * (G + σ) = (G + σ) / μ_hat := by
        have := hμ_hat.ne'; field_simp; ring
      linarith [mul_le_mul_of_nonneg_left (ih hr.le) h1_μhat]
  set C_G := 2 * (G ^ 2 + σ ^ 2) / μ_hat ^ 2
  let Ψ : (Fin T → Z) × Z → ℝ := (E_good ×ˢ univ).indicator fun s ↦
    C_G * ‖valGradEst (stocInnerTraj gradEst η T θ_start w s.1 T) s.2‖ ^ 2
  have hθT_meas := measurable_stocInnerTraj hg_meas η θ_start w (le_rfl : T ≤ T)
  have hΨ_meas : StronglyMeasurable Ψ :=
    ((measurable_const.mul ((((oracle_meas hval_oracle).measurable.comp
      ((hθT_meas.comp measurable_fst).prodMk measurable_snd)).norm).pow_const 2)).indicator
      (hE_meas.prod MeasurableSet.univ)).stronglyMeasurable
  have hΨ_slice : ∀ ζ : Fin T → Z, Integrable (fun y ↦ Ψ (ζ, y)) ν ∧
      ∫ y, Ψ (ζ, y) ∂ν ≤ C_G * (G_V ^ 2 + σ ^ 2) := fun ζ ↦ by
    by_cases hζ : ζ ∈ E_good
    · have heq : (fun y ↦ Ψ (ζ, y)) =
          fun y ↦ C_G * ‖valGradEst (stocInnerTraj gradEst η T θ_start w ζ T) y‖ ^ 2 := by
        ext y; exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨hζ, trivial⟩) _
      rw [heq]; refine ⟨(integrable_norm_gradEst_sq hval_oracle _).const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_norm_gradEst_sq_le hval_oracle (hGV_on _ (hmem_of_good hζ le_rfl))).1
        (by dsimp only [C_G]; positivity)
    · have heq : (fun y ↦ Ψ (ζ, y)) = fun _ ↦ 0 := funext fun y ↦ by
        dsimp only [Ψ]
        exact Set.indicator_of_notMem (fun (h : (ζ, y) ∈ E_good ×ˢ univ) ↦ hζ h.1) _
      rw [heq]; exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
  have hΨ_int : Integrable Ψ (roundMeasure ν T) := by
    rw [roundMeasure_def, integrable_prod_iff hΨ_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ζ ↦ (hΨ_slice ζ).1, ?_⟩
    refine (integrable_const (C_G * (G_V ^ 2 + σ ^ 2))).mono'
      (hΨ_meas.norm.integral_prod_right').aestronglyMeasurable (Eventually.of_forall fun ζ ↦ ?_)
    have hnn : ∀ y, 0 ≤ Ψ (ζ, y) := fun _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (hnn y))]
    exact (hΨ_slice ζ).2
  have hΨ_le : ∫ s, Ψ s ∂(roundMeasure ν T) ≤
      2 * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2) / μ_hat ^ 2 := by
    rw [roundMeasure_def, integral_prod Ψ (roundMeasure_def ν T ▸ hΨ_int)]
    have hint_in : Integrable (fun ζ ↦ ∫ y, Ψ (ζ, y) ∂ν) (Measure.pi fun _ : Fin T ↦ ν) :=
      (integrable_const (C_G * (G_V ^ 2 + σ ^ 2))).mono'
        (hΨ_meas.integral_prod_right').aestronglyMeasurable (Eventually.of_forall fun ζ ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ indicator_nonneg
            (fun _ _ ↦ by positivity) _)]; exact (hΨ_slice ζ).2)
    refine (integral_mono hint_in (integrable_const _) fun ζ ↦ (hΨ_slice ζ).2).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; dsimp only [C_G]; ring
  have hg_s_meas : StronglyMeasurable
      (fun s ↦ ‖stocHypergrad H_approx gradEst valGradEst η T θ_start w s‖ ^ 2) :=
    (((measurable_stocHypergrad_fixed H_approx hg_meas (oracle_meas hval_oracle) η T θ_start
      hw).norm).pow_const 2).stronglyMeasurable
  have hae_le : ∀ᵐ s ∂(roundMeasure ν T),
      ‖stocHypergrad H_approx gradEst valGradEst η T θ_start w s‖ ^ 2 ≤ Ψ s := by
    rw [roundMeasure_def]
    have hprod_ae : ∀ᵐ s ∂((Measure.pi fun _ : Fin T ↦ ν).prod ν), s ∈ E_good ×ˢ univ :=
      (Measure.ae_prod_iff_ae_ae (hE_meas.prod MeasurableSet.univ)).mpr
        (hE_ae.mono fun _ hζ ↦ Eventually.of_forall fun _ ↦ ⟨hζ, trivial⟩)
    refine hprod_ae.mono fun s hs ↦ ?_
    dsimp only [Ψ]; rw [indicator_of_mem hs]
    set v := valGradEst (stocInnerTraj gradEst η T θ_start w s.1 T) s.2
    have hnorm : ‖stocHypergrad H_approx gradEst valGradEst η T θ_start w s‖ ≤
        ‖v‖ * ((G + σ) / μ_hat) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      rw [Real.norm_eq_abs, stocHypergrad_apply, abs_mul, abs_neg, abs_of_nonneg hη0]
      exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v _) hη0).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left (hu_le hs.1 le_rfl j) (norm_nonneg v))
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by rw [mul_pow, div_pow])
    have hGσ : (G + σ) ^ 2 ≤ 2 * (G ^ 2 + σ ^ 2) := by nlinarith [sq_nonneg (G - σ)]
    exact hsq.trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hGσ (sq_nonneg μ_hat)) (sq_nonneg ‖v‖)).trans_eq
      (by dsimp only [C_G]; ring))
  have hg_int := hΨ_int.mono' hg_s_meas.aestronglyMeasurable
    (hae_le.mono fun _ hs ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs)
  exact ⟨hg_int, (integral_mono_ae hg_int hΨ_int hae_le).trans hΨ_le⟩

/-- Under `HasAlmostSureNoiseBound` on the inner oracles and `IsUnbiasedBoundedVarOracle` on the
validation oracle, the second moment of `stocHypergrad` at round $k$ is at most
$2 (G^2 + \sigma^2) (G_{\mathrm{V}}^2 + \sigma^2) / \widehat{\mu}^2$. -/
theorem integral_norm_stocHypergrad_sq_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L D μ_hat L_hat δ G G_V σ η α : ℝ} {T : ℕ}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    {gradEst : Fin m → E → Z → E} {valGradEst : E → Z → E} {ξ : ℕ → Ω → (Fin T → Z) × Z}
    (hcurv : HasDomainCurvature μ L ℓ) (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hval_oracle : IsUnbiasedBoundedVarOracle ν σ valLoss valGradEst)
    (hiid : IsIIDRoundSeq ν T P ξ) (hm : 0 < m) (hT : 0 < T) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) (θ₀ : E)
    (hG : ∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V valLoss)
    (hη_low : Real.log 9 / (μ * (T : ℝ)) ≤ η) (hη_hat : η ≤ 1 / L_hat)
    (hη_curv : η ≤ μ / L ^ 2) (k : ℕ) :
    Integrable (fun ω ↦ ‖stocHypergrad H_approx gradEst valGradEst η T
        (alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k 0 ω)
        (alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω)
        (ξ k ω)‖ ^ 2) P ∧
      ∫ ω, ‖stocHypergrad H_approx gradEst valGradEst η T
          (alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k 0 ω)
          (alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω)
          (ξ k ω)‖ ^ 2 ∂P ≤
        2 * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2) / μ_hat ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hz : ∀ ω, ‖stocHypergrad H_approx gradEst valGradEst η T
        (alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k 0 ω)
        (alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω)
        (ξ k ω)‖ ^ 2 = 0 := fun ω ↦ by
      have hg0 : stocHypergrad H_approx gradEst valGradEst η T
          (alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k 0 ω)
          (alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω)
          (ξ k ω) = 0 := by
        ext j; rw [stocHypergrad_apply, Subsingleton.elim (valGradEst _ _) (0 : E),
          inner_zero_left, mul_zero]; rfl
      rw [hg0, norm_zero]; norm_num
    simp_rw [hz]; exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
  · obtain ⟨hμ, _, _⟩ := hasDomainCurvature_iff.mp hcurv
    have hη0 : 0 ≤ η :=
      (div_pos (Real.log_pos (by norm_num)) (mul_pos hμ (Nat.cast_pos.mpr hT))).le.trans hη_low
    have hθStar_m : Measurable (fun w : simplexSet m ↦ thetaStar ℓ w.1) :=
      (continuousOn_iff_continuous_domRestrict.mp fun w hw ↦
        (differentiableAt_thetaStar hcurv hw).continuousAt.continuousWithinAt).measurable
    let Good : Set (E × simplexSet m) :=
      {st | ‖st.1 - thetaStar ℓ st.2.1‖ ≤ 2 / 3 * stocTubeRadius ℓ μ L D σ θ₀}
    have hGood : MeasurableSet Good :=
      (measurable_fst.sub (hθStar_m.comp measurable_snd)).norm measurableSet_Iic
    have hgood := ae_alg3State_dist_le (η := η) (α := α) hcurv horacle has_noise
      (oracle_meas hval_oracle) hH_meas hiid hm hT hD hdist hη_low hη_curv θ₀ k
    let Φ : (E × simplexSet m) × ((Fin T → Z) × Z) → ℝ :=
      fun p ↦ ‖stocHypergrad H_approx gradEst valGradEst η T p.1.1 p.1.2.1 p.2‖ ^ 2
    have hΦ_meas : StronglyMeasurable Φ :=
      (((measurable_stocHypergrad_sub hH_meas (fun j ↦ oracle_meas (horacle j))
        (oracle_meas hval_oracle) η T).norm).pow_const 2).stronglyMeasurable
    set C := 2 * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2) / μ_hat ^ 2
    have hstep := fun (st : E × simplexSet m) (hst : st ∈ Good) ↦
      round_stocHypergrad_sq_le (T := T) hcurv hhess horacle has_noise hval_oracle hD θ₀ hG hGV
        hη0 hη_hat hη_curv st.2.2 hst
    obtain ⟨hint, hle⟩ := integral_alg3_round_ae_le horacle (oracle_meas hval_oracle) hH_meas hiid
      hm θ₀ k hGood hgood hΦ_meas (fun st hst ↦ (hstep st hst).1) measurable_const
      (integrable_const C) (integrable_const C)
      (fun st hst ↦ by
        simpa only [show (fun s ↦ |Φ (st, s)|) = fun s ↦ Φ (st, s) by
          ext; exact abs_of_nonneg (sq_nonneg _)] using (hstep st hst).2)
      (fun st hst ↦ (hstep st hst).2)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    exact ⟨hint.congr (Eventually.of_forall fun ω ↦ by simp only [Φ, alg3State_def]),
      by simpa only [Φ, alg3State_def] using hle⟩

end Bounds
end Papers.arxiv_2602_19510
