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
public import Papers.arxiv_2602_19510.DeterministicConvergence
public import Papers.arxiv_2602_19510.StochasticOracles
public import Papers.arxiv_2602_19510.StochasticTrajectories
public import Papers.arxiv_2602_19510.StochasticBounds
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Mirror-Descent Regret and Round Hypergradient Bias Bounds

Expected entropic mirror-descent regret under bounded second moments,
Neumann-series and simplex measurability of the true hypergradient, and single-round expected
hypergradient bias decomposition `(A)+(B)+(C)`
from Appendix D of `arXiv:2602.19510v1`.

## Main declarations
* `Papers.arxiv_2602_19510.stochastic_mirror_descent_regret_le` — expected mirror-descent
  regret (`main.tex:1410-1413`).
* `Papers.arxiv_2602_19510.hasSum_coordGrad_of_le`, `measurable_coordGrad_simplex`,
  `Papers.arxiv_2602_19510.round_coordGrad_bias_le` — single-round expected hypergradient bias
  bound.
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
private lemma oracle_mean {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) : ∫ ζ, g θ ζ ∂ν = ∇ f θ :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.1 θ
private lemma oracle_var_le {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) :
    ∫ ζ, ‖g θ ζ - ∇ f θ‖ ^ 2 ∂ν ≤ σ ^ 2 :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.2.2 θ
end OracleAccessors

/-- Expected entropic mirror-descent regret bound under $\mathbb{E}[\|g_k\|_\infty^2] \le
G_{\max}^2$ (`main.tex:1410-1413`). -/
theorem stochastic_mirror_descent_regret_le {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : 0 < m) {α G_max : ℝ} (hα : 0 < α)
    {wSeq gSeq : ℕ → Ω → Fin m → ℝ} (hw₀ : ∀ ω, wSeq 0 ω = uniformWeights m)
    (hstep : ∀ k ω, wSeq (k + 1) ω = mirrorStep α (wSeq k ω) (gSeq k ω))
    (hg_meas : ∀ k < K, Measurable (gSeq k))
    (hsq_int : ∀ k < K, Integrable (fun ω ↦ ‖gSeq k ω‖ ^ 2) P)
    (hsq_le : ∀ k < K, ∫ ω, ‖gSeq k ω‖ ^ 2 ∂P ≤ G_max ^ 2)
    {wStar : Fin m → ℝ} (hwStar : wStar ∈ simplexSet m) :
    (∀ k < K, Integrable (fun ω ↦ ∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) P) ∧
      ∑ k ∈ Finset.range K, ∫ ω, (∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) ∂P ≤
        Real.log m / α + (K : ℝ) * α * G_max ^ 2 / 2 := by
  have hw_mem : ∀ k ω, wSeq k ω ∈ simplexSet m := fun k ω ↦ by
    induction k with
    | zero => rw [hw₀ ω]; exact uniformWeights_mem_simplexSet hm
    | succ r ih => rw [hstep r ω]; exact mirrorStep_mem_simplexSet α ih _
  have hw_meas : ∀ k ≤ K, Measurable (wSeq k) := fun k hk ↦ by
    induction k with
    | zero => rw [show wSeq 0 = fun _ ↦ uniformWeights m from funext hw₀]; exact measurable_const
    | succ r ih =>
      have hmr := ih (Nat.lt_of_succ_le hk).le; have hgr := hg_meas r (Nat.lt_of_succ_le hk)
      refine measurable_pi_iff.mpr fun j ↦ ?_
      rw [show (fun ω ↦ wSeq (r + 1) ω j) = fun ω ↦ mirrorStep α (wSeq r ω) (gSeq r ω) j from
        funext fun ω ↦ congr_fun (hstep r ω) j]; simp only [mirrorStep_apply]
      have h1 : ∀ s : Fin m, Measurable (fun ω ↦ wSeq r ω s) :=
        fun s ↦ (measurable_pi_apply s).comp hmr
      have h2 : ∀ s : Fin m, Measurable (fun ω ↦ gSeq r ω s) :=
        fun s ↦ (measurable_pi_apply s).comp hgr
      fun_prop
  have hint_k : ∀ k < K, Integrable
      (fun ω ↦ ∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) P := fun k hk ↦ by
    have hm_k : Measurable (fun ω ↦ ∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp (hg_meas k hk)).mul
          (((measurable_pi_apply j).comp (hw_meas k hk.le)).sub measurable_const)
    refine ((integrable_const 1).add (hsq_int k hk)).mono' hm_k.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hsum1 : ∑ j : Fin m, |gSeq k ω j * (wSeq k ω j - wStar j)| ≤
        ∑ j : Fin m, ‖gSeq k ω‖ * |wSeq k ω j - wStar j| := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right
        (Real.norm_eq_abs (gSeq k ω j) ▸ norm_le_pi_norm (gSeq k ω) j) (abs_nonneg _)
    have hsum2 : ∑ j : Fin m, ‖gSeq k ω‖ * |wSeq k ω j - wStar j| ≤ 2 * ‖gSeq k ω‖ := by
      rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left
        (simplex_l1_sub_le_two (hw_mem k ω) hwStar) (norm_nonneg _)).trans_eq (mul_comm _ 2)
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (hsum1.trans hsum2)
    nlinarith [sq_nonneg (‖gSeq k ω‖ - 1)]
  refine ⟨hint_k, ?_⟩
  have hsum_int := integrable_finsetSum (Finset.range K)
    (f := fun k ω ↦ ∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j))
    fun k hk ↦ hint_k k (Finset.mem_range.mp hk)
  have hsq_sum_int := integrable_finsetSum (Finset.range K)
    (f := fun k ω ↦ ‖gSeq k ω‖ ^ 2) fun k hk ↦ hsq_int k (Finset.mem_range.mp hk)
  rw [← integral_finsetSum (Finset.range K)
    (f := fun k ω ↦ ∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j))
    fun k hk ↦ hint_k k (Finset.mem_range.mp hk)]
  have hmono := integral_mono hsum_int ((integrable_const _).add (hsq_sum_int.const_mul _)) fun ω ↦
    mirrorStep_regret_le_sum_norm_sq hm hα (hw₀ ω) (fun k ↦ hstep k ω) hwStar K
  rw [integral_add' (integrable_const _) (hsq_sum_int.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, integral_finsetSum (Finset.range K)
      (f := fun k ω ↦ ‖gSeq k ω‖ ^ 2) fun k hk ↦ hsq_int k (Finset.mem_range.mp hk)] at hmono
  have hsq_sum : ∑ k ∈ Finset.range K, ∫ ω, ‖gSeq k ω‖ ^ 2 ∂P ≤ (K : ℝ) * G_max ^ 2 :=
    (Finset.sum_le_sum fun k hk ↦ hsq_le k (Finset.mem_range.mp hk)).trans_eq (by simp)
  linarith [mul_le_mul_of_nonneg_left hsq_sum (half_pos hα).le]

private lemma mul_sum_pow_one_sub_le_one {a : ℝ} (ha : 0 ≤ 1 - a) (n : ℕ) :
    a * ∑ i ∈ Finset.range n, (1 - a) ^ i ≤ 1 := by
  have heq : ∀ k : ℕ, a * ∑ i ∈ Finset.range k, (1 - a) ^ i = 1 - (1 - a) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [heq]; linarith [pow_nonneg ha n]

private lemma sq_mul_sum_mul_pow_one_sub_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : 0 ≤ 1 - a) (n : ℕ) :
    a ^ 2 * ∑ i ∈ Finset.range n, (i : ℝ) * (1 - a) ^ (i - 1) ≤ 1 := by
  have heq : ∀ k : ℕ, a ^ 2 * ∑ i ∈ Finset.range k, (i : ℝ) * (1 - a) ^ (i - 1) =
      1 - (1 - a) ^ k - (k : ℝ) * a * (1 - a) ^ (k - 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rcases m with _ | m
      · simp
      · rw [Finset.sum_range_succ, mul_add, ih]; simp only [Nat.add_sub_cancel]
        rw [pow_succ (1 - a) (m + 1), pow_succ (1 - a) m]; push_cast; ring
  rw [heq]; linarith [pow_nonneg ha1 n,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ha0) (pow_nonneg ha1 (n - 1))]

section Bias
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : Type*} [MeasurableSpace Z]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Neumann-series `HasSum` expansion for `coordGrad (outerObj ℓ valLoss) w j` whenever
$0 < \eta \le \mu / L^2$. -/
lemma hasSum_coordGrad_of_le [Nontrivial E] {m : ℕ} {μ L L_V η : ℝ}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss) {w : Fin m → ℝ} (hw : w ∈ simplexSet m)
    (hη0 : 0 < η) (hη_curv : η ≤ μ / L ^ 2) (j : Fin m) :
    HasSum (fun i : ℕ ↦ -η * ⟪∇ valLoss (thetaStar ℓ w),
        (((1 : E →L[ℝ] E) - η • exactOptHessian ℓ w) ^ i) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ)
      (coordGrad (outerObj ℓ valLoss) w j) := by
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨_, hηL⟩ := one_sub_mul_mu_nonneg hcurv hw hη0.le hη_curv
  set H := exactOptHessian ℓ w
  have hnorm : ‖(1 : E →L[ℝ] E) - η • H‖ < 1 :=
    (norm_one_sub_smul_le_of_nontrivial (smul_one_le_exactOptHessian hcurv hw)
      (exactOptHessian_le_smul_one hcurv hw) hL hη0.le hηL).trans_lt (by linarith [mul_pos hη0 hμ])
  have hgeom := hasSum_geom_series_inverse ((1 : E →L[ℝ] E) - η • H) hnorm
  rw [sub_sub_cancel 1 (η • H)] at hgeom; obtain ⟨u, hu⟩ := isUnit_exactOptHessian hcurv hw
  let uη : (E →L[ℝ] E)ˣ := ⟨η • (u : E →L[ℝ] E), η⁻¹ • (↑u⁻¹ : E →L[ℝ] E),
    by simp [smul_smul, inv_mul_cancel₀ hη0.ne'], by simp [smul_smul, mul_inv_cancel₀ hη0.ne']⟩
  have hinv_smul : η • (η • H)⁻¹ʳ = H⁻¹ʳ := by
    dsimp only [H]; rw [← hu, show (η • (u : E →L[ℝ] E))⁻¹ʳ = η⁻¹ • (↑u⁻¹ : E →L[ℝ] E) from
      Ring.inverse_unit uη, Ring.inverse_unit, smul_smul, mul_inv_cancel₀ hη0.ne', one_smul]
  set ev : (E →L[ℝ] E) →L[ℝ] ℝ := -(innerSL ℝ (∇ valLoss (thetaStar ℓ w))).comp
    (ContinuousLinearMap.apply ℝ E (∇ (ℓ j) (thetaStar ℓ w)))
  rw [coordGrad_outerObj hcurv hval hw j, ← hinv_smul]
  refine (ev.hasSum (hgeom.const_smul η)).congr_fun fun i ↦ ?_
  simp only [ev, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    smul_apply, innerSL_apply_apply, real_inner_smul_right]; ring

/-- Measurability of `w ↦ coordGrad (outerObj ℓ valLoss) w.1 j` on `simplexSet m`. -/
lemma measurable_coordGrad_simplex [Nontrivial E] {m : ℕ} {μ L L_V : ℝ}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss) (j : Fin m) :
    Measurable (fun w : simplexSet m ↦ coordGrad (outerObj ℓ valLoss) w.1 j) := by
  obtain ⟨hμ, hL, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  set η₀ := μ / L ^ 2; have hη0 : 0 < η₀ := by positivity
  have hθ_m : Measurable (fun w : simplexSet m ↦ thetaStar ℓ w.1) :=
    (continuousOn_iff_continuous_domRestrict.mp fun w hw ↦
      (differentiableAt_thetaStar hcurv hw).continuousAt.continuousWithinAt).measurable
  have hH_m := (stronglyMeasurable_exactOptHessian hcurv).measurable
  have hpow_m : ∀ i : ℕ, Measurable (fun w : simplexSet m ↦
      (((1 : E →L[ℝ] E) - η₀ • exactOptHessian ℓ w.1) ^ i) (∇ (ℓ j) (thetaStar ℓ w.1))) := by
    intro i; induction i with
    | zero =>
      simpa only [pow_zero, one_apply_eq_self, Function.comp_def] using
        (continuous_of_hasLipschitzGrad (hdom j).2.2).measurable.comp hθ_m
    | succ r ih =>
      have heq : (fun w : simplexSet m ↦ (((1 : E →L[ℝ] E) - η₀ • exactOptHessian ℓ w.1) ^
          (r + 1)) (∇ (ℓ j) (thetaStar ℓ w.1))) = fun w ↦ (((1 : E →L[ℝ] E) -
          η₀ • exactOptHessian ℓ w.1) ^ r) (∇ (ℓ j) (thetaStar ℓ w.1)) - η₀ • exactOptHessian ℓ
          w.1 ((((1 : E →L[ℝ] E) - η₀ • exactOptHessian ℓ w.1) ^ r)
            (∇ (ℓ j) (thetaStar ℓ w.1))) := by
        ext w; rw [pow_succ']
        change ((1 : E →L[ℝ] E) - η₀ • exactOptHessian ℓ w.1)
          ((((1 : E →L[ℝ] E) - η₀ • exactOptHessian ℓ w.1) ^ r) (∇ (ℓ j) (thetaStar ℓ w.1))) =
          (((1 : E →L[ℝ] E) - η₀ • exactOptHessian ℓ w.1) ^ r) (∇ (ℓ j) (thetaStar ℓ w.1)) -
            η₀ • exactOptHessian ℓ w.1 ((((1 : E →L[ℝ] E) - η₀ • exactOptHessian ℓ w.1) ^ r)
              (∇ (ℓ j) (thetaStar ℓ w.1)))
        rw [sub_apply, one_apply_eq_self, smul_apply]
      rw [heq]; exact ih.sub (measurable_const.smul (hH_m.comp (measurable_id.prodMk ih)))
  have hterm_m : ∀ i : ℕ, Measurable (fun w : simplexSet m ↦ -η₀ * ⟪∇ valLoss (thetaStar ℓ w.1),
      (((1 : E →L[ℝ] E) - η₀ • exactOptHessian ℓ w.1) ^ i) (∇ (ℓ j) (thetaStar ℓ w.1))⟫_ℝ) :=
    fun i ↦ measurable_const.mul (continuous_inner.measurable.comp
      (((continuous_of_hasLipschitzGrad (hasValLossSmoothness_iff.mp hval).2.2).measurable.comp
        hθ_m).prodMk (hpow_m i)))
  exact measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun i _ ↦ hterm_m i)
    (tendsto_pi_nhds.mpr fun w ↦
      (hasSum_coordGrad_of_le hcurv hval w.2 hη0 le_rfl j).tendsto_sum_nat)

private lemma round_coordGrad_bias_A_le [Nontrivial E] {m : ℕ} {ν : Measure Z}
    [IsProbabilityMeasure ν] {μ L μ_hat L_hat δ L_V G σ η : ℝ} {T : ℕ} {S : Set E}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    {gradEst : Fin m → E → Z → E} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (horacle : ∀ j', IsUnbiasedBoundedVarOracle ν σ (ℓ j') (gradEst j'))
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {θ_start : E}
    (hae_S : ∀ r ≤ T, ∀ᵐ ζ ∂(Measure.pi fun _ : Fin T ↦ ν),
      stocInnerTraj gradEst η T θ_start w ζ r ∈ S)
    {j : Fin m} (hG : HasGradNormBoundOn S G (ℓ j)) (hη0 : 0 < η) (hη_hat : η ≤ 1 / L_hat)
    (hη_curv : η ≤ μ / L ^ 2) (i : Fin T) :
    Integrable (fun ζ ↦ ⟪∇ valLoss (stocInnerTraj gradEst η T θ_start w ζ T) -
        ∇ valLoss (thetaStar ℓ w), (((1 : E →L[ℝ] E) - η • H_approx w) ^ (i : ℕ))
          (gradEst j (stocInnerTraj gradEst η T θ_start w ζ (T - 1 - (i : ℕ)))
            (ζ ⟨T - 1 - (i : ℕ), by omega⟩))⟫_ℝ) (Measure.pi fun _ : Fin T ↦ ν) ∧
      |∫ ζ, ⟪∇ valLoss (stocInnerTraj gradEst η T θ_start w ζ T) -
          ∇ valLoss (thetaStar ℓ w), (((1 : E →L[ℝ] E) - η • H_approx w) ^ (i : ℕ))
            (gradEst j (stocInnerTraj gradEst η T θ_start w ζ (T - 1 - (i : ℕ)))
              (ζ ⟨T - 1 - (i : ℕ), by omega⟩))⟫_ℝ ∂(Measure.pi fun _ : Fin T ↦ ν)| ≤
        L_V * Real.sqrt (G ^ 2 + σ ^ 2) * (1 - η * μ_hat) ^ (i : ℕ) *
            (1 - η * μ / 2) ^ T * ‖θ_start - thetaStar ℓ w‖ +
          Real.sqrt η * σ * L_V * Real.sqrt (G ^ 2 + σ ^ 2) / Real.sqrt μ *
            (1 - η * μ_hat) ^ (i : ℕ) := by
  obtain ⟨_, _, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨hLV0, _, hLV_lip⟩ := hasValLossSmoothness_iff.mp hval
  have hg_meas := fun j' ↦ oracle_meas (horacle j')
  set r := T - 1 - (i : ℕ); have hr_lt : r < T := by omega
  set μ_pi := Measure.pi fun _ : Fin T ↦ ν
  set P_op : E →L[ℝ] E := 1 - η • H_approx w
  have hθT_m := measurable_stocInnerTraj hg_meas η θ_start w (le_rfl : T ≤ T)
  have hθr_m := measurable_stocInnerTraj hg_meas η θ_start w hr_lt.le
  let ge : (Fin T → Z) → E :=
    fun ζ ↦ gradEst j (stocInnerTraj gradEst η T θ_start w ζ r) (ζ ⟨r, hr_lt⟩)
  have hge_m : Measurable ge :=
    (hg_meas j).measurable.comp (hθr_m.prodMk (measurable_pi_apply (⟨r, hr_lt⟩ : Fin T)))
  let fA : (Fin T → Z) → ℝ := fun ζ ↦
    ⟪∇ valLoss (stocInnerTraj gradEst η T θ_start w ζ T) - ∇ valLoss (thetaStar ℓ w),
      (P_op ^ (i : ℕ)) (ge ζ)⟫_ℝ
  have hfA_m : Measurable fA := continuous_inner.measurable.comp
    ((((continuous_of_hasLipschitzGrad hLV_lip).measurable.comp hθT_m).sub
      measurable_const).prodMk ((P_op ^ (i : ℕ)).continuous.measurable.comp hge_m))
  obtain ⟨hsqT, _⟩ :=
    integrable_and_sq_stocInnerTraj hcurv horacle hw hη0.le hη_curv θ_start (le_rfl : T ≤ T)
  obtain ⟨hge2, _⟩ :=
    integrable_gradEst_comp_sq hcurv horacle (hdom j).2.2 (horacle j) hw hη0.le hη_curv θ_start
      hr_lt
  obtain ⟨hprod, _⟩ := cs_integral_mul_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (hθT_m.sub measurable_const).norm.aestronglyMeasurable hge_m.norm.aestronglyMeasurable
    hsqT hge2
  have hfA_int : Integrable fA μ_pi := (hprod.const_mul (L_V * ‖P_op ^ (i : ℕ)‖)).mono'
    hfA_m.aestronglyMeasurable (Eventually.of_forall fun ζ ↦ by
      rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ?_
      have h1 := mul_le_mul (hLV_lip.lipschitz (stocInnerTraj gradEst η T θ_start w ζ T)
        (thetaStar ℓ w)) (le_opNorm (P_op ^ (i : ℕ)) (ge ζ)) (norm_nonneg _)
        (mul_nonneg hLV0 (norm_nonneg _))
      exact h1.trans_eq (by simp only [Pi.sub_apply]; ring))
  refine ⟨hfA_int, abs_integral_le_integral_abs.trans ?_⟩
  rw [← integral_fst_roundMeasure hfA_int.abs]
  exact lem3_ii_second_bound hcurv hval hhess horacle hw (hae_S r hr_lt.le) hG hη0.le hη_hat
    hη_curv i.isLt

private lemma round_coordGrad_bias_B_le [Nontrivial E] {m : ℕ} {ν : Measure Z}
    [IsProbabilityMeasure ν] {μ L μ_hat L_hat δ G G_V σ η : ℝ} {T : ℕ} {S : Set E}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    {gradEst : Fin m → E → Z → E} (hcurv : HasDomainCurvature μ L ℓ)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (horacle : ∀ j', IsUnbiasedBoundedVarOracle ν σ (ℓ j') (gradEst j'))
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) (hθStar_S : thetaStar ℓ w ∈ S) {θ_start : E}
    (hae_S : ∀ r ≤ T, ∀ᵐ ζ ∂(Measure.pi fun _ : Fin T ↦ ν),
      stocInnerTraj gradEst η T θ_start w ζ r ∈ S)
    {j : Fin m} (hG : HasGradNormBoundOn S G (ℓ j)) (hGV : HasGradNormBoundOn S G_V valLoss)
    (hη0 : 0 < η) (hη_hat : η ≤ 1 / L_hat) (hη_curv : η ≤ μ / L ^ 2) (i : Fin T) :
    Integrable (fun ζ ↦
        ⟪∇ valLoss (thetaStar ℓ w), (((1 : E →L[ℝ] E) - η • H_approx w) ^ (i : ℕ))
          (gradEst j (stocInnerTraj gradEst η T θ_start w ζ (T - 1 - (i : ℕ)))
            (ζ ⟨T - 1 - (i : ℕ), by omega⟩))⟫_ℝ -
        ⟪∇ valLoss (thetaStar ℓ w),
          (((1 : E →L[ℝ] E) - η • exactOptHessian ℓ w) ^ (i : ℕ))
            (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ) (Measure.pi fun _ : Fin T ↦ ν) ∧
      |∫ ζ, (⟪∇ valLoss (thetaStar ℓ w), (((1 : E →L[ℝ] E) - η • H_approx w) ^ (i : ℕ))
            (gradEst j (stocInnerTraj gradEst η T θ_start w ζ (T - 1 - (i : ℕ)))
              (ζ ⟨T - 1 - (i : ℕ), by omega⟩))⟫_ℝ -
          ⟪∇ valLoss (thetaStar ℓ w),
            (((1 : E →L[ℝ] E) - η • exactOptHessian ℓ w) ^ (i : ℕ))
              (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ) ∂(Measure.pi fun _ : Fin T ↦ ν)| ≤
        η * δ * G_V * G * ((i : ℕ) : ℝ) * (1 - η * min μ μ_hat) ^ ((i : ℕ) - 1) +
          L * G_V * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ +
          Real.sqrt η * σ * L * G_V / Real.sqrt μ * (1 - η * μ) ^ (i : ℕ) := by
  obtain ⟨_, _, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  have hσ0 := oracle_nonneg (horacle j); have hg_meas := fun j' ↦ oracle_meas (horacle j')
  set r := T - 1 - (i : ℕ); have hr_lt : r < T := by omega
  set μ_pi := Measure.pi fun _ : Fin T ↦ ν
  set P_op : E →L[ℝ] E := 1 - η • H_approx w; set Q_op : E →L[ℝ] E := 1 - η • exactOptHessian ℓ w
  set cStar : ℝ := ⟪∇ valLoss (thetaStar ℓ w), (Q_op ^ (i : ℕ)) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ
  have hθr_m := measurable_stocInnerTraj hg_meas η θ_start w hr_lt.le
  obtain ⟨hsqr, _⟩ :=
    integrable_and_sq_stocInnerTraj hcurv horacle hw hη0.le hη_curv θ_start hr_lt.le
  set evP : E →L[ℝ] ℝ := (innerSL ℝ (∇ valLoss (thetaStar ℓ w))).comp (P_op ^ (i : ℕ))
  let ΦB : E × Z → ℝ := fun p ↦ evP (gradEst j p.1 p.2)
  have hΦB_m : StronglyMeasurable ΦB :=
    (evP.continuous.measurable.comp (hg_meas j).measurable).stronglyMeasurable
  let MB : E → ℝ := fun θ ↦ ‖evP‖ *
    (1 + σ ^ 2 + 2 * ‖∇ (ℓ j) (thetaStar ℓ w)‖ ^ 2 + 2 * L ^ 2 * ‖θ - thetaStar ℓ w‖ ^ 2)
  have hΦB_le : ∀ θ : E, ∫ y, ‖ΦB (θ, y)‖ ∂ν ≤ MB θ := fun θ ↦ by
    have hdom_y : Integrable (fun y ↦ ‖evP‖ * (1 + ‖gradEst j θ y‖ ^ 2)) ν :=
      ((integrable_const 1).add (integrable_norm_gradEst_sq (horacle j) θ)).const_mul ‖evP‖
    have hpt : ∀ y : Z, ‖ΦB (θ, y)‖ ≤ ‖evP‖ * (1 + ‖gradEst j θ y‖ ^ 2) := fun y ↦
      (le_opNorm evP (gradEst j θ y)).trans (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (‖gradEst j θ y‖ - 1)]) (norm_nonneg evP))
    have hint := (integral_mono (evP.integrable_comp (oracle_int (horacle j) θ)).norm hdom_y hpt)
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ))
      (integrable_norm_gradEst_sq (horacle j) θ), integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_norm_gradEst_sq_eq (horacle j) θ] at hint
    have hl := (hdom j).2.2.lipschitz θ (thetaStar ℓ w)
    have hgn : ‖∇ (ℓ j) θ‖ ≤ ‖∇ (ℓ j) (thetaStar ℓ w)‖ + L * ‖θ - thetaStar ℓ w‖ := by
      linarith [norm_sub_norm_le (∇ (ℓ j) θ) (∇ (ℓ j) (thetaStar ℓ w))]
    refine hint.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg evP))
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hgn 2, oracle_var_le (horacle j) θ,
      sq_nonneg (‖∇ (ℓ j) (thetaStar ℓ w)‖ - L * ‖θ - thetaStar ℓ w‖)]
  obtain ⟨hfB1_int, hfB1_eq⟩ := integral_of_indepFun
    (indepFun_stocInnerTraj_eval hg_meas η θ_start w hr_lt) hθr_m
    (measurable_pi_apply (⟨r, hr_lt⟩ : Fin T))
    ((measurePreserving_eval (fun _ : Fin T ↦ ν) (⟨r, hr_lt⟩ : Fin T)).map_eq) hΦB_m
    (fun θ ↦ evP.integrable_comp (oracle_int (horacle j) θ)) (by fun_prop)
    (((integrable_const _).add (hsqr.const_mul _)).const_mul _) hΦB_le
  have hmean_θ : ∀ θ : E, ∫ y, ΦB (θ, y) ∂ν =
      ⟪∇ valLoss (thetaStar ℓ w), (P_op ^ (i : ℕ)) (∇ (ℓ j) θ)⟫_ℝ := fun θ ↦ by
    dsimp only [ΦB]; rw [evP.integral_comp_comm (oracle_int (horacle j) θ),
      oracle_mean (horacle j) θ]; rfl
  let fB_det : (Fin T → Z) → ℝ := fun ζ ↦ ⟪∇ valLoss (thetaStar ℓ w),
    (P_op ^ (i : ℕ)) (∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ r)) -
      (Q_op ^ (i : ℕ)) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ
  have hfBdet_eq : ∀ ζ, evP (∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ r)) - cStar =
      fB_det ζ := fun ζ ↦ by
    simp only [evP, fB_det, cStar, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      inner_sub_right]
  have hdet_m : Measurable fB_det := continuous_inner.measurable.comp
    (measurable_const.prodMk (((P_op ^ (i : ℕ)).continuous.measurable.comp
      ((continuous_of_hasLipschitzGrad (hdom j).2.2).measurable.comp hθr_m)).sub
        measurable_const))
  have hdist_int := (integral_le_sqrt_integral_sq (fun _ ↦ norm_nonneg _)
    (hθr_m.sub measurable_const).norm.aestronglyMeasurable hsqr).1
  have hdet_int : Integrable fB_det μ_pi :=
    ((integrable_const (‖evP‖ * ‖∇ (ℓ j) (thetaStar ℓ w)‖ + |cStar|)).add
      (hdist_int.const_mul (‖evP‖ * L))).mono' hdet_m.aestronglyMeasurable
      (Eventually.of_forall fun ζ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, ← hfBdet_eq]
        set θ := stocInnerTraj gradEst η T θ_start w ζ r
        have hgn : ‖∇ (ℓ j) θ‖ ≤ ‖∇ (ℓ j) (thetaStar ℓ w)‖ + L * ‖θ - thetaStar ℓ w‖ := by
          linarith [(hdom j).2.2.lipschitz θ (thetaStar ℓ w),
            norm_sub_norm_le (∇ (ℓ j) θ) (∇ (ℓ j) (thetaStar ℓ w))]
        have h1 : |evP (∇ (ℓ j) θ) - cStar| ≤ ‖evP‖ * ‖∇ (ℓ j) θ‖ + |cStar| :=
          (abs_sub _ _).trans (add_le_add (Real.norm_eq_abs _ ▸ le_opNorm evP _) le_rfl)
        have h2 := mul_le_mul_of_nonneg_left hgn (norm_nonneg evP)
        linarith)
  have hfB1_int' : Integrable (fun ζ ↦ ⟪∇ valLoss (thetaStar ℓ w),
      (P_op ^ (i : ℕ)) (gradEst j (stocInnerTraj gradEst η T θ_start w ζ r)
        (ζ ⟨r, hr_lt⟩))⟫_ℝ) μ_pi := hfB1_int
  have hfB_sub_int : Integrable (fun ζ ↦ ⟪∇ valLoss (thetaStar ℓ w),
      (P_op ^ (i : ℕ)) (gradEst j (stocInnerTraj gradEst η T θ_start w ζ r)
        (ζ ⟨r, hr_lt⟩))⟫_ℝ - cStar) μ_pi := hfB1_int'.sub (integrable_const _)
  have hint_eq : ∫ ζ, (⟪∇ valLoss (thetaStar ℓ w),
      (P_op ^ (i : ℕ)) (gradEst j (stocInnerTraj gradEst η T θ_start w ζ r)
        (ζ ⟨r, hr_lt⟩))⟫_ℝ - cStar) ∂μ_pi = ∫ ζ, fB_det ζ ∂μ_pi := by
    rw [integral_sub hfB1_int' (integrable_const cStar)]
    change ∫ ζ, ΦB (stocInnerTraj gradEst η T θ_start w ζ r, ζ ⟨r, hr_lt⟩) ∂μ_pi - _ = _
    rw [hfB1_eq]; simp_rw [hmean_θ]
    have hsub_int : Integrable (fun ζ ↦
        ⟪∇ valLoss (thetaStar ℓ w),
          (P_op ^ (i : ℕ)) (∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ r))⟫_ℝ) μ_pi := by
      refine (hdet_int.add (integrable_const cStar)).congr (Eventually.of_forall fun ζ ↦ ?_)
      simp only [Pi.add_apply, ← hfBdet_eq, sub_add_cancel]; rfl
    change (∫ ζ, ⟪∇ valLoss (thetaStar ℓ w),
      (P_op ^ (i : ℕ)) (∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ r))⟫_ℝ ∂μ_pi) -
      ∫ _, cStar ∂μ_pi = _
    rw [← integral_sub hsub_int (integrable_const cStar)]
    exact integral_congr_ae (Eventually.of_forall hfBdet_eq)
  refine ⟨hfB_sub_int, ?_⟩; rw [hint_eq]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_fst_roundMeasure hdet_int.abs]
  exact lem3_ii_first_bound hcurv hhess horacle hw hθStar_S (hae_S r hr_lt.le) hG hGV hη0.le
    hη_hat hη_curv i.isLt

/-- Single-round coordinate hypergradient bias bound. -/
theorem round_coordGrad_bias_le [Nontrivial E] {m : ℕ} {ν : Measure Z}
    [IsProbabilityMeasure ν] {μ L D μ_hat L_hat δ L_V G G_V σ η : ℝ} {T : ℕ}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ}
    {H_approx : (Fin m → ℝ) → E →L[ℝ] E} {gradEst : Fin m → E → Z → E} {valGradEst : E → Z → E}
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hval_oracle : IsUnbiasedBoundedVarOracle ν σ valLoss valGradEst)
    (hT : 0 < T) (hD : 0 ≤ D) (θ₀ : E)
    (hG : ∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V valLoss)
    (hη0 : 0 < η) (hη_hat : η ≤ 1 / L_hat) (hη_curv : η ≤ μ / L ^ 2)
    {θ_start : E} {w : Fin m → ℝ} (hw : w ∈ simplexSet m)
    (hst : ‖θ_start - thetaStar ℓ w‖ ≤ 2 / 3 * stocTubeRadius ℓ μ L D σ θ₀) (j : Fin m) :
    |coordGrad (outerObj ℓ valLoss) w j -
        ∫ s, stocHypergrad H_approx gradEst valGradEst η T θ_start w s j ∂(roundMeasure ν T)| ≤
      (L * G_V * η * (T : ℝ) + L_V * Real.sqrt (G ^ 2 + σ ^ 2) / μ_hat) *
          (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ +
        G_V * G / μ * (1 - η * μ) ^ T +
        Real.sqrt η * σ * (L * G_V / (μ * Real.sqrt μ) +
          L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (Real.sqrt μ * μ_hat)) +
        δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2) := by
  obtain ⟨hμ, hL, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨hLV0, _, _⟩ := hasValLossSmoothness_iff.mp hval
  obtain ⟨hμ_hat, hL_hat, hδ0, hH_spec⟩ := isHessianApproximator_iff.mp hhess
  obtain ⟨hG0, hG_on⟩ := hasGradNormBoundOn_iff.mp (hG j)
  obtain ⟨hGV0, hGV_on⟩ := hasGradNormBoundOn_iff.mp hGV
  have hσ0 := oracle_nonneg (horacle j); have hg_meas := fun j' ↦ oracle_meas (horacle j')
  obtain ⟨h1_μ, hηL⟩ := one_sub_mul_mu_nonneg hcurv hw hη0.le hη_curv
  set R := stocTubeRadius ℓ μ L D σ θ₀; set S := trajectoryTube ℓ R
  have hR0 : 0 ≤ R := by
    dsimp only [R]; rw [stocTubeRadius_def]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (le_max_left _ _))
  have hθStar_S : thetaStar ℓ w ∈ S := mem_trajectoryTube_iff.mpr ⟨w, hw, by simpa using hR0⟩
  have hR_Bσ : (2 * L / μ + 1) * D + 2 * σ / μ ≤ R / 3 := by
    dsimp only [R]; rw [stocTubeRadius_def]
    linarith [le_max_right ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D + 2 * σ / μ)]
  have hae_S : ∀ r ≤ T, ∀ᵐ ζ ∂(Measure.pi fun _ : Fin T ↦ ν),
      stocInnerTraj gradEst η T θ_start w ζ r ∈ S := fun r hr ↦
    (ae_round_noise_le hcurv horacle has_noise η T θ_start w).mono fun ζ hζ ↦ by
      rw [mem_trajectoryTube_iff]; refine ⟨w, hw, ?_⟩
      have hq0 : 0 ≤ 1 - η * μ / 2 := by linarith [mul_nonneg hη0.le hμ.le]
      have hstep : ‖stocInnerTraj gradEst η T θ_start w ζ r - thetaStar ℓ w‖ ≤
          (1 - η * μ / 2) ^ r * ‖θ_start - thetaStar ℓ w‖ + 2 * σ / μ := by
        obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
        suffices htight : ‖stocInnerTraj gradEst η T θ_start w ζ r - thetaStar ℓ w‖ ≤
            (1 - η * μ / 2) ^ r * ‖θ_start - thetaStar ℓ w‖ +
              2 * σ / μ * (1 - (1 - η * μ / 2) ^ r) from
          htight.trans (by nlinarith [pow_nonneg hq0 r, show 0 ≤ 2 * σ / μ by positivity])
        induction r with
        | zero => simp
        | succ t iht =>
          have ht : t < T := Nat.lt_of_succ_le hr
          set θt := stocInnerTraj gradEst η T θ_start w ζ t
          have hdet : ‖(θt - η • ∇ (trainLoss ℓ w) θt) - thetaStar ℓ w‖ ≤
              (1 - η * μ / 2) * ‖θt - thetaStar ℓ w‖ := by
            simpa only [innerTraj_succ, innerTraj_zero, pow_one] using
              norm_innerTraj_sub_thetaStar_le hcurv hw hη0.le hη_curv θt 1
          have hdiff_eq : stocInnerTraj gradEst η T θ_start w ζ (t + 1) - thetaStar ℓ w =
              ((θt - η • ∇ (trainLoss ℓ w) θt) - thetaStar ℓ w) -
                η • ∑ j' : Fin m, w j' • (gradEst j' θt (ζ ⟨t, ht⟩) - ∇ (ℓ j') θt) := by
            rw [stocInnerTraj_succ_of_lt gradEst η θ_start w ζ ht, gradient_trainLoss hcurv w θt]
            dsimp only [θt]; simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]; abel
          have herr :
              ‖η • ∑ j' : Fin m, w j' • (gradEst j' θt (ζ ⟨t, ht⟩) - ∇ (ℓ j') θt)‖ ≤ η * σ := by
            rw [norm_smul, Real.norm_of_nonneg hη0.le]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans ?_) hη0.le
            refine (Finset.sum_le_sum fun j' _ ↦ ?_).trans_eq
              (by rw [← Finset.sum_mul, hw_sum, one_mul])
            rw [norm_smul, Real.norm_of_nonneg (hw_nn j')]
            exact mul_le_mul_of_nonneg_left (hζ ⟨t, ht⟩ j') (hw_nn j')
          have htri : ‖stocInnerTraj gradEst η T θ_start w ζ (t + 1) - thetaStar ℓ w‖ ≤
              (1 - η * μ / 2) * ‖θt - thetaStar ℓ w‖ + η * σ :=
            hdiff_eq ▸ (norm_sub_le _ _).trans (add_le_add hdet herr)
          have halg : (1 - η * μ / 2) * ((1 - η * μ / 2) ^ t * ‖θ_start - thetaStar ℓ w‖ +
                2 * σ / μ * (1 - (1 - η * μ / 2) ^ t)) + η * σ =
              (1 - η * μ / 2) ^ (t + 1) * ‖θ_start - thetaStar ℓ w‖ +
                2 * σ / μ * (1 - (1 - η * μ / 2) ^ (t + 1)) := by
            have := hμ.ne'; rw [pow_succ']; field_simp; ring
          linarith [mul_le_mul_of_nonneg_left (iht ht.le) hq0]
      have hqr : (1 - η * μ / 2) ^ r ≤ 1 := pow_le_one₀ hq0 (by linarith [mul_nonneg hη0.le hμ.le])
      nlinarith [norm_nonneg (θ_start - thetaStar ℓ w), show 0 ≤ (2 * L / μ + 1) * D by positivity]
  obtain ⟨hg2_int, _⟩ := round_stocHypergrad_sq_le hcurv hhess horacle has_noise hval_oracle hD θ₀
    hG hGV hη0.le hη_hat hη_curv hw hst
  have hg_j_meas := ((measurable_pi_apply j).comp (measurable_stocHypergrad_fixed H_approx hg_meas
    (oracle_meas hval_oracle) η T θ_start hw)).stronglyMeasurable
  have hg_j_int : Integrable (fun s ↦ stocHypergrad H_approx gradEst valGradEst η T θ_start w s j)
      (roundMeasure ν T) := ((integrable_const 1).add hg2_int).mono' hg_j_meas.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have h1 := Real.norm_eq_abs _ ▸ norm_le_pi_norm
        (stocHypergrad H_approx gradEst valGradEst η T θ_start w s) j
      nlinarith [sq_nonneg (‖stocHypergrad H_approx gradEst valGradEst η T θ_start w s‖ - 1)])
  set μ_pi := Measure.pi fun _ : Fin T ↦ ν
  set P_op : E →L[ℝ] E := 1 - η • H_approx w; set Q_op : E →L[ℝ] E := 1 - η • exactOptHessian ℓ w
  have hP_norm :=
    norm_one_sub_smul_le_of_nontrivial (hH_spec w hw).1 (hH_spec w hw).2.1 hL_hat hη0.le hη_hat
  have h1_μhat : 0 ≤ 1 - η * μ_hat := (norm_nonneg P_op).trans hP_norm
  have hQ_norm := norm_one_sub_smul_le_of_nontrivial (smul_one_le_exactOptHessian hcurv hw)
    (exactOptHessian_le_smul_one hcurv hw) hL hη0.le hηL
  have hg_mean : ∫ s, stocHypergrad H_approx gradEst valGradEst η T θ_start w s j
      ∂(roundMeasure ν T) = ∫ ζ, (-η * ⟪∇ valLoss (stocInnerTraj gradEst η T θ_start w ζ T),
        stocSensitivity H_approx gradEst η T θ_start w ζ T j⟫_ℝ) ∂μ_pi := by
    rw [roundMeasure_def, integral_prod _ (roundMeasure_def ν T ▸ hg_j_int)]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    set θT := stocInnerTraj gradEst η T θ_start w ζ T
    set uT := stocSensitivity H_approx gradEst η T θ_start w ζ T j
    have hc := (innerSL ℝ uT).integral_comp_comm (oracle_int hval_oracle θT)
    simp only [stocHypergrad_apply, integral_const_mul]
    rw [show (fun y ↦ ⟪valGradEst θT y, uT⟫_ℝ) = fun y ↦ innerSL ℝ uT (valGradEst θT y) by
      ext y; rw [innerSL_apply_apply, real_inner_comm], hc, oracle_mean hval_oracle θT,
      innerSL_apply_apply, real_inner_comm]
  let gEst : Fin T → (Fin T → Z) → E := fun i ζ ↦
    gradEst j (stocInnerTraj gradEst η T θ_start w ζ (T - 1 - (i : ℕ)))
      (ζ ⟨T - 1 - (i : ℕ), by omega⟩)
  let cStar : ℕ → ℝ := fun i ↦ ⟪∇ valLoss (thetaStar ℓ w), (Q_op ^ i) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ
  let fA : Fin T → (Fin T → Z) → ℝ := fun i ζ ↦
    ⟪∇ valLoss (stocInnerTraj gradEst η T θ_start w ζ T) - ∇ valLoss (thetaStar ℓ w),
      (P_op ^ (i : ℕ)) (gEst i ζ)⟫_ℝ
  let fB1 : Fin T → (Fin T → Z) → ℝ := fun i ζ ↦
    ⟪∇ valLoss (thetaStar ℓ w), (P_op ^ (i : ℕ)) (gEst i ζ)⟫_ℝ
  have hu_rev : ∀ ζ : Fin T → Z, stocSensitivity H_approx gradEst η T θ_start w ζ T j =
      ∑ i : Fin T, (P_op ^ (i : ℕ)) (gEst i ζ) := fun ζ ↦ by
    rw [stocSensitivity_eq_sum H_approx gradEst η θ_start w ζ (le_rfl : T ≤ T) j,
      ← Equiv.sum_comp (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Fin T ≃ Fin T)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    have hev : ((Fin.rev i : Fin T) : ℕ) = T - 1 - (i : ℕ) := by rw [Fin.val_rev]; omega
    have hexp : T - 1 - ((Fin.rev i : Fin T) : ℕ) = (i : ℕ) := by omega
    have hθ_eq : stocInnerTraj gradEst η T θ_start w ζ (Fin.rev i : ℕ) =
        stocInnerTraj gradEst η T θ_start w ζ (T - 1 - (i : ℕ)) := congrArg _ hev
    have hfin : (⟨((Fin.rev i : Fin T) : ℕ), lt_of_lt_of_le (Fin.rev i).isLt le_rfl⟩ : Fin T) =
        ⟨T - 1 - (i : ℕ), by omega⟩ := Fin.ext hev
    dsimp only [gEst, P_op, Equiv.coe_fn_mk]; rw [hexp, hθ_eq, hfin]; rfl
  have hfA_spec : ∀ i : Fin T, Integrable (fA i) μ_pi ∧ |∫ ζ, fA i ζ ∂μ_pi| ≤
      L_V * Real.sqrt (G ^ 2 + σ ^ 2) * (1 - η * μ_hat) ^ (i : ℕ) *
        (1 - η * μ / 2) ^ T * ‖θ_start - thetaStar ℓ w‖ +
      Real.sqrt η * σ * L_V * Real.sqrt (G ^ 2 + σ ^ 2) / Real.sqrt μ *
        (1 - η * μ_hat) ^ (i : ℕ) := fun i ↦
    round_coordGrad_bias_A_le hcurv hval hhess horacle hw hae_S (hG j) hη0 hη_hat hη_curv i
  have hfB_spec : ∀ i : Fin T, Integrable (fun ζ ↦ fB1 i ζ - cStar i) μ_pi ∧
      |∫ ζ, (fB1 i ζ - cStar i) ∂μ_pi| ≤
        η * δ * G_V * G * ((i : ℕ) : ℝ) * (1 - η * min μ μ_hat) ^ ((i : ℕ) - 1) +
          L * G_V * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ +
          Real.sqrt η * σ * L * G_V / Real.sqrt μ * (1 - η * μ) ^ (i : ℕ) := fun i ↦
    round_coordGrad_bias_B_le hcurv hhess horacle hw hθStar_S hae_S (hG j) hGV hη0 hη_hat
      hη_curv i
  have hg_decomp : ∫ s, stocHypergrad H_approx gradEst valGradEst η T θ_start w s j
      ∂(roundMeasure ν T) = (∑ i ∈ Finset.range T, -η * cStar i) -
        η * ∑ i : Fin T, (∫ ζ, fA i ζ ∂μ_pi + ∫ ζ, (fB1 i ζ - cStar i) ∂μ_pi) := by
    rw [hg_mean]
    have hpt : ∀ ζ : Fin T → Z, -η * ⟪∇ valLoss (stocInnerTraj gradEst η T θ_start w ζ T),
        stocSensitivity H_approx gradEst η T θ_start w ζ T j⟫_ℝ =
        ∑ i : Fin T, ((-η * cStar i - η * fA i ζ) - η * (fB1 i ζ - cStar i)) := fun ζ ↦ by
      rw [hu_rev ζ, inner_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsp : ⟪∇ valLoss (stocInnerTraj gradEst η T θ_start w ζ T),
          (P_op ^ (i : ℕ)) (gEst i ζ)⟫_ℝ = fA i ζ + fB1 i ζ := by
        simp only [fA, fB1, inner_sub_left]; ring
      rw [hsp]; ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ
      (f := fun (i : Fin T) ζ ↦ (-η * cStar i - η * fA i ζ) - η * (fB1 i ζ - cStar i))
      fun i _ ↦ ((integrable_const _).sub ((hfA_spec i).1.const_mul η)).sub
        ((hfB_spec i).1.const_mul η)]
    have hterm : ∀ i : Fin T,
        ∫ ζ, ((-η * cStar i - η * fA i ζ) - η * (fB1 i ζ - cStar i)) ∂μ_pi =
        -η * cStar i - (η * ∫ ζ, fA i ζ ∂μ_pi + η * ∫ ζ, (fB1 i ζ - cStar i) ∂μ_pi) :=
      fun i ↦ by
        have hfA_i : Integrable (fun ζ ↦ η * fA i ζ) μ_pi := (hfA_spec i).1.const_mul η
        have hfB_i : Integrable (fun ζ ↦ η * (fB1 i ζ - cStar i)) μ_pi :=
          (hfB_spec i).1.const_mul η
        have hf1 : Integrable (fun ζ ↦ -η * cStar i - η * fA i ζ) μ_pi :=
          (integrable_const (-η * cStar i)).sub hfA_i
        rw [integral_sub hf1 hfB_i, integral_sub (integrable_const (-η * cStar i)) hfA_i,
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, integral_const_mul]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ -η * cStar k) T,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  have hcg := hasSum_coordGrad_of_le hcurv hval hw hη0 hη_curv j
  have hcg_split : coordGrad (outerObj ℓ valLoss) w j =
      (∑ i ∈ Finset.range T, -η * cStar i) + ∑' r : ℕ, -η * cStar (r + T) := by
    rw [← hcg.tsum_eq, ← hcg.summable.sum_add_tsum_nat_add T]
  have hdiff_id : coordGrad (outerObj ℓ valLoss) w j -
      ∫ s, stocHypergrad H_approx gradEst valGradEst η T θ_start w s j ∂(roundMeasure ν T) =
      η * ∑ i : Fin T, (∫ ζ, fA i ζ ∂μ_pi + ∫ ζ, (fB1 i ζ - cStar i) ∂μ_pi) +
        ∑' r : ℕ, -η * cStar (r + T) := by rw [hcg_split, hg_decomp]; ring
  have htail : |∑' r : ℕ, -η * cStar (r + T)| ≤ G_V * G / μ * (1 - η * μ) ^ T := by
    have hterm_le : ∀ r : ℕ, ‖-η * cStar (r + T)‖ ≤
        (η * G_V * G * (1 - η * μ) ^ T) * (1 - η * μ) ^ r := fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hη0.le]
      have hQi : ‖Q_op ^ (r + T)‖ ≤ (1 - η * μ) ^ (r + T) :=
        (norm_pow_le Q_op _).trans (pow_le_pow_left₀ (norm_nonneg Q_op) hQ_norm _)
      have hcs : |cStar (r + T)| ≤ G_V * (G * (1 - η * μ) ^ (r + T)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hGV_on _ hθStar_S)
          ((le_opNorm _ _).trans ((mul_le_mul hQi (hG_on _ hθStar_S) (norm_nonneg _)
            (pow_nonneg h1_μ _)).trans_eq (mul_comm _ G))) (norm_nonneg _) hGV0)
      exact (mul_le_mul_of_nonneg_left hcs hη0.le).trans_eq (by rw [pow_add]; ring)
    have hgeom := (hasSum_geometric_of_lt_one h1_μ (by linarith [mul_pos hη0 hμ])).const_smul
      (η * G_V * G * (1 - η * μ) ^ T)
    rw [smul_eq_mul, sub_sub_cancel, show η * G_V * G * (1 - η * μ) ^ T * (η * μ)⁻¹ =
      G_V * G / μ * (1 - η * μ) ^ T by have := hη0.ne'; have := hμ.ne'; field_simp] at hgeom
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      hgeom.summable)).trans (Summable.tsum_le_tsum hterm_le
      (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom.summable) hgeom.summable
      |>.trans_eq hgeom.tsum_eq)
  set G_til := Real.sqrt (G ^ 2 + σ ^ 2)
  have hA_sum : η * ∑ i : Fin T, |∫ ζ, fA i ζ ∂μ_pi| ≤
      L_V * G_til / μ_hat * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ +
        Real.sqrt η * σ * L_V * G_til / (Real.sqrt μ * μ_hat) := by
    have hsum1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (hfA_spec i).2) hη0.le
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ L_V * G_til * (1 - η * μ_hat) ^ k *
        (1 - η * μ / 2) ^ T * ‖θ_start - thetaStar ℓ w‖ +
      Real.sqrt η * σ * L_V * G_til / Real.sqrt μ * (1 - η * μ_hat) ^ k) T,
      Finset.sum_add_distrib] at hsum1
    have hgeom_hat := mul_sum_pow_one_sub_le_one h1_μhat T
    have hq0 : 0 ≤ 1 - η * μ / 2 := by linarith [mul_nonneg hη0.le hμ.le]
    have hpow_T : (1 - η * μ / 2) ^ T ≤ (1 - η * μ / 2) ^ (T - 1) :=
      pow_le_pow_of_le_one hq0 (by linarith [mul_nonneg hη0.le hμ.le]) (by omega)
    have hs1 : η * ∑ k ∈ Finset.range T, L_V * G_til * (1 - η * μ_hat) ^ k *
        (1 - η * μ / 2) ^ T * ‖θ_start - thetaStar ℓ w‖ ≤
        L_V * G_til / μ_hat * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ := by
      have hid : η * ∑ k ∈ Finset.range T, L_V * G_til * (1 - η * μ_hat) ^ k *
          (1 - η * μ / 2) ^ T * ‖θ_start - thetaStar ℓ w‖ =
          (L_V * G_til / μ_hat * (1 - η * μ / 2) ^ T * ‖θ_start - thetaStar ℓ w‖) *
            ((η * μ_hat) * ∑ k ∈ Finset.range T, (1 - η * μ_hat) ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; have := hμ_hat.ne'; field_simp
      rw [hid]
      exact (mul_le_of_le_one_right (by positivity) hgeom_hat).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_T (by positivity)) (norm_nonneg _))
    have hs2 : η * ∑ k ∈ Finset.range T, Real.sqrt η * σ * L_V * G_til / Real.sqrt μ *
        (1 - η * μ_hat) ^ k ≤ Real.sqrt η * σ * L_V * G_til / (Real.sqrt μ * μ_hat) := by
      have hid : η * ∑ k ∈ Finset.range T, Real.sqrt η * σ * L_V * G_til / Real.sqrt μ *
          (1 - η * μ_hat) ^ k = (Real.sqrt η * σ * L_V * G_til / (Real.sqrt μ * μ_hat)) *
            ((η * μ_hat) * ∑ k ∈ Finset.range T, (1 - η * μ_hat) ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        have := hμ_hat.ne'; have := (Real.sqrt_pos.mpr hμ).ne'; field_simp
      rw [hid]; exact mul_le_of_le_one_right (by positivity) hgeom_hat
    linarith [mul_add η (∑ k ∈ Finset.range T, L_V * G_til * (1 - η * μ_hat) ^ k *
        (1 - η * μ / 2) ^ T * ‖θ_start - thetaStar ℓ w‖)
      (∑ k ∈ Finset.range T, Real.sqrt η * σ * L_V * G_til / Real.sqrt μ * (1 - η * μ_hat) ^ k)]
  have hB_sum : η * ∑ i : Fin T, |∫ ζ, (fB1 i ζ - cStar i) ∂μ_pi| ≤
      δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2) +
        L * G_V * η * (T : ℝ) * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ +
        Real.sqrt η * σ * L * G_V / (μ * Real.sqrt μ) := by
    have hsum1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (hfB_spec i).2) hη0.le
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ η * δ * G_V * G * (k : ℝ) *
        (1 - η * min μ μ_hat) ^ (k - 1) +
        L * G_V * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ +
        Real.sqrt η * σ * L * G_V / Real.sqrt μ * (1 - η * μ) ^ k) T,
      Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum1
    have hmin_pos : 0 < min μ μ_hat := lt_min hμ hμ_hat
    have h1_min : 0 ≤ 1 - η * min μ μ_hat := by
      rcases le_total μ μ_hat with h | h <;> [simpa [min_eq_left h] using h1_μ;
        simpa [min_eq_right h] using h1_μhat]
    have hmin_sq : (min μ μ_hat) ^ 2 = min (μ ^ 2) (μ_hat ^ 2) := by
      rcases le_total μ μ_hat with h | h
      · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hμ.le h 2)]
      · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hμ_hat.le h 2)]
    have hb1 : η * ∑ k ∈ Finset.range T, η * δ * G_V * G * (k : ℝ) *
        (1 - η * min μ μ_hat) ^ (k - 1) ≤ δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2) := by
      rw [← hmin_sq, show η * ∑ k ∈ Finset.range T, η * δ * G_V * G * (k : ℝ) *
          (1 - η * min μ μ_hat) ^ (k - 1) = (δ * G_V * G / (min μ μ_hat) ^ 2) *
          ((η * min μ μ_hat) ^ 2 * ∑ k ∈ Finset.range T, (k : ℝ) *
            (1 - η * min μ μ_hat) ^ (k - 1)) by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; have := hmin_pos.ne'; field_simp]
      exact mul_le_of_le_one_right (by positivity)
        (sq_mul_sum_mul_pow_one_sub_le_one (by positivity) h1_min T)
    have hb2 : η * ∑ _k ∈ Finset.range T,
        L * G_V * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ =
        L * G_V * η * (T : ℝ) * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hb3 : η * ∑ k ∈ Finset.range T, Real.sqrt η * σ * L * G_V / Real.sqrt μ *
        (1 - η * μ) ^ k ≤ Real.sqrt η * σ * L * G_V / (μ * Real.sqrt μ) := by
      rw [show η * ∑ k ∈ Finset.range T, Real.sqrt η * σ * L * G_V / Real.sqrt μ * (1 - η * μ) ^ k =
          (Real.sqrt η * σ * L * G_V / (μ * Real.sqrt μ)) *
            ((η * μ) * ∑ k ∈ Finset.range T, (1 - η * μ) ^ k) by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        have := hμ.ne'; have := (Real.sqrt_pos.mpr hμ).ne'; field_simp]
      exact mul_le_of_le_one_right (by positivity) (mul_sum_pow_one_sub_le_one h1_μ T)
    linarith [mul_add η (∑ k ∈ Finset.range T, η * δ * G_V * G * (k : ℝ) *
          (1 - η * min μ μ_hat) ^ (k - 1) +
        ∑ _k ∈ Finset.range T, L * G_V * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖)
      (∑ k ∈ Finset.range T, Real.sqrt η * σ * L * G_V / Real.sqrt μ * (1 - η * μ) ^ k),
      mul_add η (∑ k ∈ Finset.range T, η * δ * G_V * G * (k : ℝ) *
          (1 - η * min μ μ_hat) ^ (k - 1))
        (∑ _k ∈ Finset.range T, L * G_V * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖)]
  rw [hdiff_id]
  have htri1 : |η * ∑ i : Fin T, (∫ ζ, fA i ζ ∂μ_pi + ∫ ζ, (fB1 i ζ - cStar i) ∂μ_pi) +
      ∑' r : ℕ, -η * cStar (r + T)| ≤
      η * (∑ i : Fin T, |∫ ζ, fA i ζ ∂μ_pi| + ∑ i : Fin T, |∫ ζ, (fB1 i ζ - cStar i) ∂μ_pi|) +
        |∑' r : ℕ, -η * cStar (r + T)| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg hη0.le]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ abs_add_le _ _).trans_eq
        Finset.sum_add_distrib)) hη0.le
  linarith [mul_add η (∑ i : Fin T, |∫ ζ, fA i ζ ∂μ_pi|)
      (∑ i : Fin T, |∫ ζ, (fB1 i ζ - cStar i) ∂μ_pi|),
    show (L * G_V * η * (T : ℝ) + L_V * G_til / μ_hat) * (1 - η * μ / 2) ^ (T - 1) *
        ‖θ_start - thetaStar ℓ w‖ +
        Real.sqrt η * σ * (L * G_V / (μ * Real.sqrt μ) +
          L_V * G_til / (Real.sqrt μ * μ_hat)) =
      L * G_V * η * (T : ℝ) * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ +
        L_V * G_til / μ_hat * (1 - η * μ / 2) ^ (T - 1) * ‖θ_start - thetaStar ℓ w‖ +
        Real.sqrt η * σ * L * G_V / (μ * Real.sqrt μ) +
        Real.sqrt η * σ * L_V * G_til / (Real.sqrt μ * μ_hat) by ring]

end Bias
end Papers.arxiv_2602_19510
