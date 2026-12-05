module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2602_14105.Defs
public import Papers.arxiv_2602_14105.FeshbachGreenFunction
public import Papers.arxiv_2602_14105.ProbabilityAndTimeReversal
public import Papers.arxiv_2602_14105.QuadraticCompleteness
public import Papers.arxiv_2602_14105.TightBindingScattering

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Contour Dynamics & Time-Reversal Symmetry (`arXiv:2602.14105`)
Cauchy-integral propagator `exp(-i H t / ℏ)` and Feshbach projection (`eq1090`, `eq1115`),
Joukowsky contour transformation and operator-level resonant-state expansions (`eq1180`, `eq1190`),
semicircle vanishing bounds (`fig17(a)`--`(b)`), survival-probability symmetry `P_s(t) = P_s(-t)`
(`eq1205`--`eq1232`), and Table 1 survival amplitude `c₁(t) + c₂(t)` (`L1741`, `eq1230`) for
`arXiv:2602.14105v1`.
## Main declarations
* `timeEvolCLM`, `timeEvolCLM_eq_circleIntegral`, `feshbachP`,
  `feshbachP_comp_timeEvolCLM_comp_feshbachP`, `feshbachP_timeEvol_eq_joukowsky_circleIntegral`,
  `sum_lam_smul_vecMulVec_eq_zero`, `feshbachP_timeEvol_eq_eq1180`,
  `feshbachP_timeEvol_eq_eq1190`, `joukowskyModeIntegrand`, `chiMode`,
  `circleIntegral_joukowskyModeIntegrand_eq_chiMode`, `chiMode_zero`,
  `joukowsky_orientation_reversal_sign_check`, `norm_exp_joukowsky_phase`,
  `joukowskyArcIntegrand`, `tendsto_smallSemicircle_upper_zero`,
  `tendsto_smallSemicircle_lower_zero`, `tendsto_largeSemicircle_subarc_zero`,
  `tendsto_largeSemicircle_sub_asymptote_zero`, `tbInitEvenState`, `survivalProb`,
  `survivalProb_even`, `modeCoeff`, `modeCoeff_eq_sq_of_im_eq_zero`, `modeCoeff_eq_integral`,
  `timeEvolCLM_tbHamiltonian_eq_conj_tbBlockOp`, `survivalAmp_eq_sum_modeCoeff`,
  `tableOne_survivalAmp_eq_c1_add_c2`.
## Source correspondence
* `RMP-Hatano-Ordonez.tex` Sec. 3.3 (`eq1090`--`eq1232`, `L1673`--`L1838`, `fig15`--`fig17`).
* `joukowsky_orientation_reversal_sign_check` confirms `L1678`: under `E(λ) = -W(λ + λ⁻¹)` on
  `0 < |λ| < 1`, CCW `C₁` pulls back to clockwise `-C₂`, and inverting `-C₂` to CCW `C₂`
  (Fig. 15(b)) cancels the algebraic minus sign in `joukowsky_integrand_algebra` to give `+1` at
  `t = 0` (`eq1180`).
* `feshbachP_timeEvol_eq_eq1190` formalizes the bound-state-free specialization of `eq1190` on the
  real Brillouin zone `(-π/a, π/a)`; the general shifted `C₃` contour enclosing bound states is
  formalized in `ContourBoundAndPV.lean`.
-/

public section
namespace Papers.arxiv_2602_14105
open scoped InnerProductSpace Real Matrix
noncomputable section

/-! ### 1. Cauchy Contour Propagator (`eq1090`, `eq1115`) -/
/-- Bounded-operator quantum time-evolution propagator `U(t) = exp(-i H t / ℏ)` (`eq1090`). -/
def timeEvolCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E →L[ℂ] E) (t ℏ : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • H)
theorem timeEvolCLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E →L[ℂ] E) (t ℏ : ℝ) :
    timeEvolCLM H t ℏ = NormedSpace.exp ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • H) := by rfl
@[simp, grind =] theorem timeEvolCLM_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E →L[ℂ] E) (ℏ : ℝ) : timeEvolCLM H 0 ℏ = 1 := by
  simp [timeEvolCLM_def, NormedSpace.exp_zero]
/-- Group composition law `U(t₁ + t₂) = U(t₁) ∘L U(t₂)` for the bounded propagator. -/
theorem timeEvolCLM_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (H : E →L[ℂ] E) (t₁ t₂ ℏ : ℝ) :
    timeEvolCLM H (t₁ + t₂) ℏ = timeEvolCLM H t₁ ℏ ∘L timeEvolCLM H t₂ ℏ := by
  rw [timeEvolCLM_def, timeEvolCLM_def, timeEvolCLM_def,
    show -(Complex.I * ((t₁ + t₂ : ℝ) : ℂ) / (ℏ : ℂ)) =
      -(Complex.I * (t₁ : ℂ) / (ℏ : ℂ)) + -(Complex.I * (t₂ : ℂ) / (ℏ : ℂ)) by push_cast; ring,
    add_smul]
  exact @NormedSpace.exp_add_of_commute _ _ (NormedAlgebra.restrictScalars ℚ ℂ _) _ _ _
    ((Commute.refl H).smul_left _ |>.smul_right _)
private lemma resolvent_unit_factor {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (H : 𝔸) {E : ℂ} (hHE : ‖H‖ < ‖E‖) :
    ∃ u : 𝔸ˣ, (u : 𝔸) = E • (1 : 𝔸) - H ∧ (↑u⁻¹ : 𝔸) = E⁻¹ • Ring.inverse (1 - E⁻¹ • H) := by
  have hE0 : E ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg H) hHE).ne'
  have hn : ‖E⁻¹ • H‖ < 1 := by
    rwa [norm_smul, norm_inv, inv_mul_eq_div, div_lt_one (lt_of_le_of_lt (norm_nonneg H) hHE)]
  let u₁ : 𝔸ˣ := ⟨E • (1 : 𝔸), E⁻¹ • (1 : 𝔸),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hE0, mul_one, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hE0, mul_one, one_smul]⟩
  refine ⟨u₁ * Units.oneSub (E⁻¹ • H) hn, ?_, ?_⟩
  · change (E • (1 : 𝔸)) * (1 - E⁻¹ • H) = E • (1 : 𝔸) - H
    rw [mul_sub, mul_one, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hE0, one_smul]
  · rw [mul_inv_rev, Units.val_mul]
    change (↑(Units.oneSub (E⁻¹ • H) hn)⁻¹ : 𝔸) * (E⁻¹ • (1 : 𝔸)) = _
    rw [← NormedRing.inverse_one_sub (E⁻¹ • H) hn, mul_smul_comm, mul_one]
private lemma hasSum_ringInverse_sub {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (H : 𝔸) {E : ℂ} (hHE : ‖H‖ < ‖E‖) :
    HasSum (fun k : ℕ ↦ (E⁻¹ ^ (k + 1)) • H ^ k) (Ring.inverse (E • (1 : 𝔸) - H)) := by
  have hn : ‖E⁻¹ • H‖ < 1 := by
    rwa [norm_smul, norm_inv, inv_mul_eq_div, div_lt_one (lt_of_le_of_lt (norm_nonneg H) hHE)]
  obtain ⟨u, hu, huinv⟩ := resolvent_unit_factor H hHE; rw [← hu, Ring.inverse_unit, huinv]
  exact ((hasSum_geom_series_inverse (E⁻¹ • H) hn).const_smul E⁻¹).congr_fun fun k ↦ by
    rw [smul_pow, smul_smul, pow_succ']
private lemma circleIntegral_one_div_pow_smul_exp (c : ℂ) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (∮ E in C(0, R), (1 / (E - 0) ^ (k + 1)) • Complex.exp (c * E)) =
      (2 * Real.pi * Complex.I / (k.factorial : ℂ)) * c ^ k := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (c * z)) (Metric.closedBall 0 R) :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul c)).differentiableOn
  have hit : ∀ m : ℕ, iteratedDeriv m (fun z : ℂ ↦ Complex.exp (c * z)) =
      fun z ↦ c ^ m * Complex.exp (c * z) := fun m ↦ by
    induction m with
    | zero => ext z; simp
    | succ m ih =>
      ext z; have hdv : HasDerivAt (fun w : ℂ ↦ c ^ m * Complex.exp (c * w))
          (c ^ m * (Complex.exp (c * z) * c)) z := ((Complex.hasDerivAt_exp (c * z)).comp z
            (by simpa using (hasDerivAt_id z).const_mul c)).const_mul _
      rw [iteratedDeriv_succ, ih, hdv.deriv, pow_succ]; ring
  rw [hd.circleIntegral_one_div_sub_center_pow_smul hR k, hit]; simp [smul_eq_mul]
/-- **Cauchy Contour Propagator Identity** (`eq1090`): for `H : 𝔸` and `R > ‖H‖`,
`(2 π i)⁻¹ • ∮_{|E| = R} exp(c E) • (E • 1 - H)⁻¹ʳ dE = exp(c • H)`. -/
theorem normExp_eq_circleIntegral_resolvent {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (H : 𝔸) (c : ℂ) {R : ℝ} (hHR : ‖H‖ < R) :
    (2 * Real.pi * Complex.I)⁻¹ •
        ∮ E in C(0, R), Complex.exp (c * E) • Ring.inverse (E • (1 : 𝔸) - H) =
      NormedSpace.exp (c • H) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg H) hHR
  let F : ℕ → ℝ → 𝔸 := fun k θ ↦ deriv (circleMap 0 R) θ •
    (Complex.exp (c * circleMap 0 R θ) • (((circleMap 0 R θ)⁻¹ ^ (k + 1)) • H ^ k))
  let B : ℝ := Real.exp (‖c‖ * R) * max 1 ‖(1 : 𝔸)‖
  have hnc : ∀ θ : ℝ, ‖circleMap 0 R θ‖ = R := fun θ ↦ by simp [circleMap, hR.le]
  have hne : ∀ θ : ℝ, circleMap 0 R θ ≠ 0 :=
    fun θ ↦ norm_ne_zero_iff.mp (by rw [hnc]; exact hR.ne')
  have hF_meas : ∀ k : ℕ, Continuous (F k) := fun k ↦ by
    have hcm := continuous_circleMap 0 R; simp_rw [F, deriv_circleMap]
    exact (hcm.mul continuous_const).smul ((Complex.continuous_exp.comp
      (continuous_const.mul hcm)).smul (((hcm.inv₀ hne).pow (k + 1)).smul continuous_const))
  have hF_bound : ∀ k : ℕ, ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      ‖F k θ‖ ≤ B * (‖H‖ / R) ^ k := fun k ↦ Filter.Eventually.of_forall fun θ _ ↦ by
    dsimp only [F, B]
    have hpow : ‖H ^ k‖ ≤ max 1 ‖(1 : 𝔸)‖ * ‖H‖ ^ k := by
      rcases k with _ | k
      · simp
      · exact (norm_pow_le' H (Nat.succ_pos k)).trans
          (le_mul_of_one_le_left (by positivity) (le_max_left 1 _))
    have hexp : ‖Complex.exp (c * circleMap 0 R θ)‖ ≤ Real.exp (‖c‖ * R) :=
      (Complex.norm_exp _).le.trans (Real.exp_le_exp.mpr
        ((Complex.re_le_norm _).trans (by rw [norm_mul, hnc])))
    rw [norm_smul, norm_smul, norm_smul, show ‖deriv (circleMap 0 R) θ‖ = R by
      simp [deriv_circleMap, hR.le], norm_pow, norm_inv, hnc, pow_succ']
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hexp (mul_le_mul_of_nonneg_left hpow
      (by positivity)) (by positivity) (by positivity)) hR.le).trans_eq ?_
    rw [div_pow, inv_eq_one_div, one_div_pow]; field_simp [hR.ne']
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ B * (‖H‖ / R) ^ k) (fun k ↦ (hF_meas k).aestronglyMeasurable) hF_bound
    (Filter.Eventually.of_forall fun _ _ ↦ (summable_geometric_of_lt_one
      (div_nonneg (norm_nonneg H) hR.le) ((div_lt_one hR).mpr hHR)).mul_left B)
    intervalIntegrable_const (Filter.Eventually.of_forall fun θ _ ↦
      ((hasSum_ringInverse_sub H (by simpa [hnc] using hHR)).const_smul
        (Complex.exp (c * circleMap 0 R θ))).const_smul (deriv (circleMap 0 R) θ))
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ((hdom.const_smul (2 * Real.pi * Complex.I)⁻¹).congr_fun fun k ↦ ?_).unique
    (@NormedSpace.exp_series_hasSum_exp' ℂ 𝔸 _ _ _ _ _ _ (c • H))
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ) =
      ∮ E in C(0, R), ((1 / (E - 0) ^ (k + 1)) * Complex.exp (c * E)) • H ^ k :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp only [F]; simp only [sub_zero, one_div, inv_pow, smul_smul]; congr 1; ring
  rw [hcongr, circleIntegral.integral_smul_const, show (∮ E in C(0, R),
      (1 / (E - 0) ^ (k + 1)) * Complex.exp (c * E)) =
    ∮ E in C(0, R), (1 / (E - 0) ^ (k + 1)) • Complex.exp (c * E) from rfl,
    circleIntegral_one_div_pow_smul_exp c hR k, smul_pow, smul_smul, smul_smul]
  congr 1; field_simp [h2piI]
/-- **Cauchy Contour Propagator** (`eq1090`) for bounded linear operators `H : E →L[ℂ] E`. -/
theorem timeEvolCLM_eq_circleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t ℏ : ℝ) {R : ℝ} (hHR : ‖H‖ < R) :
    timeEvolCLM H t ℏ = (2 * Real.pi * Complex.I)⁻¹ •
      ∮ z in C(0, R), Complex.exp (-Complex.I * z * (t : ℂ) / (ℏ : ℂ)) •
        Ring.inverse (z • (1 : E →L[ℂ] E) - H) := by
  rw [timeEvolCLM_def, ← normExp_eq_circleIntegral_resolvent H (-(Complex.I * (t : ℂ) / (ℏ : ℂ)))
    hHR]
  exact congrArg _ (circleIntegral.integral_congr ((norm_nonneg H).trans hHR.le)
    fun z _ ↦ by congr 2; ring)
private def feshbachSandwich :
    (SplitHilbert →L[ℂ] SplitHilbert) →L[ℂ] (SplitHilbert →L[ℂ] SplitHilbert) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ feshbachP.comp (M.comp feshbachP),
      map_add' := fun _ _ ↦ by ext x; simp, map_smul' := fun _ _ ↦ by ext x; simp }
    (‖feshbachP‖ * ‖feshbachP‖) fun M ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg _))).trans_eq (by ring)
/-- **Feshbach-Projected Cauchy Propagator** (`eq1115`) on `SplitHilbert`. -/
theorem feshbachP_comp_timeEvolCLM_comp_feshbachP (tb : TightBindingImpurity) (t ℏ : ℝ) {R : ℝ}
    (hHR : ‖tbBlockOp tb‖ < R) :
    feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP = (2 * Real.pi * Complex.I)⁻¹ •
      ∮ z in C(0, R), Complex.exp (-Complex.I * z * (t : ℂ) / (ℏ : ℂ)) •
        (feshbachP ∘L Ring.inverse (z • (1 : SplitHilbert →L[ℂ] SplitHilbert) - tbBlockOp tb) ∘L
          feshbachP) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hHR
  have hint : CircleIntegrable (fun z : ℂ ↦ Complex.exp (-Complex.I * z * (t : ℂ) / (ℏ : ℂ)) •
      Ring.inverse (z • (1 : SplitHilbert →L[ℂ] SplitHilbert) - tbBlockOp tb)) 0 R :=
    ContinuousOn.circleIntegrable hR.le ((Complex.continuous_exp.comp
      (((continuous_const.mul continuous_id).mul continuous_const).div_const _)).continuousOn.smul
      fun z hz ↦ by
        obtain ⟨u, hu, _⟩ := resolvent_unit_factor (tbBlockOp tb)
          ((by simpa [Metric.mem_sphere, dist_zero_right] using hz : ‖z‖ = R) ▸ hHR)
        exact ((hu ▸ NormedRing.inverse_continuousAt u).comp (f := fun w : ℂ ↦ w • 1 - tbBlockOp tb)
          ((continuous_id.smul continuous_const).sub
            continuous_const).continuousAt).continuousWithinAt)
  have hleft := congrArg feshbachSandwich (timeEvolCLM_eq_circleIntegral (tbBlockOp tb) t ℏ hHR)
  rw [map_smul, ← feshbachSandwich.circleIntegral_comp_comm hint] at hleft
  exact hleft.trans (congrArg _ (circleIntegral.integral_congr hR.le fun z _ ↦ by
    simp only [feshbachSandwich, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]))
private lemma norm_energyOfLambda_ge (tb : TightBindingImpurity) {r : ℝ} {lam : ℂ}
    (hlam : ‖lam‖ = r) : tb.W * (r⁻¹ - r) ≤ ‖tb.energyOfLambda lam‖ := by
  rw [TightBindingImpurity.energyOfLambda_apply, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg tb.hW.le]
  exact mul_le_mul_of_nonneg_left (by
    have hsub := norm_sub_norm_le lam⁻¹ (-lam)
    rwa [sub_neg_eq_add, add_comm, norm_inv, norm_neg, hlam] at hsub) tb.hW.le
private lemma hasDerivAt_energyOfLambda (tb : TightBindingImpurity) {lam : ℂ} (hlam : lam ≠ 0) :
    HasDerivAt tb.energyOfLambda (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ))) lam := by
  have hfn : tb.energyOfLambda = fun z : ℂ ↦ -(tb.W : ℂ) * (z + z⁻¹) :=
    funext fun z ↦ TightBindingImpurity.energyOfLambda_apply tb z
  rw [hfn]; exact (((hasDerivAt_id lam).add (hasDerivAt_inv hlam)).const_mul _).congr_deriv (by
    rw [zpow_neg, show lam ^ (2 : ℤ) = lam ^ 2 by norm_cast]; ring)
private lemma energyOfLambda_circle_props (tb : TightBindingImpurity) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    0 < tb.W * (r⁻¹ - r) ∧ (∀ θ : ℝ, circleMap 0 r θ ≠ 0) ∧
      (∀ θ : ℝ, tb.W * (r⁻¹ - r) ≤ ‖tb.energyOfLambda (circleMap 0 r θ)‖) ∧
      (∀ θ : ℝ, ‖tb.energyOfLambda (circleMap 0 r θ)‖ ≤ tb.W * (r + r⁻¹)) ∧
      (∀ θ : ℝ, tb.energyOfLambda (circleMap 0 r θ) ≠ 0) ∧
      (∀ θ : ℝ, ‖-(tb.W : ℂ) * (1 - (circleMap 0 r θ) ^ (-2 : ℤ))‖ ≤ tb.W * (1 + r⁻¹ ^ 2)) ∧
      Continuous (fun θ : ℝ ↦ tb.energyOfLambda (circleMap 0 r θ)) := by
  have hmE : 0 < tb.W * (r⁻¹ - r) :=
    mul_pos tb.hW (sub_pos.mpr (hr1.trans ((one_lt_inv₀ hr0).mpr hr1)))
  have hnc : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [circleMap, hr0.le]
  have hne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 :=
    fun θ ↦ norm_ne_zero_iff.mp (by rw [hnc]; exact hr0.ne')
  have hEge : ∀ θ : ℝ, tb.W * (r⁻¹ - r) ≤ ‖tb.energyOfLambda (circleMap 0 r θ)‖ :=
    fun θ ↦ norm_energyOfLambda_ge tb (hnc θ)
  refine ⟨hmE, hne, hEge, fun θ ↦ ?_, fun θ ↦ norm_ne_zero_iff.mp (hmE.trans_le (hEge θ)).ne',
    fun θ ↦ ?_, ?_⟩
  · rw [TightBindingImpurity.energyOfLambda_apply, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg tb.hW.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans_eq (by rw [norm_inv, hnc])) tb.hW.le
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg tb.hW.le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) tb.hW.le
    rw [norm_one, zpow_neg, norm_inv, show (circleMap 0 r θ) ^ (2 : ℤ) =
      (circleMap 0 r θ) ^ 2 by norm_cast, norm_pow, hnc, inv_pow]
  · simp_rw [TightBindingImpurity.energyOfLambda_apply]
    exact continuous_const.mul ((continuous_circleMap 0 r).add
      ((continuous_circleMap 0 r).inv₀ hne))
private lemma circleIntegral_energyOfLambda_zpow_mul_deriv (tb : TightBindingImpurity) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (n : ℤ) :
    (∮ lam in C(0, r), tb.energyOfLambda lam ^ n * (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ)))) =
      if n = -1 then -(2 * Real.pi * Complex.I) else 0 := by
  obtain ⟨hmE, hne, _, _, hEne, _, hEcont⟩ := energyOfLambda_circle_props tb hr0 hr1
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  by_cases hn : n = -1
  · subst hn; simp only [↓reduceIte]
    have hsq_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, z ^ 2 + 1 ≠ 0 := fun z hz h ↦ by
      have hz1 : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsq1 : ‖z ^ 2‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one]
      rw [norm_pow] at hsq1; nlinarith [norm_nonneg z]
    have hcongr : (∮ lam in C(0, r),
          tb.energyOfLambda lam ^ (-1 : ℤ) * (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ)))) =
        ∮ lam in C(0, r), (2 * lam / (lam ^ 2 + 1) - (lam - 0)⁻¹) :=
      circleIntegral.integral_congr hr0.le fun lam hlam ↦ by
        have hnorm : ‖lam‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hlam
        have hE0 : tb.energyOfLambda lam ≠ 0 :=
          norm_ne_zero_iff.mp (hmE.trans_le (norm_energyOfLambda_ge tb hnorm)).ne'
        rw [zpow_neg_one, TightBindingImpurity.energyOfLambda_apply, sub_zero, zpow_neg,
          show lam ^ (2 : ℤ) = lam ^ 2 by norm_cast]
        rw [TightBindingImpurity.energyOfLambda_apply] at hE0
        field_simp [hW, norm_ne_zero_iff.mp (hnorm ▸ hr0.ne'),
          hsq_ne lam (Metric.sphere_subset_closedBall hlam), right_ne_zero_of_mul hE0]; ring
    have hf_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w / (w ^ 2 + 1)) z := fun z hz ↦
      (differentiableAt_id.const_mul 2).div
        ((differentiableAt_id.pow 2).add (differentiableAt_const 1)) (hsq_ne z hz)
    have hf_int : CircleIntegrable (fun w : ℂ ↦ 2 * w / (w ^ 2 + 1)) 0 r :=
      ContinuousOn.circleIntegrable hr0.le fun z hz ↦
        (hf_diff z (Metric.sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
    have hinv_int : CircleIntegrable (fun w : ℂ ↦ (w - 0)⁻¹) 0 r :=
      ContinuousOn.circleIntegrable hr0.le ((continuousOn_id.sub continuousOn_const).inv₀
        fun z hz ↦ by
          rw [Pi.sub_apply, id_eq, sub_zero]
          exact norm_ne_zero_iff.mp
            ((by simpa [Metric.mem_sphere, dist_zero_right] using hz : ‖z‖ = r) ▸ hr0.ne'))
    have hf_zero : (∮ w in C(0, r), 2 * w / (w ^ 2 + 1)) = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le Set.countable_empty
        (fun z hz ↦ (hf_diff z hz).continuousAt.continuousWithinAt)
        fun z hz ↦ hf_diff z (Metric.ball_subset_closedBall hz.1)
    rw [hcongr, circleIntegral.integral_sub hf_int hinv_int, hf_zero,
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr0), zero_sub]
  · simp only [hn, ↓reduceIte]; let p : ℤ := n + 1
    have hp0 : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    let g : ℝ → ℂ := fun θ ↦ (p : ℂ)⁻¹ * tb.energyOfLambda (circleMap 0 r θ) ^ p
    have hderiv : ∀ θ : ℝ, HasDerivAt g (deriv (circleMap 0 r) θ •
        (tb.energyOfLambda (circleMap 0 r θ) ^ n *
          (-(tb.W : ℂ) * (1 - (circleMap 0 r θ) ^ (-2 : ℤ))))) θ := fun θ ↦ by
      have h1 : HasDerivAt (circleMap 0 r) (deriv (circleMap 0 r) θ) θ := by
        rw [deriv_circleMap]; exact hasDerivAt_circleMap 0 r θ
      refine (((hasDerivAt_zpow p (tb.energyOfLambda (circleMap 0 r θ)) (Or.inl (hEne θ))).comp θ
        ((hasDerivAt_energyOfLambda tb (hne θ)).comp θ h1)).const_mul (p : ℂ)⁻¹).congr_deriv ?_
      rw [show p - 1 = n by dsimp only [p]; omega, smul_eq_mul]; field_simp [hp0]
    have hcont : Continuous (fun θ : ℝ ↦ deriv (circleMap 0 r) θ •
        (tb.energyOfLambda (circleMap 0 r θ) ^ n *
          (-(tb.W : ℂ) * (1 - (circleMap 0 r θ) ^ (-2 : ℤ))))) := by
      have hcm := continuous_circleMap 0 r; simp_rw [deriv_circleMap]
      exact (hcm.mul continuous_const).smul ((hEcont.zpow₀ n fun θ ↦ Or.inl (hEne θ)).mul
        (continuous_const.mul (continuous_const.sub (hcm.zpow₀ (-2) fun θ ↦ Or.inl (hne θ)))))
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), _) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      (hcont.intervalIntegrable 0 (2 * Real.pi))]
    simp [g, show circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 by
      simpa using periodic_circleMap 0 r 0]
private lemma circleIntegral_exp_mul_energyOfLambda_deriv_inv_pow (tb : TightBindingImpurity)
    (c : ℂ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    -(2 * Real.pi * Complex.I)⁻¹ *
        (∮ lam in C(0, r), Complex.exp (c * tb.energyOfLambda lam) *
          (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ))) * (tb.energyOfLambda lam)⁻¹ ^ (k + 1)) =
      c ^ k / (k.factorial : ℂ) := by
  obtain ⟨hmE, hne, hEge, hEle, hEne, hMd, hEcont⟩ := energyOfLambda_circle_props tb hr0 hr1
  let mE : ℝ := tb.W * (r⁻¹ - r); let ME : ℝ := tb.W * (r + r⁻¹)
  let Md : ℝ := tb.W * (1 + r⁻¹ ^ 2); let C : ℝ := r * Md * mE⁻¹ ^ (k + 1)
  have hMd0 : 0 ≤ Md := mul_nonneg tb.hW.le (by positivity)
  have hME0 : 0 ≤ ME := mul_nonneg tb.hW.le (by positivity)
  let G : ℕ → ℝ → ℂ := fun m θ ↦ deriv (circleMap 0 r) θ •
    (((m.factorial : ℂ)⁻¹ * (c * tb.energyOfLambda (circleMap 0 r θ)) ^ m) *
      (-(tb.W : ℂ) * (1 - (circleMap 0 r θ) ^ (-2 : ℤ))) *
      (tb.energyOfLambda (circleMap 0 r θ))⁻¹ ^ (k + 1))
  have hG_meas : ∀ m : ℕ, Continuous (G m) := fun m ↦ by
    have hcm := continuous_circleMap 0 r; simp_rw [G, deriv_circleMap]
    exact (hcm.mul continuous_const).smul (((continuous_const.mul ((continuous_const.mul
      hEcont).pow m)).mul (continuous_const.mul (continuous_const.sub (hcm.zpow₀ (-2)
        fun θ ↦ Or.inl (hne θ))))).mul ((hEcont.inv₀ hEne).pow (k + 1)))
  have hG_bound : ∀ m : ℕ, ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      ‖G m θ‖ ≤ C * ((‖c‖ * ME) ^ m / (m.factorial : ℝ)) := fun m ↦
    Filter.Eventually.of_forall fun θ _ ↦ by
      dsimp only [G, C]
      have hinv_le : ‖(tb.energyOfLambda (circleMap 0 r θ))⁻¹‖ ^ (k + 1) ≤ mE⁻¹ ^ (k + 1) := by
        rw [norm_inv]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hmE (hEge θ)) (k + 1)
      have hpow_le : ‖c * tb.energyOfLambda (circleMap 0 r θ)‖ ^ m ≤ (‖c‖ * ME) ^ m := by
        rw [norm_mul]; exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hEle θ) (norm_nonneg c)) m
      rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
        norm_pow, show ‖deriv (circleMap 0 r) θ‖ = r by simp [deriv_circleMap, hr0.le]]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le
        (by positivity)) (hMd θ) (norm_nonneg _) (by positivity)) hinv_le (by positivity)
        (by positivity)) hr0.le).trans_eq (by rw [div_eq_inv_mul]; ring)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ ↦ C * ((‖c‖ * ME) ^ m / (m.factorial : ℝ)))
    (fun m ↦ (hG_meas m).aestronglyMeasurable) hG_bound
    (Filter.Eventually.of_forall fun _ _ ↦ (Real.summable_pow_div_factorial (‖c‖ * ME)).mul_left C)
    intervalIntegrable_const (Filter.Eventually.of_forall fun θ _ ↦ by
      have hexp := @NormedSpace.exp_series_hasSum_exp' ℂ ℂ _ _ _ _ _ _
        (c * tb.energyOfLambda (circleMap 0 r θ))
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      exact (((hexp.mul_right (-(tb.W : ℂ) * (1 - (circleMap 0 r θ) ^ (-2 : ℤ)))).mul_right
        ((tb.energyOfLambda (circleMap 0 r θ))⁻¹ ^ (k + 1))).const_smul (deriv (circleMap 0 r) θ)))
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ((hdom.mul_left (-(2 * Real.pi * Complex.I)⁻¹)).congr_fun fun m ↦ ?_).unique
    (hasSum_ite_eq k (c ^ k / (k.factorial : ℂ)))
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), G m θ) = (c ^ m / (m.factorial : ℂ)) *
      (∮ lam in C(0, r), tb.energyOfLambda lam ^ ((m : ℤ) - (k : ℤ) - 1) *
        (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ)))) := by
    conv_rhs => rw [← smul_eq_mul, ← circleIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [G]; rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [show (m : ℤ) - (k : ℤ) - 1 = (m : ℤ) + (-((k + 1 : ℕ) : ℤ)) by push_cast; omega,
      zpow_add₀ (hEne θ), zpow_natCast, zpow_neg (tb.energyOfLambda _), zpow_natCast, inv_pow,
      mul_pow, div_eq_inv_mul]; ring
  rw [hcongr, circleIntegral_energyOfLambda_zpow_mul_deriv tb hr0 hr1 ((m : ℤ) - (k : ℤ) - 1)]
  simp only [show ((m : ℤ) - (k : ℤ) - 1 = -1) ↔ m = k by omega]
  split_ifs with hmk
  · subst hmk; field_simp [h2piI]
  · simp
private lemma normExp_eq_joukowsky_circleIntegral {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (tb : TightBindingImpurity) (H : 𝔸) (c : ℂ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hrH : ‖H‖ < tb.W * (r⁻¹ - r)) :
    -(2 * Real.pi * Complex.I)⁻¹ •
        ∮ lam in C(0, r), (Complex.exp (c * tb.energyOfLambda lam) *
          (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ)))) •
          Ring.inverse (tb.energyOfLambda lam • (1 : 𝔸) - H) = NormedSpace.exp (c • H) := by
  obtain ⟨hmE, hne, hEge, hEle, hEne, hMd, hEcont⟩ := energyOfLambda_circle_props tb hr0 hr1
  let mE : ℝ := tb.W * (r⁻¹ - r); let ME : ℝ := tb.W * (r + r⁻¹); let Md : ℝ := tb.W * (1 + r⁻¹ ^ 2)
  have hMd0 : 0 ≤ Md := mul_nonneg tb.hW.le (by positivity)
  let F : ℕ → ℝ → 𝔸 := fun k θ ↦ deriv (circleMap 0 r) θ •
    ((Complex.exp (c * tb.energyOfLambda (circleMap 0 r θ)) *
      (-(tb.W : ℂ) * (1 - (circleMap 0 r θ) ^ (-2 : ℤ)))) •
      (((tb.energyOfLambda (circleMap 0 r θ))⁻¹ ^ (k + 1)) • H ^ k))
  let B : ℝ := r * Real.exp (‖c‖ * ME) * Md * mE⁻¹ * max 1 ‖(1 : 𝔸)‖
  have hF_meas : ∀ k : ℕ, Continuous (F k) := fun k ↦ by
    have hcm := continuous_circleMap 0 r; simp_rw [F, deriv_circleMap]
    exact (hcm.mul continuous_const).smul (((Complex.continuous_exp.comp
      (continuous_const.mul hEcont)).mul (continuous_const.mul (continuous_const.sub
      (hcm.zpow₀ (-2) fun θ ↦ Or.inl (hne θ))))).smul (((hEcont.inv₀ hEne).pow (k + 1)).smul
      continuous_const))
  have hF_bound : ∀ k : ℕ, ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      ‖F k θ‖ ≤ B * (‖H‖ / mE) ^ k := fun k ↦ Filter.Eventually.of_forall fun θ _ ↦ by
    dsimp only [F, B]
    have hpow : ‖H ^ k‖ ≤ max 1 ‖(1 : 𝔸)‖ * ‖H‖ ^ k := by
      rcases k with _ | k
      · simp
      · exact (norm_pow_le' H (Nat.succ_pos k)).trans
          (le_mul_of_one_le_left (by positivity) (le_max_left 1 _))
    have hexp : ‖Complex.exp (c * tb.energyOfLambda (circleMap 0 r θ))‖ ≤ Real.exp (‖c‖ * ME) :=
      (Complex.norm_exp _).le.trans (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hEle θ) (norm_nonneg c))))
    have hinvp : ‖(tb.energyOfLambda (circleMap 0 r θ))⁻¹‖ ^ (k + 1) ≤ mE⁻¹ * mE⁻¹ ^ k := by
      rw [← pow_succ', norm_inv]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hmE (hEge θ)) (k + 1)
    rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_pow,
      show ‖deriv (circleMap 0 r) θ‖ = r by simp [deriv_circleMap, hr0.le]]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hexp (hMd θ) (norm_nonneg _)
      (by positivity)) (mul_le_mul hinvp hpow (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)) hr0.le).trans_eq
        (by rw [div_pow, inv_eq_one_div, one_div_pow]; ring)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ B * (‖H‖ / mE) ^ k) (fun k ↦ (hF_meas k).aestronglyMeasurable) hF_bound
    (Filter.Eventually.of_forall fun _ _ ↦ (summable_geometric_of_lt_one
      (div_nonneg (norm_nonneg H) hmE.le) ((div_lt_one hmE).mpr hrH)).mul_left B)
    intervalIntegrable_const (Filter.Eventually.of_forall fun θ _ ↦
      ((hasSum_ringInverse_sub H (hrH.trans_le (hEge θ))).const_smul
        (Complex.exp (c * tb.energyOfLambda (circleMap 0 r θ)) *
          (-(tb.W : ℂ) * (1 - (circleMap 0 r θ) ^ (-2 : ℤ))))).const_smul
        (deriv (circleMap 0 r) θ))
  refine ((hdom.const_smul (-(2 * Real.pi * Complex.I)⁻¹)).congr_fun fun k ↦ ?_).unique
    (@NormedSpace.exp_series_hasSum_exp' ℂ 𝔸 _ _ _ _ _ _ (c • H))
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ) =
      ∮ lam in C(0, r), (Complex.exp (c * tb.energyOfLambda lam) *
        (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ))) * (tb.energyOfLambda lam)⁻¹ ^ (k + 1)) • H ^ k :=
    intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [F]; simp only [smul_smul]
  rw [hcongr, circleIntegral.integral_smul_const, smul_smul,
    circleIntegral_exp_mul_energyOfLambda_deriv_inv_pow tb c hr0 hr1 k, smul_pow, smul_smul,
    div_eq_inv_mul]
/-- **Joukowsky Ellipse Propagator Identity** (`eq1115` → `eq1180`): for `0 < r < 1` with
`‖tbBlockOp tb‖ < W (r⁻¹ - r)`, the Feshbach-projected propagator equals the `λ`-plane circle
integral over `C(0, r)` pulled back by `E(λ) = -W (λ + λ⁻¹)`. -/
theorem feshbachP_timeEvol_eq_joukowsky_circleIntegral (tb : TightBindingImpurity) (t ℏ : ℝ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrH : ‖tbBlockOp tb‖ < tb.W * (r⁻¹ - r)) :
    feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP =
      -(2 * Real.pi * Complex.I)⁻¹ •
        ∮ lam in C(0, r),
          (Complex.exp (-Complex.I * tb.energyOfLambda lam * (t : ℂ) / (ℏ : ℂ)) *
            (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ)))) •
            (feshbachP ∘L
              Ring.inverse (tb.energyOfLambda lam • (1 : SplitHilbert →L[ℂ] SplitHilbert) -
                tbBlockOp tb) ∘L feshbachP) := by
  have hint : CircleIntegrable (fun lam : ℂ ↦
      (Complex.exp (-Complex.I * tb.energyOfLambda lam * (t : ℂ) / (ℏ : ℂ)) *
        (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ)))) •
        Ring.inverse (tb.energyOfLambda lam • (1 : SplitHilbert →L[ℂ] SplitHilbert) -
          tbBlockOp tb)) 0 r := ContinuousOn.circleIntegrable hr0.le fun lam hlam ↦ by
    have hnorm : ‖lam‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hlam
    have hlam0 : lam ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ hr0.ne')
    have hEcont : ContinuousAt tb.energyOfLambda lam :=
      (hasDerivAt_energyOfLambda tb hlam0).continuousAt
    obtain ⟨u, hu, _⟩ := resolvent_unit_factor (tbBlockOp tb)
      (hrH.trans_le (norm_energyOfLambda_ge tb hnorm))
    exact (((Complex.continuous_exp.continuousAt.comp
      (((continuousAt_const.mul hEcont).mul continuousAt_const).div_const _)).mul
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_zpow₀ lam (-2)
        (Or.inl hlam0))))).smul ((hu ▸ NormedRing.inverse_continuousAt u).comp
      (f := fun z : ℂ ↦ tb.energyOfLambda z • (1 : SplitHilbert →L[ℂ] SplitHilbert) - tbBlockOp tb)
      ((hEcont.smul continuousAt_const).sub continuousAt_const))).continuousWithinAt
  have hbase : timeEvolCLM (tbBlockOp tb) t ℏ = -(2 * Real.pi * Complex.I)⁻¹ •
      ∮ lam in C(0, r), (Complex.exp (-Complex.I * tb.energyOfLambda lam * (t : ℂ) / (ℏ : ℂ)) *
        (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ)))) •
        Ring.inverse (tb.energyOfLambda lam • (1 : SplitHilbert →L[ℂ] SplitHilbert) -
          tbBlockOp tb) := by
    rw [timeEvolCLM_def, ← normExp_eq_joukowsky_circleIntegral tb (tbBlockOp tb)
      (-(Complex.I * (t : ℂ) / (ℏ : ℂ))) hr0 hr1 hrH]
    exact congrArg _ (circleIntegral.integral_congr hr0.le fun lam _ ↦ by
      rw [show -(Complex.I * (t : ℂ) / (ℏ : ℂ)) * tb.energyOfLambda lam =
        -Complex.I * tb.energyOfLambda lam * (t : ℂ) / (ℏ : ℂ) by ring])
  have hleft := congrArg feshbachSandwich hbase
  rw [map_smul, ← feshbachSandwich.circleIntegral_comp_comm hint] at hleft
  exact hleft.trans (congrArg _ (circleIntegral.integral_congr hr0.le fun lam _ ↦ by
    simp only [feshbachSandwich, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]))

/-! ### 2. Joukowsky Variable Change (`eq1180` ↔ `eq1190`) and Orientation Reversal (`L1678`) -/
/-- Exact Joukowsky algebraic integrand conversion (`L1673`--`L1674`) without contour flip. -/
theorem joukowsky_integrand_algebra (W lam lam_n : ℂ) (hW : W ≠ 0) :
    ((1 / W) * (1 / (lam_n⁻¹ - lam⁻¹))) * (-W * (1 - lam ^ (-2 : ℤ))) =
      -((1 / (lam⁻¹ - lam_n⁻¹)) * (-1 + lam ^ (-2 : ℤ))) := by
  rw [show lam⁻¹ - lam_n⁻¹ = -(lam_n⁻¹ - lam⁻¹) by ring, div_neg,
    show (-1 + lam ^ (-2 : ℤ)) = -(1 - lam ^ (-2 : ℤ)) by ring]; field_simp [hW]
/-- Algebraic conversion between `eq1180` (`λ`-plane) and `eq1190` (`k`-plane) integrands. -/
theorem joukowsky_to_brillouinZone_integrand (a : ℝ) (k lam_n : ℂ) :
    let lam := Complex.exp (Complex.I * k * (a : ℂ))
    (1 / (2 * Real.pi * Complex.I)) * (1 / (lam⁻¹ - lam_n⁻¹)) *
        (-1 + lam ^ (-2 : ℤ)) * (Complex.I * (a : ℂ) * lam) =
      ((a : ℂ) / (Real.pi * Complex.I)) *
        (Complex.sin (k * (a : ℂ)) / (Complex.exp (-Complex.I * k * (a : ℂ)) - lam_n⁻¹)) := by
  intro lam; have hne : lam ≠ 0 := Complex.exp_ne_zero _
  have hinv : lam⁻¹ = Complex.exp (-Complex.I * k * (a : ℂ)) := by
    dsimp only [lam]; rw [← Complex.exp_neg]; congr 1; ring
  have hsin : (-1 + lam ^ (-2 : ℤ)) * lam = -(2 * Complex.I * Complex.sin (k * (a : ℂ))) := by
    have hl : (-1 + lam⁻¹ * lam⁻¹) * lam = lam⁻¹ - lam := by
      linear_combination (inv_mul_cancel₀ hne) * lam⁻¹
    rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by norm_num, zpow_add₀ hne, zpow_neg_one, hl, hinv,
      Complex.sin]; dsimp only [lam]
    rw [show k * (a : ℂ) * Complex.I = Complex.I * k * (a : ℂ) by ring,
      show -(k * (a : ℂ)) * Complex.I = -Complex.I * k * (a : ℂ) by ring]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [← hinv]; by_cases hden : lam⁻¹ - lam_n⁻¹ = 0
  · simp [hden]
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show (1 / (2 * Real.pi * Complex.I)) * (1 / (lam⁻¹ - lam_n⁻¹)) * (-1 + lam ^ (-2 : ℤ)) *
        (Complex.I * (a : ℂ) * lam) = (1 / (2 * Real.pi * Complex.I)) * (1 / (lam⁻¹ - lam_n⁻¹)) *
        (Complex.I * (a : ℂ) * ((-1 + lam ^ (-2 : ℤ)) * lam)) by ring, hsin]
    field_simp [hpi, Complex.I_ne_zero, hden]; rw [Complex.I_sq]; ring
/-- Contour integrand in the `λ`-plane for a single resonant/anti-resonant mode `λ_n` (`eq1180`). -/
def joukowskyModeIntegrand (tb : TightBindingImpurity) (lam_n lam : ℂ) (t ℏ : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) *
    (1 / (lam⁻¹ - lam_n⁻¹)) * (-1 + lam ^ (-2 : ℤ))
/-- Single-mode Brillouin-zone integral `χₙ(t)` (`L3184` / `eq1190`). -/
def chiMode (tb : TightBindingImpurity) (K_n : ℂ) (t ℏ : ℝ) : ℂ :=
  ((tb.a : ℂ) / (Real.pi * Complex.I)) *
    ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a),
      Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) *
        Complex.sin ((k : ℂ) * (tb.a : ℂ)) / (Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) -
          Complex.exp (-Complex.I * K_n * (tb.a : ℂ)))
theorem joukowskyModeIntegrand_def (tb : TightBindingImpurity) (lam_n lam : ℂ) (t ℏ : ℝ) :
    joukowskyModeIntegrand tb lam_n lam t ℏ = (2 * Real.pi * Complex.I)⁻¹ *
      Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) *
      (1 / (lam⁻¹ - lam_n⁻¹)) * (-1 + lam ^ (-2 : ℤ)) := by rfl
theorem chiMode_def (tb : TightBindingImpurity) (K_n : ℂ) (t ℏ : ℝ) :
    chiMode tb K_n t ℏ = ((tb.a : ℂ) / (Real.pi * Complex.I)) *
      ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a),
        Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) *
          Complex.sin ((k : ℂ) * (tb.a : ℂ)) / (Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) -
            Complex.exp (-Complex.I * K_n * (tb.a : ℂ))) := by rfl
private lemma joukowskyModeIntegrand_eq_quot (tb : TightBindingImpurity) (lam_n lam : ℂ)
    (t ℏ : ℝ) (hlam : lam ≠ 0) :
    joukowskyModeIntegrand tb lam_n lam t ℏ = ((2 * Real.pi * Complex.I)⁻¹ *
      Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) *
      ((1 - lam ^ 2) / (1 - lam * lam_n⁻¹))) * (lam - 0)⁻¹ := by
  rw [joukowskyModeIntegrand_def, sub_zero]; by_cases hsub : 1 - lam * lam_n⁻¹ = 0
  · have hsub' : lam⁻¹ - lam_n⁻¹ = 0 := by
      linear_combination lam⁻¹ * hsub + lam_n⁻¹ * inv_mul_cancel₀ hlam
    simp [hsub, hsub']
  · have hsub' : lam⁻¹ - lam_n⁻¹ ≠ 0 :=
      fun h ↦ hsub (by linear_combination -mul_inv_cancel₀ hlam + lam * h)
    rw [zpow_neg lam 2]; field_simp [hlam, hsub, hsub']; ring
private lemma joukowskyModeIntegrand_differentiableAt (tb : TightBindingImpurity) {lam_n lam : ℂ}
    (hlam : lam ≠ 0) (hneq : lam ≠ lam_n) (t ℏ : ℝ) :
    DifferentiableAt ℂ (fun z ↦ joukowskyModeIntegrand tb lam_n z t ℏ) lam :=
  (((((Complex.differentiableAt_exp.comp lam ((differentiableAt_id.add
    (differentiableAt_id.inv hlam)).const_mul _)).const_mul _)).mul
    ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id.inv hlam).sub_const _)
      (fun h ↦ hneq (inv_injective (sub_eq_zero.mp h))))).mul
    ((differentiableAt_const (-1 : ℂ)).add (differentiableAt_zpow.mpr (Or.inl hlam))))
/-- Invariance of the Joukowsky `C₂` contour integral across `0 < r ≤ 1` when `1 < ‖λ_n‖`. -/
theorem circleIntegral_joukowskyModeIntegrand_eq_of_le_one (tb : TightBindingImpurity)
    {lam_n : ℂ} (hnorm : 1 < ‖lam_n‖) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (t ℏ : ℝ) :
    (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      ∮ lam in C(0, 1), joukowskyModeIntegrand tb lam_n lam t ℏ := by
  have hdiff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) r,
      DifferentiableAt ℂ (fun w ↦ joukowskyModeIntegrand tb lam_n w t ℏ) z := fun z hz ↦
    joukowskyModeIntegrand_differentiableAt tb
      (norm_ne_zero_iff.mp (lt_of_lt_of_le hr0 (by simpa [Metric.mem_ball, dist_zero_right]
        using hz.2)).ne')
      (fun h ↦ (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1)
        hnorm).ne (congrArg norm h)) t ℏ
  refine (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr0 hr1
    Set.countable_empty (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt)
    fun z hz ↦ hdiff z ⟨Metric.ball_subset_closedBall hz.1.1,
      fun hb ↦ hz.1.2 (Metric.ball_subset_closedBall hb)⟩).symm
/-- Equivalence between `eq1180` (`C₂`) and `eq1190` (`chiMode`) for `1 < ‖exp(i K_n a)‖`. -/
theorem circleIntegral_joukowskyModeIntegrand_eq_chiMode (tb : TightBindingImpurity) (K_n : ℂ)
    (hnorm : 1 < ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (t ℏ : ℝ) :
    (∮ lam in C(0, r),
        joukowskyModeIntegrand tb (Complex.exp (Complex.I * K_n * (tb.a : ℂ))) lam t ℏ) =
      chiMode tb K_n t ℏ := by
  rw [circleIntegral_joukowskyModeIntegrand_eq_of_le_one tb hnorm hr0 hr1 t ℏ]
  let lam_n := Complex.exp (Complex.I * K_n * (tb.a : ℂ))
  let g : ℝ → ℂ := fun θ ↦
    deriv (circleMap 0 1) θ • joukowskyModeIntegrand tb lam_n (circleMap 0 1 θ) t ℏ
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g]; rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 1 θ]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  have hscale := intervalIntegral.integral_comp_mul_right g tb.ha.ne'
    (a := -Real.pi / tb.a) (b := Real.pi / tb.a)
  rw [div_mul_cancel₀ _ tb.ha.ne', div_mul_cancel₀ _ tb.ha.ne'] at hscale
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = _
  have hsub : (∫ θ in (-Real.pi)..Real.pi, g θ) =
      tb.a • ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), g (k * tb.a) := by
    rw [hscale, smul_smul, mul_inv_cancel₀ tb.ha.ne', one_smul]
  rw [hshift, hsub, chiMode_def, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun k _ ↦ ?_
  have hcm : circleMap 0 1 (k * tb.a) = Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) := by
    simp only [circleMap, zero_add, Complex.ofReal_mul, Complex.ofReal_one, one_mul]; congr 1; ring
  have hexp_E : Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) *
      (circleMap 0 1 (k * tb.a) + (circleMap 0 1 (k * tb.a))⁻¹)) =
      Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) := by
    rw [hcm, ← tb.energyOfLambda_exp (k : ℂ), TightBindingImpurity.energyOfLambda_apply]
    congr 1; ring
  have hlamn_inv : lam_n⁻¹ = Complex.exp (-Complex.I * K_n * (tb.a : ℂ)) := by
    dsimp only [lam_n]; rw [← Complex.exp_neg]; congr 1; ring
  have halg := joukowsky_to_brillouinZone_integrand tb.a (k : ℂ) lam_n
  dsimp only [g] at halg ⊢
  rw [smul_eq_mul, deriv_circleMap, joukowskyModeIntegrand_def, hexp_E, hcm, ← hlamn_inv,
    ← one_div (2 * Real.pi * Complex.I)]
  linear_combination Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) * halg
/-- Residue evaluation of the `C₂` contour integral at `t = 0`: `(∮_{|λ|=r} eq1180) = 1`. -/
theorem circleIntegral_joukowskyModeIntegrand_t0 (tb : TightBindingImpurity) {lam_n : ℂ}
    (hnorm : 1 < ‖lam_n‖) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ℏ : ℝ) :
    (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam 0 ℏ) = 1 := by
  rw [circleIntegral_joukowskyModeIntegrand_eq_of_le_one tb hnorm hr0 hr1 0 ℏ]
  let f : ℂ → ℂ := fun z ↦ (2 * Real.pi * Complex.I)⁻¹ * ((1 - z ^ 2) / (1 - z * lam_n⁻¹))
  have hcongr : (∮ lam in C(0, 1), joukowskyModeIntegrand tb lam_n lam 0 ℏ) =
      ∮ lam in C(0, 1), (lam - 0)⁻¹ • f lam :=
    circleIntegral.integral_congr zero_le_one fun lam hlam ↦ by
      have hm : ‖lam‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hlam
      rw [joukowskyModeIntegrand_eq_quot tb lam_n lam 0 ℏ
        (norm_ne_zero_iff.mp (by rw [hm]; exact one_ne_zero)), Complex.ofReal_zero,
        mul_zero, zero_div, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul, mul_comm (lam - 0)⁻¹]
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 1) := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hden : 1 - z * lam_n⁻¹ ≠ 0 := fun h ↦ by
      have hlt : ‖z * lam_n⁻¹‖ < 1 := by
        rw [norm_mul, norm_inv]
        exact (mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg lam_n)) hz1).trans_lt
          (inv_lt_one_of_one_lt₀ hnorm)
      rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact hlt.false
    exact ((((differentiable_const (1 : ℂ)).sub (differentiable_id.pow 2) z).div
      ((differentiable_const (1 : ℂ)).sub (differentiable_id.mul_const lam_n⁻¹) z) hden).const_mul
      _).differentiableWithinAt
  rw [hcongr, hf_diff.circleIntegral_sub_inv_smul (Metric.mem_ball_self zero_lt_one)]
  dsimp only [f]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    zero_mul, div_one, mul_one, smul_eq_mul]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
/-- **Initial value `χₙ(0) = 1`** (`eq1190` / `L3184`) for `1 < ‖e^{i K_n a}‖`. -/
theorem chiMode_zero (tb : TightBindingImpurity) {K_n : ℂ}
    (hnorm : 1 < ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖) (ℏ : ℝ) :
    chiMode tb K_n 0 ℏ = 1 :=
  (circleIntegral_joukowskyModeIntegrand_eq_chiMode tb K_n hnorm zero_lt_one le_rfl 0 ℏ).symm.trans
    (circleIntegral_joukowskyModeIntegrand_t0 tb hnorm zero_lt_one le_rfl ℏ)
/-- Vanishing first moment `∑ n, λ_n |ψ_n⟩⟨ψ̃_n| = 0` for the companion eigenbasis (`eq1065`). -/
theorem sum_lam_smul_vecMulVec_eq_zero {N : ℕ} (qp : QuadraticPencil N)
    (lam_n : Fin (2 * N) → ℂ) (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hEig : ∀ n, qp.matA *ᵥ Ψ n = lam_n n • (qp.matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) :
    let ψ : Fin (2 * N) → (Fin N → ℂ) := fun n ↦ (QuadraticPencil.matC N)ᵀ *ᵥ Ψ n
    ∑ n : Fin (2 * N), lam_n n • Matrix.vecMulVec (ψ n) (ψ n) = 0 := by
  dsimp only
  have hDC : (QuadraticPencil.matD N)ᵀ * QuadraticPencil.matC N = 0 := by
    ext i j; simp [Matrix.mul_apply, QuadraticPencil.matD_def, QuadraticPencil.matC_def,
      Fintype.sum_sum_type]
  have hM := congrArg (fun M ↦ (QuadraticPencil.matD N)ᵀ * M * QuadraticPencil.matC N)
    (matU_mul_matU_transpose_mul_matB qp Ψ hOrth)
  simp only [Matrix.mul_one, hDC, Matrix.mul_assoc] at hM
  rw [matB_mul_matC, ← Matrix.mul_assoc (matU Ψ), ← Matrix.mul_assoc (QuadraticPencil.matD N)ᵀ,
    matU_mul_matU_transpose_eq_sum, Matrix.mul_sum, Matrix.sum_mul] at hM
  rw [← hM]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hlift := ((linearization_general_iff qp (lam_n n) (Ψ n)).mp
    (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hEig n, sub_self])).1
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]
  conv_rhs => rw [hlift, matC_transpose_mulVec_pencilLift, matD_transpose_mulVec_pencilLift]
  conv_lhs => rw [hlift, matC_transpose_mulVec_pencilLift]
  ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
private lemma matrixToSystemOp_sum {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    matrixToSystemOp (∑ i ∈ s, M i) = ∑ i ∈ s, matrixToSystemOp (M i) := by
  ext v k; simp [matrixToSystemOp_apply, Matrix.sum_apply, Finset.sum_mul, Finset.sum_add_distrib]
private lemma blockOp_topLeft_sum {ι : Type*} (s : Finset ι)
    (T : ι → (SystemVec →L[ℂ] SystemVec)) :
    ContinuousLinearMap.blockOp (∑ i ∈ s, T i) (0 : EnvSpace →L[ℂ] SystemVec)
        (0 : SystemVec →L[ℂ] EnvSpace) (0 : EnvSpace →L[ℂ] EnvSpace) =
      ∑ i ∈ s, ContinuousLinearMap.blockOp (T i) 0 0 0 := by
  induction s using Finset.cons_induction with
  | empty => ext x; simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih, ← ContinuousLinearMap.blockOp_add]; simp
/-- **Assembled operator-level `eq1180`**: Feshbach-projected propagator as a finite sum of
`λ`-plane contour integrals over `C(0, r)` weighted by resonant-state outer products. -/
theorem feshbachP_timeEvol_eq_eq1180 (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hrH : ‖tbBlockOp tb‖ < tb.W * (r⁻¹ - r)) (hrlam : ∀ n, r < ‖lam_n n‖) (t ℏ : ℝ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP =
      ∑ n : Fin 4, (∮ lam in C(0, r), joukowskyModeIntegrand tb (lam_n n) lam t ℏ) •
        ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0 := by
  dsimp only; set ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  set P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) :=
    fun n ↦ ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  rw [feshbachP_timeEvol_eq_joukowsky_circleIntegral tb t ℏ hr0 hr1 hrH,
    ← circleIntegral.integral_smul]
  have hcongr : (∮ lam in C(0, r), (-(2 * Real.pi * Complex.I)⁻¹) •
        ((Complex.exp (-Complex.I * tb.energyOfLambda lam * (t : ℂ) / (ℏ : ℂ)) *
          (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ)))) •
          (feshbachP ∘L Ring.inverse (tb.energyOfLambda lam •
            (1 : SplitHilbert →L[ℂ] SplitHilbert) - tbBlockOp tb) ∘L feshbachP))) =
      ∮ lam in C(0, r), ∑ n : Fin 4, joukowskyModeIntegrand tb (lam_n n) lam t ℏ • P_n n :=
    circleIntegral.integral_congr hr0.le fun lam hlam ↦ by
      have hnr : ‖lam‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hlam
      have hlam0 : lam ≠ 0 := norm_ne_zero_iff.mp (hnr ▸ hr0.ne')
      obtain ⟨uH, huH, _⟩ := resolvent_unit_factor (tbBlockOp tb)
        (hrH.trans_le (norm_energyOfLambda_ge tb hnr))
      have hEff := (isUnit_energy_sub_tbBlockOp_iff tb (hnr ▸ hr1) hlam0).mp ⟨uH, huH⟩
      let M : Matrix (Fin 2) (Fin 2) ℂ :=
        tb.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tb.effectiveMatrix lam
      have hMop : tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
          tbEffectiveOp tb lam = matrixToSystemOp M := by
        rw [tbEffectiveOp_def, ← ContinuousLinearMap.one_def, ← matrixToSystemOp_one,
          ← matrixToSystemOp_smul, ← matrixToSystemOp_sub]
      have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr
        ((isUnit_matrixToSystemOp_iff M).mp (hMop ▸ hEff))
      have hMinv : Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
          tbEffectiveOp tb lam) = matrixToSystemOp M⁻¹ := by
        rw [hMop]; exact Ring.inverse_unit (⟨matrixToSystemOp M, matrixToSystemOp M⁻¹,
          by rw [← matrixToSystemOp_mul, Matrix.mul_nonsing_inv M hMdet, matrixToSystemOp_one],
          by rw [← matrixToSystemOp_mul, Matrix.nonsing_inv_mul M hMdet, matrixToSystemOp_one]⟩ :
          (SystemVec →L[ℂ] SystemVec)ˣ)
      have hqp := ofTightBinding_eq_ofFeshbach tb
      have hres := (resolvent_expansion_eq1160 (QuadraticPencil.ofTightBinding tb)
        (tbH_PP tb) (tbPHQHP tb) hW hlam0 (hqp ▸ QuadraticPencil.ofFeshbach_hSys _ _ _ _ _)
        (hqp ▸ QuadraticPencil.ofFeshbach_thetaMat _ _ _ _ _) lam_n Ψ hEig hOrth
        (fun n h ↦ (hnr ▸ hrlam n).ne' (congrArg norm h)) hn0).2
      rw [← effectiveMatrix_eq_generalEffectiveMatrix tb lam,
        ← TightBindingImpurity.energyOfLambda_apply tb lam] at hres
      have hproj : feshbachP ∘L Ring.inverse (tb.energyOfLambda lam •
            (1 : SplitHilbert →L[ℂ] SplitHilbert) - tbBlockOp tb) ∘L feshbachP =
          ∑ n : Fin 4, ((1 / (tb.W : ℂ)) * (1 / ((lam_n n)⁻¹ - lam⁻¹))) • P_n n := by
        change feshbachP ∘L Ring.inverse (tb.energyOfLambda lam •
            ContinuousLinearMap.id ℂ SplitHilbert - tbBlockOp tb) ∘L feshbachP = _
        rw [(tbBlockOp_schur_resolvent tb (hnr ▸ hr1) hlam0 hEff).2.2, hMinv, show M⁻¹ =
          _ from hres,
          matrixToSystemOp_smul, matrixToSystemOp_sum, Finset.smul_sum, blockOp_topLeft_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [matrixToSystemOp_smul, smul_smul, one_div]
        ext x; exact WithLp.ofLp_injective 2 <| by simp [P_n, ψ]
      rw [hproj, Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_smul, smul_smul]; congr 1
      have hexp : Complex.exp (-Complex.I * tb.energyOfLambda lam * (t : ℂ) / (ℏ : ℂ)) =
          Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) := by
        rw [TightBindingImpurity.energyOfLambda_apply]; congr 1; ring
      rw [joukowskyModeIntegrand_def, hexp]
      linear_combination (-(2 * Real.pi * Complex.I)⁻¹ *
        Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹))) *
        joukowsky_integrand_algebra (tb.W : ℂ) lam (lam_n n) hW
  have hint : ∀ n : Fin 4, CircleIntegrable
      (fun lam ↦ joukowskyModeIntegrand tb (lam_n n) lam t ℏ • P_n n) 0 r := fun n ↦
    ContinuousOn.circleIntegrable hr0.le <| ContinuousOn.smul
      (f := fun lam : ℂ ↦ joukowskyModeIntegrand tb (lam_n n) lam t ℏ) (g := fun _ : ℂ ↦ P_n n)
      (fun lam hlam ↦ by
        have hnr : ‖lam‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hlam
        exact (joukowskyModeIntegrand_differentiableAt tb (norm_ne_zero_iff.mp (hnr ▸ hr0.ne'))
          (fun h ↦ (hrlam n).ne' (hnr ▸ congrArg norm h.symm)) t ℏ).continuousAt.continuousWithinAt)
      continuousOn_const
  rw [hcongr]
  have hsum : (∮ lam in C(0, r), ∑ n : Fin 4, joukowskyModeIntegrand tb (lam_n n) lam t ℏ •
        P_n n) = ∑ n : Fin 4, ∮ lam in C(0, r),
        joukowskyModeIntegrand tb (lam_n n) lam t ℏ • P_n n := by
    simp_rw [Fin.sum_univ_four]
    have h01 := circleIntegral.integral_add (hint 0) (hint 1)
    have h012 := circleIntegral.integral_add ((hint 0).add (hint 1)) (hint 2)
    have h0123 := circleIntegral.integral_add (((hint 0).add (hint 1)).add (hint 2)) (hint 3)
    simp only [Pi.add_apply] at h01 h012 h0123; rw [h0123, h012, h01]
  rw [hsum]; simp only [circleIntegral.integral_smul_const, P_n, ψ]
/-- **Assembled operator-level `eq1190`**: when `1 < ‖λ_n‖` and `exp(i K_n a) = λ_n`,
`P U(t) P = ∑ n, χ_n(t) • |ψ_n⟩⟨ψ̃_n|`. -/
theorem feshbachP_timeEvol_eq_eq1190 (tb : TightBindingImpurity)
    (lam_n K_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hnorm : ∀ n, 1 < ‖lam_n n‖)
    (hK : ∀ n, Complex.exp (Complex.I * K_n n * (tb.a : ℂ)) = lam_n n) (t ℏ : ℝ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP =
      ∑ n : Fin 4, chiMode tb (K_n n) t ℏ •
        ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0 := by
  dsimp only; let D : ℝ := ‖tbBlockOp tb‖ + tb.W + 1
  have hD : 0 < D := by dsimp only [D]; linarith [norm_nonneg (tbBlockOp tb), tb.hW]
  let r : ℝ := min (1 / 2) (tb.W / (2 * D))
  have hr0 : 0 < r := lt_min (by norm_num) (div_pos tb.hW (by positivity))
  have hr12 : r ≤ 1 / 2 := min_le_left _ _; have hr1 : r < 1 := lt_of_le_of_lt hr12 (by norm_num)
  have hrH : ‖tbBlockOp tb‖ < tb.W * (r⁻¹ - r) := by
    have h1 : 2 * D * r ≤ tb.W := (le_div_iff₀' (by positivity : 0 < 2 * D)).mp (min_le_right _ _)
    have hmul : 2 * D ≤ tb.W * r⁻¹ :=
      (by field_simp [hr0.ne'] : 2 * D = (2 * D * r) * r⁻¹).trans_le (by gcongr)
    dsimp only [D] at hmul; nlinarith [norm_nonneg (tbBlockOp tb), tb.hW]
  rw [feshbachP_timeEvol_eq_eq1180 tb lam_n Ψ hEig hOrth
    (fun n ↦ norm_ne_zero_iff.mp (zero_lt_one.trans (hnorm n)).ne') hr0 hr1 hrH
    (fun n ↦ hr1.trans (hnorm n)) t ℏ]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [← hK n, circleIntegral_joukowskyModeIntegrand_eq_chiMode tb (K_n n)
      (hK n ▸ hnorm n) hr0 hr1.le t ℏ]
private lemma circle_pt_norm_re_im {r : ℝ} (hr0 : 0 < r) (φ : ℝ) :
    let lam : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    ‖lam‖ = r ∧ lam.re = r * Real.cos φ ∧ lam.im = r * Real.sin φ :=
  ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one],
   by rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re,
     Complex.sin_ofReal_im],
   by rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]⟩
private lemma energyOfLambda_polar_re_im (tb : TightBindingImpurity) {r : ℝ} (hr0 : 0 < r)
    (φ : ℝ) :
    let lam : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    (tb.energyOfLambda lam).re = -tb.W * (r + r⁻¹) * Real.cos φ ∧
      (tb.energyOfLambda lam).im = -tb.W * (r * Real.sin φ) * (r ^ 2 - 1) / r ^ 2 := by
  have hlam0 : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
  obtain ⟨hn, hcr, hci⟩ := circle_pt_norm_re_im hr0 φ
  obtain ⟨hre, him⟩ := energyOfLambda_re_im tb hlam0
  rw [hn, hcr] at hre; rw [hn, hci] at him; exact ⟨by rw [hre]; field_simp [hr0.ne'], him⟩
/-- Orientation-reversal sign check for the Joukowsky variable change `E(λ) = -W(λ + λ⁻¹)` on
`0 < |λ| < 1` (`RMP-Hatano-Ordonez.tex:1678`, Fig. 15(b)): CCW `C₁` pulls back to clockwise `-C₂`,
and inverting `-C₂` to CCW `C₂` supplies the minus sign cancelling the algebraic minus sign in
`joukowsky_integrand_algebra` to yield `+1` at `t = 0` (`eq1180`), while omitting the inversion
yields `-1 ≠ 1`. -/
theorem joukowsky_orientation_reversal_sign_check :
    let tb := TightBindingImpurity.tableOneBenchmark
    let lam₁ := tableOneLam₁
    (∀ (r : ℝ), 0 < r → r < 1 → ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
      0 < (tb.energyOfLambda ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).im ∧
      StrictMonoOn (fun ψ : ℝ ↦
        (tb.energyOfLambda ((r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))).re)
        (Set.Icc 0 Real.pi)) ∧
    ((∀ lam : ℂ,
      ((1 / (tb.W : ℂ)) * (1 / (lam₁⁻¹ - lam⁻¹))) * (-(tb.W : ℂ) * (1 - lam ^ (-2 : ℤ))) =
        -((1 / (lam⁻¹ - lam₁⁻¹)) * (-1 + lam ^ (-2 : ℤ)))) ∧
      (∮ lam in C(0, (1 / 2 : ℝ)), joukowskyModeIntegrand tb lam₁ lam 0 1) = 1 ∧
      -(∮ lam in C(0, (1 / 2 : ℝ)), joukowskyModeIntegrand tb lam₁ lam 0 1) = -1 ∧
      -(∮ lam in C(0, (1 / 2 : ℝ)), joukowskyModeIntegrand tb lam₁ lam 0 1) ≠ 1) := by
  dsimp only; refine ⟨fun r hr0 hr1 φ hφ ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [(energyOfLambda_polar_re_im _ hr0 φ).2]; have hneg : r ^ 2 - 1 < 0 := by nlinarith
    have hp := mul_pos TightBindingImpurity.tableOneBenchmark.hW
      (mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2))
    exact div_pos (by nlinarith) (sq_pos_of_pos hr0)
  · intro ψ₁ hψ₁ ψ₂ hψ₂ hlt; dsimp only
    rw [(energyOfLambda_polar_re_im _ hr0 ψ₁).1, (energyOfLambda_polar_re_im _ hr0 ψ₂).1]
    have hcos := Real.strictAntiOn_cos hψ₁ hψ₂ hlt
    nlinarith [mul_pos TightBindingImpurity.tableOneBenchmark.hW (add_pos hr0 (inv_pos.mpr hr0))]
  · have hW : (TightBindingImpurity.tableOneBenchmark.W : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr TightBindingImpurity.tableOneBenchmark.hW.ne'
    have hnorm : 1 < ‖tableOneLam₁‖ := by
      nlinarith [tableOneBenchmark_roots_tab1.1.2.2, norm_nonneg tableOneLam₁]
    have hci := circleIntegral_joukowskyModeIntegrand_t0
      TightBindingImpurity.tableOneBenchmark hnorm (r := 1 / 2) (by norm_num) (by norm_num) 1
    exact ⟨fun lam ↦ joukowsky_integrand_algebra _ lam tableOneLam₁ hW,
      hci, by rw [hci], by rw [hci]; norm_num⟩

/-! ### 3. Essential Singularity Semicircle Vanishing Bounds (`fig17(a)`, `fig17(b)`) -/
/-- Exact modulus of the Joukowsky exponential kernel on `|λ| = r` (`fig17(a)`--`(b)`). -/
theorem norm_exp_joukowsky_phase (W t ℏ : ℝ) {r : ℝ} (hr0 : 0 < r) (φ : ℝ) :
    let lam : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    ‖Complex.exp ((Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ)) * (lam + lam⁻¹))‖ =
      Real.exp ((W * t / ℏ) * (r⁻¹ - r) * Real.sin φ) := by
  intro lam
  have hinv : lam⁻¹ = ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := by
    dsimp only [lam]; rw [mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]; congr 2; ring
  have him : (lam + lam⁻¹).im = (r - r⁻¹) * Real.sin φ := by
    have h1 := (circle_pt_norm_re_im hr0 φ).2.2
    have h2 : (((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))).im = -(r⁻¹ * Real.sin φ) := by
      have h := (circle_pt_norm_re_im (inv_pos.mpr hr0) (-φ)).2.2
      rw [Real.sin_neg] at h; convert h using 2 <;> push_cast <;> ring
    dsimp only [lam] at hinv h1 ⊢; rw [hinv, Complex.add_im, h1, h2]; ring
  rw [Complex.norm_exp, show Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ) =
    Complex.I * ((W * t / ℏ : ℝ) : ℂ) by push_cast; ring, mul_assoc, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, him]; congr 1; ring
/-- Pullback integrand of `eq1180` along the circle arc `λ = r e^{i φ}` (`fig17`). -/
def joukowskyArcIntegrand (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ r φ : ℝ) : ℂ :=
  let lam : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  joukowskyModeIntegrand tb lam_n lam t ℏ * (Complex.I * lam)
theorem joukowskyArcIntegrand_def (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ r φ : ℝ) :
    joukowskyArcIntegrand tb lam_n t ℏ r φ =
      joukowskyModeIntegrand tb lam_n ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) t ℏ *
        (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) := by rfl
private lemma joukowskyArcIntegrand_eq (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ : ℝ)
    {r : ℝ} (hr0 : 0 < r) (φ : ℝ) :
    let lam : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    joukowskyArcIntegrand tb lam_n t ℏ r φ = (2 * (Real.pi : ℂ))⁻¹ *
      Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) *
      ((1 - lam ^ 2) / (1 - lam * lam_n⁻¹)) := by
  intro lam
  have hlam : lam ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
  rw [joukowskyArcIntegrand_def]
  change joukowskyModeIntegrand tb lam_n lam t ℏ * (Complex.I * lam) = _
  rw [joukowskyModeIntegrand_eq_quot tb lam_n lam t ℏ hlam, sub_zero]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero, hlam]
private lemma continuous_circleLam {r : ℝ} :
    Continuous (fun φ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :=
  continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))
private lemma continuous_joukowskyArcIntegrand (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (t ℏ : ℝ) {r : ℝ} (hr0 : 0 < r) (hrn : r ≠ ‖lam_n‖) :
    Continuous (fun φ : ℝ ↦ joukowskyArcIntegrand tb lam_n t ℏ r φ) := by
  simp_rw [joukowskyArcIntegrand_eq tb lam_n t ℏ hr0]
  have hne0 : ∀ φ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
    fun _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
  have hden : ∀ φ : ℝ, 1 - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * lam_n⁻¹ ≠ 0 := fun φ h ↦ by
    have hn : ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * lam_n⁻¹‖ = 1 := by
      rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul, (circle_pt_norm_re_im hr0 φ).1, norm_inv] at hn
    exact hrn (by rw [← one_mul ‖lam_n‖, ← hn]; field_simp [(norm_pos_iff.mpr hlamn).ne'])
  exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    (continuous_circleLam.add (continuous_circleLam.inv₀ hne0))))).mul
    ((continuous_const.sub (continuous_circleLam.pow 2)).div
      (continuous_const.sub (continuous_circleLam.mul continuous_const)) hden)
private lemma norm_inv_two_pi_exp_mul (W t ℏ : ℝ) {r : ℝ} (hr : 0 < r) (φ : ℝ) (z : ℂ) :
    let lam : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    ‖(2 * (Real.pi : ℂ))⁻¹ *
        Complex.exp (Complex.I * (W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) * z‖ =
      (2 * Real.pi)⁻¹ * Real.exp ((W * t / ℏ) * (r⁻¹ - r) * Real.sin φ) * ‖z‖ := by
  intro lam; rw [norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_exp_joukowsky_phase W t ℏ hr φ]
private lemma norm_one_sub_mul_inv_ge {lam_n : ℂ} (hlamn : lam_n ≠ 0) {R : ℝ}
    (hRn : 2 * ‖lam_n‖ ≤ R) (φ : ℝ) :
    R / (2 * ‖lam_n‖) ≤ ‖1 - ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) * lam_n⁻¹‖ := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hRn
  have hsub := norm_sub_norm_le (((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) * lam_n⁻¹) 1
  rw [norm_sub_rev, norm_one, norm_mul, (circle_pt_norm_re_im hR0 φ).1, norm_inv,
    ← div_eq_mul_inv] at hsub
  have hn : 0 < ‖lam_n‖ := norm_pos_iff.mpr hlamn
  have h1 : 1 ≤ R / (2 * ‖lam_n‖) := (one_le_div (by positivity)).mpr hRn
  have h2 : R / ‖lam_n‖ = 2 * (R / (2 * ‖lam_n‖)) := by ring
  linarith
private lemma tendsto_integral_exp_decay {l : Filter ℝ} [l.IsCountablyGenerated] {G : ℝ → ℝ → ℂ}
    (s f : ℝ → ℝ) {a b : ℝ} (M : ℝ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hmeas : ∀ᶠ r in l, MeasureTheory.AEStronglyMeasurable (G r)
      (MeasureTheory.volume.restrict (Set.uIoc a b)))
    (hbound : ∀ᶠ r in l, ∀ φ, ‖G r φ‖ ≤ M * Real.exp (f φ * s r))
    (hs_nonneg : ∀ᶠ r in l, 0 ≤ s r) (hs_top : Filter.Tendsto s l Filter.atTop)
    (hf_le : ∀ φ ∈ Set.Ioc a b, f φ ≤ 0) (hf_lt : ∀ φ ∈ Set.Ioo a b, f φ < 0) :
    Filter.Tendsto (fun r : ℝ ↦ ∫ φ in a..b, G r φ) l (nhds 0) := by
  rw [show (0 : ℂ) = ∫ _ in a..b, (0 : ℂ) by simp]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    hmeas ((hbound.and hs_nonneg).mono fun r ⟨hb, hs⟩ ↦ Filter.Eventually.of_forall
      fun φ hφ ↦ (hb φ).trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (hf_le φ (Set.uIoc_of_le hab ▸ hφ)) hs))))
    intervalIntegrable_const ?_
  filter_upwards [MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume {φ : ℝ | ¬φ ≠ b} = 0)]
    with φ hne hφ
  rw [Set.uIoc_of_le hab] at hφ
  have hlim : Filter.Tendsto (fun r ↦ M * Real.exp (f φ * s r)) l (nhds 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
      (hs_top.const_mul_atTop_of_neg (hf_lt φ ⟨hφ.1, lt_of_le_of_ne hφ.2 hne⟩))).const_mul M
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hbound.mono fun r hb ↦ hb φ))
private lemma tendsto_smallSemicircle_zero (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (t ℏ : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hsin_le : ∀ φ ∈ Set.Ioc a b, (tb.W * t / ℏ) * Real.sin φ ≤ 0)
    (hsin_lt : ∀ φ ∈ Set.Ioo a b, (tb.W * t / ℏ) * Real.sin φ < 0) :
    Filter.Tendsto (fun r : ℝ ↦ ∫ φ in a..b, joukowskyArcIntegrand tb lam_n t ℏ r φ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let R₀ : ℝ := min (1 / 2) (‖lam_n‖ / 2)
  have hR₀ : 0 < R₀ := lt_min (by norm_num) (half_pos (norm_pos_iff.mpr hlamn))
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r ∈ Set.Ioo 0 R₀ :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hR₀) fun _ h p ↦ ⟨p, h⟩)
  refine tendsto_integral_exp_decay (fun r ↦ r⁻¹ - r) (fun φ ↦ (tb.W * t / ℏ) * Real.sin φ)
    (2 / Real.pi) hab (by positivity)
    (hev.mono fun r hr ↦ (continuous_joukowskyArcIntegrand tb hlamn t ℏ hr.1
      ((hr.2.trans_le (min_le_right _ _)).trans (half_lt_self
        (norm_pos_iff.mpr hlamn))).ne).aestronglyMeasurable)
    (hev.mono fun r hr φ ↦ ?_)
    (hev.mono fun r hr ↦ by
      have : r ≤ 1 / 2 := (hr.2.trans_le (min_le_left _ _)).le
      linarith [(one_lt_inv₀ hr.1).mpr (by linarith)])
    (((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_add ((continuous_neg (G := ℝ)).tendsto 0
      |>.mono_left nhdsWithin_le_nhds)).congr fun _ ↦ (sub_eq_add_neg _ _).symm)
    hsin_le hsin_lt
  have hr1 : r ≤ 1 / 2 := (hr.2.trans_le (min_le_left _ _)).le
  have hrn : r ≤ ‖lam_n‖ / 2 := (hr.2.trans_le (min_le_right _ _)).le
  let lam : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hlam_norm : ‖lam‖ = r := (circle_pt_norm_re_im hr.1 φ).1
  have hnum : ‖1 - lam ^ 2‖ ≤ 2 :=
    (norm_sub_le 1 (lam ^ 2)).trans (by rw [norm_one, norm_pow, hlam_norm]; nlinarith [hr.1])
  have hden : 1 / 2 ≤ ‖1 - lam * lam_n⁻¹‖ := by
    have hmul : ‖lam * lam_n⁻¹‖ ≤ 1 / 2 := by
      rw [norm_mul, hlam_norm, norm_inv, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right hrn (norm_nonneg _)).trans_eq
        (by rw [div_div_cancel_left₀ (norm_pos_iff.mpr hlamn).ne', one_div])
    linarith [norm_sub_norm_le 1 (lam * lam_n⁻¹), norm_one (α := ℂ)]
  have hquot : ‖(1 - lam ^ 2) / (1 - lam * lam_n⁻¹)‖ ≤ 4 :=
    norm_div (1 - lam ^ 2) _ ▸ (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq
      (by norm_num)
  rw [joukowskyArcIntegrand_eq tb lam_n t ℏ hr.1 φ, norm_inv_two_pi_exp_mul tb.W t ℏ hr.1 φ]
  exact (mul_le_mul_of_nonneg_left hquot (by positivity)).trans_eq (by ring)
/-- Vanishing of the lower small semicircle integral around `λ = 0` for `t > 0` (`fig17(a)`). -/
theorem tendsto_smallSemicircle_upper_zero (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) {t ℏ : ℝ} (ht : 0 < t) (hℏ : 0 < ℏ) :
    Filter.Tendsto (fun r : ℝ ↦ ∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ r φ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  have hc : 0 < tb.W * t / ℏ := div_pos (mul_pos tb.hW ht) hℏ
  tendsto_smallSemicircle_zero tb hlamn t ℏ (by linarith [Real.pi_pos])
    (fun _ hφ ↦ mul_nonpos_of_nonneg_of_nonpos hc.le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ.2 hφ.1.le))
    (fun _ hφ ↦ mul_neg_of_pos_of_neg hc (Real.sin_neg_of_neg_of_neg_pi_lt hφ.2 hφ.1))
/-- Vanishing of the upper small semicircle integral around `λ = 0` for `t < 0` (`fig17(b)`). -/
theorem tendsto_smallSemicircle_lower_zero (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) {t ℏ : ℝ} (ht : t < 0) (hℏ : 0 < ℏ) :
    Filter.Tendsto (fun r : ℝ ↦ ∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ r φ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  have hc : tb.W * t / ℏ < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg tb.hW ht) hℏ
  tendsto_smallSemicircle_zero tb hlamn t ℏ Real.pi_pos.le
    (fun _ hφ ↦ mul_nonpos_of_nonpos_of_nonneg hc.le
      (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le hφ.2))
    (fun _ hφ ↦ mul_neg_of_neg_of_pos hc (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2))
private lemma tendsto_R_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun R : ℝ ↦ R * Real.exp (-c * R)) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun R : ℝ ↦ (2 / c ^ 2) * R⁻¹) Filter.atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (2 / c ^ 2); rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.eventually_atTop.mpr ⟨0, fun R hR ↦ mul_nonneg hR (Real.exp_pos _).le⟩) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  have hcR : 0 ≤ c * R := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hcR 3; norm_num [Finset.sum_range_succ] at hsum
  have hsq : (c * R) ^ 2 / 2 ≤ Real.exp (c * R) := by linarith
  rw [show -c * R = -(c * R) from by ring, Real.exp_neg]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by linarith)).trans_eq
    (by field_simp [hc.ne', (by linarith : R ≠ 0)])
private lemma tendsto_largeSemicircle_subarc_general (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (t ℏ : ℝ) {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hsin : ∀ φ ∈ Set.Icc a b, c ≤ (tb.W * t / ℏ) * Real.sin φ) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ φ in a..b, joukowskyArcIntegrand tb lam_n t ℏ R φ)
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun R : ℝ ↦ |b - a| * ((2 * ‖lam_n‖ / Real.pi) *
      (R * Real.exp (-(c / 2) * R)))) Filter.atTop (nhds 0) := by
    have h := ((tendsto_R_mul_exp_neg_mul
      (half_pos hc)).const_mul (2 * ‖lam_n‖ / Real.pi)).const_mul |b - a|
    rwa [mul_zero, mul_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * ‖lam_n‖))] with R hR
  rw [mul_comm |b - a|]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦ ?_
  rw [Set.uIoc_of_le hab] at hφ
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hRn : 2 * ‖lam_n‖ ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  let lam : ℂ := (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hnum : ‖1 - lam ^ 2‖ ≤ 2 * R ^ 2 := (norm_sub_le 1 (lam ^ 2)).trans (by
    rw [norm_one, norm_pow, (circle_pt_norm_re_im hR0 φ).1]; nlinarith)
  have hquot : ‖(1 - lam ^ 2) / (1 - lam * lam_n⁻¹)‖ ≤ 4 * ‖lam_n‖ * R := by
    rw [norm_div]; refine (div_le_div₀ (by positivity) hnum (div_pos hR0 (by positivity))
      (norm_one_sub_mul_inv_ge hlamn hRn φ)).trans_eq ?_
    field_simp [hR0.ne', (norm_pos_iff.mpr hlamn).ne']; ring
  have hexp : Real.exp ((tb.W * t / ℏ) * (R⁻¹ - R) * Real.sin φ) ≤ Real.exp (-(c / 2) * R) := by
    apply Real.exp_le_exp.mpr
    have hRR : R / 2 ≤ R - R⁻¹ := by linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hR2]
    have hle : c * (R / 2) ≤ (tb.W * t / ℏ) * Real.sin φ * (R - R⁻¹) :=
      mul_le_mul (hsin φ ⟨hφ.1.le, hφ.2⟩) hRR (by linarith)
        (hc.le.trans (hsin φ ⟨hφ.1.le, hφ.2⟩))
    linarith [show (tb.W * t / ℏ) * (R⁻¹ - R) * Real.sin φ =
      -((tb.W * t / ℏ) * Real.sin φ * (R - R⁻¹)) by ring]
  rw [joukowskyArcIntegrand_eq tb lam_n t ℏ hR0 φ, norm_inv_two_pi_exp_mul tb.W t ℏ hR0 φ]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hquot (norm_nonneg _)
    (by positivity)).trans_eq (by ring)
private lemma sin_ge_of_mem_Icc_pi_sub {δ φ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hφ : φ ∈ Set.Icc δ (Real.pi - δ)) : Real.sin δ ≤ Real.sin φ := by
  rcases le_total φ (Real.pi / 2) with hp | hp
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hδ0], by linarith [Real.pi_pos, hδpi]⟩
      ⟨by linarith [Real.pi_pos, hδ0, hφ.1], hp⟩ hφ.1
  · rw [← Real.sin_pi_sub φ]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hδ0], by linarith [Real.pi_pos, hδpi]⟩
      ⟨by linarith [Real.pi_pos, hφ.2, hδ0], by linarith⟩ (by linarith [hφ.2])
/-- Vanishing of the upper large semicircle subarc `φ ∈ [δ, π - δ]` for `t > 0` (`fig17(a)`). -/
theorem tendsto_largeSemicircle_subarc_zero (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) {t ℏ δ : ℝ} (ht : 0 < t) (hℏ : 0 < ℏ) (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ φ in δ..(Real.pi - δ), joukowskyArcIntegrand tb lam_n t ℏ R φ)
      Filter.atTop (nhds 0) :=
  have hc : 0 < tb.W * t / ℏ := div_pos (mul_pos tb.hW ht) hℏ
  tendsto_largeSemicircle_subarc_general tb hlamn t ℏ (by linarith)
    (mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])))
    fun _ hφ ↦ mul_le_mul_of_nonneg_left (sin_ge_of_mem_Icc_pi_sub hδ0 hδpi hφ) hc.le
/-- Vanishing of the lower large semicircle subarc `φ ∈ [-π + δ, -δ]` for `t < 0` (`fig17(b)`). -/
theorem tendsto_largeSemicircle_subarc_neg_zero (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) {t ℏ δ : ℝ} (ht : t < 0) (hℏ : 0 < ℏ) (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ φ in (-Real.pi + δ)..(-δ), joukowskyArcIntegrand tb lam_n t ℏ R φ)
      Filter.atTop (nhds 0) := by
  have hc : tb.W * t / ℏ < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg tb.hW ht) hℏ
  refine tendsto_largeSemicircle_subarc_general tb hlamn t ℏ (by linarith)
    (mul_pos (neg_pos.mpr hc) (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])))
    fun φ hφ ↦ ?_
  have hle : Real.sin φ ≤ -Real.sin δ := by
    rw [← neg_neg φ, Real.sin_neg]
    exact neg_le_neg (sin_ge_of_mem_Icc_pi_sub hδ0 hδpi ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)
  nlinarith
private lemma tendsto_large_asymp_on (tb : TightBindingImpurity) {lam_n : ℂ} (hlamn : lam_n ≠ 0)
    (t ℏ : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hsin_ge : ∀ φ ∈ Set.Ioc a b, 0 ≤ (tb.W * t / ℏ) * Real.sin φ)
    (hsin_gt : ∀ φ ∈ Set.Ioo a b, 0 < (tb.W * t / ℏ) * Real.sin φ) :
    let asymp : ℝ → ℝ → ℂ := fun R φ ↦
      let lam : ℂ := (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
      (2 * (Real.pi : ℂ))⁻¹ *
        Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) * (lam_n * lam)
    Filter.Tendsto (fun R : ℝ ↦ ∫ φ in a..b, (joukowskyArcIntegrand tb lam_n t ℏ R φ - asymp R φ))
      Filter.atTop (nhds 0) := by
  intro asymp; let R₁ : ℝ := 2 * max 1 ‖lam_n‖
  let M : ℝ := 2 * ‖lam_n‖ * max 1 ‖lam_n‖ / Real.pi
  have hn : 0 < ‖lam_n‖ := norm_pos_iff.mpr hlamn
  refine tendsto_integral_exp_decay (fun R ↦ R - R⁻¹) (fun φ ↦ -((tb.W * t / ℏ) * Real.sin φ))
    M hab (by positivity) (Filter.eventually_ge_atTop R₁ |>.mono fun R hR ↦ ?_)
    (Filter.eventually_ge_atTop R₁ |>.mono fun R hR φ ↦ ?_)
    (Filter.eventually_ge_atTop R₁ |>.mono fun R hR ↦ by
      have hR1 : 1 ≤ R := le_trans (by linarith [le_max_left 1 ‖lam_n‖]) hR
      linarith [inv_le_one_of_one_le₀ hR1])
    (by simpa [sub_eq_add_neg] using Filter.tendsto_id.atTop_add tendsto_inv_atTop_zero.neg)
    (fun φ hφ ↦ neg_nonpos.mpr (hsin_ge φ hφ)) (fun φ hφ ↦ neg_lt_zero.mpr (hsin_gt φ hφ))
  · have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
    have hRn : R ≠ ‖lam_n‖ := (lt_of_lt_of_le (by linarith [le_max_right 1 ‖lam_n‖]) hR).ne'
    have hne0 : ∀ φ : ℝ, (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
      fun _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hR0.ne') (Complex.exp_ne_zero _)
    exact ((continuous_joukowskyArcIntegrand tb hlamn t ℏ hR0 hRn).sub
      ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_circleLam.add (continuous_circleLam.inv₀ hne0))))).mul
        (continuous_const.mul continuous_circleLam))).aestronglyMeasurable
  · have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
    have hR1 : 1 ≤ R := le_trans (by linarith [le_max_left 1 ‖lam_n‖]) hR
    have hRn : 2 * ‖lam_n‖ ≤ R :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hR
    let lam : ℂ := (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    have hden_ge := norm_one_sub_mul_inv_ge hlamn hRn φ
    have hden0 : 1 - lam * lam_n⁻¹ ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hden_ge; linarith [div_pos hR0 (by positivity : 0 < 2 * ‖lam_n‖)]
    have hrem : joukowskyArcIntegrand tb lam_n t ℏ R φ - asymp R φ = (2 * (Real.pi : ℂ))⁻¹ *
        Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) *
        ((1 - lam_n * lam) / (1 - lam * lam_n⁻¹)) := by
      rw [joukowskyArcIntegrand_eq tb lam_n t ℏ hR0 φ]; dsimp only [asymp, lam]; rw [← mul_sub]
      congr 1; rw [div_sub' hden0, div_left_inj₀ hden0]
      linear_combination lam ^ 2 * (mul_inv_cancel₀ hlamn)
    have hnum : ‖1 - lam_n * lam‖ ≤ 2 * max 1 ‖lam_n‖ * R :=
      (norm_sub_le 1 (lam_n * lam)).trans (by
        rw [norm_one, norm_mul, (circle_pt_norm_re_im hR0 φ).1]
        linarith [one_le_mul_of_one_le_of_one_le (le_max_left (1 : ℝ) ‖lam_n‖) hR1,
          mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ‖lam_n‖) hR0.le])
    have hquot : ‖(1 - lam_n * lam) / (1 - lam * lam_n⁻¹)‖ ≤ 4 * ‖lam_n‖ * max 1 ‖lam_n‖ := by
      rw [norm_div]; refine (div_le_div₀ (by positivity) hnum (div_pos hR0 (by positivity))
        hden_ge).trans_eq ?_; field_simp [hR0.ne', hn.ne']; ring
    rw [hrem, norm_inv_two_pi_exp_mul tb.W t ℏ hR0 φ]
    exact (mul_le_mul_of_nonneg_left hquot (by positivity)).trans_eq (by
      dsimp only [M]; rw [show (tb.W * t / ℏ) * (R⁻¹ - R) * Real.sin φ =
        -((tb.W * t / ℏ) * Real.sin φ) * (R - R⁻¹) by ring]; ring)
/-- Vanishing of the large-semicircle remainder after subtracting `(2π)⁻¹ exp(...) λ_n λ`
on `0..π` for `t > 0` and `-π..0` for `t < 0` (`fig17(a)`--`(b)`). -/
theorem tendsto_largeSemicircle_sub_asymptote_zero (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) {t ℏ : ℝ} (hℏ : 0 < ℏ) :
    let asymp : ℝ → ℝ → ℂ := fun R φ ↦
      let lam : ℂ := (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
      (2 * (Real.pi : ℂ))⁻¹ *
        Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) * (lam_n * lam)
    (0 < t → Filter.Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..Real.pi,
      (joukowskyArcIntegrand tb lam_n t ℏ R φ - asymp R φ)) Filter.atTop (nhds 0)) ∧
    (t < 0 → Filter.Tendsto (fun R : ℝ ↦ ∫ φ in (-Real.pi)..0,
      (joukowskyArcIntegrand tb lam_n t ℏ R φ - asymp R φ)) Filter.atTop (nhds 0)) :=
  ⟨fun ht ↦ have hc : 0 < tb.W * t / ℏ := div_pos (mul_pos tb.hW ht) hℏ
    tendsto_large_asymp_on tb hlamn t ℏ Real.pi_pos.le
      (fun _ hφ ↦ mul_nonneg hc.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le hφ.2))
      (fun _ hφ ↦ mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)),
   fun ht ↦ have hc : tb.W * t / ℏ < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg tb.hW ht) hℏ
    tendsto_large_asymp_on tb hlamn t ℏ (by linarith [Real.pi_pos])
      (fun _ hφ ↦ mul_nonneg_of_nonpos_of_nonpos hc.le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ.2 hφ.1.le))
      (fun _ hφ ↦ mul_pos_of_neg_of_neg hc (Real.sin_neg_of_neg_of_neg_pi_lt hφ.2 hφ.1))⟩

/-! ### 4. Survival Probability Time-Reversal Symmetry `P_s(t) = P_s(-t)` (`eq1205`--`eq1232`) -/
/-- Even-parity initial state `|Ψ(0)⟩ = (|0⟩ + |1⟩) / √2` on `TotalLattice = ℓ²(ℤ, ℂ)`
(`eq1205`). -/
def tbInitEvenState : TotalLattice :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (lp.single 2 (0 : ℤ) (1 : ℂ) + lp.single 2 (1 : ℤ) (1 : ℂ))
theorem tbInitEvenState_def : tbInitEvenState = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (lp.single 2 (0 : ℤ) (1 : ℂ) + lp.single 2 (1 : ℤ) (1 : ℂ)) := by rfl
@[simp, grind =] theorem tbInitEvenState_apply (n : ℤ) :
    tbInitEvenState n = if n = 0 ∨ n = 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  rw [tbInitEvenState_def, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.single_apply, lp.single_apply]
  by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1]
theorem norm_tbInitEvenState : ‖tbInitEvenState‖ = 1 := by
  have hn := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) tbInitEvenState
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun n hmem ↦ by
    simp [tbInitEvenState_apply, (by simpa using hmem : ¬(n = 0 ∨ n = 1))],
    Finset.sum_pair (by norm_num)] at hn
  simp only [tbInitEvenState_apply, true_or, or_true, ↓reduceIte, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hn
  norm_num at hn; rcases hn with h | h <;> linarith [norm_nonneg tbInitEvenState]
theorem totalLatticeTimeReversal_tbInitEvenState :
    totalLatticeTimeReversal tbInitEvenState = tbInitEvenState := by
  ext n; rw [totalLatticeTimeReversal_apply, tbInitEvenState_apply]; split_ifs <;> simp
/-- Survival probability `P_s(t) = |⟨ψ₀ | exp(-i H t / ℏ) | ψ₀⟩|²` (`eq1210`). -/
def survivalProb (H : TotalLattice →L[ℂ] TotalLattice) (ψ₀ : TotalLattice) (t ℏ : ℝ) : ℝ :=
  ‖⟪ψ₀, timeEvolCLM H t ℏ ψ₀⟫_ℂ‖ ^ 2
theorem survivalProb_def (H : TotalLattice →L[ℂ] TotalLattice) (ψ₀ : TotalLattice) (t ℏ : ℝ) :
    survivalProb H ψ₀ t ℏ = ‖⟪ψ₀, timeEvolCLM H t ℏ ψ₀⟫_ℂ‖ ^ 2 := by rfl
private lemma totalLatticeTimeReversal_inner (x y : TotalLattice) :
    ⟪totalLatticeTimeReversal x, totalLatticeTimeReversal y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.star_def, Complex.conj_tsum]; congr 1; ext n
  simp [totalLatticeTimeReversal_apply, RCLike.inner_apply, mul_comm]
/-- Time-reversal covariance `T exp(-i H t / ℏ) ψ = exp(i H t / ℏ) T ψ` (`eq1231`). -/
theorem timeEvolCLM_tbHamiltonian_timeReversal (tb : TightBindingImpurity) (ψ : TotalLattice)
    (t ℏ : ℝ) : totalLatticeTimeReversal (timeEvolCLM (tbHamiltonian tb) t ℏ ψ) =
      timeEvolCLM (tbHamiltonian tb) (-t) ℏ (totalLatticeTimeReversal ψ) := by
  have hpow : ∀ k : ℕ, totalLatticeTimeReversal ((tbHamiltonian tb ^ k) ψ) =
      (tbHamiltonian tb ^ k) (totalLatticeTimeReversal ψ) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, totalLatticeTimeReversal_comm_tbHamiltonian, ih,
        mul_apply_eq_comp]
  have hs₁ := ((@NormedSpace.exp_series_hasSum_exp' ℂ (TotalLattice →L[ℂ] TotalLattice) _ _ _ _ _ _
    ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • tbHamiltonian tb)).map
      (ContinuousLinearMap.apply ℂ TotalLattice ψ)
      (ContinuousLinearMap.apply ℂ TotalLattice ψ).continuous).map
    totalLatticeTimeReversal totalLatticeTimeReversal.continuous
  have hs₂ := (@NormedSpace.exp_series_hasSum_exp' ℂ (TotalLattice →L[ℂ] TotalLattice) _ _ _ _ _ _
    ((-(Complex.I * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • tbHamiltonian tb)).map
      (ContinuousLinearMap.apply ℂ TotalLattice (totalLatticeTimeReversal ψ))
      (ContinuousLinearMap.apply ℂ TotalLattice (totalLatticeTimeReversal ψ)).continuous
  refine hs₁.unique (hs₂.congr_fun fun k ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_pow, smul_apply,
    smul_smul, totalLatticeTimeReversal.map_smulₛₗ, hpow k]
  congr 1; simp only [map_mul, map_inv₀, map_pow, map_neg, map_div₀, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_natCast, Complex.ofReal_neg]; ring
/-- Dual time-reversal propagator identity `exp(-i H t / ℏ) = T exp(i H t / ℏ) T` (`eq1232`). -/
theorem timeEvolCLM_tbHamiltonian_eq_timeReversal (tb : TightBindingImpurity) (ψ : TotalLattice)
    (t ℏ : ℝ) : timeEvolCLM (tbHamiltonian tb) t ℏ ψ =
      totalLatticeTimeReversal (timeEvolCLM (tbHamiltonian tb) (-t) ℏ
        (totalLatticeTimeReversal ψ)) := by
  rw [← timeEvolCLM_tbHamiltonian_timeReversal]; ext n; simp [totalLatticeTimeReversal_apply]
/-- Even time-symmetry of the survival probability `P_s(t) = P_s(-t)` (`eq1232` / `L1781`). -/
theorem survivalProb_even (tb : TightBindingImpurity) (t ℏ : ℝ) :
    survivalProb (tbHamiltonian tb) tbInitEvenState t ℏ =
      survivalProb (tbHamiltonian tb) tbInitEvenState (-t) ℏ := by
  rw [survivalProb_def, survivalProb_def, timeEvolCLM_tbHamiltonian_eq_timeReversal,
    totalLatticeTimeReversal_tbInitEvenState]
  nth_rw 1 [← totalLatticeTimeReversal_tbInitEvenState]; rw [totalLatticeTimeReversal_inner,
    norm_star]
/-- Single-mode survival amplitude coefficient `c_n(t) = ⟨ψ₀|ψ_n⟩⟨ψ̃_n|ψ₀⟩ χ_n(t)` (`eq1230`). -/
def modeCoeff (tb : TightBindingImpurity) (K_n : ℂ) (ψ₀ : SystemVec)
    (ψ_n : Fin 2 → ℂ) (t ℏ : ℝ) : ℂ :=
  (⟪ψ₀, WithLp.toLp 2 ψ_n⟫_ℂ * (ψ_n ⬝ᵥ ψ₀.ofLp)) * chiMode tb K_n t ℏ
theorem modeCoeff_def (tb : TightBindingImpurity) (K_n : ℂ) (ψ₀ : SystemVec)
    (ψ_n : Fin 2 → ℂ) (t ℏ : ℝ) : modeCoeff tb K_n ψ₀ ψ_n t ℏ =
      (⟪ψ₀, WithLp.toLp 2 ψ_n⟫_ℂ * (ψ_n ⬝ᵥ ψ₀.ofLp)) * chiMode tb K_n t ℏ := by rfl
/-- For real-valued `ψ₀`, `⟨ψ̃_n | ψ₀⟩ = ⟨ψ₀ | ψ_n⟩`, giving `c_n(t) = ⟨ψ₀ | ψ_n⟩² χ_n(t)`. -/
theorem modeCoeff_eq_sq_of_im_eq_zero (tb : TightBindingImpurity) (K_n : ℂ) (ψ₀ : SystemVec)
    (ψ_n : Fin 2 → ℂ) (t ℏ : ℝ) (hre : ∀ i : Fin 2, (ψ₀ i).im = 0) :
    modeCoeff tb K_n ψ₀ ψ_n t ℏ = ⟪ψ₀, WithLp.toLp 2 ψ_n⟫_ℂ ^ 2 * chiMode tb K_n t ℏ := by
  rw [modeCoeff_def, show ψ_n ⬝ᵥ ψ₀.ofLp = ⟪ψ₀, WithLp.toLp 2 ψ_n⟫_ℂ from by
    rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [RCLike.inner_apply, Complex.conj_eq_iff_im.mpr (hre i)], sq]
/-- Brillouin-zone integral representation of `c_n(t)` for real `ψ₀` (`eq1230`). -/
theorem modeCoeff_eq_integral (tb : TightBindingImpurity) (K_n : ℂ) (ψ₀ : SystemVec)
    (ψ_n : Fin 2 → ℂ) (t ℏ : ℝ) (hre : ∀ i : Fin 2, (ψ₀ i).im = 0) :
    modeCoeff tb K_n ψ₀ ψ_n t ℏ = ((tb.a : ℂ) / (Real.pi * Complex.I)) *
      ⟪ψ₀, WithLp.toLp 2 ψ_n⟫_ℂ ^ 2 * ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a),
        Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) *
          Complex.sin ((k : ℂ) * (tb.a : ℂ)) / (Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) -
            Complex.exp (-Complex.I * K_n * (tb.a : ℂ))) := by
  rw [modeCoeff_eq_sq_of_im_eq_zero tb K_n ψ₀ ψ_n t ℏ hre, chiMode_def]; ring
/-- Unitary conjugation of `timeEvolCLM` between `TotalLattice` and `SplitHilbert`. -/
theorem timeEvolCLM_tbHamiltonian_eq_conj_tbBlockOp (tb : TightBindingImpurity) (t ℏ : ℝ) :
    timeEvolCLM (tbHamiltonian tb) t ℏ = tbSplitEquiv.symm.toLinearIsometry.toContinuousLinearMap ∘L
      timeEvolCLM (tbBlockOp tb) t ℏ ∘L tbSplitEquiv.toLinearIsometry.toContinuousLinearMap := by
  let U := tbSplitEquiv.toLinearIsometry.toContinuousLinearMap
  let Uinv := tbSplitEquiv.symm.toLinearIsometry.toContinuousLinearMap
  have hpow : ∀ k : ℕ, tbHamiltonian tb ^ k = Uinv ∘L (tbBlockOp tb ^ k) ∘L U := fun k ↦ by
    induction k with
    | zero => ext x; simp [U, Uinv]
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ih, tbHamiltonian_def]
      ext x; simp [U, Uinv, ContinuousLinearMap.mul_def]
  let conj : (SplitHilbert →L[ℂ] SplitHilbert) →L[ℂ] (TotalLattice →L[ℂ] TotalLattice) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ Uinv ∘L M ∘L U,
        map_add' := fun _ _ ↦ by ext x; simp, map_smul' := fun _ _ ↦ by ext x; simp }
      (‖Uinv‖ * ‖U‖) fun M ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _))).trans_eq (by ring)
  rw [timeEvolCLM_def, timeEvolCLM_def]
  exact (@NormedSpace.exp_series_hasSum_exp' ℂ (TotalLattice →L[ℂ] TotalLattice) _ _ _ _ _ _
    ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • tbHamiltonian tb)).unique
    (((@NormedSpace.exp_series_hasSum_exp' ℂ (SplitHilbert →L[ℂ] SplitHilbert) _ _ _ _ _ _
      ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • tbBlockOp tb)).map conj conj.continuous).congr_fun
      fun k ↦ by simp only [Function.comp_apply, conj, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, smul_pow, smul_smul, hpow k,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp])
/-- Survival-amplitude resonant-state expansion (`eq1190`, `eq1230`): for `ψ₀` supported in
the system subspace (`(tbSplitEquiv ψ₀).snd = 0`), `⟨ψ₀ | U(t) | ψ₀⟩ = ∑ n, c_n(t)`. -/
theorem survivalAmp_eq_sum_modeCoeff (tb : TightBindingImpurity)
    (lam_n K_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hnorm : ∀ n, 1 < ‖lam_n n‖)
    (hK : ∀ n, Complex.exp (Complex.I * K_n n * (tb.a : ℂ)) = lam_n n)
    (ψ₀ : TotalLattice) (hP : (tbSplitEquiv ψ₀).snd = 0) (t ℏ : ℝ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    ⟪ψ₀, timeEvolCLM (tbHamiltonian tb) t ℏ ψ₀⟫_ℂ =
      ∑ n : Fin 4, modeCoeff tb (K_n n) (tbSplitEquiv ψ₀).fst (ψ n) t ℏ := by
  dsimp only; set ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  set x₀ : SplitHilbert := tbSplitEquiv ψ₀
  have hxP : feshbachP x₀ = x₀ :=
    WithLp.ofLp_injective 2 <| by rw [feshbachP_apply]; exact Prod.ext rfl hP.symm
  have hinner : ⟪ψ₀, timeEvolCLM (tbHamiltonian tb) t ℏ ψ₀⟫_ℂ =
      ⟪x₀, (feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP) x₀⟫_ℂ := by
    rw [timeEvolCLM_tbHamiltonian_eq_conj_tbBlockOp tb t ℏ]
    change ⟪ψ₀, tbSplitEquiv.symm (timeEvolCLM (tbBlockOp tb) t ℏ x₀)⟫_ℂ = _
    rw [← tbSplitEquiv.inner_map_eq_flip]
    have hadj := (ContinuousLinearMap.eq_adjoint_iff feshbachP feshbachP).mp
      (ContinuousLinearMap.isSelfAdjoint_iff'.mp isSelfAdjoint_feshbachP).symm
      x₀ (timeEvolCLM (tbBlockOp tb) t ℏ x₀)
    conv_lhs => rw [← hxP]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hxP, ← hadj, hxP]
  rw [hinner, feshbachP_timeEvol_eq_eq1190 tb lam_n K_n Ψ hEig hOrth hnorm hK t ℏ,
    sum_apply, inner_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hrank : matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n)) x₀.fst =
      (ψ n ⬝ᵥ x₀.fst.ofLp) • WithLp.toLp 2 (ψ n) := by
    ext i; simp [matrixToSystemOp_apply, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two]; ring
  simp only [smul_apply, inner_smul_right, ContinuousLinearMap.blockOp_apply, zero_apply,
    add_zero, WithLp.prod_inner_apply, inner_zero_right]
  change chiMode tb (K_n n) t ℏ *
    ⟪x₀.fst, matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n)) x₀.fst⟫_ℂ = _
  rw [hrank, inner_smul_right, modeCoeff_def]; ring
/-- **Table 1 survival amplitude and probability (`L1741`, `eq1230`)**: for `|Ψ(0)⟩ = (|0⟩+|1⟩)/√2`
on `tableOneConfig`, odd modes vanish, giving `⟨Ψ(0) | U(t) | Ψ(0)⟩ = c₁(t) + c₂(t)`. -/
theorem tableOne_survivalAmp_eq_c1_add_c2 (t ℏ : ℝ) :
    let K₁ : ℂ := waveNumberOfLambda tableOneConfig tableOneLam₁
    let K₂ : ℂ := waveNumberOfLambda tableOneConfig tableOneLam₂
    let v₀ : SystemVec := (tbSplitEquiv tbInitEvenState).fst
    let ψ₁ : Fin 2 → ℂ :=
      Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))⁻¹) / 2) • ![1, 1]
    let ψ₂ : Fin 2 → ℂ :=
      Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * tableOneLam₂ ^ 2))⁻¹) / 2) • ![1, 1]
    ⟪tbInitEvenState, timeEvolCLM (tbHamiltonian tableOneConfig) t ℏ tbInitEvenState⟫_ℂ =
        modeCoeff tableOneConfig K₁ v₀ ψ₁ t ℏ + modeCoeff tableOneConfig K₂ v₀ ψ₂ t ℏ ∧
      survivalProb (tbHamiltonian tableOneConfig) tbInitEvenState t ℏ =
        ‖modeCoeff tableOneConfig K₁ v₀ ψ₁ t ℏ + modeCoeff tableOneConfig K₂ v₀ ψ₂ t ℏ‖ ^ 2 := by
  dsimp only
  let lam_n : Fin 4 → ℂ :=
    fun | 0 => tableOneLam₁ | 1 => tableOneLam₂ | 2 => tableOneLam₃ | 3 => tableOneLam₄
  let pv : Fin 4 → (Fin 2 → ℂ) :=
    fun | 0 => ![1, 1] | 1 => ![1, 1] | 2 => ![1, -1] | 3 => ![1, -1]
  let nf : Fin 4 → ℂ :=
    fun n ↦ Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2))⁻¹) / 2)
  let ψ_n : Fin 4 → (Fin 2 → ℂ) := fun n ↦ nf n • pv n
  let Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ) := fun n ↦ pencilLift (lam_n n) (ψ_n n)
  have hl : ∀ {p s : ℝ} {lam : ℂ}, lam = resonanceRoot tableOneConfig p s → p ^ 2 = 1 →
      lam.re = -p / 3 ∧ lam.im = s * Real.sqrt (11 / 4) / (3 / 2) := fun {p s lam} h hp ↦ by
    rw [h]; simp only [resonanceRoot_re, resonanceRoot_im, tableOneConfig_v₀, tableOneConfig_w₁,
      tableOneConfig_theta]
    rw [show 4 * (3 / 4 : ℝ) - (0 + p * (1 / 2)) ^ 2 = 11 / 4 by linear_combination -(hp / 4)]
    exact ⟨by ring, by ring⟩
  have hri : ∀ n : Fin 4, (lam_n n).re = (if n.1 < 2 then 1 else -1) / 3 ∧
      (lam_n n).im = (if n.1 % 2 = 0 then 1 else -1) * Real.sqrt (11 / 4) / (3 / 2) := by
    rintro ⟨_ | _ | _ | _ | _, h⟩
    · have h1 := hl tableOneBenchmark_row1.1 (by norm_num)
      dsimp [lam_n]; rw [h1.1, h1.2]; norm_num
    · have h1 := hl tableOneBenchmark_row2.1 (by norm_num)
      dsimp [lam_n]; rw [h1.1, h1.2]; norm_num
    · have h1 := hl tableOneBenchmark_row3.1 (by norm_num)
      dsimp [lam_n]; rw [h1.1, h1.2]; norm_num
    · have h1 := hl tableOneBenchmark_row4.1 (by norm_num)
      dsimp [lam_n]; rw [h1.1, h1.2]; norm_num
    · omega
  have hsq : 0 < Real.sqrt (11 / 4) / (3 / 2) := by positivity
  have hden : ∀ n : Fin 4, 2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2) ≠ 0 := fun n hc ↦ by
    have him := congrArg Complex.im hc; have ⟨hr, hi⟩ := hri n
    simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.zero_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im, sq] at him
    have hprod : (lam_n n).re * (lam_n n).im = 0 := by linarith
    rw [hr, hi] at hprod; split_ifs at hprod <;> nlinarith
  have hnorm : ∀ n : Fin 4, 1 < ‖lam_n n‖ := fun n ↦ by
    have hnsq : ‖lam_n n‖ ^ 2 = 4 / 3 := match n with
      | 0 => tableOneBenchmark_row1.2.2.2.2.1 | 1 => tableOneBenchmark_row2.2.2.2.2.1
      | 2 => tableOneBenchmark_row3.2.2.2.2.1 | 3 => tableOneBenchmark_row4.2.2.2.2.1
    nlinarith [norm_nonneg (lam_n n)]
  have hinj : Function.Injective lam_n := fun m n h ↦ by
    have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    rw [(hri m).1, (hri n).1] at hre; rw [(hri m).2, (hri n).2] at him
    have hlt : m.1 < 2 ↔ n.1 < 2 := by split_ifs at hre <;> first | tauto | linarith
    have hmod : m.1 % 2 = 0 ↔ n.1 % 2 = 0 := by split_ifs at him <;> first | tauto | nlinarith
    ext; omega
  have hEig : ∀ n, (QuadraticPencil.ofTightBinding tableOneConfig).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ Ψ n) := fun n ↦ by
    rw [show Ψ n = pencilLift (lam_n n) (ψ_n n) from rfl, matA_mulVec_eq_smul_matB_iff,
      show ψ_n n = nf n • pv n from rfl, Matrix.mulVec_smul]
    suffices h : (QuadraticPencil.ofTightBinding tableOneConfig).eval (lam_n n) *ᵥ pv n = 0 by
      rw [h, smul_zero]
    rw [← effectiveMatrix_eigen_iff_ofTightBinding_eval tableOneConfig
      (norm_pos_iff.mp (zero_lt_one.trans (hnorm n)))]
    exact match n with
      | 0 => tableOneBenchmark_row1.2.2.1 ▸ tableOneBenchmark_row1.2.2.2.1
      | 1 => tableOneBenchmark_row2.2.2.1 ▸ tableOneBenchmark_row2.2.2.2.1
      | 2 => tableOneBenchmark_row3.2.2.1 ▸ tableOneBenchmark_row3.2.2.2.1
      | 3 => tableOneBenchmark_row4.2.2.1 ▸ tableOneBenchmark_row4.2.2.2.1
  have hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ Ψ n) =
      if m = n then 1 else 0 := fun m n ↦
    (biorthogonal_eq980 (QuadraticPencil.ofTightBinding tableOneConfig) lam_n Ψ hEig hinj
      fun k ↦ by
        have hθ : (tableOneConfig.theta : ℂ) = 3 / 4 := by rw [tableOneConfig_theta]; norm_num
        have hnf2 : nf k ^ 2 = (2 * (1 - (3 / 4 : ℂ) * lam_n k ^ 2))⁻¹ := by
          dsimp only [nf]; rw [sq, ← Complex.exp_add, add_halves,
            Complex.exp_log (inv_ne_zero (hden k))]
        have h1' : Ψ k ⬝ᵥ ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ Ψ k) =
            nf k ^ 2 * (2 * (1 - (3 / 4 : ℂ) * lam_n k ^ 2)) := by
          rw [QuadraticPencil.matB_def, QuadraticPencil.ofTightBinding_thetaMat, hθ]
          fin_cases k <;> simp [Ψ, ψ_n, pv, lam_n, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> ring
        rw [h1', hnf2, inv_mul_cancel₀ (hden k)]).1 m n
  have hP : (tbSplitEquiv tbInitEvenState).snd = 0 := WithLp.ofLp_injective 2 <| Prod.ext
    (by ext k; change (tbSplitEquiv tbInitEvenState).snd.fst k = 0; rw [tbSplitEquiv_snd_fst,
      tbInitEvenState_apply]; simp [show ¬((-1 - (k : ℤ)) = 0 ∨ (-1 - (k : ℤ)) = 1) by omega])
    (by ext k; change (tbSplitEquiv tbInitEvenState).snd.snd k = 0; rw [tbSplitEquiv_snd_snd,
      tbInitEvenState_apply]; simp [show ¬((2 + (k : ℤ)) = 0 ∨ (2 + (k : ℤ)) = 1) by omega])
  have hsum := survivalAmp_eq_sum_modeCoeff tableOneConfig lam_n
    (fun n ↦ waveNumberOfLambda tableOneConfig (lam_n n)) Ψ hEig hOrth hnorm
    (fun n ↦ exp_waveNumberOfLambda tableOneConfig (norm_pos_iff.mp (zero_lt_one.trans (hnorm n))))
    tbInitEvenState hP t ℏ
  simp only [show ∀ n : Fin 4, (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n = ψ_n n from
    fun n ↦ matC_transpose_mulVec_pencilLift _ _, Fin.sum_univ_four] at hsum
  let v₀ := (tbSplitEquiv tbInitEvenState).fst
  have hodd : ∀ n : Fin 4, n = 2 ∨ n = 3 → ψ_n n ⬝ᵥ v₀.ofLp = 0 := by
    rintro n (rfl | rfl) <;> simp [v₀, ψ_n, pv, dotProduct, Fin.sum_univ_two, tbInitEvenState_apply]
  have hamp : ⟪tbInitEvenState, timeEvolCLM (tbHamiltonian tableOneConfig) t ℏ tbInitEvenState⟫_ℂ =
      modeCoeff tableOneConfig (waveNumberOfLambda tableOneConfig tableOneLam₁) v₀ (ψ_n 0) t ℏ +
      modeCoeff tableOneConfig (waveNumberOfLambda tableOneConfig tableOneLam₂) v₀ (ψ_n 1) t ℏ := by
    rw [hsum, modeCoeff_def _ _ _ (ψ_n 2), hodd 2 (Or.inl rfl), mul_zero, zero_mul,
      modeCoeff_def _ _ _ (ψ_n 3), hodd 3 (Or.inr rfl), mul_zero, zero_mul, add_zero, add_zero]
  exact ⟨hamp, by rw [survivalProb_def, hamp]⟩
end
end Papers.arxiv_2602_14105
