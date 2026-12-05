module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.ScalarResolvent

/-!
# Secular Equation Characterization of the One-Step Operator Norm

Formalization of the exact one-step secular characterization (`\label{prop:secular}`,
`\label{eq:secular}`, `\label{eq:one-step-exact}`) from Section 2.1 of Oleksii Kachaiev, *"A short
operator proof of Hoeffding inequalities for Markov chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `secularFunc` and `secularFunc_def`: the secular function
  `Φ(R) = (1 - λ) ∫ x, m(x) / (R - λ m(x)) ∂π` (`\label{eq:secular}`).
* `secularFunc_nonneg`, `secularFunc_le`, `secularFunc_continuousOn`, `secularFunc_antitoneOn`,
  `secularFunc_strictAntiOn`, and `secularFunc_tendsto_zero`: analytic properties of `Φ` on
  `(λ ‖m‖_{L^∞(π)}, ∞)`.
* `one_step_eigenvector_of_secular_eq_one`: explicit rank-one resolvent eigenvector
  `h_*(x) = m(x)^{1/2} / (R_* - λ m(x))` at any root `Φ(R_*) = 1` above `λ ‖m‖_{L^∞(π)}`.
* `one_step_norm_eq_sInf_secular`: variational infimum formula
  `‖M_m^{1/2} Q_λ M_m^{1/2}‖ = inf { R > λ ‖m‖_{L^∞(π)} : Φ(R) ≤ 1 }` (`\label{eq:one-step-exact}`).
* `one_step_norm_eq_root_of_exists_gt_one` and `one_step_norm_eq_kappa_of_le_one`: dichotomy
  corollaries identifying `‖M_m^{1/2} Q_λ M_m^{1/2}‖` either as the unique root of `Φ(R) = 1`
  above `κ = λ ‖m‖_{L^∞(π)}` or as `κ` itself.

## Source correspondence

* Section 2.1, Exact form of the one-step bound (`main.tex`,
  lines 541–586, `\label{prop:secular}`, `\label{eq:secular}`, `\label{eq:one-step-exact}`):
  `secularFunc`, `secularFunc_def`, `secularFunc_nonneg`, `secularFunc_le`,
  `secularFunc_continuousOn`, `secularFunc_antitoneOn`, `secularFunc_strictAntiOn`,
  `secularFunc_tendsto_zero`, `one_step_eigenvector_of_secular_eq_one`,
  `one_step_norm_eq_sInf_secular`, `one_step_norm_eq_root_of_exists_gt_one`,
  `one_step_norm_eq_kappa_of_le_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProduct

section SecularEquation

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The secular function `Φ(R) = (1 - λ) ∫ x, m(x) / (R - λ m(x)) ∂π` (`\label{eq:secular}`). -/
def secularFunc (π : Measure 𝒳) (lam : ℝ) (m : 𝒳 → ℝ) (R : ℝ) : ℝ :=
  (1 - lam) * ∫ x, m x / (R - lam * m x) ∂π

/-- Definition lemma for `secularFunc`. -/
theorem secularFunc_def (π : Measure 𝒳) (lam : ℝ) (m : 𝒳 → ℝ) (R : ℝ) :
    secularFunc π lam m R = (1 - lam) * ∫ x, m x / (R - lam * m x) ∂π :=
  (rfl)

private lemma essSup_nonneg_of_nonneg (π : Measure 𝒳) [IsProbabilityMeasure π]
    {m : 𝒳 → ℝ} (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C) : 0 ≤ essSup m π := by
  obtain ⟨C, hC⟩ := hmb
  exact le_limsup_of_frequently_le (Eventually.of_forall hm0).frequently
    ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩

private lemma ae_le_essSup_of_bdd {π : Measure 𝒳} {m : 𝒳 → ℝ} (hmb : ∃ C : ℝ, ∀ x, m x ≤ C) :
    ∀ᵐ x ∂π, m x ≤ essSup m π := by
  obtain ⟨C, hC⟩ := hmb
  exact ae_le_essSup ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩

private lemma secular_integrand_integrable {π : Measure 𝒳} [IsProbabilityMeasure π]
    {m : 𝒳 → ℝ} (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam R : ℝ} (hlam0 : 0 ≤ lam) (hR : lam * essSup m π < R) :
    Integrable (fun x ↦ m x / (R - lam * m x)) π := by
  refine Integrable.of_mem_Icc 0 (essSup m π / (R - lam * essSup m π))
    (hm.div (measurable_const.sub (measurable_const.mul hm))).aemeasurable ?_
  filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
  have h1 := mul_le_mul_of_nonneg_left hx hlam0
  exact ⟨div_nonneg (hm0 x) (by linarith),
    div_le_div₀ (essSup_nonneg_of_nonneg π hm0 hmb) hx (sub_pos.mpr hR) (by linarith)⟩

/-- Non-negativity of `secularFunc π lam m R` for `lam ∈ [0, 1)` and `R > lam * essSup m π`. -/
theorem secularFunc_nonneg {π : Measure 𝒳}
    {m : 𝒳 → ℝ} (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam R : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hR : lam * essSup m π < R) :
    0 ≤ secularFunc π lam m R := by
  rw [secularFunc_def]
  refine mul_nonneg (sub_nonneg.mpr hlam1.le) (integral_nonneg_of_ae ?_)
  filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
  exact div_nonneg (hm0 x) (by linarith [mul_le_mul_of_nonneg_left hx hlam0])

/-- Upper bound `secularFunc π lam m R ≤ (1 - lam) * essSup m π / (R - lam * essSup m π)`
for `R > lam * essSup m π`. -/
theorem secularFunc_le {π : Measure 𝒳} [IsProbabilityMeasure π]
    {m : 𝒳 → ℝ} (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam R : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hR : lam * essSup m π < R) :
    secularFunc π lam m R ≤ (1 - lam) * essSup m π / (R - lam * essSup m π) := by
  rw [secularFunc_def]
  have hle : ∫ x, m x / (R - lam * m x) ∂π ≤ essSup m π / (R - lam * essSup m π) := by
    refine (integral_mono_ae (secular_integrand_integrable hm hm0 hmb hlam0 hR)
      (integrable_const (essSup m π / (R - lam * essSup m π))) ?_).trans_eq
      (by simp [probReal_univ])
    filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
    exact div_le_div₀ (essSup_nonneg_of_nonneg π hm0 hmb) hx (sub_pos.mpr hR)
      (by linarith [mul_le_mul_of_nonneg_left hx hlam0])
  exact (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hlam1.le)).trans_eq (by ring)

/-- `secularFunc π lam m` is continuous on `(lam * essSup m π, ∞)` (`\label{prop:secular}`). -/
theorem secularFunc_continuousOn (π : Measure 𝒳) [IsProbabilityMeasure π]
    {m : 𝒳 → ℝ} (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ContinuousOn (secularFunc π lam m) (Set.Ioi (lam * essSup m π)) := by
  rw [Metric.continuousOn_iff]
  intro R₀ hR₀ ε hε
  simp only [Set.mem_Ioi] at hR₀
  set κ : ℝ := lam * essSup m π
  set r₀ : ℝ := (κ + R₀) / 2
  have hr₀_gt : κ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < R₀ := by dsimp [r₀]; linarith
  have h_ess_nn : 0 ≤ essSup m π := essSup_nonneg_of_nonneg π hm0 hmb
  set L : ℝ := (1 - lam) * essSup m π / ((r₀ - κ) * (R₀ - κ))
  have hL0 : 0 ≤ L := div_nonneg (mul_nonneg (sub_nonneg.mpr hlam1.le) h_ess_nn)
    (mul_pos (sub_pos.mpr hr₀_gt) (sub_pos.mpr hR₀)).le
  have hε' : 0 < ε / (L + 1) := by positivity
  refine ⟨min (R₀ - r₀) (ε / (L + 1)), lt_min (sub_pos.mpr hr₀_lt) hε', fun R hR hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hR_gt_r₀ : r₀ < R := by linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1]
  have hint_R := secular_integrand_integrable hm hm0 hmb hlam0 (lt_trans hr₀_gt hR_gt_r₀)
  have hint_R₀ := secular_integrand_integrable hm hm0 hmb hlam0 hR₀
  have h_int_bound : ‖∫ x, (m x / (R - lam * m x) - m x / (R₀ - lam * m x)) ∂π‖ ≤
      essSup m π / ((r₀ - κ) * (R₀ - κ)) * |R - R₀| := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint_R.sub hint_R₀).norm
      (integrable_const (essSup m π / ((r₀ - κ) * (R₀ - κ)) * |R - R₀|)) ?_).trans_eq
      (by simp [probReal_univ]))
    filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
    have hlm : lam * m x ≤ κ := mul_le_mul_of_nonneg_left hx hlam0
    have hdR : r₀ - κ ≤ R - lam * m x := by linarith
    have hdR₀ : R₀ - κ ≤ R₀ - lam * m x := by linarith
    have hdR_pos : 0 < R - lam * m x := lt_of_lt_of_le (sub_pos.mpr hr₀_gt) hdR
    have hdR₀_pos : 0 < R₀ - lam * m x := lt_of_lt_of_le (sub_pos.mpr hR₀) hdR₀
    have hid : m x / (R - lam * m x) - m x / (R₀ - lam * m x) =
        m x * (R₀ - R) / ((R - lam * m x) * (R₀ - lam * m x)) := by
      rw [div_sub_div _ _ (ne_of_gt hdR_pos) (ne_of_gt hdR₀_pos)]
      congr 1
      ring
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, hid, abs_div, abs_mul, abs_of_nonneg (hm0 x),
      abs_of_pos (mul_pos hdR_pos hdR₀_pos), abs_sub_comm]
    simpa only [mul_div_right_comm] using div_le_div₀ (mul_nonneg h_ess_nn (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      (mul_pos (sub_pos.mpr hr₀_gt) (sub_pos.mpr hR₀))
      (mul_le_mul hdR hdR₀ (sub_pos.mpr hR₀).le hdR_pos.le)
  rw [secularFunc_def, secularFunc_def, ← mul_sub, ← integral_sub hint_R hint_R₀,
    abs_mul, abs_of_pos (sub_pos.mpr hlam1), ← Real.norm_eq_abs]
  calc (1 - lam) * ‖∫ x, (m x / (R - lam * m x) - m x / (R₀ - lam * m x)) ∂π‖ ≤ L * |R - R₀| :=
      (mul_le_mul_of_nonneg_left h_int_bound (sub_nonneg.mpr hlam1.le)).trans_eq (by
        dsimp [L]; ring)
    _ ≤ L * (ε / (L + 1)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hdist (min_le_right _ _))) hL0
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (lt_add_one L) hε'
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- `secularFunc π lam m` is antitone on `(lam * essSup m π, ∞)` for non-negative bounded `m`. -/
theorem secularFunc_antitoneOn (π : Measure 𝒳) [IsProbabilityMeasure π]
    {m : 𝒳 → ℝ} (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    AntitoneOn (secularFunc π lam m) (Set.Ioi (lam * essSup m π)) := by
  intro R₁ hR₁ R₂ hR₂ hle
  simp only [Set.mem_Ioi] at hR₁ hR₂
  rw [secularFunc_def, secularFunc_def]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    (secular_integrand_integrable hm hm0 hmb hlam0 hR₂)
    (secular_integrand_integrable hm hm0 hmb hlam0 hR₁) ?_) (sub_nonneg.mpr hlam1.le)
  filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
  exact div_le_div_of_nonneg_left (hm0 x) (by linarith [mul_le_mul_of_nonneg_left hx hlam0])
    (by linarith)

/-- `secularFunc π lam m` is strictly decreasing on `(lam * essSup m π, ∞)` whenever
`0 < m x` for all `x` (in particular for `m x = Real.exp (θ * f x)`, `\label{prop:secular}`). -/
theorem secularFunc_strictAntiOn (π : Measure 𝒳) [IsProbabilityMeasure π]
    {m : 𝒳 → ℝ} (hm : Measurable m) (hm_pos : ∀ x, 0 < m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    StrictAntiOn (secularFunc π lam m) (Set.Ioi (lam * essSup m π)) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  simp only [Set.mem_Ioi] at hR₁ hR₂
  have hm0 : ∀ x, 0 ≤ m x := fun x ↦ (hm_pos x).le
  have hint₂ := secular_integrand_integrable hm hm0 hmb hlam0 hR₂
  have hint₁ := secular_integrand_integrable hm hm0 hmb hlam0 hR₁
  have hdiff_pos : 0 < ∫ x, (m x / (R₁ - lam * m x) - m x / (R₂ - lam * m x)) ∂π := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun x ↦ m x / (R₁ - lam * m x) - m x / (R₂ - lam * m x)) =ᵐ[π]
          Set.univ := by
        filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
        have h1 := mul_le_mul_of_nonneg_left hx hlam0
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact sub_ne_zero.mpr (ne_of_gt
          (div_lt_div_of_pos_left (hm_pos x) (by linarith)
            (sub_lt_sub_right hlt (lam * m x))))
      rw [measure_congr hsupp]
      simp
    · filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
      have h1 := mul_le_mul_of_nonneg_left hx hlam0
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (hm0 x) (by linarith)
        (sub_le_sub_right hlt.le (lam * m x)))
    · exact hint₁.sub hint₂
  rw [integral_sub hint₁ hint₂, sub_pos] at hdiff_pos
  rw [secularFunc_def, secularFunc_def]
  exact mul_lt_mul_of_pos_left hdiff_pos (sub_pos.mpr hlam1)

/-- `secularFunc π lam m R → 0` as `R → ∞` (`\label{prop:secular}`). -/
theorem secularFunc_tendsto_zero (π : Measure 𝒳) [IsProbabilityMeasure π]
    {m : 𝒳 → ℝ} (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Tendsto (secularFunc π lam m) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
    ((eventually_gt_atTop (lam * essSup m π)).mono fun _ ↦ secularFunc_nonneg hm0 hmb hlam0 hlam1)
    ((eventually_gt_atTop (lam * essSup m π)).mono fun _ ↦ secularFunc_le hm hm0 hmb hlam0 hlam1)

private lemma integral_norm_sq_eq (π : Measure 𝒳) (h : Lp ℂ 2 π) :
    ∫ x, ‖h x‖ ^ 2 ∂π = ‖h‖ ^ 2 := by
  have hae : (fun x ↦ inner ℂ (h x) (h x)) =ᵐ[π] fun x ↦ ((‖h x‖ ^ 2 : ℝ) : ℂ) :=
    Eventually.of_forall fun x ↦ by
      dsimp only
      rw [RCLike.inner_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective (by
    rw [integral_complex_ofReal.symm, ← integral_congr_ae hae, ← L2.inner_def,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast
    rfl)

private lemma opNorm_symmetrized_ge_kappa (π : Measure 𝒳) [IsProbabilityMeasure π]
    (m : 𝒳 → ℝ) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x)
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    lam * essSup m π ≤ ‖realMulOp π u (hf := hu_meas) (hb := hu_bdd) *
      leonPerronOp π lam * realMulOp π u (hf := hu_meas) (hb := hu_bdd)‖ := by
  intro u hu_meas hu_bdd
  set B := realMulOp π u (hf := hu_meas) (hb := hu_bdd) * leonPerronOp π lam *
    realMulOp π u (hf := hu_meas) (hb := hu_bdd)
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp [norm_nonneg]
  rcases eq_or_lt_of_le (essSup_nonneg_of_nonneg π hm0 hmb) with h_ess_zero | h_ess_pos
  · rw [← h_ess_zero, mul_zero]
    exact norm_nonneg B
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hε_big : essSup m π ≤ ε
  · nlinarith [norm_nonneg B]
  push Not at hε_big
  set c : ℝ := essSup m π - ε
  set S : Set 𝒳 := {x | c < m x}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hm
  have hS_pos : 0 < π S := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hbdd : BddBelow {a : ℝ | π {x | a < m x} = 0} := ⟨0, fun a ha ↦ by
      by_contra ha0
      push Not at ha0
      have huniv : {x | a < m x} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ lt_of_lt_of_le ha0 (hm0 x)
      change π {x | a < m x} = 0 at ha
      rw [huniv, measure_univ] at ha
      exact one_ne_zero ha⟩
    have hle : essSup m π ≤ c := by
      rw [essSup_eq_sInf]
      exact csInf_le hbdd h0
    linarith
  have hφ_mem : MemLp (S.indicator (fun _ ↦ (1 : ℂ))) 2 π :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top π S))
  let φ : Lp ℂ 2 π := hφ_mem.toLp (S.indicator (fun _ ↦ (1 : ℂ)))
  have hφ_norm_sq : ‖φ‖ ^ 2 = π.real S := by
    rw [← integral_norm_sq_eq]
    have hae : (fun x ↦ ‖φ x‖ ^ 2) =ᵐ[π] S.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hφ_mem.coeFn_toLp] with x hx
      rw [hx]
      by_cases hxS : x ∈ S <;> simp [hxS]
    rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) hS_meas, smul_eq_mul, mul_one]
  have hφ_norm_pos : 0 < ‖φ‖ ^ 2 := by
    rw [hφ_norm_sq]
    exact ENNReal.toReal_pos hS_pos.ne' (measure_ne_top π S)
  have hquad_ge : lam * c * ‖φ‖ ^ 2 ≤ (inner ℂ φ (B φ)).re := by
    rw [re_inner_symmetrized_step_eq π m hm hm0 hmb lam φ]
    have hnonneg2 : 0 ≤ (1 - lam) *
        ‖inner ℂ (constOne π) (realMulOp π u (hf := hu_meas) (hb := hu_bdd) φ)‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hlam1.le) (sq_nonneg _)
    have hint_ge : c * ‖φ‖ ^ 2 ≤ ∫ x, m x * ‖φ x‖ ^ 2 ∂π := by
      rw [hφ_norm_sq, mul_comm, ← smul_eq_mul, ← integral_indicator_const c hS_meas]
      refine integral_mono_ae ((integrable_const c).indicator hS_meas)
        (((Lp.memLp φ).norm.integrable_sq.const_mul (max 0 (Classical.choose hmb))).mono'
          (hm.aestronglyMeasurable.mul (Lp.memLp φ).norm.integrable_sq.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hm0 x) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right
              ((Classical.choose_spec hmb x).trans (le_max_right 0 _)) (sq_nonneg _))) ?_
      filter_upwards [hφ_mem.coeFn_toLp] with x hx
      rw [hx]
      by_cases hxS : x ∈ S
      · simp only [Set.indicator_of_mem hxS, norm_one, one_pow, mul_one]
        exact le_of_lt hxS
      · simp [hxS]
    nlinarith
  have hquad_le : (inner ℂ φ (B φ)).re ≤ ‖B‖ * ‖φ‖ ^ 2 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm φ (B φ)).trans
      ((mul_le_mul_of_nonneg_left (B.le_opNorm φ) (norm_nonneg φ)).trans_eq (by ring)))
  have hlc : lam * c ≤ ‖B‖ := by nlinarith
  dsimp [c] at hlc
  nlinarith

/-- Exact eigenvector identity (`\label{prop:secular}`): if `R_* > lam * essSup m π`
satisfies `secularFunc π lam m R_* = 1`, then `h_*(x) = Real.sqrt (m x) / (R_* - lam * m x)` is a
nonzero eigenvector of `M_m^{1/2} Q_λ M_m^{1/2}` with eigenvalue `R_*`, so
`R_* ≤ ‖M_m^{1/2} Q_λ M_m^{1/2}‖`. -/
theorem one_step_eigenvector_of_secular_eq_one (π : Measure 𝒳) [IsProbabilityMeasure π]
    (m : 𝒳 → ℝ) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam R_star : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hR : lam * essSup m π < R_star) (hsec : secularFunc π lam m R_star = 1) :
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x)
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    let M_half := realMulOp π u (hf := hu_meas) (hb := hu_bdd)
    ∃ h_star : Lp ℂ 2 π, h_star ≠ 0 ∧
      (h_star : 𝒳 → ℂ) =ᵐ[π] (fun x ↦ ((Real.sqrt (m x) / (R_star - lam * m x) : ℝ) : ℂ)) ∧
      (M_half * leonPerronOp π lam * M_half) h_star = (R_star : ℂ) • h_star ∧
      R_star ≤ ‖M_half * leonPerronOp π lam * M_half‖ := by
  intro u hu_meas hu_bdd M_half
  have ⟨C, hC⟩ := hmb
  set κ : ℝ := lam * essSup m π
  have hδ : 0 < R_star - κ := sub_pos.mpr hR
  let h_fun : 𝒳 → ℂ := fun x ↦ ((Real.sqrt (m x) / (R_star - lam * m x) : ℝ) : ℂ)
  have hh_mem : MemLp h_fun 2 π := MemLp.of_bound (Complex.measurable_ofReal.comp
        (hm.sqrt.div (measurable_const.sub (measurable_const.mul hm)))).aestronglyMeasurable
      (Real.sqrt (max C 0) / (R_star - κ)) (by
        filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
        dsimp [h_fun]
        have h2 : R_star - κ ≤ R_star - lam * m x := by
          linarith [mul_le_mul_of_nonneg_left hx hlam0]
        rw [Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (Real.sqrt_nonneg _) (lt_of_lt_of_le hδ h2).le)]
        exact div_le_div₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt ((hC x).trans (le_max_left C 0))) hδ h2)
  let h_star : Lp ℂ 2 π := hh_mem.toLp h_fun
  have h1lam : 1 - lam ≠ 0 := ne_of_gt (sub_pos.mpr hlam1)
  rw [secularFunc_def] at hsec
  have h_int_eq : ∫ x, m x / (R_star - lam * m x) ∂π = (1 - lam)⁻¹ :=
    eq_inv_of_mul_eq_one_right hsec
  have h_inner_eq : inner ℂ (constOne π) (M_half h_star) = (((1 - lam)⁻¹ : ℝ) : ℂ) := by
    rw [inner_constOne_eq_integral]
    have hae : (M_half h_star : 𝒳 → ℂ) =ᵐ[π]
        fun x ↦ ((m x / (R_star - lam * m x) : ℝ) : ℂ) := by
      filter_upwards [realMulOp_ae_eq π u (hf := hu_meas) (hb := hu_bdd) h_star,
        hh_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      dsimp [u, h_fun]
      rw [← Complex.ofReal_mul, ← mul_div_assoc, Real.mul_self_sqrt (hm0 x)]
    rw [integral_congr_ae hae, integral_complex_ofReal, h_int_eq]
  have hh_ne : h_star ≠ 0 := by
    intro h0
    have h1 : inner ℂ (constOne π) (M_half h_star) = 0 := by simp [h0]
    rw [h_inner_eq, Complex.ofReal_eq_zero, inv_eq_zero] at h1
    exact h1lam h1
  have heig : (M_half * leonPerronOp π lam * M_half) h_star = (R_star : ℂ) • h_star := by
    have hQ : leonPerronOp π lam (M_half h_star) = (lam : ℂ) • (M_half h_star) + constOne π := by
      rw [leonPerronOp_eq_add, add_apply, smul_apply, smul_apply,
        one_apply_eq_self, constProj_apply, h_inner_eq, smul_smul]
      have hsc : (1 - (lam : ℂ)) * (((1 - lam)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
          mul_inv_cancel₀ h1lam, Complex.ofReal_one]
      rw [hsc, one_smul]
    change M_half (leonPerronOp π lam (M_half h_star)) = (R_star : ℂ) • h_star
    rw [hQ, map_add, map_smul]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((lam : ℂ) • M_half (M_half h_star)) (M_half (constOne π)),
      Lp.coeFn_smul ((lam : ℂ)) (M_half (M_half h_star)),
      realMulOp_ae_eq π u (hf := hu_meas) (hb := hu_bdd) (M_half h_star),
      realMulOp_ae_eq π u (hf := hu_meas) (hb := hu_bdd) h_star,
      realMulOp_ae_eq π u (hf := hu_meas) (hb := hu_bdd) (constOne π),
      constOne_ae_eq π, Lp.coeFn_smul ((R_star : ℂ)) h_star,
      hh_mem.coeFn_toLp, ae_le_essSup_of_bdd hmb] with x hxadd hxsmul hxM2 hxM1 hxMc hx1 hxr hxh hmx
    rw [hxadd, Pi.add_apply, hxsmul, Pi.smul_apply, hxM2, hxM1, hxMc, hx1, hxr, Pi.smul_apply, hxh]
    dsimp [u, h_fun]
    have hden0 : R_star - lam * m x ≠ 0 :=
      ne_of_gt (by linarith [mul_le_mul_of_nonneg_left hmx hlam0])
    simp only [mul_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    rw [← mul_assoc (Real.sqrt (m x)), Real.mul_self_sqrt (hm0 x)]
    field_simp
    ring
  have hle_norm : R_star ≤ ‖M_half * leonPerronOp π lam * M_half‖ := by
    have hnorm_eq : ‖(M_half * leonPerronOp π lam * M_half) h_star‖ = R_star * ‖h_star‖ := by
      rw [heig, norm_smul, Complex.norm_real, Real.norm_of_nonneg (lt_of_le_of_lt
        (mul_nonneg hlam0 (essSup_nonneg_of_nonneg π hm0 hmb)) hR).le]
    have hle := ContinuousLinearMap.le_opNorm (M_half * leonPerronOp π lam * M_half) h_star
    rw [hnorm_eq] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hh_ne)
  exact ⟨h_star, hh_ne, hh_mem.coeFn_toLp, heig, hle_norm⟩

/-- Exact one-step bound (`\label{prop:secular}`, `\label{eq:one-step-exact}`): for `lam ∈ [0, 1)`
and bounded measurable non-negative `m : 𝒳 → ℝ` with `κ := lam * essSup m π`,
`‖M_m^{1/2} Q_λ M_m^{1/2}‖ = sInf { R > κ : Φ(R) ≤ 1 }`. -/
theorem one_step_norm_eq_sInf_secular (π : Measure 𝒳) [IsProbabilityMeasure π]
    (m : 𝒳 → ℝ) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x)
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    ‖realMulOp π u (hf := hu_meas) (hb := hu_bdd) * leonPerronOp π lam *
        realMulOp π u (hf := hu_meas) (hb := hu_bdd)‖ =
      sInf {R : ℝ | lam * essSup m π < R ∧ secularFunc π lam m R ≤ 1} := by
  intro u hu_meas hu_bdd
  set B := realMulOp π u (hf := hu_meas) (hb := hu_bdd) * leonPerronOp π lam *
    realMulOp π u (hf := hu_meas) (hb := hu_bdd)
  set κ : ℝ := lam * essSup m π
  set S_set : Set ℝ := {R : ℝ | κ < R ∧ secularFunc π lam m R ≤ 1}
  have hS_nonempty : S_set.Nonempty := by
    have hev := (tendsto_order.mp (secularFunc_tendsto_zero π hm hm0 hmb hlam0 hlam1)).2 1
      zero_lt_one
    obtain ⟨R₁, hR₁_gt, hR₁_lt⟩ := ((eventually_gt_atTop κ).and hev).exists
    exact ⟨R₁, hR₁_gt, hR₁_lt.le⟩
  have hS_bddBelow : BddBelow S_set := ⟨κ, fun R hR ↦ hR.1.le⟩
  have h_upper : ‖B‖ ≤ sInf S_set := by
    refine le_csInf hS_nonempty fun R hR ↦ ?_
    have hR_pos : 0 < R :=
      lt_of_le_of_lt (mul_nonneg hlam0 (essSup_nonneg_of_nonneg π hm0 hmb)) hR.1
    have hadm : ∀ᵐ x ∂π, R - κ ≤ R - lam * m x := by
      filter_upwards [ae_le_essSup_of_bdd hmb] with x hx
      linarith [mul_le_mul_of_nonneg_left hx hlam0]
    have hsec_int : (1 - lam) * ∫ x, m x / (R - lam * m x) ∂π ≤ 1 := by
      simpa only [secularFunc_def] using hR.2
    exact (weight_resolvent_criterion π m hm hm0 hmb hlam0 hlam1 hR_pos
      (sub_pos.mpr hR.1) hadm hsec_int).2
  have h_lower : sInf S_set ≤ ‖B‖ := by
    by_cases hex : ∃ R₀ > κ, 1 < secularFunc π lam m R₀
    · obtain ⟨R₀, hR₀_gt, hR₀_val⟩ := hex
      obtain ⟨R₁, hR₁_gt, hR₁_le⟩ := hS_nonempty
      have hR₀_lt_R₁ : R₀ < R₁ := by
        by_contra hle
        push Not at hle
        linarith [secularFunc_antitoneOn π hm hm0 hmb hlam0 hlam1 hR₁_gt hR₀_gt hle]
      obtain ⟨R_star, hR_star_mem, hR_star_eq⟩ := intermediate_value_Icc' hR₀_lt_R₁.le
        ((secularFunc_continuousOn π hm hm0 hmb hlam0 hlam1).mono
          (fun R hR ↦ lt_of_lt_of_le hR₀_gt hR.1)) ⟨hR₁_le, hR₀_val.le⟩
      have hR_star_gt : κ < R_star := lt_of_lt_of_le hR₀_gt hR_star_mem.1
      obtain ⟨_, _, _, _, hR_le⟩ :=
        one_step_eigenvector_of_secular_eq_one π m hm hm0 hmb hlam0 hlam1 hR_star_gt hR_star_eq
      exact (csInf_le hS_bddBelow ⟨hR_star_gt, hR_star_eq.le⟩).trans hR_le
    · push Not at hex
      have hS_eq : S_set = Set.Ioi κ := by
        ext R
        simp only [S_set, Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
        exact fun hR ↦ hex R hR
      rw [hS_eq, csInf_Ioi]
      exact opNorm_symmetrized_ge_kappa π m hm hm0 hmb hlam0 hlam1
  exact le_antisymm h_upper h_lower

/-- Dichotomy root case (`\label{prop:secular}`): when `0 < m x` for all `x` and
`∃ R₀ > lam * essSup m π, 1 < secularFunc π lam m R₀`, there exists a unique
`R_star ∈ Set.Ioi (lam * essSup m π)` such that `secularFunc π lam m R_star = 1`, and
`‖M_m^{1/2} Q_λ M_m^{1/2}‖ = R_star`. -/
theorem one_step_norm_eq_root_of_exists_gt_one (π : Measure 𝒳) [IsProbabilityMeasure π]
    (m : 𝒳 → ℝ) (hm : Measurable m) (hm_pos : ∀ x, 0 < m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hex : ∃ R₀ > lam * essSup m π, 1 < secularFunc π lam m R₀) :
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x)
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    ∃ R_star ∈ Set.Ioi (lam * essSup m π),
      secularFunc π lam m R_star = 1 ∧
      (∀ R' ∈ Set.Ioi (lam * essSup m π), secularFunc π lam m R' = 1 → R' = R_star) ∧
      ‖realMulOp π u (hf := hu_meas) (hb := hu_bdd) * leonPerronOp π lam *
        realMulOp π u (hf := hu_meas) (hb := hu_bdd)‖ = R_star := by
  intro u hu_meas hu_bdd
  have hm0 : ∀ x, 0 ≤ m x := fun x ↦ (hm_pos x).le
  set κ : ℝ := lam * essSup m π
  obtain ⟨R₀, hR₀_gt, hR₀_val⟩ := hex
  have hev := (tendsto_order.mp (secularFunc_tendsto_zero π hm hm0 hmb hlam0 hlam1)).2 1
    zero_lt_one
  obtain ⟨R₁, hR₁_gt, hR₁_lt⟩ := ((eventually_gt_atTop κ).and hev).exists
  have hanti := secularFunc_antitoneOn π hm hm0 hmb hlam0 hlam1
  have hsanti := secularFunc_strictAntiOn π hm hm_pos hmb hlam0 hlam1
  have hR₀_lt_R₁ : R₀ < R₁ := by
    by_contra hle
    push Not at hle
    linarith [hanti hR₁_gt hR₀_gt hle]
  obtain ⟨R_star, hR_star_mem, hR_star_eq⟩ := intermediate_value_Icc' hR₀_lt_R₁.le
    ((secularFunc_continuousOn π hm hm0 hmb hlam0 hlam1).mono
      (fun R hR ↦ lt_of_lt_of_le hR₀_gt hR.1)) ⟨hR₁_lt.le, hR₀_val.le⟩
  have hR_star_gt : R_star ∈ Set.Ioi κ := lt_of_lt_of_le hR₀_gt hR_star_mem.1
  refine ⟨R_star, hR_star_gt, hR_star_eq, ?_, ?_⟩
  · intro R' hR' hR'_eq
    exact hsanti.injOn hR' hR_star_gt (hR'_eq.trans hR_star_eq.symm)
  · rw [one_step_norm_eq_sInf_secular π m hm hm0 hmb hlam0 hlam1]
    set S_set : Set ℝ := {R : ℝ | κ < R ∧ secularFunc π lam m R ≤ 1}
    have hS_bddBelow : BddBelow S_set := ⟨κ, fun R hR ↦ hR.1.le⟩
    refine le_antisymm (csInf_le hS_bddBelow ⟨hR_star_gt, hR_star_eq.le⟩) ?_
    refine le_csInf ⟨R_star, hR_star_gt, hR_star_eq.le⟩ fun R hR ↦ ?_
    by_contra hlt
    push Not at hlt
    have hgt := hsanti hR.1 hR_star_gt hlt
    linarith [hR.2]

/-- Dichotomy boundary case (`\label{prop:secular}`): when
`∀ R > lam * essSup m π, secularFunc π lam m R ≤ 1`,
`‖M_m^{1/2} Q_λ M_m^{1/2}‖ = lam * essSup m π`. -/
theorem one_step_norm_eq_kappa_of_le_one (π : Measure 𝒳) [IsProbabilityMeasure π]
    (m : 𝒳 → ℝ) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hle : ∀ R > lam * essSup m π, secularFunc π lam m R ≤ 1) :
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x)
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    ‖realMulOp π u (hf := hu_meas) (hb := hu_bdd) * leonPerronOp π lam *
      realMulOp π u (hf := hu_meas) (hb := hu_bdd)‖ = lam * essSup m π := by
  intro u hu_meas hu_bdd
  rw [one_step_norm_eq_sInf_secular π m hm hm0 hmb hlam0 hlam1]
  have hS_eq : {R : ℝ | lam * essSup m π < R ∧ secularFunc π lam m R ≤ 1} =
      Set.Ioi (lam * essSup m π) := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
    exact fun hR ↦ hle R hR
  rw [hS_eq, csInf_Ioi]

end SecularEquation

end

end Papers.arxiv_2609_23098
