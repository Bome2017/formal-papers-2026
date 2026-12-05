module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, William Kyle Barker, "The
   traveling wave solutions of the 1D hyperbolic Keller-Segel equations", arXiv:2608.12226,
   https://arxiv.org/abs/2608.12226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12226.Defs
public import Papers.arxiv_2608_12226.NonVacuumContinuity
public import Papers.arxiv_2608_12226.NonVacuumCurves
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.OrderClosed

/-!
# Non-Vacuum Far-Field Traveling Waves: Four Families of Continuous Profiles

Construction and asymptotic characterization of all four families of non-trivial continuous
traveling-wave solutions to the 1D hyperbolic Keller–Segel system with non-vacuum, non-saturated
left far-field state $\sigma_\infty \in (0, 1)$ and nonzero wave speed $c \ne 0$, following
Sections 5.3.1–5.3.4 (Propositions `prop:tw++`, `prop:tw+-`, `prop:tw-+`, `prop:tw--`) of Liu
and Barker (`arXiv:2608.12226`). All results are proved under standard Lean axioms.

## Main declarations

- `eq_012_tw_nv`, `eq_013_tw_nv_repaired`: differential inequalities for $T_c + \frac{1}{2c} R_c$
  in the `++` regime (`012-tw-nv` and repaired `013-tw-nv`).
- `existsUnique_integralCurve_pp`, `integralCurvePP`, `integralCurvePP_spec`, `prop_tw_pos_pos`:
  Case `++` ($c > 0$, $\sigma_c > \sigma_\infty$, Proposition `prop:tw++`).
- `tw_pos_pos_asymptotic_slope_gap`, `tendsto_ratio_tw_pos_pos_atTop`: asymptotic slope separation
  of `++` trajectories between $\xi \to -\infty$ and $\xi \to +\infty$.
- `existsUnique_integralCurve_pm`, `integralCurvePM`, `integralCurvePM_spec`, `prop_tw_pos_neg`:
  Case `+-` ($c < 0$, $\sigma_c > \sigma_\infty$, Proposition `prop:tw+-`).
- `integralCurveMP`, `integralCurveMP_spec`, `existsUnique_integralCurve_mp`, `prop_tw_neg_pos`:
  Case `-+` ($c > 0$, $\sigma_c < \sigma_\infty$, Proposition `prop:tw-+`, via saturation symmetry
  with the correct branch `303-tw-nv`).
- `integralCurveMM`, `integralCurveMM_spec`, `existsUnique_integralCurve_mm`, `prop_tw_neg_neg`:
  Case `--` ($c < 0$, $\sigma_c < \sigma_\infty$, Proposition `prop:tw--`, via saturation symmetry).

## Formalization Notes

The literal global two-sided exponential inequalities in Propositions `prop:tw++`, `prop:tw+-`,
`prop:tw-+`, and `prop:tw--` item 2 bullet 3, as well as the additive-rate formula `013-tw-nv`,
are replaced here by the sharp valid bounds split across $\xi \ge 0$ and $\xi \le 0$ and with
$\min / \max$ rates; Proposition `prop:tw-+` item 2 uses the correct branch `303-tw-nv`
(`sigmaBranchPos`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology
open scoped NNReal

/-! ### Shared private calculus, reflection, and traveling-wave helpers -/

private lemma deriv_sigmaBranchPos_le {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (T : ℝ) :
    0 < deriv (sigmaBranchPos c σ_inf) T ∧ deriv (sigmaBranchPos c σ_inf) T ≤ 1 / (c * σ_inf) := by
  refine ⟨deriv_sigmaBranchPos_pos hc hσ T, ?_⟩
  rw [(hasDerivAt_sigmaBranchPos hc hσ T).deriv]
  set Δ := (c - T) ^ 2 + 4 * c * T * σ_inf
  have hΔ_pos : 0 < Δ := sigmaBranch_disc_pos hc.ne' hσ T
  have hs_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hΔ_eq : Δ = ((T - c) + 2 * c * σ_inf) ^ 2 + 4 * c ^ 2 * σ_inf * (1 - σ_inf) := by
    dsimp only [Δ]; ring
  have h4 : 0 < 4 * c ^ 2 * σ_inf * (1 - σ_inf) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hc.ne')) hσ.1) (sub_pos.mpr hσ.2)
  have hlin_ge : -Real.sqrt Δ ≤ (T - c) + 2 * c * σ_inf := by
    nlinarith [Real.sq_sqrt hΔ_pos.le, hΔ_eq, h4]
  have hdiff_nn : 0 ≤ Real.sqrt Δ - ((T - c) + 2 * c * σ_inf) := by
    nlinarith [Real.sq_sqrt hΔ_pos.le, hΔ_eq, h4]
  have hmem := sigmaBranchPos_mem_Ioo hc hσ T
  have hsq_le : sigmaBranchPos c σ_inf T ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
  have hnum : sigmaBranchPos c σ_inf T ^ 2 * (Real.sqrt Δ - ((T - c) + 2 * c * σ_inf)) ≤
      2 * Real.sqrt Δ := by nlinarith
  rw [div_le_div_iff₀ (mul_pos (mul_pos (mul_pos zero_lt_two hc) hσ.1) hs_pos) (mul_pos hc hσ.1)]
  nlinarith [mul_pos hc hσ.1, hnum]

private lemma locallyLipschitzOn_sigmaBranchPos_sub {c σ_inf : ℝ} (hc : 0 < c)
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    LocallyLipschitzOn (Ioi 0) (fun u ↦ sigmaBranchPos c σ_inf u - σ_inf) := by
  let K : ℝ≥0 := ⟨1 / (c * σ_inf), by positivity [hσ.1.le]⟩
  have hlip : LipschitzWith K (fun u ↦ sigmaBranchPos c σ_inf u - σ_inf) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun u ↦ ((hasDerivAt_sigmaBranchPos hc hσ u).sub_const σ_inf).differentiableAt) fun u ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      ((hasDerivAt_sigmaBranchPos hc hσ u).sub_const σ_inf).deriv,
      ← (hasDerivAt_sigmaBranchPos hc hσ u).deriv]
    have hb := deriv_sigmaBranchPos_le hc hσ u
    rw [abs_of_pos hb.1]; exact hb.2
  exact hlip.locallyLipschitz.locallyLipschitzOn

private lemma locallyLipschitzOn_fluxDiv_sigmaBranchPos {c σ_inf : ℝ} (hc : 0 < c)
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    LocallyLipschitzOn (Ici 0) (fun u ↦ logisticFlux (sigmaBranchPos c σ_inf u) / c) := by
  let K : ℝ≥0 := ⟨1 / (c ^ 2 * σ_inf), by positivity [hσ.1.le]⟩
  have hd : ∀ u, HasDerivAt (fun x ↦ logisticFlux (sigmaBranchPos c σ_inf x) / c)
      ((1 - 2 * sigmaBranchPos c σ_inf u) * deriv (sigmaBranchPos c σ_inf) u / c) u := fun u ↦ by
    have h1 := (hasDerivAt_logisticFlux (sigmaBranchPos c σ_inf u)).comp u
      (hasDerivAt_sigmaBranchPos hc hσ u)
    rw [← (hasDerivAt_sigmaBranchPos hc hσ u).deriv] at h1
    exact h1.div_const c
  have hlip : LipschitzWith K (fun u ↦ logisticFlux (sigmaBranchPos c σ_inf u) / c) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hd u).differentiableAt) fun u ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hd u).deriv, abs_div,
      abs_of_pos hc, abs_mul]
    have hmem := sigmaBranchPos_mem_Ioo hc hσ u
    have h1 : |1 - 2 * sigmaBranchPos c σ_inf u| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
    have hb := deriv_sigmaBranchPos_le hc hσ u
    rw [abs_of_pos hb.1, show (K : ℝ) = 1 / (c ^ 2 * σ_inf) from rfl]
    have hdiv := div_le_div_of_nonneg_right
      (show |1 - 2 * sigmaBranchPos c σ_inf u| * deriv (sigmaBranchPos c σ_inf) u ≤
        1 / (c * σ_inf) by nlinarith [hb.1, hb.2]) hc.le
    exact hdiv.trans_eq (by field_simp [hc.ne', hσ.1.ne'])
  exact hlip.locallyLipschitz.locallyLipschitzOn

private lemma isSemiWave_of_ode {c σ_inf : ℝ} {R T σ S : ℝ → ℝ}
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hS_eq : ∀ ξ, S ξ = R ξ + σ_inf)
    (hR_deriv : ∀ ξ, HasDerivAt R (T ξ) ξ)
    (hT_deriv : ∀ ξ, HasDerivAt T (R ξ + σ_inf - σ ξ) ξ)
    (hσ_mem : ∀ ξ, σ ξ ∈ Ioo (0 : ℝ) 1) (hσ_diff : ∀ ξ, DifferentiableAt ℝ σ ξ)
    (hflux : ∀ ξ, -c * σ ξ + logisticFlux (σ ξ) * T ξ = -c * σ_inf)
    (hR_bot : Tendsto R atBot (𝓝 0)) (hT_bot : Tendsto T atBot (𝓝 0))
    (hσ_bot : Tendsto σ atBot (𝓝 σ_inf)) :
    Continuous σ ∧ ContDiff ℝ 1 S ∧ IsEntropyTravelingWave c ∅ σ S ∧
      IsLeftFarField σ_inf σ S ∧ IsOneSidedTravelingSemiWave c σ_inf ∅ σ S := by
  have hS_deriv : ∀ ξ, HasDerivAt S (T ξ) ξ := fun ξ ↦ by
    rw [show S = fun x ↦ R x + σ_inf from funext hS_eq]; exact (hR_deriv ξ).add_const σ_inf
  have hderivS : deriv S = T := funext fun ξ ↦ (hS_deriv ξ).deriv
  have hS_C1 : ContDiff ℝ 1 S := contDiff_one_iff_deriv.mpr
    ⟨fun ξ ↦ (hS_deriv ξ).differentiableAt,
     hderivS ▸ continuous_iff_continuousAt.mpr fun ξ ↦ (hT_deriv ξ).continuousAt⟩
  have htw : IsEntropyTravelingWave c ∅ σ S := by
    refine isEntropyTravelingWave_iff.mpr
      ⟨fun ξ ↦ ⟨(hσ_mem ξ).1.le, (hσ_mem ξ).2.le⟩, hS_C1, fun ξ _ ↦ ?_, fun _ h ↦ h.elim⟩
    refine ⟨hσ_diff ξ, ?_, by rw [hderivS, hS_eq ξ]; exact hT_deriv ξ⟩
    rw [show (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) = fun _ ↦ -c * σ_inf from
      funext fun y ↦ by rw [hderivS]; exact hflux y]
    exact hasDerivAt_const ξ (-c * σ_inf)
  have hff : IsLeftFarField σ_inf σ S := isLeftFarField_iff.mpr
    ⟨hσ_bot, by rw [show S = fun x ↦ R x + σ_inf from funext hS_eq]
                simpa using hR_bot.add tendsto_const_nhds, hderivS ▸ hT_bot⟩
  exact ⟨continuous_iff_continuousAt.mpr fun ξ ↦ (hσ_diff ξ).continuousAt, hS_C1, htw, hff,
    isOneSidedTravelingSemiWave_iff.mpr ⟨⟨hσ_inf.1.le, hσ_inf.2.le⟩, htw, Or.inl hff⟩⟩

private lemma strict_exp_bounds_of_le {r u : ℝ → ℝ} {m M r₀ : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hr₀ : 0 < r₀)
    (hpos : ∀ ξ ≥ 0, r₀ * Real.exp (m * ξ) ≤ r ξ ∧ r ξ ≤ r₀ * Real.exp (M * ξ) ∧
      m * r₀ * Real.exp (m * ξ) ≤ u ξ ∧ u ξ ≤ M * r₀ * Real.exp (M * ξ))
    (hneg : ∀ ξ ≤ 0, r₀ * Real.exp (M * ξ) ≤ r ξ ∧ r ξ ≤ r₀ * Real.exp (m * ξ) ∧
      m * r₀ * Real.exp (M * ξ) ≤ u ξ ∧ u ξ ≤ M * r₀ * Real.exp (m * ξ)) :
    ∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
      (∀ ξ ≥ 0, a₁ * Real.exp (lam₁ * ξ) < r ξ ∧ r ξ < a₂ * Real.exp (lam₂ * ξ) ∧
        a₁ * Real.exp (lam₁ * ξ) < u ξ ∧ u ξ < a₂ * Real.exp (lam₂ * ξ)) ∧
      (∀ ξ ≤ 0, a₁ * Real.exp (lam₂ * ξ) < r ξ ∧ r ξ < a₂ * Real.exp (lam₁ * ξ) ∧
        a₁ * Real.exp (lam₂ * ξ) < u ξ ∧ u ξ < a₂ * Real.exp (lam₁ * ξ)) := by
  let a₁ : ℝ := min 1 m * r₀ / 2; let a₂ : ℝ := 2 * max 1 M * r₀
  have hmin : 0 < min 1 m * r₀ := mul_pos (lt_min zero_lt_one hm) hr₀
  have h1 : a₁ < r₀ ∧ a₁ < m * r₀ := by
    have hml := min_le_left (1 : ℝ) m; have hmr := min_le_right (1 : ℝ) m
    exact ⟨by dsimp [a₁]; nlinarith, by dsimp [a₁]; nlinarith⟩
  have h2 : r₀ < a₂ ∧ M * r₀ < a₂ := by
    have hml := le_max_left (1 : ℝ) M; have hmr := le_max_right (1 : ℝ) M
    exact ⟨by dsimp [a₂]; nlinarith, by dsimp [a₂]; nlinarith [mul_pos (hm.trans_le hmM) hr₀]⟩
  refine ⟨a₁, a₂, m, M, div_pos hmin zero_lt_two, hr₀.trans h2.1, hm, hmM,
    fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · obtain ⟨hr1, hr2, hu1, hu2⟩ := hpos ξ hξ
    have hem := Real.exp_pos (m * ξ); have heM := Real.exp_pos (M * ξ)
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · obtain ⟨hr1, hr2, hu1, hu2⟩ := hneg ξ hξ
    have hem := Real.exp_pos (m * ξ); have heM := Real.exp_pos (M * ξ)
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma neg_strict_exp_bounds {r u : ℝ → ℝ}
    (h : ∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
      (∀ ξ ≥ 0, a₁ * Real.exp (lam₁ * ξ) < r ξ ∧ r ξ < a₂ * Real.exp (lam₂ * ξ) ∧
        a₁ * Real.exp (lam₁ * ξ) < u ξ ∧ u ξ < a₂ * Real.exp (lam₂ * ξ)) ∧
      (∀ ξ ≤ 0, a₁ * Real.exp (lam₂ * ξ) < r ξ ∧ r ξ < a₂ * Real.exp (lam₁ * ξ) ∧
        a₁ * Real.exp (lam₂ * ξ) < u ξ ∧ u ξ < a₂ * Real.exp (lam₁ * ξ))) :
    ∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
      (∀ ξ ≥ 0, -a₂ * Real.exp (lam₂ * ξ) < -r ξ ∧ -r ξ < -a₁ * Real.exp (lam₁ * ξ) ∧
        -a₂ * Real.exp (lam₂ * ξ) < -u ξ ∧ -u ξ < -a₁ * Real.exp (lam₁ * ξ)) ∧
      (∀ ξ ≤ 0, -a₂ * Real.exp (lam₁ * ξ) < -r ξ ∧ -r ξ < -a₁ * Real.exp (lam₂ * ξ) ∧
        -a₂ * Real.exp (lam₁ * ξ) < -u ξ ∧ -u ξ < -a₁ * Real.exp (lam₂ * ξ)) := by
  obtain ⟨a₁, a₂, lam₁, lam₂, ha₁, ha₂, hlam₁, hlam12, hpos, hneg⟩ := h
  exact ⟨a₁, a₂, lam₁, lam₂, ha₁, ha₂, hlam₁, hlam12,
    fun ξ hξ ↦ let ⟨h1, h2, h3, h4⟩ := hpos ξ hξ
      ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ξ hξ ↦ let ⟨h1, h2, h3, h4⟩ := hneg ξ hξ
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma pos_strict_exp_bounds_of_neg {r u : ℝ → ℝ}
    (h : ∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
      (∀ ξ ≥ 0, -a₂ * Real.exp (lam₂ * ξ) < r ξ ∧ r ξ < -a₁ * Real.exp (lam₁ * ξ) ∧
        -a₂ * Real.exp (lam₂ * ξ) < u ξ ∧ u ξ < -a₁ * Real.exp (lam₁ * ξ)) ∧
      (∀ ξ ≤ 0, -a₂ * Real.exp (lam₁ * ξ) < r ξ ∧ r ξ < -a₁ * Real.exp (lam₂ * ξ) ∧
        -a₂ * Real.exp (lam₁ * ξ) < u ξ ∧ u ξ < -a₁ * Real.exp (lam₂ * ξ))) :
    ∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
      (∀ ξ ≥ 0, a₁ * Real.exp (lam₁ * ξ) < -r ξ ∧ -r ξ < a₂ * Real.exp (lam₂ * ξ) ∧
        a₁ * Real.exp (lam₁ * ξ) < -u ξ ∧ -u ξ < a₂ * Real.exp (lam₂ * ξ)) ∧
      (∀ ξ ≤ 0, a₁ * Real.exp (lam₂ * ξ) < -r ξ ∧ -r ξ < a₂ * Real.exp (lam₁ * ξ) ∧
        a₁ * Real.exp (lam₂ * ξ) < -u ξ ∧ -u ξ < a₂ * Real.exp (lam₁ * ξ)) := by
  obtain ⟨a₁, a₂, lam₁, lam₂, ha₁, ha₂, hlam₁, hlam12, hpos, hneg⟩ := h
  exact ⟨a₁, a₂, lam₁, lam₂, ha₁, ha₂, hlam₁, hlam12,
    fun ξ hξ ↦ let ⟨h1, h2, h3, h4⟩ := hpos ξ hξ
      ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ξ hξ ↦ let ⟨h1, h2, h3, h4⟩ := hneg ξ hξ
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma reflect_integralCurve_Ici_to_Iic {y f g : ℝ → ℝ} {a b : ℝ}
    (hy0 : y 0 = 0) (hycont : ContinuousOn y (Ici 0)) (hypos : ∀ r > 0, 0 < y r)
    (hyb : ∀ r ≥ 0, a * r ^ 2 ≤ y r ∧ y r ≤ b * r ^ 2)
    (hyd : ∀ r > 0, HasDerivAt y (2 * (r + f (Real.sqrt (y r)))) r)
    (hyd0 : HasDerivWithinAt y 0 (Ici 0) 0)
    (hyu : ∀ z : ℝ → ℝ, z 0 = 0 → ContinuousOn z (Ici 0) → (∀ r ≥ 0, 0 ≤ z r) →
      (∀ r > 0, HasDerivAt z (2 * (r + f (Real.sqrt (z r)))) r) → EqOn z y (Ici 0))
    (hfg : ∀ u ≥ 0, g u = -f u) :
    let Y : ℝ → ℝ := fun R ↦ y (-R)
    Y 0 = 0 ∧ ContinuousOn Y (Iic 0) ∧ (∀ R < 0, 0 < Y R) ∧
    (∀ R ≤ 0, a * R ^ 2 ≤ Y R ∧ Y R ≤ b * R ^ 2) ∧
    (∀ R < 0, HasDerivAt Y (2 * (R + g (Real.sqrt (Y R)))) R) ∧
    HasDerivWithinAt Y 0 (Iic 0) 0 ∧
    ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Iic 0) → (∀ R ≤ 0, 0 ≤ Z R) →
      (∀ R < 0, HasDerivAt Z (2 * (R + g (Real.sqrt (Z R)))) R) → EqOn Z Y (Iic 0) := by
  have hmaps : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun _ h ↦ neg_nonneg.mpr h
  have hyd0' : HasDerivWithinAt y 0 (Ici 0) (-(0 : ℝ)) := by rwa [neg_zero]
  refine ⟨by simp [hy0], hycont.comp continuous_neg.continuousOn hmaps,
    fun R hR ↦ hypos (-R) (neg_pos.mpr hR),
    fun R hR ↦ by simpa only [neg_sq] using hyb (-R) (neg_nonneg.mpr hR),
    fun R hR ↦ ((hyd (-R) (neg_pos.mpr hR)).comp R (hasDerivAt_neg R)).congr_deriv
      (by rw [hfg _ (Real.sqrt_nonneg _)]; ring),
    by simpa only [Function.comp_def, zero_mul] using
      hyd0'.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0)) hmaps,
    fun Z hZ0 hZcont hZnn hZd R hR ↦ ?_⟩
  have hzeq : EqOn (fun r ↦ Z (-r)) y (Ici 0) := hyu (fun r ↦ Z (-r)) (by simp [hZ0])
    (hZcont.comp continuous_neg.continuousOn fun _ hr ↦ neg_nonpos.mpr hr)
    (fun r hr ↦ hZnn (-r) (neg_nonpos.mpr hr)) fun r hr ↦
      ((hZd (-r) (neg_lt_zero.mpr hr)).comp r (hasDerivAt_neg r)).congr_deriv
        (by rw [hfg _ (Real.sqrt_nonneg _)]; ring)
  simpa only [neg_neg] using hzeq (neg_nonneg.mpr hR)

private lemma reflect_integralCurve_Iic_to_Ici {y f g : ℝ → ℝ} {a b : ℝ}
    (hy0 : y 0 = 0) (hycont : ContinuousOn y (Iic 0)) (hypos : ∀ r < 0, 0 < y r)
    (hyb : ∀ r ≤ 0, a * r ^ 2 ≤ y r ∧ y r ≤ b * r ^ 2)
    (hyd : ∀ r < 0, HasDerivAt y (2 * (r + f (Real.sqrt (y r)))) r)
    (hyd0 : HasDerivWithinAt y 0 (Iic 0) 0)
    (hyu : ∀ z : ℝ → ℝ, z 0 = 0 → ContinuousOn z (Iic 0) → (∀ r ≤ 0, 0 ≤ z r) →
      (∀ r < 0, HasDerivAt z (2 * (r + f (Real.sqrt (z r)))) r) → EqOn z y (Iic 0))
    (hfg : ∀ u ≥ 0, g u = -f u) :
    let Y : ℝ → ℝ := fun R ↦ y (-R)
    Y 0 = 0 ∧ ContinuousOn Y (Ici 0) ∧ (∀ R > 0, 0 < Y R) ∧
    (∀ R ≥ 0, a * R ^ 2 ≤ Y R ∧ Y R ≤ b * R ^ 2) ∧
    (∀ R > 0, HasDerivAt Y (2 * (R + g (Real.sqrt (Y R)))) R) ∧
    HasDerivWithinAt Y 0 (Ici 0) 0 ∧
    ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Ici 0) → (∀ R ≥ 0, 0 ≤ Z R) →
      (∀ R > 0, HasDerivAt Z (2 * (R + g (Real.sqrt (Z R)))) R) → EqOn Z Y (Ici 0) := by
  have hmaps : MapsTo Neg.neg (Ici (0 : ℝ)) (Iic (0 : ℝ)) := fun _ h ↦ neg_nonpos.mpr h
  have hyd0' : HasDerivWithinAt y 0 (Iic 0) (-(0 : ℝ)) := by rwa [neg_zero]
  refine ⟨by simp [hy0], hycont.comp continuous_neg.continuousOn hmaps,
    fun R hR ↦ hypos (-R) (neg_lt_zero.mpr hR),
    fun R hR ↦ by simpa only [neg_sq] using hyb (-R) (neg_nonpos.mpr hR),
    fun R hR ↦ ((hyd (-R) (neg_lt_zero.mpr hR)).comp R (hasDerivAt_neg R)).congr_deriv
      (by rw [hfg _ (Real.sqrt_nonneg _)]; ring),
    by simpa only [Function.comp_def, zero_mul] using
      hyd0'.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Ici 0)) hmaps,
    fun Z hZ0 hZcont hZnn hZd R hR ↦ ?_⟩
  have hzeq : EqOn (fun r ↦ Z (-r)) y (Iic 0) := hyu (fun r ↦ Z (-r)) (by simp [hZ0])
    (hZcont.comp continuous_neg.continuousOn fun _ hr ↦ neg_nonneg.mpr hr)
    (fun r hr ↦ hZnn (-r) (neg_nonneg.mpr hr)) fun r hr ↦
      ((hZd (-r) (neg_pos.mpr hr)).comp r (hasDerivAt_neg r)).congr_deriv
        (by rw [hfg _ (Real.sqrt_nonneg _)]; ring)
  simpa only [neg_neg] using hzeq (neg_nonpos.mpr hR)

/-! ### Section 5.3.1: Case `++` ($c > 0$, $\sigma_c > \sigma_\infty$, Proposition `prop:tw++`) -/

/-- Differential identity and two-sided inequality (`012-tw-nv`) for $T_c + \frac{1}{2c} R_c$
along a `++` traveling-wave trajectory ($c > 0$, $T_c > 0$, $\sigma_c \in (0, 1)$). -/
theorem eq_012_tw_nv {c : ℝ} {R_c T_c σ_c : ℝ → ℝ} {ξ : ℝ}
    (hc : 0 < c) (hT_pos : 0 < T_c ξ) (hσ : σ_c ξ ∈ Ioo (0 : ℝ) 1)
    (hR_deriv : HasDerivAt R_c (T_c ξ) ξ)
    (hT_deriv : HasDerivAt T_c (R_c ξ - logisticFlux (σ_c ξ) / c * T_c ξ) ξ) :
    R_c ξ + (1 / (4 * c)) * T_c ξ ≤ deriv (fun x ↦ T_c x + (1 / (2 * c)) * R_c x) ξ ∧
      deriv (fun x ↦ T_c x + (1 / (2 * c)) * R_c x) ξ =
        R_c ξ + (1 / (2 * c) - logisticFlux (σ_c ξ) / c) * T_c ξ ∧
      deriv (fun x ↦ T_c x + (1 / (2 * c)) * R_c x) ξ < R_c ξ + (1 / (2 * c)) * T_c ξ := by
  have hd : HasDerivAt (fun x ↦ T_c x + (1 / (2 * c)) * R_c x)
      (R_c ξ + (1 / (2 * c) - logisticFlux (σ_c ξ) / c) * T_c ξ) ξ :=
    (hT_deriv.add (hR_deriv.const_mul (1 / (2 * c)))).congr_deriv (by ring)
  rw [hd.deriv]
  have hg_pos : 0 < logisticFlux (σ_c ξ) / c := div_pos (logisticFlux_pos hσ.1 hσ.2) hc
  have hg_le : logisticFlux (σ_c ξ) / c ≤ 1 / (4 * c) := by
    rw [show (1 : ℝ) / (4 * c) = (1 / 4) / c by ring]
    exact div_le_div_of_nonneg_right (logisticFlux_le_quarter (σ_c ξ)) hc.le
  have hhalf : 1 / (2 * c) - 1 / (4 * c) = 1 / (4 * c) := by field_simp [hc.ne']; ring
  exact ⟨by nlinarith, rfl, by nlinarith⟩

/-- Sharp repaired differential inequality corresponding to `013-tw-nv`, replacing the additive
rates with $\min(2c, \frac{1}{4c})$ and $\max(2c, \frac{1}{2c})$. -/
theorem eq_013_tw_nv_repaired {c : ℝ} {R_c T_c σ_c : ℝ → ℝ} {ξ : ℝ}
    (hc : 0 < c) (hR_pos : 0 < R_c ξ) (hT_pos : 0 < T_c ξ) (hσ : σ_c ξ ∈ Ioo (0 : ℝ) 1)
    (hR_deriv : HasDerivAt R_c (T_c ξ) ξ)
    (hT_deriv : HasDerivAt T_c (R_c ξ - logisticFlux (σ_c ξ) / c * T_c ξ) ξ) :
    min (2 * c) (1 / (4 * c)) * (T_c ξ + (1 / (2 * c)) * R_c ξ) ≤
      deriv (fun x ↦ T_c x + (1 / (2 * c)) * R_c x) ξ ∧
    deriv (fun x ↦ T_c x + (1 / (2 * c)) * R_c x) ξ <
      max (2 * c) (1 / (2 * c)) * (T_c ξ + (1 / (2 * c)) * R_c ξ) := by
  obtain ⟨hlow, _, hup⟩ := eq_012_tw_nv hc hT_pos hσ hR_deriv hT_deriv
  have hRs : 0 < (1 / (2 * c)) * R_c ξ := mul_pos (by positivity) hR_pos
  have hcan : 2 * c * ((1 / (2 * c)) * R_c ξ) = R_c ξ := by field_simp [hc.ne']
  have h1 := mul_le_mul_of_nonneg_right (min_le_right (2 * c) (1 / (4 * c))) hT_pos.le
  have h2 := (mul_le_mul_of_nonneg_right (min_le_left (2 * c) (1 / (4 * c))) hRs.le).trans_eq hcan
  have h3 := mul_le_mul_of_nonneg_right (le_max_right (2 * c) (1 / (2 * c))) hT_pos.le
  have h4 := hcan.symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_left (2 * c) (1 / (2 * c))) hRs.le)
  exact ⟨by linarith [mul_add (min (2 * c) (1 / (4 * c))) (T_c ξ) ((1 / (2 * c)) * R_c ξ)],
    by linarith [mul_add (max (2 * c) (1 / (2 * c))) (T_c ξ) ((1 / (2 * c)) * R_c ξ)]⟩

/-- Existence and uniqueness of the `++` integral curve $Y_{++,0}$ through $(0, 0)$ solving
`101-tw-nv` on $[0, \infty)$ for $c > 0$ and $\sigma_\infty \in (0, 1)$
(Proposition `prop:tw++`, item 1). -/
theorem existsUnique_integralCurve_pp {c σ_inf : ℝ} (hc : 0 < c)
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    ∃ Y : ℝ → ℝ,
      Y 0 = 0 ∧ ContinuousOn Y (Ici 0) ∧ (∀ R > 0, 0 < Y R) ∧
      (∀ R ≥ 0, dampedLowerSlope (1 / (4 * c)) ^ 2 * R ^ 2 ≤ Y R ∧ Y R ≤ R ^ 2) ∧
      (∀ R > 0, HasDerivAt Y (2 * (R + σ_inf - sigmaBranchPos c σ_inf (Real.sqrt (Y R)))) R) ∧
      HasDerivWithinAt Y 0 (Ici 0) 0 ∧
      ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Ici 0) → (∀ R ≥ 0, 0 ≤ Z R) →
        (∀ R > 0, HasDerivAt Z (2 * (R + σ_inf - sigmaBranchPos c σ_inf (Real.sqrt (Z R)))) R) →
        EqOn Z Y (Ici 0) := by
  let φ : ℝ → ℝ := fun u ↦ sigmaBranchPos c σ_inf u - σ_inf
  have hB : 0 < 1 / (4 * c) := by positivity
  have hφ_bound : ∀ u ≥ 0, 0 ≤ φ u ∧ φ u ≤ 1 / (4 * c) * u ∧ φ u ≤ 1 := fun u hu ↦ by
    have hmem := sigmaBranchPos_mem_Ioo hc hσ_inf u
    have hflux := sigmaBranchPos_flux_eq hc hσ_inf u
    have hφ_eq : φ u = logisticFlux (sigmaBranchPos c σ_inf u) / c * u := by
      dsimp only [φ]; field_simp [hc.ne']; linarith
    have hq : logisticFlux (sigmaBranchPos c σ_inf u) / c ≤ 1 / (4 * c) := by
      rw [show (1 : ℝ) / (4 * c) = (1 / 4) / c by ring]
      exact div_le_div_of_nonneg_right (logisticFlux_le_quarter _) hc.le
    exact ⟨hφ_eq ▸ mul_nonneg (div_nonneg (logisticFlux_pos hmem.1 hmem.2).le hc.le) hu,
      hφ_eq ▸ mul_le_mul_of_nonneg_right hq hu, by dsimp only [φ]; linarith [hmem.2, hσ_inf.1]⟩
  obtain ⟨Y, hY0, hYcont, hYb, hYd, hYd0, hYu⟩ := existsUnique_damped_integralCurve hB
    (by simp [sigmaBranchPos_zero hc])
    (fun _ _ _ _ hab ↦ sub_le_sub_right ((strictMono_sigmaBranchPos hc hσ_inf).monotone hab) _)
    ((continuous_sigmaBranchPos hc hσ_inf).sub continuous_const).continuousOn
    (locallyLipschitzOn_sigmaBranchPos_sub hc hσ_inf) hφ_bound
  have hrew : ∀ R y : ℝ, 2 * (R - φ (Real.sqrt y)) =
      2 * (R + σ_inf - sigmaBranchPos c σ_inf (Real.sqrt y)) := fun _ _ ↦ by dsimp only [φ]; ring
  exact ⟨Y, hY0, hYcont,
    fun R hR ↦ lt_of_lt_of_le (mul_pos (sq_pos_of_pos (dampedLowerSlope_pos hB)) (sq_pos_of_pos hR))
      (hYb R hR.le).1,
    hYb, fun R hR ↦ by rw [← hrew]; exact hYd R hR, hYd0,
    fun Z h0 hc' hnn hd ↦ hYu Z h0 hc' hnn fun R hR ↦ by rw [hrew]; exact hd R hR⟩

/-- The canonical unique integral curve $Y_{++,0}$ solving `101-tw-nv` on $[0, \infty)$ for
$c > 0$ and $\sigma_\infty \in (0, 1)$ (totalized to $0$ outside the parameter domain). -/
noncomputable def integralCurvePP (c σ_inf : ℝ) : ℝ → ℝ :=
  if h : 0 < c ∧ σ_inf ∈ Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_integralCurve_pp h.1 h.2)
  else fun _ ↦ 0

/-- Full characterization of `integralCurvePP` (initial value, continuity, strict positivity,
quadratic cone bounds, ODE `101-tw-nv`, zero right derivative at $0$, and uniqueness). -/
theorem integralCurvePP_spec {c σ_inf : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    integralCurvePP c σ_inf 0 = 0 ∧ ContinuousOn (integralCurvePP c σ_inf) (Ici 0) ∧
    (∀ R > 0, 0 < integralCurvePP c σ_inf R) ∧
    (∀ R ≥ 0, dampedLowerSlope (1 / (4 * c)) ^ 2 * R ^ 2 ≤ integralCurvePP c σ_inf R ∧
      integralCurvePP c σ_inf R ≤ R ^ 2) ∧
    (∀ R > 0, HasDerivAt (integralCurvePP c σ_inf)
      (2 * (R + σ_inf - sigmaBranchPos c σ_inf (Real.sqrt (integralCurvePP c σ_inf R)))) R) ∧
    HasDerivWithinAt (integralCurvePP c σ_inf) 0 (Ici 0) 0 ∧
    ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Ici 0) → (∀ R ≥ 0, 0 ≤ Z R) →
      (∀ R > 0, HasDerivAt Z (2 * (R + σ_inf - sigmaBranchPos c σ_inf (Real.sqrt (Z R)))) R) →
      EqOn Z (integralCurvePP c σ_inf) (Ici 0) := by
  have heq : integralCurvePP c σ_inf = Classical.choose (existsUnique_integralCurve_pp hc hσ_inf) :=
    by simp only [integralCurvePP, hc, hσ_inf, and_self, ↓reduceDIte]
  exact heq ▸ Classical.choose_spec (existsUnique_integralCurve_pp hc hσ_inf)

/-- Value of `integralCurvePP` at $R = 0$: $Y_{++,0}(0) = 0$. -/
theorem integralCurvePP_zero {c σ_inf : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    integralCurvePP c σ_inf 0 = 0 := (integralCurvePP_spec hc hσ_inf).1

/-- Strict positivity of `integralCurvePP` on $(0, \infty)$ (Proposition `prop:tw++`, item 1). -/
theorem integralCurvePP_pos {c σ_inf : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) {R : ℝ}
    (hR : 0 < R) : 0 < integralCurvePP c σ_inf R := (integralCurvePP_spec hc hσ_inf).2.2.1 R hR

/-- Quadratic cone bounds for `integralCurvePP` on $[0, \infty)$. -/
theorem integralCurvePP_bounds {c σ_inf : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) {R : ℝ}
    (hR : 0 ≤ R) :
    dampedLowerSlope (1 / (4 * c)) ^ 2 * R ^ 2 ≤ integralCurvePP c σ_inf R ∧
      integralCurvePP c σ_inf R ≤ R ^ 2 := (integralCurvePP_spec hc hσ_inf).2.2.2.1 R hR

/-- ODE `101-tw-nv` satisfied by `integralCurvePP` on $(0, \infty)$. -/
theorem integralCurvePP_hasDerivAt {c σ_inf : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1)
    {R : ℝ} (hR : 0 < R) :
    HasDerivAt (integralCurvePP c σ_inf)
      (2 * (R + σ_inf - sigmaBranchPos c σ_inf (Real.sqrt (integralCurvePP c σ_inf R)))) R :=
  (integralCurvePP_spec hc hσ_inf).2.2.2.2.1 R hR

/-- Upper right-going smooth non-vacuum traveling wave (with sharp split two-sided exponential
bounds): for $c > 0$, $\sigma_\infty \in (0, 1)$, and $R_0 > 0$, there exists a global smooth
solution $(R_c, T_c)$ starting at $(R_0, \sqrt{Y_{++,0}(R_0)})$ giving a continuous one-sided
entropy traveling semi-wave $(\sigma_c, S_c)$ with $\sigma_\infty < \sigma_c < 1$ and
$\lim_{\xi \to +\infty} \sigma_c(\xi) = 1$. -/
theorem prop_tw_pos_pos {c σ_inf R₀ : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hR₀ : 0 < R₀) :
    ∃ R_c T_c σ_c S_c : ℝ → ℝ,
      R_c 0 = R₀ ∧ T_c 0 = Real.sqrt (integralCurvePP c σ_inf R₀) ∧
      (∀ ξ, 0 < R_c ξ ∧ 0 < T_c ξ) ∧
      (∀ ξ, T_c ξ = Real.sqrt (integralCurvePP c σ_inf (R_c ξ))) ∧
      (∀ ξ, HasDerivAt R_c (T_c ξ) ξ ∧ HasDerivAt T_c (R_c ξ + σ_inf - σ_c ξ) ξ ∧
        R_c ξ + σ_inf - σ_c ξ = R_c ξ - logisticFlux (σ_c ξ) / c * T_c ξ) ∧
      Tendsto R_c atBot (𝓝 0) ∧ Tendsto T_c atBot (𝓝 0) ∧
      Tendsto R_c atTop atTop ∧ Tendsto T_c atTop atTop ∧
      (∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
        (∀ ξ ≥ 0, a₁ * Real.exp (lam₁ * ξ) < R_c ξ ∧ R_c ξ < a₂ * Real.exp (lam₂ * ξ) ∧
          a₁ * Real.exp (lam₁ * ξ) < T_c ξ ∧ T_c ξ < a₂ * Real.exp (lam₂ * ξ)) ∧
        (∀ ξ ≤ 0, a₁ * Real.exp (lam₂ * ξ) < R_c ξ ∧ R_c ξ < a₂ * Real.exp (lam₁ * ξ) ∧
          a₁ * Real.exp (lam₂ * ξ) < T_c ξ ∧ T_c ξ < a₂ * Real.exp (lam₁ * ξ))) ∧
      (∀ ξ, σ_c ξ = sigmaBranchPos c σ_inf (T_c ξ) ∧ S_c ξ = R_c ξ + σ_inf) ∧
      (∀ ξ, σ_inf < σ_c ξ ∧ σ_c ξ < 1) ∧ Continuous σ_c ∧ ContDiff ℝ 1 S_c ∧
      IsEntropyTravelingWave c ∅ σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
      IsOneSidedTravelingSemiWave c σ_inf ∅ σ_c S_c ∧ Tendsto σ_c atTop (𝓝 1) := by
  let m : ℝ := dampedLowerSlope (1 / (4 * c))
  have hm : 0 < m := dampedLowerSlope_pos (by positivity)
  have hm1 : m ≤ 1 := (dampedLowerSlope_lt_one (by positivity)).le
  have hcone : ∀ r > 0, m * r ≤ Real.sqrt (integralCurvePP c σ_inf r) ∧
      Real.sqrt (integralCurvePP c σ_inf r) ≤ 1 * r := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := integralCurvePP_bounds hc hσ_inf hr.le
    have h1' : (m * r) ^ 2 ≤ integralCurvePP c σ_inf r := by simpa only [m, mul_pow] using h1
    exact ⟨by simpa only [Real.sqrt_sq (mul_pos hm hr).le] using Real.sqrt_le_sqrt h1',
      by simpa only [one_mul, Real.sqrt_sq hr.le] using Real.sqrt_le_sqrt h2⟩
  obtain ⟨R_c, T_c, hR0, hT0, hpos, hderiv, _, hexp_pos, hexp_neg,
      hR_bot, hT_bot, hR_top, hT_top⟩ :=
    exists_global_profile_of_integralCurve (g := fun u ↦ σ_inf - sigmaBranchPos c σ_inf u)
      hm hm1 hR₀ hcone fun r hr ↦ by
        simpa only [add_sub_assoc] using integralCurvePP_hasDerivAt hc hσ_inf hr
  let σ_c : ℝ → ℝ := fun ξ ↦ sigmaBranchPos c σ_inf (T_c ξ)
  let S_c : ℝ → ℝ := fun ξ ↦ R_c ξ + σ_inf
  have hT_deriv : ∀ ξ, HasDerivAt T_c (R_c ξ + σ_inf - σ_c ξ) ξ := fun ξ ↦ by
    simpa only [σ_c, add_sub_assoc] using (hderiv ξ).2
  have hflux_eq : ∀ ξ, -c * σ_c ξ + logisticFlux (σ_c ξ) * T_c ξ = -c * σ_inf :=
    fun ξ ↦ sigmaBranchPos_flux_eq hc hσ_inf (T_c ξ)
  have hσ_bot : Tendsto σ_c atBot (𝓝 σ_inf) := by
    simpa only [Function.comp_def, sigmaBranchPos_zero hc] using
      ((continuous_sigmaBranchPos hc hσ_inf).tendsto 0).comp hT_bot
  obtain ⟨hσ_cont, hS_C1, htw, hff, hsemi⟩ := isSemiWave_of_ode hσ_inf (fun _ ↦ rfl)
    (fun ξ ↦ (hderiv ξ).1) hT_deriv (fun ξ ↦ sigmaBranchPos_mem_Ioo hc hσ_inf (T_c ξ))
    (fun ξ ↦ ((hasDerivAt_sigmaBranchPos hc hσ_inf (T_c ξ)).comp ξ (hT_deriv ξ)).differentiableAt)
    hflux_eq hR_bot hT_bot hσ_bot
  refine ⟨R_c, T_c, σ_c, S_c, hR0, hT0, fun ξ ↦ ⟨(hpos ξ).1, (hpos ξ).2.1⟩,
    fun ξ ↦ (hpos ξ).2.2.1, fun ξ ↦ ⟨(hderiv ξ).1, hT_deriv ξ, ?_⟩,
    hR_bot, hT_bot, hR_top, hT_top, strict_exp_bounds_of_le hm hm1 hR₀ hexp_pos hexp_neg,
    fun _ ↦ ⟨rfl, rfl⟩,
    fun ξ ↦ ⟨sigmaBranchPos_gt_of_pos hc hσ_inf (hpos ξ).2.1,
      (sigmaBranchPos_mem_Ioo hc hσ_inf (T_c ξ)).2⟩,
    hσ_cont, hS_C1, htw, hff, hsemi, (tendsto_sigmaBranchPos_atTop hc hσ_inf).comp hT_top⟩
  have hf := hflux_eq ξ; field_simp [hc.ne']; linarith

/-- Asymptotic slope separation for `++` traveling-wave solutions: there exists $\mu < 1$ such
that $T_c(\xi) \le \mu R_c(\xi)$ for all sufficiently negative $\xi$, while for every
$\varepsilon > 0$ we have $(1 - \varepsilon) R_c(\xi) \le T_c(\xi)$ for all sufficiently large
$\xi$. -/
theorem tw_pos_pos_asymptotic_slope_gap {c σ_inf : ℝ} {R_c T_c : ℝ → ℝ}
    (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hpos : ∀ ξ, 0 < R_c ξ ∧ 0 < T_c ξ)
    (hR_deriv : ∀ ξ, HasDerivAt R_c (T_c ξ) ξ)
    (hT_deriv : ∀ ξ, HasDerivAt T_c (R_c ξ + σ_inf - sigmaBranchPos c σ_inf (T_c ξ)) ξ)
    (hR_bot : Tendsto R_c atBot (𝓝 0)) (hT_bot : Tendsto T_c atBot (𝓝 0))
    (hR_top : Tendsto R_c atTop atTop) :
    ∃ μ < 1, (∀ᶠ ξ in atBot, T_c ξ ≤ μ * R_c ξ) ∧
      ∀ ε > 0, ∀ᶠ ξ in atTop, (1 - ε) * R_c ξ ≤ T_c ξ := by
  let β : ℝ := logisticFlux σ_inf / (2 * c)
  have hβ_pos : 0 < β := div_pos (logisticFlux_pos hσ_inf.1 hσ_inf.2) (by linarith)
  let μ : ℝ := (-β + Real.sqrt (β ^ 2 + 4)) / 2
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ β ^ 2 + 4), Real.sqrt_nonneg (β ^ 2 + 4)]
  have hμ_sq : μ ^ 2 + β * μ = 1 := by
    dsimp only [μ]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ β ^ 2 + 4)]
  have hflux_lim : Tendsto (fun ξ ↦ logisticFlux (sigmaBranchPos c σ_inf (T_c ξ)) / c)
      atBot (𝓝 (logisticFlux σ_inf / c)) := by
    have h1 := ((continuous_sigmaBranchPos hc hσ_inf).tendsto 0).comp hT_bot
    rw [sigmaBranchPos_zero hc] at h1
    exact ((differentiable_logisticFlux.continuous.tendsto σ_inf).comp h1).div_const c
  have hβ_lt : β < logisticFlux σ_inf / c := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by linarith) hc]
    nlinarith [logisticFlux_pos hσ_inf.1 hσ_inf.2]
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.mp (hflux_lim.eventually (Ioi_mem_nhds hβ_lt))
  let G : ℝ → ℝ := fun ξ ↦ T_c ξ ^ 2 - μ ^ 2 * R_c ξ ^ 2
  have hG_deriv : ∀ ξ, HasDerivAt G
      (2 * T_c ξ * (R_c ξ + σ_inf - sigmaBranchPos c σ_inf (T_c ξ)) -
        2 * μ ^ 2 * R_c ξ * T_c ξ) ξ := fun ξ ↦
    ((hT_deriv ξ).pow 2).sub (((hR_deriv ξ).pow 2).const_mul (μ ^ 2)) |>.congr_deriv (by ring)
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun ξ ↦ (hG_deriv ξ).continuousAt
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    simpa [G] using (hT_bot.pow 2).sub (tendsto_const_nhds.mul (hR_bot.pow 2))
  have hG_le : ∀ ξ ≤ ξ₀, G ξ ≤ 0 := fun ξ₁ hξ₁ ↦ by
    by_contra hgt; have hG₁ : 0 < G ξ₁ := not_le.mp hgt
    obtain ⟨ξ₂, hξ₂_lt, hG₂⟩ :=
      ((eventually_lt_atBot ξ₁).and (hG_bot.eventually (Iio_mem_nhds (half_pos hG₁)))).exists
    let S : Set ℝ := Icc ξ₂ ξ₁ ∩ G ⁻¹' Iic (G ξ₁ / 2)
    have hS_bdd : BddAbove S := ⟨ξ₁, fun _ h ↦ h.1.2⟩
    let a : ℝ := sSup S
    have ha_mem : a ∈ S := (isClosed_Icc.inter (isClosed_Iic.preimage hG_cont)).csSup_mem
      ⟨ξ₂, ⟨le_rfl, hξ₂_lt.le⟩, hG₂.le⟩ hS_bdd
    have ha_le : G a ≤ G ξ₁ / 2 := ha_mem.2
    have ha_lt : a < ξ₁ := lt_of_le_of_ne ha_mem.1.2 fun heq ↦ by rw [heq] at ha_le; linarith
    have hanti : AntitoneOn G (Icc a ξ₁) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a ξ₁) hG_cont.continuousOn
        (fun x _ ↦ (hG_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hG_deriv x).deriv]
          have hGx_gt : G ξ₁ / 2 < G x := by
            by_contra hle
            exact not_le_of_gt hx.1 (le_csSup hS_bdd
              ⟨⟨ha_mem.1.1.trans hx.1.le, hx.2.le⟩, not_lt.mp hle⟩)
          have hT_gt : μ * R_c x < T_c x := by
            have h0 : 0 < T_c x ^ 2 - μ ^ 2 * R_c x ^ 2 := by dsimp only [G] at hGx_gt; linarith
            nlinarith [(hpos x).1, (hpos x).2]
          have hflux_x := sigmaBranchPos_flux_eq hc hσ_inf (T_c x)
          have hσ_diff : sigmaBranchPos c σ_inf (T_c x) - σ_inf =
              logisticFlux (sigmaBranchPos c σ_inf (T_c x)) / c * T_c x := by
            field_simp [hc.ne']; linarith
          have hβ_x : β * T_c x ≤ sigmaBranchPos c σ_inf (T_c x) - σ_inf :=
            hσ_diff ▸ mul_le_mul_of_nonneg_right (hξ₀ x (hx.2.le.trans hξ₁)).le (hpos x).2.le
          have h1 : (1 - μ ^ 2) * R_c x = β * (μ * R_c x) := by linear_combination -R_c x * hμ_sq
          have h2 : β * (μ * R_c x) < β * T_c x := mul_lt_mul_of_pos_left hT_gt hβ_pos
          have hstep : R_c x + σ_inf - sigmaBranchPos c σ_inf (T_c x) - μ ^ 2 * R_c x ≤ 0 := by
            linarith
          nlinarith [(hpos x).2, hstep]
    have hG_ant := hanti ⟨le_rfl, ha_lt.le⟩ ⟨ha_lt.le, le_rfl⟩ ha_lt.le
    linarith
  refine ⟨μ, by nlinarith, eventually_atBot.mpr ⟨ξ₀, fun ξ hξ ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · have hle : T_c ξ ^ 2 - μ ^ 2 * R_c ξ ^ 2 ≤ 0 := hG_le ξ hξ
    nlinarith [(hpos ξ).1, (hpos ξ).2, mul_pos hμ_pos (hpos ξ).1]
  · by_cases hε1 : 1 ≤ ε
    · exact Eventually.of_forall fun ξ ↦ by nlinarith [(hpos ξ).1, (hpos ξ).2]
    · have h1m : 0 < 1 - ε := sub_pos.mpr (not_le.mp hε1)
      let H : ℝ → ℝ := fun ξ ↦ T_c ξ ^ 2 - R_c ξ ^ 2 + 2 * R_c ξ
      have hH_deriv : ∀ ξ, HasDerivAt H
          (2 * T_c ξ * (1 + σ_inf - sigmaBranchPos c σ_inf (T_c ξ))) ξ := fun ξ ↦
        (((hT_deriv ξ).pow 2).sub ((hR_deriv ξ).pow 2)).add ((hR_deriv ξ).const_mul 2)
          |>.congr_deriv (by ring)
      have hH_mono : Monotone H := monotone_of_deriv_nonneg
        (fun ξ ↦ (hH_deriv ξ).differentiableAt) fun ξ ↦ by
          rw [(hH_deriv ξ).deriv]
          exact mul_nonneg (mul_nonneg zero_le_two (hpos ξ).2.le)
            (by linarith [(sigmaBranchPos_mem_Ioo hc hσ_inf (T_c ξ)).2, hσ_inf.1])
      have hH_bot : Tendsto H atBot (𝓝 0) := by
        simpa [H] using ((hT_bot.pow 2).sub (hR_bot.pow 2)).add (tendsto_const_nhds.mul hR_bot)
      have hH_nn : ∀ ξ, 0 ≤ H ξ := fun ξ ↦
        le_of_tendsto hH_bot (Filter.eventually_of_mem (Iic_mem_atBot ξ) fun η hη ↦ hH_mono hη)
      have hden_pos : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
      filter_upwards [hR_top.eventually (Ici_mem_atTop (2 / (1 - (1 - ε) ^ 2)))] with ξ hR_ge
      have h2_le : 2 ≤ (1 - (1 - ε) ^ 2) * R_c ξ := by linarith [(div_le_iff₀ hden_pos).mp hR_ge]
      have hH : 0 ≤ T_c ξ ^ 2 - R_c ξ ^ 2 + 2 * R_c ξ := hH_nn ξ
      nlinarith [(hpos ξ).1, (hpos ξ).2, mul_pos h1m (hpos ξ).1]

/-- Limit of the slope ratio $T_c(\xi) / R_c(\xi) \to 1$ as $\xi \to +\infty$ for any `++`
traveling-wave solution. -/
theorem tendsto_ratio_tw_pos_pos_atTop {c σ_inf : ℝ} {R_c T_c : ℝ → ℝ}
    (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hpos : ∀ ξ, 0 < R_c ξ ∧ 0 < T_c ξ)
    (hR_deriv : ∀ ξ, HasDerivAt R_c (T_c ξ) ξ)
    (hT_deriv : ∀ ξ, HasDerivAt T_c (R_c ξ + σ_inf - sigmaBranchPos c σ_inf (T_c ξ)) ξ)
    (hR_bot : Tendsto R_c atBot (𝓝 0)) (hT_bot : Tendsto T_c atBot (𝓝 0))
    (hR_top : Tendsto R_c atTop atTop) :
    Tendsto (fun ξ ↦ T_c ξ / R_c ξ) atTop (𝓝 1) := by
  let D : ℝ → ℝ := fun ξ ↦ T_c ξ ^ 2 - R_c ξ ^ 2
  have hD_deriv : ∀ ξ, HasDerivAt D
      (-2 * T_c ξ * (sigmaBranchPos c σ_inf (T_c ξ) - σ_inf)) ξ := fun ξ ↦
    (((hT_deriv ξ).pow 2).sub ((hR_deriv ξ).pow 2)).congr_deriv (by ring)
  have hD_anti : Antitone D := antitone_of_deriv_nonpos
    (fun ξ ↦ (hD_deriv ξ).differentiableAt) fun ξ ↦ by
      rw [(hD_deriv ξ).deriv]
      nlinarith [(hpos ξ).2, sigmaBranchPos_gt_of_pos hc hσ_inf (hpos ξ).2]
  have hT_le_R : ∀ ξ, T_c ξ ≤ R_c ξ := fun ξ ↦ by
    have hD_le : T_c ξ ^ 2 - R_c ξ ^ 2 ≤ 0 :=
      ge_of_tendsto (by simpa [D] using (hT_bot.pow 2).sub (hR_bot.pow 2))
        (Filter.eventually_of_mem (Iic_mem_atBot ξ) fun η hη ↦ hD_anti hη)
    nlinarith [(hpos ξ).1, (hpos ξ).2]
  obtain ⟨_, _, _, hgap⟩ :=
    tw_pos_pos_asymptotic_slope_gap hc hσ_inf hpos hR_deriv hT_deriv hR_bot hT_bot hR_top
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hgap (ε / 2) (half_pos hε)] with ξ hlow
  have hdiv_le : T_c ξ / R_c ξ ≤ 1 := (div_le_one (hpos ξ).1).mpr (hT_le_R ξ)
  have hdiv_ge : 1 - ε / 2 ≤ T_c ξ / R_c ξ := (le_div_iff₀ (hpos ξ).1).mpr hlow
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### Section 5.3.2: Case `+-` ($c < 0$, $\sigma_c > \sigma_\infty$, Proposition `prop:tw+-`) -/

/-- Existence and uniqueness of the `+-` integral curve $Y_{+-,0}$ through $(0, 0)$ solving
`205-tw-nv` on $(-\infty, 0]$ for $c < 0$ and $\sigma_\infty \in (0, 1)$
(Proposition `prop:tw+-`, item 1). -/
theorem existsUnique_integralCurve_pm {c σ_inf : ℝ} (hc : c < 0)
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    ∃ Y : ℝ → ℝ,
      Y 0 = 0 ∧ ContinuousOn Y (Iic 0) ∧ (∀ R < 0, 0 < Y R) ∧
      (∀ R ≤ 0, R ^ 2 ≤ Y R ∧ Y R ≤ (1 - 1 / (4 * c)) ^ 2 * R ^ 2) ∧
      (∀ R < 0, HasDerivAt Y (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (-Real.sqrt (Y R)))) R) ∧
      HasDerivWithinAt Y 0 (Iic 0) 0 ∧
      ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Iic 0) → (∀ R ≤ 0, 0 ≤ Z R) →
        (∀ R < 0, HasDerivAt Z
          (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (-Real.sqrt (Z R)))) R) →
        EqOn Z Y (Iic 0) := by
  have hc' : 0 < -c := neg_pos.mpr hc
  let B : ℝ := 1 / (4 * (-c))
  let φ : ℝ → ℝ := fun u ↦ sigmaBranchPos (-c) σ_inf u - σ_inf
  let ψ : ℝ → ℝ := fun u ↦ logisticFlux (sigmaBranchPos (-c) σ_inf u) / (-c)
  have hφ_eq : ∀ u ≥ 0, φ u = u * ψ u := fun u _ ↦ by
    have hflux := sigmaBranchPos_flux_eq hc' hσ_inf u
    dsimp only [φ, ψ]; rw [← mul_div_assoc]; exact (eq_div_iff hc'.ne').mpr (by linarith)
  have hψ_bound : ∀ u ≥ 0, 0 ≤ ψ u ∧ ψ u ≤ B := fun u _ ↦ by
    have hmem := sigmaBranchPos_mem_Ioo hc' hσ_inf u
    refine ⟨div_nonneg (logisticFlux_pos hmem.1 hmem.2).le hc'.le, ?_⟩
    dsimp only [ψ, B]; rw [show (1 : ℝ) / (4 * (-c)) = (1 / 4) / (-c) by ring]
    exact div_le_div_of_nonneg_right (logisticFlux_le_quarter _) hc'.le
  obtain ⟨y₀, hy0, hycont, hyb, hyd, hyd0, hyu⟩ := existsUnique_antidamped_integralCurve
    (by positivity : 0 < B) hφ_eq hψ_bound
    (fun u _ ↦ by dsimp only [φ]; linarith [(sigmaBranchPos_mem_Ioo hc' hσ_inf u).2, hσ_inf.1])
    (locallyLipschitzOn_fluxDiv_sigmaBranchPos hc' hσ_inf)
  have hB_eq : 1 + B = 1 - 1 / (4 * c) := by dsimp only [B]; field_simp [hc.ne']; ring
  have hspec := reflect_integralCurve_Ici_to_Iic (a := 1) (b := (1 - 1 / (4 * c)) ^ 2)
    (g := fun u ↦ σ_inf - sigmaBranchNeg c σ_inf (-u)) hy0 hycont
    (fun r hr ↦ lt_of_lt_of_le (sq_pos_of_pos hr) (hyb r hr.le).1)
    (fun r hr ↦ by rw [one_mul, ← hB_eq]; exact hyb r hr) hyd hyd0 hyu
    fun u _ ↦ by dsimp only [φ]; rw [sigmaBranchNeg_eq_sigmaBranchPos, neg_neg]; ring
  exact ⟨fun R ↦ y₀ (-R), hspec.1, hspec.2.1, hspec.2.2.1,
    fun R hR ↦ by simpa only [one_mul] using hspec.2.2.2.1 R hR,
    fun R hR ↦ by simpa only [add_sub_assoc] using hspec.2.2.2.2.1 R hR, hspec.2.2.2.2.2.1,
    fun Z h0 hc' hnn hd ↦ hspec.2.2.2.2.2.2 Z h0 hc' hnn fun R hR ↦ by
      simpa only [add_sub_assoc] using hd R hR⟩

/-- The canonical unique integral curve $Y_{+-,0}$ solving `205-tw-nv` on $(-\infty, 0]$ for
$c < 0$ and $\sigma_\infty \in (0, 1)$ (totalized to $0$ outside the parameter domain). -/
noncomputable def integralCurvePM (c σ_inf : ℝ) : ℝ → ℝ :=
  if h : c < 0 ∧ σ_inf ∈ Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_integralCurve_pm h.1 h.2)
  else fun _ ↦ 0

/-- Full characterization of `integralCurvePM` (initial value, continuity, strict positivity,
quadratic cone bounds, ODE `205-tw-nv`, zero left derivative at $0$, and uniqueness). -/
theorem integralCurvePM_spec {c σ_inf : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    integralCurvePM c σ_inf 0 = 0 ∧ ContinuousOn (integralCurvePM c σ_inf) (Iic 0) ∧
    (∀ R < 0, 0 < integralCurvePM c σ_inf R) ∧
    (∀ R ≤ 0, R ^ 2 ≤ integralCurvePM c σ_inf R ∧
      integralCurvePM c σ_inf R ≤ (1 - 1 / (4 * c)) ^ 2 * R ^ 2) ∧
    (∀ R < 0, HasDerivAt (integralCurvePM c σ_inf)
      (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (-Real.sqrt (integralCurvePM c σ_inf R)))) R) ∧
    HasDerivWithinAt (integralCurvePM c σ_inf) 0 (Iic 0) 0 ∧
    ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Iic 0) → (∀ R ≤ 0, 0 ≤ Z R) →
      (∀ R < 0, HasDerivAt Z
        (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (-Real.sqrt (Z R)))) R) →
      EqOn Z (integralCurvePM c σ_inf) (Iic 0) := by
  have heq : integralCurvePM c σ_inf = Classical.choose (existsUnique_integralCurve_pm hc hσ_inf) :=
    by simp only [integralCurvePM, hc, hσ_inf, and_self, ↓reduceDIte]
  exact heq ▸ Classical.choose_spec (existsUnique_integralCurve_pm hc hσ_inf)

/-- Value of `integralCurvePM` at $R = 0$: $Y_{+-,0}(0) = 0$. -/
theorem integralCurvePM_zero {c σ_inf : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    integralCurvePM c σ_inf 0 = 0 := (integralCurvePM_spec hc hσ_inf).1

/-- Strict positivity of `integralCurvePM` on $(-\infty, 0)$ (Proposition `prop:tw+-`, item 1). -/
theorem integralCurvePM_pos {c σ_inf : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) {R : ℝ}
    (hR : R < 0) : 0 < integralCurvePM c σ_inf R := (integralCurvePM_spec hc hσ_inf).2.2.1 R hR

/-- Quadratic cone bounds for `integralCurvePM` on $(-\infty, 0]$. -/
theorem integralCurvePM_bounds {c σ_inf : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) {R : ℝ}
    (hR : R ≤ 0) :
    R ^ 2 ≤ integralCurvePM c σ_inf R ∧
      integralCurvePM c σ_inf R ≤ (1 - 1 / (4 * c)) ^ 2 * R ^ 2 :=
  (integralCurvePM_spec hc hσ_inf).2.2.2.1 R hR

/-- ODE `205-tw-nv` satisfied by `integralCurvePM` on $(-\infty, 0)$. -/
theorem integralCurvePM_hasDerivAt {c σ_inf : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1)
    {R : ℝ} (hR : R < 0) :
    HasDerivAt (integralCurvePM c σ_inf)
      (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (-Real.sqrt (integralCurvePM c σ_inf R)))) R :=
  (integralCurvePM_spec hc hσ_inf).2.2.2.2.1 R hR

/-- Upper left-going smooth non-vacuum traveling wave (with sharp split two-sided exponential
bounds): for $c < 0$, $\sigma_\infty \in (0, 1)$, and $R_0 < 0$, there exists a global smooth
solution $(R_c, T_c)$ on the negative-speed density branch starting at
$(R_0, -\sqrt{Y_{+-,0}(R_0)})$ giving a continuous one-sided entropy traveling semi-wave
$(\sigma_c, S_c)$ with $\sigma_\infty < \sigma_c < 1$ and
$\lim_{\xi \to +\infty} \sigma_c(\xi) = 1$. -/
theorem prop_tw_pos_neg {c σ_inf R₀ : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hR₀ : R₀ < 0) :
    ∃ R_c T_c σ_c S_c : ℝ → ℝ,
      R_c 0 = R₀ ∧ T_c 0 = -Real.sqrt (integralCurvePM c σ_inf R₀) ∧
      (∀ ξ, R_c ξ < 0 ∧ T_c ξ < 0) ∧
      (∀ ξ, T_c ξ = -Real.sqrt (integralCurvePM c σ_inf (R_c ξ))) ∧
      (∀ ξ, HasDerivAt R_c (T_c ξ) ξ ∧ HasDerivAt T_c (R_c ξ + σ_inf - σ_c ξ) ξ ∧
        R_c ξ + σ_inf - σ_c ξ = R_c ξ - logisticFlux (σ_c ξ) / c * T_c ξ) ∧
      Tendsto R_c atBot (𝓝 0) ∧ Tendsto T_c atBot (𝓝 0) ∧
      Tendsto R_c atTop atBot ∧ Tendsto T_c atTop atBot ∧
      (∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
        (∀ ξ ≥ 0, -a₂ * Real.exp (lam₂ * ξ) < R_c ξ ∧ R_c ξ < -a₁ * Real.exp (lam₁ * ξ) ∧
          -a₂ * Real.exp (lam₂ * ξ) < T_c ξ ∧ T_c ξ < -a₁ * Real.exp (lam₁ * ξ)) ∧
        (∀ ξ ≤ 0, -a₂ * Real.exp (lam₁ * ξ) < R_c ξ ∧ R_c ξ < -a₁ * Real.exp (lam₂ * ξ) ∧
          -a₂ * Real.exp (lam₁ * ξ) < T_c ξ ∧ T_c ξ < -a₁ * Real.exp (lam₂ * ξ))) ∧
      (∀ ξ, σ_c ξ = sigmaBranchNeg c σ_inf (T_c ξ) ∧ S_c ξ = R_c ξ + σ_inf) ∧
      (∀ ξ, σ_inf < σ_c ξ ∧ σ_c ξ < 1) ∧ Continuous σ_c ∧ ContDiff ℝ 1 S_c ∧
      IsEntropyTravelingWave c ∅ σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
      IsOneSidedTravelingSemiWave c σ_inf ∅ σ_c S_c ∧ Tendsto σ_c atTop (𝓝 1) := by
  let M : ℝ := 1 - 1 / (4 * c)
  have h1M : (1 : ℝ) ≤ M := by
    dsimp only [M]; have : 1 / (4 * c) < 0 := div_neg_of_pos_of_neg one_pos (by linarith); linarith
  have hcone : ∀ r > 0, 1 * r ≤ Real.sqrt (integralCurvePM c σ_inf (-r)) ∧
      Real.sqrt (integralCurvePM c σ_inf (-r)) ≤ M * r := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := integralCurvePM_bounds hc hσ_inf (neg_lt_zero.mpr hr).le
    rw [neg_sq] at h1 h2
    have h2' : integralCurvePM c σ_inf (-r) ≤ (M * r) ^ 2 := by simpa only [M, mul_pow] using h2
    exact ⟨by simpa only [one_mul, Real.sqrt_sq hr.le] using Real.sqrt_le_sqrt h1,
      by simpa only [Real.sqrt_sq (mul_pos (zero_lt_one.trans_le h1M) hr).le] using
        Real.sqrt_le_sqrt h2'⟩
  have hy_deriv : ∀ r > 0, HasDerivAt (fun s ↦ integralCurvePM c σ_inf (-s))
      (2 * (r + (sigmaBranchNeg c σ_inf (-Real.sqrt (integralCurvePM c σ_inf (-r))) - σ_inf))) r :=
    fun r hr ↦ ((integralCurvePM_hasDerivAt hc hσ_inf (neg_lt_zero.mpr hr)).comp r
      (hasDerivAt_neg r)).congr_deriv (by ring)
  obtain ⟨r, u, hr0, hu0, hpos, hderiv, _, hexp_pos, hexp_neg,
      hr_bot, hu_bot, hr_top, hu_top⟩ :=
    exists_global_profile_of_integralCurve (g := fun v ↦ sigmaBranchNeg c σ_inf (-v) - σ_inf)
      zero_lt_one h1M (neg_pos.mpr hR₀) hcone hy_deriv
  let R_c : ℝ → ℝ := fun ξ ↦ -r ξ
  let T_c : ℝ → ℝ := fun ξ ↦ -u ξ
  let σ_c : ℝ → ℝ := fun ξ ↦ sigmaBranchNeg c σ_inf (T_c ξ)
  let S_c : ℝ → ℝ := fun ξ ↦ R_c ξ + σ_inf
  have hR_deriv : ∀ ξ, HasDerivAt R_c (T_c ξ) ξ := fun ξ ↦ (hderiv ξ).1.neg
  have hT_deriv : ∀ ξ, HasDerivAt T_c (R_c ξ + σ_inf - σ_c ξ) ξ := fun ξ ↦
    ((hderiv ξ).2.neg).congr_deriv (by dsimp only [R_c, T_c, σ_c]; ring)
  have hR_bot : Tendsto R_c atBot (𝓝 0) := by simpa only [R_c, neg_zero] using hr_bot.neg
  have hT_bot : Tendsto T_c atBot (𝓝 0) := by simpa only [T_c, neg_zero] using hu_bot.neg
  have hflux_eq : ∀ ξ, -c * σ_c ξ + logisticFlux (σ_c ξ) * T_c ξ = -c * σ_inf :=
    fun ξ ↦ sigmaBranchNeg_flux_eq hc hσ_inf (T_c ξ)
  have hσ_bot : Tendsto σ_c atBot (𝓝 σ_inf) := by
    simpa only [Function.comp_def, sigmaBranchNeg_zero hc] using
      ((continuous_sigmaBranchNeg hc hσ_inf).tendsto 0).comp hT_bot
  obtain ⟨hσ_cont, hS_C1, htw, hff, hsemi⟩ := isSemiWave_of_ode hσ_inf (fun _ ↦ rfl)
    hR_deriv hT_deriv (fun ξ ↦ sigmaBranchNeg_mem_Ioo hc hσ_inf (T_c ξ))
    (fun ξ ↦ ((hasDerivAt_sigmaBranchNeg hc hσ_inf (T_c ξ)).comp ξ (hT_deriv ξ)).differentiableAt)
    hflux_eq hR_bot hT_bot hσ_bot
  refine ⟨R_c, T_c, σ_c, S_c, by simp [R_c, hr0], by simp [T_c, hu0],
    fun ξ ↦ ⟨neg_lt_zero.mpr (hpos ξ).1, neg_lt_zero.mpr (hpos ξ).2.1⟩,
    fun ξ ↦ by simp only [R_c, T_c, (hpos ξ).2.2.1],
    fun ξ ↦ ⟨hR_deriv ξ, hT_deriv ξ, ?_⟩,
    hR_bot, hT_bot, tendsto_neg_atTop_atBot.comp hr_top, tendsto_neg_atTop_atBot.comp hu_top,
    neg_strict_exp_bounds (strict_exp_bounds_of_le zero_lt_one h1M (neg_pos.mpr hR₀)
      hexp_pos hexp_neg),
    fun _ ↦ ⟨rfl, rfl⟩,
    fun ξ ↦ ⟨sigmaBranchNeg_gt_of_neg hc hσ_inf (neg_lt_zero.mpr (hpos ξ).2.1),
      (sigmaBranchNeg_mem_Ioo hc hσ_inf (T_c ξ)).2⟩,
    hσ_cont, hS_C1, htw, hff, hsemi,
    (tendsto_sigmaBranchNeg_atBot hc hσ_inf).comp (tendsto_neg_atTop_atBot.comp hu_top)⟩
  have hf := hflux_eq ξ; field_simp [hc.ne]; linarith

/-! ### Section 5.3.3: Case `-+` ($c > 0$, $\sigma_c < \sigma_\infty$, Proposition `prop:tw-+`) -/

/-- The canonical unique integral curve $Y_{-+,0}$ solving `305-tw-nv` on $(-\infty, 0]$ for
$c > 0$ and $\sigma_\infty \in (0, 1)$, obtained by saturation symmetry from `integralCurvePP`. -/
noncomputable def integralCurveMP (c σ_inf : ℝ) : ℝ → ℝ :=
  fun R ↦ integralCurvePP c (1 - σ_inf) (-R)

/-- Definitional expansion of `integralCurveMP`. -/
theorem integralCurveMP_def (c σ_inf R : ℝ) :
    integralCurveMP c σ_inf R = integralCurvePP c (1 - σ_inf) (-R) := rfl

/-- Full characterization of `integralCurveMP` (initial value, continuity, strict positivity,
quadratic cone bounds, ODE `305-tw-nv`, zero left derivative at $0$, and uniqueness). -/
theorem integralCurveMP_spec {c σ_inf : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    integralCurveMP c σ_inf 0 = 0 ∧ ContinuousOn (integralCurveMP c σ_inf) (Iic 0) ∧
    (∀ R < 0, 0 < integralCurveMP c σ_inf R) ∧
    (∀ R ≤ 0, dampedLowerSlope (1 / (4 * c)) ^ 2 * R ^ 2 ≤ integralCurveMP c σ_inf R ∧
      integralCurveMP c σ_inf R ≤ R ^ 2) ∧
    (∀ R < 0, HasDerivAt (integralCurveMP c σ_inf)
      (2 * (R + σ_inf - sigmaBranchPos c σ_inf (-Real.sqrt (integralCurveMP c σ_inf R)))) R) ∧
    HasDerivWithinAt (integralCurveMP c σ_inf) 0 (Iic 0) 0 ∧
    ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Iic 0) → (∀ R ≤ 0, 0 ≤ Z R) →
      (∀ R < 0, HasDerivAt Z
        (2 * (R + σ_inf - sigmaBranchPos c σ_inf (-Real.sqrt (Z R)))) R) →
      EqOn Z (integralCurveMP c σ_inf) (Iic 0) := by
  have hσ' : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hσ_inf.2, by linarith [hσ_inf.1]⟩
  obtain ⟨h0, hcont, hpos, hb, hd, hd0, hu⟩ := integralCurvePP_spec hc hσ'
  have hspec := reflect_integralCurve_Ici_to_Iic (a := dampedLowerSlope (1 / (4 * c)) ^ 2) (b := 1)
    (f := fun u ↦ (1 - σ_inf) - sigmaBranchPos c (1 - σ_inf) u)
    (g := fun u ↦ σ_inf - sigmaBranchPos c σ_inf (-u)) h0 hcont hpos
    (fun R hR ↦ by simpa only [one_mul] using hb R hR)
    (fun R hR ↦ by simpa only [add_sub_assoc] using hd R hR) hd0
    (fun Z hZ0 hZc hZnn hZd ↦ hu Z hZ0 hZc hZnn fun R hR ↦ by
      simpa only [add_sub_assoc] using hZd R hR)
    fun u _ ↦ by have h := sigmaBranchPos_symm hc hσ_inf (-u); rw [neg_neg] at h; linarith
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1,
    fun R hR ↦ by simpa only [integralCurveMP, one_mul] using hspec.2.2.2.1 R hR,
    fun R hR ↦ ?_, hspec.2.2.2.2.2.1,
    fun Z hZ0 hZc hZnn hZd ↦ hspec.2.2.2.2.2.2 Z hZ0 hZc hZnn fun R hR ↦ by
      simpa only [add_sub_assoc] using hZd R hR⟩
  change HasDerivAt (fun s ↦ integralCurvePP c (1 - σ_inf) (-s)) _ R
  simpa only [integralCurveMP, add_sub_assoc] using hspec.2.2.2.2.1 R hR

/-- Value of `integralCurveMP` at $R = 0$: $Y_{-+,0}(0) = 0$. -/
theorem integralCurveMP_zero {c σ_inf : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    integralCurveMP c σ_inf 0 = 0 := (integralCurveMP_spec hc hσ_inf).1

/-- Strict positivity of `integralCurveMP` on $(-\infty, 0)$ (Proposition `prop:tw-+`, item 1). -/
theorem integralCurveMP_pos {c σ_inf : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) {R : ℝ}
    (hR : R < 0) : 0 < integralCurveMP c σ_inf R := (integralCurveMP_spec hc hσ_inf).2.2.1 R hR

/-- Existence and uniqueness of the `-+` integral curve $Y_{-+,0}$ through $(0, 0)$ solving
`305-tw-nv` on $(-\infty, 0]$ for $c > 0$ and $\sigma_\infty \in (0, 1)$
(Proposition `prop:tw-+`, item 1). -/
theorem existsUnique_integralCurve_mp {c σ_inf : ℝ} (hc : 0 < c)
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    ∃ Y : ℝ → ℝ,
      Y 0 = 0 ∧ ContinuousOn Y (Iic 0) ∧ (∀ R < 0, 0 < Y R) ∧
      (∀ R ≤ 0, dampedLowerSlope (1 / (4 * c)) ^ 2 * R ^ 2 ≤ Y R ∧ Y R ≤ R ^ 2) ∧
      (∀ R < 0, HasDerivAt Y (2 * (R + σ_inf - sigmaBranchPos c σ_inf (-Real.sqrt (Y R)))) R) ∧
      HasDerivWithinAt Y 0 (Iic 0) 0 ∧
      ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Iic 0) → (∀ R ≤ 0, 0 ≤ Z R) →
        (∀ R < 0, HasDerivAt Z
          (2 * (R + σ_inf - sigmaBranchPos c σ_inf (-Real.sqrt (Z R)))) R) →
        EqOn Z Y (Iic 0) :=
  ⟨integralCurveMP c σ_inf, integralCurveMP_spec hc hσ_inf⟩

/-- Lower right-going smooth non-vacuum traveling wave (using the positive-speed density branch and
sharp split two-sided exponential bounds): for $c > 0$, $\sigma_\infty \in (0, 1)$, and $R_0 < 0$,
there exists a global smooth solution $(R_c, T_c)$ starting at $(R_0, -\sqrt{Y_{-+,0}(R_0)})$
giving a continuous one-sided entropy traveling semi-wave $(\sigma_c, S_c)$ with
$0 < \sigma_c < \sigma_\infty$ and $\lim_{\xi \to +\infty} \sigma_c(\xi) = 0$. -/
theorem prop_tw_neg_pos {c σ_inf R₀ : ℝ} (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hR₀ : R₀ < 0) :
    ∃ R_c T_c σ_c S_c : ℝ → ℝ,
      R_c 0 = R₀ ∧ T_c 0 = -Real.sqrt (integralCurveMP c σ_inf R₀) ∧
      (∀ ξ, R_c ξ < 0 ∧ T_c ξ < 0) ∧
      (∀ ξ, T_c ξ = -Real.sqrt (integralCurveMP c σ_inf (R_c ξ))) ∧
      (∀ ξ, HasDerivAt R_c (T_c ξ) ξ ∧ HasDerivAt T_c (R_c ξ + σ_inf - σ_c ξ) ξ ∧
        R_c ξ + σ_inf - σ_c ξ = R_c ξ - logisticFlux (σ_c ξ) / c * T_c ξ) ∧
      Tendsto R_c atBot (𝓝 0) ∧ Tendsto T_c atBot (𝓝 0) ∧
      Tendsto R_c atTop atBot ∧ Tendsto T_c atTop atBot ∧
      (∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
        (∀ ξ ≥ 0, -a₂ * Real.exp (lam₂ * ξ) < R_c ξ ∧ R_c ξ < -a₁ * Real.exp (lam₁ * ξ) ∧
          -a₂ * Real.exp (lam₂ * ξ) < T_c ξ ∧ T_c ξ < -a₁ * Real.exp (lam₁ * ξ)) ∧
        (∀ ξ ≤ 0, -a₂ * Real.exp (lam₁ * ξ) < R_c ξ ∧ R_c ξ < -a₁ * Real.exp (lam₂ * ξ) ∧
          -a₂ * Real.exp (lam₁ * ξ) < T_c ξ ∧ T_c ξ < -a₁ * Real.exp (lam₂ * ξ))) ∧
      (∀ ξ, σ_c ξ = sigmaBranchPos c σ_inf (T_c ξ) ∧ S_c ξ = R_c ξ + σ_inf) ∧
      (∀ ξ, 0 < σ_c ξ ∧ σ_c ξ < σ_inf) ∧ Continuous σ_c ∧ ContDiff ℝ 1 S_c ∧
      IsEntropyTravelingWave c ∅ σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
      IsOneSidedTravelingSemiWave c σ_inf ∅ σ_c S_c ∧ Tendsto σ_c atTop (𝓝 0) := by
  have hσ' : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hσ_inf.2, by linarith [hσ_inf.1]⟩
  obtain ⟨R₁, T₁, σ₁, S₁, hR10, hT10, hpos1, hcurve1, hderiv1, hR1_bot, hT1_bot,
      hR1_top, hT1_top, hexp1, hform1, hrange1, hσ1_cont, hS1_C1, htw1, hff1, _, hσ1_top⟩ :=
    prop_tw_pos_pos hc hσ' (neg_pos.mpr hR₀)
  let R_c : ℝ → ℝ := fun ξ ↦ -R₁ ξ
  let T_c : ℝ → ℝ := fun ξ ↦ -T₁ ξ
  let σ_c : ℝ → ℝ := (complementProfile σ₁ S₁).1
  let S_c : ℝ → ℝ := (complementProfile σ₁ S₁).2
  have htw : IsEntropyTravelingWave c ∅ σ_c S_c := htw1.complement
  have hff : IsLeftFarField σ_inf σ_c S_c := by
    simpa only [sub_sub_cancel] using hff1.complement hS1_C1
  refine ⟨R_c, T_c, σ_c, S_c, by simp [R_c, hR10], by simp [T_c, hT10, integralCurveMP],
    fun ξ ↦ ⟨neg_lt_zero.mpr (hpos1 ξ).1, neg_lt_zero.mpr (hpos1 ξ).2⟩,
    fun ξ ↦ by simp only [R_c, T_c, integralCurveMP, neg_neg, hcurve1 ξ],
    fun ξ ↦ ⟨(hderiv1 ξ).1.neg,
      (hderiv1 ξ).2.1.neg.congr_deriv (by simp only [R_c, σ_c, complementProfile_fst]; ring), ?_⟩,
    by simpa only [R_c, neg_zero] using hR1_bot.neg,
    by simpa only [T_c, neg_zero] using hT1_bot.neg,
    tendsto_neg_atTop_atBot.comp hR1_top, tendsto_neg_atTop_atBot.comp hT1_top,
    neg_strict_exp_bounds hexp1,
    fun ξ ↦ ⟨?_, by simp only [S_c, R_c, complementProfile_snd, (hform1 ξ).2]; ring⟩,
    fun ξ ↦ ⟨by simp only [σ_c, complementProfile_fst]; linarith [(hrange1 ξ).2],
      by simp only [σ_c, complementProfile_fst]; linarith [(hrange1 ξ).1]⟩,
    continuous_const.sub hσ1_cont, contDiff_const.sub hS1_C1, htw, hff,
    isOneSidedTravelingSemiWave_iff.mpr ⟨⟨hσ_inf.1.le, hσ_inf.2.le⟩, htw, Or.inl hff⟩, ?_⟩
  · have h1 := (hderiv1 ξ).2.2
    simp only [R_c, T_c, σ_c, complementProfile_fst, logisticFlux_symm]; linarith
  · simp only [σ_c, T_c, complementProfile_fst, (hform1 ξ).1]
    have hsym := sigmaBranchPos_symm hc hσ_inf (-T₁ ξ); rwa [neg_neg] at hsym
  · have hlim : Tendsto (fun ξ ↦ 1 - σ₁ ξ) atTop (𝓝 (1 - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hσ1_top
    rw [sub_self] at hlim
    exact hlim.congr fun ξ ↦ (complementProfile_fst σ₁ S₁ ξ).symm

/-! ### Section 5.3.4: Case `--` ($c < 0$, $\sigma_c < \sigma_\infty$, Proposition `prop:tw--`) -/

/-- The canonical unique integral curve $Y_{--,0}$ solving `405-tw-nv` on $[0, \infty)$ for
$c < 0$ and $\sigma_\infty \in (0, 1)$, obtained by saturation symmetry from `integralCurvePM`. -/
noncomputable def integralCurveMM (c σ_inf : ℝ) : ℝ → ℝ :=
  fun R ↦ integralCurvePM c (1 - σ_inf) (-R)

/-- Definitional expansion of `integralCurveMM`. -/
theorem integralCurveMM_def (c σ_inf R : ℝ) :
    integralCurveMM c σ_inf R = integralCurvePM c (1 - σ_inf) (-R) := rfl

/-- Full characterization of `integralCurveMM` (initial value, continuity, strict positivity,
quadratic cone bounds, ODE `405-tw-nv`, zero right derivative at $0$, and uniqueness). -/
theorem integralCurveMM_spec {c σ_inf : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    integralCurveMM c σ_inf 0 = 0 ∧ ContinuousOn (integralCurveMM c σ_inf) (Ici 0) ∧
    (∀ R > 0, 0 < integralCurveMM c σ_inf R) ∧
    (∀ R ≥ 0, R ^ 2 ≤ integralCurveMM c σ_inf R ∧
      integralCurveMM c σ_inf R ≤ (1 - 1 / (4 * c)) ^ 2 * R ^ 2) ∧
    (∀ R > 0, HasDerivAt (integralCurveMM c σ_inf)
      (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (Real.sqrt (integralCurveMM c σ_inf R)))) R) ∧
    HasDerivWithinAt (integralCurveMM c σ_inf) 0 (Ici 0) 0 ∧
    ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Ici 0) → (∀ R ≥ 0, 0 ≤ Z R) →
      (∀ R > 0, HasDerivAt Z
        (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (Real.sqrt (Z R)))) R) →
      EqOn Z (integralCurveMM c σ_inf) (Ici 0) := by
  have hσ' : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hσ_inf.2, by linarith [hσ_inf.1]⟩
  obtain ⟨h0, hcont, hpos, hb, hd, hd0, hu⟩ := integralCurvePM_spec hc hσ'
  have hspec := reflect_integralCurve_Iic_to_Ici (a := 1) (b := (1 - 1 / (4 * c)) ^ 2)
    (f := fun u ↦ (1 - σ_inf) - sigmaBranchNeg c (1 - σ_inf) (-u))
    (g := fun u ↦ σ_inf - sigmaBranchNeg c σ_inf u) h0 hcont hpos
    (fun R hR ↦ by simpa only [one_mul] using hb R hR)
    (fun R hR ↦ by simpa only [add_sub_assoc] using hd R hR) hd0
    (fun Z hZ0 hZc hZnn hZd ↦ hu Z hZ0 hZc hZnn fun R hR ↦ by
      simpa only [add_sub_assoc] using hZd R hR)
    fun u _ ↦ by linarith [sigmaBranchNeg_symm hc hσ_inf u]
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1,
    fun R hR ↦ by simpa only [integralCurveMM, one_mul] using hspec.2.2.2.1 R hR,
    fun R hR ↦ ?_, hspec.2.2.2.2.2.1,
    fun Z hZ0 hZc hZnn hZd ↦ hspec.2.2.2.2.2.2 Z hZ0 hZc hZnn fun R hR ↦ by
      simpa only [add_sub_assoc] using hZd R hR⟩
  change HasDerivAt (fun s ↦ integralCurvePM c (1 - σ_inf) (-s)) _ R
  simpa only [integralCurveMM, add_sub_assoc] using hspec.2.2.2.2.1 R hR

/-- Value of `integralCurveMM` at $R = 0$: $Y_{--,0}(0) = 0$. -/
theorem integralCurveMM_zero {c σ_inf : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    integralCurveMM c σ_inf 0 = 0 := (integralCurveMM_spec hc hσ_inf).1

/-- Strict positivity of `integralCurveMM` on $(0, \infty)$ (Proposition `prop:tw--`, item 1). -/
theorem integralCurveMM_pos {c σ_inf : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) {R : ℝ}
    (hR : 0 < R) : 0 < integralCurveMM c σ_inf R := (integralCurveMM_spec hc hσ_inf).2.2.1 R hR

/-- Existence and uniqueness of the `--` integral curve $Y_{--,0}$ through $(0, 0)$ solving
`405-tw-nv` on $[0, \infty)$ for $c < 0$ and $\sigma_\infty \in (0, 1)$
(Proposition `prop:tw--`, item 1). -/
theorem existsUnique_integralCurve_mm {c σ_inf : ℝ} (hc : c < 0)
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    ∃ Y : ℝ → ℝ,
      Y 0 = 0 ∧ ContinuousOn Y (Ici 0) ∧ (∀ R > 0, 0 < Y R) ∧
      (∀ R ≥ 0, R ^ 2 ≤ Y R ∧ Y R ≤ (1 - 1 / (4 * c)) ^ 2 * R ^ 2) ∧
      (∀ R > 0, HasDerivAt Y (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (Real.sqrt (Y R)))) R) ∧
      HasDerivWithinAt Y 0 (Ici 0) 0 ∧
      ∀ Z : ℝ → ℝ, Z 0 = 0 → ContinuousOn Z (Ici 0) → (∀ R ≥ 0, 0 ≤ Z R) →
        (∀ R > 0, HasDerivAt Z (2 * (R + σ_inf - sigmaBranchNeg c σ_inf (Real.sqrt (Z R)))) R) →
        EqOn Z Y (Ici 0) :=
  ⟨integralCurveMM c σ_inf, integralCurveMM_spec hc hσ_inf⟩

/-- Lower left-going smooth non-vacuum traveling wave (with sharp split two-sided exponential
bounds): for $c < 0$, $\sigma_\infty \in (0, 1)$, and $R_0 > 0$, there exists a global smooth
solution $(R_c, T_c)$ on the negative-speed density branch starting at
$(R_0, \sqrt{Y_{--,0}(R_0)})$ giving a continuous one-sided entropy traveling semi-wave
$(\sigma_c, S_c)$ with $0 < \sigma_c < \sigma_\infty$ and
$\lim_{\xi \to +\infty} \sigma_c(\xi) = 0$. -/
theorem prop_tw_neg_neg {c σ_inf R₀ : ℝ} (hc : c < 0) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hR₀ : 0 < R₀) :
    ∃ R_c T_c σ_c S_c : ℝ → ℝ,
      R_c 0 = R₀ ∧ T_c 0 = Real.sqrt (integralCurveMM c σ_inf R₀) ∧
      (∀ ξ, 0 < R_c ξ ∧ 0 < T_c ξ) ∧
      (∀ ξ, T_c ξ = Real.sqrt (integralCurveMM c σ_inf (R_c ξ))) ∧
      (∀ ξ, HasDerivAt R_c (T_c ξ) ξ ∧ HasDerivAt T_c (R_c ξ + σ_inf - σ_c ξ) ξ ∧
        R_c ξ + σ_inf - σ_c ξ = R_c ξ - logisticFlux (σ_c ξ) / c * T_c ξ) ∧
      Tendsto R_c atBot (𝓝 0) ∧ Tendsto T_c atBot (𝓝 0) ∧
      Tendsto R_c atTop atTop ∧ Tendsto T_c atTop atTop ∧
      (∃ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < lam₁ ∧ lam₁ ≤ lam₂ ∧
        (∀ ξ ≥ 0, a₁ * Real.exp (lam₁ * ξ) < R_c ξ ∧ R_c ξ < a₂ * Real.exp (lam₂ * ξ) ∧
          a₁ * Real.exp (lam₁ * ξ) < T_c ξ ∧ T_c ξ < a₂ * Real.exp (lam₂ * ξ)) ∧
        (∀ ξ ≤ 0, a₁ * Real.exp (lam₂ * ξ) < R_c ξ ∧ R_c ξ < a₂ * Real.exp (lam₁ * ξ) ∧
          a₁ * Real.exp (lam₂ * ξ) < T_c ξ ∧ T_c ξ < a₂ * Real.exp (lam₁ * ξ))) ∧
      (∀ ξ, σ_c ξ = sigmaBranchNeg c σ_inf (T_c ξ) ∧ S_c ξ = R_c ξ + σ_inf) ∧
      (∀ ξ, 0 < σ_c ξ ∧ σ_c ξ < σ_inf) ∧ Continuous σ_c ∧ ContDiff ℝ 1 S_c ∧
      IsEntropyTravelingWave c ∅ σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
      IsOneSidedTravelingSemiWave c σ_inf ∅ σ_c S_c ∧ Tendsto σ_c atTop (𝓝 0) := by
  have hσ' : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hσ_inf.2, by linarith [hσ_inf.1]⟩
  obtain ⟨R₁, T₁, σ₁, S₁, hR10, hT10, hpos1, hcurve1, hderiv1, hR1_bot, hT1_bot,
      hR1_top, hT1_top, hexp1, hform1, hrange1, hσ1_cont, hS1_C1, htw1, hff1, _, hσ1_top⟩ :=
    prop_tw_pos_neg hc hσ' (neg_lt_zero.mpr hR₀)
  let R_c : ℝ → ℝ := fun ξ ↦ -R₁ ξ
  let T_c : ℝ → ℝ := fun ξ ↦ -T₁ ξ
  let σ_c : ℝ → ℝ := (complementProfile σ₁ S₁).1
  let S_c : ℝ → ℝ := (complementProfile σ₁ S₁).2
  have htw : IsEntropyTravelingWave c ∅ σ_c S_c := htw1.complement
  have hff : IsLeftFarField σ_inf σ_c S_c := by
    simpa only [sub_sub_cancel] using hff1.complement hS1_C1
  refine ⟨R_c, T_c, σ_c, S_c, by simp [R_c, hR10], by simp [T_c, hT10, integralCurveMM],
    fun ξ ↦ ⟨neg_pos.mpr (hpos1 ξ).1, neg_pos.mpr (hpos1 ξ).2⟩,
    fun ξ ↦ by simp only [R_c, T_c, integralCurveMM, neg_neg, hcurve1 ξ],
    fun ξ ↦ ⟨(hderiv1 ξ).1.neg,
      (hderiv1 ξ).2.1.neg.congr_deriv (by simp only [R_c, σ_c, complementProfile_fst]; ring), ?_⟩,
    by simpa only [R_c, neg_zero] using hR1_bot.neg,
    by simpa only [T_c, neg_zero] using hT1_bot.neg,
    tendsto_neg_atBot_atTop.comp hR1_top, tendsto_neg_atBot_atTop.comp hT1_top,
    pos_strict_exp_bounds_of_neg hexp1,
    fun ξ ↦ ⟨?_, by simp only [S_c, R_c, complementProfile_snd, (hform1 ξ).2]; ring⟩,
    fun ξ ↦ ⟨by simp only [σ_c, complementProfile_fst]; linarith [(hrange1 ξ).2],
      by simp only [σ_c, complementProfile_fst]; linarith [(hrange1 ξ).1]⟩,
    continuous_const.sub hσ1_cont, contDiff_const.sub hS1_C1, htw, hff,
    isOneSidedTravelingSemiWave_iff.mpr ⟨⟨hσ_inf.1.le, hσ_inf.2.le⟩, htw, Or.inl hff⟩, ?_⟩
  · have h1 := (hderiv1 ξ).2.2
    simp only [R_c, T_c, σ_c, complementProfile_fst, logisticFlux_symm]; linarith
  · simp only [σ_c, T_c, complementProfile_fst, (hform1 ξ).1]
    have hsym := sigmaBranchNeg_symm hc hσ_inf (-T₁ ξ); rwa [neg_neg] at hsym
  · have hlim : Tendsto (fun ξ ↦ 1 - σ₁ ξ) atTop (𝓝 (1 - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hσ1_top
    rw [sub_self] at hlim
    exact hlim.congr fun ξ ↦ (complementProfile_fst σ₁ S₁ ξ).symm

end Papers.arxiv_2608_12226
