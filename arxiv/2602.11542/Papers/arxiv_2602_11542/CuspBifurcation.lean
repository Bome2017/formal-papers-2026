module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmine Noory, "Cusp Bifurcation in
   Conceptual Thermohaline Circulation Model", arXiv:2602.11542 (v2),
   https://arxiv.org/abs/2602.11542. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Bifurcation.Cusp
public import Papers.arxiv_2602_11542.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Temperature-Induced Hysteresis, Cusp Singularity, and Cessi Ocean Benchmark

This module formalizes the temperature-induced saddle-node hysteresis analysis, the
codimension-two cusp singularity theorem, and the quantitative Cessi (1994) ocean benchmark for
Jasmine Noory, *Cusp Bifurcation in Conceptual Thermohaline Circulation Model*
(`arXiv:2602.11542v2`).

## Main declarations

- **Fixed-salinity critical condition**:
  `Papers.arxiv_2602_11542.deriv_salinityField_neg_of_sq_lt_inv`,
  `Papers.arxiv_2602_11542.deriv_salinityField_eq_zero_iff_theta`,
  `Papers.arxiv_2602_11542.equilibriumFlux_lt_of_fixed_salinity`,
  `Papers.arxiv_2602_11542.equilibriumFlux_ne_of_fixed_salinity`,
  `Papers.arxiv_2602_11542.critical_theta_equilibrium_flux_lt`.
- **Temperature-induced saddle-node hysteresis**:
  `Papers.arxiv_2602_11542.salinityDiscriminant_neg_of_abs_lt_cuspFlux`,
  `Papers.arxiv_2602_11542.salinityDiscriminant_neg_of_nonneg_le_cuspFlux`,
  `Papers.arxiv_2602_11542.temperatureHysteresis_monostable`,
  `Papers.arxiv_2602_11542.temperatureHysteresis_bistable`,
  `Papers.arxiv_2602_11542.temperatureHysteresis_subcusp_monostable`,
  `Papers.arxiv_2602_11542.temperaturesaddle_subcusp_witness`,
  `Papers.arxiv_2602_11542.temperatureHysteresis_saddleNode_supercritical`,
  `Papers.arxiv_2602_11542.temperatureHysteresis_saddleNode_subcritical`,
  `Papers.arxiv_2602_11542.existsUnique_temperature_hysteresis_thresholds`,
  `Papers.arxiv_2602_11542.temperature_saddleNode_iff_gt_cuspFlux`,
  `Papers.arxiv_2602_11542.temperaturesaddle_degenerate_iff_ge_cuspFlux`,
  `Papers.arxiv_2602_11542.exists_pos_flux_temperature_hysteresis`.
- **Codimension-two cusp theorem**:
  `Papers.arxiv_2602_11542.salinityField_cusp_jets_eq_zero_iff`,
  `Papers.arxiv_2602_11542.isCuspSingularityAt_salinityField_cusp`,
  `Papers.arxiv_2602_11542.isCuspSingularityAt_depressedSalinityField_cusp`,
  `Papers.arxiv_2602_11542.isCuspSingularityAt_salinityField_neg_cusp`,
  `Papers.arxiv_2602_11542.existsUnique_pos_cusp_parameter`,
  `Papers.arxiv_2602_11542.cusp_parameter_set_eq_pair`,
  `Papers.arxiv_2602_11542.exists_cusp_fold_curve_salinityField`,
  `Papers.arxiv_2602_11542.cusp_point_boundary_separation`,
  `Papers.arxiv_2602_11542.foldFlux_width_strictMonoOn`.
- **Cessi (1994) quantitative ocean benchmark**:
  `Papers.arxiv_2602_11542.cessiBeta`, `Papers.arxiv_2602_11542.cessiLambda`,
  `Papers.arxiv_2602_11542.cessi_ocean_benchmark`.

## Source correspondence

- Fixed-salinity critical condition: `\label{eqn:critical_condition}` (`ex_supplement.tex`).
- Temperature-induced saddle-node hysteresis: `\label{thm: temperaturesaddle}` (`ex_article.tex`,
  `ex_supplement.tex`).
- Codimension-two cusp theorem: `\label{thm: cusp theorem}`, `\label{eqn:cusp_constraint}`
  (`ex_article.tex`, `ex_supplement.tex`).
- Cessi ocean slices: `ex_article.tex` (`P = 4.89`, `18.6 < θ < 22.8`, `θ = 17, 20`,
  `P = 4.98, 5.89`).

## Formalization notes

- In `\label{thm: temperaturesaddle}` (`ex_article.tex` and `ex_supplement.tex`), the statement
  claims unconditionally that varying $\theta$ induces saddle-node bifurcations and hysteresis.
  Whenever $|P| < P_{\mathrm{cusp}}$ (and for $0 \le P \le P_{\mathrm{cusp}}$ away from
  $(\theta_{\mathrm{cusp}}, P_{\mathrm{cusp}})$), `salinityDiscriminant` is strictly negative for
  all $\theta \in \mathbb{R}$, yielding a unique linearly stable equilibrium and no degenerate
  equilibrium (`Papers.arxiv_2602_11542.salinityDiscriminant_neg_of_abs_lt_cuspFlux`,
  `Papers.arxiv_2602_11542.temperaturesaddle_subcusp_witness`). For $P > 0$, nondegenerate
  saddle-node bifurcations occur iff $P > P_{\mathrm{cusp}}$
  (`Papers.arxiv_2602_11542.temperature_saddleNode_iff_gt_cuspFlux`), while
  $P = P_{\mathrm{cusp}}$ admits only the cubic-degenerate cusp point
  (`Papers.arxiv_2602_11542.temperaturesaddle_degenerate_iff_ge_cuspFlux`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_11542

/-! ### Section 1: Fixed-salinity critical condition and quadratic roots -/

private lemma critical_theta_deriv_sq_eq {β : ℝ} (hβ : β ≠ 0) (lam θ P S : ℝ) :
    deriv (salinityField β lam θ P) S = β * (((lam * S) ^ 2 - β⁻¹) - (θ - 2 * lam * S) ^ 2) := by
  rw [deriv_salinityField]; field_simp; ring

/-- When $(\lambda S)^2 < \beta^{-1}$ and $\beta > 0$, `salinityField` has strictly negative state
derivative at $S$ for every $\theta$ and $P$. -/
theorem deriv_salinityField_neg_of_sq_lt_inv {β lam θ P S : ℝ} (hβ : 0 < β)
    (hlt : (lam * S) ^ 2 < β⁻¹) : deriv (salinityField β lam θ P) S < 0 := by
  rw [critical_theta_deriv_sq_eq hβ.ne']
  exact mul_neg_of_pos_of_neg hβ (by linarith [sub_neg.mpr hlt, sq_nonneg (θ - 2 * lam * S)])

/-- For $\beta > 0$ and $(\lambda S)^2 \ge \beta^{-1}$, linear stability of `salinityField` at $S$
degenerates iff $\theta = 2 \lambda S \mp \sqrt{(\lambda S)^2 - \beta^{-1}}$. -/
theorem deriv_salinityField_eq_zero_iff_theta {β lam θ P S : ℝ} (hβ : 0 < β)
    (hle : β⁻¹ ≤ (lam * S) ^ 2) :
    deriv (salinityField β lam θ P) S = 0 ↔
      θ = 2 * lam * S - Real.sqrt ((lam * S) ^ 2 - β⁻¹) ∨
        θ = 2 * lam * S + Real.sqrt ((lam * S) ^ 2 - β⁻¹) := by
  set d : ℝ := Real.sqrt ((lam * S) ^ 2 - β⁻¹)
  have hd_sq : d ^ 2 = (lam * S) ^ 2 - β⁻¹ := Real.sq_sqrt (sub_nonneg.mpr hle)
  have hfac : deriv (salinityField β lam θ P) S =
      β * (d - (θ - 2 * lam * S)) * (d + (θ - 2 * lam * S)) := by
    rw [critical_theta_deriv_sq_eq hβ.ne', ← hd_sq]; ring
  rw [hfac, mul_eq_zero, mul_eq_zero, or_iff_right hβ.ne']
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩

/-- For $\beta > 0$, $\lambda > 0$, $S \neq 0$, and $(\lambda S)^2 > \beta^{-1}$, the two critical
temperatures $\theta_\mp = 2 \lambda S \mp \sqrt{(\lambda S)^2 - \beta^{-1}}$ require strictly
ordered equilibrium freshwater fluxes. -/
theorem equilibriumFlux_lt_of_fixed_salinity {β lam S : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hS : S ≠ 0) (hlt : β⁻¹ < (lam * S) ^ 2) :
    let θ_minus := 2 * lam * S - Real.sqrt ((lam * S) ^ 2 - β⁻¹)
    let θ_plus := 2 * lam * S + Real.sqrt ((lam * S) ^ 2 - β⁻¹)
    S * (1 + β * (θ_minus - lam * S) ^ 2) < S * (1 + β * (θ_plus - lam * S) ^ 2) := by
  intro θ_minus θ_plus
  set d : ℝ := Real.sqrt ((lam * S) ^ 2 - β⁻¹)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hdiff : S * (1 + β * (θ_plus - lam * S) ^ 2) - S * (1 + β * (θ_minus - lam * S) ^ 2) =
      4 * β * lam * S ^ 2 * d := by dsimp only [θ_minus, θ_plus]; ring
  have hpos : 0 < 4 * β * lam * S ^ 2 * d := by positivity
  linarith

/-- For $\beta > 0$, $\lambda > 0$, $S \neq 0$, and $(\lambda S)^2 > \beta^{-1}$, the two critical
temperatures at fixed $S$ require strictly distinct equilibrium freshwater fluxes. -/
theorem equilibriumFlux_ne_of_fixed_salinity {β lam S : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hS : S ≠ 0) (hlt : β⁻¹ < (lam * S) ^ 2) :
    let θ_minus := 2 * lam * S - Real.sqrt ((lam * S) ^ 2 - β⁻¹)
    let θ_plus := 2 * lam * S + Real.sqrt ((lam * S) ^ 2 - β⁻¹)
    S * (1 + β * (θ_minus - lam * S) ^ 2) ≠ S * (1 + β * (θ_plus - lam * S) ^ 2) :=
  (equilibriumFlux_lt_of_fixed_salinity hβ hlam hS hlt).ne

/-- Equilibrium freshwater fluxes $P_1, P_2$ realizing the same fixed salinity equilibrium
$S \neq 0$ at the two critical temperatures $\theta_-, \theta_+$ satisfy $P_1 < P_2$. -/
theorem critical_theta_equilibrium_flux_lt {β lam P₁ P₂ S : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hS : S ≠ 0) (hlt : β⁻¹ < (lam * S) ^ 2)
    (h₁ : salinityField β lam (2 * lam * S - Real.sqrt ((lam * S) ^ 2 - β⁻¹)) P₁ S = 0)
    (h₂ : salinityField β lam (2 * lam * S + Real.sqrt ((lam * S) ^ 2 - β⁻¹)) P₂ S = 0) :
    P₁ < P₂ := by
  simp only [salinityField_apply] at h₁ h₂
  have hlt_flux := equilibriumFlux_lt_of_fixed_salinity hβ hlam hS hlt
  dsimp only at hlt_flux; linarith

/-! ### Section 2: Fold envelopes, sub-cusp stability, and temperature hysteresis -/

private def gMinus (τ : ℝ) : ℝ := τ * (τ ^ 2 + 3) - Real.sqrt (τ ^ 2 - 1) ^ 3

private def gPlus (τ : ℝ) : ℝ := τ * (τ ^ 2 + 3) + Real.sqrt (τ ^ 2 - 1) ^ 3

private lemma gMinus_one : gMinus 1 = 4 := by rw [gMinus]; norm_num

private lemma gPlus_one : gPlus 1 = 4 := by rw [gPlus]; norm_num

private lemma continuous_gMinus : Continuous gMinus := by
  change Continuous (fun τ : ℝ ↦ τ * (τ ^ 2 + 3) - Real.sqrt (τ ^ 2 - 1) ^ 3); fun_prop

private lemma continuous_gPlus : Continuous gPlus := by
  change Continuous (fun τ : ℝ ↦ τ * (τ ^ 2 + 3) + Real.sqrt (τ ^ 2 - 1) ^ 3); fun_prop

private lemma hasDerivAt_sqrt_sq_sub_one_cube {τ : ℝ} (hτ : 1 < τ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1) ^ 3) (3 * τ * Real.sqrt (τ ^ 2 - 1)) τ := by
  have hpos : 0 < τ ^ 2 - 1 := by nlinarith
  have hu : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * τ) τ := by
    simpa using (hasDerivAt_pow 2 τ).sub_const (1 : ℝ)
  have hsne : Real.sqrt (τ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ((hu.sqrt hpos.ne').pow 3).congr_deriv ?_; field_simp; ring

private lemma hasDerivAt_cubic_plus_three {τ : ℝ} :
    HasDerivAt (fun t : ℝ ↦ t * (t ^ 2 + 3)) (3 * (τ ^ 2 + 1)) τ := by
  rw [show (fun t : ℝ ↦ t * (t ^ 2 + 3)) = fun t : ℝ ↦ t ^ 3 + 3 * t by ext t; ring]
  exact ((hasDerivAt_pow 3 τ).add ((hasDerivAt_id τ).const_mul 3)).congr_deriv (by ring)

private lemma strictMonoOn_gMinus : StrictMonoOn gMinus (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuous_gMinus.continuousOn fun τ hτ ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hτ
  have hd : HasDerivAt gMinus (3 * (τ ^ 2 + 1 - τ * Real.sqrt (τ ^ 2 - 1))) τ :=
    (hasDerivAt_cubic_plus_three.sub (hasDerivAt_sqrt_sq_sub_one_cube hτ)).congr_deriv (by ring)
  have hsq : Real.sqrt (τ ^ 2 - 1) ^ 2 = τ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hdiff : (τ ^ 2 + 1) ^ 2 - (τ * Real.sqrt (τ ^ 2 - 1)) ^ 2 = 3 * τ ^ 2 + 1 := by
    rw [mul_pow, hsq]; ring
  have hnonneg : 0 ≤ τ * Real.sqrt (τ ^ 2 - 1) := by positivity
  rw [hd.deriv]; nlinarith

private lemma strictMonoOn_gPlus : StrictMonoOn gPlus (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuous_gPlus.continuousOn fun τ hτ ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hτ
  have hd : HasDerivAt gPlus (3 * (τ ^ 2 + 1 + τ * Real.sqrt (τ ^ 2 - 1))) τ :=
    (hasDerivAt_cubic_plus_three.add (hasDerivAt_sqrt_sq_sub_one_cube hτ)).congr_deriv (by ring)
  have hnonneg : 0 ≤ Real.sqrt (τ ^ 2 - 1) := Real.sqrt_nonneg _
  rw [hd.deriv]; positivity

private lemma linear_le_gMinus {τ : ℝ} (hτ : 1 ≤ τ) : 9 / 2 * (τ - 1) + 4 ≤ gMinus τ := by
  have hlin : 0 ≤ τ ^ 3 - 3 / 2 * τ + 1 / 2 := by
    rw [show τ ^ 3 - 3 / 2 * τ + 1 / 2 = (τ - 1) * (τ ^ 2 + τ - 1 / 2) by ring]; nlinarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (τ ^ 2 - 1) ^ 3 := by positivity
  have hsq : (Real.sqrt (τ ^ 2 - 1) ^ 3) ^ 2 = (τ ^ 2 - 1) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by nlinarith)]
  have hdiff : (τ ^ 3 - 3 / 2 * τ + 1 / 2) ^ 2 - (Real.sqrt (τ ^ 2 - 1) ^ 3) ^ 2 =
      (τ - 1) ^ 2 * (τ + 5 / 4) := by rw [hsq]; ring
  have hbound : Real.sqrt (τ ^ 2 - 1) ^ 3 ≤ τ ^ 3 - 3 / 2 * τ + 1 / 2 := by
    nlinarith [sq_nonneg (τ - 1)]
  rw [gMinus]; linarith

private lemma tendsto_gMinus_atTop : Filter.Tendsto gMinus Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  exact fun b ↦ ⟨max 1 ((b - 4) * (2 / 9) + 1), fun τ hτ ↦ by
    linarith [linear_le_gMinus ((le_max_left _ _).trans hτ), (le_max_right _ _).trans hτ]⟩

private lemma tendsto_gPlus_atTop : Filter.Tendsto gPlus Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b; obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp tendsto_gMinus_atTop b
  exact ⟨M, fun τ hτ ↦ le_trans (hM τ hτ) (by
    have hnonneg : 0 ≤ Real.sqrt (τ ^ 2 - 1) ^ 3 := by positivity
    simp only [gMinus, gPlus]; linarith)⟩

private lemma cuspTheta_pos {β : ℝ} (hβ : 0 < β) : 0 < cuspTheta β := by
  rw [cuspTheta_apply]; exact Real.sqrt_pos.mpr (by positivity)

private lemma cuspTheta_sq {β : ℝ} (hβ : 0 < β) : cuspTheta β ^ 2 = 3 / β := by
  rw [cuspTheta_apply, Real.sq_sqrt (by positivity)]

private lemma cuspFlux_pos {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) : 0 < cuspFlux β lam := by
  rw [cuspFlux_apply]; positivity

private lemma depressedLinearCoeff_cuspTheta_mul {β : ℝ} (hβ : 0 < β) (τ : ℝ) :
    depressedLinearCoeff β (cuspTheta β * τ) = τ ^ 2 - 1 := by
  rw [depressedLinearCoeff_apply, mul_pow, cuspTheta_sq hβ]; field_simp

private lemma fold_poly_cuspTheta_mul {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) (τ : ℝ) :
    2 * (cuspTheta β * τ) / (3 * lam) + 2 * β * (cuspTheta β * τ) ^ 3 / (27 * lam) =
      cuspFlux β lam / 4 * (τ * (τ ^ 2 + 3)) := by
  have hsqrt : Real.sqrt (3 * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [cuspFlux_apply]
  calc
    2 * (cuspTheta β * τ) / (3 * lam) + 2 * β * (cuspTheta β * τ) ^ 3 / (27 * lam)
      = 2 * (cuspTheta β * Real.sqrt (3 * β)) * τ * (9 + β * cuspTheta β ^ 2 * τ ^ 2) /
          (27 * lam * Real.sqrt (3 * β)) := by field_simp; ring
    _ = 2 * 3 * τ * (9 + β * (3 / β) * τ ^ 2) / (27 * lam * Real.sqrt (3 * β)) := by
        rw [cuspTheta_mul_sqrt hβ, cuspTheta_sq hβ]
    _ = 8 / (3 * lam * Real.sqrt (3 * β)) / 4 * (τ * (τ ^ 2 + 3)) := by field_simp; ring

private lemma lowerFoldFlux_cuspTheta_mul {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) (τ : ℝ) :
    lowerFoldFlux β lam (cuspTheta β * τ) = cuspFlux β lam / 4 * gMinus τ := by
  rw [lowerFoldFlux_apply, depressedLinearCoeff_cuspTheta_mul hβ,
    fold_poly_cuspTheta_mul hβ hlam, cuspFlux_apply, gMinus]; ring

private lemma upperFoldFlux_cuspTheta_mul {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) (τ : ℝ) :
    upperFoldFlux β lam (cuspTheta β * τ) = cuspFlux β lam / 4 * gPlus τ := by
  rw [upperFoldFlux_apply, depressedLinearCoeff_cuspTheta_mul hβ,
    fold_poly_cuspTheta_mul hβ hlam, cuspFlux_apply, gPlus]; ring

private lemma lowerFoldFlux_strictMonoOn {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    StrictMonoOn (lowerFoldFlux β lam) (Set.Ici (cuspTheta β)) := fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ by
  have hθc : 0 < cuspTheta β := cuspTheta_pos hβ
  rw [show θ₁ = cuspTheta β * (θ₁ / cuspTheta β) by field_simp,
    show θ₂ = cuspTheta β * (θ₂ / cuspTheta β) by field_simp,
    lowerFoldFlux_cuspTheta_mul hβ hlam.ne', lowerFoldFlux_cuspTheta_mul hβ hlam.ne']
  exact mul_lt_mul_of_pos_left (strictMonoOn_gMinus ((one_le_div hθc).mpr hθ₁)
    ((one_le_div hθc).mpr hθ₂) (div_lt_div_of_pos_right hlt hθc))
    (div_pos (cuspFlux_pos hβ hlam) (by norm_num))

private lemma upperFoldFlux_strictMonoOn {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    StrictMonoOn (upperFoldFlux β lam) (Set.Ici (cuspTheta β)) := fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ by
  have hθc : 0 < cuspTheta β := cuspTheta_pos hβ
  rw [show θ₁ = cuspTheta β * (θ₁ / cuspTheta β) by field_simp,
    show θ₂ = cuspTheta β * (θ₂ / cuspTheta β) by field_simp,
    upperFoldFlux_cuspTheta_mul hβ hlam.ne', upperFoldFlux_cuspTheta_mul hβ hlam.ne']
  exact mul_lt_mul_of_pos_left (strictMonoOn_gPlus ((one_le_div hθc).mpr hθ₁)
    ((one_le_div hθc).mpr hθ₂) (div_lt_div_of_pos_right hlt hθc))
    (div_pos (cuspFlux_pos hβ hlam) (by norm_num))

private lemma cuspTheta_le_abs_iff_depressedLinearCoeff_nonneg {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    cuspTheta β ≤ |θ| ↔ 0 ≤ depressedLinearCoeff β θ := by
  rw [← sq_le_sq₀ (cuspTheta_pos hβ).le (abs_nonneg θ), sq_abs, cuspTheta_sq hβ,
    depressedLinearCoeff_apply]
  exact ⟨fun h ↦ by linarith [show 3 = β * (3 / β) by field_simp,
    mul_le_mul_of_nonneg_left h hβ.le], fun h ↦ (div_le_iff₀ hβ).mpr (by linarith)⟩

private lemma salinityDiscriminant_eq_mul_foldFlux {β lam θ P : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (hr : 0 ≤ depressedLinearCoeff β θ) :
    salinityDiscriminant β lam θ P =
      27 / (β * lam ^ 2) ^ 2 * ((upperFoldFlux β lam θ - P) * (P - lowerFoldFlux β lam θ)) := by
  have hsqrt_r : (Real.sqrt (depressedLinearCoeff β θ) ^ 3) ^ 2 =
      depressedLinearCoeff β θ ^ 3 := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr]
  have hsqrt_b : Real.sqrt (3 * β) ^ 2 = 3 * β := Real.sq_sqrt (by positivity)
  have hsqrt_b_ne : Real.sqrt (3 * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [salinityDiscriminant_apply, upperFoldFlux_apply, lowerFoldFlux_apply,
    depressedConstCoeff_apply]
  have hexp :
      ((2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) +
          2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) - P) *
        (P - (2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) -
          2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))))) =
        (2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))) ^ 2 -
          (P - 2 * θ / (3 * lam) - 2 * β * θ ^ 3 / (27 * lam)) ^ 2 := by ring
  have hr_sq : 27 / (β * lam ^ 2) ^ 2 *
      (2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))) ^ 2 =
      4 * (depressedLinearCoeff β θ / (β * lam ^ 2)) ^ 3 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsqrt_r, hsqrt_b]; field_simp; ring
  rw [hexp, mul_sub, hr_sq]; field_simp

private lemma salinityDiscriminant_neg_of_abs_theta_lt {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) (hθ : |θ| < cuspTheta β) : salinityDiscriminant β lam θ P < 0 := by
  have hr : depressedLinearCoeff β θ < 0 := by
    by_contra hge; push Not at hge
    exact hθ.not_ge ((cuspTheta_le_abs_iff_depressedLinearCoeff_nonneg hβ θ).mpr hge)
  have hcub : 4 * (depressedLinearCoeff β θ / (β * lam ^ 2)) ^ 3 < 0 := by
    linarith [Odd.pow_neg (by decide : Odd 3)
      (div_neg_of_neg_of_pos hr (by positivity : 0 < β * lam ^ 2))]
  have hsq : 0 ≤ 27 * (depressedConstCoeff β lam θ P / (β * lam ^ 2)) ^ 2 := by positivity
  rw [salinityDiscriminant_apply]; linarith

private lemma salinityDiscriminant_neg_of_lt_lowerFoldFlux {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hθ : cuspTheta β ≤ θ) (hP : P < lowerFoldFlux β lam θ) :
    salinityDiscriminant β lam θ P < 0 := by
  have hr := (cuspTheta_le_abs_iff_depressedLinearCoeff_nonneg hβ θ).mp
    (by rwa [abs_of_nonneg ((cuspTheta_pos hβ).le.trans hθ)])
  have hlu : lowerFoldFlux β lam θ ≤ upperFoldFlux β lam θ := by
    rw [lowerFoldFlux_apply, upperFoldFlux_apply]
    linarith [show 0 ≤ 2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 /
      (3 * lam * Real.sqrt (3 * β)) by positivity]
  rw [salinityDiscriminant_eq_mul_foldFlux hβ hlam.ne' hr]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

private lemma salinityDiscriminant_neg_of_nonneg_theta_le {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hP_nonneg : 0 ≤ P) (hP_le : P ≤ cuspFlux β lam)
    (hne : (θ, P) ≠ (cuspTheta β, cuspFlux β lam)) : salinityDiscriminant β lam θ P < 0 := by
  rcases lt_or_ge |θ| (cuspTheta β) with hlt | hge
  · exact salinityDiscriminant_neg_of_abs_theta_lt hβ hlam.ne' hlt
  · rcases le_or_gt 0 θ with hθ_nonneg | hθ_neg
    · have hθ_ge : cuspTheta β ≤ θ := by rwa [abs_of_nonneg hθ_nonneg] at hge
      refine salinityDiscriminant_neg_of_lt_lowerFoldFlux hβ hlam hθ_ge ?_
      rcases eq_or_lt_of_le hθ_ge with rfl | hθ_gt
      · rw [lowerFoldFlux_cuspTheta hβ hlam.ne']
        exact lt_of_le_of_ne hP_le fun heq ↦ hne (Prod.ext rfl heq)
      · exact hP_le.trans_lt ((lowerFoldFlux_cuspTheta hβ hlam.ne').symm.trans_lt
          (lowerFoldFlux_strictMonoOn hβ hlam (le_refl _) hθ_ge hθ_gt))
    · have hnegθ_ge : cuspTheta β ≤ -θ := by rwa [abs_of_neg hθ_neg] at hge
      rw [← salinityDiscriminant_neg]
      refine salinityDiscriminant_neg_of_lt_lowerFoldFlux hβ hlam hnegθ_ge ?_
      calc -P ≤ 0 := neg_nonpos.mpr hP_nonneg
      _ < cuspFlux β lam := cuspFlux_pos hβ hlam
      _ = lowerFoldFlux β lam (cuspTheta β) := (lowerFoldFlux_cuspTheta hβ hlam.ne').symm
      _ ≤ lowerFoldFlux β lam (-θ) :=
        (lowerFoldFlux_strictMonoOn hβ hlam).monotoneOn (le_refl _) hnegθ_ge hnegθ_ge

/-- For $\beta > 0$, $\lambda > 0$, and $0 \le P \le P_{\mathrm{cusp}}$, `salinityDiscriminant`
is strictly negative at every parameter pair $(\theta, P) \neq (\theta_{\mathrm{cusp}},
P_{\mathrm{cusp}})$. -/
theorem salinityDiscriminant_neg_of_nonneg_le_cuspFlux {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hP0 : 0 ≤ P) (hP : P ≤ cuspFlux β lam)
    (hne : (θ, P) ≠ (cuspTheta β, cuspFlux β lam)) : salinityDiscriminant β lam θ P < 0 :=
  salinityDiscriminant_neg_of_nonneg_theta_le hβ hlam hP0 hP hne

/-- Whenever $\beta > 0$, $\lambda > 0$, and $|P| < P_{\mathrm{cusp}}$, `salinityDiscriminant`
is strictly negative for all $\theta \in \mathbb{R}$. -/
theorem salinityDiscriminant_neg_of_abs_lt_cuspFlux {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hP : |P| < cuspFlux β lam) : salinityDiscriminant β lam θ P < 0 := by
  rcases le_or_gt 0 P with hP0 | hPneg
  · have hP_lt : P < cuspFlux β lam := (abs_lt.mp hP).2
    exact salinityDiscriminant_neg_of_nonneg_theta_le hβ hlam hP0 hP_lt.le
      fun heq ↦ hP_lt.ne (congrArg Prod.snd heq)
  · have hP'_lt : -P < cuspFlux β lam := by linarith [(abs_lt.mp hP).1]
    rw [← salinityDiscriminant_neg]
    exact salinityDiscriminant_neg_of_nonneg_theta_le hβ hlam (by linarith) hP'_lt.le
      fun heq ↦ hP'_lt.ne (congrArg Prod.snd heq)

private lemma salinityDiscriminant_neg_of_nonpos_theta_nonneg_flux {β lam θ P : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hθ : θ ≤ 0) (hP : 0 ≤ P) : salinityDiscriminant β lam θ P < 0 := by
  rcases lt_or_ge |θ| (cuspTheta β) with hlt | hge
  · exact salinityDiscriminant_neg_of_abs_theta_lt hβ hlam.ne' hlt
  · have hnegθ_ge : cuspTheta β ≤ -θ := by rwa [abs_of_nonpos hθ] at hge
    rw [← salinityDiscriminant_neg]
    refine salinityDiscriminant_neg_of_lt_lowerFoldFlux hβ hlam hnegθ_ge ?_
    calc -P ≤ 0 := neg_nonpos.mpr hP
    _ < cuspFlux β lam := cuspFlux_pos hβ hlam
    _ = lowerFoldFlux β lam (cuspTheta β) := (lowerFoldFlux_cuspTheta hβ hlam.ne').symm
    _ ≤ lowerFoldFlux β lam (-θ) :=
      (lowerFoldFlux_strictMonoOn hβ hlam).monotoneOn (le_refl _) hnegθ_ge hnegθ_ge

/-! ### Private depressed-cubic bridges for equilibria and potential extrema -/

private lemma salinityField_eq_scaledDepressedCubic (β lam θ P S : ℝ) (hlam : lam ≠ 0) :
    salinityField β lam θ P S = Bifurcation.scaledDepressedCubic (β * lam ^ 2)
      (depressedConstCoeff β lam θ P) (depressedLinearCoeff β θ) (tschirnhausCoord lam θ S) := by
  rw [← depressedSalinityField_tschirnhausCoord hlam, depressedSalinityField_apply,
    Bifurcation.scaledDepressedCubic_apply]

private lemma deriv_salinityField_eq_deriv_scaledDepressedCubic (β lam θ P S : ℝ)
    (hlam : lam ≠ 0) :
    deriv (salinityField β lam θ P) S = deriv (Bifurcation.scaledDepressedCubic (β * lam ^ 2)
      (depressedConstCoeff β lam θ P) (depressedLinearCoeff β θ)) (tschirnhausCoord lam θ S) := by
  rw [deriv_salinityField, Bifurcation.deriv_scaledDepressedCubic, tschirnhausCoord_apply,
    depressedLinearCoeff_apply]; field_simp; ring

private lemma scaledCuspDiscriminant_eq_salinityDiscriminant (β lam θ P : ℝ) :
    Bifurcation.scaledCuspDiscriminant (β * lam ^ 2)
      (depressedConstCoeff β lam θ P) (depressedLinearCoeff β θ) =
      salinityDiscriminant β lam θ P := by
  rw [Bifurcation.scaledCuspDiscriminant_apply, salinityDiscriminant_apply]

private lemma salinityPotential_eq_cuspPotential_shift {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (θ P S : ℝ) :
    salinityPotential β lam θ P S = (β * lam ^ 2) * Bifurcation.cuspPotential
      (depressedConstCoeff β lam θ P / (β * lam ^ 2)) (depressedLinearCoeff β θ / (β * lam ^ 2))
      (tschirnhausCoord lam θ S) + salinityPotential β lam θ P (2 * θ / (3 * lam)) := by
  simp only [salinityPotential_apply, Bifurcation.cuspPotential_apply, tschirnhausCoord_apply,
    depressedConstCoeff_apply, depressedLinearCoeff_apply]; field_simp; ring

/-- Monostable equilibrium and global potential minimum whenever `salinityDiscriminant < 0`. -/
theorem temperatureHysteresis_monostable {β lam θ P : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hΔ : salinityDiscriminant β lam θ P < 0) :
    ∃ S₀ : ℝ, (∀ S : ℝ, salinityField β lam θ P S = 0 ↔ S = S₀) ∧
      deriv (salinityField β lam θ P) S₀ < 0 ∧
      (∀ S : ℝ, S ≠ S₀ → salinityPotential β lam θ P S₀ < salinityPotential β lam θ P S) ∧
      IsLocalMin (salinityPotential β lam θ P) S₀ := by
  have hc : 0 < β * lam ^ 2 := by positivity
  have hΔ' : Bifurcation.scaledCuspDiscriminant (β * lam ^ 2)
      (depressedConstCoeff β lam θ P) (depressedLinearCoeff β θ) < 0 := by
    rwa [scaledCuspDiscriminant_eq_salinityDiscriminant]
  obtain ⟨s₀, hs₀, huniq⟩ := Bifurcation.existsUnique_scaledDepressedCubic_eq_zero_of_neg hc hΔ'
  obtain ⟨hd₀, _, _⟩ := Bifurcation.scaledDepressedCubic_monostable_of_neg hc hΔ' hs₀
  set S₀ : ℝ := unshiftedSalinity lam θ s₀
  have hS₀_iff : ∀ S : ℝ, salinityField β lam θ P S = 0 ↔ S = S₀ := fun S ↦ by
    rw [salinityField_eq_scaledDepressedCubic β lam θ P S hlam.ne']
    exact ⟨fun hS ↦ by rw [← unshiftedSalinity_tschirnhausCoord lam θ S, huniq _ hS],
      fun hS ↦ by rw [hS, tschirnhausCoord_unshiftedSalinity]; exact hs₀⟩
  have hdS₀ : deriv (salinityField β lam θ P) S₀ < 0 := by
    rw [deriv_salinityField_eq_deriv_scaledDepressedCubic β lam θ P S₀ hlam.ne',
      tschirnhausCoord_unshiftedSalinity]; exact hd₀
  have hpot : ∀ S : ℝ, S ≠ S₀ →
      salinityPotential β lam θ P S₀ < salinityPotential β lam θ P S := fun S hne ↦ by
    have hs_ne : tschirnhausCoord lam θ S ≠ s₀ := fun heq ↦
      hne (by rw [← unshiftedSalinity_tschirnhausCoord lam θ S, heq])
    have hs₀_nf := (Bifurcation.scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero
      hc _ _ s₀).mp hs₀
    have hΔ_nf : Bifurcation.cuspDiscriminant (depressedConstCoeff β lam θ P / (β * lam ^ 2))
        (depressedLinearCoeff β θ / (β * lam ^ 2)) < 0 := by
      rwa [← Bifurcation.scaledCuspDiscriminant_eq_cuspDiscriminant]
    have hlt_cp := Bifurcation.cuspPotential_lt_of_neg hΔ_nf hs₀_nf hs_ne
    rw [salinityPotential_eq_cuspPotential_shift hβ.ne' hlam.ne' θ P S₀,
      salinityPotential_eq_cuspPotential_shift hβ.ne' hlam.ne' θ P S,
      tschirnhausCoord_unshiftedSalinity]
    nlinarith [hlt_cp]
  exact ⟨S₀, hS₀_iff, hdS₀, hpot, Filter.Eventually.of_forall fun S ↦
    (eq_or_ne S S₀).elim (fun h ↦ h ▸ le_refl _) (fun h ↦ (hpot S h).le)⟩

/-- Bistable classification whenever `0 < salinityDiscriminant`: three ordered equilibria
$S_1 < S_2 < S_3$, alternating linear stabilities (`< 0`, `> 0`, `< 0`), and two local minima
of `salinityPotential` separated by a local maximum. -/
theorem temperatureHysteresis_bistable {β lam θ P : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hΔ : 0 < salinityDiscriminant β lam θ P) :
    ∃ S₁ S₂ S₃ : ℝ, S₁ < S₂ ∧ S₂ < S₃ ∧
      {S : ℝ | salinityField β lam θ P S = 0} = {S₁, S₂, S₃} ∧
      deriv (salinityField β lam θ P) S₁ < 0 ∧
      0 < deriv (salinityField β lam θ P) S₂ ∧
      deriv (salinityField β lam θ P) S₃ < 0 ∧
      IsLocalMin (salinityPotential β lam θ P) S₁ ∧
      IsLocalMax (salinityPotential β lam θ P) S₂ ∧
      IsLocalMin (salinityPotential β lam θ P) S₃ := by
  have hc : 0 < β * lam ^ 2 := by positivity
  set c : ℝ := β * lam ^ 2
  set h : ℝ := depressedConstCoeff β lam θ P
  set r : ℝ := depressedLinearCoeff β θ
  have hΔ_nf : 0 < Bifurcation.cuspDiscriminant (h / c) (r / c) := by
    rwa [← Bifurcation.scaledCuspDiscriminant_eq_cuspDiscriminant,
      scaledCuspDiscriminant_eq_salinityDiscriminant]
  obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hset, hd₁, hd₂, hd₃, hm₁, hm₂, hm₃⟩ :=
    Bifurcation.exists_three_cuspNormalForm_eq_zero_of_pos hΔ_nf
  set S₁ : ℝ := unshiftedSalinity lam θ s₁
  set S₂ : ℝ := unshiftedSalinity lam θ s₂
  set S₃ : ℝ := unshiftedSalinity lam θ s₃
  have hderiv_eq (s : ℝ) : deriv (salinityField β lam θ P) (unshiftedSalinity lam θ s) =
      c * deriv (Bifurcation.cuspNormalForm (h / c) (r / c)) s := by
    rw [deriv_salinityField_eq_deriv_scaledDepressedCubic β lam θ P _ hlam.ne',
      tschirnhausCoord_unshiftedSalinity, Bifurcation.deriv_scaledDepressedCubic,
      Bifurcation.deriv_cuspNormalForm]; dsimp only [c, r]; field_simp
  let g : ℝ → ℝ := fun y ↦ c * y + salinityPotential β lam θ P (2 * θ / (3 * lam))
  have hmono : Monotone g := (monotone_id.const_mul hc.le).add_const _
  have hshift_cont : Continuous fun S : ℝ ↦ tschirnhausCoord lam θ S := by
    simp only [tschirnhausCoord_apply]; fun_prop
  have hpot_fun : salinityPotential β lam θ P =
      (g ∘ Bifurcation.cuspPotential (h / c) (r / c)) ∘
        (fun S ↦ tschirnhausCoord lam θ S) := by
    ext S; exact salinityPotential_eq_cuspPotential_shift hβ.ne' hlam.ne' θ P S
  have hm₁' : IsLocalMin (g ∘ Bifurcation.cuspPotential (h / c) (r / c))
      (tschirnhausCoord lam θ S₁) := by
    dsimp only [S₁]; rw [tschirnhausCoord_unshiftedSalinity]; exact hm₁.comp_mono hmono
  have hm₂' : IsLocalMax (g ∘ Bifurcation.cuspPotential (h / c) (r / c))
      (tschirnhausCoord lam θ S₂) := by
    dsimp only [S₂]; rw [tschirnhausCoord_unshiftedSalinity]; exact hm₂.comp_mono hmono
  have hm₃' : IsLocalMin (g ∘ Bifurcation.cuspPotential (h / c) (r / c))
      (tschirnhausCoord lam θ S₃) := by
    dsimp only [S₃]; rw [tschirnhausCoord_unshiftedSalinity]; exact hm₃.comp_mono hmono
  refine ⟨S₁, S₂, S₃, by simp only [S₁, S₂, unshiftedSalinity_apply]; linarith,
    by simp only [S₂, S₃, unshiftedSalinity_apply]; linarith, ?_,
    by rw [hderiv_eq s₁]; exact mul_neg_of_pos_of_neg hc hd₁,
    by rw [hderiv_eq s₂]; exact mul_pos hc hd₂,
    by rw [hderiv_eq s₃]; exact mul_neg_of_pos_of_neg hc hd₃,
    by rw [hpot_fun]; exact hm₁'.comp_continuous hshift_cont.continuousAt,
    by rw [hpot_fun]; exact hm₂'.comp_continuous hshift_cont.continuousAt,
    by rw [hpot_fun]; exact hm₃'.comp_continuous hshift_cont.continuousAt⟩
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [salinityField_eq_scaledDepressedCubic β lam θ P S hlam.ne',
    Bifurcation.scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc]
  have hmem : Bifurcation.cuspNormalForm (h / c) (r / c) (tschirnhausCoord lam θ S) = 0 ↔
      tschirnhausCoord lam θ S ∈ ({s₁, s₂, s₃} : Set ℝ) := by
    change tschirnhausCoord lam θ S ∈
        {s : ℝ | Bifurcation.cuspNormalForm (h / c) (r / c) s = 0} ↔ _; rw [hset]
  have hiff (x y : ℝ) : x - 2 * θ / (3 * lam) = y ↔ x = y + 2 * θ / (3 * lam) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmem]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, S₁, S₂, S₃, unshiftedSalinity_apply,
    tschirnhausCoord_apply, hiff]

/-- Complete sub-cusp monostability: whenever $\beta > 0$, $\lambda > 0$, and
$|P| < P_{\mathrm{cusp}}$, `salinityDiscriminant β lam θ P < 0` for all $\theta \in \mathbb{R}$,
every $\theta$ admits a unique linearly stable equilibrium, and no degenerate equilibrium exists
for any $(\theta, S) \in \mathbb{R}^2$. -/
theorem temperatureHysteresis_subcusp_monostable {β lam P : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hP : |P| < cuspFlux β lam) :
    (∀ θ : ℝ, salinityDiscriminant β lam θ P < 0) ∧
      (∀ θ : ℝ, ∃! S₀ : ℝ, salinityField β lam θ P S₀ = 0) ∧
      (∀ θ S₀ : ℝ, salinityField β lam θ P S₀ = 0 → deriv (salinityField β lam θ P) S₀ < 0) ∧
      (∀ θ S : ℝ, ¬ (salinityField β lam θ P S = 0 ∧ deriv (salinityField β lam θ P) S = 0)) := by
  have hΔ : ∀ θ : ℝ, salinityDiscriminant β lam θ P < 0 := fun θ ↦
    salinityDiscriminant_neg_of_abs_lt_cuspFlux hβ hlam hP
  refine ⟨hΔ, fun θ ↦ ?_, fun θ S₀ hS₀ ↦ ?_, fun θ S ⟨hf0, hd0⟩ ↦ ?_⟩
  · obtain ⟨S₀, hS₀_iff, -⟩ := temperatureHysteresis_monostable hβ hlam (hΔ θ)
    exact ⟨S₀, (hS₀_iff S₀).mpr rfl, fun S hS ↦ (hS₀_iff S).mp hS⟩
  · obtain ⟨S₁, hS₁_iff, hd₁, -⟩ := temperatureHysteresis_monostable hβ hlam (hΔ θ)
    rwa [(hS₁_iff S₀).mp hS₀]
  · obtain ⟨S₀, hS₀_iff, hd₀, -⟩ := temperatureHysteresis_monostable hβ hlam (hΔ θ)
    have hS_eq : S = S₀ := (hS₀_iff S).mp hf0
    rw [hS_eq] at hd0; linarith

/-- Positive dimensional two-box ocean counterexample to unconditional temperature-induced
hysteresis: with $t_r = 1/10$, $t_d = 100$, $V = 100$, $q = 3$, $\alpha_T = \alpha_S = 1$,
$S_0 = 1$, $H = 200$, and $\bar F = 1$, one has $\alpha = 1000 > 0$, $\lambda = 1 > 0$,
$\beta = 3 > 0$, and $0 < P = 1/2 < 8/9 = P_{\mathrm{cusp}}$, so no degenerate equilibrium exists
and every $\theta \in \mathbb{R}$ admits a unique equilibrium. -/
theorem temperaturesaddle_subcusp_witness :
    let tr : ℝ := 1 / 10
    let td : ℝ := 100
    let V : ℝ := 100
    let q : ℝ := 3
    let αT : ℝ := 1
    let αS : ℝ := 1
    let S0 : ℝ := 1
    let H : ℝ := 200
    let Fbar : ℝ := 1
    let α : ℝ := td / tr
    let lam : ℝ := halineContractionRatio αS αT
    let β : ℝ := advectiveCoeff q td αT V
    let P : ℝ := dimensionalFluxParam S0 td H Fbar
    0 < α ∧ 0 < lam ∧ 0 < β ∧ 0 < P ∧ cuspFlux β lam = 8 / 9 ∧ P < cuspFlux β lam ∧
      (∀ θ S : ℝ, ¬ (salinityField β lam θ P S = 0 ∧ deriv (salinityField β lam θ P) S = 0)) ∧
      (∀ θ : ℝ, ∃! S : ℝ, salinityField β lam θ P S = 0) := by
  intro tr td V q αT αS S0 H Fbar α lam β P
  have hα_val : α = 1000 := by dsimp only [α, td, tr]; norm_num
  have hlam_val : lam = 1 := by simp only [lam, halineContractionRatio_apply, αS, αT]; norm_num
  have hβ_val : β = 3 := by simp only [β, advectiveCoeff_apply, q, td, αT, V]; norm_num
  have hP_val : P = 1 / 2 := by simp only [P, dimensionalFluxParam_apply, S0, td, H, Fbar]; norm_num
  have hcusp_val : cuspFlux β lam = 8 / 9 := by
    rw [cuspFlux_apply, hβ_val, hlam_val,
      show Real.sqrt (3 * 3) = 3 by
        rw [show (3 : ℝ) * 3 = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]]
    norm_num
  obtain ⟨-, huniq, -, hnodeg⟩ := temperatureHysteresis_subcusp_monostable
    (by rw [hβ_val]; norm_num) (by rw [hlam_val]; norm_num)
    (by rw [hP_val, hcusp_val]; norm_num : |P| < cuspFlux β lam)
  refine ⟨by rw [hα_val]; norm_num, by rw [hlam_val]; norm_num, by rw [hβ_val]; norm_num,
    by rw [hP_val]; norm_num, hcusp_val, by rw [hP_val, hcusp_val]; norm_num, hnodeg, huniq⟩

/-! ### Saddle-node fold turning points and sharp hysteresis thresholds -/

private lemma foldFlux_saddleNode_jets {β lam θ P σ S : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hθ : cuspTheta β < θ) (hσ : σ ^ 2 = 1)
    (hP : 2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) -
      σ * (2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))) = P)
    (hS_eq : S = 2 * θ / (3 * lam) +
      σ * Real.sqrt (depressedLinearCoeff β θ / (3 * β * lam ^ 2))) :
    0 < depressedLinearCoeff β θ ∧
      salinityField β lam θ P S = 0 ∧
      deriv (salinityField β lam θ P) S = 0 ∧
      deriv (deriv (salinityField β lam θ P)) S =
        -6 * β * lam ^ 2 * (σ * Real.sqrt (depressedLinearCoeff β θ / (3 * β * lam ^ 2))) ∧
      deriv (fun θ' ↦ salinityField β lam θ' P S) θ < 0 ∧
      (∀ S' : ℝ, salinityField β lam θ P S' = 0 →
        deriv (salinityField β lam θ P) S' = 0 → S' = S) := by
  set r := depressedLinearCoeff β θ
  set s := σ * Real.sqrt (r / (3 * β * lam ^ 2))
  have hr : 0 < r := by
    have hlt : cuspTheta β ^ 2 < θ ^ 2 := by nlinarith [cuspTheta_pos hβ]
    rw [cuspTheta_sq hβ] at hlt
    have hmul : 3 < β * θ ^ 2 := by
      calc 3 = β * (3 / β) := by field_simp
      _ < β * θ ^ 2 := mul_lt_mul_of_pos_left hlt hβ
    dsimp only [r]; rw [depressedLinearCoeff_apply]; linarith
  have hs_sq : s ^ 2 = r / (3 * β * lam ^ 2) := by
    dsimp only [s]; rw [mul_pow, hσ, one_mul, Real.sq_sqrt (by positivity)]
  have h3s : 3 * β * lam ^ 2 * s ^ 2 = r := by rw [hs_sq]; field_simp
  have htsc : tschirnhausCoord lam θ S = s := by
    rw [hS_eq, tschirnhausCoord_apply]; dsimp only [s]; ring
  have hsqrt_div : Real.sqrt (r / (3 * β * lam ^ 2)) =
      Real.sqrt r / (lam * Real.sqrt (3 * β)) := by
    rw [show 3 * β * lam ^ 2 = (lam * Real.sqrt (3 * β)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
      Real.sqrt_div hr.le, Real.sqrt_sq (by positivity)]
  have hh_eq : depressedConstCoeff β lam θ P = -(2 / 3 * r * s) := by
    rw [depressedConstCoeff_apply, ← hP]; dsimp only [s]
    rw [hsqrt_div, show Real.sqrt r ^ 3 = r * Real.sqrt r by rw [pow_succ, Real.sq_sqrt hr.le]]
    ring
  have hf0 : salinityField β lam θ P S = 0 := by
    rw [salinityField_eq_scaledDepressedCubic β lam θ P S hlam.ne', htsc,
      Bifurcation.scaledDepressedCubic_apply, hh_eq,
      show β * lam ^ 2 * s ^ 3 = r / 3 * s by linear_combination s / 3 * h3s]
    ring
  have hd0 : deriv (salinityField β lam θ P) S = 0 := by
    rw [deriv_salinityField_eq_deriv_scaledDepressedCubic β lam θ P S hlam.ne', htsc,
      Bifurcation.deriv_scaledDepressedCubic]; linear_combination -h3s
  have hdd : deriv (deriv (salinityField β lam θ P)) S = -6 * β * lam ^ 2 * s := by
    rw [deriv_deriv_salinityField, show 2 * θ - 3 * lam * S = -3 * lam * s by
      rw [hS_eq]; dsimp only [s]; field_simp; ring]
    ring
  have hθ_pos : 0 < θ := (cuspTheta_pos hβ).trans hθ
  have hS_pos : 0 < S := by
    have ha : 0 < 2 * θ / (3 * lam) := by positivity
    have hsq_diff : (2 * θ / (3 * lam)) ^ 2 - s ^ 2 = (3 * β * θ ^ 2 + 3) / (9 * β * lam ^ 2) := by
      rw [hs_sq]; dsimp only [r]; rw [depressedLinearCoeff_apply]; field_simp; ring
    have hpos_diff : 0 < (2 * θ / (3 * lam)) ^ 2 - s ^ 2 := by rw [hsq_diff]; positivity
    rw [hS_eq]; change 0 < 2 * θ / (3 * lam) + s
    by_contra hle; push Not at hle
    have hsub : 0 < 2 * θ / (3 * lam) - s := by linarith
    nlinarith
  have hdiff_pos : 0 < θ - lam * S := by
    have hsq_b : (lam * s) ^ 2 = θ ^ 2 / 9 - 1 / (3 * β) := by
      rw [mul_pow, hs_sq]; dsimp only [r]; rw [depressedLinearCoeff_apply]; field_simp; ring
    have hlt_ab : |lam * s| < θ / 3 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, hsq_b]
      linarith [show (0 : ℝ) < 1 / (3 * β) by positivity]
    rw [show θ - lam * S = θ / 3 - lam * s by rw [hS_eq]; dsimp only [s]; field_simp; ring]
    linarith [(abs_lt.mp hlt_ab).2]
  have hdθ_neg : deriv (fun θ' ↦ salinityField β lam θ' P S) θ < 0 := by
    rw [deriv_theta_salinityField,
      show -2 * β * S * (θ - lam * S) = -(2 * β * S * (θ - lam * S)) by ring]
    have hpos : 0 < 2 * β * S * (θ - lam * S) := by positivity
    linarith
  refine ⟨hr, hf0, hd0, hdd, hdθ_neg, fun S' hS'_eq hS'_d ↦ ?_⟩
  set s' := tschirnhausCoord lam θ S'
  rw [salinityField_eq_scaledDepressedCubic β lam θ P S' hlam.ne',
    Bifurcation.scaledDepressedCubic_apply, hh_eq] at hS'_eq
  rw [deriv_salinityField_eq_deriv_scaledDepressedCubic β lam θ P S' hlam.ne',
    Bifurcation.deriv_scaledDepressedCubic] at hS'_d
  have h3s' : 3 * β * lam ^ 2 * s' ^ 2 = r := by linarith
  rw [show β * lam ^ 2 * s' ^ 3 = r / 3 * s' by linear_combination s' / 3 * h3s'] at hS'_eq
  have hs'_eq : s' = s := sub_eq_zero.mp ((mul_eq_zero.mp
    (show 2 / 3 * r * (s' - s) = 0 by linarith)).resolve_left (by positivity))
  rw [← unshiftedSalinity_tschirnhausCoord lam θ S']; change unshiftedSalinity lam θ s' = S
  rw [hs'_eq, hS_eq, unshiftedSalinity_apply]; dsimp only [s]; ring

/-- Supercritical (right-opening) saddle-node turning point at the lower critical temperature
$\theta_1 > \theta_{\mathrm{cusp}}$ satisfying $P_+(\theta_1) = P$, obtained by applying
`Bifurcation.exists_saddleNode_supercritical` to $(\theta, S) \mapsto f(S, \theta, P)$. -/
theorem temperatureHysteresis_saddleNode_supercritical {β lam θ₁ P : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hθ₁ : cuspTheta β < θ₁) (hP₁ : upperFoldFlux β lam θ₁ = P) :
    let S₁ := 2 * θ₁ / (3 * lam) - Real.sqrt (depressedLinearCoeff β θ₁ / (3 * β * lam ^ 2))
    let f : ℝ × ℝ → ℝ := fun q ↦ salinityField β lam q.1 P q.2
    (∀ S : ℝ, salinityField β lam θ₁ P S = 0 →
        deriv (salinityField β lam θ₁ P) S = 0 → S = S₁) ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Set.Ioo (S₁ - ε) (S₁ + ε)) ∧ θCurve S₁ = θ₁ ∧
        deriv θCurve S₁ = 0 ∧ 0 < deriv (deriv θCurve) S₁ ∧
        (∀ S ∈ Set.Ioo (S₁ - ε) (S₁ + ε), S ≠ S₁ → θ₁ < θCurve S) ∧
        (∀ θ ∈ Set.Ioo (θ₁ - η) θ₁, ∀ S ∈ Set.Ioo (S₁ - ε) (S₁ + ε), f (θ, S) ≠ 0) ∧
        {S ∈ Set.Ioo (S₁ - ε) (S₁ + ε) | f (θ₁, S) = 0} = {S₁} ∧
        (∃ η₀ ∈ Set.Ioo 0 η, ∀ θ ∈ Set.Ioo θ₁ (θ₁ + η₀),
          ∃ S_a ∈ Set.Ioo (S₁ - ε) S₁, ∃ S_b ∈ Set.Ioo S₁ (S₁ + ε),
            {S ∈ Set.Ioo (S₁ - ε) (S₁ + ε) | f (θ, S) = 0} = {S_a, S_b}) ∧
        (∀ S_a ∈ Set.Ioo (S₁ - ε) S₁, ∀ S_b ∈ Set.Ioo S₁ (S₁ + ε),
          deriv (fun y ↦ f (θCurve S_a, y)) S_a * deriv (fun y ↦ f (θCurve S_b, y)) S_b < 0) := by
  intro S₁ f
  rw [upperFoldFlux_apply] at hP₁
  obtain ⟨hr, hf0, hd0, hdd, hdθ_neg, huniq⟩ := foldFlux_saddleNode_jets (P := P) (S := S₁)
    hβ hlam hθ₁ (σ := -1) (by norm_num) (by linarith) (by dsimp only [S₁]; ring)
  have hdd_pos : 0 < deriv (deriv (salinityField β lam θ₁ P)) S₁ := by
    rw [hdd]
    have hs : 0 < Real.sqrt (depressedLinearCoeff β θ₁ / (3 * β * lam ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    have : 0 < 6 * β * lam ^ 2 * Real.sqrt (depressedLinearCoeff β θ₁ / (3 * β * lam ^ 2)) :=
      by positivity
    linarith
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ :=
    ((contDiff_salinityField_theta_S β lam P).of_le le_top).contDiffOn
  obtain ⟨ε, hε, η, hη, -, θCurve, hC, h0, hd1, hd2, hgt, hno, hsing, htwo, hstab⟩ :=
    Bifurcation.exists_saddleNode_supercritical (f := f) (Ω := Set.univ) (μ₀ := θ₁) (x₀ := S₁)
      (k := (⊤ : ℕ∞)) isOpen_univ (Set.mem_univ _) (by decide) hf_smooth hf0 hd0
      hdθ_neg.ne (div_pos_of_neg_of_neg (neg_neg_of_pos hdd_pos) hdθ_neg)
  exact ⟨huniq, ε, hε, η, hη, θCurve, hC, h0, hd1, hd2, hgt, hno, hsing, htwo, hstab⟩

/-- Subcritical (left-opening) saddle-node turning point at the upper critical temperature
$\theta_2 > \theta_{\mathrm{cusp}}$ satisfying $P_-(\theta_2) = P$, obtained by applying
`Bifurcation.exists_saddleNode_subcritical` to $(\theta, S) \mapsto f(S, \theta, P)$. -/
theorem temperatureHysteresis_saddleNode_subcritical {β lam θ₂ P : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hθ₂ : cuspTheta β < θ₂) (hP₂ : lowerFoldFlux β lam θ₂ = P) :
    let S₂ := 2 * θ₂ / (3 * lam) + Real.sqrt (depressedLinearCoeff β θ₂ / (3 * β * lam ^ 2))
    let f : ℝ × ℝ → ℝ := fun q ↦ salinityField β lam q.1 P q.2
    (∀ S : ℝ, salinityField β lam θ₂ P S = 0 →
        deriv (salinityField β lam θ₂ P) S = 0 → S = S₂) ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Set.Ioo (S₂ - ε) (S₂ + ε)) ∧ θCurve S₂ = θ₂ ∧
        deriv θCurve S₂ = 0 ∧ deriv (deriv θCurve) S₂ < 0 ∧
        (∀ S ∈ Set.Ioo (S₂ - ε) (S₂ + ε), S ≠ S₂ → θCurve S < θ₂) ∧
        (∀ θ ∈ Set.Ioo θ₂ (θ₂ + η), ∀ S ∈ Set.Ioo (S₂ - ε) (S₂ + ε), f (θ, S) ≠ 0) ∧
        {S ∈ Set.Ioo (S₂ - ε) (S₂ + ε) | f (θ₂, S) = 0} = {S₂} ∧
        (∃ η₀ ∈ Set.Ioo 0 η, ∀ θ ∈ Set.Ioo (θ₂ - η₀) θ₂,
          ∃ S_a ∈ Set.Ioo (S₂ - ε) S₂, ∃ S_b ∈ Set.Ioo S₂ (S₂ + ε),
            {S ∈ Set.Ioo (S₂ - ε) (S₂ + ε) | f (θ, S) = 0} = {S_a, S_b}) ∧
        (∀ S_a ∈ Set.Ioo (S₂ - ε) S₂, ∀ S_b ∈ Set.Ioo S₂ (S₂ + ε),
          deriv (fun y ↦ f (θCurve S_a, y)) S_a * deriv (fun y ↦ f (θCurve S_b, y)) S_b < 0) := by
  intro S₂ f
  rw [lowerFoldFlux_apply] at hP₂
  obtain ⟨hr, hf0, hd0, hdd, hdθ_neg, huniq⟩ := foldFlux_saddleNode_jets (P := P) (S := S₂)
    hβ hlam hθ₂ (σ := 1) (by norm_num) (by linarith) (by dsimp only [S₂]; ring)
  have hdd_neg : deriv (deriv (salinityField β lam θ₂ P)) S₂ < 0 := by
    rw [hdd]
    have hs : 0 < Real.sqrt (depressedLinearCoeff β θ₂ / (3 * β * lam ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    have : 0 < 6 * β * lam ^ 2 * Real.sqrt (depressedLinearCoeff β θ₂ / (3 * β * lam ^ 2)) :=
      by positivity
    linarith
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ :=
    ((contDiff_salinityField_theta_S β lam P).of_le le_top).contDiffOn
  obtain ⟨ε, hε, η, hη, -, θCurve, hC, h0, hd1, hd2, hlt, hno, hsing, htwo, hstab⟩ :=
    Bifurcation.exists_saddleNode_subcritical (f := f) (Ω := Set.univ) (μ₀ := θ₂) (x₀ := S₂)
      (k := (⊤ : ℕ∞)) isOpen_univ (Set.mem_univ _) (by decide) hf_smooth hf0 hd0
      hdθ_neg.ne (div_neg_of_pos_of_neg (neg_pos.mpr hdd_neg) hdθ_neg)
  exact ⟨huniq, ε, hε, η, hη, θCurve, hC, h0, hd1, hd2, hlt, hno, hsing, htwo, hstab⟩

private lemma strictMonoOn_lt_eq_gt_iff {f : ℝ → ℝ} {a x₀ x P : ℝ}
    (hf : StrictMonoOn f (Set.Ici a)) (hx₀ : a ≤ x₀) (hx : a ≤ x) (hf0 : f x₀ = P) :
    (f x < P ↔ x < x₀) ∧ (f x = P ↔ x = x₀) ∧ (P < f x ↔ x₀ < x) := by
  refine ⟨⟨fun h ↦ by_contra fun hge ↦ (hf.monotoneOn hx₀ hx (not_lt.mp hge)).not_gt
      (hf0 ▸ h), fun h ↦ hf0 ▸ hf hx hx₀ h⟩, ⟨fun h ↦ ?_, fun h ↦ h ▸ hf0⟩,
    ⟨fun h ↦ by_contra fun hle ↦ (hf.monotoneOn hx hx₀ (not_lt.mp hle)).not_gt
      (hf0 ▸ h), fun h ↦ hf0 ▸ hf hx₀ hx h⟩⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · exact absurd h (hf0 ▸ (hf hx hx₀ hlt).ne)
  · rfl
  · exact absurd h (hf0 ▸ (hf hx₀ hx hgt).ne')

private lemma existsUnique_fold_thresholds {β lam P : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hP : cuspFlux β lam < P) :
    ∃! p : ℝ × ℝ, cuspTheta β < p.1 ∧ p.1 < p.2 ∧
      upperFoldFlux β lam p.1 = P ∧ lowerFoldFlux β lam p.2 = P := by
  have hcf : 0 < cuspFlux β lam := cuspFlux_pos hβ hlam
  set p₀ : ℝ := 4 * P / cuspFlux β lam
  have hp₀ : 4 < p₀ := by dsimp only [p₀]; rw [lt_div_iff₀ hcf]; linarith
  obtain ⟨M₁, hM₁⟩ := Filter.tendsto_atTop_atTop.mp tendsto_gPlus_atTop p₀
  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := intermediate_value_Icc (le_max_left 1 M₁)
    continuous_gPlus.continuousOn ⟨gPlus_one ▸ hp₀.le, hM₁ _ (le_max_right 1 M₁)⟩
  have hτ₁_gt : 1 < τ₁ := lt_of_le_of_ne hτ₁_mem.1 fun h ↦ by
    rw [← h, gPlus_one] at hτ₁_eq; linarith
  obtain ⟨M₂, hM₂⟩ := Filter.tendsto_atTop_atTop.mp tendsto_gMinus_atTop p₀
  obtain ⟨τ₂, hτ₂_mem, hτ₂_eq⟩ := intermediate_value_Icc (le_max_left 1 M₂)
    continuous_gMinus.continuousOn ⟨gMinus_one ▸ hp₀.le, hM₂ _ (le_max_right 1 M₂)⟩
  have hτ₁₂ : τ₁ < τ₂ := by
    have hsqrt_pos : 0 < Real.sqrt (τ₁ ^ 2 - 1) ^ 3 :=
      pow_pos (Real.sqrt_pos.mpr (by nlinarith)) 3
    have hlt_g : gMinus τ₁ < gMinus τ₂ := by
      calc gMinus τ₁ < gPlus τ₁ := by simp only [gMinus, gPlus]; linarith
      _ = p₀ := hτ₁_eq
      _ = gMinus τ₂ := hτ₂_eq.symm
    by_contra hge; push Not at hge
    exact hlt_g.not_ge (strictMonoOn_gMinus.monotoneOn hτ₂_mem.1 hτ₁_mem.1 hge)
  set θ₁ : ℝ := cuspTheta β * τ₁
  set θ₂ : ℝ := cuspTheta β * τ₂
  have hθc : 0 < cuspTheta β := cuspTheta_pos hβ
  have hθ₁_gt : cuspTheta β < θ₁ := by nlinarith
  have hθ₁₂ : θ₁ < θ₂ := by nlinarith
  have hup₁ : upperFoldFlux β lam θ₁ = P := by
    rw [upperFoldFlux_cuspTheta_mul hβ hlam.ne', hτ₁_eq]; dsimp only [p₀]; field_simp
  have hlo₂ : lowerFoldFlux β lam θ₂ = P := by
    rw [lowerFoldFlux_cuspTheta_mul hβ hlam.ne', hτ₂_eq]; dsimp only [p₀]; field_simp
  refine ⟨(θ₁, θ₂), ⟨hθ₁_gt, hθ₁₂, hup₁, hlo₂⟩, fun ⟨θ₁', θ₂'⟩ ⟨hθ₁', hθ₁₂', hup₁', hlo₂'⟩ ↦ ?_⟩
  exact Prod.ext
    ((strictMonoOn_lt_eq_gt_iff (upperFoldFlux_strictMonoOn hβ hlam)
      hθ₁_gt.le hθ₁'.le hup₁).2.1.mp hup₁')
    ((strictMonoOn_lt_eq_gt_iff (lowerFoldFlux_strictMonoOn hβ hlam)
      (hθ₁_gt.trans hθ₁₂).le (hθ₁'.trans hθ₁₂').le hlo₂).2.1.mp hlo₂')

private lemma salinityDiscriminant_trichotomy_of_thresholds {β lam P θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hθ₁ : cuspTheta β < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hup₁ : upperFoldFlux β lam θ₁ = P) (hlo₂ : lowerFoldFlux β lam θ₂ = P) :
    ∀ θ > 0, (0 < salinityDiscriminant β lam θ P ↔ θ ∈ Set.Ioo θ₁ θ₂) ∧
      (salinityDiscriminant β lam θ P = 0 ↔ θ = θ₁ ∨ θ = θ₂) ∧
      (salinityDiscriminant β lam θ P < 0 ↔ θ < θ₁ ∨ θ₂ < θ) := by
  intro θ hθ
  rcases lt_or_ge θ (cuspTheta β) with hlt_c | hge_c
  · have hΔ := salinityDiscriminant_neg_of_abs_theta_lt (P := P) hβ hlam.ne'
      (by rwa [abs_of_pos hθ])
    exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith [h.1]⟩,
      ⟨fun h ↦ by linarith, fun h ↦ by rcases h with rfl | rfl <;> linarith⟩,
      ⟨fun _ ↦ Or.inl (hlt_c.trans hθ₁), fun _ ↦ hΔ⟩⟩
  · have hr := (cuspTheta_le_abs_iff_depressedLinearCoeff_nonneg hβ θ).mp
      (by rwa [abs_of_nonneg hθ.le])
    have hfac := salinityDiscriminant_eq_mul_foldFlux (P := P) hβ hlam.ne' hr
    have hpref : 0 < 27 / (β * lam ^ 2) ^ 2 := by positivity
    obtain ⟨hup_lt, hup_eq, hup_gt⟩ := strictMonoOn_lt_eq_gt_iff
      (upperFoldFlux_strictMonoOn hβ hlam) hθ₁.le hge_c hup₁
    obtain ⟨hlo_lt, hlo_eq, hlo_gt⟩ := strictMonoOn_lt_eq_gt_iff
      (lowerFoldFlux_strictMonoOn hβ hlam) (hθ₁.trans hθ₁₂).le hge_c hlo₂
    refine ⟨?_, ?_, ?_⟩
    · rw [hfac, mul_pos_iff_of_pos_left hpref, mul_pos_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨hu, hl⟩ ↦ ⟨hup_gt.mp (by linarith), hlo_lt.mp (by linarith)⟩)
          (fun ⟨hu, hl⟩ ↦ by linarith [hup_lt.mp (by linarith), hlo_gt.mp (by linarith)]),
        fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_pos.mpr (hup_gt.mpr h1), sub_pos.mpr (hlo_lt.mpr h2)⟩⟩
    · rw [hfac, mul_eq_zero, or_iff_right hpref.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero,
        hup_eq, eq_comm (a := P), hlo_eq]
    · rw [hfac, mul_neg_iff]
      simp only [hpref, hpref.not_gt, true_and, false_and, or_false]
      rw [mul_neg_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨_, hl⟩ ↦ Or.inr (hlo_gt.mp (by linarith)))
          (fun ⟨hu, _⟩ ↦ Or.inl (hup_lt.mp (by linarith))),
        fun h ↦ h.elim (fun hlt ↦ Or.inr ⟨sub_neg.mpr (hup_lt.mpr hlt),
            sub_pos.mpr (hlo_lt.mpr (hlt.trans hθ₁₂))⟩)
          (fun hgt ↦ Or.inl ⟨sub_pos.mpr (hup_gt.mpr (hθ₁₂.trans hgt)),
            sub_neg.mpr (hlo_gt.mpr hgt)⟩)⟩

/-- Sharp temperature-induced hysteresis theorem: whenever
$\beta > 0$, $\lambda > 0$, and $P > P_{\mathrm{cusp}}$, there exists a unique ordered pair of
positive critical temperatures $(\theta_1, \theta_2)$ with $\theta_{\mathrm{cusp}} < \theta_1 <
\theta_2$ satisfying $P_+(\theta_1) = P$ and $P_-(\theta_2) = P$, with bistability on
$(\theta_1, \theta_2)$, monostability outside $[\theta_1, \theta_2]$ (and for $\theta \le 0$),
and smooth supercritical/subcritical saddle-node turning points at $\theta_1$ and $\theta_2$. -/
theorem existsUnique_temperature_hysteresis_thresholds {β lam P : ℝ} (hβ : 0 < β)
    (hlam : 0 < lam) (hP : cuspFlux β lam < P) :
    ∃! p : ℝ × ℝ, cuspTheta β < p.1 ∧ p.1 < p.2 ∧
      upperFoldFlux β lam p.1 = P ∧ lowerFoldFlux β lam p.2 = P ∧
      (∀ θ > 0,
        (0 < salinityDiscriminant β lam θ P ↔ θ ∈ Set.Ioo p.1 p.2) ∧
        (salinityDiscriminant β lam θ P = 0 ↔ θ = p.1 ∨ θ = p.2) ∧
        (salinityDiscriminant β lam θ P < 0 ↔ θ < p.1 ∨ p.2 < θ)) ∧
      (∀ θ ≤ 0, salinityDiscriminant β lam θ P < 0) ∧
      (∀ θ ∈ Set.Ioo p.1 p.2, ∃ S_a S_b S_c : ℝ, S_a < S_b ∧ S_b < S_c ∧
        {S : ℝ | salinityField β lam θ P S = 0} = {S_a, S_b, S_c} ∧
        IsLocalMin (salinityPotential β lam θ P) S_a ∧
        IsLocalMax (salinityPotential β lam θ P) S_b ∧
        IsLocalMin (salinityPotential β lam θ P) S_c) ∧
      (∀ θ : ℝ, θ < p.1 ∨ p.2 < θ →
        ∃! S₀ : ℝ, salinityField β lam θ P S₀ = 0) ∧
      (let S₁ := 2 * p.1 / (3 * lam) -
          Real.sqrt (depressedLinearCoeff β p.1 / (3 * β * lam ^ 2))
       let f : ℝ × ℝ → ℝ := fun q ↦ salinityField β lam q.1 P q.2
       (∀ S : ℝ, salinityField β lam p.1 P S = 0 →
           deriv (salinityField β lam p.1 P) S = 0 → S = S₁) ∧
         ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
           ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Set.Ioo (S₁ - ε) (S₁ + ε)) ∧ θCurve S₁ = p.1 ∧
           deriv θCurve S₁ = 0 ∧ 0 < deriv (deriv θCurve) S₁ ∧
           (∀ θ ∈ Set.Ioo (p.1 - η) p.1, ∀ S ∈ Set.Ioo (S₁ - ε) (S₁ + ε), f (θ, S) ≠ 0) ∧
           (∃ η₀ ∈ Set.Ioo 0 η, ∀ θ ∈ Set.Ioo p.1 (p.1 + η₀),
             ∃ S_a ∈ Set.Ioo (S₁ - ε) S₁, ∃ S_b ∈ Set.Ioo S₁ (S₁ + ε),
               {S ∈ Set.Ioo (S₁ - ε) (S₁ + ε) | f (θ, S) = 0} = {S_a, S_b})) ∧
      (let S₂ := 2 * p.2 / (3 * lam) +
          Real.sqrt (depressedLinearCoeff β p.2 / (3 * β * lam ^ 2))
       let f : ℝ × ℝ → ℝ := fun q ↦ salinityField β lam q.1 P q.2
       (∀ S : ℝ, salinityField β lam p.2 P S = 0 →
           deriv (salinityField β lam p.2 P) S = 0 → S = S₂) ∧
         ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
           ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Set.Ioo (S₂ - ε) (S₂ + ε)) ∧ θCurve S₂ = p.2 ∧
           deriv θCurve S₂ = 0 ∧ deriv (deriv θCurve) S₂ < 0 ∧
           (∀ θ ∈ Set.Ioo p.2 (p.2 + η), ∀ S ∈ Set.Ioo (S₂ - ε) (S₂ + ε), f (θ, S) ≠ 0) ∧
           (∃ η₀ ∈ Set.Ioo 0 η, ∀ θ ∈ Set.Ioo (p.2 - η₀) p.2,
             ∃ S_a ∈ Set.Ioo (S₂ - ε) S₂, ∃ S_b ∈ Set.Ioo S₂ (S₂ + ε),
               {S ∈ Set.Ioo (S₂ - ε) (S₂ + ε) | f (θ, S) = 0} = {S_a, S_b})) := by
  obtain ⟨⟨θ₁, θ₂⟩, ⟨hθ₁, hθ₁₂, hup₁, hlo₂⟩, huniq⟩ := existsUnique_fold_thresholds hβ hlam hP
  have hP_pos : 0 < P := (cuspFlux_pos hβ hlam).trans hP
  have hdisc := salinityDiscriminant_trichotomy_of_thresholds hβ hlam hθ₁ hθ₁₂ hup₁ hlo₂
  have hle0 : ∀ θ ≤ 0, salinityDiscriminant β lam θ P < 0 := fun θ hθ ↦
    salinityDiscriminant_neg_of_nonpos_theta_nonneg_flux hβ hlam hθ hP_pos.le
  have hbist : ∀ θ ∈ Set.Ioo θ₁ θ₂, ∃ S_a S_b S_c : ℝ, S_a < S_b ∧ S_b < S_c ∧
      {S : ℝ | salinityField β lam θ P S = 0} = {S_a, S_b, S_c} ∧
      IsLocalMin (salinityPotential β lam θ P) S_a ∧
      IsLocalMax (salinityPotential β lam θ P) S_b ∧
      IsLocalMin (salinityPotential β lam θ P) S_c := fun θ hθ ↦ by
    obtain ⟨S_a, S_b, S_c, h12, h23, hset, -, -, -, m1, m2, m3⟩ := temperatureHysteresis_bistable
      hβ hlam (((hdisc θ ((cuspTheta_pos hβ).trans (hθ₁.trans hθ.1))).1).mpr hθ)
    exact ⟨S_a, S_b, S_c, h12, h23, hset, m1, m2, m3⟩
  have hmono_ext : ∀ θ : ℝ, θ < θ₁ ∨ θ₂ < θ → ∃! S₀ : ℝ, salinityField β lam θ P S₀ = 0 :=
    fun θ hθ ↦ by
      have hΔ := (le_or_gt θ 0).elim (hle0 θ) fun hpos ↦ ((hdisc θ hpos).2.2).mpr hθ
      obtain ⟨S₀, hS₀_iff, -⟩ := temperatureHysteresis_monostable hβ hlam hΔ
      exact ⟨S₀, (hS₀_iff S₀).mpr rfl, fun S hS ↦ (hS₀_iff S).mp hS⟩
  obtain ⟨huniq₁, ε₁, hε₁, η₁, hη₁, θC₁, hC₁, h0₁, hd1₁, hd2₁, -, hno₁, -, htwo₁, -⟩ :=
    temperatureHysteresis_saddleNode_supercritical hβ hlam hθ₁ hup₁
  obtain ⟨huniq₂, ε₂, hε₂, η₂, hη₂, θC₂, hC₂, h0₂, hd1₂, hd2₂, -, hno₂, -, htwo₂, -⟩ :=
    temperatureHysteresis_saddleNode_subcritical hβ hlam (hθ₁.trans hθ₁₂) hlo₂
  refine ⟨(θ₁, θ₂), ⟨hθ₁, hθ₁₂, hup₁, hlo₂, hdisc, hle0, hbist, hmono_ext,
    ⟨huniq₁, ε₁, hε₁, η₁, hη₁, θC₁, hC₁, h0₁, hd1₁, hd2₁, hno₁, htwo₁⟩,
    ⟨huniq₂, ε₂, hε₂, η₂, hη₂, θC₂, hC₂, h0₂, hd1₂, hd2₂, hno₂, htwo₂⟩⟩, ?_⟩
  rintro ⟨θ₁', θ₂'⟩ ⟨hθ₁', hθ₁₂', hup₁', hlo₂', -⟩
  exact huniq (θ₁', θ₂') ⟨hθ₁', hθ₁₂', hup₁', hlo₂'⟩

/-- Sharp positive-flux criterion for nondegenerate temperature-induced saddle-node bifurcations:
for $\beta > 0$, $\lambda > 0$, and $P > 0$, a positive-temperature saddle-node equilibrium exists
iff $P > P_{\mathrm{cusp}}$. -/
theorem temperature_saddleNode_iff_gt_cuspFlux {β lam P : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hP : 0 < P) :
    (∃ θ > 0, ∃ S : ℝ, salinityField β lam θ P S = 0 ∧
      deriv (salinityField β lam θ P) S = 0 ∧
      deriv (deriv (salinityField β lam θ P)) S ≠ 0) ↔ cuspFlux β lam < P := by
  constructor
  · rintro ⟨θ, -, S, hf0, hd0, hdd_ne⟩
    set c : ℝ := β * lam ^ 2
    set h : ℝ := depressedConstCoeff β lam θ P
    set r : ℝ := depressedLinearCoeff β θ
    set s : ℝ := tschirnhausCoord lam θ S
    have hc : 0 < c := by positivity
    have hf_s : Bifurcation.cuspNormalForm (h / c) (r / c) s = 0 := by
      rw [← Bifurcation.scaledDepressedCubic_eq_zero_iff_cuspNormalForm_eq_zero hc,
        ← salinityField_eq_scaledDepressedCubic β lam θ P S hlam.ne']; exact hf0
    have hd_s : r - 3 * c * s ^ 2 = 0 := by
      rw [← Bifurcation.deriv_scaledDepressedCubic c h r s,
        ← deriv_salinityField_eq_deriv_scaledDepressedCubic β lam θ P S hlam.ne']; exact hd0
    have hΔ0 : salinityDiscriminant β lam θ P = 0 := by
      rw [← scaledCuspDiscriminant_eq_salinityDiscriminant,
        Bifurcation.scaledCuspDiscriminant_eq_cuspDiscriminant,
        Bifurcation.cuspDiscriminant_eq_of_cuspNormalForm_eq_zero hf_s,
        show r / c - 3 * s ^ 2 = 0 by dsimp only [c]; field_simp; linarith]
      ring
    have hne_cusp : (θ, P) ≠ (cuspTheta β, cuspFlux β lam) := fun heq ↦ by
      have hθ_eq : θ = cuspTheta β := congrArg Prod.fst heq
      dsimp only [r] at hd_s
      rw [hθ_eq, depressedLinearCoeff_cuspTheta hβ] at hd_s
      have hs0 : s = 0 := eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp (by linarith : (3 * c) * s ^ 2 = 0)).resolve_left (by positivity))
      have hS_eq : S = 2 * θ / (3 * lam) := by
        rw [← unshiftedSalinity_tschirnhausCoord lam θ S]
        change unshiftedSalinity lam θ s = 2 * θ / (3 * lam)
        rw [hs0, unshiftedSalinity_apply, zero_add]
      apply hdd_ne; rw [deriv_deriv_salinityField, hS_eq]; field_simp; ring
    by_contra hle; push Not at hle
    linarith [salinityDiscriminant_neg_of_nonneg_le_cuspFlux hβ hlam hP.le hle hne_cusp]
  · intro hgt
    obtain ⟨⟨θ₁, _⟩, ⟨hθ₁, -, hup₁, -⟩, -⟩ := existsUnique_fold_thresholds hβ hlam hgt
    rw [upperFoldFlux_apply] at hup₁
    obtain ⟨hr, hf0, hd0, hdd, -⟩ := foldFlux_saddleNode_jets (P := P) hβ hlam hθ₁ (σ := -1)
      (by norm_num) (by linarith) (rfl)
    refine ⟨θ₁, (cuspTheta_pos hβ).trans hθ₁, _, hf0, hd0, ?_⟩
    rw [hdd]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') (sq_pos_of_pos hlam).ne')
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne')

/-- For $\beta > 0$, $\lambda > 0$, and $P > 0$, a degenerate positive-temperature equilibrium
$f = \partial_S f = 0$ (allowing the cubic-degenerate cusp point) exists iff
$P \ge P_{\mathrm{cusp}}$. -/
theorem temperaturesaddle_degenerate_iff_ge_cuspFlux {β lam P : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hP : 0 < P) :
    (∃ θ > 0, ∃ S : ℝ, salinityField β lam θ P S = 0 ∧
      deriv (salinityField β lam θ P) S = 0) ↔ cuspFlux β lam ≤ P := by
  constructor
  · rintro ⟨θ, -, S, hf0, hd0⟩
    by_contra hlt; push Not at hlt
    exact (temperatureHysteresis_subcusp_monostable hβ hlam
      (by rwa [abs_of_pos hP])).2.2.2 θ S ⟨hf0, hd0⟩
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · refine ⟨cuspTheta β, cuspTheta_pos hβ, cuspSalinity β lam, ?_, ?_⟩
      · rw [← depressedSalinityField_tschirnhausCoord hlam.ne',
          tschirnhausCoord_cusp hβ hlam.ne', depressedSalinityField_apply,
          depressedConstCoeff_cusp hβ hlam.ne']; ring
      · rw [deriv_salinityField_eq_deriv_scaledDepressedCubic β lam _ _ _ hlam.ne',
          tschirnhausCoord_cusp hβ hlam.ne', Bifurcation.deriv_scaledDepressedCubic,
          depressedLinearCoeff_cuspTheta hβ]; ring
    · obtain ⟨θ, hθ, S, hf0, hd0, -⟩ :=
        (temperature_saddleNode_iff_gt_cuspFlux hβ hlam hP).mpr hlt
      exact ⟨θ, hθ, S, hf0, hd0⟩

/-- Unconditional existential form of temperature-induced hysteresis: for every $\beta > 0$ and
$\lambda > 0$, there exists $P > 0$ exhibiting the full two-saddle-node hysteresis loop, bistable
interior, and monostable exterior. -/
theorem exists_pos_flux_temperature_hysteresis {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    ∃ P > 0, cuspFlux β lam < P ∧
      ∃! p : ℝ × ℝ, cuspTheta β < p.1 ∧ p.1 < p.2 ∧
        upperFoldFlux β lam p.1 = P ∧ lowerFoldFlux β lam p.2 = P ∧
        (∀ θ > 0,
          (0 < salinityDiscriminant β lam θ P ↔ θ ∈ Set.Ioo p.1 p.2) ∧
          (salinityDiscriminant β lam θ P = 0 ↔ θ = p.1 ∨ θ = p.2) ∧
          (salinityDiscriminant β lam θ P < 0 ↔ θ < p.1 ∨ p.2 < θ)) ∧
        (∀ θ ≤ 0, salinityDiscriminant β lam θ P < 0) ∧
        (∀ θ ∈ Set.Ioo p.1 p.2, ∃ S_a S_b S_c : ℝ, S_a < S_b ∧ S_b < S_c ∧
          {S : ℝ | salinityField β lam θ P S = 0} = {S_a, S_b, S_c} ∧
          IsLocalMin (salinityPotential β lam θ P) S_a ∧
          IsLocalMax (salinityPotential β lam θ P) S_b ∧
          IsLocalMin (salinityPotential β lam θ P) S_c) ∧
        (∀ θ : ℝ, θ < p.1 ∨ p.2 < θ → ∃! S₀ : ℝ, salinityField β lam θ P S₀ = 0) ∧
        (let S₁ := 2 * p.1 / (3 * lam) -
            Real.sqrt (depressedLinearCoeff β p.1 / (3 * β * lam ^ 2))
         let f : ℝ × ℝ → ℝ := fun q ↦ salinityField β lam q.1 P q.2
         (∀ S : ℝ, salinityField β lam p.1 P S = 0 →
             deriv (salinityField β lam p.1 P) S = 0 → S = S₁) ∧
           ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
             ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Set.Ioo (S₁ - ε) (S₁ + ε)) ∧ θCurve S₁ = p.1 ∧
             deriv θCurve S₁ = 0 ∧ 0 < deriv (deriv θCurve) S₁ ∧
             (∀ θ ∈ Set.Ioo (p.1 - η) p.1, ∀ S ∈ Set.Ioo (S₁ - ε) (S₁ + ε), f (θ, S) ≠ 0) ∧
             (∃ η₀ ∈ Set.Ioo 0 η, ∀ θ ∈ Set.Ioo p.1 (p.1 + η₀),
               ∃ S_a ∈ Set.Ioo (S₁ - ε) S₁, ∃ S_b ∈ Set.Ioo S₁ (S₁ + ε),
                 {S ∈ Set.Ioo (S₁ - ε) (S₁ + ε) | f (θ, S) = 0} = {S_a, S_b})) ∧
        (let S₂ := 2 * p.2 / (3 * lam) +
            Real.sqrt (depressedLinearCoeff β p.2 / (3 * β * lam ^ 2))
         let f : ℝ × ℝ → ℝ := fun q ↦ salinityField β lam q.1 P q.2
         (∀ S : ℝ, salinityField β lam p.2 P S = 0 →
             deriv (salinityField β lam p.2 P) S = 0 → S = S₂) ∧
           ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
             ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Set.Ioo (S₂ - ε) (S₂ + ε)) ∧ θCurve S₂ = p.2 ∧
             deriv θCurve S₂ = 0 ∧ deriv (deriv θCurve) S₂ < 0 ∧
             (∀ θ ∈ Set.Ioo p.2 (p.2 + η), ∀ S ∈ Set.Ioo (S₂ - ε) (S₂ + ε), f (θ, S) ≠ 0) ∧
             (∃ η₀ ∈ Set.Ioo 0 η, ∀ θ ∈ Set.Ioo (p.2 - η₀) p.2,
               ∃ S_a ∈ Set.Ioo (S₂ - ε) S₂, ∃ S_b ∈ Set.Ioo S₂ (S₂ + ε),
                 {S ∈ Set.Ioo (S₂ - ε) (S₂ + ε) | f (θ, S) = 0} = {S_a, S_b})) := by
  set P : ℝ := 2 * cuspFlux β lam
  have hcf : 0 < cuspFlux β lam := cuspFlux_pos hβ hlam
  have hP_gt : cuspFlux β lam < P := by linarith
  obtain ⟨⟨θ₁, θ₂⟩, hspec, huniq⟩ := existsUnique_temperature_hysteresis_thresholds hβ hlam hP_gt
  exact ⟨P, by linarith, hP_gt, (θ₁, θ₂), hspec, huniq⟩

/-! ### Section 3: Codimension-two cusp theorem -/

private lemma salinityField_cusp_jacobian (β lam θ₀ P₀ S₀ : ℝ) :
    let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ salinityField β lam q.1.1 q.1.2 q.2
    deriv (fun μ₁ ↦ F ((μ₁, P₀), S₀)) θ₀ *
        deriv (fun μ₂ ↦ deriv (fun x ↦ F ((θ₀, μ₂), x)) S₀) P₀ -
      deriv (fun μ₂ ↦ F ((θ₀, μ₂), S₀)) P₀ *
        deriv (fun μ₁ ↦ deriv (fun x ↦ F ((μ₁, P₀), x)) S₀) θ₀ =
      2 * β * (θ₀ - 2 * lam * S₀) := by
  intro F
  have hPx : deriv (fun μ₂ ↦ deriv (fun x ↦ F ((θ₀, μ₂), x)) S₀) P₀ = 0 := by
    rw [show (fun μ₂ : ℝ ↦ deriv (fun x ↦ F ((θ₀, μ₂), x)) S₀) = fun _ ↦
        -β * θ₀ ^ 2 + 4 * β * lam * S₀ * θ₀ - (1 + 3 * β * lam ^ 2 * S₀ ^ 2) from
      funext fun μ₂ ↦ deriv_salinityField β lam θ₀ μ₂ S₀, deriv_const]
  have hθx : deriv (fun μ₁ ↦ deriv (fun x ↦ F ((μ₁, P₀), x)) S₀) θ₀ =
      -2 * β * θ₀ + 4 * β * lam * S₀ := by
    rw [show (fun μ₁ : ℝ ↦ deriv (fun x ↦ F ((μ₁, P₀), x)) S₀) = fun μ₁ ↦
        -β * μ₁ ^ 2 + 4 * β * lam * S₀ * μ₁ - (1 + 3 * β * lam ^ 2 * S₀ ^ 2) from
      funext fun μ₁ ↦ deriv_salinityField β lam μ₁ P₀ S₀]
    exact (((((hasDerivAt_pow 2 θ₀).const_mul (-β)).add
      ((hasDerivAt_id θ₀).const_mul (4 * β * lam * S₀))).sub
      (hasDerivAt_const θ₀ (1 + 3 * β * lam ^ 2 * S₀ ^ 2))).congr_deriv (by ring)).deriv
  rw [deriv_P_salinityField β lam θ₀ P₀ S₀, hPx, hθx]; ring

/-- Complete classification of all parameter-state triples `(θ, P, S)` satisfying $f = 0$,
$\partial_S f = 0$, and $\partial_S^2 f = 0$ for $\beta > 0$ and $\lambda \neq 0$: they are
precisely $\pm(\theta_{\mathrm{cusp}}, P_{\mathrm{cusp}}, S_c)$. -/
theorem salinityField_cusp_jets_eq_zero_iff {β lam θ P S : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    (salinityField β lam θ P S = 0 ∧ deriv (salinityField β lam θ P) S = 0 ∧
      deriv (deriv (salinityField β lam θ P)) S = 0) ↔
      (θ = cuspTheta β ∧ P = cuspFlux β lam ∧ S = cuspSalinity β lam) ∨
        (θ = -cuspTheta β ∧ P = -cuspFlux β lam ∧ S = -cuspSalinity β lam) := by
  constructor
  · rintro ⟨hf0, hd1, hd2⟩
    rw [deriv_deriv_salinityField] at hd2
    have hlin : 2 * θ = 3 * lam * S := by
      have hz := (mul_eq_zero.mp hd2).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero hβ.ne') hlam)
      linarith
    have hθ_eq : θ = 3 * lam * S / 2 := by linarith
    rw [deriv_salinityField, hθ_eq] at hd1
    have hsqrt : Real.sqrt (3 * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hS_sq : (lam * S) ^ 2 = (2 / Real.sqrt (3 * β)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS_sq with hpos | hneg
    · have hS_val : S = cuspSalinity β lam := by
        rw [cuspSalinity_apply]
        calc S = (lam * S) / lam := by field_simp
        _ = 2 / (lam * Real.sqrt (3 * β)) := by rw [hpos]; ring
      have hθ_val : θ = cuspTheta β := by
        rw [hθ_eq, hS_val, cuspSalinity_eq_two_mul_cuspTheta_div hβ hlam]; field_simp
      have hP_val : P = cuspFlux β lam := by
        rw [hθ_val, hS_val, ← depressedSalinityField_tschirnhausCoord hlam,
          tschirnhausCoord_cusp hβ hlam, depressedSalinityField_apply, depressedConstCoeff_apply,
          depressedLinearCoeff_cuspTheta hβ] at hf0
        rw [cuspFlux_eq_sum hβ hlam]; linarith
      exact Or.inl ⟨hθ_val, hP_val, hS_val⟩
    · have hS_val : S = -cuspSalinity β lam := by
        rw [cuspSalinity_apply]
        calc S = (lam * S) / lam := by field_simp
        _ = -(2 / (lam * Real.sqrt (3 * β))) := by rw [hneg]; ring
      have hθ_val : θ = -cuspTheta β := by
        rw [hθ_eq, hS_val, cuspSalinity_eq_two_mul_cuspTheta_div hβ hlam]; field_simp
      have hP_val : P = -cuspFlux β lam := by
        rw [hθ_val, hS_val, show P = -(-P) by ring, salinityField_neg, neg_eq_zero,
          ← depressedSalinityField_tschirnhausCoord hlam, tschirnhausCoord_cusp hβ hlam,
          depressedSalinityField_apply, depressedConstCoeff_apply,
          depressedLinearCoeff_cuspTheta hβ] at hf0
        rw [cuspFlux_eq_sum hβ hlam]; linarith
      exact Or.inr ⟨hθ_val, hP_val, hS_val⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩
      · rw [← depressedSalinityField_tschirnhausCoord hlam, tschirnhausCoord_cusp hβ hlam,
          depressedSalinityField_apply, depressedConstCoeff_cusp hβ hlam]; ring
      · rw [deriv_salinityField_eq_deriv_scaledDepressedCubic β lam _ _ _ hlam,
          tschirnhausCoord_cusp hβ hlam, Bifurcation.deriv_scaledDepressedCubic,
          depressedLinearCoeff_cuspTheta hβ]; ring
      · rw [deriv_deriv_salinityField, cuspSalinity_eq_two_mul_cuspTheta_div hβ hlam]
        field_simp; ring
    · refine ⟨?_, ?_, ?_⟩
      · rw [salinityField_neg, neg_eq_zero, ← depressedSalinityField_tschirnhausCoord hlam,
          tschirnhausCoord_cusp hβ hlam, depressedSalinityField_apply,
          depressedConstCoeff_cusp hβ hlam]; ring
      · rw [deriv_salinityField, cuspSalinity_eq_two_mul_cuspTheta_div hβ hlam,
          show -β * (-cuspTheta β) ^ 2 +
              4 * β * lam * -(2 * cuspTheta β / (3 * lam)) * -cuspTheta β -
              (1 + 3 * β * lam ^ 2 * (-(2 * cuspTheta β / (3 * lam))) ^ 2) =
            β * cuspTheta β ^ 2 / 3 - 1 by field_simp; ring, cuspTheta_sq hβ]
        field_simp; ring
      · rw [deriv_deriv_salinityField, cuspSalinity_eq_two_mul_cuspTheta_div hβ hlam]
        field_simp; ring

/-- Positive-branch codimension-two cusp singularity verification:
for $\beta > 0$ and $\lambda \neq 0$, `(fun q : (ℝ × ℝ) × ℝ ↦ salinityField β lam q.1.1 q.1.2 q.2)`
satisfies `Bifurcation.IsCuspSingularityAt` at `(cuspTheta β, cuspFlux β lam)` and
`cuspSalinity β lam`. -/
theorem isCuspSingularityAt_salinityField_cusp {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    Bifurcation.IsCuspSingularityAt
      (fun q : (ℝ × ℝ) × ℝ ↦ salinityField β lam q.1.1 q.1.2 q.2)
      (cuspTheta β, cuspFlux β lam) (cuspSalinity β lam) := by
  obtain ⟨hf0, hd1, hd2⟩ := (salinityField_cusp_jets_eq_zero_iff hβ hlam).mpr
    (Or.inl ⟨rfl, rfl, rfl⟩)
  rw [Bifurcation.isCuspSingularityAt_iff]
  refine ⟨hf0, hd1, hd2, ?_, ?_⟩
  · change deriv (deriv (deriv (salinityField β lam (cuspTheta β) (cuspFlux β lam))))
        (cuspSalinity β lam) ≠ 0
    rw [deriv_deriv_deriv_salinityField]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') (pow_ne_zero 2 hlam)
  · rw [salinityField_cusp_jacobian, cuspSalinity_eq_two_mul_cuspTheta_div hβ hlam,
      show 2 * β * (cuspTheta β - 2 * lam * (2 * cuspTheta β / (3 * lam))) =
        -(2 / 3) * β * cuspTheta β by field_simp; ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') (cuspTheta_pos hβ).ne'

/-- Negative-branch codimension-two cusp singularity verification under odd equivariance at
`(-cuspTheta β, -cuspFlux β lam)` and `-cuspSalinity β lam`. -/
theorem isCuspSingularityAt_salinityField_neg_cusp {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    Bifurcation.IsCuspSingularityAt
      (fun q : (ℝ × ℝ) × ℝ ↦ salinityField β lam q.1.1 q.1.2 q.2)
      (-cuspTheta β, -cuspFlux β lam) (-cuspSalinity β lam) := by
  obtain ⟨hf0, hd1, hd2⟩ := (salinityField_cusp_jets_eq_zero_iff hβ hlam).mpr
    (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [Bifurcation.isCuspSingularityAt_iff]
  refine ⟨hf0, hd1, hd2, ?_, ?_⟩
  · change deriv (deriv (deriv (salinityField β lam (-cuspTheta β) (-cuspFlux β lam))))
        (-cuspSalinity β lam) ≠ 0
    rw [deriv_deriv_deriv_salinityField]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') (pow_ne_zero 2 hlam)
  · rw [salinityField_cusp_jacobian, cuspSalinity_eq_two_mul_cuspTheta_div hβ hlam,
      show 2 * β * (-cuspTheta β - 2 * lam * -(2 * cuspTheta β / (3 * lam))) =
        2 / 3 * β * cuspTheta β by field_simp; ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') (cuspTheta_pos hβ).ne'

/-- Uniqueness of the physical cusp point: for $\beta > 0$ and
$\lambda > 0$, $(\theta_{\mathrm{cusp}}, P_{\mathrm{cusp}})$ is the unique parameter pair
$(\theta, P)$ with $\theta > 0$ (and likewise unique with $P > 0$) admitting an equilibrium $S$
with vanishing first and second state derivatives, and $S = S_c$ uniquely at that point. -/
theorem existsUnique_pos_cusp_parameter {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    (∃! p : ℝ × ℝ, 0 < p.1 ∧ ∃ S : ℝ,
      salinityField β lam p.1 p.2 S = 0 ∧ deriv (salinityField β lam p.1 p.2) S = 0 ∧
        deriv (deriv (salinityField β lam p.1 p.2)) S = 0) ∧
    (∃! p : ℝ × ℝ, 0 < p.2 ∧ ∃ S : ℝ,
      salinityField β lam p.1 p.2 S = 0 ∧ deriv (salinityField β lam p.1 p.2) S = 0 ∧
        deriv (deriv (salinityField β lam p.1 p.2)) S = 0) ∧
    (∀ θ P S : ℝ, 0 < θ → salinityField β lam θ P S = 0 →
      deriv (salinityField β lam θ P) S = 0 → deriv (deriv (salinityField β lam θ P)) S = 0 →
      θ = cuspTheta β ∧ P = cuspFlux β lam ∧ S = cuspSalinity β lam) ∧
    (∀ θ P S : ℝ, 0 < P → salinityField β lam θ P S = 0 →
      deriv (salinityField β lam θ P) S = 0 → deriv (deriv (salinityField β lam θ P)) S = 0 →
      θ = cuspTheta β ∧ P = cuspFlux β lam ∧ S = cuspSalinity β lam) := by
  have hjets_pos : ∀ θ P S : ℝ, 0 < θ → salinityField β lam θ P S = 0 →
      deriv (salinityField β lam θ P) S = 0 → deriv (deriv (salinityField β lam θ P)) S = 0 →
      θ = cuspTheta β ∧ P = cuspFlux β lam ∧ S = cuspSalinity β lam :=
    fun θ P S hθ hf0 hd1 hd2 ↦
      ((salinityField_cusp_jets_eq_zero_iff hβ hlam.ne').mp ⟨hf0, hd1, hd2⟩).elim id
        fun h2 ↦ by linarith [h2.1, cuspTheta_pos hβ]
  have hjets_flux : ∀ θ P S : ℝ, 0 < P → salinityField β lam θ P S = 0 →
      deriv (salinityField β lam θ P) S = 0 → deriv (deriv (salinityField β lam θ P)) S = 0 →
      θ = cuspTheta β ∧ P = cuspFlux β lam ∧ S = cuspSalinity β lam :=
    fun θ P S hP hf0 hd1 hd2 ↦
      ((salinityField_cusp_jets_eq_zero_iff hβ hlam.ne').mp ⟨hf0, hd1, hd2⟩).elim id
        fun h2 ↦ by linarith [h2.2.1, cuspFlux_pos hβ hlam]
  have hex_cusp := (salinityField_cusp_jets_eq_zero_iff hβ hlam.ne').mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  refine ⟨⟨(cuspTheta β, cuspFlux β lam), ⟨cuspTheta_pos hβ, cuspSalinity β lam, hex_cusp⟩,
      fun ⟨θ, P⟩ ⟨hθ, S, hf0, hd1, hd2⟩ ↦ by
        obtain ⟨rfl, rfl, -⟩ := hjets_pos θ P S hθ hf0 hd1 hd2; rfl⟩,
    ⟨(cuspTheta β, cuspFlux β lam), ⟨cuspFlux_pos hβ hlam, cuspSalinity β lam, hex_cusp⟩,
      fun ⟨θ, P⟩ ⟨hP, S, hf0, hd1, hd2⟩ ↦ by
        obtain ⟨rfl, rfl, -⟩ := hjets_flux θ P S hP hf0 hd1 hd2; rfl⟩,
    hjets_pos, hjets_flux⟩

/-- Full $\mathbb{R}^2$ symmetry classification of cusp-singularity parameters: the set of
parameter pairs `(θ, P)` admitting a `Bifurcation.IsCuspSingularityAt` equilibrium of
`salinityField` is precisely `{(cuspTheta β, cuspFlux β lam), (-cuspTheta β, -cuspFlux β lam)}`. -/
theorem cusp_parameter_set_eq_pair {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    {p : ℝ × ℝ | ∃ S : ℝ, Bifurcation.IsCuspSingularityAt
      (fun q : (ℝ × ℝ) × ℝ ↦ salinityField β lam q.1.1 q.1.2 q.2) p S} =
      {(cuspTheta β, cuspFlux β lam), (-cuspTheta β, -cuspFlux β lam)} := by
  ext ⟨θ, P⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hcusp⟩
    rw [Bifurcation.isCuspSingularityAt_iff] at hcusp
    rcases (salinityField_cusp_jets_eq_zero_iff hβ hlam).mp
        ⟨hcusp.1, hcusp.2.1, hcusp.2.2.1⟩ with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨cuspSalinity β lam, isCuspSingularityAt_salinityField_cusp hβ hlam⟩
    · exact ⟨-cuspSalinity β lam, isCuspSingularityAt_salinityField_neg_cusp hβ hlam⟩

/-- Boundary separation theorem: `(cuspTheta β, cuspFlux β lam)` is
the unique meeting point of the lower and upper fold curves on $[\theta_{\mathrm{cusp}}, \infty)$
and separates monotonic stability ($0 < P \le P_{\mathrm{cusp}}$) from hysteresis
($P > P_{\mathrm{cusp}}$). -/
theorem cusp_point_boundary_separation {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    {θ : ℝ | cuspTheta β ≤ θ ∧ lowerFoldFlux β lam θ = upperFoldFlux β lam θ} =
      {cuspTheta β} ∧
    lowerFoldFlux β lam (cuspTheta β) = cuspFlux β lam ∧
    upperFoldFlux β lam (cuspTheta β) = cuspFlux β lam ∧
    (∀ P : ℝ, 0 < P → P ≤ cuspFlux β lam →
      (∀ θ : ℝ, (θ, P) ≠ (cuspTheta β, cuspFlux β lam) →
        salinityDiscriminant β lam θ P < 0 ∧
        (∃! S : ℝ, salinityField β lam θ P S = 0) ∧
        (∀ S : ℝ, salinityField β lam θ P S = 0 → deriv (salinityField β lam θ P) S < 0)) ∧
      (P < cuspFlux β lam → ∀ θ S : ℝ,
        ¬ (salinityField β lam θ P S = 0 ∧ deriv (salinityField β lam θ P) S = 0))) ∧
    (∀ P : ℝ, cuspFlux β lam < P →
      ∃ θ₁ θ₂ : ℝ, cuspTheta β < θ₁ ∧ θ₁ < θ₂ ∧
        upperFoldFlux β lam θ₁ = P ∧ lowerFoldFlux β lam θ₂ = P ∧
        (∀ θ ∈ Set.Ioo θ₁ θ₂, 0 < salinityDiscriminant β lam θ P)) := by
  refine ⟨?_, lowerFoldFlux_cuspTheta hβ hlam.ne', upperFoldFlux_cuspTheta hβ hlam.ne', ?_, ?_⟩
  · ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hθ, heq⟩
      rw [lowerFoldFlux_apply, upperFoldFlux_apply] at heq
      have hdiv : 2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 /
          (3 * lam * Real.sqrt (3 * β)) = 0 := by linarith
      have hden : 3 * lam * Real.sqrt (3 * β) ≠ 0 :=
        (mul_pos (mul_pos (by norm_num) hlam) (Real.sqrt_pos.mpr (by positivity))).ne'
      have hnum : Real.sqrt (depressedLinearCoeff β θ) ^ 3 = 0 := by
        have hz := (div_eq_zero_iff.mp hdiv).resolve_right hden; linarith
      have hr0 : depressedLinearCoeff β θ = 0 := le_antisymm
        ((Real.sqrt_eq_zero').mp (eq_zero_of_pow_eq_zero hnum))
        ((cuspTheta_le_abs_iff_depressedLinearCoeff_nonneg hβ θ).mp
          (by rwa [abs_of_nonneg ((cuspTheta_pos hβ).le.trans hθ)]))
      rw [depressedLinearCoeff_apply] at hr0
      have hsq : θ ^ 2 = cuspTheta β ^ 2 := by rw [cuspTheta_sq hβ]; field_simp; linarith
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun hneg ↦ by
        linarith [cuspTheta_pos hβ]
    · rintro rfl
      exact ⟨le_refl _, (lowerFoldFlux_cuspTheta hβ hlam.ne').trans
        (upperFoldFlux_cuspTheta hβ hlam.ne').symm⟩
  · intro P hP_pos hP_le
    refine ⟨fun θ hne ↦ ?_, fun hP_lt ↦
      (temperatureHysteresis_subcusp_monostable hβ hlam (by rwa [abs_of_pos hP_pos])).2.2.2⟩
    have hΔ := salinityDiscriminant_neg_of_nonneg_le_cuspFlux hβ hlam hP_pos.le hP_le hne
    obtain ⟨S₀, hS₀_iff, hd₀, -⟩ := temperatureHysteresis_monostable hβ hlam hΔ
    exact ⟨hΔ, ⟨S₀, (hS₀_iff S₀).mpr rfl, fun S hS ↦ (hS₀_iff S).mp hS⟩,
      fun S hS ↦ by rwa [(hS₀_iff S).mp hS]⟩
  · intro P hP
    obtain ⟨⟨θ₁, θ₂⟩, ⟨hθ₁, hθ₁₂, hup₁, hlo₂, hdisc, -⟩, -⟩ :=
      existsUnique_temperature_hysteresis_thresholds hβ hlam hP
    exact ⟨θ₁, θ₂, hθ₁, hθ₁₂, hup₁, hlo₂, fun θ hθ ↦
      ((hdisc θ ((cuspTheta_pos hβ).trans (hθ₁.trans hθ.1))).1).mpr hθ⟩

/-- Depressed-cubic codimension-two cusp singularity verification (`\label{thm: cusp theorem}`,
`\eqref{eqn: depressed cubic salinity dynamics}`): for $\beta > 0$ and $\lambda \neq 0$,
`depressedSalinityField` satisfies `Bifurcation.IsCuspSingularityAt` at
`(cuspTheta β, cuspFlux β lam)` and $s = 0$. -/
theorem isCuspSingularityAt_depressedSalinityField_cusp {β lam : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) :
    Bifurcation.IsCuspSingularityAt
      (fun q : (ℝ × ℝ) × ℝ ↦ depressedSalinityField β lam q.1.1 q.1.2 q.2)
      (cuspTheta β, cuspFlux β lam) 0 := by
  have hsc : depressedSalinityField β lam (cuspTheta β) (cuspFlux β lam) =
      Bifurcation.scaledDepressedCubic (β * lam ^ 2)
        (depressedConstCoeff β lam (cuspTheta β) (cuspFlux β lam))
        (depressedLinearCoeff β (cuspTheta β)) :=
    funext fun s ↦ by rw [depressedSalinityField_apply, Bifurcation.scaledDepressedCubic_apply]
  have hdP : deriv (fun μ₂ ↦ depressedSalinityField β lam (cuspTheta β) μ₂ 0)
      (cuspFlux β lam) = 1 := by
    have hfun : (fun μ₂ ↦ depressedSalinityField β lam (cuspTheta β) μ₂ 0) =
        fun μ₂ ↦ μ₂ - cuspFlux β lam := by
      ext μ₂
      simp only [depressedSalinityField_apply, depressedConstCoeff_apply, cuspFlux_eq_sum hβ hlam]
      ring
    rw [hfun]
    exact ((hasDerivAt_id (cuspFlux β lam)).sub_const (cuspFlux β lam)).deriv
  have hdPx : deriv (fun μ₂ ↦ deriv (depressedSalinityField β lam (cuspTheta β) μ₂) 0)
      (cuspFlux β lam) = 0 := by
    rw [show (fun μ₂ : ℝ ↦ deriv (depressedSalinityField β lam (cuspTheta β) μ₂) 0) =
      fun _ ↦ depressedLinearCoeff β (cuspTheta β) from
      funext fun μ₂ ↦ by rw [deriv_depressedSalinityField]; ring, deriv_const]
  have hdθx : deriv (fun μ₁ ↦ deriv (depressedSalinityField β lam μ₁ (cuspFlux β lam)) 0)
      (cuspTheta β) = 2 / 3 * β * cuspTheta β :=
    ((((hasDerivAt_pow 2 (cuspTheta β)).const_mul (β / 3)).sub_const 1).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun μ₁ ↦ by
        rw [deriv_depressedSalinityField, depressedLinearCoeff_apply]; ring) |>.deriv
  rw [Bifurcation.isCuspSingularityAt_iff]
  refine ⟨by rw [depressedSalinityField_apply, depressedConstCoeff_cusp hβ hlam]; ring,
    by rw [deriv_depressedSalinityField, depressedLinearCoeff_cuspTheta hβ]; ring,
    by rw [deriv_deriv_depressedSalinityField]; ring, ?_, ?_⟩
  · change deriv (deriv (deriv (depressedSalinityField β lam (cuspTheta β) (cuspFlux β lam))))
        0 ≠ 0
    have hd3 := Bifurcation.deriv_deriv_deriv_scaledDepressedCubic (β * lam ^ 2)
      (depressedConstCoeff β lam (cuspTheta β) (cuspFlux β lam))
      (depressedLinearCoeff β (cuspTheta β)) 0
    rw [hsc, hd3]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hβ.ne' (pow_ne_zero 2 hlam))
  · rw [hdP, hdPx, hdθx, mul_zero, zero_sub, one_mul, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') (cuspTheta_pos hβ).ne'

/-- Local $C^2$ cuspidal fold-locus curve around `(cuspTheta β, cuspFlux β lam)` and
`cuspSalinity β lam`, obtained by applying
`Bifurcation.exists_cusp_fold_curve` to `salinityField`. -/
theorem exists_cusp_fold_curve_salinityField {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ U_P : Set (ℝ × ℝ), IsOpen U_P ∧
      (cuspTheta β, cuspFlux β lam) ∈ U_P ∧ ∃ pCurve : ℝ → ℝ × ℝ,
      ContDiffOn ℝ 2 pCurve (Set.Ioo (cuspSalinity β lam - ε) (cuspSalinity β lam + ε)) ∧
      pCurve (cuspSalinity β lam) = (cuspTheta β, cuspFlux β lam) ∧
      (∀ S ∈ Set.Ioo (cuspSalinity β lam - ε) (cuspSalinity β lam + ε), pCurve S ∈ U_P) ∧
      (∀ p ∈ U_P, ∀ S ∈ Set.Ioo (cuspSalinity β lam - ε) (cuspSalinity β lam + ε),
        (salinityField β lam p.1 p.2 S = 0 ∧ deriv (salinityField β lam p.1 p.2) S = 0) ↔
          p = pCurve S) ∧
      deriv pCurve (cuspSalinity β lam) = (0, 0) ∧
      deriv (deriv pCurve) (cuspSalinity β lam) ≠ (0, 0) := by
  obtain ⟨ε, hε, U_P, hU_P, hp₀, -, pCurve, hpC_c2, hpC_0, hpC_mem, hpC_iff, hd1, hd2⟩ :=
    Bifurcation.exists_cusp_fold_curve isOpen_univ (Set.mem_univ _)
      ((contDiff_salinityField_uncurry β lam).of_le le_top).contDiffOn
      (isCuspSingularityAt_salinityField_cusp hβ hlam)
  exact ⟨ε, hε, U_P, hU_P, hp₀, pCurve, hpC_c2, hpC_0, hpC_mem, hpC_iff, hd1, hd2⟩

/-- For $\beta > 0$ and $\lambda > 0$, the bistable freshwater-forcing width
$P_+(\theta) - P_-(\theta)$ vanishes at $\theta_{\mathrm{cusp}}$ and is strictly increasing on
$[\theta_{\mathrm{cusp}}, \infty)$ (equivalently, decreasing $\theta$ toward
$\theta_{\mathrm{cusp}}$ narrows the bistable $P$-range to zero). -/
theorem foldFlux_width_strictMonoOn {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    upperFoldFlux β lam (cuspTheta β) - lowerFoldFlux β lam (cuspTheta β) = 0 ∧
      StrictMonoOn (fun θ ↦ upperFoldFlux β lam θ - lowerFoldFlux β lam θ)
        (Set.Ici (cuspTheta β)) := by
  refine ⟨by rw [upperFoldFlux_cuspTheta hβ hlam.ne', lowerFoldFlux_cuspTheta hβ hlam.ne',
    sub_self], fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ ?_⟩
  rw [Set.mem_Ici] at hθ₁
  have hwidth (θ : ℝ) : upperFoldFlux β lam θ - lowerFoldFlux β lam θ =
      4 / (3 * lam * Real.sqrt (3 * β)) * Real.sqrt (depressedLinearCoeff β θ) ^ 3 := by
    rw [upperFoldFlux_apply, lowerFoldFlux_apply]; ring
  have hr₁ : 0 ≤ depressedLinearCoeff β θ₁ :=
    (cuspTheta_le_abs_iff_depressedLinearCoeff_nonneg hβ θ₁).mp
      (by rwa [abs_of_nonneg ((cuspTheta_pos hβ).le.trans hθ₁)])
  have hr_lt : depressedLinearCoeff β θ₁ < depressedLinearCoeff β θ₂ := by
    rw [depressedLinearCoeff_apply, depressedLinearCoeff_apply]
    exact sub_lt_sub_right
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith [cuspTheta_pos hβ]) hβ)
        (by norm_num)) 1
  dsimp only; rw [hwidth θ₁, hwidth θ₂]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (Real.sqrt_lt_sqrt hr₁ hr_lt) (Real.sqrt_nonneg _) (by norm_num))
    (by positivity)

/-! ### Section 4: Cessi (1994) quantitative ocean benchmark -/

/-- Cessi (1994) redimensionalized advective coefficient $\beta = 31 / 2000$ (giving
$\mu^2 = \beta \theta^2 = 6.2$ at $\theta = 20^\circ\mathrm{C}$). -/
def cessiBeta : ℝ := 31 / 2000

lemma cessiBeta_def : cessiBeta = 31 / 2000 := by rfl

@[simp, grind =] lemma cessiBeta_apply : cessiBeta = 31 / 2000 := by rfl

/-- Cessi (1994) haline-to-thermal contraction ratio $\lambda = 9 / 2$. -/
def cessiLambda : ℝ := 9 / 2

lemma cessiLambda_def : cessiLambda = 9 / 2 := by rfl

@[simp, grind =] lemma cessiLambda_apply : cessiLambda = 9 / 2 := by rfl

private lemma cessi_disc_eq (θ P : ℝ) :
    salinityDiscriminant cessiBeta cessiLambda θ P =
      4 * (((31 / 2000) * θ ^ 2 / 3 - 1) / ((31 / 2000) * (9 / 2) ^ 2)) ^ 3 -
        27 * ((P - 2 * θ / (3 * (9 / 2)) -
          2 * (31 / 2000) * θ ^ 3 / (27 * (9 / 2))) / ((31 / 2000) * (9 / 2) ^ 2)) ^ 2 := by
  simp only [salinityDiscriminant_apply, depressedLinearCoeff_apply, depressedConstCoeff_apply,
    cessiBeta_apply, cessiLambda_apply]

/-- Quantitative Cessi (1994) ocean circulation benchmark (`ex_article.tex`):
at $\beta = 31/2000$ and $\lambda = 9/2$ ($\mu^2 = 6.2$ at $\theta = 20$), one has
$P_{\mathrm{cusp}} < 4.89$; for $P = 4.89$, the unique saddle-node hysteresis thresholds satisfy
$18.6 < \theta_1 < 18.7$ and $22.7 < \theta_2 < 22.8$ (so $(\theta_1, \theta_2) \subseteq
(18.6, 22.8)$), $\theta = 20$ is bistable with three equilibria and two potential wells, and
$\theta = 17$ is monostable; at $\theta = 20$, $P = 4.98$ is bistable and $P = 5.89$ is
monostable. -/
theorem cessi_ocean_benchmark :
    cessiBeta * 20 ^ 2 = 31 / 5 ∧
      cuspFlux cessiBeta cessiLambda < 489 / 100 ∧
      (∃! p : ℝ × ℝ, cuspTheta cessiBeta < p.1 ∧ p.1 < p.2 ∧
        upperFoldFlux cessiBeta cessiLambda p.1 = 489 / 100 ∧
        lowerFoldFlux cessiBeta cessiLambda p.2 = 489 / 100 ∧
        186 / 10 < p.1 ∧ p.1 < 187 / 10 ∧
        227 / 10 < p.2 ∧ p.2 < 228 / 10 ∧
        Set.Ioo p.1 p.2 ⊆ Set.Ioo (186 / 10) (228 / 10)) ∧
      0 < salinityDiscriminant cessiBeta cessiLambda 20 (489 / 100) ∧
      (∃ S_a S_b S_c : ℝ, S_a < S_b ∧ S_b < S_c ∧
        {S : ℝ | salinityField cessiBeta cessiLambda 20 (489 / 100) S = 0} = {S_a, S_b, S_c} ∧
        IsLocalMin (salinityPotential cessiBeta cessiLambda 20 (489 / 100)) S_a ∧
        IsLocalMax (salinityPotential cessiBeta cessiLambda 20 (489 / 100)) S_b ∧
        IsLocalMin (salinityPotential cessiBeta cessiLambda 20 (489 / 100)) S_c) ∧
      salinityDiscriminant cessiBeta cessiLambda 17 (489 / 100) < 0 ∧
      (∃! S₀ : ℝ, salinityField cessiBeta cessiLambda 17 (489 / 100) S₀ = 0) ∧
      0 < salinityDiscriminant cessiBeta cessiLambda 20 (498 / 100) ∧
      salinityDiscriminant cessiBeta cessiLambda 20 (589 / 100) < 0 := by
  have hβ : 0 < cessiBeta := by rw [cessiBeta_apply]; norm_num
  have hlam : 0 < cessiLambda := by rw [cessiLambda_apply]; norm_num
  have hcusp : cuspFlux cessiBeta cessiLambda < 489 / 100 := by
    rw [cuspFlux_apply, cessiBeta_apply, cessiLambda_apply]
    have hsqrt_gt : (1 / 8 : ℝ) < Real.sqrt (3 * (31 / 2000)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_div_of_pos_left (by norm_num) (by positivity)
      (mul_lt_mul_of_pos_left hsqrt_gt (by norm_num))).trans (by norm_num)
  have h186 : salinityDiscriminant cessiBeta cessiLambda (186 / 10) (489 / 100) < 0 := by
    rw [cessi_disc_eq]; norm_num
  have h187 : 0 < salinityDiscriminant cessiBeta cessiLambda (187 / 10) (489 / 100) := by
    rw [cessi_disc_eq]; norm_num
  have h227 : 0 < salinityDiscriminant cessiBeta cessiLambda (227 / 10) (489 / 100) := by
    rw [cessi_disc_eq]; norm_num
  have h228 : salinityDiscriminant cessiBeta cessiLambda (228 / 10) (489 / 100) < 0 := by
    rw [cessi_disc_eq]; norm_num
  have h20_489 : 0 < salinityDiscriminant cessiBeta cessiLambda 20 (489 / 100) := by
    rw [cessi_disc_eq]; norm_num
  have h17_489 : salinityDiscriminant cessiBeta cessiLambda 17 (489 / 100) < 0 := by
    rw [cessi_disc_eq]; norm_num
  have h20_498 : 0 < salinityDiscriminant cessiBeta cessiLambda 20 (498 / 100) := by
    rw [cessi_disc_eq]; norm_num
  have h20_589 : salinityDiscriminant cessiBeta cessiLambda 20 (589 / 100) < 0 := by
    rw [cessi_disc_eq]; norm_num
  obtain ⟨⟨θ₁, θ₂⟩, ⟨hθ₁, hθ₁₂, hup₁, hlo₂, hdisc, -⟩, -⟩ :=
    existsUnique_temperature_hysteresis_thresholds hβ hlam hcusp
  obtain ⟨_, _, huniq_fold⟩ := existsUnique_fold_thresholds hβ hlam hcusp
  have hmem_187 := ((hdisc (187 / 10) (by norm_num)).1).mp h187
  have hmem_227 := ((hdisc (227 / 10) (by norm_num)).1).mp h227
  have hθ₁_gt : (186 / 10 : ℝ) < θ₁ :=
    (((hdisc (186 / 10) (by norm_num)).2.2).mp h186).elim id fun h ↦ by linarith [hmem_187.2]
  have hθ₂_lt : θ₂ < (228 / 10 : ℝ) :=
    (((hdisc (228 / 10) (by norm_num)).2.2).mp h228).elim (fun h ↦ by linarith [hmem_187.1]) id
  obtain ⟨S_a, S_b, S_c, h12, h23, hset, -, -, -, m1, m2, m3⟩ :=
    temperatureHysteresis_bistable hβ hlam h20_489
  obtain ⟨S₀, hS₀_iff, -⟩ := temperatureHysteresis_monostable hβ hlam h17_489
  refine ⟨by rw [cessiBeta_apply]; norm_num, hcusp,
    ⟨(θ₁, θ₂), ⟨hθ₁, hθ₁₂, hup₁, hlo₂, hθ₁_gt, hmem_187.1, hmem_227.2, hθ₂_lt,
      fun θ hθ ↦ ⟨hθ₁_gt.trans hθ.1, hθ.2.trans hθ₂_lt⟩⟩,
      fun ⟨θ₁', θ₂'⟩ ⟨hθ₁', hθ₁₂', hup₁', hlo₂', _⟩ ↦
        (huniq_fold (θ₁', θ₂') ⟨hθ₁', hθ₁₂', hup₁', hlo₂'⟩).trans
          (huniq_fold (θ₁, θ₂) ⟨hθ₁, hθ₁₂, hup₁, hlo₂⟩).symm⟩,
    h20_489, ⟨S_a, S_b, S_c, h12, h23, hset, m1, m2, m3⟩, h17_489,
    ⟨S₀, (hS₀_iff S₀).mpr rfl, fun S hS ↦ (hS₀_iff S).mp hS⟩, h20_498, h20_589⟩

end Papers.arxiv_2602_11542
end
end
