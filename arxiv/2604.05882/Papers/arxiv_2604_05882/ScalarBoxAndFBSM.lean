module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Shuo Wang, "Lecture Note for Bounded
   Controls in Continuous-Time and Control of Several Variables", arXiv:2604.05882,
   https://arxiv.org/abs/2604.05882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2604_05882.Defs

import PaperLib.Optimization.Control.BoxSwitching
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Box Constraints, Worked Example, Projected FBSM, and Normal Cones

Formalization of Sections 1.3–1.6 and 1.8–1.9 of Louis Shuo Wang's lecture note
*Lecture Note for Bounded Controls in Continuous-Time and Control of Several Variables*
(`arXiv:2604.05882`, `ch8.tex:150-498`):

1. **One-sided variational derivation (§1.3)**: pointwise `ComplementaryMax` from one-sided bump
   variations `u* + ε h` and the equivalence bridge to `box_variational_iff_switching_ae`.
2. **Projection formula (§1.4, Proposition 1)**: characterization of maximizers of
   `u ↦ Ψ + β u - (ρ / 2) u ^ 2` on `[a, b]` as `clampInterval a b (β / ρ)`.
3. **Bang-bang & singular arcs (§1.5)**: affine Hamiltonian optimality and switching functions.
4. **Worked example & Figure 1 (`fig:bound-interior-bound`, §1.6)**: linear dynamics
   `x' = a x + b u`, closed-form adjoint `λ`, global optimality & a.e. uniqueness over
   `IsAdmissibleProcess` and `IsPiecewiseAdmissibleProcess`, and three-phase switching structure.
5. **Projected & damped FBSM (§1.8)**: fixed-point equivalence, pointwise maximization, and Banach
   convergence on `Icc t₀ t₁ →ᵇ ℝ`.
6. **Multi-input normal cones & Figure 2 (`fig:normal-cone`, §1.9)**: Fermat inclusion, concave
   converse, box decoupling via `normalCone_productSet`, and the four Figure 2 regimes.

## Source correspondence

- `ch8.tex:150-190` (§1.3): `complementaryMax_of_oneSided_variational`,
  `signConditionsMax_of_oneSided_variational`,
  `complementaryMax_of_oneSided_variational_continuousOn`,
  `ae_complementaryMax_iff_box_variational`, `complementaryMax_continuousOn_of_box_variational`.
- `ch8.tex:191-224` (§1.4): `strictConcaveOn_quadHamiltonian`, `quadHamiltonian_add_sq_le`,
  `isMaxOn_quadHamiltonian`, `eq_clampInterval_of_isMaxOn_quadHamiltonian`,
  `isMaxOn_quadHamiltonian_iff`, `quadHamiltonian_maximizer_three_regimes`,
  `complementaryMax_quadHamiltonian_maximizer`.
- `ch8.tex:226-250` (§1.5): `isMaxOn_affineHamiltonian_iff`,
  `mem_Icc_and_isMaxOn_affineHamiltonian_iff`, `eq_ite_of_isMaxOn_affineHamiltonian`,
  `isMaxOn_affineHamiltonian_singular`, `signConditionsMax_of_isMaxOn_affineHamiltonian`.
- `ch8.tex:251-356` (§1.6, `fig:bound-interior-bound`): `workedExampleDynamics`,
  `workedExampleRunningCost`, `workedExampleHamiltonian`, `workedExampleAdjoint`,
  `workedExampleOptControl`, `workedExampleOptState`, `hasDerivAt_workedExampleAdjoint`,
  `workedExample_bolzaCost_gap`, `workedExample_global_optimality_and_ae_unique`,
  `workedExample_global_optimality_via_pontryagin`,
  `workedExample_bound_interior_bound_partition`, `fig1IdealControl`, `fig1ClampedControl`,
  `fig1SwitchTime`, `fig1_bound_interior_bound_structure`.
- `ch8.tex:381-426` (§1.8): `dampedFBSM`, `dampedFBSM_fixedPoint_iff`,
  `dampedFBSM_contractive_convergence`, `boxControlBand`, `projectedBoxControlUpdate`,
  `projectedFBSM_fixedPoint_isMaxOn`, `projectedFBSM_damped_convergence`.
- `ch8.tex:427-498` (§1.9, `fig:normal-cone`): `gradient_mem_normalCone_of_isMaxOn`,
  `isMaxOn_of_gradient_mem_normalCone_of_concaveOn`,
  `isMaxOn_iff_gradient_mem_normalCone_of_concaveOn`, `boxSet`, `mem_normalCone_boxSet_iff`,
  `mem_normalCone_boxSet_iff_complementaryMax`, `isMaxOn_separable_boxSet_iff`,
  `isMaxOn_separableQuad_boxSet_iff`, `unitBox2D`, `fig2PtA`, `fig2PtB`, `fig2PtC`, `fig2PtD`,
  `fig2_interior_normalCone`, `fig2_rightEdge_normalCone`, `fig2_topRightCorner_normalCone`,
  `fig2_topLeftCorner_normalCone`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction RealInnerProductSpace Topology

namespace Papers.arxiv_2604_05882

/-! ### 1. Variational Derivation of Complementary Sign Conditions (§1.3) -/

section VariationalDerivation

private lemma exists_nonneg_bump_of_lt {t₀ t₁ s a b : ℝ} {φ u_star : ℝ → ℝ}
    (hs : s ∈ Ioo t₀ t₁) (hφ_cont : ContinuousOn φ (Icc t₀ t₁)) (hφ_pos : 0 < φ s)
    (hu_cont : ContinuousAt u_star s) (hu_mem : ∀ t ∈ Icc t₀ t₁, u_star t ∈ Icc a b)
    (hu_lt : u_star s < b) :
    ∃ h : ℝ → ℝ, Continuous h ∧
      (∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t ∈ Icc t₀ t₁, u_star t + ε * h t ∈ Icc a b) ∧
      0 < ∫ t in t₀..t₁, φ t * h t := by
  have hs_nhds : ∀ᶠ t in 𝓝 s, t ∈ Ioo t₀ t₁ := isOpen_Ioo.mem_nhds hs
  have hδ₁ : ∀ᶠ t in 𝓝 s, 0 < φ t :=
    (hφ_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)).eventually (lt_mem_nhds hφ_pos)
  let m : ℝ := (u_star s + b) / 2
  have hδ₂ : ∀ᶠ t in 𝓝 s, u_star t < m :=
    hu_cont.eventually (gt_mem_nhds (by dsimp only [m]; linarith))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hs_nhds.and (hδ₁.and hδ₂))
  let h : ℝ → ℝ := fun t ↦ max 0 (1 - |t - s| / r)
  have hh_cont : Continuous h := continuous_const.max
    (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const r))
  have hh_nn : ∀ t, 0 ≤ h t := fun _ ↦ le_max_left _ _
  have hh_le : ∀ t, h t ≤ 1 := fun _ ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hr_pos.le))
  have hh_supp : ∀ t, r ≤ |t - s| → h t = 0 := fun _ ht ↦
    max_eq_left (by linarith [(one_le_div hr_pos).mpr ht])
  let ε₀ : ℝ := (b - u_star s) / 2
  refine ⟨h, hh_cont, ⟨ε₀, by dsimp only [ε₀]; linarith, fun ε hε t ht ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · exact le_trans (hu_mem t ht).1 (le_add_of_nonneg_right (mul_nonneg hε.1.le (hh_nn t)))
  · by_cases hdist : |t - s| < r
    · have hum := (hr_ball (by simpa [Metric.mem_ball, Real.dist_eq] using hdist)).2.2
      have hmul := mul_le_mul hε.2.le (hh_le t) (hh_nn t) (by dsimp only [ε₀]; linarith)
      dsimp only [m, ε₀] at hum hmul; linarith
    · push Not at hdist; rw [hh_supp t hdist, mul_zero, add_zero]; exact (hu_mem t ht).2
  · have hnn : ∀ t ∈ Icc t₀ t₁, 0 ≤ φ t * h t := fun t _ ↦ by
      by_cases hdist : |t - s| < r
      · exact mul_nonneg
          (hr_ball (by simpa [Metric.mem_ball, Real.dist_eq] using hdist)).2.1.le (hh_nn t)
      · push Not at hdist; rw [hh_supp t hdist, mul_zero]
    let p₁ : ℝ := s - r / 2; let p₂ : ℝ := s + r / 2
    have hp₁_ball : p₁ ∈ Metric.ball s r := by
      rw [Metric.mem_ball, Real.dist_eq, show p₁ - s = -(r / 2) by dsimp only [p₁]; ring, abs_neg,
        abs_of_pos (half_pos hr_pos)]; linarith
    have hp₂_ball : p₂ ∈ Metric.ball s r := by
      rw [Metric.mem_ball, Real.dist_eq, show p₂ - s = r / 2 by dsimp only [p₂]; ring,
        abs_of_pos (half_pos hr_pos)]; linarith
    have hp₁_gt : t₀ < p₁ := (hr_ball hp₁_ball).1.1
    have hp₂_lt : p₂ < t₁ := (hr_ball hp₂_ball).1.2
    have hp₁₂ : p₁ < p₂ := by dsimp only [p₁, p₂]; linarith
    have hint_on : IntegrableOn (fun t ↦ φ t * h t) (Icc t₀ t₁) :=
      (hφ_cont.mul hh_cont.continuousOn).integrableOn_Icc
    have hint_sub : ∀ c d, t₀ ≤ c → c ≤ d → d ≤ t₁ →
        IntervalIntegrable (fun t ↦ φ t * h t) volume c d := fun _ _ hc hcd hd ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (hint_on.mono_set (Icc_subset_Icc hc hd))
    have hint₁ := hint_sub t₀ p₁ le_rfl hp₁_gt.le (hp₁₂.trans hp₂_lt).le
    have hint₂ := hint_sub p₁ p₂ hp₁_gt.le hp₁₂.le hp₂_lt.le
    have hint₃ := hint_sub p₂ t₁ (hp₁_gt.trans hp₁₂).le hp₂_lt.le le_rfl
    have hsplit : (∫ t in t₀..t₁, φ t * h t) = (∫ t in t₀..p₁, φ t * h t) +
        (∫ t in p₁..p₂, φ t * h t) + ∫ t in p₂..t₁, φ t * h t := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
        intervalIntegral.integral_add_adjacent_intervals (hint₁.trans hint₂) hint₃]
    have hpos_mid : 0 < ∫ t in p₁..p₂, φ t * h t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on hint₂ (fun t ht ↦ ?_) hp₁₂
      have hdist : |t - s| < r / 2 :=
        abs_lt.mpr ⟨by dsimp only [p₁] at ht; linarith [ht.1],
          by dsimp only [p₂] at ht; linarith [ht.2]⟩
      have ht_ball : t ∈ Metric.ball s r := by rw [Metric.mem_ball, Real.dist_eq]; linarith
      exact mul_pos (hr_ball ht_ball).2.1
        (lt_max_of_lt_right (sub_pos.mpr ((div_lt_one hr_pos).mpr (by linarith))))
    have hnn₁ : 0 ≤ ∫ t in t₀..p₁, φ t * h t := intervalIntegral.integral_nonneg hp₁_gt.le
      fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (hp₁₂.trans hp₂_lt).le⟩
    have hnn₃ : 0 ≤ ∫ t in p₂..t₁, φ t * h t := intervalIntegral.integral_nonneg hp₂_lt.le
      fun t ht ↦ hnn t ⟨(hp₁_gt.trans hp₁₂).le.trans ht.1, ht.2⟩
    linarith

/-- One-sided variational derivation of scalar box complementarity: if `H_u` is continuous on
`[t₀, t₁]`, `u_star` is `[a, b]`-valued (`a < b`) and continuous at `s ∈ (t₀, t₁)`, and
`∫ t in t₀..t₁, H_u t * h t ≤ 0` holds for all continuous one-sided admissible variations `h`,
then `ComplementaryMax a b (u_star s) (H_u s)` holds at `s`. -/
theorem complementaryMax_of_oneSided_variational {t₀ t₁ s a b : ℝ} {H_u u_star : ℝ → ℝ}
    (hab : a < b) (hs : s ∈ Ioo t₀ t₁) (hHu_cont : ContinuousOn H_u (Icc t₀ t₁))
    (hu_cont : ContinuousAt u_star s) (hu_mem : ∀ t ∈ Icc t₀ t₁, u_star t ∈ Icc a b)
    (hvi : ∀ h : ℝ → ℝ, ContinuousOn h (Icc t₀ t₁) →
      (∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t ∈ Icc t₀ t₁, u_star t + ε * h t ∈ Icc a b) →
      ∫ t in t₀..t₁, H_u t * h t ≤ 0) :
    ComplementaryMax a b (u_star s) (H_u s) := by
  have hlt_b : u_star s < b → H_u s ≤ 0 := fun hlt ↦ by
    by_contra! hpos
    obtain ⟨h, hh_cont, hε, _⟩ := exists_nonneg_bump_of_lt hs hHu_cont hpos hu_cont hu_mem hlt
    linarith [hvi h hh_cont.continuousOn hε]
  have hgt_a : a < u_star s → 0 ≤ H_u s := fun hgt ↦ by
    by_contra! hneg
    obtain ⟨h, hh_cont, ⟨ε₀, hε₀, hε_mem⟩, _⟩ := exists_nonneg_bump_of_lt hs hHu_cont.neg
      (neg_pos.mpr hneg) hu_cont.neg (fun t ht ↦ ⟨neg_le_neg (hu_mem t ht).2,
        neg_le_neg (hu_mem t ht).1⟩) (neg_lt_neg hgt)
    have hle := hvi (fun t ↦ -h t) hh_cont.neg.continuousOn ⟨ε₀, hε₀, fun ε hε t ht ↦ by
      have hm := hε_mem ε hε t ht; simp only [Pi.neg_apply] at hm
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩⟩
    have heq : (∫ t in t₀..t₁, (-H_u) t * h t) = ∫ t in t₀..t₁, H_u t * -h t :=
      intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.neg_apply]; ring
    linarith [heq]
  rw [complementaryMax_iff]
  refine ⟨fun hua ↦ hlt_b (hua ▸ hab),
    fun huIoo ↦ le_antisymm (hlt_b huIoo.2) (hgt_a huIoo.1), fun hub ↦ hgt_a (hub ▸ hab)⟩

/-- Sign-logic form of `complementaryMax_of_oneSided_variational` on `[a, b]` (`a < b`). -/
theorem signConditionsMax_of_oneSided_variational {t₀ t₁ s a b : ℝ} {H_u u_star : ℝ → ℝ}
    (hab : a < b) (hs : s ∈ Ioo t₀ t₁) (hHu_cont : ContinuousOn H_u (Icc t₀ t₁))
    (hu_cont : ContinuousAt u_star s) (hu_mem : ∀ t ∈ Icc t₀ t₁, u_star t ∈ Icc a b)
    (hvi : ∀ h : ℝ → ℝ, ContinuousOn h (Icc t₀ t₁) →
      (∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t ∈ Icc t₀ t₁, u_star t + ε * h t ∈ Icc a b) →
      ∫ t in t₀..t₁, H_u t * h t ≤ 0) :
    SignConditionsMax a b (u_star s) (H_u s) :=
  (signConditionsMax_iff_complementaryMax hab (hu_mem s (Ioo_subset_Icc_self hs))).mpr
    (complementaryMax_of_oneSided_variational hab hs hHu_cont hu_cont hu_mem hvi)

/-- Global interior version of the one-sided variational derivation when `u_star` is continuous on
`[t₀, t₁]`. -/
theorem complementaryMax_of_oneSided_variational_continuousOn {t₀ t₁ a b : ℝ} {H_u u_star : ℝ → ℝ}
    (hab : a < b) (hHu_cont : ContinuousOn H_u (Icc t₀ t₁))
    (hu_cont : ContinuousOn u_star (Icc t₀ t₁)) (hu_mem : ∀ t ∈ Icc t₀ t₁, u_star t ∈ Icc a b)
    (hvi : ∀ h : ℝ → ℝ, ContinuousOn h (Icc t₀ t₁) →
      (∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t ∈ Icc t₀ t₁, u_star t + ε * h t ∈ Icc a b) →
      ∫ t in t₀..t₁, H_u t * h t ≤ 0) :
    ∀ s ∈ Ioo t₀ t₁, ComplementaryMax a b (u_star s) (H_u s) := fun _ hs ↦
  complementaryMax_of_oneSided_variational hab hs hHu_cont
    (hu_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)) hu_mem hvi

private lemma boxAdmissible_shift_iff {t₀ t₁ a b : ℝ} {w : ℝ → ℝ} :
    OptimalControl.IsBoxAdmissibleOn (b - a) (Icc t₀ t₁) volume (fun t ↦ w t - a) ↔
      AEStronglyMeasurable w (volume.restrict (Icc t₀ t₁)) ∧
        ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), w t ∈ Icc a b := by
  rw [OptimalControl.isBoxAdmissibleOn_iff]
  refine and_congr
    ⟨fun h ↦ (h.add (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ a) _)).congr
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _),
      fun h ↦ h.sub aestronglyMeasurable_const⟩
    ⟨fun h ↦ Eventually.mono h fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun h ↦ Eventually.mono h fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

private lemma intervalIntegral_eq_setIntegral_Icc {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (g : ℝ → ℝ) :
    ∫ t in t₀..t₁, g t = ∫ t in Icc t₀ t₁, g t := by
  rw [intervalIntegral.integral_of_le ht]; exact setIntegral_congr_set Ioc_ae_eq_Icc

/-- Measure-theoretic bridge to `OptimalControl.box_variational_iff_switching_ae`: for `a.e.`
measurable `u` valued in `[a, b]` (`a < b`) on `[t₀, t₁]` (`t₀ ≤ t₁`) and integrable `H_u`, the
box variational inequality against all `[a, b]`-valued competitors is equivalent to
`ComplementaryMax a b (u t) (H_u t)` almost everywhere. -/
theorem ae_complementaryMax_iff_box_variational {t₀ t₁ a b : ℝ} {H_u u : ℝ → ℝ}
    (ht : t₀ ≤ t₁) (hab : a < b) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ t₁)))
    (hu_mem : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), u t ∈ Icc a b)
    (hHu : IntegrableOn H_u (Icc t₀ t₁)) :
    (∀ v : ℝ → ℝ, AEStronglyMeasurable v (volume.restrict (Icc t₀ t₁)) →
      (∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), v t ∈ Icc a b) →
      ∫ t in t₀..t₁, H_u t * (v t - u t) ≤ 0) ↔
    ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), ComplementaryMax a b (u t) (H_u t) := by
  let u' : ℝ → ℝ := fun t ↦ u t - a
  have hiff := OptimalControl.box_variational_iff_switching_ae (sub_pos.mpr hab) measurableSet_Icc
    (boxAdmissible_shift_iff.mpr ⟨hu_meas, hu_mem⟩) hHu
  have hvi_equiv :
      (∀ v : ℝ → ℝ, AEStronglyMeasurable v (volume.restrict (Icc t₀ t₁)) →
        (∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), v t ∈ Icc a b) →
        ∫ t in t₀..t₁, H_u t * (v t - u t) ≤ 0) ↔
      (∀ w : ℝ → ℝ, OptimalControl.IsBoxAdmissibleOn (b - a) (Icc t₀ t₁) volume w →
        ∫ t in Icc t₀ t₁, H_u t * (w t - u' t) ≤ 0) := by
    refine ⟨fun h w hw ↦ ?_, fun h v hv_meas hv_mem ↦ ?_⟩
    · have hv := boxAdmissible_shift_iff.mp (by simpa using hw :
        OptimalControl.IsBoxAdmissibleOn (b - a) (Icc t₀ t₁) volume (fun t ↦ (w t + a) - a))
      have heq : ∫ t in Icc t₀ t₁, H_u t * (w t - u' t) =
          ∫ t in t₀..t₁, H_u t * ((w t + a) - u t) := by
        rw [intervalIntegral_eq_setIntegral_Icc ht]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by dsimp only [u']; ring
      exact heq ▸ h (fun t ↦ w t + a) hv.1 hv.2
    · have heq : ∫ t in t₀..t₁, H_u t * (v t - u t) =
          ∫ t in Icc t₀ t₁, H_u t * ((v t - a) - u' t) := by
        rw [intervalIntegral_eq_setIntegral_Icc ht]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by dsimp only [u']; ring
      exact heq ▸ h (fun t ↦ v t - a) (boxAdmissible_shift_iff.mpr ⟨hv_meas, hv_mem⟩)
  rw [hvi_equiv, hiff]; simp only [complementaryMax_iff, eventually_and]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Eventually.mono h1 fun _ h hua ↦ h (by linarith),
    Eventually.mono h2 fun _ h hI ↦ h ⟨by linarith [hI.1], by linarith [hI.2]⟩,
    Eventually.mono h3 fun _ h hub ↦ h (by linarith)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨Eventually.mono h1 fun _ h hu0 ↦ h (by linarith),
    Eventually.mono h2 fun _ h hI ↦ h ⟨by linarith [hI.1], by linarith [hI.2]⟩,
    Eventually.mono h3 fun _ h huU ↦ h (by linarith)⟩⟩

/-- Continuous open-interior upgrade via `OptimalControl.box_variational_switching_continuousOn`
yielding pointwise `ComplementaryMax` everywhere on `(t₀, t₁)`. -/
theorem complementaryMax_continuousOn_of_box_variational {t₀ t₁ a b : ℝ} {H_u u : ℝ → ℝ}
    (ht : t₀ ≤ t₁) (hab : a < b) (hu_cont : ContinuousOn u (Icc t₀ t₁))
    (hHu_cont : ContinuousOn H_u (Icc t₀ t₁))
    (hu_mem : ∀ t ∈ Icc t₀ t₁, u t ∈ Icc a b)
    (hvi : ∀ v : ℝ → ℝ, AEStronglyMeasurable v (volume.restrict (Icc t₀ t₁)) →
      (∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), v t ∈ Icc a b) →
      ∫ t in t₀..t₁, H_u t * (v t - u t) ≤ 0) :
    ∀ s ∈ Ioo t₀ t₁, ComplementaryMax a b (u s) (H_u s) := by
  have hae := (ae_complementaryMax_iff_box_variational ht hab
    (hu_cont.aestronglyMeasurable measurableSet_Icc)
    (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun t ht ↦ hu_mem t ht)
    hHu_cont.integrableOn_Icc).mp hvi
  have hS_sub : Ioo t₀ t₁ ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self
  have hae_sub := ae_mono (Measure.restrict_mono hS_sub le_rfl) hae
  have hu'_mem : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)), u t - a ∈ Icc 0 (b - a) :=
    Eventually.mono (ae_mono (Measure.restrict_mono hS_sub le_rfl)
      (ae_restrict_mem measurableSet_Icc)) fun t ht ↦
      ⟨by linarith [(hu_mem t ht).1], by linarith [(hu_mem t ht).2]⟩
  have hsw := OptimalControl.box_variational_switching_continuousOn isOpen_Ioo
    (hu_cont.mono hS_sub |>.sub continuousOn_const) (hHu_cont.mono hS_sub) hu'_mem
    ⟨Eventually.mono hae_sub fun t h h0 ↦ h.1 (by simp only [Pi.sub_apply] at h0; linarith),
      Eventually.mono hae_sub fun t h hI ↦
        h.2.1 (by simp only [Pi.sub_apply] at hI; exact ⟨by linarith [hI.1], by linarith [hI.2]⟩),
      Eventually.mono hae_sub fun t h hU ↦ h.2.2 (by simp only [Pi.sub_apply] at hU; linarith)⟩
  intro s hs; rw [complementaryMax_iff]; dsimp only [Pi.sub_apply] at hsw
  exact ⟨fun hua ↦ hsw.2.1 s hs (by linarith),
    fun huIoo ↦ hsw.2.2.1 s hs ⟨by linarith [huIoo.1], by linarith [huIoo.2]⟩,
    fun hub ↦ hsw.2.2.2 s hs (by linarith)⟩

end VariationalDerivation

/-! ### 2. Projection Formula for Quadratic Hamiltonians (§1.4, Proposition 1) -/

section ProjectionFormula

/-- Identification of `Ψ + β * u - (ρ / 2) * u ^ 2` with
`-Dynamics.quadControlObjective (ρ / 2) β (-Ψ) u`. -/
lemma quadHamiltonian_eq_neg_quadControlObjective (Ψ β ρ u : ℝ) :
    Ψ + β * u - (ρ / 2) * u ^ 2 = -Dynamics.quadControlObjective (ρ / 2) β (-Ψ) u := by
  rw [Dynamics.quadControlObjective_apply]; ring

/-- Identification of `clampInterval a b (β / ρ)` with
`Dynamics.quadControlMinimizer hab (ρ / 2) β`. -/
lemma clampInterval_div_eq_quadControlMinimizer {a b : ℝ} (hab : a ≤ b) (β ρ : ℝ) :
    clampInterval a b (β / ρ) = Dynamics.quadControlMinimizer hab (ρ / 2) β := by
  rw [clampInterval_eq_projIcc hab, Dynamics.quadControlMinimizer_apply,
    show 2 * (ρ / 2) = ρ by ring]

/-- Strict concavity of `u ↦ Ψ + β * u - (ρ / 2) * u ^ 2` on `ℝ` when `0 < ρ`. -/
theorem strictConcaveOn_quadHamiltonian (Ψ β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    StrictConcaveOn ℝ univ (fun u : ℝ ↦ Ψ + β * u - (ρ / 2) * u ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : (Ψ + β * (a • x + b • y) - (ρ / 2) * (a • x + b • y) ^ 2) -
      (a • (Ψ + β * x - (ρ / 2) * x ^ 2) + b • (Ψ + β * y - (ρ / 2) * y ^ 2)) =
      (ρ / 2) * a * b * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    simp only [smul_eq_mul, hb_eq]; ring
  have hxy2 : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hpos : 0 < (ρ / 2) * a * b * (x - y) ^ 2 := by positivity
  linarith

/-- Strong-concavity quadratic gap on `[a, b]` when `0 < ρ`. -/
theorem quadHamiltonian_add_sq_le {a b Ψ β ρ v : ℝ} (hab : a ≤ b) (hρ : 0 < ρ)
    (hv : v ∈ Icc a b) :
    (Ψ + β * v - (ρ / 2) * v ^ 2) + (ρ / 2) * (v - clampInterval a b (β / ρ)) ^ 2 ≤
      Ψ + β * clampInterval a b (β / ρ) - (ρ / 2) * clampInterval a b (β / ρ) ^ 2 := by
  have hgap := Dynamics.quadControlObjective_minimizer_add_sq_le hab (a := β) (c := -Ψ)
    (half_pos hρ) hv
  rw [← clampInterval_div_eq_quadControlMinimizer hab β ρ] at hgap
  simp only [Dynamics.quadControlObjective_apply] at hgap; linarith

/-- **Proposition 1 (Projection formula — optimality)**: `clampInterval a b (β / ρ)` maximizes
`u ↦ Ψ + β * u - (ρ / 2) * u ^ 2` over `Icc a b` when `0 < ρ` and `a ≤ b`. -/
theorem isMaxOn_quadHamiltonian {a b Ψ β ρ : ℝ} (hab : a ≤ b) (hρ : 0 < ρ) :
    IsMaxOn (fun u ↦ Ψ + β * u - (ρ / 2) * u ^ 2) (Icc a b) (clampInterval a b (β / ρ)) :=
  fun v hv ↦ by
    have hgap := quadHamiltonian_add_sq_le (Ψ := Ψ) (β := β) hab hρ hv
    have hsq : 0 ≤ (ρ / 2) * (v - clampInterval a b (β / ρ)) ^ 2 := by positivity
    change Ψ + β * v - (ρ / 2) * v ^ 2 ≤
      Ψ + β * clampInterval a b (β / ρ) - (ρ / 2) * clampInterval a b (β / ρ) ^ 2
    linarith

/-- **Proposition 1 (Projection formula — uniqueness)**: any maximizer `v ∈ Icc a b` equals
`clampInterval a b (β / ρ)` when `0 < ρ`. -/
theorem eq_clampInterval_of_isMaxOn_quadHamiltonian {a b Ψ β ρ v : ℝ} (hab : a ≤ b)
    (hρ : 0 < ρ) (hv : v ∈ Icc a b)
    (hmax : IsMaxOn (fun u ↦ Ψ + β * u - (ρ / 2) * u ^ 2) (Icc a b) v) :
    v = clampInterval a b (β / ρ) := by
  rw [clampInterval_div_eq_quadControlMinimizer hab β ρ]
  refine Dynamics.eq_quadControlMinimizer_of_isMinOn hab (half_pos hρ) (c := -Ψ) hv fun w hw ↦ ?_
  have hle : Ψ + β * w - (ρ / 2) * w ^ 2 ≤ Ψ + β * v - (ρ / 2) * v ^ 2 := hmax hw
  rw [quadHamiltonian_eq_neg_quadControlObjective, quadHamiltonian_eq_neg_quadControlObjective]
    at hle
  change Dynamics.quadControlObjective (ρ / 2) β (-Ψ) v ≤
    Dynamics.quadControlObjective (ρ / 2) β (-Ψ) w
  linarith

/-- Complete characterization of maximizers of a strictly concave quadratic Hamiltonian
on `[a, b]`. -/
theorem isMaxOn_quadHamiltonian_iff {a b Ψ β ρ v : ℝ} (hab : a ≤ b) (hρ : 0 < ρ)
    (hv : v ∈ Icc a b) :
    IsMaxOn (fun u ↦ Ψ + β * u - (ρ / 2) * u ^ 2) (Icc a b) v ↔
      v = clampInterval a b (β / ρ) :=
  ⟨eq_clampInterval_of_isMaxOn_quadHamiltonian hab hρ hv,
    fun h ↦ h ▸ isMaxOn_quadHamiltonian hab hρ⟩

/-- Three-regime characterization of `clampInterval a b (β / ρ)` on `a < b` with `0 < ρ`. -/
theorem quadHamiltonian_maximizer_three_regimes {a b β ρ : ℝ} (hab : a < b) (hρ : 0 < ρ) :
    (clampInterval a b (β / ρ) = a ↔ β ≤ ρ * a) ∧
      (clampInterval a b (β / ρ) ∈ Ioo a b ↔ ρ * a < β ∧ β < ρ * b) ∧
      (clampInterval a b (β / ρ) = b ↔ ρ * b ≤ β) ∧
      (β / ρ ∈ Icc a b → clampInterval a b (β / ρ) = β / ρ) :=
  ⟨by rw [clampInterval_eq_left_iff hab, div_le_iff₀ hρ, mul_comm a ρ],
   by rw [clampInterval_mem_Ioo_iff hab.le, mem_Ioo, lt_div_iff₀ hρ, div_lt_iff₀ hρ,
      mul_comm a ρ, mul_comm b ρ],
   by rw [clampInterval_eq_right_iff hab, le_div_iff₀ hρ, mul_comm b ρ],
   fun h ↦ clampInterval_of_mem hab.le h⟩

/-- Complementary first-order condition satisfied by `clampInterval a b (β / ρ)` for `a < b`,
`0 < ρ`. -/
theorem complementaryMax_quadHamiltonian_maximizer {a b β ρ : ℝ} (hab : a < b) (hρ : 0 < ρ) :
    ComplementaryMax a b (clampInterval a b (β / ρ)) (β - ρ * clampInterval a b (β / ρ)) := by
  let h : ℝ → ℝ := fun u ↦ 0 + β * u - (ρ / 2) * u ^ 2
  have hderiv : ∀ u, HasDerivAt h (β - ρ * u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 0 + β * x) β u := by
      simpa only [zero_add, mul_one] using ((hasDerivAt_id' u).const_mul β).const_add 0
    have h2 : HasDerivAt (fun x : ℝ ↦ (ρ / 2) * x ^ 2) (ρ * u) u := by
      have hp := (hasDerivAt_pow 2 u).const_mul (ρ / 2)
      rwa [show (ρ / 2) * ((2 : ℕ) * u ^ (2 - 1)) = ρ * u by norm_num; ring] at hp
    exact h1.sub h2
  exact complementaryMax_of_hasDerivAt_isMaxOn hab (clampInterval_mem_Icc hab.le _)
    (isMaxOn_quadHamiltonian hab.le hρ) (hderiv _)

end ProjectionFormula

/-! ### 3. Bang-Bang Structure and Switching Functions (§1.5) -/

section BangBangAndSingular

/-- Characterization of feasible maximizers `u_star ∈ Icc a b` of `u ↦ Ψ + σ * u`
over `[a, b]`. -/
theorem isMaxOn_affineHamiltonian_iff {Ψ σ a b u_star : ℝ} (hab : a ≤ b)
    (hu : u_star ∈ Icc a b) :
    IsMaxOn (fun u ↦ Ψ + σ * u) (Icc a b) u_star ↔
      (0 < σ → u_star = b) ∧ (σ < 0 → u_star = a) := by
  refine ⟨fun hmax ↦ ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩, fun ⟨hpos, hneg⟩ v hv ↦ ?_⟩
  · have hle : Ψ + σ * b ≤ Ψ + σ * u_star := hmax (right_mem_Icc.mpr hab)
    exact le_antisymm hu.2 (le_of_mul_le_mul_left (by linarith) hpos)
  · have hle : Ψ + σ * a ≤ Ψ + σ * u_star := hmax (left_mem_Icc.mpr hab)
    exact le_antisymm (le_of_mul_le_mul_left (by linarith) (neg_pos.mpr hneg)) hu.1
  · change Ψ + σ * v ≤ Ψ + σ * u_star
    rcases lt_trichotomy σ 0 with hlt | rfl | hgt
    · rw [hneg hlt]; exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hv.1 hlt.le)
    · simp only [zero_mul, add_zero, le_refl]
    · rw [hpos hgt]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hgt.le)

/-- Bundled feasibility-and-optimality equivalence for affine Hamiltonians on `[a, b]`. -/
theorem mem_Icc_and_isMaxOn_affineHamiltonian_iff {Ψ σ a b u_star : ℝ} (hab : a ≤ b) :
    (u_star ∈ Icc a b ∧ IsMaxOn (fun u ↦ Ψ + σ * u) (Icc a b) u_star) ↔
      u_star ∈ Icc a b ∧ (0 < σ → u_star = b) ∧ (σ < 0 → u_star = a) :=
  ⟨fun ⟨hu, hmax⟩ ↦ ⟨hu, (isMaxOn_affineHamiltonian_iff hab hu).mp hmax⟩,
    fun ⟨hu, hcond⟩ ↦ ⟨hu, (isMaxOn_affineHamiltonian_iff hab hu).mpr hcond⟩⟩

/-- Bang-bang formula and uniqueness when `σ ≠ 0`: any feasible maximizer equals
`if 0 < σ then b else a`. -/
theorem eq_ite_of_isMaxOn_affineHamiltonian {Ψ σ a b u_star : ℝ} (hab : a ≤ b) (hσ : σ ≠ 0)
    (hu : u_star ∈ Icc a b) (hmax : IsMaxOn (fun u ↦ Ψ + σ * u) (Icc a b) u_star) :
    u_star = if 0 < σ then b else a := by
  obtain ⟨hpos, hneg⟩ := (isMaxOn_affineHamiltonian_iff hab hu).mp hmax
  rcases lt_or_gt_of_ne hσ with hlt | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_gt]; exact hneg hlt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; exact hpos hgt

/-- Singular arc optimality: when `σ = 0`, every `u ∈ Icc a b` maximizes `v ↦ Ψ + 0 * v`. -/
theorem isMaxOn_affineHamiltonian_singular {Ψ a b : ℝ} :
    ∀ u ∈ Icc a b, IsMaxOn (fun v ↦ Ψ + 0 * v) (Icc a b) u := fun _ _ _ _ ↦ by
  change Ψ + 0 * _ ≤ Ψ + 0 * _; simp only [zero_mul, add_zero, le_refl]

/-- Sign-logic consequence of affine Hamiltonian maximization on `[a, b]`. -/
theorem signConditionsMax_of_isMaxOn_affineHamiltonian {Ψ σ a b u_star : ℝ} (hab : a ≤ b)
    (hu : u_star ∈ Icc a b) (hmax : IsMaxOn (fun u ↦ Ψ + σ * u) (Icc a b) u_star) :
    SignConditionsMax a b u_star σ := by
  obtain ⟨hpos, hneg⟩ := (isMaxOn_affineHamiltonian_iff hab hu).mp hmax
  exact ⟨hneg, fun _ ↦ hu, hpos⟩

end BangBangAndSingular

/-! ### 4. Worked Example and Figure 1 (`fig:bound-interior-bound`, §1.6) -/

section WorkedExample

/-- State dynamics `g(t, x, u) = a * x + b * u` for the worked example. -/
@[expose] noncomputable def workedExampleDynamics (a b : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun _ x u ↦ a * x + b * u

lemma workedExampleDynamics_def (a b : ℝ) :
    workedExampleDynamics a b = fun _ x u ↦ a * x + b * u := rfl

@[simp, grind =] lemma workedExampleDynamics_apply (a b t x u : ℝ) :
    workedExampleDynamics a b t x u = a * x + b * u := rfl

/-- Running objective `f(t, x, u) = α * x - (1 / 2) * r * u ^ 2` for the worked example. -/
@[expose] noncomputable def workedExampleRunningCost (α r : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun _ x u ↦ α * x - (1 / 2 : ℝ) * r * u ^ 2

lemma workedExampleRunningCost_def (α r : ℝ) :
    workedExampleRunningCost α r = fun _ x u ↦ α * x - (1 / 2 : ℝ) * r * u ^ 2 := rfl

@[simp, grind =] lemma workedExampleRunningCost_apply (α r t x u : ℝ) :
    workedExampleRunningCost α r t x u = α * x - (1 / 2 : ℝ) * r * u ^ 2 := rfl

/-- Hamiltonian `H(x, u, λ) = α * x - (1 / 2) * r * u ^ 2 + λ * (a * x + b * u)`. -/
@[expose] noncomputable def workedExampleHamiltonian (a b α r : ℝ) (x u lam : ℝ) : ℝ :=
  α * x - (1 / 2 : ℝ) * r * u ^ 2 + lam * (a * x + b * u)

lemma workedExampleHamiltonian_def (a b α r : ℝ) : workedExampleHamiltonian a b α r =
    fun x u lam ↦ α * x - (1 / 2 : ℝ) * r * u ^ 2 + lam * (a * x + b * u) := rfl

@[simp, grind =] lemma workedExampleHamiltonian_apply (a b α r x u lam : ℝ) :
    workedExampleHamiltonian a b α r x u lam =
      α * x - (1 / 2 : ℝ) * r * u ^ 2 + lam * (a * x + b * u) := rfl

/-- Agreement of `workedExampleHamiltonian` with `Dynamics.pontryaginHamiltonian`. -/
lemma workedExampleHamiltonian_eq_pontryaginHamiltonian (a b α r t x u lam : ℝ) :
    workedExampleHamiltonian a b α r x u lam =
      Dynamics.pontryaginHamiltonian (workedExampleDynamics a b)
        (workedExampleRunningCost α r) t x lam u := by
  rw [pontryaginHamiltonian_real, workedExampleDynamics_apply, workedExampleRunningCost_apply,
    workedExampleHamiltonian_apply]

/-- Closed-form adjoint `λ(t)` for the worked example. -/
@[expose] noncomputable def workedExampleAdjoint (a α T t : ℝ) : ℝ :=
  if a ≠ 0 then (α / a) * (Real.exp (a * (T - t)) - 1) else α * (T - t)

lemma workedExampleAdjoint_def (a α T : ℝ) : workedExampleAdjoint a α T =
    fun t ↦ if a ≠ 0 then (α / a) * (Real.exp (a * (T - t)) - 1) else α * (T - t) := rfl

@[simp, grind =] lemma workedExampleAdjoint_apply (a α T t : ℝ) : workedExampleAdjoint a α T t =
    if a ≠ 0 then (α / a) * (Real.exp (a * (T - t)) - 1) else α * (T - t) := rfl

/-- Terminal transversality `λ(T) = 0`. -/
lemma workedExampleAdjoint_at_end (a α T : ℝ) : workedExampleAdjoint a α T T = 0 := by
  rw [workedExampleAdjoint_apply]; split_ifs <;> simp

/-- Adjoint ODE `HasDerivAt λ (-(α + a * λ(t))) t` everywhere on `ℝ`. -/
theorem hasDerivAt_workedExampleAdjoint (a α T t : ℝ) :
    HasDerivAt (workedExampleAdjoint a α T) (-(α + a * workedExampleAdjoint a α T t)) t := by
  rw [workedExampleAdjoint_def]
  by_cases ha : a = 0
  · subst ha; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
    simpa [mul_neg_one] using (((hasDerivAt_id' t).const_sub T).const_mul α)
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
    have harg : HasDerivAt (fun s : ℝ ↦ a * (T - s)) (-a) t := by
      simpa [mul_neg_one] using ((hasDerivAt_id' t).const_sub T).const_mul a
    refine (((harg.exp).sub_const 1).const_mul (α / a)).congr_deriv ?_
    field_simp [ha]; ring

lemma continuous_workedExampleAdjoint (a α T : ℝ) : Continuous (workedExampleAdjoint a α T) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_workedExampleAdjoint a α T t).continuousAt

/-- Strict decreasing monotonicity of `workedExampleAdjoint a α T` on `ℝ` when `0 < α`. -/
theorem strictAnti_workedExampleAdjoint (a : ℝ) {α : ℝ} (hα : 0 < α) (T : ℝ) :
    StrictAnti (workedExampleAdjoint a α T) := by
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  rw [(hasDerivAt_workedExampleAdjoint a α T t).deriv, workedExampleAdjoint_apply]
  by_cases ha : a = 0
  · subst ha; simpa using hα
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
    rw [show -(α + a * ((α / a) * (Real.exp (a * (T - t)) - 1))) =
      -(α * Real.exp (a * (T - t))) by field_simp [ha]; ring, neg_lt_zero]
    exact mul_pos hα (Real.exp_pos _)

theorem strictAntiOn_workedExampleAdjoint_Iic (a : ℝ) {α : ℝ} (hα : 0 < α) (T : ℝ) :
    StrictAntiOn (workedExampleAdjoint a α T) (Iic T) :=
  (strictAnti_workedExampleAdjoint a hα T).strictAntiOn (Iic T)

lemma workedExampleAdjoint_pos (a : ℝ) {α T t : ℝ} (hα : 0 < α) (ht : t < T) :
    0 < workedExampleAdjoint a α T t :=
  workedExampleAdjoint_at_end a α T ▸ strictAnti_workedExampleAdjoint a hα T ht

lemma workedExampleAdjoint_nonneg (a : ℝ) {α T t : ℝ} (hα : 0 ≤ α) (ht : t ≤ T) :
    0 ≤ workedExampleAdjoint a α T t := by
  rcases hα.eq_or_lt with rfl | hpos
  · simp [workedExampleAdjoint_apply]
  · rcases ht.eq_or_lt with rfl | hlt
    · simp
    · exact (workedExampleAdjoint_pos a hpos hlt).le

/-- Optimal constrained control `u*(t) = clampInterval 0 2 ((b / r) * λ(t))`. -/
@[expose] noncomputable def workedExampleOptControl (a b α r T t : ℝ) : ℝ :=
  clampInterval 0 2 ((b / r) * workedExampleAdjoint a α T t)

lemma workedExampleOptControl_def (a b α r T : ℝ) : workedExampleOptControl a b α r T =
    fun t ↦ clampInterval 0 2 ((b / r) * workedExampleAdjoint a α T t) := rfl

@[simp, grind =] lemma workedExampleOptControl_apply (a b α r T t : ℝ) :
    workedExampleOptControl a b α r T t =
      clampInterval 0 2 ((b / r) * workedExampleAdjoint a α T t) := rfl

lemma workedExampleOptControl_mem_Icc (a b α r T t : ℝ) :
    workedExampleOptControl a b α r T t ∈ Icc (0 : ℝ) 2 :=
  clampInterval_mem_Icc (by norm_num) _

lemma continuous_workedExampleOptControl (a b α r T : ℝ) :
    Continuous (workedExampleOptControl a b α r T) := by
  have h : workedExampleOptControl a b α r T =
      fun t ↦ min 2 (max 0 ((b / r) * workedExampleAdjoint a α T t)) := by
    ext t; simp [workedExampleOptControl_apply, clampInterval_apply]
  rw [h]
  exact continuous_const.min
    (continuous_const.max (continuous_const.mul (continuous_workedExampleAdjoint a α T)))

/-- Pointwise Hamiltonian maximization over `[0, 2]` for `workedExampleOptControl` when
`0 < r`. -/
theorem workedExampleOptControl_isMaxOn (a b α : ℝ) {r : ℝ} (hr : 0 < r) (T t x : ℝ) :
    IsMaxOn (fun u ↦ workedExampleHamiltonian a b α r x u (workedExampleAdjoint a α T t))
      (Icc 0 2) (workedExampleOptControl a b α r T t) := by
  let lam : ℝ := workedExampleAdjoint a α T t
  have heq : (fun u ↦ workedExampleHamiltonian a b α r x u lam) =
      fun u ↦ (α * x + lam * a * x) + (b * lam) * u - (r / 2) * u ^ 2 := by
    ext u; simp only [workedExampleHamiltonian_apply]; ring
  rw [heq, workedExampleOptControl_apply, show (b / r) * lam = (b * lam) / r by ring]
  exact isMaxOn_quadHamiltonian (by norm_num) hr

/-- Closed-form variation-of-parameters state trajectory `x*(t)`. -/
@[expose] noncomputable def workedExampleOptState (a b α r T x₀ t : ℝ) : ℝ :=
  Real.exp (a * t) *
    (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (-a * s) * (b * workedExampleOptControl a b α r T s))

lemma workedExampleOptState_def (a b α r T x₀ : ℝ) :
    workedExampleOptState a b α r T x₀ = fun t ↦ Real.exp (a * t) * (x₀ + ∫ s in (0 : ℝ)..t,
      Real.exp (-a * s) * (b * workedExampleOptControl a b α r T s)) := rfl

@[simp, grind =] lemma workedExampleOptState_apply (a b α r T x₀ t : ℝ) :
    workedExampleOptState a b α r T x₀ t = Real.exp (a * t) * (x₀ + ∫ s in (0 : ℝ)..t,
      Real.exp (-a * s) * (b * workedExampleOptControl a b α r T s)) := rfl

lemma workedExampleOptState_zero (a b α r T x₀ : ℝ) :
    workedExampleOptState a b α r T x₀ 0 = x₀ := by simp [workedExampleOptState_apply]

/-- `workedExampleOptState` solves `x*' = a * x* + b * u*` everywhere on `ℝ`. -/
theorem hasDerivAt_workedExampleOptState (a b α r T x₀ t : ℝ) :
    HasDerivAt (workedExampleOptState a b α r T x₀)
      (a * workedExampleOptState a b α r T x₀ t +
        b * workedExampleOptControl a b α r T t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-a * s) * (b * workedExampleOptControl a b α r T s)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (continuous_workedExampleOptControl a b α r T))
  have hI : HasDerivAt (fun τ ↦ x₀ + ∫ s in (0 : ℝ)..τ, g s) (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_add x₀
  have hexp : HasDerivAt (fun τ ↦ Real.exp (a * τ)) (a * Real.exp (a * t)) t := by
    simpa only [mul_comm] using
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul a :
        HasDerivAt (fun τ : ℝ ↦ a * τ) a t).exp
  refine (hexp.mul hI).congr_deriv ?_
  dsimp only [g]
  have hcancel : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
    rw [← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero]
  rw [workedExampleOptState_apply]
  linear_combination (b * workedExampleOptControl a b α r T t) * hcancel

private lemma workedExampleOptState_cont_and_int (a b α r T x₀ : ℝ) :
    Continuous (workedExampleOptState a b α r T x₀) ∧
      Continuous (fun t ↦ workedExampleDynamics a b t
        (workedExampleOptState a b α r T x₀ t) (workedExampleOptControl a b α r T t)) ∧
      Continuous (fun t ↦ workedExampleRunningCost α r t
        (workedExampleOptState a b α r T x₀ t) (workedExampleOptControl a b α r T t)) := by
  have hx := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_workedExampleOptState a b α r T x₀ t).continuousAt
  have hu := continuous_workedExampleOptControl a b α r T
  exact ⟨hx, (continuous_const.mul hx).add (continuous_const.mul hu),
    (continuous_const.mul hx).sub (continuous_const.mul (hu.pow 2))⟩

/-- `(workedExampleOptState, workedExampleOptControl)` is an `IsAdmissibleProcess` on `[0, T]`. -/
theorem workedExampleOptState_isAdmissible (a b α r T x₀ : ℝ) :
    IsAdmissibleProcess (workedExampleDynamics a b) (workedExampleRunningCost α r)
      (Icc 0 2) 0 T x₀ (workedExampleOptState a b α r T x₀)
      (workedExampleOptControl a b α r T) := by
  obtain ⟨hx_cont, hg_cont, hf_cont⟩ := workedExampleOptState_cont_and_int a b α r T x₀
  refine ⟨workedExampleOptState_zero a b α r T x₀, hx_cont.continuousOn,
    fun t _ ↦ workedExampleOptControl_mem_Icc a b α r T t,
    (continuous_workedExampleOptControl a b α r T).aestronglyMeasurable,
    hg_cont.intervalIntegrable 0 T, hf_cont.intervalIntegrable 0 T, fun t _ ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_workedExampleOptState a b α r T x₀ s) (hg_cont.intervalIntegrable 0 t)
  simp only [workedExampleDynamics_apply]; linarith [workedExampleOptState_zero a b α r T x₀]

/-- `(workedExampleOptState, workedExampleOptControl)` is also a
`Dynamics.IsPiecewiseAdmissibleProcess` on `[0, T]`. -/
theorem workedExampleOptState_isPiecewiseAdmissible (a b α r T x₀ : ℝ) :
    Dynamics.IsPiecewiseAdmissibleProcess (workedExampleDynamics a b)
      (workedExampleRunningCost α r) (Icc 0 2) 0 T x₀
      (workedExampleOptState a b α r T x₀) (workedExampleOptControl a b α r T) := by
  obtain ⟨hx_cont, hg_cont, hf_cont⟩ := workedExampleOptState_cont_and_int a b α r T x₀
  exact ⟨workedExampleOptState_zero a b α r T x₀, hx_cont.continuousOn,
    fun t _ ↦ workedExampleOptControl_mem_Icc a b α r T t,
    hg_cont.intervalIntegrable 0 T, hf_cont.intervalIntegrable 0 T,
    ∅, fun t _ ↦ hasDerivAt_workedExampleOptState a b α r T x₀ t⟩

private lemma integrableOn_Icc_of_box {u : ℝ → ℝ} {T : ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ t ∈ Icc (0 : ℝ) T, u t ∈ Icc (0 : ℝ) 2) : IntegrableOn u (Icc 0 T) := by
  refine IntegrableOn.of_bound measure_Icc_lt_top hu_meas 2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hu_mem t ht).1]; exact (hu_mem t ht).2

private lemma workedExample_adjoint_ibp {a b α r T x₀ : ℝ} (hT : 0 ≤ T) {x u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess (workedExampleDynamics a b) (workedExampleRunningCost α r)
      (Icc 0 2) 0 T x₀ x u) :
    ∫ t in (0 : ℝ)..T, α * (workedExampleOptState a b α r T x₀ t - x t) =
      ∫ t in (0 : ℝ)..T, b * workedExampleAdjoint a α T t *
        (workedExampleOptControl a b α r T t - u t) := by
  let x_star := workedExampleOptState a b α r T x₀
  let u_star := workedExampleOptControl a b α r T
  let lam := workedExampleAdjoint a α T
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx₀, hx_cont, hu_mem, hu_meas, -, -, hx_sol⟩
  rcases isAdmissibleProcess_iff.mp (workedExampleOptState_isAdmissible a b α r T x₀) with
    ⟨hx_star₀, hx_star_cont, -, -, -, -, hx_star_sol⟩
  let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ a • ContinuousLinearMap.id ℝ ℝ
  have hu_on := integrableOn_Icc_of_box hu_meas hu_mem
  have hu_star_on : IntegrableOn u_star (Icc 0 T) :=
    (continuous_workedExampleOptControl a b α r T).continuousOn.integrableOn_Icc
  let v : ℝ → ℝ := fun t ↦ b * (u t - u_star t)
  have hv_int : IntegrableOn v (Icc 0 T) := (hu_on.sub hu_star_on).const_mul b
  let y : ℝ → ℝ := fun t ↦ x t - x_star t
  have hy_cont : ContinuousOn y (Icc 0 T) := hx_cont.sub hx_star_cont
  have hy0 : y 0 = 0 := by dsimp only [y, x_star]; rw [hx₀, hx_star₀, sub_self]
  have hy_sol : ∀ t ∈ Icc (0 : ℝ) T, y t = y 0 + ∫ s in (0 : ℝ)..t, (A s (y s) + v s) := by
    intro t ht; rw [hy0, zero_add]
    have hsub : y t = (∫ s in (0 : ℝ)..t, a * x s + b * u s) -
        ∫ s in (0 : ℝ)..t, a * x_star s + b * u_star s := by
      have h1 := hx_sol t ht; have h2 := hx_star_sol t ht
      simp only [workedExampleDynamics_apply] at h1 h2; dsimp only [y]; linarith
    have hint₁ : IntervalIntegrable (fun s ↦ a * x s + b * u s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hx_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.const_mul a |>.add
          ((hu_on.mono_set (Icc_subset_Icc_right ht.2)).const_mul b))
    have hint₂ : IntervalIntegrable (fun s ↦ a * x_star s + b * u_star s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hx_star_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.const_mul a |>.add
          ((hu_star_on.mono_set (Icc_subset_Icc_right ht.2)).const_mul b))
    rw [hsub, ← intervalIntegral.integral_sub hint₁ hint₂]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [A, v, y]; ring
  have hlam_cont : ContinuousOn lam (Icc 0 T) :=
    (continuous_workedExampleAdjoint a α T).continuousOn
  have hlam_sol : ∀ t ∈ Icc (0 : ℝ) T,
      lam t = lam T + ∫ s in t..T, ((A s).adjoint (lam s) + α) := fun t _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_workedExampleAdjoint a α T s)
      ((continuous_neg.comp
        (((continuous_workedExampleAdjoint a α T).const_mul a).const_add α)).intervalIntegrable
        t T)
    have hadj : ∀ s, (A s).adjoint (lam s) = a * lam s := fun s ↦ by
      have h := ContinuousLinearMap.adjoint_inner_left (A s) 1 (lam s)
      rw [show (A s) 1 = a by simp [A]] at h
      simp only [RCLike.inner_apply, conj_trivial] at h; linarith
    have heq : (∫ s in t..T, ((A s).adjoint (lam s) + α)) = -∫ s in t..T, -(α + a * lam s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [hadj s]; ring
    rw [heq, hftc]; dsimp only [lam]; rw [workedExampleAdjoint_at_end]; ring
  have hibp := ODE.inner_adjoint_sub_eq_integral hT aestronglyMeasurable_const
    continuousOn_const.integrableOn_Icc hv_int continuousOn_const.integrableOn_Icc
    hy_cont hlam_cont hy_sol hlam_sol
  rw [show lam T = 0 from workedExampleAdjoint_at_end a α T, hy0] at hibp
  simp only [RCLike.inner_apply, conj_trivial, zero_mul, mul_zero, sub_zero] at hibp
  have h1 : (∫ t in (0 : ℝ)..T, (v t * lam t - y t * α)) =
      (∫ t in (0 : ℝ)..T, lam t * v t) - ∫ t in (0 : ℝ)..T, α * y t := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (hv_int.continuousOn_mul hlam_cont isCompact_Icc))
      ((hy_cont.const_mul α).intervalIntegrable_of_Icc hT)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h2 : ∫ t in (0 : ℝ)..T, lam t * v t =
      -∫ t in (0 : ℝ)..T, b * lam t * (u_star t - u t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [v]; ring
  have h3 : ∫ t in (0 : ℝ)..T, α * y t = -∫ t in (0 : ℝ)..T, α * (x_star t - x t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [y]; ring
  rw [h1, h2, h3] at hibp; linarith

/-- Quantitative strong-concavity gap for the worked example over all Carathéodory
`IsAdmissibleProcess` `(x, u)` on `[0, T]` (`0 ≤ T`, `0 < r`). -/
theorem workedExample_bolzaCost_gap (a b α : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T)
    (x₀ : ℝ) {x u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess (workedExampleDynamics a b) (workedExampleRunningCost α r)
      (Icc 0 2) 0 T x₀ x u) :
    (∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t (x t) (u t)) +
        (r / 2) * ∫ t in (0 : ℝ)..T, (u t - workedExampleOptControl a b α r T t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t
        (workedExampleOptState a b α r T x₀ t) (workedExampleOptControl a b α r T t) := by
  let x_star := workedExampleOptState a b α r T x₀
  let u_star := workedExampleOptControl a b α r T
  let lam := workedExampleAdjoint a α T
  rcases isAdmissibleProcess_iff.mp hadm with ⟨-, hx_cont, hu_mem, hu_meas, -, hf_int, -⟩
  rcases isAdmissibleProcess_iff.mp (workedExampleOptState_isAdmissible a b α r T x₀) with
    ⟨-, hx_star_cont, -, -, -, hf_star_int, -⟩
  have hu_on := integrableOn_Icc_of_box hu_meas hu_mem
  have hu_star_on : IntegrableOn u_star (Icc 0 T) :=
    (continuous_workedExampleOptControl a b α r T).continuousOn.integrableOn_Icc
  have hlam_cont : ContinuousOn lam (Icc 0 T) :=
    (continuous_workedExampleAdjoint a α T).continuousOn
  have hsq_int : IntervalIntegrable (fun t ↦ (u t - u_star t) ^ 2) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (IntegrableOn.of_bound measure_Icc_lt_top
        ((hu_on.sub hu_star_on).aestronglyMeasurable.pow 2) 4 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h1 := hu_mem t ht; have h2 := workedExampleOptControl_mem_Icc a b α r T t
    rw [Real.norm_eq_abs, abs_sq]; nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hblam_int : IntervalIntegrable (fun t ↦ b * lam t * (u_star t - u t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((IntegrableOn.continuousOn_mul hlam_cont ((hu_star_on.sub hu_on).const_mul b)
        isCompact_Icc).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
        measurableSet_Icc)
  have hu2_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * r * (u_star t ^ 2 - u t ^ 2))
      volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((IntegrableOn.of_bound measure_Icc_lt_top
        ((hu_star_on.aestronglyMeasurable.pow 2).sub (hu_on.aestronglyMeasurable.pow 2)) 4
        ?_).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h1 := hu_mem t ht; have h2 := workedExampleOptControl_mem_Icc a b α r T t
    dsimp only [Pi.sub_apply, Pi.pow_apply]; rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have ha_int : IntervalIntegrable (fun t ↦ α * (x_star t - x t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((hx_star_cont.sub hx_cont).const_mul α).integrableOn_Icc
  have hcost_diff : (∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t (x_star t) (u_star t)) -
      (∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t (x t) (u t)) =
      ∫ t in (0 : ℝ)..T, (b * lam t * (u_star t - u t) -
        (1 / 2 : ℝ) * r * (u_star t ^ 2 - u t ^ 2)) := by
    rw [← intervalIntegral.integral_sub hf_star_int hf_int,
      show (∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t (x_star t) (u_star t) -
          workedExampleRunningCost α r t (x t) (u t)) =
        (∫ t in (0 : ℝ)..T, α * (x_star t - x t)) -
          ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * r * (u_star t ^ 2 - u t ^ 2) by
        rw [← intervalIntegral.integral_sub ha_int hu2_int]
        exact intervalIntegral.integral_congr fun _ _ ↦ by
          simp only [workedExampleRunningCost_apply]; ring,
      workedExample_adjoint_ibp hT hadm, ← intervalIntegral.integral_sub hblam_int hu2_int]
  have hmono : (r / 2) * ∫ t in (0 : ℝ)..T, (u t - u_star t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (b * lam t * (u_star t - u t) -
        (1 / 2 : ℝ) * r * (u_star t ^ 2 - u t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT (hsq_int.const_mul (r / 2))
      (hblam_int.sub hu2_int) fun t ht ↦ ?_
    have hgap := quadHamiltonian_add_sq_le (a := (0 : ℝ)) (b := 2) (Ψ := 0) (β := b * lam t)
      (ρ := r) (v := u t) (by norm_num) hr (hu_mem t ht)
    rw [show clampInterval 0 2 (b * lam t / r) = u_star t by
      simp only [u_star, workedExampleOptControl_apply, lam]; congr 1; ring] at hgap
    linarith
  linarith

/-- Global optimality and almost-everywhere uniqueness of `(workedExampleOptState,
workedExampleOptControl)` among all Carathéodory `IsAdmissibleProcess` on `[0, T]`. -/
theorem workedExample_global_optimality_and_ae_unique (a b α : ℝ) {r T : ℝ} (hr : 0 < r)
    (hT : 0 ≤ T) (x₀ : ℝ) {x u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess (workedExampleDynamics a b) (workedExampleRunningCost α r)
      (Icc 0 2) 0 T x₀ x u) :
    (∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t (x t) (u t)) ≤
        (∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t
          (workedExampleOptState a b α r T x₀ t) (workedExampleOptControl a b α r T t)) ∧
      ((∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t
          (workedExampleOptState a b α r T x₀ t) (workedExampleOptControl a b α r T t)) ≤
        (∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t (x t) (u t)) →
        u =ᵐ[volume.restrict (Icc 0 T)] workedExampleOptControl a b α r T ∧
          ∀ t ∈ Icc (0 : ℝ) T, x t = workedExampleOptState a b α r T x₀ t) := by
  have hgap := workedExample_bolzaCost_gap a b α hr hT x₀ hadm
  have hsq_nn : 0 ≤ (r / 2) * ∫ t in (0 : ℝ)..T,
      (u t - workedExampleOptControl a b α r T t) ^ 2 :=
    mul_nonneg (half_pos hr).le (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  refine ⟨by linarith, fun hge ↦ ?_⟩
  have hint_zero : ∫ t in (0 : ℝ)..T, (u t - workedExampleOptControl a b α r T t) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (half_pos hr))
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  rw [intervalIntegral_eq_setIntegral_Icc hT] at hint_zero
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx₀, hx_cont, hu_mem, hu_meas, -, -, hx_sol⟩
  have hu_star_cont := continuous_workedExampleOptControl a b α r T
  have hsq_int : IntegrableOn (fun t ↦ (u t - workedExampleOptControl a b α r T t) ^ 2)
      (Icc 0 T) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      ((hu_meas.sub hu_star_cont.aestronglyMeasurable).pow 2) 4 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h1 := hu_mem t ht; have h2 := workedExampleOptControl_mem_Icc a b α r T t
    rw [Real.norm_eq_abs, abs_sq]; nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hae_u : u =ᵐ[volume.restrict (Icc 0 T)] workedExampleOptControl a b α r T :=
    ((setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hsq_int).mp hint_zero).mono fun _ ht ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  refine ⟨hae_u, fun t ht ↦ ?_⟩
  let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ a • ContinuousLinearMap.id ℝ ℝ
  let g : ℝ → ℝ := fun s ↦ b * workedExampleOptControl a b α r T s
  have hf := ODE.isCaratheodoryLipschitzOn_linear (A := A) (g := g) hT
    aestronglyMeasurable_const
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ ‖a • ContinuousLinearMap.id ℝ ℝ‖)
      (Icc 0 T)).integrableOn_Icc
    (continuous_const.mul hu_star_cont).continuousOn.integrableOn_Icc
  have hx_eq : EqOn x (hf.forwardSol x₀) (Icc 0 T) := by
    refine hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont fun τ hτ ↦ ?_
    rw [hx_sol τ hτ]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_u] with s hs hs_Ioc
    rw [uIoc_of_le hτ.1] at hs_Ioc
    have hsu := hs ⟨hs_Ioc.1.le, hs_Ioc.2.trans hτ.2⟩
    dsimp only [A, g, workedExampleDynamics_apply]; rw [hsu]; simp
  have hxs_eq : EqOn (workedExampleOptState a b α r T x₀) (hf.forwardSol x₀) (Icc 0 T) := by
    rcases isAdmissibleProcess_iff.mp (workedExampleOptState_isAdmissible a b α r T x₀) with
      ⟨_, hx_star_cont, -, -, -, -, hx_star_sol⟩
    refine hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx_star_cont fun τ hτ ↦ ?_
    rw [hx_star_sol τ hτ]; congr 1
  exact (hx_eq ht).trans (hxs_eq ht).symm

/-- Mangasarian–Pontryagin sufficiency proof over all `Dynamics.IsPiecewiseAdmissibleProcess` via
`Dynamics.bolzaCost_le_of_pontryagin_free_endpoint`. -/
theorem workedExample_global_optimality_via_pontryagin (a b α : ℝ) {r T : ℝ} (hr : 0 < r)
    (hT : 0 ≤ T) (x₀ : ℝ) {x u : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (workedExampleDynamics a b)
      (workedExampleRunningCost α r) (Icc 0 2) 0 T x₀ x u) :
    (∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t (x t) (u t)) ≤
      ∫ t in (0 : ℝ)..T, workedExampleRunningCost α r t
        (workedExampleOptState a b α r T x₀ t) (workedExampleOptControl a b α r T t) := by
  let L_min : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -workedExampleRunningCost α r t y v
  let Φ : ℝ → ℝ := fun _ ↦ 0
  have hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (workedExampleDynamics a b) L_min
      (Icc 0 2) 0 T x₀ (workedExampleOptState a b α r T x₀)
      (workedExampleOptControl a b α r T) := by
    rcases Dynamics.isPiecewiseAdmissibleProcess_iff.mp
      (workedExampleOptState_isPiecewiseAdmissible a b α r T x₀) with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5.neg, h6⟩
  have hadm_min : Dynamics.IsPiecewiseAdmissibleProcess (workedExampleDynamics a b) L_min
      (Icc 0 2) 0 T x₀ x u := by
    rcases Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5.neg, h6⟩
  have hbolza := Dynamics.bolzaCost_le_of_pontryagin_free_endpoint (Φ := Φ) (F_p := ∅) hT
    hadm_star (continuous_workedExampleAdjoint a α T).neg.continuousOn
    ((((continuous_workedExampleAdjoint a α T).const_mul a).const_add α).intervalIntegrable 0 T)
    (fun t _ ↦ (hasDerivAt_workedExampleAdjoint a α T t).neg.congr_deriv (neg_neg _))
    (fun t _ v hv ↦ by
      have hmax : workedExampleHamiltonian a b α r (workedExampleOptState a b α r T x₀ t) v
          (workedExampleAdjoint a α T t) ≤
          workedExampleHamiltonian a b α r (workedExampleOptState a b α r T x₀ t)
            (workedExampleOptControl a b α r T t) (workedExampleAdjoint a α T t) :=
        workedExampleOptControl_isMaxOn a b α hr T t (workedExampleOptState a b α r T x₀ t) hv
      rw [workedExampleHamiltonian_eq_pontryaginHamiltonian (t := t),
        workedExampleHamiltonian_eq_pontryaginHamiltonian (t := t)] at hmax
      simp only [Dynamics.pontryaginHamiltonian_apply, L_min, Pi.neg_apply,
        RCLike.inner_apply, conj_trivial] at hmax ⊢
      linarith)
    (fun t _ y v _ ↦ by
      simp only [Dynamics.pontryaginHamiltonian_apply, L_min, Pi.neg_apply,
        workedExampleRunningCost_apply, workedExampleDynamics_apply, RCLike.inner_apply,
        conj_trivial]
      linarith)
    (fun _ ↦ by dsimp only [Φ]; rw [Pi.neg_apply, workedExampleAdjoint_at_end]; norm_num)
    hadm_min
  simp only [Dynamics.bolzaCost_apply, Φ, add_zero, L_min, intervalIntegral.integral_neg]
    at hbolza
  linarith

/-- Three-phase bound–interior–bound switching partition when `0 < T`, `0 < α`, `0 < r`, `0 < b`,
and `2 < (b / r) * λ(0)`. -/
theorem workedExample_bound_interior_bound_partition {a b α r T : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hr : 0 < r) (hb : 0 < b)
    (hsat : 2 < (b / r) * workedExampleAdjoint a α T 0) :
    ∃! t₁ ∈ Ioo (0 : ℝ) T,
      (b / r) * workedExampleAdjoint a α T t₁ = 2 ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, workedExampleOptControl a b α r T t = 2) ∧
      (∀ t ∈ Ioo t₁ T,
        workedExampleOptControl a b α r T t = (b / r) * workedExampleAdjoint a α T t ∧
          workedExampleOptControl a b α r T t ∈ Ioo (0 : ℝ) 2) ∧
      workedExampleOptControl a b α r T T = 0 := by
  let g : ℝ → ℝ := fun t ↦ (b / r) * workedExampleAdjoint a α T t
  have hg_cont : Continuous g := continuous_const.mul (continuous_workedExampleAdjoint a α T)
  have hg_anti : StrictAnti g := fun _ _ hst ↦
    mul_lt_mul_of_pos_left (strictAnti_workedExampleAdjoint a hα T hst) (div_pos hb hr)
  have hgT : g T = 0 := by simp [g]
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Ioo' hT.le hg_cont.continuousOn
    ⟨by rw [hgT]; norm_num, hsat⟩
  refine ⟨t₁, ⟨ht₁_mem, ht₁_eq, ?_, ?_, ?_⟩, fun t₂ ⟨_, ht₂_eq, _, _, _⟩ ↦ ?_⟩
  · intro t ht; exact clampInterval_of_right_le (by norm_num) (ht₁_eq ▸ hg_anti.antitone ht.2)
  · intro t ht
    have hmem : g t ∈ Ioo (0 : ℝ) 2 := ⟨hgT ▸ hg_anti ht.2, ht₁_eq ▸ hg_anti ht.1⟩
    have hval := clampInterval_of_mem (by norm_num : (0 : ℝ) ≤ 2) (Ioo_subset_Icc_self hmem)
    refine ⟨hval, ?_⟩
    rw [workedExampleOptControl_apply]; change clampInterval 0 2 (g t) ∈ Ioo 0 2; rwa [hval]
  · simp [workedExampleOptControl_apply]
  · rcases lt_trichotomy t₂ t₁ with hlt | rfl | hgt <;> [linarith [hg_anti hlt]; rfl;
      linarith [hg_anti hgt]]

/-- Schematic unconstrained curve `4 * (1 - t / 6) ^ 2` plotted in Figure 1. -/
@[expose] noncomputable def fig1IdealControl (t : ℝ) : ℝ := 4 * (1 - t / 6) ^ 2
@[simp, grind =] lemma fig1IdealControl_apply (t : ℝ) :
    fig1IdealControl t = 4 * (1 - t / 6) ^ 2 := rfl

/-- Schematic clamped optimal control `clampInterval 0 2 (fig1IdealControl t)` from Figure 1. -/
@[expose] noncomputable def fig1ClampedControl (t : ℝ) : ℝ :=
  clampInterval 0 2 (fig1IdealControl t)
@[simp, grind =] lemma fig1ClampedControl_apply (t : ℝ) :
    fig1ClampedControl t = clampInterval 0 2 (fig1IdealControl t) := rfl

/-- Exact switching time `t₁ = 6 * (1 - 1 / √2)` for Figure 1. -/
@[expose] noncomputable def fig1SwitchTime : ℝ := 6 * (1 - 1 / Real.sqrt 2)
lemma fig1SwitchTime_def : fig1SwitchTime = 6 * (1 - 1 / Real.sqrt 2) := rfl

/-- Verification of Figure 1 (`fig:bound-interior-bound`): `fig1SwitchTime ∈ (0, 6)`,
`|fig1SwitchTime - 1.757| < 0.001`, `fig1IdealControl fig1SwitchTime = 2`, Phase 1 saturates at
`2`, Phase 2 matches `fig1IdealControl ∈ (0, 2)`, and Phase 3 reaches `0` at `T = 6`. -/
theorem fig1_bound_interior_bound_structure :
    fig1SwitchTime ∈ Ioo (0 : ℝ) 6 ∧ |fig1SwitchTime - 1.757| < 0.001 ∧
      fig1IdealControl fig1SwitchTime = 2 ∧
      (∀ t ∈ Icc (0 : ℝ) fig1SwitchTime, 2 ≤ fig1IdealControl t ∧ fig1ClampedControl t = 2) ∧
      (∀ t ∈ Ioo fig1SwitchTime 6,
        fig1IdealControl t ∈ Ioo (0 : ℝ) 2 ∧ fig1ClampedControl t = fig1IdealControl t) ∧
      (fig1IdealControl 6 = 0 ∧ fig1ClampedControl 6 = 0) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt_pos).mpr (by nlinarith)
  have hinv_pos : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr hsqrt_pos
  have ht₁_mem : fig1SwitchTime ∈ Ioo (0 : ℝ) 6 := by
    rw [fig1SwitchTime_def]; constructor <;> nlinarith
  have ht₁_approx : |fig1SwitchTime - 1.757| < 0.001 := by
    have hlb : (1.4142 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hub : Real.sqrt 2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h1 := one_div_lt_one_div_of_lt hsqrt_pos hub
    have h2 := one_div_lt_one_div_of_lt (by norm_num) hlb
    rw [abs_lt, fig1SwitchTime_def]; constructor <;> linarith
  have hideal_eq : fig1IdealControl fig1SwitchTime = 2 := by
    rw [fig1IdealControl_apply, fig1SwitchTime_def,
      show 1 - 6 * (1 - 1 / Real.sqrt 2) / 6 = 1 / Real.sqrt 2 by ring, div_pow, one_pow,
      hsqrt_sq]
    norm_num
  have hanti : StrictAntiOn fig1IdealControl (Icc 0 6) := fun x _ y hy hxy ↦ by
    simp only [fig1IdealControl_apply]
    nlinarith [hy.2, hxy]
  refine ⟨ht₁_mem, ht₁_approx, hideal_eq, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have hge : 2 ≤ fig1IdealControl t := by
      rcases ht.2.eq_or_lt with rfl | hlt
      · exact hideal_eq.ge
      · exact (hideal_eq ▸ hanti ⟨ht.1, ht.2.trans ht₁_mem.2.le⟩
          (Ioo_subset_Icc_self ht₁_mem) hlt).le
    exact ⟨hge, by rw [fig1ClampedControl_apply, clampInterval_of_right_le (by norm_num) hge]⟩
  · have hmem : fig1IdealControl t ∈ Ioo (0 : ℝ) 2 :=
      ⟨by rw [fig1IdealControl_apply]
          exact mul_pos (by norm_num) (sq_pos_of_pos (by linarith [ht.2])),
       hideal_eq ▸ hanti (Ioo_subset_Icc_self ht₁_mem)
         ⟨(ht₁_mem.1.trans ht.1).le, ht.2.le⟩ ht.1⟩
    exact ⟨hmem, by rw [fig1ClampedControl_apply,
      clampInterval_of_mem (by norm_num) (Ioo_subset_Icc_self hmem)]⟩
  · have h6 : fig1IdealControl 6 = 0 := by simp only [fig1IdealControl_apply]; norm_num
    exact ⟨h6, by rw [fig1ClampedControl_apply, h6,
      clampInterval_of_mem (by norm_num) ⟨le_rfl, by norm_num⟩]⟩

end WorkedExample

/-! ### 5. Forward-Backward Sweep with Box Constraints (§1.8) -/

section ProjectedFBSM

/-- Damped FBSM update `u ↦ (1 - θ) • u + θ • fbsmSweep F G R u`. -/
@[expose] def dampedFBSM {E X Y : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (F : E → X) (G : E → X → Y) (R : X → Y → E) (u : E) : E :=
  Dynamics.relaxedSweep θ (Dynamics.fbsmSweep F G R) u

lemma dampedFBSM_def {E X Y : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (F : E → X) (G : E → X → Y) (R : X → Y → E) :
    dampedFBSM θ F G R = Dynamics.relaxedSweep θ (Dynamics.fbsmSweep F G R) := rfl

@[simp, grind =] lemma dampedFBSM_apply {E X Y : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (F : E → X) (G : E → X → Y) (R : X → Y → E) (u : E) :
    dampedFBSM θ F G R u = Dynamics.relaxedSweep θ (Dynamics.fbsmSweep F G R) u := rfl

lemma dampedFBSM_eq_theta_add {E X Y : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (F : E → X) (G : E → X → Y) (R : X → Y → E) (u : E) :
    dampedFBSM θ F G R u = θ • Dynamics.fbsmSweep F G R u + (1 - θ) • u := by
  rw [dampedFBSM_apply, Dynamics.relaxedSweep_apply, add_comm]

/-- Fixed-point equivalence `dampedFBSM θ F G R u = u ↔ Dynamics.fbsmSweep F G R u = u` for
`θ ∈ Ioc 0 1`. -/
theorem dampedFBSM_fixedPoint_iff {E X Y : Type*} [AddCommGroup E] [Module ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) (F : E → X) (G : E → X → Y) (R : X → Y → E) (u : E) :
    dampedFBSM θ F G R u = u ↔ Dynamics.fbsmSweep F G R u = u :=
  dampedFBSM_apply θ F G R u ▸ Dynamics.isFixedPt_relaxedSweep_iff hθ.1.ne' _ u

/-- Banach convergence of damped FBSM on closed convex nonempty `K` via
`Dynamics.existsUnique_fixedPoint_relaxedSweep`. -/
theorem dampedFBSM_contractive_convergence
    {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MetricSpace X] [MetricSpace Y]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hKne : K.Nonempty)
    {F : E → X} {G : E → X → Y} {R : X → Y → E} {L_F L_Gu L_Gx L_Rx L_Rp θ : ℝ}
    (hL_F : 0 ≤ L_F) (hL_Gu : 0 ≤ L_Gu) (hL_Gx : 0 ≤ L_Gx) (hL_Rx : 0 ≤ L_Rx) (hL_Rp : 0 ≤ L_Rp)
    (hMaps : MapsTo (Dynamics.fbsmSweep F G R) K K)
    (hF : ∀ u ∈ K, ∀ v ∈ K, dist (F u) (F v) ≤ L_F * dist u v)
    (hG : ∀ u ∈ K, ∀ v ∈ K,
      dist (G u (F u)) (G v (F v)) ≤ L_Gu * dist u v + L_Gx * dist (F u) (F v))
    (hR : ∀ u ∈ K, ∀ v ∈ K,
      dist (R (F u) (G u (F u))) (R (F v) (G v (F v))) ≤
        L_Rx * dist (F u) (F v) + L_Rp * dist (G u (F u)) (G v (F v)))
    (hcontr : L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F) < 1) (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    let L_Φ := L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F)
    let L_θ := 1 - θ * (1 - L_Φ)
    0 ≤ L_θ ∧ L_θ < 1 ∧
      ∃ u_star ∈ K, Dynamics.fbsmSweep F G R u_star = u_star ∧
        dampedFBSM θ F G R u_star = u_star ∧
        (∀ v ∈ K, Dynamics.fbsmSweep F G R v = v → v = u_star) ∧
        (∀ v ∈ K, dampedFBSM θ F G R v = v → v = u_star) ∧
        ∀ u₀ ∈ K,
          (∀ n : ℕ, dist ((dampedFBSM θ F G R)^[n] u₀) u_star ≤ L_θ ^ n * dist u₀ u_star) ∧
          Tendsto (fun n ↦ (dampedFBSM θ F G R)^[n] u₀) atTop (𝓝 u_star) := by
  intro L_Φ
  simpa only [dampedFBSM_def] using Dynamics.existsUnique_fixedPoint_relaxedSweep
    hK_closed hK_conv hKne hMaps
    (fun u hu v hv ↦ Dynamics.dist_fbsmSweep_le hL_Gx hL_Rx hL_Rp hF hG hR hu hv)
    (by positivity) hcontr hθ

/-- Box-admissible band `{u : Icc t₀ t₁ →ᵇ ℝ | ∀ t, u t ∈ Icc a b}`. -/
@[expose] def boxControlBand (a b t₀ t₁ : ℝ) : Set (Icc t₀ t₁ →ᵇ ℝ) :=
  {u | ∀ t : Icc t₀ t₁, u t ∈ Icc a b}

lemma boxControlBand_def (a b t₀ t₁ : ℝ) :
    boxControlBand a b t₀ t₁ = {u : Icc t₀ t₁ →ᵇ ℝ | ∀ t : Icc t₀ t₁, u t ∈ Icc a b} := rfl

@[simp, grind =] lemma mem_boxControlBand_iff {a b t₀ t₁ : ℝ} {u : Icc t₀ t₁ →ᵇ ℝ} :
    u ∈ boxControlBand a b t₀ t₁ ↔ ∀ t : Icc t₀ t₁, u t ∈ Icc a b := Iff.rfl

lemma isClosed_boxControlBand (a b t₀ t₁ : ℝ) : IsClosed (boxControlBand a b t₀ t₁) := by
  rw [show boxControlBand a b t₀ t₁ =
    ⋂ t : Icc t₀ t₁, (fun u : Icc t₀ t₁ →ᵇ ℝ ↦ u t) ⁻¹' Icc a b by ext u; simp]
  exact isClosed_iInter fun t ↦
    isClosed_Icc.preimage (BoundedContinuousFunction.lipschitz_eval_const t).continuous

lemma convex_boxControlBand (a b t₀ t₁ : ℝ) : Convex ℝ (boxControlBand a b t₀ t₁) :=
  fun _ hu _ hv _ _ hα hβ hαβ t ↦ convex_Icc a b (hu t) (hv t) hα hβ hαβ

lemma nonempty_boxControlBand {a b : ℝ} (hab : a ≤ b) (t₀ t₁ : ℝ) :
    (boxControlBand a b t₀ t₁).Nonempty :=
  ⟨BoundedContinuousFunction.const (Icc t₀ t₁) a, fun _ ↦ left_mem_Icc.mpr hab⟩

/-- Pointwise clamped FBSM control update `t ↦ clampInterval a b (Γ t (x t) (lam t))` on
`Icc t₀ t₁ →ᵇ ℝ`. -/
@[expose] noncomputable def projectedBoxControlUpdate {a b t₀ t₁ : ℝ} (hab : a ≤ b)
    (Γ : Icc t₀ t₁ → ℝ → ℝ → ℝ)
    (hΓ : Continuous fun p : Icc t₀ t₁ × ℝ × ℝ ↦ Γ p.1 p.2.1 p.2.2)
    (x lam : Icc t₀ t₁ →ᵇ ℝ) : Icc t₀ t₁ →ᵇ ℝ :=
  have hcont : Continuous fun t : Icc t₀ t₁ ↦ clampInterval a b (Γ t (x t) (lam t)) :=
    (continuous_const.min (continuous_const.max
      (hΓ.comp (continuous_id.prodMk (x.continuous.prodMk lam.continuous))))).congr
      fun t ↦ (clampInterval_apply a b _).symm
  BoundedContinuousFunction.mkOfBound ⟨fun t ↦ clampInterval a b (Γ t (x t) (lam t)), hcont⟩
    (b - a) fun s t ↦ by
      have hs := clampInterval_mem_Icc hab (Γ s (x s) (lam s))
      have ht := clampInterval_mem_Icc hab (Γ t (x t) (lam t))
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

@[simp, grind =] lemma projectedBoxControlUpdate_apply {a b t₀ t₁ : ℝ} (hab : a ≤ b)
    (Γ : Icc t₀ t₁ → ℝ → ℝ → ℝ)
    (hΓ : Continuous fun p : Icc t₀ t₁ × ℝ × ℝ ↦ Γ p.1 p.2.1 p.2.2)
    (x lam : Icc t₀ t₁ →ᵇ ℝ) (t : Icc t₀ t₁) :
    projectedBoxControlUpdate hab Γ hΓ x lam t = clampInterval a b (Γ t (x t) (lam t)) := rfl

lemma projectedBoxControlUpdate_mem {a b t₀ t₁ : ℝ} (hab : a ≤ b)
    (Γ : Icc t₀ t₁ → ℝ → ℝ → ℝ)
    (hΓ : Continuous fun p : Icc t₀ t₁ × ℝ × ℝ ↦ Γ p.1 p.2.1 p.2.2)
    (x lam : Icc t₀ t₁ →ᵇ ℝ) :
    projectedBoxControlUpdate hab Γ hΓ x lam ∈ boxControlBand a b t₀ t₁ := fun _ ↦
  clampInterval_mem_Icc hab _

lemma dist_projectedBoxControlUpdate_le {a b t₀ t₁ : ℝ} (hab : a ≤ b)
    (Γ : Icc t₀ t₁ → ℝ → ℝ → ℝ)
    (hΓ : Continuous fun p : Icc t₀ t₁ × ℝ × ℝ ↦ Γ p.1 p.2.1 p.2.2)
    {L_Γx L_Γp : ℝ} (hL_Γx : 0 ≤ L_Γx) (hL_Γp : 0 ≤ L_Γp)
    (hΓ_lip : ∀ t x₁ x₂ p₁ p₂, |Γ t x₁ p₁ - Γ t x₂ p₂| ≤ L_Γx * |x₁ - x₂| + L_Γp * |p₁ - p₂|)
    (x₁ x₂ lam₁ lam₂ : Icc t₀ t₁ →ᵇ ℝ) :
    dist (projectedBoxControlUpdate hab Γ hΓ x₁ lam₁)
        (projectedBoxControlUpdate hab Γ hΓ x₂ lam₂) ≤
      L_Γx * dist x₁ x₂ + L_Γp * dist lam₁ lam₂ := by
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t ↦ ?_
  rw [projectedBoxControlUpdate_apply, projectedBoxControlUpdate_apply, Real.dist_eq]
  have h1 := abs_clampInterval_sub_le hab (Γ t (x₁ t) (lam₁ t)) (Γ t (x₂ t) (lam₂ t))
  have h2 := hΓ_lip t (x₁ t) (x₂ t) (lam₁ t) (lam₂ t)
  have hx : |x₁ t - x₂ t| ≤ dist x₁ x₂ :=
    Real.dist_eq _ _ ▸ BoundedContinuousFunction.dist_coe_le_dist t
  have hp : |lam₁ t - lam₂ t| ≤ dist lam₁ lam₂ :=
    Real.dist_eq _ _ ▸ BoundedContinuousFunction.dist_coe_le_dist t
  nlinarith

/-- Any fixed point `u_star` of damped projected FBSM gives `clampInterval a b (Γ t x* lam*)`
and maximizes `v ↦ Ψ + r * Γ * v - (r / 2) * v ^ 2` over `[a, b]` when `0 < r`. -/
theorem projectedFBSM_fixedPoint_isMaxOn {a b t₀ t₁ θ : ℝ} (hab : a ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) 1) (Γ : Icc t₀ t₁ → ℝ → ℝ → ℝ)
    (hΓ : Continuous fun p : Icc t₀ t₁ × ℝ × ℝ ↦ Γ p.1 p.2.1 p.2.2)
    (F : (Icc t₀ t₁ →ᵇ ℝ) → (Icc t₀ t₁ →ᵇ ℝ))
    (G : (Icc t₀ t₁ →ᵇ ℝ) → (Icc t₀ t₁ →ᵇ ℝ) → (Icc t₀ t₁ →ᵇ ℝ))
    {u_star : Icc t₀ t₁ →ᵇ ℝ}
    (hfix : dampedFBSM θ F G (projectedBoxControlUpdate hab Γ hΓ) u_star = u_star) :
    let x_star := F u_star
    let lam_star := G u_star x_star
    (∀ t : Icc t₀ t₁, u_star t = clampInterval a b (Γ t (x_star t) (lam_star t))) ∧
      ∀ (Ψ r : ℝ), 0 < r → ∀ t : Icc t₀ t₁,
        IsMaxOn (fun v ↦ Ψ + (r * Γ t (x_star t) (lam_star t)) * v - (r / 2) * v ^ 2)
          (Icc a b) (u_star t) := by
  intro x_star lam_star
  have hsweep := (dampedFBSM_fixedPoint_iff hθ F G _ u_star).mp hfix
  have hpt : ∀ t : Icc t₀ t₁, u_star t = clampInterval a b (Γ t (x_star t) (lam_star t)) := by
    intro t
    simpa [Dynamics.fbsmSweep_apply, x_star, lam_star] using
      congrArg (fun f : Icc t₀ t₁ →ᵇ ℝ ↦ f t) hsweep.symm
  refine ⟨hpt, fun Ψ r hr t ↦ ?_⟩
  rw [hpt t]
  simpa only [show (r * Γ t (x_star t) (lam_star t)) / r = Γ t (x_star t) (lam_star t) by
    field_simp [hr.ne']] using isMaxOn_quadHamiltonian hab hr (Ψ := Ψ)
      (β := r * Γ t (x_star t) (lam_star t))

/-- Concrete Banach convergence theorem for damped projected FBSM on `Icc t₀ t₁ →ᵇ ℝ`. -/
theorem projectedFBSM_damped_convergence {a b t₀ t₁ : ℝ} (hab : a ≤ b)
    (Γ : Icc t₀ t₁ → ℝ → ℝ → ℝ)
    (hΓ : Continuous fun p : Icc t₀ t₁ × ℝ × ℝ ↦ Γ p.1 p.2.1 p.2.2)
    (F : (Icc t₀ t₁ →ᵇ ℝ) → (Icc t₀ t₁ →ᵇ ℝ))
    (G : (Icc t₀ t₁ →ᵇ ℝ) → (Icc t₀ t₁ →ᵇ ℝ) → (Icc t₀ t₁ →ᵇ ℝ))
    {L_F L_Gu L_Gx L_Γx L_Γp θ : ℝ}
    (hL_F : 0 ≤ L_F) (hL_Gu : 0 ≤ L_Gu) (hL_Gx : 0 ≤ L_Gx)
    (hL_Γx : 0 ≤ L_Γx) (hL_Γp : 0 ≤ L_Γp)
    (hF : ∀ u ∈ boxControlBand a b t₀ t₁, ∀ v ∈ boxControlBand a b t₀ t₁,
      dist (F u) (F v) ≤ L_F * dist u v)
    (hG : ∀ u ∈ boxControlBand a b t₀ t₁, ∀ v ∈ boxControlBand a b t₀ t₁,
      dist (G u (F u)) (G v (F v)) ≤ L_Gu * dist u v + L_Gx * dist (F u) (F v))
    (hΓ_lip : ∀ t x₁ x₂ p₁ p₂, |Γ t x₁ p₁ - Γ t x₂ p₂| ≤ L_Γx * |x₁ - x₂| + L_Γp * |p₁ - p₂|)
    (hcontr : L_Γx * L_F + L_Γp * (L_Gu + L_Gx * L_F) < 1) (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    let R := projectedBoxControlUpdate hab Γ hΓ
    let L_Φ := L_Γx * L_F + L_Γp * (L_Gu + L_Gx * L_F)
    let L_θ := 1 - θ * (1 - L_Φ)
    0 ≤ L_θ ∧ L_θ < 1 ∧
      ∃ u_star ∈ boxControlBand a b t₀ t₁, Dynamics.fbsmSweep F G R u_star = u_star ∧
        dampedFBSM θ F G R u_star = u_star ∧
        (∀ v ∈ boxControlBand a b t₀ t₁, Dynamics.fbsmSweep F G R v = v → v = u_star) ∧
        (∀ v ∈ boxControlBand a b t₀ t₁, dampedFBSM θ F G R v = v → v = u_star) ∧
        ∀ u₀ ∈ boxControlBand a b t₀ t₁,
          (∀ n : ℕ, dist ((dampedFBSM θ F G R)^[n] u₀) u_star ≤ L_θ ^ n * dist u₀ u_star) ∧
          Tendsto (fun n ↦ (dampedFBSM θ F G R)^[n] u₀) atTop (𝓝 u_star) :=
  dampedFBSM_contractive_convergence (isClosed_boxControlBand a b t₀ t₁)
    (convex_boxControlBand a b t₀ t₁) (nonempty_boxControlBand hab t₀ t₁)
    hL_F hL_Gu hL_Gx hL_Γx hL_Γp
    (fun u _ ↦ projectedBoxControlUpdate_mem hab Γ hΓ (F u) (G u (F u))) hF hG
    (fun u _ v _ ↦ dist_projectedBoxControlUpdate_le hab Γ hΓ hL_Γx hL_Γp hΓ_lip
      (F u) (F v) (G u (F u)) (G v (F v))) hcontr hθ

end ProjectedFBSM

/-! ### 6. Multi-Input Controls, Normal Cones, and Figure 2 (`fig:normal-cone`, §1.9) -/

section MultiInputNormalCones

private lemma hasDerivAt_ray_of_differentiableAt {m : ℕ}
    {H_slice : EuclideanSpace ℝ (Fin m) → ℝ} {u_star y : EuclideanSpace ℝ (Fin m)}
    (hdiff : DifferentiableAt ℝ H_slice u_star) :
    HasDerivAt (fun ε : ℝ ↦ H_slice (u_star + ε • (y - u_star)))
      (inner ℝ (gradient H_slice u_star) (y - u_star)) 0 := by
  have hinner : HasDerivAt (fun ε : ℝ ↦ u_star + ε • (y - u_star)) (y - u_star) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - u_star)).const_add u_star
  have hF : HasFDerivAt H_slice (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
      (gradient H_slice u_star)) (u_star + (0 : ℝ) • (y - u_star)) := by
    simpa using hdiff.hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ H_slice (u_star + ε • (y - u_star)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient H_slice u_star))
        (y - u_star)) 0 :=
    hF.comp_hasDerivAt (0 : ℝ) hinner
  rwa [InnerProductSpace.toDual_apply_apply] at hcomp

/-- Necessary normal-cone optimality condition on `EuclideanSpace ℝ (Fin m)`. -/
theorem gradient_mem_normalCone_of_isMaxOn {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {H_slice : EuclideanSpace ℝ (Fin m) → ℝ} {u_star : EuclideanSpace ℝ (Fin m)}
    (hconv : Convex ℝ U) (hu : u_star ∈ U) (hdiff : DifferentiableAt ℝ H_slice u_star)
    (hmax : IsMaxOn H_slice U u_star) :
    gradient H_slice u_star ∈ Optimization.normalCone U u_star := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hu, fun y hy ↦ ?_⟩
  by_contra! hpos
  have htend := (hasDerivAt_ray_of_differentiableAt (y := y) hdiff).tendsto_slope_zero_right
  simp only [smul_eq_mul, zero_add, zero_smul, add_zero] at htend
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds zero_lt_one)
      fun _ hε hposε ↦ ⟨hposε, hε⟩)
  obtain ⟨ε, hε_slope, hε_mem⟩ := ((htend.eventually (lt_mem_nhds hpos)).and hmem).exists
  have hconv_pt : u_star + ε • (y - u_star) ∈ U := by
    rw [show u_star + ε • (y - u_star) = (1 - ε) • u_star + ε • y by module]
    exact hconv hu hy (sub_nonneg.mpr hε_mem.2.le) hε_mem.1.le (sub_add_cancel 1 ε)
  have hnonpos : ε⁻¹ * (H_slice (u_star + ε • (y - u_star)) - H_slice u_star) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε_mem.1.le) (sub_nonpos.mpr (hmax hconv_pt))
  linarith

/-- Variational inclusion form `0 ∈ -H_u + N_U(u*)` for a maximizer on convex `U`. -/
theorem zero_mem_neg_gradient_add_normalCone_of_isMaxOn {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {H_slice : EuclideanSpace ℝ (Fin m) → ℝ}
    {u_star : EuclideanSpace ℝ (Fin m)}
    (hconv : Convex ℝ U) (hu : u_star ∈ U) (hdiff : DifferentiableAt ℝ H_slice u_star)
    (hmax : IsMaxOn H_slice U u_star) :
    ∃ n ∈ Optimization.normalCone U u_star, -gradient H_slice u_star + n = 0 :=
  ⟨gradient H_slice u_star, gradient_mem_normalCone_of_isMaxOn hconv hu hdiff hmax,
    neg_add_cancel _⟩

/-- Sufficiency of `gradient H_slice u_star ∈ Optimization.normalCone U u_star` when `H_slice` is
concave on convex `U`. -/
theorem isMaxOn_of_gradient_mem_normalCone_of_concaveOn {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {H_slice : EuclideanSpace ℝ (Fin m) → ℝ}
    {u_star : EuclideanSpace ℝ (Fin m)}
    (hconc : ConcaveOn ℝ U H_slice) (hdiff : DifferentiableAt ℝ H_slice u_star)
    (hmem : gradient H_slice u_star ∈ Optimization.normalCone U u_star) :
    u_star ∈ U ∧ IsMaxOn H_slice U u_star := by
  rw [Optimization.mem_normalCone_iff] at hmem
  refine ⟨hmem.1, fun y hy ↦ ?_⟩
  have htend := (hasDerivAt_ray_of_differentiableAt (y := y) hdiff).tendsto_slope_zero_right
  simp only [smul_eq_mul, zero_add, zero_smul, add_zero] at htend
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), H_slice y - H_slice u_star ≤
      ε⁻¹ * (H_slice (u_star + ε • (y - u_star)) - H_slice u_star) :=
    eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds zero_lt_one)
      fun ε hε hposε ↦ by
        have hc := hconc.2 hmem.1 hy (sub_nonneg.mpr hε.le) hposε.le (sub_add_cancel 1 ε)
        rw [show (1 - ε) • u_star + ε • y = u_star + ε • (y - u_star) by module] at hc
        simp only [smul_eq_mul] at hc
        rw [le_inv_mul_iff₀ hposε]; linarith)
  have h1 : H_slice y - H_slice u_star ≤ inner ℝ (gradient H_slice u_star) (y - u_star) :=
    ge_of_tendsto htend hbound
  have h2 : inner ℝ (gradient H_slice u_star) (y - u_star) ≤ 0 := hmem.2 y hy
  change H_slice y ≤ H_slice u_star
  linarith

/-- Equivalence between maximization and normal-cone inclusion for concave differentiable
Hamiltonians on convex control sets in `EuclideanSpace ℝ (Fin m)`. -/
theorem isMaxOn_iff_gradient_mem_normalCone_of_concaveOn {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {H_slice : EuclideanSpace ℝ (Fin m) → ℝ}
    {u_star : EuclideanSpace ℝ (Fin m)}
    (hconv : Convex ℝ U) (hconc : ConcaveOn ℝ U H_slice)
    (hdiff : DifferentiableAt ℝ H_slice u_star) :
    (u_star ∈ U ∧ IsMaxOn H_slice U u_star) ↔
      gradient H_slice u_star ∈ Optimization.normalCone U u_star :=
  ⟨fun ⟨hu, hmax⟩ ↦ gradient_mem_normalCone_of_isMaxOn hconv hu hdiff hmax,
    fun hmem ↦ isMaxOn_of_gradient_mem_normalCone_of_concaveOn hconc hdiff hmem⟩

/-- Multi-input coordinate box `[a₀, b₀] × ⋯ × [aₘ₋₁, bₘ₋₁]` in `EuclideanSpace ℝ (Fin m)`
reusing `Optimization.productSet`. -/
@[expose] def boxSet {m : ℕ} (a b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  Optimization.productSet (fun i ↦ Icc (a i) (b i))

lemma boxSet_def {m : ℕ} (a b : Fin m → ℝ) :
    boxSet a b = Optimization.productSet (fun i ↦ Icc (a i) (b i)) := rfl

@[simp, grind =] lemma mem_boxSet_iff {m : ℕ} {a b : Fin m → ℝ} {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ boxSet a b ↔ ∀ i : Fin m, v i ∈ Icc (a i) (b i) := Iff.rfl

lemma isClosed_boxSet {m : ℕ} (a b : Fin m → ℝ) : IsClosed (boxSet a b) :=
  Optimization.isClosed_productSet fun _ ↦ isClosed_Icc

lemma convex_boxSet {m : ℕ} (a b : Fin m → ℝ) : Convex ℝ (boxSet a b) :=
  Optimization.convex_productSet fun i ↦ convex_Icc (a i) (b i)

/-- Coordinatewise decoupling of `Optimization.normalCone (boxSet a b) u_star` via
`Optimization.normalCone_productSet`. -/
theorem mem_normalCone_boxSet_iff {m : ℕ} (a b : Fin m → ℝ)
    (u_star v : EuclideanSpace ℝ (Fin m)) :
    v ∈ Optimization.normalCone (boxSet a b) u_star ↔
      u_star ∈ boxSet a b ∧
        ∀ i : Fin m, v i ∈ Optimization.normalCone (Icc (a i) (b i)) (u_star i) := by
  rw [boxSet_def, Optimization.normalCone_productSet, Optimization.mem_productSet_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ (Optimization.mem_normalCone_iff.mp (h i)).1, h⟩, fun h i ↦ h.2 i⟩

/-- Coordinatewise complementary slackness equivalence for `Optimization.normalCone (boxSet a b)`
when `∀ i, a i < b i`. -/
theorem mem_normalCone_boxSet_iff_complementaryMax {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i : Fin m, a i < b i) (u_star v : EuclideanSpace ℝ (Fin m)) :
    v ∈ Optimization.normalCone (boxSet a b) u_star ↔
      u_star ∈ boxSet a b ∧ ∀ i : Fin m, ComplementaryMax (a i) (b i) (u_star i) (v i) := by
  rw [mem_normalCone_boxSet_iff]
  exact and_congr_right fun hu ↦ forall_congr' fun i ↦
    (complementaryMax_iff_mem_normalCone (hab i) (hu i)).symm

/-- Coordinatewise maximization decoupling for separable `v ↦ Ψ + ∑ i, h i (v i)` over
`boxSet a b`. -/
theorem isMaxOn_separable_boxSet_iff {m : ℕ} {a b : Fin m → ℝ}
    (Ψ : ℝ) (h : Fin m → ℝ → ℝ) {u_star : EuclideanSpace ℝ (Fin m)} (hu : u_star ∈ boxSet a b) :
    IsMaxOn (fun v : EuclideanSpace ℝ (Fin m) ↦ Ψ + ∑ i : Fin m, h i (v i))
        (boxSet a b) u_star ↔
      ∀ i : Fin m, IsMaxOn (h i) (Icc (a i) (b i)) (u_star i) := by
  classical
  refine ⟨fun hmax i vi hvi ↦ ?_, fun hcoord v hv ↦ ?_⟩
  · let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update u_star i vi)
    have hv_mem : v ∈ boxSet a b := fun j ↦ by
      change Function.update u_star i vi j ∈ Icc (a j) (b j)
      by_cases hj : j = i
      · subst hj; simpa using hvi
      · simpa [hj] using hu j
    have hle := hmax hv_mem
    change Ψ + ∑ j : Fin m, h j (v j) ≤ Ψ + ∑ j : Fin m, h j (u_star j) at hle
    have hsplit_v : ∑ j : Fin m, h j (v j) =
        h i vi + ∑ j ∈ Finset.univ.erase i, h j (u_star j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ h j (v j)) (Finset.mem_univ i)]
      exact congrArg₂ (· + ·) (by change h i (Function.update u_star i vi i) = h i vi; simp)
        (Finset.sum_congr rfl fun j hj ↦ by
          change h j (Function.update u_star i vi j) = h j (u_star j)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have hsplit_u : ∑ j : Fin m, h j (u_star j) =
        h i (u_star i) + ∑ j ∈ Finset.univ.erase i, h j (u_star j) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ h j (u_star j)) (Finset.mem_univ i)).symm
    change h i vi ≤ h i (u_star i); linarith
  · change Ψ + ∑ i : Fin m, h i (v i) ≤ Ψ + ∑ i : Fin m, h i (u_star i)
    exact add_le_add_right (Finset.sum_le_sum fun i _ ↦ hcoord i (hv i)) Ψ

/-- Coordinatewise clamping formula for separable quadratic multi-input Hamiltonians on
`boxSet a b`. -/
theorem isMaxOn_separableQuad_boxSet_iff {m : ℕ} {a b β ρ : Fin m → ℝ}
    (hab : ∀ i : Fin m, a i ≤ b i) (hρ : ∀ i : Fin m, 0 < ρ i)
    (Ψ : ℝ) {u_star : EuclideanSpace ℝ (Fin m)} (hu : u_star ∈ boxSet a b) :
    IsMaxOn (fun v : EuclideanSpace ℝ (Fin m) ↦
        Ψ + ∑ i : Fin m, (β i * v i - (ρ i / 2) * v i ^ 2)) (boxSet a b) u_star ↔
      ∀ i : Fin m, u_star i = clampInterval (a i) (b i) (β i / ρ i) := by
  rw [isMaxOn_separable_boxSet_iff Ψ (fun i x ↦ β i * x - (ρ i / 2) * x ^ 2) hu]
  refine forall_congr' fun i ↦ ?_
  rw [show (fun x : ℝ ↦ β i * x - (ρ i / 2) * x ^ 2) = fun x ↦ 0 + β i * x - (ρ i / 2) * x ^ 2
    by ext x; ring]
  exact isMaxOn_quadHamiltonian_iff (hab i) (hρ i) (hu i)

/-- The 2D unit box `[0, 1]²` reusing `Optimization.unitBox`. -/
@[expose] def unitBox2D : Set (EuclideanSpace ℝ (Fin 2)) := Optimization.unitBox
lemma unitBox2D_def : unitBox2D = Optimization.unitBox := rfl
@[simp, grind =] lemma mem_unitBox2D_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ unitBox2D ↔ ∀ i : Fin 2, v i ∈ Icc (0 : ℝ) 1 := by
  rw [unitBox2D_def, Optimization.mem_unitBox_iff]; exact forall_congr' fun _ ↦ Iff.rfl
lemma unitBox2D_eq_boxSet : unitBox2D = boxSet (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) := by
  ext v; simp

/-- Figure 2 interior point `u*_A = (0.3, 0.7)`. -/
@[expose] noncomputable def fig2PtA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0.3 : ℝ), 0.7]
/-- Figure 2 right-edge point `u*_B = (1, 0.4)`. -/
@[expose] noncomputable def fig2PtB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0.4]
/-- Figure 2 top-right corner `u*_C = (1, 1)`. -/
@[expose] noncomputable def fig2PtC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
/-- Figure 2 top-left corner `u*_D = (0, 1)`. -/
@[expose] noncomputable def fig2PtD : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]

private lemma mem_normalCone_unitBox2D_of_coords {x₀ x₁ : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = x₀) (h1 : u 1 = x₁) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hx₁ : x₁ ∈ Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Optimization.normalCone unitBox2D u ↔
      ComplementaryMax 0 1 x₀ (v 0) ∧ ComplementaryMax 0 1 x₁ (v 1) := by
  have hu : u ∈ boxSet (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) := fun i ↦ by
    fin_cases i <;> [simpa [h0] using hx₀; simpa [h1] using hx₁]
  rw [unitBox2D_eq_boxSet, mem_normalCone_boxSet_iff_complementaryMax (fun _ ↦ zero_lt_one),
    and_iff_right hu, Fin.forall_fin_two, h0, h1]

private lemma compMax01_int {x y : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ComplementaryMax 0 1 x y ↔ y = 0 := by
  rw [complementaryMax_iff]
  exact ⟨fun h ↦ h.2.1 ⟨h0, h1⟩, fun hy ↦ ⟨fun h ↦ absurd h h0.ne', fun _ ↦ hy,
    fun h ↦ absurd h h1.ne⟩⟩

private lemma compMax01_zero (y : ℝ) : ComplementaryMax 0 1 0 y ↔ y ≤ 0 := by
  rw [complementaryMax_iff]
  exact ⟨fun h ↦ h.1 rfl, fun hy ↦ ⟨fun _ ↦ hy, fun h ↦ absurd h.1 (lt_irrefl 0),
    fun h ↦ absurd h zero_ne_one⟩⟩

private lemma compMax01_one (y : ℝ) : ComplementaryMax 0 1 1 y ↔ 0 ≤ y := by
  rw [complementaryMax_iff]
  exact ⟨fun h ↦ h.2.2 rfl, fun hy ↦ ⟨fun h ↦ absurd h one_ne_zero,
    fun h ↦ absurd h.2 (lt_irrefl 1), fun _ ↦ hy⟩⟩

/-- Figure 2 Regime A (interior point `(0.3, 0.7)`): the normal cone is `{0}`. -/
theorem fig2_interior_normalCone :
    Optimization.normalCone unitBox2D fig2PtA = {0} ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ Optimization.normalCone unitBox2D fig2PtA ↔ v 0 = 0 ∧ v 1 = 0 := by
  have hiff : ∀ v : EuclideanSpace ℝ (Fin 2),
      v ∈ Optimization.normalCone unitBox2D fig2PtA ↔ v 0 = 0 ∧ v 1 = 0 := fun v ↦ by
    rw [mem_normalCone_unitBox2D_of_coords (x₀ := 0.3) (x₁ := 0.7) rfl rfl
      (by norm_num) (by norm_num), compMax01_int (by norm_num) (by norm_num),
      compMax01_int (by norm_num) (by norm_num)]
  refine ⟨?_, hiff⟩
  ext v; rw [hiff, mem_singleton_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1], fun hv ↦ by subst hv; simp⟩

/-- Figure 2 Regime B (right edge `(1, 0.4)`): `v ∈ N_U(u*_B) ↔ 0 ≤ v 0 ∧ v 1 = 0`. -/
theorem fig2_rightEdge_normalCone (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Optimization.normalCone unitBox2D fig2PtB ↔ 0 ≤ v 0 ∧ v 1 = 0 := by
  rw [mem_normalCone_unitBox2D_of_coords (x₀ := 1) (x₁ := 0.4) rfl rfl
    (by norm_num) (by norm_num), compMax01_one, compMax01_int (by norm_num) (by norm_num)]

/-- Figure 2 Regime C (top-right corner `(1, 1)`): `v ∈ N_U(u*_C) ↔ 0 ≤ v 0 ∧ 0 ≤ v 1`. -/
theorem fig2_topRightCorner_normalCone (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Optimization.normalCone unitBox2D fig2PtC ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
  rw [mem_normalCone_unitBox2D_of_coords (x₀ := 1) (x₁ := 1) rfl rfl
    (by norm_num) (by norm_num), compMax01_one, compMax01_one]

/-- Figure 2 Regime D (top-left corner `(0, 1)`): `v ∈ N_U(u*_D) ↔ v 0 ≤ 0 ∧ 0 ≤ v 1`. -/
theorem fig2_topLeftCorner_normalCone (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Optimization.normalCone unitBox2D fig2PtD ↔ v 0 ≤ 0 ∧ 0 ≤ v 1 := by
  rw [mem_normalCone_unitBox2D_of_coords (x₀ := 0) (x₁ := 1) rfl rfl
    (by norm_num) (by norm_num), compMax01_zero, compMax01_one]

end MultiInputNormalCones

end Papers.arxiv_2604_05882
