module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.SqrtCalculus

import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial Cutoff Integration by Parts and Annulus Tail Bounds

Compactly supported smooth radial cutoff functions $\chi_R(x) = \psi((4 - \|x\|^2/R^2)/3)$,
cutoff error bounds for the second integration-by-parts identity on $(E, \mathrm{volume})$,
annulus and exterior-ball tail decay of $L^1$ functions, and the radial dyadic log-2 bound
used to eliminate boundary terms in `GeneralBochner`.

## Main declarations

- `radialCutoff`, `contDiff_radialCutoff`, `radialCutoff_nonneg`, `radialCutoff_le_one`,
  `radialCutoff_eq_one_of_norm_le`, `radialCutoff_eq_zero_of_two_mul_le_norm`,
  `exists_const_norm_grad_radialCutoff_le`.
- `tendsto_setIntegral_annulus_zero`, `tendsto_setIntegral_compl_ball_zero`.
- `cutoff_ibp_error_bound`, `radial_annulus_log_two_bound`.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary Euclidean cutoff estimates supporting `GeneralBochner`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section RadialCutoffAndBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Smooth radial cutoff equal to $1$ on $\overline{B(0, R)}$ and $0$ outside $B(0, 2R)$. -/
def radialCutoff (R : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((4 - ‖x‖ ^ 2 / R ^ 2) / 3)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `radialCutoff R` is $C^\infty$ on $E$. -/
theorem contDiff_radialCutoff (R : ℝ) {n : ℕ∞} : ContDiff ℝ n (radialCutoff (E := E) R) := by
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (fun x : E ↦ (4 - ‖x‖ ^ 2 / R ^ 2) / 3) :=
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (R ^ 2))).div_const 3)
  exact Real.smoothTransition.contDiff.comp h1

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `radialCutoff R x` is nonnegative everywhere. -/
theorem radialCutoff_nonneg (R : ℝ) (x : E) : 0 ≤ radialCutoff R x :=
  Real.smoothTransition.nonneg _

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `radialCutoff R x ≤ 1` everywhere. -/
theorem radialCutoff_le_one (R : ℝ) (x : E) : radialCutoff R x ≤ 1 :=
  Real.smoothTransition.le_one _

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `radialCutoff R x = 1` whenever `‖x‖ ≤ R`. -/
theorem radialCutoff_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialCutoff R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hsq : ‖x‖ ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hR)]
    nlinarith [norm_nonneg x]
  linarith

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `radialCutoff R x = 0` whenever `2 * R ≤ ‖x‖`. -/
theorem radialCutoff_eq_zero_of_two_mul_le_norm {R : ℝ} (hR : 0 < R) {x : E}
    (hx : 2 * R ≤ ‖x‖) : radialCutoff R x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hsq : 4 ≤ ‖x‖ ^ 2 / R ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hR)]
    nlinarith [norm_nonneg x]
  linarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma fderiv_radialCutoff_eq_zero_of_not_mem_annulus {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∉ closedBall (0 : E) (2 * R) \ ball (0 : E) R) :
    fderiv ℝ (radialCutoff R) x = 0 := by
  rw [Set.mem_sdiff, not_and_or, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
    not_le, not_not] at hx
  rcases hx with hgt | hlt
  · have hev : radialCutoff R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : E | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact radialCutoff_eq_zero_of_two_mul_le_norm hR hy.le
    rw [hev.fderiv_eq]
    simp
  · have hev : radialCutoff R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have hopen : IsOpen (ball (0 : E) R) := isOpen_ball
      filter_upwards [hopen.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hlt)]
        with y hy
      exact radialCutoff_eq_one_of_norm_le hR (mem_ball_zero_iff.mp hy).le
    rw [hev.fderiv_eq]
    simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Gradient support and $O(1/R)$ bound for `radialCutoff R`. -/
theorem exists_const_norm_grad_radialCutoff_le :
    ∃ C_χ > 0, ∀ {R : ℝ}, 0 < R →
      (∀ x ∉ closedBall (0 : E) (2 * R) \ ball (0 : E) R, ∇ (radialCutoff R) x = 0) ∧
      (∀ x : E, ‖∇ (radialCutoff R) x‖ ≤ C_χ / R) := by
  set M : ℝ := sSup ((fun t : ℝ ↦ |deriv Real.smoothTransition t|) '' Icc 0 1)
  have hcont_d : Continuous (fun t : ℝ ↦ |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  have hbdd : BddAbove ((fun t : ℝ ↦ |deriv Real.smoothTransition t|) '' Icc 0 1) :=
    (isCompact_Icc.image hcont_d).bddAbove
  have hderiv_le : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ max M 0 := by
    intro t
    by_cases ht0 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht0] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · by_cases ht1 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht1] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const, abs_zero]
        exact le_max_right _ _
      · have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp ht0, not_lt.mp ht1⟩
        exact (le_csSup hbdd ⟨t, ht_icc, rfl⟩).trans (le_max_left _ _)
  refine ⟨4 * max M 0 / 3 + 1, by positivity, fun {R} hR ↦ ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩⟩
  · change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialCutoff R) x) = 0
    rw [fderiv_radialCutoff_eq_zero_of_not_mem_annulus hR hx, map_zero]
  · by_cases hx : x ∈ closedBall (0 : E) (2 * R) \ ball (0 : E) R
    · have hx_norm : ‖x‖ ≤ 2 * R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
      have harg_fd : HasFDerivAt (fun y : E ↦ (4 - ‖y‖ ^ 2 / R ^ 2) / 3)
          ((-(2 / (3 * R ^ 2))) • innerSL ℝ x) x := by
        have hns : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
          have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
          convert h using 1
          ext v
          simp
        have hmul := (((hns.const_mul (R ^ 2)⁻¹).neg).const_add (4 : ℝ)).const_mul (3 : ℝ)⁻¹
        refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
        · dsimp only
          simp only [Pi.neg_apply]
          ring
        · ext v
          simp only [smul_apply, smul_eq_mul, neg_apply, innerSL_apply_apply]
          ring
      have hcomp := harg_fd.smoothTransition
      change HasFDerivAt (radialCutoff R) _ x at hcomp
      have hgrad_norm : ‖∇ (radialCutoff R) x‖ = ‖fderiv ℝ (radialCutoff R) x‖ := by
        change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialCutoff R) x)‖ = _
        exact LinearIsometryEquiv.norm_map _ _
      have hinner_norm : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ by
          simpa using abs_real_inner_le_norm x v
      rw [hgrad_norm, hcomp.fderiv, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * R ^ 2))]
      calc |deriv Real.smoothTransition ((4 - ‖x‖ ^ 2 / R ^ 2) / 3)| * (2 / (3 * R ^ 2)) *
              ‖innerSL ℝ x‖
          ≤ max M 0 * (2 / (3 * R ^ 2)) * (2 * R) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hderiv_le _) (by positivity))
              (hinner_norm.trans hx_norm) (norm_nonneg _) (by positivity)
        _ = (4 * max M 0 / 3) / R := by field_simp [hR.ne']; ring
        _ ≤ (4 * max M 0 / 3 + 1) / R :=
            div_le_div_of_nonneg_right (by linarith) hR.le
    · change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialCutoff R) x)‖ ≤ _
      rw [fderiv_radialCutoff_eq_zero_of_not_mem_annulus hR hx, map_zero, norm_zero]
      positivity

/-- Annulus integral of a nonnegative $L^1$ function tends to $0$ as $R \to \infty$. -/
theorem tendsto_setIntegral_annulus_zero {f : E → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ x : E, 0 ≤ f x) :
    Tendsto (fun R : ℝ ↦ ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R, f x)
      atTop (𝓝 0) := by
  have hrew : (fun R : ℝ ↦ ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R, f x) =
      fun R : ℝ ↦ ∫ x : E, (closedBall (0 : E) (2 * R) \ ball (0 : E) R).indicator f x := by
    ext R
    rw [integral_indicator (measurableSet_closedBall.diff measurableSet_ball)]
  rw [hrew]
  simpa using tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (F := fun R : ℝ ↦ (closedBall (0 : E) (2 * R) \ ball (0 : E) R).indicator f)
    (f := fun _ : E ↦ (0 : ℝ)) f
    (Eventually.of_forall fun R ↦ (hf.aestronglyMeasurable.indicator
      (measurableSet_closedBall.diff measurableSet_ball)))
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hf0 y) _)]
      by_cases hx : x ∈ closedBall (0 : E) (2 * R) \ ball (0 : E) R
      · simp [hx]
      · simp [hx, hf0 x])
    hf
    (Eventually.of_forall fun x ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖x‖] with R hR
      have hx_not : x ∉ closedBall (0 : E) (2 * R) \ ball (0 : E) R := fun h ↦ by
        have hx_ge : R ≤ ‖x‖ := by
          simpa [Metric.mem_ball, dist_zero_right] using h.2
        linarith
      exact (Set.indicator_of_notMem hx_not f).symm)

/-- Exterior ball integral $\int_{\|x\| \ge c R} f(x)\,dx$ tends to $0$ as $R \to \infty$. -/
theorem tendsto_setIntegral_compl_ball_zero {f : E → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ x : E, 0 ≤ f x) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℝ ↦ ∫ x in (ball (0 : E) (c * R))ᶜ, f x) atTop (𝓝 0) := by
  have hrew : (fun R : ℝ ↦ ∫ x in (ball (0 : E) (c * R))ᶜ, f x) =
      fun R : ℝ ↦ ∫ x : E, (ball (0 : E) (c * R))ᶜ.indicator f x := by
    ext R
    rw [integral_indicator measurableSet_ball.compl]
  rw [hrew]
  simpa using tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (F := fun R : ℝ ↦ (ball (0 : E) (c * R))ᶜ.indicator f)
    (f := fun _ : E ↦ (0 : ℝ)) f
    (Eventually.of_forall fun R ↦ (hf.aestronglyMeasurable.indicator measurableSet_ball.compl))
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hf0 y) _)]
      by_cases hx : x ∈ (ball (0 : E) (c * R))ᶜ
      · simp [hx]
      · simp [hx, hf0 x])
    hf
    (Eventually.of_forall fun x ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (‖x‖ / c)] with R hR
      have hx_not : x ∉ (ball (0 : E) (c * R))ᶜ := by
        rw [Set.mem_compl_iff, not_not, Metric.mem_ball, dist_zero_right]
        exact (div_lt_iff₀' hc).mp hR
      exact (Set.indicator_of_notMem hx_not f).symm)

/-- Cutoff integration-by-parts error identity for $\int u \langle \nabla \Delta \sqrt{u},
\nabla \sqrt{u} \rangle + \int u (\Delta \sqrt{u})^2 + \int \Delta \sqrt{u}
\langle \nabla \sqrt{u}, \nabla u \rangle$ with cutoff `radialCutoff R`. -/
theorem cutoff_ibp_error_eq {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (hu_pos : ∀ x : E, 0 < u x) {R : ℝ} (hR : 0 < R) :
    let v : E → ℝ := fun y ↦ √(u y)
    let χ : E → ℝ := radialCutoff R
    (∫ x : E, χ x * (u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ)) +
        (∫ x : E, χ x * (u x * (Δ v x) ^ 2)) +
        (∫ x : E, χ x * (Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ)) =
      -(∫ x : E, u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ) := by
  intro v χ
  set b := stdOrthonormalBasis ℝ E
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hχ_cd : ContDiff ℝ 1 χ := contDiff_radialCutoff (E := E) R (n := 1)
  have hv_cd : ContDiff ℝ 3 v := by
    have hv_eq : v = fun y : E ↦ (u y) ^ ((1 : ℝ) / 2) := funext fun y ↦ Real.sqrt_eq_rpow (u y)
    rw [hv_eq]
    exact hu.rpow_const_of_ne fun x ↦ (hu_pos x).ne'
  have hv2 : ContDiff ℝ 2 v := hv_cd.of_le (by norm_num)
  have hlapv_cd : ContDiff ℝ 1 (Δ v) := hv_cd.laplacian (by norm_num)
  have hgrad_u_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu.continuous_fderiv (by norm_num))
  have hgrad_v_cont : Continuous (∇ v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv_cd.continuous_fderiv (by norm_num))
  have _hgrad_lapv_cont : Continuous (∇ (Δ v)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hlapv_cd.continuous_fderiv one_ne_zero)
  have hgrad_χ_cont : Continuous (∇ χ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ_cd.continuous_fderiv one_ne_zero)
  have hint_comp : ∀ {φ : E → ℝ}, Continuous φ →
      (∀ x ∉ closedBall (0 : E) (2 * R), φ x = 0) → Integrable φ volume := by
    intro φ hφ_cont hφ_zero
    refine hφ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R))
        fun x hx ↦ ?_)
    by_contra hnot
    exact hx (hφ_zero x hnot)
  have hχ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), χ x = 0 := fun x hx ↦ by
    have hx_gt : 2 * R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact radialCutoff_eq_zero_of_two_mul_le_norm hR hx_gt.le
  have hdχ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), fderiv ℝ χ x = 0 := fun x hx ↦
    fderiv_radialCutoff_eq_zero_of_not_mem_annulus hR fun h ↦ hx h.1
  have hgrad_χ_zero : ∀ x ∉ closedBall (0 : E) (2 * R), ∇ χ x = 0 := fun x hx ↦ by
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x) = 0
    rw [hdχ_zero x hx, map_zero]
  set f : Fin (finrank ℝ E) → E → ℝ := fun i x ↦ χ x * u x * fderiv ℝ v x (b i)
  have hf_cd : ∀ i, ContDiff ℝ 1 (f i) := fun i ↦
    (hχ_cd.mul hu1).mul ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
      (hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _))
  have hf_deriv : ∀ i x, fderiv ℝ (f i) x (b i) =
      fderiv ℝ χ x (b i) * u x * fderiv ℝ v x (b i) +
        χ x * fderiv ℝ u x (b i) * fderiv ℝ v x (b i) +
        χ x * u x * iteratedFDeriv ℝ 2 v x ![b i, b i] := by
    intro i x
    have hdχ := (hχ_cd.differentiable one_ne_zero x).hasFDerivAt
    have hdu := (hu1.differentiable one_ne_zero x).hasFDerivAt
    have hdv_i : HasFDerivAt (fun z : E ↦ fderiv ℝ v z (b i))
        (fderiv ℝ (fun z : E ↦ fderiv ℝ v z (b i)) x) x :=
      (((hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply
        contDiff_const).differentiable one_ne_zero x).hasFDerivAt
    have hd2_v : fderiv ℝ (fun z : E ↦ fderiv ℝ v z (b i)) x (b i) =
        iteratedFDeriv ℝ 2 v x ![b i, b i] := by
      have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
        (hv2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
      rw [fderiv_clm_apply hdv (differentiableAt_const (b i)), iteratedFDeriv_two_apply]
      simp
    dsimp only [f]
    rw [((hdχ.fun_mul hdu).fun_mul hdv_i).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hd2_v]
    ring
  have hibp_i : ∀ i : Fin (finrank ℝ E),
      ∫ x : E, f i x * fderiv ℝ (Δ v) x (b i) =
        -∫ x : E, fderiv ℝ (f i) x (b i) * Δ v x := fun i ↦ by
    have h1 : Integrable (fun x : E ↦ fderiv ℝ (f i) x (b i) * Δ v x) volume :=
      hint_comp ((((hf_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hlapv_cd.continuous) fun x hx ↦ by
          rw [hf_deriv i x, hχ_zero x hx, hdχ_zero x hx]
          simp
    have h2 : Integrable (fun x : E ↦ f i x * fderiv ℝ (Δ v) x (b i)) volume :=
      hint_comp ((hf_cd i).continuous.mul
        ((hlapv_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)) fun x hx ↦ by
          simp [f, hχ_zero x hx]
    have h3 : Integrable (fun x : E ↦ f i x * Δ v x) volume :=
      hint_comp ((hf_cd i).continuous.mul hlapv_cd.continuous) fun x hx ↦ by
        simp [f, hχ_zero x hx]
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
      h1 h2 h3 (fun x _ ↦ (hf_cd i).differentiable one_ne_zero x)
      (fun x _ ↦ hlapv_cd.differentiable one_ne_zero x)
    linarith
  have h2_int : Integrable (fun x : E ↦ χ x * (u x * (Δ v x) ^ 2)) volume :=
    hint_comp (hχ_cd.continuous.mul (hu.continuous.mul (hv2.continuous_laplacian.pow 2)))
      fun x hx ↦ by simp [hχ_zero x hx]
  have h3_int : Integrable (fun x : E ↦ χ x * (Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ)) volume :=
    hint_comp (hχ_cd.continuous.mul
      (hv2.continuous_laplacian.mul (hgrad_v_cont.inner hgrad_u_cont)))
      fun x hx ↦ by simp [hχ_zero x hx]
  have herr_int : Integrable (fun x : E ↦ u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ) volume :=
    hint_comp ((hu.continuous.mul hv2.continuous_laplacian).mul
      (hgrad_v_cont.inner hgrad_χ_cont))
      fun x hx ↦ by simp [hgrad_χ_zero x hx]
  have hlhs_sum : (fun x : E ↦ χ x * (u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ)) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), f i x * fderiv ℝ (Δ v) x (b i) := by
    ext x
    rw [inner_gradient_eq_sum_fderiv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    ring
  have hrhs_sum : (fun x : E ↦ χ x * (u x * (Δ v x) ^ 2) +
      χ x * (Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ) + u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), fderiv ℝ (f i) x (b i) * Δ v x := by
    ext x
    have hlap_x : Δ v x = ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 v x ![b i, b i] := by
      rw [laplacian_eq_traceL_iteratedFDeriv]
      simp [b]
    rw [inner_gradient_eq_sum_fderiv, inner_gradient_eq_sum_fderiv,
      show χ x * (u x * (Δ v x) ^ 2) = χ x * u x * Δ v x * Δ v x by ring]
    conv_lhs =>
      lhs; lhs; lhs; rhs; rw [hlap_x]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf_deriv i x]
    ring
  have hfi2_int : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ f i x * fderiv ℝ (Δ v) x (b i)) volume := fun i ↦
    hint_comp ((hf_cd i).continuous.mul
      ((hlapv_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      fun x hx ↦ by simp [f, hχ_zero x hx]
  have hfi1_int : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ fderiv ℝ (f i) x (b i) * Δ v x) volume := fun i ↦
    hint_comp ((((hf_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hlapv_cd.continuous) fun x hx ↦ by
        rw [hf_deriv i x, hχ_zero x hx, hdχ_zero x hx]
        simp
  have hsum_eq : (∫ x : E, χ x * (u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ)) =
      -((∫ x : E, χ x * (u x * (Δ v x) ^ 2)) +
        (∫ x : E, χ x * (Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ)) +
        (∫ x : E, u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ)) := by
    have hadd123 : ∫ x : E, χ x * (u x * (Δ v x) ^ 2) +
          χ x * (Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ) + u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ =
        (∫ x : E, χ x * (u x * (Δ v x) ^ 2)) +
          (∫ x : E, χ x * (Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ)) +
          (∫ x : E, u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ) := by
      have ha := integral_add (h2_int.add h3_int) herr_int
      have hb := integral_add h2_int h3_int
      simp only [Pi.add_apply] at ha hb
      rw [ha, hb]
    rw [hlhs_sum, integral_finsetSum Finset.univ fun i _ ↦ hfi2_int i]
    simp_rw [hibp_i]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun i _ ↦ hfi1_int i,
      ← hrhs_sum, hadd123]
  linarith

/-- Cutoff integration-by-parts error bound for $\int u \langle \nabla \Delta \sqrt{u},
\nabla \sqrt{u} \rangle + \int u (\Delta \sqrt{u})^2 + \int \Delta \sqrt{u}
\langle \nabla \sqrt{u}, \nabla u \rangle$ with cutoff `radialCutoff R`. -/
theorem cutoff_ibp_error_bound {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (hu_pos : ∀ x : E, 0 < u x) {R : ℝ} (hR : 0 < R) :
    let v : E → ℝ := fun y ↦ √(u y)
    let χ : E → ℝ := radialCutoff R
    |(∫ x : E, χ x * (u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ)) +
        (∫ x : E, χ x * (u x * (Δ v x) ^ 2)) +
        (∫ x : E, χ x * (Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ))| ≤
      ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
        |u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ| := by
  intro v χ
  rw [cutoff_ibp_error_eq hu hu_pos hR, abs_neg]
  calc |∫ x : E, u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ|
      ≤ ∫ x : E, |u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ| := abs_integral_le_integral_abs
    _ = ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
          |u x * Δ v x * ⟪∇ v x, ∇ χ x⟫_ℝ| := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        have hgx : ∇ χ x = 0 := by
          change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x) = 0
          rw [fderiv_radialCutoff_eq_zero_of_not_mem_annulus hR hx, map_zero]
        simp [hgx]

/-- Radial dyadic $\log 2$ integral bound over $s \le \tau \le t$ in dimension $d \ge 1$:
$$\int_s^t \tau^{d-1} \left(\int_{1 \le \|z\| \le 2} g(\tau z)\,dz\right)\,d\tau \le
  (\log 2) \int_{\|x\| \ge s} g(x)\,dx.$$ -/
theorem radial_annulus_log_two_bound (hdim : 1 ≤ finrank ℝ E)
    {g : E → ℝ} (hg_cont : Continuous g) (hg0 : ∀ x : E, 0 ≤ g x)
    (hg_int : Integrable g volume) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ τ in s..t, τ ^ (finrank ℝ E - 1) *
        (∫ z in closedBall (0 : E) 2 \ ball (0 : E) 1, g (τ • z)) ≤
      Real.log 2 * ∫ x in (ball (0 : E) s)ᶜ, g x := by
  set S : Set E := closedBall (0 : E) 2 \ ball (0 : E) 1
  have hS_meas : MeasurableSet S := measurableSet_closedBall.diff measurableSet_ball
  set d := finrank ℝ E
  have hint_fn : Continuous (fun τ : ℝ ↦ ∫ z in S, g (τ • z)) := by
    refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := τ₀ - 1) (b := τ₀ + 1)).prod
      (isCompact_closedBall (0 : E) 2)).exists_bound_of_continuousOn
      (hg_cont.comp (continuous_fst.smul continuous_snd)).continuousOn
    have hμS_fin : volume S < (⊤ : ℝ≥0∞) :=
      (measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top
    have hbound_int : Integrable (fun _ : E ↦ M) (volume.restrict S) :=
      integrableOn_const hμS_fin.ne
    refine continuousAt_of_dominated ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun τ ↦
        (hg_cont.comp (continuous_const_smul τ)).continuousOn.aestronglyMeasurable hS_meas
    · filter_upwards [ball_mem_nhds τ₀ zero_lt_one] with τ hτ
      filter_upwards [ae_restrict_mem hS_meas] with z hz
      have hτ_mem : τ ∈ Icc (τ₀ - 1) (τ₀ + 1) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
        exact ⟨by linarith, by linarith⟩
      exact hM (τ, z) ⟨hτ_mem, hz.1⟩
    · exact Eventually.of_forall fun z ↦
        (hg_cont.comp (continuous_id.smul continuous_const)).continuousAt
  have hcont_inner : Continuous (fun τ : ℝ ↦ τ ^ (d - 1) * ∫ z in S, g (τ • z)) :=
    (continuous_id.pow (d - 1)).mul hint_fn
  have hlhs_int : IntegrableOn (fun τ : ℝ ↦ τ ^ (d - 1) * ∫ z in S, g (τ • z))
      (Set.Ioc s t) volume :=
    hcont_inner.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hrhs_int : IntegrableOn g (ball (0 : E) s)ᶜ volume := hg_int.integrableOn
  have hrhs_nn : 0 ≤ Real.log 2 * ∫ x in (ball (0 : E) s)ᶜ, g x :=
    mul_nonneg (Real.log_nonneg one_le_two)
      (setIntegral_nonneg measurableSet_ball.compl fun x _ ↦ hg0 x)
  rw [intervalIntegral.integral_of_le hst, ← ENNReal.ofReal_le_ofReal_iff hrhs_nn]
  let K : ℝ × E → ℝ≥0∞ := fun p ↦
    if p.1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * p.1 then ENNReal.ofReal p.1⁻¹ * ENNReal.ofReal (g p.2) else 0
  have hK_meas : Measurable K := by
    have hset : IsClosed {p : ℝ × E | p.1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * p.1} :=
      (isClosed_le continuous_fst (continuous_norm.comp continuous_snd)).inter
        (isClosed_le (continuous_norm.comp continuous_snd) (continuous_const.mul continuous_fst))
    have hfn : Measurable (fun p : ℝ × E ↦ ENNReal.ofReal p.1⁻¹ * ENNReal.ofReal (g p.2)) :=
      ((measurable_fst.inv).ennreal_ofReal).mul
        ((hg_cont.comp continuous_snd).measurable.ennreal_ofReal)
    exact Measurable.ite hset.measurableSet hfn measurable_const
  have hlhs_enn : ENNReal.ofReal (∫ τ in Set.Ioc s t, τ ^ (d - 1) * ∫ z in S, g (τ • z)) =
      ∫⁻ τ in Set.Ioc s t, ∫⁻ x in (ball (0 : E) s)ᶜ, K (τ, x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
        mul_nonneg (pow_nonneg (hs.trans hτ.1).le _)
          (setIntegral_nonneg hS_meas fun z _ ↦ hg0 _))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := hs.trans hτ.1
    have hpow_simp : τ ^ (d - 1) * (τ ^ d)⁻¹ = τ⁻¹ := by
      have h1 : τ ^ d = τ ^ (d - 1) * τ := by
        rw [← pow_succ, Nat.sub_add_cancel hdim]
      rw [h1]
      field_simp [hτ_pos.ne']
    rw [Measure.setIntegral_comp_smul_of_pos volume g S hτ_pos, smul_eq_mul, ← mul_assoc, hpow_simp,
      ENNReal.ofReal_mul (inv_nonneg.mpr hτ_pos.le),
      ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ fun x ↦ hg0 x),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hτS_meas : MeasurableSet (τ • S) := by
      have hpre : τ • S = (fun x : E ↦ τ⁻¹ • x) ⁻¹' S := by
        ext x
        exact Set.mem_smul_set_iff_inv_smul_mem₀ hτ_pos.ne' _ _
      rw [hpre]
      exact hS_meas.preimage (continuous_const_smul τ⁻¹).measurable
    rw [← lintegral_indicator hτS_meas, ← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_congr fun x ↦ ?_
    have hmem_τS : x ∈ τ • S ↔ τ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * τ := by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hτ_pos.ne']
      simp only [S, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ_pos), not_lt, inv_mul_eq_div]
      constructor
      · rintro ⟨hle, hge⟩
        exact ⟨(one_le_div hτ_pos).mp hge, (div_le_iff₀ hτ_pos).mp hle⟩
      · rintro ⟨hge, hle⟩
        exact ⟨(div_le_iff₀ hτ_pos).mpr hle, (one_le_div hτ_pos).mpr hge⟩
    by_cases hx_mem : τ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * τ
    · have hx_compl : x ∈ (ball (0 : E) s)ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        exact (hτ.1.le).trans hx_mem.1
      rw [Set.indicator_of_mem (hmem_τS.mpr hx_mem), Set.indicator_of_mem hx_compl]
      simp [K, hx_mem]
    · rw [Set.indicator_of_notMem (mt hmem_τS.mp hx_mem)]
      by_cases hxc : x ∈ (ball (0 : E) s)ᶜ
      · rw [Set.indicator_of_mem hxc]
        simp [K, hx_mem]
      · rw [Set.indicator_of_notMem hxc]
  have hrhs_enn : ENNReal.ofReal (Real.log 2 * ∫ x in (ball (0 : E) s)ᶜ, g x) =
      ENNReal.ofReal (Real.log 2) * ∫⁻ x in (ball (0 : E) s)ᶜ, ENNReal.ofReal (g x) := by
    rw [ENNReal.ofReal_mul (Real.log_nonneg one_le_two),
      ofReal_integral_eq_lintegral_ofReal hrhs_int (ae_of_all _ fun x ↦ hg0 x)]
  rw [hlhs_enn, hrhs_enn, lintegral_lintegral_swap (μ := volume.restrict (Set.Ioc s t))
    (ν := volume.restrict (ball (0 : E) s)ᶜ) (f := fun τ x ↦ K (τ, x)) hK_meas.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball.compl fun x hx ↦ ?_
  have hx_ge : s ≤ ‖x‖ := by
    simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hs hx_ge
  have hx_half_pos : 0 < ‖x‖ / 2 := half_pos hx_pos
  have hx_half_le : ‖x‖ / 2 ≤ ‖x‖ := by linarith
  have hlog_eq : ∫⁻ τ in Set.Ioc (‖x‖ / 2) ‖x‖, ENNReal.ofReal τ⁻¹ =
      ENNReal.ofReal (Real.log 2) := by
    have hint_inv : IntegrableOn (fun τ : ℝ ↦ τ⁻¹) (Set.Ioc (‖x‖ / 2) ‖x‖) volume :=
      (continuousOn_id.inv₀ (s := Set.Icc (‖x‖ / 2) ‖x‖) fun τ hτ ↦
        (lt_of_lt_of_le hx_half_pos hτ.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
          inv_nonneg.mpr (lt_trans hx_half_pos hτ.1).le),
      ← intervalIntegral.integral_of_le hx_half_le,
      integral_inv_of_pos hx_half_pos hx_pos]
    congr 1
    field_simp [hx_pos.ne']
  calc ∫⁻ τ in Set.Ioc s t, K (τ, x)
      ≤ ∫⁻ τ in Set.Icc (‖x‖ / 2) ‖x‖, ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (g x) := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun τ ↦ ?_
        by_cases hτ_ioc : τ ∈ Set.Ioc s t
        · rw [Set.indicator_of_mem hτ_ioc]
          by_cases hτ_mem : τ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * τ
          · have hτ_icc : τ ∈ Set.Icc (‖x‖ / 2) ‖x‖ := ⟨by linarith, hτ_mem.1⟩
            rw [Set.indicator_of_mem hτ_icc]
            simp [K, hτ_mem]
          · simp [K, hτ_mem]
        · rw [Set.indicator_of_notMem hτ_ioc]
          exact zero_le
    _ = ∫⁻ τ in Set.Ioc (‖x‖ / 2) ‖x‖, ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (g x) :=
        setLIntegral_congr Ioc_ae_eq_Icc.symm
    _ = (∫⁻ τ in Set.Ioc (‖x‖ / 2) ‖x‖, ENNReal.ofReal τ⁻¹) * ENNReal.ofReal (g x) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (g x) := by rw [hlog_eq]

end RadialCutoffAndBounds

end Papers.arxiv_2601_12944
