module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Hsuan Ho, "The Ding--Song--Sun
   inequality via a maximum principle", arXiv:2609.10528, https://arxiv.org/abs/2609.10528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10528.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# One-Site Comparison, Sub-Gaussian Tail Bounds, and Benchmark Potentials

This module formalizes Section 2 (`\label{lem:one-site}`) and Remark 1.2 of Fu-Hsuan Ho,
*The Ding--Song--Sun inequality via a maximum principle* (`arXiv:2609.10528`):
1. Structural and derivative properties of `IsEMNPotential a V` and sub-Gaussian tail bounds.
2. One-site log-moment generating function and magnetization smoothness.
3. Lemma 2.1 (`\label{lem:one-site}`): closure properties and one-site comparison inequality.
4. Remark 1.2 benchmark potentials (`\varphi^4` and sinh-Gordon) and Gibbs weight integrability.
-/

public section
namespace Papers.arxiv_2609_10528
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Structural & Derivative Properties of `IsEMNPotential` and Gaussian Tail Bounds -/

theorem zero_mem_emnPosSupport {a : ℝ≥0∞} (ha : 0 < a) : (0 : ℝ) ∈ emnPosSupport a := by
  rw [mem_emnPosSupport_iff]; exact ⟨le_rfl, by simpa using ha⟩

theorem IsEMNPotential.pos {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) : 0 < a :=
  (isEMNPotential_iff.mp h).1

theorem IsEMNPotential.contDiffOn {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) :
    ContDiffOn ℝ 1 V (emnSupport a) := (isEMNPotential_iff.mp h).2.1

theorem IsEMNPotential.even {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V)
    {x : ℝ} (hx : x ∈ emnSupport a) : V (-x) = V x := (isEMNPotential_iff.mp h).2.2.1 x hx

theorem IsEMNPotential.convexOn_deriv {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) :
    ConvexOn ℝ (emnPosSupport a) (deriv V) := (isEMNPotential_iff.mp h).2.2.2.1

theorem IsEMNPotential.integrableOn_exp_neg {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) :
    IntegrableOn (fun x ↦ Real.exp (-V x)) (emnSupport a) volume :=
  (isEMNPotential_iff.mp h).2.2.2.2

theorem IsEMNPotential.continuousOn {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) :
    ContinuousOn V (emnSupport a) := h.contDiffOn.continuousOn

theorem IsEMNPotential.differentiableOn {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) :
    DifferentiableOn ℝ V (emnSupport a) := h.contDiffOn.differentiableOn one_ne_zero

theorem IsEMNPotential.differentiableAt {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V)
    {x : ℝ} (hx : x ∈ emnSupport a) : DifferentiableAt ℝ V x :=
  h.differentiableOn.differentiableAt ((isOpen_emnSupport a).mem_nhds hx)

theorem IsEMNPotential.continuousOn_deriv {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) :
    ContinuousOn (deriv V) (emnSupport a) :=
  h.contDiffOn.continuousOn_deriv_of_isOpen (isOpen_emnSupport a) le_rfl

theorem IsEMNPotential.aestronglyMeasurable_emnPotentialDensity {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) : AEStronglyMeasurable (emnPotentialDensity a V) volume :=
  h.integrable_emnPotentialDensity.aestronglyMeasurable

theorem IsEMNPotential.deriv_neg {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V)
    {x : ℝ} (hx : x ∈ emnSupport a) : deriv V (-x) = -deriv V x := by
  have hd_nx : HasDerivAt V (deriv V (-x)) (-x) :=
    (h.differentiableAt (neg_mem_emnSupport_iff.mpr hx)).hasDerivAt
  have hd_comp : HasDerivAt (fun y ↦ V (-y)) (deriv V (-x) * -1) x :=
    HasDerivAt.comp x hd_nx (hasDerivAt_neg x)
  have heq : (fun y ↦ V (-y)) =ᶠ[𝓝 x] V := by
    filter_upwards [(isOpen_emnSupport a).mem_nhds hx] with y hy; exact h.even hy
  linarith [(hd_comp.congr_of_eventuallyEq heq.symm).deriv]

theorem IsEMNPotential.deriv_zero {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) :
    deriv V 0 = 0 := by
  have h0 := h.deriv_neg (zero_mem_emnSupport h.pos); rw [neg_zero] at h0; linarith

theorem IsEMNPotential.deriv_div_le_deriv_div {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V)
    {x₀ x : ℝ} (hx₀ : 0 < x₀) (hle : x₀ ≤ x) (hx : x ∈ emnPosSupport a) :
    deriv V x₀ / x₀ ≤ deriv V x / x := by
  have h0 : (0 : ℝ) ∈ emnPosSupport a := zero_mem_emnPosSupport h.pos
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hle
  have hx₀_mem : x₀ ∈ emnPosSupport a := by
    rw [mem_emnPosSupport_iff] at hx ⊢
    exact ⟨hx₀.le, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hx.2⟩
  simpa [h.deriv_zero] using h.convexOn_deriv.secant_mono h0 hx₀_mem hx hx₀.ne' hxpos.ne' hle

theorem IsEMNPotential.mul_div_le_deriv {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V)
    {x₀ x : ℝ} (hx₀ : 0 < x₀) (hle : x₀ ≤ x) (hx : x ∈ emnPosSupport a) :
    (deriv V x₀ / x₀) * x ≤ deriv V x :=
  (le_div_iff₀ (lt_of_lt_of_le hx₀ hle)).mp (h.deriv_div_le_deriv_div hx₀ hle hx)

theorem IsEMNPotential.exists_pos_deriv_of_top {V : ℝ → ℝ} (h : IsEMNPotential ⊤ V) :
    ∃ x₀ > 0, 0 < deriv V x₀ := by
  by_contra! hle
  have hanti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (h.continuousOn.mono (by simp))
      (h.differentiableOn.mono (by simp)) fun x hx ↦ by rw [interior_Ici] at hx; exact hle x hx
  have hV_le : ∀ x ∈ Ici (0 : ℝ), V x ≤ V 0 := fun x hx ↦ hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  have hint_Ici : IntegrableOn (fun x ↦ Real.exp (-V x)) (Ici 0) volume :=
    h.integrableOn_exp_neg.mono_set (by simp)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-V 0)) (Ici (0 : ℝ)) volume := by
    refine hint_Ici.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_le_neg (hV_le x hx))
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with hzero | hlt
  · exact (Real.exp_pos (-V 0)).ne' (eNorm_eq_zero.mp hzero)
  · simp [Real.volume_Ici] at hlt

theorem IsEMNPotential.exists_quadratic_lower_bound {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) : ∃ c₀ > 0, ∃ C : ℝ, ∀ x ∈ emnSupport a, c₀ * x ^ 2 - C ≤ V x := by
  rcases eq_or_ne a ⊤ with rfl | ha_ne
  · obtain ⟨x₀, hx₀_pos, hderiv_pos⟩ := h.exists_pos_deriv_of_top
    let c₀ : ℝ := deriv V x₀ / (2 * x₀); have hc₀_pos : 0 < c₀ := div_pos hderiv_pos (by linarith)
    let g : ℝ → ℝ := fun x ↦ V x - c₀ * x ^ 2
    have hdiff_V : Differentiable ℝ V := fun x ↦ h.differentiableAt (by simp)
    have hdiff_g : Differentiable ℝ g := hdiff_V.sub ((differentiable_id.pow 2).const_mul c₀)
    have hmono_g : MonotoneOn g (Ici x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici x₀) hdiff_g.continuous.continuousOn
        hdiff_g.differentiableOn fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have h1 : HasDerivAt V (deriv V x) x := (hdiff_V x).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ ↦ c₀ * y ^ 2) (c₀ * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul c₀
      have hdg : deriv g x = deriv V x - c₀ * (2 * x) := (h1.sub h2).deriv
      have hsec : (deriv V x₀ / x₀) * x ≤ deriv V x :=
        h.mul_div_le_deriv hx₀_pos hx.le (by simp [le_trans hx₀_pos.le hx.le])
      have h2c : c₀ * (2 * x) = (deriv V x₀ / x₀) * x := by dsimp [c₀]; ring
      linarith
    obtain ⟨x_min, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx₀_pos.le)
      hdiff_g.continuous.continuousOn
    let C : ℝ := max (-g x₀) (-g x_min)
    refine ⟨c₀, hc₀_pos, C, fun x _ ↦ ?_⟩
    have h_abs : c₀ * |x| ^ 2 - C ≤ V |x| := by
      rcases le_total |x| x₀ with hle | hge
      · have hgm : g x_min ≤ g |x| := hmin ⟨abs_nonneg x, hle⟩
        have hC : -g x_min ≤ C := le_max_right _ _; dsimp [g] at hgm hC; linarith
      · have hgm : g x₀ ≤ g |x| := hmono_g (le_rfl : x₀ ∈ Ici x₀) hge hge
        have hC : -g x₀ ≤ C := le_max_left _ _; dsimp [g] at hgm hC; linarith
    have hV_abs : V |x| = V x := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_nonpos hx0, h.even (by simp)]
    simpa [sq_abs, hV_abs] using h_abs
  · let r : ℝ := a.toReal; have hr_pos : 0 < r := ENNReal.toReal_pos h.pos.ne' ha_ne
    have ha_eq : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ha_ne).symm
    have hsupp_eq : emnSupport a = Ioo (-r) r := by rw [ha_eq, emnSupport_ofReal hr_pos]
    have hpos_eq : emnPosSupport a = Ico 0 r := by rw [ha_eq, emnPosSupport_ofReal hr_pos]
    let x₁ : ℝ := r / 2; have hx₁_pos : 0 < x₁ := half_pos hr_pos
    have hx₁_lt : x₁ < r := half_lt_self hr_pos
    have hIcc_sub : Icc 0 x₁ ⊆ emnSupport a := by
      rw [hsupp_eq]; exact fun y hy ↦ ⟨by linarith [hy.1, hr_pos], lt_of_le_of_lt hy.2 hx₁_lt⟩
    obtain ⟨x_min, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx₁_pos.le)
      (h.continuousOn.mono hIcc_sub)
    let K : ℝ := |deriv V x₁ / x₁| * r; have hK_nn : 0 ≤ K := mul_nonneg (abs_nonneg _) hr_pos.le
    let g : ℝ → ℝ := fun x ↦ V x + K * x
    have hIco_sub : Ico x₁ r ⊆ emnSupport a := by
      rw [hsupp_eq]; exact fun y hy ↦ ⟨by linarith [hy.1, hx₁_pos, hr_pos], hy.2⟩
    have hmono_g : MonotoneOn g (Ico x₁ r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico x₁ r)
        ((h.continuousOn.mono hIco_sub).add (continuous_const.mul continuous_id).continuousOn)
        ((h.differentiableOn.mono (interior_subset.trans hIco_sub)).add
          ((differentiable_id.const_mul K).differentiableOn)) fun x hx ↦ ?_
      rw [interior_Ico] at hx
      have hx_pos : x ∈ emnPosSupport a := by
        rw [hpos_eq]; exact ⟨le_trans hx₁_pos.le hx.1.le, hx.2⟩
      have hd1 : HasDerivAt V (deriv V x) x :=
        (h.differentiableAt (hIco_sub ⟨hx.1.le, hx.2⟩)).hasDerivAt
      have hd2 : HasDerivAt (fun y ↦ K * y) K x := by simpa using (hasDerivAt_id x).const_mul K
      have hdg : deriv g x = deriv V x + K := (hd1.add hd2).deriv
      have hsec : (deriv V x₁ / x₁) * x ≤ deriv V x := h.mul_div_le_deriv hx₁_pos hx.1.le hx_pos
      have h1 : -(deriv V x₁ / x₁) * x ≤ |deriv V x₁ / x₁| * x :=
        mul_le_mul_of_nonneg_right (neg_le_abs _) (le_trans hx₁_pos.le hx.1.le)
      have h2 : |deriv V x₁ / x₁| * x ≤ |deriv V x₁ / x₁| * r :=
        mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg _)
      dsimp [K] at hdg ⊢; linarith
    let m₀ : ℝ := V x_min - K * r
    have hV_ge : ∀ x ∈ emnSupport a, m₀ ≤ V x := fun x hx ↦ by
      have hx_abs_lt : |x| < r := by rwa [hsupp_eq, mem_Ioo, ← abs_lt] at hx
      have h_abs : m₀ ≤ V |x| := by
        rcases le_total |x| x₁ with hle | hge
        · have h1 : V x_min ≤ V |x| := hmin ⟨abs_nonneg x, hle⟩
          dsimp [m₀]; linarith [mul_nonneg hK_nn hr_pos.le]
        · have h1 : g x₁ ≤ g |x| := hmono_g ⟨le_rfl, hx₁_lt⟩ ⟨hge, hx_abs_lt⟩ hge
          have h2 : V x_min ≤ V x₁ := hmin ⟨hx₁_pos.le, le_rfl⟩
          have h3 : K * |x| ≤ K * r := mul_le_mul_of_nonneg_left hx_abs_lt.le hK_nn
          dsimp [g, m₀] at h1 ⊢; linarith [mul_nonneg hK_nn hx₁_pos.le]
      rcases le_total 0 x with hx0 | hx0
      · simpa [abs_of_nonneg hx0] using h_abs
      · simpa [abs_of_nonpos hx0, h.even hx] using h_abs
    refine ⟨1, zero_lt_one, r ^ 2 - m₀, fun x hx ↦ ?_⟩
    have hx_abs_lt : |x| < r := by rwa [hsupp_eq, mem_Ioo, ← abs_lt] at hx
    have hsq : x ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs_lt.le 2
    linarith [hV_ge x hx]

theorem IsEMNPotential.exists_gaussian_density_bound {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) :
    ∃ c₀ > 0, ∃ M > 0, ∀ x : ℝ, emnPotentialDensity a V x ≤ M * Real.exp (-c₀ * x ^ 2) := by
  obtain ⟨c₀, hc₀_pos, C, hC⟩ := h.exists_quadratic_lower_bound
  let M : ℝ := Real.exp C / emnPotentialPartition a V
  have hM_pos : 0 < M := div_pos (Real.exp_pos C) h.emnPotentialPartition_pos
  refine ⟨c₀, hc₀_pos, M, hM_pos, fun x ↦ ?_⟩
  by_cases hx : x ∈ emnSupport a
  · rw [emnPotentialDensity_of_mem hx]; dsimp [M]; rw [div_mul_eq_mul_div, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) h.emnPotentialPartition_pos.le
    linarith [hC x hx]
  · rw [emnPotentialDensity_of_notMem hx]; exact mul_nonneg hM_pos.le (Real.exp_pos _).le

/-- Every single-site measure in Definition 1.1 satisfies the Ellis--Monroe--Newman ambient
Gaussian moment condition `\int e^{\kappa x^2} \nu(dx) < \infty` for some `\kappa > 0`
(Section 2, lines 203--210). -/
theorem IsEMNPotential.exists_gaussian_moment {a : ℝ≥0∞} {V : ℝ → ℝ} (h : IsEMNPotential a V) :
    ∃ κ > 0, Integrable (fun x ↦ Real.exp (κ * x ^ 2)) (emnPotentialMeasure a V) := by
  obtain ⟨c₀, hc₀_pos, M, hM_pos, hbd⟩ := h.exists_gaussian_density_bound
  refine ⟨c₀ / 2, half_pos hc₀_pos, h.integrable_emnPotentialMeasure_iff.mpr ?_⟩
  have hdom : Integrable (fun x : ℝ ↦
      (M * emnPotentialPartition a V) * Real.exp (-(c₀ / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (half_pos hc₀_pos)).const_mul _
  have hcont : ContinuousOn (fun x ↦ Real.exp (c₀ / 2 * x ^ 2) * Real.exp (-V x)) (emnSupport a) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)
  refine hdom.integrableOn.mono' (hcont.aestronglyMeasurable (measurableSet_emnSupport a)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_emnSupport a)] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  have hdens := hbd x
  rw [emnPotentialDensity_of_mem hx, div_le_iff₀ h.emnPotentialPartition_pos] at hdens
  calc Real.exp (c₀ / 2 * x ^ 2) * Real.exp (-V x)
      ≤ Real.exp (c₀ / 2 * x ^ 2) * (M * Real.exp (-c₀ * x ^ 2) * emnPotentialPartition a V) :=
        mul_le_mul_of_nonneg_left hdens (Real.exp_pos _).le
    _ = (M * emnPotentialPartition a V) *
          (Real.exp (c₀ / 2 * x ^ 2) * Real.exp (-c₀ * x ^ 2)) := by ring
    _ = (M * emnPotentialPartition a V) * Real.exp (-(c₀ / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

theorem IsEMNSingleSiteMeasure.exists_gaussian_moment {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) : ∃ κ > 0, Integrable (fun x ↦ Real.exp (κ * x ^ 2)) ν := by
  rcases isEMNSingleSiteMeasure_iff.mp hν with ⟨a, V, h, rfl⟩; exact h.exists_gaussian_moment

private lemma abs_pow_mul_exp_le_gaussian {κ : ℝ} (hκ : 0 < κ) (k : ℕ) (S x : ℝ) :
    |x| ^ k * Real.exp (S * |x|) ≤
      Real.exp ((k + |S|) ^ 2 / (4 * κ)) * Real.exp (κ * x ^ 2) := by
  have h1 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have h2 : |x| ^ k ≤ Real.exp ((k : ℝ) * |x|) := by
    calc |x| ^ k ≤ (Real.exp |x|) ^ k := pow_le_pow_left₀ (abs_nonneg x) h1 k
      _ = Real.exp ((k : ℝ) * |x|) := (Real.exp_nat_mul |x| k).symm
  have h3 : S * |x| ≤ |S| * |x| := mul_le_mul_of_nonneg_right (le_abs_self S) (abs_nonneg x)
  calc |x| ^ k * Real.exp (S * |x|)
      ≤ Real.exp ((k : ℝ) * |x|) * Real.exp (|S| * |x|) :=
        mul_le_mul h2 (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (((k : ℝ) + |S|) * |x|) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((k + |S|) ^ 2 / (4 * κ) + κ * x ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (2 * κ * |x| - ((k : ℝ) + |S|)) ^ 2 := sq_nonneg _
        have hexp : (2 * κ * |x| - ((k : ℝ) + |S|)) ^ 2 =
            4 * κ * (κ * x ^ 2) + ((k : ℝ) + |S|) ^ 2 - ((k : ℝ) + |S|) * |x| * (4 * κ) := by
          calc (2 * κ * |x| - ((k : ℝ) + |S|)) ^ 2
              = 4 * κ ^ 2 * |x| ^ 2 + ((k : ℝ) + |S|) ^ 2 -
                  ((k : ℝ) + |S|) * |x| * (4 * κ) := by ring
            _ = 4 * κ * (κ * x ^ 2) + ((k : ℝ) + |S|) ^ 2 -
                  ((k : ℝ) + |S|) * |x| * (4 * κ) := by rw [sq_abs]; ring
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity : 0 < 4 * κ)]; linarith
    _ = Real.exp ((k + |S|) ^ 2 / (4 * κ)) * Real.exp (κ * x ^ 2) := Real.exp_add _ _

theorem IsEMNSingleSiteMeasure.integrable_abs_pow_mul_exp_abs {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (k : ℕ) (S : ℝ) :
    Integrable (fun x ↦ |x| ^ k * Real.exp (S * |x|)) ν := by
  obtain ⟨κ, hκ_pos, hint⟩ := hν.exists_gaussian_moment
  refine (hint.const_mul (Real.exp ((k + |S|) ^ 2 / (4 * κ)))).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (Real.exp_pos _).le)]
  exact abs_pow_mul_exp_le_gaussian hκ_pos k S x

theorem IsEMNSingleSiteMeasure.integrable_abs_pow_mul_exp {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (k : ℕ) (s : ℝ) :
    Integrable (fun x ↦ |x| ^ k * Real.exp (s * x)) ν := by
  refine (hν.integrable_abs_pow_mul_exp_abs k |s|).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg x) k)
  rw [← abs_mul]; exact le_abs_self _

theorem IsEMNSingleSiteMeasure.integrable_pow_mul_exp {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (k : ℕ) (s : ℝ) :
    Integrable (fun x ↦ x ^ k * Real.exp (s * x)) ν := by
  refine (hν.integrable_abs_pow_mul_exp k s).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem IsEMNSingleSiteMeasure.integrable_exp_mul {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) : Integrable (fun x ↦ Real.exp (s * x)) ν := by
  simpa using hν.integrable_pow_mul_exp 0 s

theorem IsEMNSingleSiteMeasure.integrable_id_mul_exp {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) : Integrable (fun x ↦ x * Real.exp (s * x)) ν := by
  simpa using hν.integrable_pow_mul_exp 1 s

theorem IsEMNSingleSiteMeasure.integrable_sq_mul_exp {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) : Integrable (fun x ↦ x ^ 2 * Real.exp (s * x)) ν :=
  hν.integrable_pow_mul_exp 2 s

/-! ### 2. One-Site Partition Function & Magnetization Smoothness -/

theorem IsEMNSingleSiteMeasure.oneSitePartition_pos {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) : 0 < oneSitePartition ν s := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [oneSitePartition_def, ← MeasureTheory.setIntegral_univ,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun x ↦ Real.exp (s * x)) ∩ Set.univ = Set.univ := by
      ext x; simp [Function.mem_support, (Real.exp_pos (s * x)).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  · exact Eventually.of_forall fun x ↦ (Real.exp_pos _).le
  · exact (hν.integrable_exp_mul s).integrableOn

theorem IsEMNSingleSiteMeasure.oneSitePartition_neg {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) : oneSitePartition ν (-s) = oneSitePartition ν s := by
  rw [oneSitePartition_def, oneSitePartition_def]
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [← hν.measurePreserving_neg.integral_comp hemb (fun x ↦ Real.exp (-s * x))]
  congr 1; ext x; ring_nf

theorem IsEMNSingleSiteMeasure.hasDerivAt_integral_pow_mul_exp {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, x ^ k * Real.exp (t * x) ∂ν)
      (∫ x, x ^ (k + 1) * Real.exp (s * x) ∂ν) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ x ^ k * Real.exp (t * x)) (F' := fun t x ↦ x ^ (k + 1) * Real.exp (t * x))
    (bound := fun x ↦ |x| ^ (k + 1) * Real.exp ((|s| + 1) * |x|))
    (Metric.ball_mem_nhds s zero_lt_one) ?_ (hν.integrable_pow_mul_exp k s)
    (hν.integrable_pow_mul_exp (k + 1) s).aestronglyMeasurable ?_
    (hν.integrable_abs_pow_mul_exp_abs (k + 1) (|s| + 1)) ?_).2
  · exact Eventually.of_forall fun t ↦ (hν.integrable_pow_mul_exp k t).aestronglyMeasurable
  · filter_upwards with x t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : |t| ≤ |s| + 1 := by linarith [abs_sub_abs_le_abs_sub t s]
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg x) (k + 1))
    calc t * x ≤ |t * x| := le_abs_self _
      _ = |t| * |x| := abs_mul t x
      _ ≤ (|s| + 1) * |x| := mul_le_mul_of_nonneg_right ht_abs (abs_nonneg x)
  · filter_upwards with x t _
    have hd : HasDerivAt (fun r ↦ Real.exp (r * x)) (Real.exp (t * x) * x) t := by
      simpa using ((hasDerivAt_id t).mul_const x).exp
    convert hd.const_mul (x ^ k) using 1; ring

theorem IsEMNSingleSiteMeasure.hasDerivAt_oneSitePartition {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) :
    HasDerivAt (oneSitePartition ν) (∫ x, x * Real.exp (s * x) ∂ν) s := by
  rw [funext (oneSitePartition_def ν)]; simpa using hν.hasDerivAt_integral_pow_mul_exp 0 s

theorem IsEMNSingleSiteMeasure.hasDerivAt_log_oneSitePartition {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) :
    HasDerivAt (fun t ↦ Real.log (oneSitePartition ν t))
      ((∫ x, x * Real.exp (s * x) ∂ν) / oneSitePartition ν s) s :=
  (hν.hasDerivAt_oneSitePartition s).log (hν.oneSitePartition_pos s).ne'

theorem IsEMNSingleSiteMeasure.oneSiteMagnetization_eq {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) :
    oneSiteMagnetization ν s = (∫ x, x * Real.exp (s * x) ∂ν) / oneSitePartition ν s := by
  rw [oneSiteMagnetization_def]; exact (hν.hasDerivAt_log_oneSitePartition s).deriv

theorem IsEMNSingleSiteMeasure.oneSiteMagnetization_eq_integral_tilted {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) :
    oneSiteMagnetization ν s = ∫ x, x ∂oneSiteTiltedMeasure ν s := by
  rw [hν.oneSiteMagnetization_eq s, oneSiteTiltedMeasure_def]
  have hZ : 0 < oneSitePartition ν s := hν.oneSitePartition_pos s
  have hmeas : AEMeasurable (fun x ↦ Real.exp (s * x) / oneSitePartition ν s) ν := by fun_prop
  have hnn : ∀ x, 0 ≤ Real.exp (s * x) / oneSitePartition ν s :=
    fun x ↦ div_nonneg (Real.exp_pos _).le hZ.le
  rw [TauCeti.Probability.integral_withDensity_ofReal hmeas (Eventually.of_forall hnn)]
  have hcongr : (fun x ↦ (Real.exp (s * x) / oneSitePartition ν s) • x) =
      fun x ↦ (x * Real.exp (s * x)) / oneSitePartition ν s := by ext x; rw [smul_eq_mul]; ring
  rw [hcongr, MeasureTheory.integral_div]

theorem IsEMNSingleSiteMeasure.oneSiteMagnetization_neg {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) :
    oneSiteMagnetization ν (-s) = -oneSiteMagnetization ν s := by
  rw [hν.oneSiteMagnetization_eq (-s), hν.oneSiteMagnetization_eq s, hν.oneSitePartition_neg s]
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [← hν.measurePreserving_neg.integral_comp hemb (fun x ↦ x * Real.exp (-s * x))]
  have hcongr : (fun x : ℝ ↦ (-x) * Real.exp (-s * -x)) =
      fun x : ℝ ↦ -(x * Real.exp (s * x)) := by ext x; ring_nf
  rw [hcongr, integral_neg, neg_div]

theorem IsEMNSingleSiteMeasure.oneSiteMagnetization_zero {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) : oneSiteMagnetization ν 0 = 0 := by
  have h := hν.oneSiteMagnetization_neg 0; rw [neg_zero] at h; linarith

theorem IsEMNSingleSiteMeasure.hasDerivAt_oneSiteMagnetization {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) :
    HasDerivAt (oneSiteMagnetization ν)
      (((∫ x, x ^ 2 * Real.exp (s * x) ∂ν) * oneSitePartition ν s -
        (∫ x, x * Real.exp (s * x) ∂ν) ^ 2) / oneSitePartition ν s ^ 2) s := by
  rw [funext hν.oneSiteMagnetization_eq]
  have hd1 : HasDerivAt (fun t ↦ ∫ x, x * Real.exp (t * x) ∂ν)
      (∫ x, x ^ 2 * Real.exp (s * x) ∂ν) s := by
    simpa using hν.hasDerivAt_integral_pow_mul_exp 1 s
  convert hd1.div (hν.hasDerivAt_oneSitePartition s) (hν.oneSitePartition_pos s).ne' using 1; ring

theorem IsEMNSingleSiteMeasure.differentiable_oneSiteMagnetization {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) : Differentiable ℝ (oneSiteMagnetization ν) :=
  fun s ↦ (hν.hasDerivAt_oneSiteMagnetization s).differentiableAt

theorem IsEMNSingleSiteMeasure.deriv_oneSiteMagnetization_eq {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) :
    deriv (oneSiteMagnetization ν) s =
      ((∫ x, x ^ 2 * Real.exp (s * x) ∂ν) * oneSitePartition ν s -
        (∫ x, x * Real.exp (s * x) ∂ν) ^ 2) / oneSitePartition ν s ^ 2 :=
  (hν.hasDerivAt_oneSiteMagnetization s).deriv

theorem IsEMNSingleSiteMeasure.deriv_oneSiteMagnetization_neg {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (s : ℝ) :
    deriv (oneSiteMagnetization ν) (-s) = deriv (oneSiteMagnetization ν) s := by
  rw [hν.deriv_oneSiteMagnetization_eq (-s), hν.deriv_oneSiteMagnetization_eq s,
    hν.oneSitePartition_neg s]
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hsq : ∫ x, x ^ 2 * Real.exp (-s * x) ∂ν = ∫ x, x ^ 2 * Real.exp (s * x) ∂ν := by
    rw [← hν.measurePreserving_neg.integral_comp hemb (fun x ↦ x ^ 2 * Real.exp (-s * x))]
    congr 1; ext x; ring_nf
  have hid : (∫ x, x * Real.exp (-s * x) ∂ν) ^ 2 = (∫ x, x * Real.exp (s * x) ∂ν) ^ 2 := by
    rw [← hν.measurePreserving_neg.integral_comp hemb (fun x ↦ x * Real.exp (-s * x))]
    have hcongr : (fun x : ℝ ↦ (-x) * Real.exp (-s * -x)) =
        fun x : ℝ ↦ -(x * Real.exp (s * x)) := by ext x; ring_nf
    rw [hcongr, integral_neg, neg_sq]
  rw [hsq, hid]

theorem IsEMNSingleSiteMeasure.differentiable_deriv_oneSiteMagnetization {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) : Differentiable ℝ (deriv (oneSiteMagnetization ν)) := by
  rw [funext hν.deriv_oneSiteMagnetization_eq]; intro s
  have hd0 : DifferentiableAt ℝ (oneSitePartition ν) s :=
    (hν.hasDerivAt_oneSitePartition s).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun t ↦ ∫ x, x * Real.exp (t * x) ∂ν) s := by
    simpa using (hν.hasDerivAt_integral_pow_mul_exp 1 s).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun t ↦ ∫ x, x ^ 2 * Real.exp (t * x) ∂ν) s :=
    (hν.hasDerivAt_integral_pow_mul_exp 2 s).differentiableAt
  exact ((hd2.mul hd0).sub (hd1.pow 2)).div (hd0.pow 2)
    (pow_ne_zero 2 (hν.oneSitePartition_pos s).ne')

/-! ### 3. Lemma 2.1: Closure Properties and One-Site Comparison Inequality -/

theorem IsEMNPotential.measurable_emnPotentialDensity {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) : Measurable (emnPotentialDensity a V) := by
  classical
  have hcont : ContinuousOn (fun y ↦ Real.exp (-V y) / emnPotentialPartition a V) (emnSupport a) :=
    (Real.continuous_exp.comp_continuousOn h.continuousOn.neg).div_const _
  have heq : emnPotentialDensity a V =
      (emnSupport a).piecewise (fun y ↦ Real.exp (-V y) / emnPotentialPartition a V) 0 := by
    ext x; rw [emnPotentialDensity_def]; by_cases hx : x ∈ emnSupport a <;> simp [hx]
  rw [heq]; exact hcont.measurable_piecewise continuousOn_const (measurableSet_emnSupport a)

theorem IsEMNPotential.quadraticTilt {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {c : ℝ} (hc : 0 ≤ c) :
    IsEMNPotential a (fun x ↦ V x + c * x ^ 2) := by
  rw [isEMNPotential_iff]
  refine ⟨h.pos, h.contDiffOn.add (contDiffOn_const.mul (contDiffOn_id.pow 2)),
    fun x hx ↦ by simp [h.even hx], ?_, ?_⟩
  · have hlin : ConvexOn ℝ (emnPosSupport a) (fun x : ℝ ↦ (2 * c) • x) :=
      (convexOn_id (convex_emnPosSupport a)).smul (by positivity)
    refine (h.convexOn_deriv.add hlin).congr fun x hx ↦ ?_
    have hd1 : HasDerivAt V (deriv V x) x :=
      (h.differentiableAt (emnPosSupport_subset_emnSupport a hx)).hasDerivAt
    have hd2 : HasDerivAt (fun y : ℝ ↦ c * y ^ 2) (c * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul c
    have hd_sum : deriv (fun y ↦ V y + c * y ^ 2) x = deriv V x + c * (2 * x) :=
      (hd1.add hd2).deriv
    rw [hd_sum, Pi.add_apply, smul_eq_mul]; ring
  · have hcont : ContinuousOn (fun x ↦ Real.exp (-(V x + c * x ^ 2))) (emnSupport a) :=
      Real.continuous_exp.comp_continuousOn
        (h.continuousOn.add (continuousOn_const.mul (continuousOn_id.pow 2))).neg
    refine h.integrableOn_exp_neg.mono'
      (hcont.aestronglyMeasurable (measurableSet_emnSupport a)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_emnSupport a)] with x _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [mul_nonneg hc (sq_nonneg x)])

theorem IsEMNPotential.quadraticTiltMeasure_eq {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {c : ℝ} (hc : 0 ≤ c) :
    quadraticTiltMeasure (emnPotentialMeasure a V) c =
      emnPotentialMeasure a (fun x ↦ V x + c * x ^ 2) := by
  let Vc : ℝ → ℝ := fun x ↦ V x + c * x ^ 2
  have hc_pot : IsEMNPotential a Vc := h.quadraticTilt hc
  have hint_eq : (∫ y, Real.exp (-c * y ^ 2) ∂emnPotentialMeasure a V) =
      emnPotentialPartition a Vc / emnPotentialPartition a V := by
    rw [h.integral_emnPotentialMeasure, emnPotentialPartition_def a Vc]; congr 1
    refine setIntegral_congr_fun (measurableSet_emnSupport a) fun y _ ↦ ?_
    rw [← Real.exp_add]; dsimp [Vc]; ring_nf
  rw [quadraticTiltMeasure_def, hint_eq, emnPotentialMeasure_def, emnPotentialMeasure_def]
  have hm1 : Measurable (fun x ↦ ENNReal.ofReal (emnPotentialDensity a V x)) :=
    h.measurable_emnPotentialDensity.ennreal_ofReal
  have hm2 : Measurable (fun x ↦ ENNReal.ofReal
      (Real.exp (-c * x ^ 2) / (emnPotentialPartition a Vc / emnPotentialPartition a V))) := by
    fun_prop
  rw [← withDensity_mul volume hm1 hm2]; congr 1; ext x; dsimp
  rw [← ENNReal.ofReal_mul (h.emnPotentialDensity_nonneg x)]; congr 1
  by_cases hx : x ∈ emnSupport a
  · rw [emnPotentialDensity_of_mem hx, emnPotentialDensity_of_mem hx]
    have hZ_ne : emnPotentialPartition a V ≠ 0 := h.emnPotentialPartition_pos.ne'
    have hZc_ne : emnPotentialPartition a Vc ≠ 0 := hc_pot.emnPotentialPartition_pos.ne'
    have hexp : Real.exp (-V x) * Real.exp (-c * x ^ 2) = Real.exp (-Vc x) := by
      rw [← Real.exp_add]; dsimp [Vc]; ring_nf
    have halg : (Real.exp (-V x) / emnPotentialPartition a V) *
        (Real.exp (-c * x ^ 2) / (emnPotentialPartition a Vc / emnPotentialPartition a V)) =
        (Real.exp (-V x) * Real.exp (-c * x ^ 2)) / emnPotentialPartition a Vc := by
      field_simp [hZ_ne, hZc_ne]
    rw [halg, hexp]
  · rw [emnPotentialDensity_of_notMem hx, emnPotentialDensity_of_notMem hx, zero_mul]

/-- The single-site potential class of Definition 1.1 is preserved by multiplication by
`e^{-c x^2}` and renormalization for every `c ≥ 0` (Lemma 2.1, `\label{lem:one-site}`). -/
theorem IsEMNSingleSiteMeasure.quadraticTiltMeasure {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) {c : ℝ} (hc : 0 ≤ c) :
    IsEMNSingleSiteMeasure (quadraticTiltMeasure ν c) := by
  rcases isEMNSingleSiteMeasure_iff.mp hν with ⟨a, V, h, rfl⟩
  exact isEMNSingleSiteMeasure_iff.mpr
    ⟨a, fun x ↦ V x + c * x ^ 2, h.quadraticTilt hc, h.quadraticTiltMeasure_eq hc⟩

theorem emnSupport_min (a b : ℝ≥0∞) : emnSupport (min a b) = emnSupport a ∩ emnSupport b := by
  ext x; simp [mem_emnSupport_iff]

theorem emnPosSupport_min (a b : ℝ≥0∞) :
    emnPosSupport (min a b) = emnPosSupport a ∩ emnPosSupport b := by
  ext x; simp only [mem_emnPosSupport_iff, mem_inter_iff, lt_min_iff]; tauto

theorem IsEMNPotential.min_ofReal {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {L : ℝ} (hL : 0 < L) :
    IsEMNPotential (min a (ENNReal.ofReal L)) V := by
  rw [isEMNPotential_iff]
  have hsub : emnSupport (min a (ENNReal.ofReal L)) ⊆ emnSupport a := by
    rw [emnSupport_min]; exact inter_subset_left
  have hpos_sub : emnPosSupport (min a (ENNReal.ofReal L)) ⊆ emnPosSupport a := by
    rw [emnPosSupport_min]; exact inter_subset_left
  refine ⟨lt_min h.pos (ENNReal.ofReal_pos.mpr hL), h.contDiffOn.mono hsub,
    fun x hx ↦ h.even (hsub hx), h.convexOn_deriv.subset hpos_sub (convex_emnPosSupport _),
    h.integrableOn_exp_neg.mono_set hsub⟩

theorem IsEMNPotential.symmetricRestrictMeasure_eq {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {L : ℝ} (hL : 0 < L) :
    symmetricRestrictMeasure (emnPotentialMeasure a V) L =
      emnPotentialMeasure (min a (ENNReal.ofReal L)) V := by
  let a' : ℝ≥0∞ := min a (ENNReal.ofReal L)
  have ha'_pot : IsEMNPotential a' V := h.min_ofReal hL
  have hae_set : (Icc (-L) L : Set ℝ) =ᵐ[volume] emnSupport (ENNReal.ofReal L) := by
    rw [emnSupport_ofReal hL]; exact Ioo_ae_eq_Icc.symm
  have hinter_ae : (emnSupport a ∩ Icc (-L) L : Set ℝ) =ᵐ[volume] emnSupport a' := by
    rw [show a' = min a (ENNReal.ofReal L) from rfl, emnSupport_min]
    filter_upwards [hae_set] with x hx; exact and_congr_right fun _ ↦ hx
  have hreal_eq : (emnPotentialMeasure a V).real (Icc (-L) L) =
      emnPotentialPartition a' V / emnPotentialPartition a V := by
    have h1 : (emnPotentialMeasure a V).real (Icc (-L) L) =
        ∫ x, (Icc (-L) L).indicator (fun _ ↦ (1 : ℝ)) x ∂emnPotentialMeasure a V := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, h.integral_emnPotentialMeasure]; congr 1
    have h2 : (∫ x in emnSupport a,
        (Icc (-L) L).indicator (fun _ ↦ (1 : ℝ)) x * Real.exp (-V x)) =
        ∫ x in emnSupport a ∩ Icc (-L) L, Real.exp (-V x) := by
      rw [← integral_indicator (measurableSet_emnSupport a),
        ← integral_indicator ((measurableSet_emnSupport a).inter measurableSet_Icc)]
      congr 1; ext x
      by_cases hx1 : x ∈ emnSupport a <;> by_cases hx2 : x ∈ Icc (-L) L <;> simp [hx1, hx2]
    rw [h2, setIntegral_congr_set hinter_ae, ← emnPotentialPartition_def]
  rw [symmetricRestrictMeasure_def, hreal_eq, emnPotentialMeasure_def, emnPotentialMeasure_def]
  have hm1 : Measurable (fun x ↦ ENNReal.ofReal (emnPotentialDensity a V x)) :=
    h.measurable_emnPotentialDensity.ennreal_ofReal
  have hm2 : Measurable (fun x ↦ ENNReal.ofReal ((Icc (-L) L).indicator
      (fun _ ↦ 1 / (emnPotentialPartition a' V / emnPotentialPartition a V)) x)) :=
    (measurable_const.indicator measurableSet_Icc).ennreal_ofReal
  rw [← withDensity_mul volume hm1 hm2]; refine withDensity_congr_ae ?_
  filter_upwards [hae_set] with x hx_iff
  dsimp; rw [← ENNReal.ofReal_mul (h.emnPotentialDensity_nonneg x)]; congr 1
  have hmem_Icc : x ∈ Icc (-L) L ↔ x ∈ emnSupport (ENNReal.ofReal L) := by
    simpa only [eq_iff_iff] using hx_iff
  have hmem_a' : x ∈ emnSupport a' ↔ x ∈ emnSupport a ∧ x ∈ Icc (-L) L := by
    rw [show a' = min a (ENNReal.ofReal L) from rfl, emnSupport_min, mem_inter_iff, hmem_Icc]
  by_cases hx : x ∈ emnSupport a'
  · obtain ⟨hxa, hxL⟩ := hmem_a'.mp hx
    rw [emnPotentialDensity_of_mem hxa, emnPotentialDensity_of_mem hx, Set.indicator_of_mem hxL]
    have hZ_ne : emnPotentialPartition a V ≠ 0 := h.emnPotentialPartition_pos.ne'
    have hZa'_ne : emnPotentialPartition a' V ≠ 0 := ha'_pot.emnPotentialPartition_pos.ne'
    field_simp [hZ_ne, hZa'_ne]
  · rw [emnPotentialDensity_of_notMem hx]
    by_cases hxL : x ∈ Icc (-L) L
    · have hxa : x ∉ emnSupport a := fun hxa ↦ hx (hmem_a'.mpr ⟨hxa, hxL⟩)
      rw [emnPotentialDensity_of_notMem hxa, zero_mul]
    · rw [Set.indicator_of_notMem hxL, mul_zero]

/-- The single-site potential class of Definition 1.1 is preserved by symmetric restriction to
`[-L, L]` and renormalization for every `L > 0` (Lemma 2.1, `\label{lem:one-site}`). -/
theorem IsEMNSingleSiteMeasure.symmetricRestrictMeasure {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) {L : ℝ} (hL : 0 < L) :
    IsEMNSingleSiteMeasure (symmetricRestrictMeasure ν L) := by
  rcases isEMNSingleSiteMeasure_iff.mp hν with ⟨a, V, h, rfl⟩
  exact isEMNSingleSiteMeasure_iff.mpr
    ⟨min a (ENNReal.ofReal L), V, h.min_ofReal hL, h.symmetricRestrictMeasure_eq hL⟩

private lemma convexOn_add_le_add_of_le_of_add_eq {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ s f) {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s)
    (h1 : a₁ ≤ b₁) (h2 : b₁ ≤ a₂) (h3 : a₁ ≤ b₂) (h4 : b₂ ≤ a₂) (hsum : b₁ + b₂ = a₁ + a₂) :
    f b₁ + f b₂ ≤ f a₁ + f a₂ := by
  rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
  · have hb₁ : b₁ = a₁ := by linarith
    have hb₂ : b₂ = a₁ := by linarith
    subst heq hb₁ hb₂; exact le_rfl
  · have hsub_pos : 0 < a₂ - a₁ := sub_pos.mpr hlt
    let t : ℝ := (b₁ - a₁) / (a₂ - a₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hsub_pos.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]; rw [sub_div' hsub_pos.ne']; exact div_nonneg (by linarith) hsub_pos.le
    have hb₁_eq : (1 - t) • a₁ + t • a₂ = b₁ := by dsimp [t]; field_simp [hsub_pos.ne']; ring
    have hb₂_eq : t • a₁ + (1 - t) • a₂ = b₂ := by
      have hb₂_sub : b₂ = a₁ + a₂ - b₁ := by linarith
      dsimp [t]; rw [hb₂_sub]; field_simp [hsub_pos.ne']; ring
    have hc1 := hf.2 ha₁ ha₂ ht1 ht0 (sub_add_cancel 1 t)
    have hc2 := hf.2 ha₁ ha₂ ht0 ht1 (by linarith)
    rw [hb₁_eq] at hc1; rw [hb₂_eq] at hc2; rw [smul_eq_mul, smul_eq_mul] at hc1 hc2; linarith

private lemma mem_emnPosSupport_of_le {a : ℝ≥0∞} {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ emnPosSupport a) : x ∈ emnPosSupport a := by
  rw [mem_emnPosSupport_iff] at hy ⊢
  exact ⟨hx, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hxy) hy.2⟩

private lemma mem_emnSupport_of_abs_le {a : ℝ≥0∞} {x y : ℝ}
    (hxy : |x| ≤ y) (hy : y ∈ emnPosSupport a) : x ∈ emnSupport a := by
  rw [mem_emnPosSupport_iff] at hy; rw [mem_emnSupport_iff]
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hxy) hy.2

theorem IsEMNPotential.deriv_add_sub_deriv_sub_mono {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {u₁ u₂ v : ℝ}
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hv : 0 ≤ v) (hmem : u₂ + v ∈ emnPosSupport a) :
    deriv V (u₁ + v) - deriv V (u₁ - v) ≤ deriv V (u₂ + v) - deriv V (u₂ - v) := by
  have hcase_le : ∀ {w₁ w₂ : ℝ}, 0 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ v → w₂ + v ∈ emnPosSupport a →
      deriv V (w₁ + v) - deriv V (w₁ - v) ≤ deriv V (w₂ + v) - deriv V (w₂ - v) := by
    intro w₁ w₂ hw₁ hw hwv hwm
    have hm1 : v - w₂ ∈ emnPosSupport a :=
      mem_emnPosSupport_of_le (by linarith) (by linarith) hwm
    have hm2 : v + w₂ ∈ emnPosSupport a := by simpa [add_comm] using hwm
    have hneg1 : deriv V (w₁ - v) = -deriv V (v - w₁) := by
      have : w₁ - v = -(v - w₁) := by ring
      rw [this, h.deriv_neg (mem_emnSupport_of_abs_le
        (by rw [abs_of_nonneg (by linarith)]; linarith) hwm)]
    have hneg2 : deriv V (w₂ - v) = -deriv V (v - w₂) := by
      have : w₂ - v = -(v - w₂) := by ring
      rw [this, h.deriv_neg (mem_emnSupport_of_abs_le
        (by rw [abs_of_nonneg (by linarith)]; linarith) hwm)]
    have hconv := convexOn_add_le_add_of_le_of_add_eq h.convexOn_deriv hm1 hm2
      (b₁ := v - w₁) (b₂ := v + w₁)
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
    rw [add_comm w₁ v, add_comm w₂ v]; linarith
  have hcase_ge : ∀ {w₁ w₂ : ℝ}, v ≤ w₁ → w₁ ≤ w₂ → w₂ + v ∈ emnPosSupport a →
      deriv V (w₁ + v) - deriv V (w₁ - v) ≤ deriv V (w₂ + v) - deriv V (w₂ - v) := by
    intro w₁ w₂ hvw hw hwm
    have hm1 : w₁ - v ∈ emnPosSupport a :=
      mem_emnPosSupport_of_le (by linarith) (by linarith) hwm
    linarith [convexOn_add_le_add_of_le_of_add_eq h.convexOn_deriv hm1 hwm
      (b₁ := w₁ + v) (b₂ := w₂ - v)
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring)]
  rcases le_total u₂ v with huv₂ | hvu₂
  · exact hcase_le hu₁ hu huv₂ hmem
  · rcases le_total v u₁ with hvu₁ | huv₁
    · exact hcase_ge hvu₁ hu hmem
    · have hvm : v + v ∈ emnPosSupport a :=
        mem_emnPosSupport_of_le (by linarith) (by linarith) hmem
      exact le_trans (hcase_le hu₁ huv₁ le_rfl hvm) (hcase_ge le_rfl hvu₂ hmem)

theorem IsEMNPotential.add_sub_supermodular {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂)
    (hmem : u₂ + v₂ ∈ emnPosSupport a) :
    V (u₁ + v₂) + V (u₁ - v₂) + (V (u₂ + v₁) + V (u₂ - v₁)) ≤
      V (u₁ + v₁) + V (u₁ - v₁) + (V (u₂ + v₂) + V (u₂ - v₂)) := by
  let G : ℝ → ℝ := fun v ↦ (V (u₂ + v) + V (u₂ - v)) - (V (u₁ + v) + V (u₁ - v))
  have hG_deriv : ∀ v ∈ Icc v₁ v₂,
      HasDerivAt G ((deriv V (u₂ + v) - deriv V (u₂ - v)) -
        (deriv V (u₁ + v) - deriv V (u₁ - v))) v := by
    intro v hv_mem
    have hv0 : 0 ≤ v := le_trans hv₁ hv_mem.1; have hvv₂ : v ≤ v₂ := hv_mem.2
    have hm_u2_add : u₂ + v ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_of_nonneg (by linarith)]; linarith) hmem
    have hm_u2_sub : u₂ - v ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_le]; constructor <;> linarith) hmem
    have hm_u1_add : u₁ + v ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_of_nonneg (by linarith)]; linarith) hmem
    have hm_u1_sub : u₁ - v ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_le]; constructor <;> linarith) hmem
    have hd_u2_add : HasDerivAt (fun w ↦ V (u₂ + w)) (deriv V (u₂ + v) * (0 + 1)) v :=
      HasDerivAt.comp v (h.differentiableAt hm_u2_add).hasDerivAt
        ((hasDerivAt_const v u₂).add (hasDerivAt_id v))
    have hd_u2_sub : HasDerivAt (fun w ↦ V (u₂ - w)) (deriv V (u₂ - v) * (0 - 1)) v :=
      HasDerivAt.comp v (h.differentiableAt hm_u2_sub).hasDerivAt
        ((hasDerivAt_const v u₂).sub (hasDerivAt_id v))
    have hd_u1_add : HasDerivAt (fun w ↦ V (u₁ + w)) (deriv V (u₁ + v) * (0 + 1)) v :=
      HasDerivAt.comp v (h.differentiableAt hm_u1_add).hasDerivAt
        ((hasDerivAt_const v u₁).add (hasDerivAt_id v))
    have hd_u1_sub : HasDerivAt (fun w ↦ V (u₁ - w)) (deriv V (u₁ - v) * (0 - 1)) v :=
      HasDerivAt.comp v (h.differentiableAt hm_u1_sub).hasDerivAt
        ((hasDerivAt_const v u₁).sub (hasDerivAt_id v))
    have hd := (hd_u2_add.add hd_u2_sub).sub (hd_u1_add.add hd_u1_sub)
    have hval : deriv V (u₂ + v) * (0 + 1) + deriv V (u₂ - v) * (0 - 1) -
        (deriv V (u₁ + v) * (0 + 1) + deriv V (u₁ - v) * (0 - 1)) =
        (deriv V (u₂ + v) - deriv V (u₂ - v)) - (deriv V (u₁ + v) - deriv V (u₁ - v)) := by ring
    rwa [hval] at hd
  have hG_diff : DifferentiableOn ℝ G (Icc v₁ v₂) :=
    fun v hv_mem ↦ (hG_deriv v hv_mem).differentiableAt.differentiableWithinAt
  have hG_mono : MonotoneOn G (Icc v₁ v₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc v₁ v₂) hG_diff.continuousOn
      (hG_diff.mono interior_subset) fun v hv_int ↦ ?_
    have hv_mem : v ∈ Icc v₁ v₂ := interior_subset hv_int
    rw [(hG_deriv v hv_mem).deriv]
    have hvm : u₂ + v ∈ emnPosSupport a :=
      mem_emnPosSupport_of_le (by linarith [hv_mem.1]) (by linarith [hv_mem.2]) hmem
    linarith [h.deriv_add_sub_deriv_sub_mono hu₁ hu (le_trans hv₁ hv_mem.1) hvm]
  have hle := hG_mono ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
  dsimp [G] at hle; linarith

theorem IsEMNPotential.density_mul_add_sub_le {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    emnPotentialDensity a V (u₁ + v₁) * emnPotentialDensity a V (u₁ - v₁) *
      (emnPotentialDensity a V (u₂ + v₂) * emnPotentialDensity a V (u₂ - v₂)) ≤
    emnPotentialDensity a V (u₁ + v₂) * emnPotentialDensity a V (u₁ - v₂) *
      (emnPotentialDensity a V (u₂ + v₁) * emnPotentialDensity a V (u₂ - v₁)) := by
  by_cases hmem : u₂ + v₂ ∈ emnSupport a
  · have hpos : u₂ + v₂ ∈ emnPosSupport a := by
      rw [mem_emnSupport_iff, abs_of_nonneg (by linarith)] at hmem
      rw [mem_emnPosSupport_iff]; exact ⟨by linarith, hmem⟩
    have hm1 : u₁ + v₁ ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_of_nonneg (by linarith)]; linarith) hpos
    have hm2 : u₁ - v₁ ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_le]; constructor <;> linarith) hpos
    have hm3 : u₂ - v₂ ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_le]; constructor <;> linarith) hpos
    have hm4 : u₁ + v₂ ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_of_nonneg (by linarith)]; linarith) hpos
    have hm5 : u₁ - v₂ ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_le]; constructor <;> linarith) hpos
    have hm6 : u₂ + v₁ ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_of_nonneg (by linarith)]; linarith) hpos
    have hm7 : u₂ - v₁ ∈ emnSupport a :=
      mem_emnSupport_of_abs_le (by rw [abs_le]; constructor <;> linarith) hpos
    rw [emnPotentialDensity_of_mem hm1, emnPotentialDensity_of_mem hm2,
      emnPotentialDensity_of_mem hmem, emnPotentialDensity_of_mem hm3,
      emnPotentialDensity_of_mem hm4, emnPotentialDensity_of_mem hm5,
      emnPotentialDensity_of_mem hm6, emnPotentialDensity_of_mem hm7]
    have hZ_pos : 0 < emnPotentialPartition a V := h.emnPotentialPartition_pos
    have h4 (a₁ a₂ a₃ a₄ : ℝ) : Real.exp (-a₁) / emnPotentialPartition a V *
        (Real.exp (-a₂) / emnPotentialPartition a V) *
        (Real.exp (-a₃) / emnPotentialPartition a V *
        (Real.exp (-a₄) / emnPotentialPartition a V)) =
        Real.exp (-(a₁ + a₂ + (a₃ + a₄))) / emnPotentialPartition a V ^ 4 := by
      simp_rw [div_mul_div_comm, ← Real.exp_add]; congr 1 <;> [congr 1; skip] <;> ring
    rw [h4, h4]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith [h.add_sub_supermodular hu₁ hu hv₁ hv hpos]
  · rw [emnPotentialDensity_of_notMem hmem, zero_mul, mul_zero]
    exact mul_nonneg
      (mul_nonneg (h.emnPotentialDensity_nonneg _) (h.emnPotentialDensity_nonneg _))
      (mul_nonneg (h.emnPotentialDensity_nonneg _) (h.emnPotentialDensity_nonneg _))

private lemma integral_sub_two_mul {g : ℝ → ℝ} (x : ℝ) :
    (∫ y : ℝ, g y) = 2 * ∫ v : ℝ, g (x - 2 * v) := by
  have h1 : (∫ v : ℝ, g (x - 2 * v)) = |(2 : ℝ)⁻¹| • ∫ w : ℝ, g (x - w) :=
    Measure.integral_comp_mul_left (fun w ↦ g (x - w)) (2 : ℝ)
  have h2 : (∫ w : ℝ, g (x - w)) = ∫ y : ℝ, g y := integral_sub_left_eq_self g volume x
  rw [h1, h2, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul]; ring

private lemma integral_integral_add_sub {F : ℝ → ℝ → ℝ}
    (hFm : Measurable (Function.uncurry F))
    (hF : Integrable (Function.uncurry F) (volume.prod volume)) :
    (∫ x : ℝ, ∫ y : ℝ, F x y) = 2 * ∫ u : ℝ, ∫ v : ℝ, F (u + v) (u - v) := by
  let G₁ : ℝ → ℝ → ℝ := fun x v ↦ F x (x - 2 * v)
  have hG₁_meas : Measurable (Function.uncurry G₁) :=
    hFm.comp (measurable_fst.prodMk (measurable_fst.sub (measurable_const.mul measurable_snd)))
  have hG₁ : Integrable (Function.uncurry G₁) (volume.prod volume) := by
    rw [integrable_prod_iff hG₁_meas.aestronglyMeasurable]; refine ⟨?_, ?_⟩
    · filter_upwards [hF.prod_right_ae] with x hx
      exact (hx.comp_sub_left x).comp_mul_left' two_ne_zero
    · dsimp only [Function.uncurry, G₁]
      have heq : (fun x : ℝ ↦ ∫ v : ℝ, ‖F x (x - 2 * v)‖) =
          fun x : ℝ ↦ 2⁻¹ * ∫ y : ℝ, ‖F x y‖ := by
        ext x; linarith [integral_sub_two_mul (g := fun y ↦ ‖F x y‖) x]
      rw [heq]; exact hF.integral_norm_prod_left.const_mul 2⁻¹
  let G₂ : ℝ → ℝ → ℝ := fun v u ↦ F (u + v) (u - v)
  have hG₂_eq : ∀ v u : ℝ, G₂ v u = G₁ (u + v) v := fun v u ↦ by dsimp [G₁, G₂]; ring_nf
  have hG₂_meas : Measurable (Function.uncurry G₂) :=
    hFm.comp ((measurable_snd.add measurable_fst).prodMk (measurable_snd.sub measurable_fst))
  have hG₂ : Integrable (Function.uncurry G₂) (volume.prod volume) := by
    rw [integrable_prod_iff hG₂_meas.aestronglyMeasurable]; refine ⟨?_, ?_⟩
    · filter_upwards [hG₁.prod_left_ae] with v hv
      dsimp only [Function.uncurry] at hv ⊢; rw [funext (hG₂_eq v)]; exact hv.comp_add_right v
    · dsimp only [Function.uncurry]
      have heq : (fun v : ℝ ↦ ∫ u : ℝ, ‖G₂ v u‖) = fun v : ℝ ↦ ∫ x : ℝ, ‖G₁ x v‖ := by
        ext v; simp_rw [hG₂_eq v]; exact integral_add_right_eq_self (fun x : ℝ ↦ ‖G₁ x v‖) v
      rw [heq]; exact hG₁.integral_norm_prod_right
  calc (∫ x : ℝ, ∫ y : ℝ, F x y)
      = ∫ x : ℝ, (2 * ∫ v : ℝ, G₁ x v) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ integral_sub_two_mul x)
    _ = 2 * ∫ x : ℝ, ∫ v : ℝ, G₁ x v := integral_const_mul 2 _
    _ = 2 * ∫ v : ℝ, ∫ x : ℝ, G₁ x v := by rw [integral_integral_swap hG₁]
    _ = 2 * ∫ v : ℝ, ∫ u : ℝ, G₂ v u := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          simp_rw [hG₂_eq v]; exact (integral_add_right_eq_self (fun x : ℝ ↦ G₁ x v) v).symm
    _ = 2 * ∫ u : ℝ, ∫ v : ℝ, F (u + v) (u - v) := by rw [integral_integral_swap hG₂]

private lemma apply_abs_eq_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) : f |x| = f x := by
  rcases abs_choice x with h | h <;> rw [h]; exact hf x

private lemma integral_mul_le_of_even_cross_nonneg {A₁ A₂ B₁ B₂ : ℝ → ℝ}
    (hA₁ : ∀ x, A₁ (-x) = A₁ x) (hA₂ : ∀ x, A₂ (-x) = A₂ x)
    (hB₁ : ∀ x, B₁ (-x) = B₁ x) (hB₂ : ∀ x, B₂ (-x) = B₂ x)
    (h11 : Integrable (fun x ↦ A₁ x * B₁ x)) (h12 : Integrable (fun x ↦ A₁ x * B₂ x))
    (h21 : Integrable (fun x ↦ A₂ x * B₁ x)) (h22 : Integrable (fun x ↦ A₂ x * B₂ x))
    (hA : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → A₁ y * A₂ x ≤ A₁ x * A₂ y)
    (hB : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → B₁ y * B₂ x ≤ B₁ x * B₂ y) :
    (∫ x, A₂ x * B₁ x) * (∫ y, A₁ y * B₂ y) ≤ (∫ x, A₁ x * B₁ x) * (∫ y, A₂ y * B₂ y) := by
  have hpt : ∀ x y : ℝ,
      0 ≤ (A₁ x * A₂ y - A₁ y * A₂ x) * (B₁ x * B₂ y - B₁ y * B₂ x) := fun x y ↦ by
    rw [← apply_abs_eq_of_even hA₁ x, ← apply_abs_eq_of_even hA₁ y,
      ← apply_abs_eq_of_even hA₂ x, ← apply_abs_eq_of_even hA₂ y,
      ← apply_abs_eq_of_even hB₁ x, ← apply_abs_eq_of_even hB₁ y,
      ← apply_abs_eq_of_even hB₂ x, ← apply_abs_eq_of_even hB₂ y]
    rcases le_total |x| |y| with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (hA (abs_nonneg x) hxy))
        (sub_nonneg.mpr (hB (abs_nonneg x) hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hA (abs_nonneg y) hyx))
        (sub_nonpos.mpr (hB (abs_nonneg y) hyx))
  have hinner : ∀ x : ℝ,
      0 ≤ (A₁ x * B₁ x) * (∫ y, A₂ y * B₂ y) + (A₂ x * B₂ x) * (∫ y, A₁ y * B₁ y) -
        ((A₁ x * B₂ x) * (∫ y, A₂ y * B₁ y) + (A₂ x * B₁ x) * (∫ y, A₁ y * B₂ y)) := fun x ↦ by
    have hnn : 0 ≤ ∫ y, (A₁ x * A₂ y - A₁ y * A₂ x) * (B₁ x * B₂ y - B₁ y * B₂ x) :=
      integral_nonneg (hpt x)
    have hrew : (fun y ↦ (A₁ x * A₂ y - A₁ y * A₂ x) * (B₁ x * B₂ y - B₁ y * B₂ x)) =
        fun y ↦ ((A₁ x * B₁ x) * (A₂ y * B₂ y) + (A₂ x * B₂ x) * (A₁ y * B₁ y)) -
          ((A₁ x * B₂ x) * (A₂ y * B₁ y) + (A₂ x * B₁ x) * (A₁ y * B₂ y)) := by ext y; ring
    have hint1 : Integrable (fun y ↦ (A₁ x * B₁ x) * (A₂ y * B₂ y) +
        (A₂ x * B₂ x) * (A₁ y * B₁ y)) volume := (h22.const_mul _).add (h11.const_mul _)
    have hint2 : Integrable (fun y ↦ (A₁ x * B₂ x) * (A₂ y * B₁ y) +
        (A₂ x * B₁ x) * (A₁ y * B₂ y)) volume := (h21.const_mul _).add (h12.const_mul _)
    rw [hrew, integral_sub hint1 hint2, integral_add (h22.const_mul _) (h11.const_mul _),
      integral_add (h21.const_mul _) (h12.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have houter : 0 ≤ ∫ x,
      (((A₁ x * B₁ x) * (∫ y, A₂ y * B₂ y) + (A₂ x * B₂ x) * (∫ y, A₁ y * B₁ y)) -
        ((A₁ x * B₂ x) * (∫ y, A₂ y * B₁ y) + (A₂ x * B₁ x) * (∫ y, A₁ y * B₂ y))) :=
    integral_nonneg hinner
  have ho1 : Integrable (fun x ↦ (A₁ x * B₁ x) * (∫ y, A₂ y * B₂ y) +
      (A₂ x * B₂ x) * (∫ y, A₁ y * B₁ y)) volume := (h11.mul_const _).add (h22.mul_const _)
  have ho2 : Integrable (fun x ↦ (A₁ x * B₂ x) * (∫ y, A₂ y * B₁ y) +
      (A₂ x * B₁ x) * (∫ y, A₁ y * B₂ y)) volume := (h12.mul_const _).add (h21.mul_const _)
  rw [integral_sub ho1 ho2, integral_add (h11.mul_const _) (h22.mul_const _),
    integral_add (h12.mul_const _) (h21.mul_const _),
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const] at houter
  linarith

private lemma cosh_sub_le_cosh_add {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.cosh (A - B) ≤ Real.cosh (A + B) := by
  have h1 : Real.cosh (A + B) - Real.cosh (A - B) =
      (Real.exp A - Real.exp (-A)) * (Real.exp B - Real.exp (-B)) / 2 := by
    simp only [Real.cosh_eq, sub_eq_add_neg, neg_add_rev, neg_neg, Real.exp_add, Real.exp_neg]; ring
  have hA_exp : 0 ≤ Real.exp A - Real.exp (-A) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hB_exp : 0 ≤ Real.exp B - Real.exp (-B) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  linarith [div_nonneg (mul_nonneg hA_exp hB_exp) zero_le_two]

private lemma two_mul_cosh_mul_cosh (x y : ℝ) :
    2 * (Real.cosh x * Real.cosh y) = Real.cosh (x + y) + Real.cosh (x - y) := by
  simp only [Real.cosh_eq, sub_eq_add_neg, neg_add_rev, neg_neg, Real.exp_add, Real.exp_neg]; ring

private lemma cosh_mul_cosh_le {g₁ g₂ u₁ u₂ : ℝ}
    (hg₁ : 0 ≤ g₁) (hg : g₁ ≤ g₂) (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    Real.cosh (2 * g₁ * u₂) * Real.cosh (2 * g₂ * u₁) ≤
      Real.cosh (2 * g₁ * u₁) * Real.cosh (2 * g₂ * u₂) := by
  let A : ℝ := (g₂ + g₁) * (u₂ + u₁); let B : ℝ := (g₂ - g₁) * (u₂ - u₁)
  let C : ℝ := (g₂ + g₁) * (u₂ - u₁); let D : ℝ := (g₂ - g₁) * (u₂ + u₁)
  have hA : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ B := mul_nonneg (by linarith) (by linarith)
  have hC : 0 ≤ C := mul_nonneg (by linarith) (by linarith)
  have hD : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
  have h1 : 2 * (Real.cosh (2 * g₁ * u₁) * Real.cosh (2 * g₂ * u₂)) =
      Real.cosh (A + B) + Real.cosh (C + D) := by
    rw [two_mul_cosh_mul_cosh, ← Real.cosh_neg (2 * g₁ * u₁ - 2 * g₂ * u₂)]
    congr 2 <;> dsimp [A, B, C, D] <;> ring
  have h2 : 2 * (Real.cosh (2 * g₁ * u₂) * Real.cosh (2 * g₂ * u₁)) =
      Real.cosh (A - B) + Real.cosh (C - D) := by
    rw [two_mul_cosh_mul_cosh]; congr 2 <;> dsimp [A, B, C, D] <;> ring
  linarith [cosh_sub_le_cosh_add hA hB, cosh_sub_le_cosh_add hC hD]

private lemma integral_emnPotentialMeasure_eq_integral_mul {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) (f : ℝ → ℝ) :
    ∫ x, f x ∂emnPotentialMeasure a V = ∫ x, f x * emnPotentialDensity a V x := by
  rw [h.integral_emnPotentialMeasure, ← MeasureTheory.integral_div,
    ← integral_indicator (measurableSet_emnSupport a)]
  congr 1; ext x
  by_cases hx : x ∈ emnSupport a
  · rw [Set.indicator_of_mem hx, emnPotentialDensity_of_mem hx, mul_div_assoc]
  · rw [Set.indicator_of_notMem hx, emnPotentialDensity_of_notMem hx, mul_zero]

private lemma integrable_mul_emnPotentialDensity {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {f : ℝ → ℝ} (hf : Integrable f (emnPotentialMeasure a V)) :
    Integrable (fun x ↦ f x * emnPotentialDensity a V x) volume := by
  rw [h.integrable_emnPotentialMeasure_iff] at hf
  have hdiv : IntegrableOn (fun x ↦ f x * Real.exp (-V x) / emnPotentialPartition a V)
      (emnSupport a) volume := hf.div_const (emnPotentialPartition a V)
  rw [← integrable_indicator_iff (measurableSet_emnSupport a)] at hdiv
  refine hdiv.congr (Eventually.of_forall fun x ↦ ?_); dsimp only
  by_cases hx : x ∈ emnSupport a
  · rw [Set.indicator_of_mem hx, emnPotentialDensity_of_mem hx, mul_div_assoc]
  · rw [Set.indicator_of_notMem hx, emnPotentialDensity_of_notMem hx, mul_zero]

/-- For every single-site measure `\nu` in Definition 1.1, `deriv (oneSiteMagnetization ν)` is
nonincreasing on `[0, \infty)` (Section 2, Lemma 2.1 proof, lines 234--241). -/
theorem IsEMNSingleSiteMeasure.antitoneOn_deriv_oneSiteMagnetization {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) : AntitoneOn (deriv (oneSiteMagnetization ν)) (Ici 0) := by
  rcases isEMNSingleSiteMeasure_iff.mp hν with ⟨a, V, h, rfl⟩
  set p : ℝ → ℝ := emnPotentialDensity a V
  set W : ℝ → ℝ → ℝ := fun u v ↦ p (u + v) * p (u - v)
  set D : ℝ → ℝ := fun u ↦ ∫ v : ℝ, W u v; set N : ℝ → ℝ := fun u ↦ ∫ v : ℝ, 4 * v ^ 2 * W u v
  have hp_meas : Measurable p := h.measurable_emnPotentialDensity
  have hp_nn : ∀ x, 0 ≤ p x := h.emnPotentialDensity_nonneg
  have hp_even : ∀ x, p (-x) = p x := h.emnPotentialDensity_neg
  obtain ⟨c₀, hc₀_pos, M, hM_pos, hp_bd⟩ := h.exists_gaussian_density_bound
  have hW_nn : ∀ u v, 0 ≤ W u v := fun u v ↦ mul_nonneg (hp_nn _) (hp_nn _)
  have hW_even_u : ∀ u v, W (-u) v = W u v := fun u v ↦ by
    dsimp [W]; rw [← hp_even (u - v), ← hp_even (u + v)]; ring_nf
  have hW_even_v : ∀ u v, W u (-v) = W u v := fun u v ↦ by dsimp [W]; ring_nf
  have hW_bd : ∀ u v, W u v ≤
      (M * Real.exp (-2 * c₀ * u ^ 2)) * (M * Real.exp (-2 * c₀ * v ^ 2)) := fun u v ↦ by
    calc W u v ≤ (M * Real.exp (-c₀ * (u + v) ^ 2)) * (M * Real.exp (-c₀ * (u - v) ^ 2)) :=
          mul_le_mul (hp_bd _) (hp_bd _) (hp_nn _) (mul_nonneg hM_pos.le (Real.exp_pos _).le)
      _ = M * M * Real.exp (-c₀ * (u + v) ^ 2 + -c₀ * (u - v) ^ 2) := by rw [Real.exp_add]; ring
      _ = (M * Real.exp (-2 * c₀ * u ^ 2)) * (M * Real.exp (-2 * c₀ * v ^ 2)) := by
          have : -c₀ * (u + v) ^ 2 + -c₀ * (u - v) ^ 2 = -2 * c₀ * u ^ 2 + -2 * c₀ * v ^ 2 := by
            ring
          rw [this, Real.exp_add]; ring
  have hgauss_v : Integrable (fun v : ℝ ↦ M * Real.exp (-2 * c₀ * v ^ 2)) volume := by
    simpa only [neg_mul] using
      (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * c₀)).const_mul M
  have hgauss_v2 : Integrable (fun v : ℝ ↦ 4 * v ^ 2 * (M * Real.exp (-2 * c₀ * v ^ 2)))
      volume := by
    have hdom : Integrable (fun v : ℝ ↦
        4 * M * Real.exp (2 ^ 2 / (4 * c₀)) * Real.exp (-c₀ * v ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hc₀_pos).const_mul _
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := abs_pow_mul_exp_le_gaussian hc₀_pos 2 0 v
    simp only [abs_zero, sq_abs, Nat.cast_ofNat, add_zero, zero_mul, Real.exp_zero, mul_one] at h1
    calc 4 * v ^ 2 * (M * Real.exp (-2 * c₀ * v ^ 2))
        = 4 * M * (v ^ 2 * Real.exp (-c₀ * v ^ 2)) * Real.exp (-c₀ * v ^ 2) := by
          have : -2 * c₀ * v ^ 2 = -c₀ * v ^ 2 + -c₀ * v ^ 2 := by ring
          rw [this, Real.exp_add]; ring
      _ ≤ 4 * M * (Real.exp (2 ^ 2 / (4 * c₀)) * Real.exp (c₀ * v ^ 2) *
            Real.exp (-c₀ * v ^ 2)) * Real.exp (-c₀ * v ^ 2) := by gcongr
      _ = 4 * M * Real.exp (2 ^ 2 / (4 * c₀)) * Real.exp (-c₀ * v ^ 2) := by
          have : Real.exp (c₀ * v ^ 2) * Real.exp (-c₀ * v ^ 2) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          rw [mul_assoc (Real.exp (2 ^ 2 / (4 * c₀))), this, mul_one]
  have hW_int : ∀ u : ℝ, Integrable (fun v ↦ W u v) volume := fun u ↦ by
    refine (hgauss_v.const_mul (M * Real.exp (-2 * c₀ * u ^ 2))).mono'
      (by dsimp [W]; fun_prop) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (hW_nn u v)]; exact hW_bd u v
  have hW2_int : ∀ u : ℝ, Integrable (fun v ↦ 4 * v ^ 2 * W u v) volume := fun u ↦ by
    refine (hgauss_v2.const_mul (M * Real.exp (-2 * c₀ * u ^ 2))).mono'
      (by dsimp [W]; fun_prop) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hW_nn u v))]
    linarith [mul_le_mul_of_nonneg_left (hW_bd u v) (by positivity : (0 : ℝ) ≤ 4 * v ^ 2)]
  have hD_even : ∀ u, D (-u) = D u := fun u ↦ by dsimp [D]; simp_rw [hW_even_u]
  have hN_even : ∀ u, N (-u) = N u := fun u ↦ by dsimp [N]; simp_rw [hW_even_u]
  have hD_nn : ∀ u, 0 ≤ D u := fun u ↦ integral_nonneg (hW_nn u)
  have hN_nn : ∀ u, 0 ≤ N u := fun u ↦
    integral_nonneg fun v ↦ mul_nonneg (by positivity) (hW_nn u v)
  have hD_bd : ∀ u, D u ≤ (M * ∫ v, M * Real.exp (-2 * c₀ * v ^ 2)) *
      Real.exp (-2 * c₀ * u ^ 2) := fun u ↦ by
    calc D u ≤ ∫ v, (M * Real.exp (-2 * c₀ * u ^ 2)) * (M * Real.exp (-2 * c₀ * v ^ 2)) :=
          integral_mono (hW_int u) (hgauss_v.const_mul _) (hW_bd u)
      _ = (M * ∫ v, M * Real.exp (-2 * c₀ * v ^ 2)) * Real.exp (-2 * c₀ * u ^ 2) := by
          rw [integral_const_mul]; ring
  have hN_bd : ∀ u, N u ≤ (M * ∫ v, 4 * v ^ 2 * (M * Real.exp (-2 * c₀ * v ^ 2))) *
      Real.exp (-2 * c₀ * u ^ 2) := fun u ↦ by
    calc N u ≤ ∫ v, (M * Real.exp (-2 * c₀ * u ^ 2)) *
            (4 * v ^ 2 * (M * Real.exp (-2 * c₀ * v ^ 2))) :=
          integral_mono (hW2_int u) (hgauss_v2.const_mul _) fun v ↦ by
            linarith [mul_le_mul_of_nonneg_left (hW_bd u v) (by positivity : (0 : ℝ) ≤ 4 * v ^ 2)]
      _ = (M * ∫ v, 4 * v ^ 2 * (M * Real.exp (-2 * c₀ * v ^ 2))) *
            Real.exp (-2 * c₀ * u ^ 2) := by rw [integral_const_mul]; ring
  have hND_mono : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → N u₂ * D u₁ ≤ N u₁ * D u₂ :=
    fun u₁ u₂ hu₁ hu ↦ by
      have hcheb := integral_mul_le_of_even_cross_nonneg
        (A₁ := fun _ : ℝ ↦ (1 : ℝ)) (A₂ := fun v : ℝ ↦ 4 * v ^ 2)
        (B₁ := fun v : ℝ ↦ W u₂ v) (B₂ := fun v : ℝ ↦ W u₁ v)
        (fun _ ↦ rfl) (fun v ↦ by ring) (hW_even_v u₂) (hW_even_v u₁)
        (by simpa using hW_int u₂) (by simpa using hW_int u₁) (hW2_int u₂) (hW2_int u₁)
        (fun v₁ v₂ hv₁ hv ↦ by nlinarith)
        (fun v₁ v₂ hv₁ hv ↦ by dsimp [W]; linarith [h.density_mul_add_sub_le hu₁ hu hv₁ hv])
      simp only [one_mul] at hcheb; dsimp [D, N]; linarith
  have hD_meas : AEStronglyMeasurable D volume := by
    have hWM : Measurable (Function.uncurry W) := by dsimp [Function.uncurry, W]; fun_prop
    exact hWM.aestronglyMeasurable.integral_prod_right'
  have hN_meas : AEStronglyMeasurable N volume := by
    have hWM2 : Measurable (Function.uncurry fun u v : ℝ ↦ 4 * v ^ 2 * W u v) := by
      dsimp [Function.uncurry, W]; fun_prop
    exact hWM2.aestronglyMeasurable.integral_prod_right'
  have hcosh_dom : ∀ s : ℝ, Integrable (fun u : ℝ ↦
      Real.cosh (2 * s * u) * Real.exp (-2 * c₀ * u ^ 2)) volume := fun s ↦ by
    have hdom : Integrable (fun u : ℝ ↦
        Real.exp ((0 + |2 * s|) ^ 2 / (4 * c₀)) * Real.exp (-c₀ * u ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hc₀_pos).const_mul _
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le)]
    have hcosh_le : Real.cosh (2 * s * u) ≤ Real.exp (|2 * s| * |u|) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (2 * s * u) ≤ Real.exp (|2 * s| * |u|) :=
        Real.exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self _)
      have h2 : Real.exp (-(2 * s * u)) ≤ Real.exp (|2 * s| * |u|) :=
        Real.exp_le_exp.mpr (by rw [← abs_mul]; exact neg_le_abs _)
      linarith
    have h1 := abs_pow_mul_exp_le_gaussian hc₀_pos 0 |2 * s| u
    simp only [pow_zero, one_mul, Nat.cast_zero, abs_abs] at h1
    calc Real.cosh (2 * s * u) * Real.exp (-2 * c₀ * u ^ 2)
        ≤ Real.exp (|2 * s| * |u|) * Real.exp (-2 * c₀ * u ^ 2) :=
          mul_le_mul_of_nonneg_right hcosh_le (Real.exp_pos _).le
      _ = (Real.exp (|2 * s| * |u|) * Real.exp (-c₀ * u ^ 2)) * Real.exp (-c₀ * u ^ 2) := by
          have : -2 * c₀ * u ^ 2 = -c₀ * u ^ 2 + -c₀ * u ^ 2 := by ring
          rw [this, Real.exp_add]; ring
      _ ≤ (Real.exp ((0 + |2 * s|) ^ 2 / (4 * c₀)) * Real.exp (c₀ * u ^ 2) *
            Real.exp (-c₀ * u ^ 2)) * Real.exp (-c₀ * u ^ 2) := by gcongr
      _ = Real.exp ((0 + |2 * s|) ^ 2 / (4 * c₀)) * Real.exp (-c₀ * u ^ 2) := by
          have : Real.exp (c₀ * u ^ 2) * Real.exp (-c₀ * u ^ 2) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          rw [mul_assoc (Real.exp ((0 + |2 * s|) ^ 2 / (4 * c₀))), this, mul_one]
  have hcoshD_int : ∀ s : ℝ, Integrable (fun u ↦ Real.cosh (2 * s * u) * D u) volume := fun s ↦ by
    refine ((hcosh_dom s).const_mul (M * ∫ v, M * Real.exp (-2 * c₀ * v ^ 2))).mono'
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hD_meas) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (hD_nn u))]
    linarith [mul_le_mul_of_nonneg_left (hD_bd u) (Real.cosh_pos (2 * s * u)).le]
  have hcoshN_int : ∀ s : ℝ, Integrable (fun u ↦ Real.cosh (2 * s * u) * N u) volume := fun s ↦ by
    refine ((hcosh_dom s).const_mul
      (M * ∫ v, 4 * v ^ 2 * (M * Real.exp (-2 * c₀ * v ^ 2)))).mono'
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hN_meas) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (hN_nn u))]
    linarith [mul_le_mul_of_nonneg_left (hN_bd u) (Real.cosh_pos (2 * s * u)).le]
  have hexp_eq_cosh : ∀ (s : ℝ) (f : ℝ → ℝ), AEStronglyMeasurable f volume →
      (∀ u, 0 ≤ f u) → (∀ u, f (-u) = f u) →
      Integrable (fun u ↦ Real.cosh (2 * s * u) * f u) volume →
      (∫ u, Real.exp (2 * s * u) * f u) = ∫ u, Real.cosh (2 * s * u) * f u := by
    intro s f hf_meas hf_nn hf_even hf_int
    have hneg : (∫ u, Real.exp (2 * s * (-u)) * f u) = ∫ u, Real.exp (2 * s * u) * f u := by
      simpa [hf_even] using integral_neg_eq_self (fun u ↦ Real.exp (2 * s * u) * f u) volume
    have hsum : (∫ u, Real.exp (2 * s * u) * f u) + (∫ u, Real.exp (2 * s * (-u)) * f u) =
        2 * ∫ u, Real.cosh (2 * s * u) * f u := by
      have hi1 : Integrable (fun u ↦ Real.exp (2 * s * u) * f u) volume := by
        refine (hf_int.const_mul 2).mono'
          (((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).aestronglyMeasurable).mul hf_meas)
          (Eventually.of_forall fun u ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn u))]
        have : Real.exp (2 * s * u) ≤ 2 * Real.cosh (2 * s * u) := by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * s * u))]
        nlinarith [hf_nn u]
      have hi2 : Integrable (fun u ↦ Real.exp (2 * s * (-u)) * f u) volume := by
        simpa [hf_even] using hi1.comp_neg
      rw [← integral_add hi1 hi2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
      have : 2 * s * -u = -(2 * s * u) := by ring
      rw [this, Real.cosh_eq]; ring
    linarith
  have hZ_eq : ∀ s : ℝ, oneSitePartition (emnPotentialMeasure a V) s ^ 2 =
      2 * ∫ u, Real.cosh (2 * s * u) * D u := fun s ↦ by
    have h0_int : Integrable (fun x ↦ Real.exp (s * x) * p x) volume :=
      integrable_mul_emnPotentialDensity h (hν.integrable_exp_mul s)
    rw [oneSitePartition_def, integral_emnPotentialMeasure_eq_integral_mul h]
    have hprod : (∫ x, Real.exp (s * x) * p x) ^ 2 =
        ∫ x, ∫ y, Real.exp (s * (x + y)) * p x * p y := by
      rw [sq, ← integral_mul_const]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [mul_add, Real.exp_add]; ring
    have hF_meas : Measurable (Function.uncurry
        fun x y : ℝ ↦ Real.exp (s * (x + y)) * p x * p y) := by fun_prop
    have hF_int : Integrable (Function.uncurry
        fun x y : ℝ ↦ Real.exp (s * (x + y)) * p x * p y) (volume.prod volume) := by
      refine (h0_int.mul_prod h0_int).congr (Eventually.of_forall fun z ↦ ?_)
      dsimp [Function.uncurry]; rw [mul_add, Real.exp_add]; ring
    rw [hprod, integral_integral_add_sub hF_meas hF_int]; congr 1
    have hrew : (∫ u, ∫ v, Real.exp (s * (u + v + (u - v))) * p (u + v) * p (u - v)) =
        ∫ u, Real.exp (2 * s * u) * D u := by
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [D, W]; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_); dsimp only
      have : s * (u + v + (u - v)) = 2 * s * u := by ring
      rw [this]; ring
    rw [hrew, hexp_eq_cosh s D hD_meas hD_nn hD_even (hcoshD_int s)]
  have hnum_eq : ∀ s : ℝ,
      (∫ x, x ^ 2 * Real.exp (s * x) ∂emnPotentialMeasure a V) *
        oneSitePartition (emnPotentialMeasure a V) s -
        (∫ x, x * Real.exp (s * x) ∂emnPotentialMeasure a V) ^ 2 =
      ∫ u, Real.cosh (2 * s * u) * N u := fun s ↦ by
    have h0_int : Integrable (fun x ↦ Real.exp (s * x) * p x) volume :=
      integrable_mul_emnPotentialDensity h (hν.integrable_exp_mul s)
    have h1_int : Integrable (fun x ↦ (x * Real.exp (s * x)) * p x) volume :=
      integrable_mul_emnPotentialDensity h (hν.integrable_id_mul_exp s)
    have h2_int : Integrable (fun x ↦ (x ^ 2 * Real.exp (s * x)) * p x) volume :=
      integrable_mul_emnPotentialDensity h (hν.integrable_sq_mul_exp s)
    rw [oneSitePartition_def, integral_emnPotentialMeasure_eq_integral_mul h,
      integral_emnPotentialMeasure_eq_integral_mul h,
      integral_emnPotentialMeasure_eq_integral_mul h]
    have hdouble : 2 * ((∫ x, x ^ 2 * Real.exp (s * x) * p x) * (∫ x, Real.exp (s * x) * p x) -
        (∫ x, x * Real.exp (s * x) * p x) ^ 2) =
        ∫ x, ∫ y, (x - y) ^ 2 * Real.exp (s * (x + y)) * p x * p y := by
      have hrew : (∫ x, ∫ y, (x - y) ^ 2 * Real.exp (s * (x + y)) * p x * p y) =
          ∫ x, (((x ^ 2 * Real.exp (s * x) * p x) * (∫ y, Real.exp (s * y) * p y) +
            (Real.exp (s * x) * p x) * (∫ y, y ^ 2 * Real.exp (s * y) * p y)) -
            (2 * (x * Real.exp (s * x) * p x)) * (∫ y, y * Real.exp (s * y) * p y)) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
        have h_inner : (fun y ↦ (x - y) ^ 2 * Real.exp (s * (x + y)) * p x * p y) =
            fun y ↦ ((x ^ 2 * Real.exp (s * x) * p x) * (Real.exp (s * y) * p y) +
              (Real.exp (s * x) * p x) * (y ^ 2 * Real.exp (s * y) * p y)) -
              (2 * (x * Real.exp (s * x) * p x)) * (y * Real.exp (s * y) * p y) := by
          ext y; rw [mul_add, Real.exp_add]; ring
        have hi12 : Integrable (fun y ↦
            (x ^ 2 * Real.exp (s * x) * p x) * (Real.exp (s * y) * p y) +
            (Real.exp (s * x) * p x) * (y ^ 2 * Real.exp (s * y) * p y)) volume :=
          (h0_int.const_mul _).add (h2_int.const_mul _)
        rw [h_inner, integral_sub hi12 (h1_int.const_mul _),
          integral_add (h0_int.const_mul _) (h2_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
      have ho12 : Integrable (fun x ↦
          (x ^ 2 * Real.exp (s * x) * p x) * (∫ y, Real.exp (s * y) * p y) +
          (Real.exp (s * x) * p x) * (∫ y, y ^ 2 * Real.exp (s * y) * p y)) volume :=
        (h2_int.mul_const _).add (h0_int.mul_const _)
      rw [hrew, integral_sub ho12 ((h1_int.const_mul 2).mul_const _),
        integral_add (h2_int.mul_const _) (h0_int.mul_const _),
        integral_mul_const, integral_mul_const, integral_mul_const, integral_const_mul]
      ring
    have hF_meas : Measurable (Function.uncurry
        fun x y : ℝ ↦ (x - y) ^ 2 * Real.exp (s * (x + y)) * p x * p y) := by fun_prop
    have hF_int : Integrable (Function.uncurry
        fun x y : ℝ ↦ (x - y) ^ 2 * Real.exp (s * (x + y)) * p x * p y) (volume.prod volume) := by
      refine (((h2_int.mul_prod h0_int).add (h0_int.mul_prod h2_int)).sub
        ((h1_int.const_mul 2).mul_prod h1_int)).congr (Eventually.of_forall fun z ↦ ?_)
      dsimp [Function.uncurry]; rw [mul_add, Real.exp_add]; ring
    have hchg := integral_integral_add_sub hF_meas hF_int
    have hrew2 : (∫ u, ∫ v,
        (u + v - (u - v)) ^ 2 * Real.exp (s * (u + v + (u - v))) * p (u + v) * p (u - v)) =
        ∫ u, Real.exp (2 * s * u) * N u := by
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [N, W]; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_); dsimp only
      have h1 : (u + v - (u - v)) ^ 2 = 4 * v ^ 2 := by ring
      have h2 : s * (u + v + (u - v)) = 2 * s * u := by ring
      rw [h1, h2]; ring
    rw [hrew2, hexp_eq_cosh s N hN_meas hN_nn hN_even (hcoshN_int s)] at hchg; linarith
  intro g₁ hg₁ g₂ hg₂ hg
  rw [hν.deriv_oneSiteMagnetization_eq g₁, hν.deriv_oneSiteMagnetization_eq g₂,
    hnum_eq g₁, hnum_eq g₂]
  have hZ₁_pos : 0 < oneSitePartition (emnPotentialMeasure a V) g₁ ^ 2 :=
    sq_pos_of_pos (hν.oneSitePartition_pos g₁)
  have hZ₂_pos : 0 < oneSitePartition (emnPotentialMeasure a V) g₂ ^ 2 :=
    sq_pos_of_pos (hν.oneSitePartition_pos g₂)
  rw [div_le_div_iff₀ hZ₂_pos hZ₁_pos, hZ_eq g₁, hZ_eq g₂]
  have hcheb_u := integral_mul_le_of_even_cross_nonneg
    (A₁ := fun u ↦ Real.cosh (2 * g₁ * u)) (A₂ := fun u ↦ Real.cosh (2 * g₂ * u))
    (B₁ := N) (B₂ := D)
    (fun u ↦ by rw [mul_neg, Real.cosh_neg]) (fun u ↦ by rw [mul_neg, Real.cosh_neg])
    hN_even hD_even (hcoshN_int g₁) (hcoshD_int g₁) (hcoshN_int g₂) (hcoshD_int g₂)
    (fun u₁ u₂ hu₁ hu ↦ cosh_mul_cosh_le hg₁ hg hu₁ hu) hND_mono
  linarith

/-- For every single-site measure `\nu` in Definition 1.1 and `s \ge 0`,
`m''(s) \le 0` (Section 2, Lemma 2.1 proof, line 237). -/
theorem IsEMNSingleSiteMeasure.deriv_deriv_oneSiteMagnetization_nonpos {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) {s : ℝ} (hs : 0 ≤ s) :
    deriv (deriv (oneSiteMagnetization ν)) s ≤ 0 := by
  let f : ℝ → ℝ := deriv (oneSiteMagnetization ν)
  have hwithin : HasDerivWithinAt f (deriv f s) (Ioi s) s :=
    (hν.differentiable_deriv_oneSiteMagnetization s).hasDerivAt.hasDerivWithinAt
  have hIoi : Ioi s \ {s} = Ioi s := by
    ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_gt
  rw [hasDerivWithinAt_iff_tendsto_slope, hIoi] at hwithin
  refine le_of_tendsto hwithin ?_; filter_upwards [self_mem_nhdsWithin] with y hy
  rw [mem_Ioi] at hy; rw [slope_def_field]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.mpr hy.le)
  linarith [hν.antitoneOn_deriv_oneSiteMagnetization hs (le_trans hs hy.le) hy.le]

/-- For every single-site measure `\nu` in Definition 1.1, the map
`g \mapsto m(g + h) - m(g - h)` is even (Lemma 2.1, `\label{lem:one-site}`). -/
theorem IsEMNSingleSiteMeasure.oneSiteMagnetization_sub_even {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) (g h : ℝ) :
    oneSiteMagnetization ν (-g + h) - oneSiteMagnetization ν (-g - h) =
      oneSiteMagnetization ν (g + h) - oneSiteMagnetization ν (g - h) := by
  have h1 : -g + h = -(g - h) := by ring
  have h2 : -g - h = -(g + h) := by ring
  rw [h1, h2, hν.oneSiteMagnetization_neg (g - h), hν.oneSiteMagnetization_neg (g + h)]; ring

/-- For every single-site measure `\nu` in Definition 1.1 and `h \ge 0`, the map
`g \mapsto m(g + h) - m(g - h)` is nonincreasing on `[0, \infty)`
(Lemma 2.1, `\label{lem:one-site}`). -/
theorem IsEMNSingleSiteMeasure.antitoneOn_oneSiteMagnetization_sub {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) {h : ℝ} (hh : 0 ≤ h) :
    AntitoneOn (fun g ↦ oneSiteMagnetization ν (g + h) - oneSiteMagnetization ν (g - h))
      (Ici 0) := by
  have hdiff : Differentiable ℝ
      (fun g ↦ oneSiteMagnetization ν (g + h) - oneSiteMagnetization ν (g - h)) :=
    (hν.differentiable_oneSiteMagnetization.comp (differentiable_id.add_const h)).sub
      (hν.differentiable_oneSiteMagnetization.comp (differentiable_id.sub_const h))
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun g hg ↦ ?_
  rw [interior_Ici, mem_Ioi] at hg
  have hd1 : HasDerivAt (fun s ↦ oneSiteMagnetization ν (s + h))
      (deriv (oneSiteMagnetization ν) (g + h) * (1 + 0)) g :=
    HasDerivAt.comp g (hν.differentiable_oneSiteMagnetization (g + h)).hasDerivAt
      ((hasDerivAt_id g).add (hasDerivAt_const g h))
  have hd2 : HasDerivAt (fun s ↦ oneSiteMagnetization ν (s - h))
      (deriv (oneSiteMagnetization ν) (g - h) * (1 - 0)) g :=
    HasDerivAt.comp g (hν.differentiable_oneSiteMagnetization (g - h)).hasDerivAt
      ((hasDerivAt_id g).sub (hasDerivAt_const g h))
  have hd_sub : deriv (fun s ↦ oneSiteMagnetization ν (s + h) - oneSiteMagnetization ν (s - h)) g =
      deriv (oneSiteMagnetization ν) (g + h) * (1 + 0) -
        deriv (oneSiteMagnetization ν) (g - h) * (1 - 0) := (hd1.sub hd2).deriv
  have habs_eq : deriv (oneSiteMagnetization ν) |g - h| =
      deriv (oneSiteMagnetization ν) (g - h) :=
    apply_abs_eq_of_even hν.deriv_oneSiteMagnetization_neg (g - h)
  have habs_le : |g - h| ≤ g + h := by rw [abs_le]; constructor <;> linarith
  have hanti := hν.antitoneOn_deriv_oneSiteMagnetization
    (abs_nonneg (g - h)) (by linarith : (0 : ℝ) ≤ g + h) habs_le
  linarith

/-- One-site Ding--Song--Sun comparison inequality: for every single-site measure `\nu` in
Definition 1.1, `h \ge 0`, and `g \in \mathbb{R}`, `m(g + h) - m(g - h) \le 2 m(h)`
(Lemma 2.1, `\label{lem:one-site}`, line 225). -/
theorem IsEMNSingleSiteMeasure.oneSiteMagnetization_add_sub_le_two_mul {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) {h : ℝ} (hh : 0 ≤ h) (g : ℝ) :
    oneSiteMagnetization ν (g + h) - oneSiteMagnetization ν (g - h) ≤
      2 * oneSiteMagnetization ν h := by
  have heven := apply_abs_eq_of_even
    (f := fun s ↦ oneSiteMagnetization ν (s + h) - oneSiteMagnetization ν (s - h))
    (fun s ↦ hν.oneSiteMagnetization_sub_even s h) g
  have hle := hν.antitoneOn_oneSiteMagnetization_sub hh
    (le_rfl : (0 : ℝ) ∈ Ici 0) (abs_nonneg g) (abs_nonneg g)
  dsimp only at hle; rw [heven, zero_add, zero_sub, hν.oneSiteMagnetization_neg h] at hle; linarith

/-! ### 4. Remark 1.2 Benchmark Potentials (`\varphi^4` and sinh-Gordon) -/

theorem phiFourPotential_ge_quadratic {α : ℝ} (hα : 0 < α) (β K x : ℝ) :
    K * x ^ 2 - (K - β) ^ 2 / (4 * α) ≤ phiFourPotential α β x := by
  rw [phiFourPotential_apply]
  have hsq : 0 ≤ (2 * α * x ^ 2 - (K - β)) ^ 2 := sq_nonneg _
  have hdiv : (K - β) ^ 2 / (4 * α) * (4 * α) = (K - β) ^ 2 := div_mul_cancel₀ _ (by positivity)
  nlinarith

theorem isEMNPotential_phiFourPotential {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsEMNPotential ⊤ (phiFourPotential α β) := by
  rw [isEMNPotential_iff]
  have hdef : phiFourPotential α β = fun x ↦ α * x ^ 4 + β * x ^ 2 :=
    funext (phiFourPotential_def α β)
  have hderiv : deriv (phiFourPotential α β) = fun x ↦ 4 * α * x ^ 3 + 2 * β * x := by
    rw [hdef]; ext x
    have hd1 : HasDerivAt (fun y : ℝ ↦ α * y ^ 4) (α * ((4 : ℕ) * x ^ (4 - 1))) x :=
      (hasDerivAt_pow 4 x).const_mul α
    have hd2 : HasDerivAt (fun y : ℝ ↦ β * y ^ 2) (β * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul β
    have hd : HasDerivAt (fun y : ℝ ↦ α * y ^ 4 + β * y ^ 2)
        (α * ((4 : ℕ) * x ^ (4 - 1)) + β * ((2 : ℕ) * x ^ (2 - 1))) x := hd1.add hd2
    rw [hd.deriv]; push_cast; ring
  refine ⟨ENNReal.zero_lt_top, ?_, fun x _ ↦ by simp only [phiFourPotential_apply]; ring, ?_, ?_⟩
  · rw [hdef]
    exact ((contDiff_const.mul (contDiff_id.pow 4)).add
      (contDiff_const.mul (contDiff_id.pow 2))).contDiffOn
  · rw [emnPosSupport_top, hderiv]
    have hcube : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ 3) := by
      have hd_cube : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := fun x ↦ by
        simpa using hasDerivAt_pow 3 x
      refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (continuous_id.pow 3).continuousOn
        (differentiable_id.pow 3).differentiableOn fun x hx y hy hxy ↦ ?_
      rw [interior_Ici, mem_Ioi] at hx hy; rw [(hd_cube x).deriv, (hd_cube y).deriv]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy 2) (by norm_num)
    have h1 : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ (4 * α) • x ^ 3) := hcube.smul (by positivity)
    have h2 : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ (2 * β) • x) :=
      ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
    exact (h1.add h2).congr fun x _ ↦ by simp [Pi.add_apply, smul_eq_mul]
  · rw [emnSupport_top, integrableOn_univ]
    have hdom : Integrable (fun x : ℝ ↦
        Real.exp ((1 - β) ^ 2 / (4 * α)) * Real.exp (-1 * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hdom.mono' (by simp_rw [phiFourPotential_apply]; fun_prop)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [phiFourPotential_ge_quadratic hα β 1 x])

theorem phiFourPotential_le_sinhGordonPotential {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    phiFourPotential (α / 48) β x ≤ sinhGordonPotential α β x := by
  rw [phiFourPotential_apply, sinhGordonPotential_apply]
  have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  have hpow4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  have hexp_le : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]; rcases abs_choice x with h | h <;> rw [h]
    · linarith [Real.exp_pos (-x)]
    · linarith [Real.exp_pos x]
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  rw [hpow4, hfac] at h1
  have hcosh_ge : x ^ 4 / 48 ≤ Real.cosh x := by linarith
  linarith [mul_le_mul_of_nonneg_left hcosh_ge hα.le]

theorem isEMNPotential_sinhGordonPotential {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsEMNPotential ⊤ (sinhGordonPotential α β) := by
  rw [isEMNPotential_iff]
  have hdef : sinhGordonPotential α β = fun x ↦ α * Real.cosh x + β * x ^ 2 :=
    funext (sinhGordonPotential_def α β)
  have hderiv : deriv (sinhGordonPotential α β) = fun x ↦ α * Real.sinh x + 2 * β * x := by
    rw [hdef]; ext x
    have hd1 : HasDerivAt (fun y : ℝ ↦ α * Real.cosh y) (α * Real.sinh x) x :=
      (Real.hasDerivAt_cosh x).const_mul α
    have hd2 : HasDerivAt (fun y : ℝ ↦ β * y ^ 2) (β * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul β
    have hd : HasDerivAt (fun y : ℝ ↦ α * Real.cosh y + β * y ^ 2)
        (α * Real.sinh x + β * ((2 : ℕ) * x ^ (2 - 1))) x := hd1.add hd2
    rw [hd.deriv]; push_cast; ring
  refine ⟨ENNReal.zero_lt_top, ?_,
    fun x _ ↦ by simp [sinhGordonPotential_apply, Real.cosh_neg], ?_, ?_⟩
  · rw [hdef]
    exact ((contDiff_const.mul Real.contDiff_cosh).add
      (contDiff_const.mul (contDiff_id.pow 2))).contDiffOn
  · rw [emnPosSupport_top, hderiv]
    have hsinh : ConvexOn ℝ (Ici 0) Real.sinh := by
      refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
        Real.differentiable_sinh.differentiableOn fun x hx y hy hxy ↦ ?_
      rw [interior_Ici, mem_Ioi] at hx hy; rw [Real.deriv_sinh]
      have hmono_cosh : MonotoneOn Real.cosh (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
          Real.differentiable_cosh.differentiableOn fun z hz ↦ ?_
        rw [interior_Ici, mem_Ioi] at hz; rw [Real.deriv_cosh, Real.sinh_nonneg_iff]; exact hz.le
      exact hmono_cosh hx.le hy.le hxy
    have h1 : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ α • Real.sinh x) := hsinh.smul hα.le
    have h2 : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ (2 * β) • x) :=
      ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
    exact (h1.add h2).congr fun x _ ↦ by simp [Pi.add_apply, smul_eq_mul]
  · have hphi :=
      (isEMNPotential_phiFourPotential (by positivity : 0 < α / 48) β).integrableOn_exp_neg
    refine hphi.mono' ?_ ?_
    · rw [emnSupport_top]
      have hcont : Continuous (fun x ↦ Real.exp (-sinhGordonPotential α β x)) := by
        simp_rw [sinhGordonPotential_apply]; fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (neg_le_neg (phiFourPotential_le_sinhGordonPotential hα β x))

theorem integrable_exp_mul_sq_phiFourPotential {α : ℝ} (hα : 0 < α) (β K : ℝ) :
    Integrable (fun x ↦ Real.exp (K * x ^ 2))
      (emnPotentialMeasure ⊤ (phiFourPotential α β)) := by
  have hpot := isEMNPotential_phiFourPotential hα β
  rw [hpot.integrable_emnPotentialMeasure_iff, emnSupport_top, integrableOn_univ]
  have hdom : Integrable (fun x : ℝ ↦
      Real.exp ((K + 1 - β) ^ 2 / (4 * α)) * Real.exp (-1 * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
  refine hdom.mono' (by simp_rw [phiFourPotential_apply]; fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [phiFourPotential_ge_quadratic hα β (K + 1) x])

theorem integrable_exp_mul_sq_sinhGordonPotential {α : ℝ} (hα : 0 < α) (β K : ℝ) :
    Integrable (fun x ↦ Real.exp (K * x ^ 2))
      (emnPotentialMeasure ⊤ (sinhGordonPotential α β)) := by
  have hpot := isEMNPotential_sinhGordonPotential hα β
  have hphi_pot := isEMNPotential_phiFourPotential (by positivity : 0 < α / 48) β
  rw [hpot.integrable_emnPotentialMeasure_iff]
  have hphi := (hphi_pot.integrable_emnPotentialMeasure_iff).mp
    (integrable_exp_mul_sq_phiFourPotential (by positivity : 0 < α / 48) β K)
  refine hphi.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · rw [emnSupport_top]
    have hcont : Continuous (fun x ↦
        Real.exp (K * x ^ 2) * Real.exp (-sinhGordonPotential α β x)) := by
      simp_rw [sinhGordonPotential_apply]; fun_prop
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (phiFourPotential_le_sinhGordonPotential hα β x)))
      (Real.exp_pos _).le

theorem integrable_gibbsWeight_of_all_gaussian_moments {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (f : V → ℝ) (ν : V → Measure ℝ) [∀ v, SigmaFinite (ν v)]
    (hgauss : ∀ (v : V) (K : ℝ), Integrable (fun y ↦ Real.exp (K * y ^ 2)) (ν v)) :
    Integrable (gibbsWeight J f) (Measure.pi ν) := by
  let K : V → ℝ := fun v ↦ (∑ u : V, (|J u v| + |J v u|)) + |f v|
  let G : V → ℝ → ℝ := fun v y ↦ Real.exp (K v * y ^ 2 + |f v|)
  have hG_int : ∀ v : V, Integrable (G v) (ν v) := fun v ↦ by
    have : G v = fun y ↦ Real.exp |f v| * Real.exp (K v * y ^ 2) := by
      ext y; dsimp [G]; rw [Real.exp_add]; ring
    rw [this]; exact (hgauss v (K v)).const_mul (Real.exp |f v|)
  refine (Integrable.fintype_prod hG_int).mono'
    (continuous_gibbsWeight J f).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (gibbsWeight_nonneg J f x), gibbsWeight_def]
  have hprod_eq : (∏ v : V, G v (x v)) = Real.exp (∑ v : V, (K v * x v ^ 2 + |f v|)) :=
    (Real.exp_sum Finset.univ (fun v ↦ K v * x v ^ 2 + |f v|)).symm
  rw [hprod_eq]; refine Real.exp_le_exp.mpr ?_; rw [gibbsExponent_def]
  have hquad : (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, J u v * x u * x v) ≤
      ∑ v : V, (∑ u : V, (|J u v| + |J v u|)) * x v ^ 2 := by
    have h1 : ∑ u : V, ∑ v : V, J u v * x u * x v ≤
        ∑ u : V, ∑ v : V, |J u v| * (x u ^ 2 + x v ^ 2) := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      have habs : J u v * x u * x v ≤ |J u v| * |x u| * |x v| := by
        calc J u v * x u * x v ≤ |J u v * x u * x v| := le_abs_self _
          _ = |J u v| * |x u| * |x v| := by rw [abs_mul, abs_mul]
      have h2xy : |x u| * |x v| ≤ x u ^ 2 + x v ^ 2 := by
        nlinarith [sq_nonneg (|x u| - |x v|), sq_abs (x u), sq_abs (x v),
          abs_nonneg (x u), abs_nonneg (x v)]
      nlinarith [abs_nonneg (J u v)]
    have h2 : (∑ u : V, ∑ v : V, |J u v| * (x u ^ 2 + x v ^ 2)) =
        (∑ v : V, (∑ u : V, |J v u|) * x v ^ 2) + (∑ v : V, (∑ u : V, |J u v|) * x v ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · simp_rw [← Finset.sum_mul]
      · rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    have h3 : (∑ v : V, (∑ u : V, |J v u|) * x v ^ 2) + (∑ v : V, (∑ u : V, |J u v|) * x v ^ 2) =
        ∑ v : V, (∑ u : V, (|J u v| + |J v u|)) * x v ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← add_mul, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hnn : 0 ≤ ∑ v : V, (∑ u : V, (|J u v| + |J v u|)) * x v ^ 2 :=
      Finset.sum_nonneg fun v _ ↦ mul_nonneg
        (Finset.sum_nonneg fun u _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
    linarith
  have hlin : (∑ v : V, f v * x v) ≤ ∑ v : V, (|f v| * x v ^ 2 + |f v|) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h1 : f v * x v ≤ |f v| * |x v| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |x v| ≤ x v ^ 2 + 1 := by
      nlinarith [sq_nonneg (|x v| - 1), sq_abs (x v), abs_nonneg (x v)]
    nlinarith [abs_nonneg (f v)]
  have hsum_eq : (∑ v : V, (∑ u : V, (|J u v| + |J v u|)) * x v ^ 2) +
      (∑ v : V, (|f v| * x v ^ 2 + |f v|)) = ∑ v : V, (K v * x v ^ 2 + |f v|) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by dsimp [K]; ring
  linarith

/-- For the `\varphi^4` benchmark potential `V_v(x) = \alpha_v x^4 + \beta_v x^2` with
`\alpha_v > 0` and `\beta_v \in \mathbb{R}`, the multi-site Gibbs weight `gibbsWeight J f` is
integrable for every coupling matrix `J` and external field `f` (Remark 1.2, lines 133--139). -/
theorem integrable_gibbsWeight_of_phiFourPotential {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (f : V → ℝ) {α : V → ℝ} (hα : ∀ v, 0 < α v) (β : V → ℝ) :
    Integrable (gibbsWeight J f)
      (Measure.pi fun v ↦ emnPotentialMeasure ⊤ (phiFourPotential (α v) (β v))) := by
  have : ∀ v, IsProbabilityMeasure (emnPotentialMeasure ⊤ (phiFourPotential (α v) (β v))) :=
    fun v ↦ (isEMNPotential_phiFourPotential (hα v) (β v)).isProbabilityMeasure
  exact integrable_gibbsWeight_of_all_gaussian_moments J f _
    fun v K ↦ integrable_exp_mul_sq_phiFourPotential (hα v) (β v) K

/-- For the sinh-Gordon benchmark potential `V_v(x) = \alpha_v \cosh x + \beta_v x^2` with
`\alpha_v > 0` and `\beta_v \in \mathbb{R}`, the multi-site Gibbs weight `gibbsWeight J f` is
integrable for every coupling matrix `J` and external field `f` (Remark 1.2, lines 135--139). -/
theorem integrable_gibbsWeight_of_sinhGordonPotential {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (f : V → ℝ) {α : V → ℝ} (hα : ∀ v, 0 < α v) (β : V → ℝ) :
    Integrable (gibbsWeight J f)
      (Measure.pi fun v ↦ emnPotentialMeasure ⊤ (sinhGordonPotential (α v) (β v))) := by
  have : ∀ v, IsProbabilityMeasure (emnPotentialMeasure ⊤ (sinhGordonPotential (α v) (β v))) :=
    fun v ↦ (isEMNPotential_sinhGordonPotential (hα v) (β v)).isProbabilityMeasure
  exact integrable_gibbsWeight_of_all_gaussian_moments J f _
    fun v K ↦ integrable_exp_mul_sq_sinhGordonPotential (hα v) (β v) K

end Papers.arxiv_2609_10528

end
