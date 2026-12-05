module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Dadlani, John S. McAlister, Tahra L.
   Eissa, Nina H. Fefferman, "Classification of dynamics for a two person model of planned
   behavior", arXiv:2601.11804, https://arxiv.org/abs/2601.11804, DOI:
   https://doi.org/10.1103/l3vx-x5yf. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2601_11804.Model
public import Papers.arxiv_2601_11804.Preliminary
public import Papers.arxiv_2601_11804.TwoPersonExplicit

/-!
# Poincaré Period Map, Inflection Point & Threshold Crossing

This file formalizes Section 3.4 and Appendices B–C of Dadlani, McAlister, Eissa, and Fefferman,
*"Classification of dynamics for a two person model of planned behavior"* (`arXiv:2601.11804v1`):

- **Poincaré period map & inflection point** (`inflectionPointOfInvariant`,
  `twoPersonPoincareMap`, `twoPersonInflectionPoint`): rational form
  $f(x) = \frac{\tanh M + x}{1 + x \tanh M}$, **Appendix B** properties ($x_*(M) \in (-1, 0)$,
  derivative $x_*'(M)$ and differentiability on $M \ne 0$, strict antitonicity on $(0, \infty)$,
  two-sided limit $0$ as $M \to 0$, limit $-1$ as $M \to \infty$), and **Theorem 1**
  (`twoPerson_poincareMap_deriv_trichotomy`).
- **Threshold crossing & Appendix C Banach contraction proof** (`twoPerson_crosses_inflectionPoint`,
  `twoPerson_crosses_inflectionPoint_explicit`, `twoPerson_acts_at_least_once`,
  `twoPersonPoincareExt`, `twoPersonPoincareSub`, `contractingWith_twoPersonPoincareSub`,
  `tendsto_iterate_twoPersonPoincareExt_one`, `twoPerson_acts_at_least_once_banach`): **Lemma 2**,
  **Theorem 2** (`thm:actsAgain`), and the continuous contraction extension $\tilde{f} : [-1, 1]
  \to [-1, 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2601_11804

open Set Filter Topology
open scoped NNReal

/-! ### Section 3.4 & Appendix B: Poincaré Map $f(x)$ and Inflection Point $x_*(M)$ -/

/-- Inflection point $x_*(M) = -\frac{1 - \sqrt{1 - (\tanh M)^2}}{\tanh M}$ as a function of the
scalar period invariant $M$ (Section 3.4 & Appendix B). -/
noncomputable def inflectionPointOfInvariant (M : ℝ) : ℝ :=
  -(1 - Real.sqrt (1 - Real.tanh M ^ 2)) / Real.tanh M

/-- **Appendix B**: for $M > 0$, $x_*(M) \in (-1, 0)$, and $M \mapsto x_*(M)$ is strictly antitone
on $(0, \infty)$ with two-sided limit $\lim_{M \to 0} x_*(M) = 0$ and $\lim_{M \to \infty}
x_*(M) = -1$. -/
theorem inflectionPointOfInvariant_mem_Ioo {M : ℝ} (hM : 0 < M) :
    inflectionPointOfInvariant M ∈ Ioo (-1 : ℝ) 0 := by
  have hm_pos : 0 < Real.tanh M := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono hM
  have hm_lt_one : Real.tanh M < 1 := Real.tanh_lt_one M
  have hsq_pos : 0 < 1 - Real.tanh M ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - Real.tanh M ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hsqrt_lt_one : Real.sqrt (1 - Real.tanh M ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    nlinarith
  refine ⟨?_, ?_⟩
  · unfold inflectionPointOfInvariant
    rw [lt_div_iff₀ hm_pos]
    have h1 : 1 - Real.tanh M < Real.sqrt (1 - Real.tanh M ^ 2) := by
      have hnonneg : 0 ≤ 1 - Real.tanh M := by linarith
      rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  · unfold inflectionPointOfInvariant
    exact div_neg_of_neg_of_pos (by linarith) hm_pos

lemma inflectionPointOfInvariant_eq_neg_div {M : ℝ} (hM : M ≠ 0) :
    inflectionPointOfInvariant M =
      -Real.tanh M / (1 + Real.sqrt (1 - Real.tanh M ^ 2)) := by
  have hm_ne : Real.tanh M ≠ 0 := by
    intro h0
    apply hM
    exact Real.tanh_strictMono.injective (h0.trans Real.tanh_zero.symm)
  have hsq_nonneg : 0 ≤ 1 - Real.tanh M ^ 2 := by
    have := Real.neg_one_lt_tanh M
    have := Real.tanh_lt_one M
    nlinarith
  have hden_pos : 0 < 1 + Real.sqrt (1 - Real.tanh M ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - Real.tanh M ^ 2)]
  unfold inflectionPointOfInvariant
  rw [div_eq_div_iff hm_ne (ne_of_gt hden_pos)]
  have hsq := Real.sq_sqrt hsq_nonneg
  linear_combination hsq

theorem inflectionPointOfInvariant_strictAntiOn :
    StrictAntiOn inflectionPointOfInvariant (Ioi (0 : ℝ)) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  rw [inflectionPointOfInvariant_eq_neg_div (ne_of_gt hM₁),
    inflectionPointOfInvariant_eq_neg_div (ne_of_gt hM₂)]
  have hm₁_pos : 0 < Real.tanh M₁ := by
    rw [← Real.tanh_zero]; exact Real.tanh_strictMono hM₁
  have hm₁_lt_m₂ : Real.tanh M₁ < Real.tanh M₂ := Real.tanh_strictMono hlt
  have hm₂_lt_one : Real.tanh M₂ < 1 := Real.tanh_lt_one M₂
  have hs₁_nonneg : 0 ≤ 1 - Real.tanh M₁ ^ 2 := by nlinarith
  have hs₂_nonneg : 0 ≤ 1 - Real.tanh M₂ ^ 2 := by nlinarith
  have hs_lt : Real.sqrt (1 - Real.tanh M₂ ^ 2) < Real.sqrt (1 - Real.tanh M₁ ^ 2) :=
    Real.sqrt_lt_sqrt hs₂_nonneg (by nlinarith)
  have hd₁ : 0 < 1 + Real.sqrt (1 - Real.tanh M₁ ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - Real.tanh M₁ ^ 2)]
  have hd₂ : 0 < 1 + Real.sqrt (1 - Real.tanh M₂ ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - Real.tanh M₂ ^ 2)]
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith

/-- **Appendix B**: two-sided limit $\lim_{M \to 0} x_*(M) = 0$. -/
theorem inflectionPointOfInvariant_tendsto_zero_nhdsNE :
    Tendsto inflectionPointOfInvariant (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Continuous (fun M ↦ -Real.tanh M / (1 + Real.sqrt (1 - Real.tanh M ^ 2))) := by
    refine Real.continuous_tanh.neg.div ?_ (fun M ↦ ?_)
    · exact continuous_const.add ((continuous_const.sub (Real.continuous_tanh.pow 2)).sqrt)
    · linarith [Real.sqrt_nonneg (1 - Real.tanh M ^ 2)]
  have hev : Tendsto (fun M ↦ -Real.tanh M / (1 + Real.sqrt (1 - Real.tanh M ^ 2)))
      (𝓝[≠] 0)
      (𝓝 (-Real.tanh 0 / (1 + Real.sqrt (1 - Real.tanh 0 ^ 2)))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun M ↦ -Real.tanh M / (1 + Real.sqrt (1 - Real.tanh M ^ 2)))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa [Real.tanh_zero] using hev
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M hM
  exact (inflectionPointOfInvariant_eq_neg_div hM).symm

theorem inflectionPointOfInvariant_tendsto_zero :
    Tendsto inflectionPointOfInvariant (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  inflectionPointOfInvariant_tendsto_zero_nhdsNE.mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- **Appendix B**: exact derivative formula for $x_*(M)$ at every $M \ne 0$. -/
theorem hasDerivAt_inflectionPointOfInvariant {M : ℝ} (hM : M ≠ 0) :
    HasDerivAt inflectionPointOfInvariant
      (-(Real.sech M ^ 2 * (1 - Real.sqrt (1 - Real.tanh M ^ 2))) /
        (Real.tanh M ^ 2 * Real.sqrt (1 - Real.tanh M ^ 2))) M := by
  have hfun : inflectionPointOfInvariant = fun x ↦ -(1 - Real.sech x) / Real.tanh x := by
    ext x
    simp only [inflectionPointOfInvariant, Real.sqrt_one_sub_tanh_sq, Real.sech_def]
  have hm_ne : Real.tanh M ≠ 0 := fun h0 ↦
    hM (Real.tanh_strictMono.injective (h0.trans Real.tanh_zero.symm))
  have hs_ne : Real.sech M ≠ 0 := Real.sech_ne_zero M
  have hnum : HasDerivAt (fun x ↦ -(1 - Real.sech x)) (-Real.sech M * Real.tanh M) M := by
    convert ((Real.hasDerivAt_sech M).const_sub (1 : ℝ)).neg using 1
    ring
  have hquot := hnum.div (Real.hasDerivAt_tanh_sech_sq M) hm_ne
  rw [hfun]
  refine hquot.congr_deriv ?_
  have hsqrt_eq : Real.sqrt (1 - Real.tanh M ^ 2) = Real.sech M :=
    (Real.sqrt_one_sub_tanh_sq M).trans (Real.sech_def M).symm
  have hpyth : Real.tanh M ^ 2 = 1 - Real.sech M ^ 2 := by
    linarith [Real.tanh_sq_add_sech_sq M]
  rw [hsqrt_eq]
  field_simp [hm_ne, hs_ne]
  rw [hpyth]
  ring

/-- **Appendix B**: $x_*(M)$ is differentiable everywhere except $M = 0$. -/
theorem differentiableAt_inflectionPointOfInvariant {M : ℝ} (hM : M ≠ 0) :
    DifferentiableAt ℝ inflectionPointOfInvariant M :=
  (hasDerivAt_inflectionPointOfInvariant hM).differentiableAt

/-- **Appendix B**: $x_*'(M) < 0$ for every $M > 0$. -/
theorem deriv_inflectionPointOfInvariant_neg {M : ℝ} (hM : 0 < M) :
    deriv inflectionPointOfInvariant M < 0 := by
  rw [(hasDerivAt_inflectionPointOfInvariant (ne_of_gt hM)).deriv]
  have hm_pos : 0 < Real.tanh M := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono hM
  have hm_lt_one : Real.tanh M < 1 := Real.tanh_lt_one M
  have hsq_pos : 0 < 1 - Real.tanh M ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - Real.tanh M ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hsqrt_lt_one : Real.sqrt (1 - Real.tanh M ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    nlinarith
  have hsech_sq_pos : 0 < Real.sech M ^ 2 := sq_pos_of_ne_zero (Real.sech_ne_zero M)
  have hnum_neg : -(Real.sech M ^ 2 * (1 - Real.sqrt (1 - Real.tanh M ^ 2))) < 0 := by
    nlinarith
  have hden_pos : 0 < Real.tanh M ^ 2 * Real.sqrt (1 - Real.tanh M ^ 2) := by positivity
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

theorem inflectionPointOfInvariant_tendsto_neg_one :
    Tendsto inflectionPointOfInvariant atTop (nhds (-1)) := by
  have hlim : Tendsto (fun M ↦ -Real.tanh M / (1 + Real.sqrt (1 - Real.tanh M ^ 2)))
      atTop (nhds (-1)) := by
    have h1 : Tendsto (fun M ↦ -Real.tanh M) atTop (nhds (-1)) :=
      Real.tendsto_tanh_atTop.neg
    have h2 : Tendsto (fun M ↦ 1 + Real.sqrt (1 - Real.tanh M ^ 2)) atTop (nhds 1) := by
      have hs : Tendsto (fun M ↦ Real.sqrt (1 - Real.tanh M ^ 2)) atTop (nhds 0) := by
        have hsub : Tendsto (fun M ↦ 1 - Real.tanh M ^ 2) atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_tanh_atTop.pow 2)
        simpa using hsub.sqrt
      simpa using tendsto_const_nhds.add hs
    have hdiv := h1.div h2 one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  exact (inflectionPointOfInvariant_eq_neg_div (ne_of_gt hM)).symm

namespace TPBParams

/-- Poincaré period map $f(x) = \tanh(M + \mathrm{artanh}(x))$ advancing individual 2's
intention across one period $T$ of individual 1 (Section 3.4). -/
noncomputable def twoPersonPoincareMap (p : TPBParams 2) (x : ℝ) : ℝ :=
  Real.tanh (p.twoPersonInvariant + Real.artanh x)

/-- Inflection point $x_* = x_*(M)$ of the two-person Poincaré map (Section 3.4). -/
noncomputable def twoPersonInflectionPoint (p : TPBParams 2) : ℝ :=
  inflectionPointOfInvariant p.twoPersonInvariant

lemma twoPersonStepFun_period_eq_poincareMap (p : TPBParams 2) (x : ℝ) :
    p.twoPersonStepFun p.twoPersonPeriod x = p.twoPersonPoincareMap x := by
  simp only [twoPersonStepFun_def, twoPersonPoincareMap, twoPersonPhase_def,
    twoPersonInvariant_def, twoPersonD_def]
  ring_nf

private lemma tanh_add_eq_div (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) :=
  Real.tanh_add a b

/-- Rational form $f(x) = \frac{\tanh M + x}{1 + x \tanh M}$ on $x \in (-1, 1)$ (Section 3.4). -/
theorem twoPersonPoincareMap_eq_div (p : TPBParams 2) {x : ℝ}
    (hx_gt : -1 < x) (hx_lt : x < 1) :
    p.twoPersonPoincareMap x =
      (Real.tanh p.twoPersonInvariant + x) / (1 + x * Real.tanh p.twoPersonInvariant) := by
  unfold twoPersonPoincareMap
  rw [tanh_add_eq_div, Real.tanh_artanh (mem_Ioo.mpr ⟨hx_gt, hx_lt⟩)]
  ring

theorem twoPersonPoincareMap_strictMonoOn (p : TPBParams 2) :
    StrictMonoOn p.twoPersonPoincareMap (Ioo (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold twoPersonPoincareMap
  exact Real.tanh_strictMono
    (add_lt_add_of_le_of_lt le_rfl (Real.artanh_lt_artanh hx.1 hy.2 hxy))

theorem twoPersonPoincareMap_gt_self (p : TPBParams 2) (hM : 0 < p.twoPersonInvariant)
    {x : ℝ} (hx_gt : -1 < x) (hx_lt : x < 1) :
    x < p.twoPersonPoincareMap x := by
  rw [← p.twoPersonStepFun_period_eq_poincareMap]
  exact (p.twoPerson_invariant_trichotomy hx_gt hx_lt).1.mpr hM

theorem twoPersonPoincareMap_lt_one (p : TPBParams 2) (x : ℝ) :
    p.twoPersonPoincareMap x < 1 :=
  Real.tanh_lt_one _

theorem twoPersonPoincareMap_gt_neg_one (p : TPBParams 2) (x : ℝ) :
    -1 < p.twoPersonPoincareMap x :=
  Real.neg_one_lt_tanh _

theorem hasDerivAt_twoPersonPoincareMap (p : TPBParams 2) {x : ℝ}
    (hx_gt : -1 < x) (hx_lt : x < 1) :
    HasDerivAt p.twoPersonPoincareMap
      ((1 - Real.tanh p.twoPersonInvariant ^ 2) /
        (1 + x * Real.tanh p.twoPersonInvariant) ^ 2) x := by
  set m := Real.tanh p.twoPersonInvariant
  have hm_gt : -1 < m := Real.neg_one_lt_tanh _
  have hm_lt : m < 1 := Real.tanh_lt_one _
  have hden_pos : 0 < 1 + x * m := by nlinarith
  have hnum : HasDerivAt (fun y ↦ m + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add m
  have hden : HasDerivAt (fun y ↦ 1 + y * m) m x := by
    simpa using ((hasDerivAt_id x).mul_const m).const_add (1 : ℝ)
  have hdiv := hnum.div hden (ne_of_gt hden_pos)
  have hev : (fun y ↦ (m + y) / (1 + y * m)) =ᶠ[nhds x] p.twoPersonPoincareMap := by
    filter_upwards [Ioo_mem_nhds hx_gt hx_lt] with y hy
    exact (p.twoPersonPoincareMap_eq_div hy.1 hy.2).symm
  refine (hdiv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [ne_of_gt hden_pos]
  ring

/-- **Theorem 1** (Section 3.4): when $M > 0$, the inflection point $x_*$ lies in $(-1, 0)$,
$f'(x) > 1$ on $(-1, x_*)$, $f'(x) < 1$ on $(x_*, 1)$, and $f'(x_*) = 1$. -/
theorem twoPerson_poincareMap_deriv_trichotomy (p : TPBParams 2)
    (hM : 0 < p.twoPersonInvariant) :
    p.twoPersonInflectionPoint ∈ Ioo (-1 : ℝ) 0 ∧
    (∀ x ∈ Ioo (-1 : ℝ) p.twoPersonInflectionPoint, 1 < deriv p.twoPersonPoincareMap x) ∧
    (∀ x ∈ Ioo p.twoPersonInflectionPoint 1, deriv p.twoPersonPoincareMap x < 1) ∧
    deriv p.twoPersonPoincareMap p.twoPersonInflectionPoint = 1 := by
  have hxstar : p.twoPersonInflectionPoint ∈ Ioo (-1 : ℝ) 0 :=
    inflectionPointOfInvariant_mem_Ioo hM
  refine ⟨hxstar, ?_, ?_, ?_⟩
  · intro x hx
    have hx_lt_one : x < 1 := by linarith [hx.2, hxstar.2]
    rw [(p.hasDerivAt_twoPersonPoincareMap hx.1 hx_lt_one).deriv]
    set m := Real.tanh p.twoPersonInvariant
    have hm_pos : 0 < m := by
      rw [← Real.tanh_zero]; exact Real.tanh_strictMono hM
    have hm_lt_one : m < 1 := Real.tanh_lt_one _
    have hden_pos : 0 < 1 + x * m := by nlinarith [hx.1]
    rw [one_lt_div (sq_pos_of_pos hden_pos)]
    have hxs_eq : 1 + p.twoPersonInflectionPoint * m = Real.sqrt (1 - m ^ 2) := by
      unfold twoPersonInflectionPoint inflectionPointOfInvariant
      change 1 + -(1 - Real.sqrt (1 - m ^ 2)) / m * m = Real.sqrt (1 - m ^ 2)
      rw [div_mul_cancel₀ _ (ne_of_gt hm_pos)]
      ring
    have hden_lt : 1 + x * m < Real.sqrt (1 - m ^ 2) := by
      rw [← hxs_eq]; nlinarith [hx.2]
    have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - m ^ 2)
    nlinarith [sq_nonneg (1 + x * m)]
  · intro x hx
    have hx_gt_neg_one : -1 < x := by linarith [hxstar.1, hx.1]
    rw [(p.hasDerivAt_twoPersonPoincareMap hx_gt_neg_one hx.2).deriv]
    set m := Real.tanh p.twoPersonInvariant
    have hm_pos : 0 < m := by
      rw [← Real.tanh_zero]; exact Real.tanh_strictMono hM
    have hm_lt_one : m < 1 := Real.tanh_lt_one _
    have hden_pos : 0 < 1 + x * m := by nlinarith
    rw [div_lt_one (sq_pos_of_pos hden_pos)]
    have hxs_eq : 1 + p.twoPersonInflectionPoint * m = Real.sqrt (1 - m ^ 2) := by
      unfold twoPersonInflectionPoint inflectionPointOfInvariant
      change 1 + -(1 - Real.sqrt (1 - m ^ 2)) / m * m = Real.sqrt (1 - m ^ 2)
      rw [div_mul_cancel₀ _ (ne_of_gt hm_pos)]
      ring
    have hden_gt : Real.sqrt (1 - m ^ 2) < 1 + x * m := by
      rw [← hxs_eq]; nlinarith [hx.1]
    have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - m ^ 2)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - m ^ 2) := Real.sqrt_nonneg _
    nlinarith
  · rw [(p.hasDerivAt_twoPersonPoincareMap hxstar.1 (by linarith [hxstar.2])).deriv]
    set m := Real.tanh p.twoPersonInvariant
    have hm_pos : 0 < m := by
      rw [← Real.tanh_zero]; exact Real.tanh_strictMono hM
    have hm_lt_one : m < 1 := Real.tanh_lt_one _
    have hxs_eq : 1 + p.twoPersonInflectionPoint * m = Real.sqrt (1 - m ^ 2) := by
      unfold twoPersonInflectionPoint inflectionPointOfInvariant
      change 1 + -(1 - Real.sqrt (1 - m ^ 2)) / m * m = Real.sqrt (1 - m ^ 2)
      rw [div_mul_cancel₀ _ (ne_of_gt hm_pos)]
      ring
    rw [hxs_eq, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - m ^ 2)]
    exact div_self (by nlinarith)

/-! ### Lemma 2, Theorem 2 (`thm:actsAgain`) & Appendix C -/

private lemma poincareMap_iterate_sub_inflection_bound (p : TPBParams 2)
    (hM : 0 < p.twoPersonInvariant) {x₁ : ℝ} (hx₁_gt : -1 < x₁) (hx₁_lt : x₁ < 1) :
    ∀ k : ℕ, x₁ + (k : ℝ) * (p.twoPersonPoincareMap x₁ - x₁) ≤
        p.twoPersonPoincareMap^[k] x₁ ∨
      p.twoPersonInflectionPoint < p.twoPersonPoincareMap^[k] x₁ := by
  intro k
  induction k with
  | zero => exact Or.inl (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set yk := p.twoPersonPoincareMap^[k] x₁
    have hyk_gt : -1 < yk := by
      dsimp only [yk]
      rcases k with _ | k
      · exact hx₁_gt
      · rw [Function.iterate_succ_apply']; exact p.twoPersonPoincareMap_gt_neg_one _
    have hyk_lt : yk < 1 := by
      dsimp only [yk]
      rcases k with _ | k
      · exact hx₁_lt
      · rw [Function.iterate_succ_apply']; exact p.twoPersonPoincareMap_lt_one _
    have hstep_gt : 0 < p.twoPersonPoincareMap yk - yk :=
      sub_pos.mpr (p.twoPersonPoincareMap_gt_self hM hyk_gt hyk_lt)
    rcases ih with hle | hxs
    · by_cases hxs : p.twoPersonInflectionPoint < yk
      · exact Or.inr (by linarith)
      · push Not at hxs
        left
        have hlin : x₁ + ((k + 1 : ℕ) : ℝ) * (p.twoPersonPoincareMap x₁ - x₁) =
            (x₁ + (k : ℝ) * (p.twoPersonPoincareMap x₁ - x₁)) +
              (p.twoPersonPoincareMap x₁ - x₁) := by
          push_cast; ring
        have hg_mono : MonotoneOn (fun z ↦ p.twoPersonPoincareMap z - z)
            (Icc x₁ p.twoPersonInflectionPoint) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg
            (f' := fun z ↦ (1 - Real.tanh p.twoPersonInvariant ^ 2) /
              (1 + z * Real.tanh p.twoPersonInvariant) ^ 2 - 1)
            (convex_Icc _ _) ?_ ?_ ?_
          · intro z hz
            have hz_gt : -1 < z := by linarith [hx₁_gt, hz.1]
            have hz_lt : z < 1 := by
              unfold twoPersonInflectionPoint at hz
              linarith [hz.2, (inflectionPointOfInvariant_mem_Ioo hM).2]
            exact ((p.hasDerivAt_twoPersonPoincareMap hz_gt hz_lt).sub
              (hasDerivAt_id z)).continuousAt.continuousWithinAt
          · intro z hz
            have hzi := interior_subset hz
            have hz_gt : -1 < z := by linarith [hx₁_gt, hzi.1]
            have hz_lt : z < 1 := by
              unfold twoPersonInflectionPoint at hzi
              linarith [hzi.2, (inflectionPointOfInvariant_mem_Ioo hM).2]
            exact ((p.hasDerivAt_twoPersonPoincareMap hz_gt hz_lt).sub
              (hasDerivAt_id z)).hasDerivWithinAt
          · intro z hz
            have hzi := (interior_Icc (a := x₁) (b := p.twoPersonInflectionPoint)) ▸ hz
            have hz_gt : -1 < z := by linarith [hx₁_gt, hzi.1]
            have hz_lt : z < 1 := by
              unfold twoPersonInflectionPoint at hzi
              linarith [hzi.2, (inflectionPointOfInvariant_mem_Ioo hM).2]
            have hd1 := (p.twoPerson_poincareMap_deriv_trichotomy hM).2.1 z ⟨hz_gt, hzi.2⟩
            rw [(p.hasDerivAt_twoPersonPoincareMap hz_gt hz_lt).deriv] at hd1
            linarith
        have hgap_pos : 0 < p.twoPersonPoincareMap x₁ - x₁ :=
          sub_pos.mpr (p.twoPersonPoincareMap_gt_self hM hx₁_gt hx₁_lt)
        have hx₁_le_yk : x₁ ≤ yk := by nlinarith [hgap_pos]
        have hg_le := hg_mono (left_mem_Icc.mpr (le_trans hx₁_le_yk hxs))
          ⟨hx₁_le_yk, hxs⟩ hx₁_le_yk
        linarith [hle, hg_le, hlin]
    · exact Or.inr (by linarith)

private lemma eventStep_x1_iterate_eq_poincareMap (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ) {N : ℕ} (hno : ∀ j < N, ¬p.ActsAtStep s₀ 1 j) :
    ∀ k : ℕ, k + 1 ≤ N →
      (p.eventStep s₀ (k + 1)).2.x 1 =
        p.twoPersonPoincareMap^[k] ((p.eventStep s₀ 1).2.x 1) := by
  intro k hkN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih (by omega)]
    have hper1 := p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄
      (by omega : 1 ≤ k + 1) (fun m hm ↦ hno m (by omega))
    have hper2 := p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄
      (by omega : 1 ≤ k + 2) (fun m hm ↦ hno m (by omega))
    have hstep1 := p.twoPerson_explicitSolution hr (p.eventStep s₀ (k + 1)).2
      hper1.2.2.1 p.twoPersonPeriod
    rw [p.twoPersonStepFun_period_eq_poincareMap] at hstep1
    have hδ : p.nextStepDelta (p.eventStep s₀ (k + 1)).2 = p.twoPersonPeriod := by
      have ht1 := hper1.1
      have ht2 := hper2.1
      rw [p.eventStep_succ] at ht2
      push_cast at ht1 ht2
      linarith
    have hnot_k1 := hno (k + 1) hkN
    rw [ActsAtStep_iff] at hnot_k1
    rw [p.eventStep_succ]
    dsimp only
    rw [resetState_x, freeFlowState_x]
    split_ifs
    rw [hδ, hstep1]

/-- **Lemma 2** (Section 3.4): under $(h_1)$–$(h_4)$, $r > 0, \sigma_C > 0, \mu_C > 0$, and
$M > 0$, either individual 2 acts at some step or within
$m = \max(1, \lceil \frac{|x_* - x_2(T)|}{f(x_2(T)) - x_2(T)} \rceil + 1)$ periods of
individual 1, $x_2(mT) > x_*$. -/
theorem twoPerson_crosses_inflectionPoint (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hM : 0 < p.twoPersonInvariant) :
    (∃ k : ℕ, p.ActsAtStep s₀ 1 k) ∨
      ∃ m : ℕ, 1 ≤ m ∧ (∀ j ≤ m, ¬p.ActsAtStep s₀ 1 j) ∧
        p.twoPersonInflectionPoint < (p.eventStep s₀ m).2.x 1 := by
  by_cases hact : ∃ k : ℕ, p.ActsAtStep s₀ 1 k
  · exact Or.inl hact
  · right
    push Not at hact
    set x₁ := (p.eventStep s₀ 1).2.x 1
    have hx₁_gt : -1 < x₁ := (p.eventStep s₀ 1).2.hx_gt 1
    have hx₁_le : x₁ ≤ s₀.x 1 :=
      (p.twoPerson_first_period_step s₀ hσC hμC h₁ h₂ h₃ h₄).2.2.2.2.2.2.2.2
    have hx₁_lt : x₁ < 1 := lt_trans (lt_of_le_of_lt hx₁_le h₄) p.hτ_lt_one
    have hgap_pos : 0 < p.twoPersonPoincareMap x₁ - x₁ :=
      sub_pos.mpr (p.twoPersonPoincareMap_gt_self hM hx₁_gt hx₁_lt)
    obtain ⟨k, hk⟩ := exists_nat_gt ((p.twoPersonInflectionPoint - x₁) /
      (p.twoPersonPoincareMap x₁ - x₁))
    refine ⟨k + 1, by omega, fun j _ ↦ hact j, ?_⟩
    rw [p.eventStep_x1_iterate_eq_poincareMap s₀ hr hσC hμC h₁ h₃ h₄
      (fun j _ ↦ hact j) k le_rfl]
    rw [div_lt_iff₀ hgap_pos] at hk
    rcases p.poincareMap_iterate_sub_inflection_bound hM hx₁_gt hx₁_lt k with hle | hgt
    · linarith
    · exact hgt

/-- **Lemma 2 (explicit ceiling and IVT crossing form, Section 3.4)**: under $(h_1)$–$(h_4)$,
$r > 0, \sigma_C > 0, \mu_C > 0$, and $M > 0$, either there exists $m \ge 1$ with
$m \le \lceil |x_* - x_2(T)| / (f(x_2(T)) - x_2(T)) \rceil + 2$ before any action of individual 2
such that $x_2(mT) > x_*$, or individual 2 acts for the first time during some period
$[mT, (m+1)T]$ ($m \ge 1$) and crosses $x_*$ at some $t_1 \in [mT, (m+1)T]$. -/
theorem twoPerson_crosses_inflectionPoint_explicit (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hM : 0 < p.twoPersonInvariant) :
    (∃ m : ℕ, 1 ≤ m ∧ (∀ j < m, ¬p.ActsAtStep s₀ 1 j) ∧
      m ≤ Nat.ceil (|p.twoPersonInflectionPoint - (p.eventStep s₀ 1).2.x 1| /
        (p.twoPersonPoincareMap ((p.eventStep s₀ 1).2.x 1) -
          (p.eventStep s₀ 1).2.x 1)) + 2 ∧
      p.twoPersonInflectionPoint < (p.eventStep s₀ m).2.x 1) ∨
    (∃ m : ℕ, 1 ≤ m ∧ p.ActsAtStep s₀ 1 m ∧ (∀ j < m, ¬p.ActsAtStep s₀ 1 j) ∧
      ∃ t₁ ∈ Icc ((m : ℝ) * p.twoPersonPeriod) ((m + 1 : ℕ) * p.twoPersonPeriod),
        (p.hybridTrajectory s₀ t₁).x 1 = p.twoPersonInflectionPoint) := by
  classical
  set x₁ := (p.eventStep s₀ 1).2.x 1
  set k₀ : ℕ := Nat.ceil (|p.twoPersonInflectionPoint - x₁| /
    (p.twoPersonPoincareMap x₁ - x₁)) + 1
  by_cases hno_k₀ : ∀ j < k₀ + 1, ¬p.ActsAtStep s₀ 1 j
  · left
    have hx₁_gt : -1 < x₁ := (p.eventStep s₀ 1).2.hx_gt 1
    have hx₁_lt : x₁ < 1 := (p.eventStep s₀ 1).2.hx_lt 1
    have hgap_pos : 0 < p.twoPersonPoincareMap x₁ - x₁ :=
      sub_pos.mpr (p.twoPersonPoincareMap_gt_self hM hx₁_gt hx₁_lt)
    have hlt_k₀ : (p.twoPersonInflectionPoint - x₁) /
        (p.twoPersonPoincareMap x₁ - x₁) < (k₀ : ℝ) := by
      have h1 : (p.twoPersonInflectionPoint - x₁) / (p.twoPersonPoincareMap x₁ - x₁) ≤
          |p.twoPersonInflectionPoint - x₁| / (p.twoPersonPoincareMap x₁ - x₁) :=
        div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hgap_pos)
      have h2 := Nat.le_ceil (|p.twoPersonInflectionPoint - x₁| /
        (p.twoPersonPoincareMap x₁ - x₁))
      have hk₀_cast : (k₀ : ℝ) = (Nat.ceil (|p.twoPersonInflectionPoint - x₁| /
          (p.twoPersonPoincareMap x₁ - x₁)) : ℝ) + 1 := by
        simp [k₀]
      linarith
    rw [div_lt_iff₀ hgap_pos] at hlt_k₀
    refine ⟨k₀ + 1, by omega, hno_k₀, le_rfl, ?_⟩
    rw [p.eventStep_x1_iterate_eq_poincareMap s₀ hr hσC hμC h₁ h₃ h₄ hno_k₀ k₀ le_rfl]
    rcases p.poincareMap_iterate_sub_inflection_bound hM hx₁_gt hx₁_lt k₀ with hle | hgt
    · linarith
    · exact hgt
  · push Not at hno_k₀
    let m₀ := Nat.find hno_k₀
    have hm₀_spec := Nat.find_spec hno_k₀
    have hm₀_lt : m₀ < k₀ + 1 := hm₀_spec.1
    have hm₀_act : p.ActsAtStep s₀ 1 m₀ := hm₀_spec.2
    have hno_before : ∀ j < m₀, ¬p.ActsAtStep s₀ 1 j := by
      intro j hj hact
      exact Nat.find_min hno_k₀ hj ⟨lt_trans hj hm₀_lt, hact⟩
    have hno0 : ¬p.ActsAtStep s₀ 1 0 :=
      (p.twoPerson_first_period_step s₀ hσC hμC h₁ h₂ h₃ h₄).2.2.1
    have hm₀_ge_one : 1 ≤ m₀ := by
      by_contra hlt
      have hm₀0 : m₀ = 0 := by omega
      exact hno0 (hm₀0 ▸ hm₀_act)
    by_cases hxstar_lt : p.twoPersonInflectionPoint < (p.eventStep s₀ m₀).2.x 1
    · exact Or.inl ⟨m₀, hm₀_ge_one, hno_before, by omega, hxstar_lt⟩
    · right
      push Not at hxstar_lt
      refine ⟨m₀, hm₀_ge_one, hm₀_act, hno_before, ?_⟩
      obtain ⟨ht_m₀, hx0_m₀, _, hy1_m₀⟩ :=
        p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄ hm₀_ge_one hno_before
      set sm := (p.eventStep s₀ m₀).2
      set δ := p.nextStepDelta sm
      have hδ_pos : 0 < δ := p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ m₀)
      have hA0 : 0 < p.autonomousRate 0 := (p.autonomousRate_pos_iff_of_pos 0 hσC hμC).mpr h₁
      have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
      have hγ0 : p.perceivedControl sm.y 0 = 0 := by rw [perceivedControl_two_zero, hy1_m₀]
      have hx0_T : p.freeFlowX sm p.twoPersonPeriod 0 = p.τ := by
        rw [p.freeFlowX_of_perceivedControl_zero sm 0 hγ0, hx0_m₀, Real.artanh_zero, add_zero,
          twoPersonPeriod_def, autonomousPeriod_def, Real.artanh_zero, sub_zero,
          mul_div_cancel₀ _ (ne_of_gt hA0)]
        exact Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩)
      have hδ_le_T : δ ≤ p.twoPersonPeriod := by
        have hspec := p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ m₀)
        by_contra hgt
        push Not at hgt
        exact not_lt_of_ge (le_of_eq hx0_T.symm) (hspec.1 _ (le_of_lt hT_pos) hgt 0)
      set a := (m₀ : ℝ) * p.twoPersonPeriod
      set b := a + δ
      have hab : a ≤ b := by linarith
      set φ : ℝ → ℝ := fun t ↦ p.freeFlowX sm (t - a) 1
      have hφ_cont : ContinuousOn φ (Icc a b) :=
        ((p.contDiff_freeFlowX sm 1).continuous.comp
          (continuous_id.sub continuous_const)).continuousOn
      have hφ_a : φ a ≤ p.twoPersonInflectionPoint := by
        simpa [φ] using hxstar_lt
      have hφ_b : p.twoPersonInflectionPoint < φ b := by
        have hxstar_neg : p.twoPersonInflectionPoint < 0 :=
          (inflectionPointOfInvariant_mem_Ioo hM).2
        rw [ActsAtStep_iff] at hm₀_act
        have hτ_le : p.τ ≤ φ b := by
          simpa [φ, a, b, sm, δ] using hm₀_act
        linarith [p.hτ_pos]
      obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
        intermediate_value_Icc hab hφ_cont ⟨hφ_a, le_of_lt hφ_b⟩
      have ht₁_lt_b : t₁ < b := by
        rcases lt_or_eq_of_le ht₁_mem.2 with hlt | rfl
        · exact hlt
        · linarith
      have ht₁_nonneg : 0 ≤ t₁ := by
        have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hT_pos)
        linarith [ht₁_mem.1]
      have ht₁_ge_step : (p.eventStep s₀ m₀).1 ≤ t₁ := by
        rw [ht_m₀]; exact ht₁_mem.1
      have ht₁_lt_step : t₁ < (p.eventStep s₀ (m₀ + 1)).1 := by
        rw [p.eventStep_succ, ht_m₀]; exact ht₁_lt_b
      refine ⟨t₁, ⟨ht₁_mem.1, ?_⟩, ?_⟩
      · have hcast : ((m₀ + 1 : ℕ) : ℝ) * p.twoPersonPeriod = a + p.twoPersonPeriod := by
          simp only [a, Nat.cast_add, Nat.cast_one]; ring
        linarith
      · rw [p.hybridTrajectory_on_interval s₀ ht₁_nonneg ht₁_ge_step ht₁_lt_step, freeFlowState_x,
          ht_m₀]
        exact ht₁_eq

/-- **Theorem 2** (`thm:actsAgain`): under $(h_1)$–$(h_4)$, $r > 0, \sigma_C > 0, \mu_C > 0$,
and $M > 0$, individual 2 acts at least once. -/
theorem twoPerson_acts_at_least_once (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hM : 0 < p.twoPersonInvariant) :
    ∃ k : ℕ, p.ActsAtStep s₀ 1 k := by
  by_contra hno
  push Not at hno
  have hper : ∀ k : ℕ, 1 ≤ k →
      (p.eventStep s₀ k).1 = (k : ℝ) * p.twoPersonPeriod ∧
      (p.eventStep s₀ k).2.x 0 = 0 ∧
      (p.eventStep s₀ k).2.y 0 = 1 ∧
      (p.eventStep s₀ k).2.y 1 = 0 :=
    fun k hk ↦ p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄ hk
      (fun m _ ↦ hno m)
  have hx_lt_τ : ∀ k : ℕ, (p.eventStep s₀ (k + 1)).2.x 1 < p.τ :=
    fun k ↦ p.eventStep_state_lt_τ s₀ (k + 1) 1
  obtain ⟨m, hm1, _, hxm⟩ :=
    (p.twoPerson_crosses_inflectionPoint s₀ hr hσC hμC h₁ h₂ h₃ h₄ hM).resolve_left
      (by push Not; exact hno)
  set xm := (p.eventStep s₀ m).2.x 1
  have hxm_lt_τ : xm < p.τ := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    exact hx_lt_τ m'
  have hτ_gt_neg_one : -1 < p.τ := by linarith [p.hτ_pos]
  have hfτ_gap : 0 < p.twoPersonPoincareMap p.τ - p.τ :=
    sub_pos.mpr (p.twoPersonPoincareMap_gt_self hM hτ_gt_neg_one p.hτ_lt_one)
  have hx_shift : ∀ n : ℕ,
      (p.eventStep s₀ (m + n)).2.x 1 = p.twoPersonPoincareMap^[n] xm := by
    intro n
    induction n with
    | zero => simp [xm]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, ← Nat.add_assoc]
      have hy0 : (p.eventStep s₀ (m + n)).2.y 0 = 1 :=
        (hper (m + n) (by omega)).2.2.1
      have hstep1 := p.twoPerson_explicitSolution hr (p.eventStep s₀ (m + n)).2 hy0
        p.twoPersonPeriod
      rw [p.twoPersonStepFun_period_eq_poincareMap] at hstep1
      have hδ : p.nextStepDelta (p.eventStep s₀ (m + n)).2 = p.twoPersonPeriod := by
        have ht1 := (hper (m + n) (by omega)).1
        have ht2 := (hper (m + n + 1) (by omega)).1
        rw [p.eventStep_succ] at ht2
        push_cast at ht1 ht2
        linarith
      have hnot_mn := hno (m + n)
      rw [ActsAtStep_iff] at hnot_mn
      rw [p.eventStep_succ]
      dsimp only
      rw [resetState_x, freeFlowState_x]
      split_ifs
      rw [hδ, hstep1]
  have hg_anti : AntitoneOn (fun z ↦ p.twoPersonPoincareMap z - z)
      (Icc p.twoPersonInflectionPoint p.τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun z ↦ (1 - Real.tanh p.twoPersonInvariant ^ 2) /
        (1 + z * Real.tanh p.twoPersonInvariant) ^ 2 - 1)
      (convex_Icc p.twoPersonInflectionPoint p.τ) ?_ ?_ ?_
    · intro z hz
      have hz_gt : -1 < z := by
        unfold twoPersonInflectionPoint at hz
        linarith [(inflectionPointOfInvariant_mem_Ioo hM).1, hz.1]
      have hz_lt : z < 1 := by linarith [hz.2, p.hτ_lt_one]
      exact ((p.hasDerivAt_twoPersonPoincareMap hz_gt hz_lt).sub
        (hasDerivAt_id z)).continuousAt.continuousWithinAt
    · intro z hz
      have hzi := interior_subset hz
      have hz_gt : -1 < z := by
        unfold twoPersonInflectionPoint at hzi
        linarith [(inflectionPointOfInvariant_mem_Ioo hM).1, hzi.1]
      have hz_lt : z < 1 := by linarith [hzi.2, p.hτ_lt_one]
      exact ((p.hasDerivAt_twoPersonPoincareMap hz_gt hz_lt).sub
        (hasDerivAt_id z)).hasDerivWithinAt
    · intro z hz
      have hzi := (interior_Icc (a := p.twoPersonInflectionPoint) (b := p.τ)) ▸ hz
      have hz_gt : -1 < z := by
        unfold twoPersonInflectionPoint at hzi
        linarith [(inflectionPointOfInvariant_mem_Ioo hM).1, hzi.1]
      have hz_lt : z < 1 := by linarith [hzi.2, p.hτ_lt_one]
      have hd1 := (p.twoPerson_poincareMap_deriv_trichotomy hM).2.2.1 z ⟨hzi.1, hz_lt⟩
      rw [(p.hasDerivAt_twoPersonPoincareMap hz_gt hz_lt).deriv] at hd1
      linarith
  have hgrow2 : ∀ n : ℕ, xm + (n : ℝ) * (p.twoPersonPoincareMap p.τ - p.τ) ≤
      p.twoPersonPoincareMap^[n] xm := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set yn := p.twoPersonPoincareMap^[n] xm
      have hyn_mem : yn ∈ Icc p.twoPersonInflectionPoint p.τ := by
        refine ⟨by nlinarith, ?_⟩
        dsimp only [yn]
        rw [← hx_shift n]
        have : m + n = (m + n - 1) + 1 := by omega
        rw [this]
        exact le_of_lt (hx_lt_τ (m + n - 1))
      have hle := hg_anti hyn_mem (right_mem_Icc.mpr (le_trans (le_of_lt hxm) (le_of_lt hxm_lt_τ)))
        hyn_mem.2
      have hlin : xm + ((n + 1 : ℕ) : ℝ) * (p.twoPersonPoincareMap p.τ - p.τ) =
          (xm + (n : ℝ) * (p.twoPersonPoincareMap p.τ - p.τ)) +
            (p.twoPersonPoincareMap p.τ - p.τ) := by
        push_cast; ring
      linarith [ih, hle, hlin]
  obtain ⟨n, hn⟩ := exists_nat_gt ((p.τ - xm) / (p.twoPersonPoincareMap p.τ - p.τ))
  rw [div_lt_iff₀ hfτ_gap] at hn
  have hcontra : p.τ < (p.eventStep s₀ (m + n)).2.x 1 := by
    rw [hx_shift n]
    linarith [hgrow2 n]
  have hstep_lt : (p.eventStep s₀ (m + n)).2.x 1 < p.τ := by
    have : m + n = (m + n - 1) + 1 := by omega
    rw [this]
    exact hx_lt_τ (m + n - 1)
  linarith

/-- **Appendix C**: continuous extension $\tilde{f}(x) = \frac{\tanh M + x}{1 + x \tanh M}$
of the Poincaré map to $[-1, 1]$. -/
noncomputable def twoPersonPoincareExt (p : TPBParams 2) (x : ℝ) : ℝ :=
  (Real.tanh p.twoPersonInvariant + x) / (1 + x * Real.tanh p.twoPersonInvariant)

theorem twoPersonPoincareExt_eq_poincareMap (p : TPBParams 2) {x : ℝ}
    (hx_gt : -1 < x) (hx_lt : x < 1) :
    p.twoPersonPoincareExt x = p.twoPersonPoincareMap x :=
  (p.twoPersonPoincareMap_eq_div hx_gt hx_lt).symm

theorem twoPersonPoincareExt_neg_one (p : TPBParams 2) :
    p.twoPersonPoincareExt (-1) = -1 := by
  unfold twoPersonPoincareExt
  have hden : 1 + (-1 : ℝ) * Real.tanh p.twoPersonInvariant ≠ 0 := by
    linarith [Real.tanh_lt_one p.twoPersonInvariant]
  rw [div_eq_iff hden]
  ring

theorem twoPersonPoincareExt_one (p : TPBParams 2) :
    p.twoPersonPoincareExt 1 = 1 := by
  unfold twoPersonPoincareExt
  have hden : 1 + (1 : ℝ) * Real.tanh p.twoPersonInvariant ≠ 0 := by
    linarith [Real.neg_one_lt_tanh p.twoPersonInvariant]
  rw [div_eq_iff hden]
  ring

theorem continuousOn_twoPersonPoincareExt (p : TPBParams 2) :
    ContinuousOn p.twoPersonPoincareExt (Icc (-1 : ℝ) 1) := by
  unfold twoPersonPoincareExt
  refine (continuous_const.add continuous_id).continuousOn.div ?_ (fun x hx ↦ ?_)
  · fun_prop
  · have hm_gt := Real.neg_one_lt_tanh p.twoPersonInvariant
    have hm_lt := Real.tanh_lt_one p.twoPersonInvariant
    by_cases hx0 : 0 ≤ x
    · nlinarith [hx.2]
    · push Not at hx0; nlinarith [hx.1]

/-- **Appendix C**: left-hand limit $\lim_{x \to 1^-} f(x) = 1$. -/
theorem tendsto_twoPersonPoincareMap_at_one (p : TPBParams 2) :
    Tendsto p.twoPersonPoincareMap (𝓝[<] 1) (𝓝 1) := by
  have hcont : ContinuousAt p.twoPersonPoincareExt 1 := by
    unfold twoPersonPoincareExt
    refine (continuousAt_const.add continuousAt_id).div ?_ ?_
    · fun_prop
    · linarith [Real.neg_one_lt_tanh p.twoPersonInvariant]
  have hlim : Tendsto p.twoPersonPoincareExt (𝓝[<] 1) (𝓝 1) := by
    simpa only [p.twoPersonPoincareExt_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] 1 :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))) self_mem_nhdsWithin
  filter_upwards [hmem] with x hx
  exact p.twoPersonPoincareExt_eq_poincareMap hx.1 hx.2

/-- **Appendix C**: right-hand limit $\lim_{x \to -1^+} f(x) = -1$. -/
theorem tendsto_twoPersonPoincareMap_at_neg_one (p : TPBParams 2) :
    Tendsto p.twoPersonPoincareMap (𝓝[>] (-1)) (𝓝 (-1)) := by
  have hcont : ContinuousAt p.twoPersonPoincareExt (-1) := by
    unfold twoPersonPoincareExt
    refine (continuousAt_const.add continuousAt_id).div ?_ ?_
    · fun_prop
    · linarith [Real.tanh_lt_one p.twoPersonInvariant]
  have hlim : Tendsto p.twoPersonPoincareExt (𝓝[>] (-1)) (𝓝 (-1)) := by
    simpa only [p.twoPersonPoincareExt_neg_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝[>] (-1) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
  filter_upwards [hmem] with x hx
  exact p.twoPersonPoincareExt_eq_poincareMap hx.1 hx.2

theorem image_twoPersonPoincareExt_Icc (p : TPBParams 2) :
    p.twoPersonPoincareExt '' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hm_gt := Real.neg_one_lt_tanh p.twoPersonInvariant
    have hm_lt := Real.tanh_lt_one p.twoPersonInvariant
    have hden : 0 < 1 + x * Real.tanh p.twoPersonInvariant := by
      by_cases hx0 : 0 ≤ x
      · nlinarith [hx.2]
      · push Not at hx0; nlinarith [hx.1]
    refine ⟨?_, ?_⟩
    · rw [twoPersonPoincareExt, le_div_iff₀ hden]; nlinarith [hx.1]
    · rw [twoPersonPoincareExt, div_le_iff₀ hden]; nlinarith [hx.2]
  · intro y hy
    have hconn : IsConnected (p.twoPersonPoincareExt '' Icc (-1 : ℝ) 1) :=
      (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)).image _ (p.continuousOn_twoPersonPoincareExt)
    have hsub : Icc (p.twoPersonPoincareExt (-1)) (p.twoPersonPoincareExt 1) ⊆
        p.twoPersonPoincareExt '' Icc (-1 : ℝ) 1 :=
      hconn.Icc_subset
        (mem_image_of_mem _ (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)))
        (mem_image_of_mem _ (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)))
    rw [p.twoPersonPoincareExt_neg_one, p.twoPersonPoincareExt_one] at hsub
    exact hsub hy

/-- **Appendix C**: derivative of the continuous extension $\tilde{f}$ everywhere on $[-1, 1]$. -/
theorem hasDerivAt_twoPersonPoincareExt (p : TPBParams 2) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt p.twoPersonPoincareExt
      ((1 - Real.tanh p.twoPersonInvariant ^ 2) /
        (1 + x * Real.tanh p.twoPersonInvariant) ^ 2) x := by
  set m := Real.tanh p.twoPersonInvariant
  have hm_gt : -1 < m := Real.neg_one_lt_tanh _
  have hm_lt : m < 1 := Real.tanh_lt_one _
  have hden_pos : 0 < 1 + x * m := by
    by_cases hx0 : 0 ≤ x
    · nlinarith [hx.2]
    · push Not at hx0; nlinarith [hx.1]
  have hnum : HasDerivAt (fun y ↦ m + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add m
  have hden : HasDerivAt (fun y ↦ 1 + y * m) m x := by
    simpa using ((hasDerivAt_id x).mul_const m).const_add (1 : ℝ)
  have hdiv := hnum.div hden (ne_of_gt hden_pos)
  refine hdiv.congr_deriv ?_
  field_simp [ne_of_gt hden_pos]
  ring

/-- **Appendix C**: when $M > 0$, $\tilde{f}(x) > x$ for every $x \in (-1, 1)$. -/
theorem twoPersonPoincareExt_gt_self (p : TPBParams 2) (hM : 0 < p.twoPersonInvariant)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    x < p.twoPersonPoincareExt x := by
  rw [p.twoPersonPoincareExt_eq_poincareMap hx.1 hx.2]
  exact p.twoPersonPoincareMap_gt_self hM hx.1 hx.2

lemma mapsTo_twoPersonPoincareExt_Icc (p : TPBParams 2) (hM : 0 < p.twoPersonInvariant)
    {a : ℝ} (ha : a ∈ Ioo p.twoPersonInflectionPoint 1) :
    MapsTo p.twoPersonPoincareExt (Icc a 1) (Icc a 1) := by
  intro x hx
  have hxstar := inflectionPointOfInvariant_mem_Ioo hM
  have ha_gt : -1 < a := by
    unfold twoPersonInflectionPoint at ha
    linarith [hxstar.1, ha.1]
  have hx_gt : -1 < x := by linarith [hx.1]
  rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
  · have hgt := p.twoPersonPoincareExt_gt_self hM ⟨hx_gt, hx_lt⟩
    have hlt : p.twoPersonPoincareExt x < 1 := by
      rw [p.twoPersonPoincareExt_eq_poincareMap hx_gt hx_lt]
      exact p.twoPersonPoincareMap_lt_one x
    exact ⟨by linarith [hx.1], le_of_lt hlt⟩
  · rw [p.twoPersonPoincareExt_one]
    exact right_mem_Icc.mpr (le_of_lt ha.2)

/-- **Appendix C**: restriction of $\tilde{f}$ as a self-map on $[a, 1]$ for any
$a \in (x_*, 1)$. -/
noncomputable def twoPersonPoincareSub (p : TPBParams 2) (hM : 0 < p.twoPersonInvariant)
    {a : ℝ} (ha : a ∈ Ioo p.twoPersonInflectionPoint 1) :
    Icc a 1 → Icc a 1 :=
  fun x ↦ ⟨p.twoPersonPoincareExt x.1, p.mapsTo_twoPersonPoincareExt_Icc hM ha x.2⟩

@[simp]
lemma twoPersonPoincareSub_coe (p : TPBParams 2) (hM : 0 < p.twoPersonInvariant)
    {a : ℝ} (ha : a ∈ Ioo p.twoPersonInflectionPoint 1) (x : Icc a 1) :
    (p.twoPersonPoincareSub hM ha x : ℝ) = p.twoPersonPoincareExt x.1 := rfl

lemma twoPersonPoincareSub_iterate_coe (p : TPBParams 2) (hM : 0 < p.twoPersonInvariant)
    {a : ℝ} (ha : a ∈ Ioo p.twoPersonInflectionPoint 1) (x : Icc a 1) (n : ℕ) :
    ((p.twoPersonPoincareSub hM ha)^[n] x : ℝ) = p.twoPersonPoincareExt^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, twoPersonPoincareSub_coe]

/-- **Appendix C**: for any $a \in (x_*, 1)$, the restriction of $\tilde{f}$ to $[a, 1]$ is a
contraction with constant $K = \tilde{f}'(a) = \frac{1 - \tanh^2 M}{(1 + a \tanh M)^2} < 1$. -/
theorem contractingWith_twoPersonPoincareSub (p : TPBParams 2) (hM : 0 < p.twoPersonInvariant)
    {a : ℝ} (ha : a ∈ Ioo p.twoPersonInflectionPoint 1) :
    ContractingWith
      (Real.toNNReal ((1 - Real.tanh p.twoPersonInvariant ^ 2) /
        (1 + a * Real.tanh p.twoPersonInvariant) ^ 2))
      (p.twoPersonPoincareSub hM ha) := by
  set m := Real.tanh p.twoPersonInvariant
  have hm_pos : 0 < m := by
    rw [← Real.tanh_zero]; exact Real.tanh_strictMono hM
  have hm_lt_one : m < 1 := Real.tanh_lt_one _
  have hxstar := inflectionPointOfInvariant_mem_Ioo hM
  have ha_gt : -1 < a := by
    unfold twoPersonInflectionPoint at ha
    linarith [hxstar.1, ha.1]
  have hxs_eq : 1 + p.twoPersonInflectionPoint * m = Real.sqrt (1 - m ^ 2) := by
    unfold twoPersonInflectionPoint inflectionPointOfInvariant
    change 1 + -(1 - Real.sqrt (1 - m ^ 2)) / m * m = Real.sqrt (1 - m ^ 2)
    rw [div_mul_cancel₀ _ (ne_of_gt hm_pos)]
    ring
  have hden_a_gt : Real.sqrt (1 - m ^ 2) < 1 + a * m := by
    rw [← hxs_eq]; nlinarith [ha.1]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - m ^ 2) := Real.sqrt_nonneg _
  have hden_a_pos : 0 < 1 + a * m := by linarith
  have hsq : Real.sqrt (1 - m ^ 2) ^ 2 = 1 - m ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hK_nonneg : 0 ≤ (1 - m ^ 2) / (1 + a * m) ^ 2 := by
    have hnum : 0 < 1 - m ^ 2 := by nlinarith
    positivity
  have hK_lt_one : (1 - m ^ 2) / (1 + a * m) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hden_a_pos)]
    nlinarith
  set K : ℝ≥0 := Real.toNNReal ((1 - m ^ 2) / (1 + a * m) ^ 2)
  have hK_coe : (K : ℝ) = (1 - m ^ 2) / (1 + a * m) ^ 2 :=
    Real.coe_toNNReal _ hK_nonneg
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one, hK_coe]
    exact hK_lt_one
  · have hlip_on : LipschitzOnWith K p.twoPersonPoincareExt (Icc a 1) := by
      refine (convex_Icc a 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun x ↦ (1 - m ^ 2) / (1 + x * m) ^ 2) ?_ ?_
      · intro x hx
        have hx_Icc : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ha_gt, hx.1], hx.2⟩
        exact (p.hasDerivAt_twoPersonPoincareExt hx_Icc).hasDerivWithinAt
      · intro x hx
        have hden_x_ge : 1 + a * m ≤ 1 + x * m := by nlinarith [hx.1]
        have hden_x_pos : 0 < 1 + x * m := lt_of_lt_of_le hden_a_pos hden_x_ge
        have hnum_pos : 0 < 1 - m ^ 2 := by nlinarith
        have hf'_nonneg : 0 ≤ (1 - m ^ 2) / (1 + x * m) ^ 2 := by positivity
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hf'_nonneg, hK_coe]
        exact div_le_div_of_nonneg_left (le_of_lt hnum_pos) (sq_pos_of_pos hden_a_pos)
          (by nlinarith)
    intro x y
    exact hlip_on x.2 y.2

/-- **Appendix C**: for every $a \in (x_*, 1)$ and $x \in [a, 1]$, iterates $\tilde{f}^n(x)$
converge to the unique fixed point $1$ by Banach's contraction mapping theorem. -/
theorem tendsto_iterate_twoPersonPoincareExt_one (p : TPBParams 2)
    (hM : 0 < p.twoPersonInvariant) {a : ℝ} (ha : a ∈ Ioo p.twoPersonInflectionPoint 1) :
    ∀ x ∈ Icc a 1, Tendsto (fun n ↦ p.twoPersonPoincareExt^[n] x) atTop (𝓝 1) := by
  intro x hx
  let _ : Nonempty (Icc a 1) := ⟨⟨1, right_mem_Icc.mpr (le_of_lt ha.2)⟩⟩
  let _ : CompleteSpace (Icc a 1) := isClosed_Icc.completeSpace_coe
  have hf := p.contractingWith_twoPersonPoincareSub hM ha
  let one_sub : Icc a 1 := ⟨1, right_mem_Icc.mpr (le_of_lt ha.2)⟩
  have hone_fix : Function.IsFixedPt (p.twoPersonPoincareSub hM ha) one_sub :=
    Subtype.ext p.twoPersonPoincareExt_one
  have hone_eq : one_sub = hf.fixedPoint (p.twoPersonPoincareSub hM ha) :=
    hf.fixedPoint_unique hone_fix
  have hsub := hf.tendsto_iterate_fixedPoint ⟨x, hx⟩
  rw [← hone_eq] at hsub
  have hval := (continuous_subtype_val.tendsto one_sub).comp hsub
  refine hval.congr fun n ↦ ?_
  exact p.twoPersonPoincareSub_iterate_coe hM ha ⟨x, hx⟩ n

/-- **Theorem 2 (Appendix C Banach fixed-point proof, `thm:actsAgain`)**: under $(h_1)$–$(h_4)$,
$r > 0, \sigma_C > 0, \mu_C > 0$, and $M > 0$, individual 2 acts at least once. -/
theorem twoPerson_acts_at_least_once_banach (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hM : 0 < p.twoPersonInvariant) :
    ∃ k : ℕ, p.ActsAtStep s₀ 1 k := by
  by_contra hno
  push Not at hno
  have hper : ∀ k : ℕ, 1 ≤ k →
      (p.eventStep s₀ k).1 = (k : ℝ) * p.twoPersonPeriod ∧
      (p.eventStep s₀ k).2.x 0 = 0 ∧
      (p.eventStep s₀ k).2.y 0 = 1 ∧
      (p.eventStep s₀ k).2.y 1 = 0 :=
    fun k hk ↦ p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄ hk
      (fun m _ ↦ hno m)
  obtain ⟨m, hm1, _, hxm⟩ :=
    (p.twoPerson_crosses_inflectionPoint s₀ hr hσC hμC h₁ h₂ h₃ h₄ hM).resolve_left
      (by push Not; exact hno)
  set xm := (p.eventStep s₀ m).2.x 1
  have hxm_mem : xm ∈ Ioo p.twoPersonInflectionPoint 1 :=
    ⟨hxm, (p.eventStep s₀ m).2.hx_lt 1⟩
  have hlim := p.tendsto_iterate_twoPersonPoincareExt_one hM hxm_mem xm
    (left_mem_Icc.mpr (le_of_lt hxm_mem.2))
  have hx_shift : ∀ n : ℕ,
      (p.eventStep s₀ (m + n)).2.x 1 = p.twoPersonPoincareExt^[n] xm := by
    intro n
    induction n with
    | zero => simp [xm]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, ← Nat.add_assoc]
      have hy0 : (p.eventStep s₀ (m + n)).2.y 0 = 1 :=
        (hper (m + n) (by omega)).2.2.1
      have hstep1 := p.twoPerson_explicitSolution hr (p.eventStep s₀ (m + n)).2 hy0
        p.twoPersonPeriod
      rw [p.twoPersonStepFun_period_eq_poincareMap] at hstep1
      have hδ : p.nextStepDelta (p.eventStep s₀ (m + n)).2 = p.twoPersonPeriod := by
        have ht1 := (hper (m + n) (by omega)).1
        have ht2 := (hper (m + n + 1) (by omega)).1
        rw [p.eventStep_succ] at ht2
        push_cast at ht1 ht2
        linarith
      have hnot_mn := hno (m + n)
      rw [ActsAtStep_iff] at hnot_mn
      rw [p.eventStep_succ]
      dsimp only
      rw [resetState_x, freeFlowState_x]
      split_ifs
      rw [hδ, hstep1, p.twoPersonPoincareExt_eq_poincareMap
        ((p.eventStep s₀ (m + n)).2.hx_gt 1) ((p.eventStep s₀ (m + n)).2.hx_lt 1)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds p.hτ_lt_one))
  have hgt_τ : p.τ < (p.eventStep s₀ (m + N)).2.x 1 := by
    rw [hx_shift N]
    exact hN N le_rfl
  have hlt_τ : (p.eventStep s₀ (m + N)).2.x 1 < p.τ :=
    p.eventStep_state_lt_τ s₀ (m + N) 1
  linarith

end TPBParams
end Papers.arxiv_2601_11804
