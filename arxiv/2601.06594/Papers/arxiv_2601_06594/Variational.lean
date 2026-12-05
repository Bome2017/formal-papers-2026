module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Radial measures of
   pseudo-cones", arXiv:2601.06594 (v1), https://arxiv.org/abs/2601.06594. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06594.Wulff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.TietzeExtension

/-!
# First Variation of Radial Weight Functionals and Dual Volumes

Formalization of Lemma 1, Theorem 1, and the dual-volume variational formula from
Sections 2–4 of Rolf Schneider's *Radial measures of pseudo-cones* (`arXiv:2601.06594v1`):

- **Upper-semicontinuous and bounded Wulff shapes**: extension of Wulff-shape existence,
  quotient bounds, maximizer attainment, and radial formulas to upper semicontinuous bounded
  functions on $\mathrm{cl}\,\Omega_{C^\circ}$, accommodating $h_t(u) = \overline{h}_K(u)
  e^{t g(u)}$ where $\overline{h}_K$ is upper semicontinuous
  (`isCPseudoCone_closedWulffShape_of_bddAbove`,
  `exists_isMaxOn_div_inner_of_upperSemicontinuousOn`,
  `pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn_of_bddAbove`).
- **Logarithmic radial perturbation derivative (Lemma 1)**: for $K \in ps(C)$, continuous
  $g : \mathrm{cl}\,\Omega_{C^\circ} \to \mathbb{R}$, and $v \in \Omega_C \setminus \eta_K$,
  $\lim_{t \to 0} t^{-1}(\log \varrho_{[h_t]}(v) - \log \varrho_K(v)) = g(\alpha_K(v))$
  (`tendsto_log_pseudoRadialFun_wulffPerturb`), together with the uniform logarithmic bound
  $|\log \varrho_{[h_t]}(v) - \log \varrho_K(v)| \le \|g\|_\infty |t|$
  (`abs_log_pseudoRadialFun_wulffPerturb_sub_le`).
- **First variation of $J_G$ and $\widetilde{V}_q$ (Theorem 1 and Section 4)**:
  $\frac{\mathrm{d}}{\mathrm{d}t} J_G([h_t])\big|_{t=0} = -\int_{\mathrm{cl}\,\Omega_{C^\circ}}
  g\,\mathrm{d}\mu_{F,K}$ for $F(x) = -x G'(x)$ (`hasDerivAt_radialWeightFunctional_wulffPerturb`),
  and for $q < 0$, $\frac{\mathrm{d}}{\mathrm{d}t} \widetilde{V}_q([h_t])\big|_{t=0} =
  q \int_{\mathrm{cl}\,\Omega_{C^\circ}} g\,\mathrm{d}\widetilde{C}_q(K, \cdot)$
  (`hasDerivAt_dualVolume_wulffPerturb`).

## Main declarations

- `isCPseudoCone_closedWulffShape_of_bddAbove`,
  `div_le_pseudoRadialFun_closedWulffShape_of_bddAbove`,
  `exists_isMaxOn_div_inner_of_upperSemicontinuousOn`,
  `pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn_of_bddAbove`.
- `wulffPerturbFun`, `wulffPerturb`, `wulffPerturb_zero`, `isCPseudoCone_wulffPerturb`,
  `pseudoRadialFun_wulffPerturb_ge_exp_neg_mul`, `pseudoRadialFun_wulffPerturb_le_exp_mul`,
  `abs_log_pseudoRadialFun_wulffPerturb_sub_le`, `tendsto_pseudoRadialFun_wulffPerturb`.
- `tendsto_log_pseudoRadialFun_wulffPerturb`.
- `hasDerivAt_radialWeightFunctional_wulffPerturb`, `hasDerivAt_dualVolume_wulffPerturb`.

## Source correspondence

`Radial.measures.tex` (`arXiv:2601.06594v1`):
- Section 2 (Theorem 1, lines 229–232): `hasDerivAt_radialWeightFunctional_wulffPerturb`.
- Section 3 (Lemma 1 and proof of Theorem 1, lines 295–360):
  `tendsto_log_pseudoRadialFun_wulffPerturb`, `abs_log_pseudoRadialFun_wulffPerturb_sub_le`,
  `tendsto_pseudoRadialFun_wulffPerturb`, `hasDerivAt_radialWeightFunctional_wulffPerturb`.
- Section 4 (lines 438–441): `hasDerivAt_dualVolume_wulffPerturb`.

## Formalization notes

- At `Radial.measures.tex:248` and `311`, the source treats $\overline{h}_K$ as continuous on
  $\mathrm{cl}\,\Omega_{C^\circ}$, which can fail on $\partial\Omega_{C^\circ}$ in dimension
  $n \ge 3$; `isCPseudoCone_closedWulffShape_of_bddAbove`,
  `exists_isMaxOn_div_inner_of_upperSemicontinuousOn`, and
  `tendsto_log_pseudoRadialFun_wulffPerturb` use upper semicontinuity and boundedness of
  $\overline{h}_K$ on $\mathrm{cl}\,\Omega_{C^\circ}$.
-/

public section

open Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2601_06594

/-! ### Private analytic and geometric helpers -/

private lemma ne_zero_of_mem_sphere'' {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma nontrivial_of_isCPseudoCone' {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty
  ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private lemma smul_mem_interior_cone'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma exists_mem_omegaCone_of_nonempty' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) :
    ∃ v : Metric.sphere (0 : E) 1, v ∈ omegaCone C := by
  obtain ⟨p, hp⟩ := hint
  have hq : ∃ q ∈ interior (C : Set E), q ≠ 0 := by
    by_cases hp0 : p = 0
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
      obtain ⟨w, hw0⟩ := exists_ne (0 : E)
      refine ⟨(r / (2 * ‖w‖)) • w, hball ?_,
        smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).ne' hw0⟩
      rw [Metric.mem_ball, hp0, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).le,
        div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
      linarith
    · exact ⟨p, hp, hp0⟩
  obtain ⟨q, hq_int, hq0⟩ := hq
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨⟨‖q‖⁻¹ • q, by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']⟩, ?_⟩
  exact smul_mem_interior_cone'' (inv_pos.mpr hq_pos) hq_int

private lemma isCompact_closure_omegaDualCone' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E) :
    IsCompact (closure (omegaDualCone C)) :=
  isClosed_closure.isCompact

private lemma nonempty_closure_omegaDualCone' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) :
    (closure (omegaDualCone C)).Nonempty := by
  obtain ⟨u, hu⟩ :=
    exists_mem_omegaCone_of_nonempty' (interior_polarCone_nonempty_of_salient hsal)
  rw [← omegaDualCone_eq_omegaCone_polarCone] at hu
  exact ⟨u, subset_closure hu⟩

private lemma inner_neg_of_mem_omegaCone_mem_closure_omegaDualCone' {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    ⟪v.1, u.1⟫ < 0 := by
  have huP : u.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu
  have hv_int : v.1 ∈ interior (polarCone (polarCone C) : Set E) := by
    rw [polarCone_polarCone]
    exact hv
  exact (interior_polarCone_iff (polarCone C) v.1).mp hv_int u.1 huP (ne_zero_of_mem_sphere'' u)

private lemma abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    0 < |⟪v.1, u.1⟫| :=
  abs_pos.mpr (inner_neg_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu).ne

private lemma pseudoRadialFun_pos_of_mem_omegaCone'' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    0 < pseudoRadialFun K v.1 :=
  (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)).1

private lemma pseudoConeDist_le_pseudoRadialFun' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    pseudoConeDist K ≤ pseudoRadialFun K v.1 := by
  obtain ⟨_, hmem, _⟩ :=
    exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)
  have hnorm := pseudoConeDist_le_norm hmem
  rwa [norm_smul, Real.norm_of_nonneg (pseudoRadialFun_nonneg K v.1),
    norm_eq_of_mem_sphere v, mul_one] at hnorm

private lemma isClosed_closedWulffShape' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    IsClosed (coneWulffShape C (closure (omegaDualCone C)) f) := by
  rw [coneWulffShape_def]
  exact C.isClosed.inter (isClosed_biInter fun u _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const)

private lemma convex_closedWulffShape' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    Convex ℝ (coneWulffShape C (closure (omegaDualCone C)) f) := by
  rw [coneWulffShape_def]
  refine C.convex.inter (convex_iInter fun u ↦ convex_iInter fun _ ↦ ?_)
  intro x hx y hy r s hr hs hrs
  change ⟪r • x + s • y, u.1⟫ ≤ -f u
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc r * ⟪x, u.1⟫ + s * ⟪y, u.1⟫
      ≤ r * (-f u) + s * (-f u) :=
        add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs)
    _ = -f u := by rw [← add_mul, hrs, one_mul]

private lemma recessionCone_subset_properCone'' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : ProperCone ℝ E} {S : Set E} (hne : S.Nonempty) (hSC : S ⊆ (C : Set E)) :
    (Set.recessionCone ℝ S : Set E) ⊆ (C : Set E) := by
  intro w hw
  obtain ⟨x₀, hx₀⟩ := hne
  have hray : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • x₀ + w ∈ (C : Set E) := fun n ↦ by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hmem : x₀ + ((n : ℝ) + 1) • w ∈ S :=
      Set.mem_recessionCone.mp hw x₀ hx₀ ((n : ℝ) + 1) hpos.le
    have hCmem : ((n : ℝ) + 1)⁻¹ • (x₀ + ((n : ℝ) + 1) • w) ∈ (C : Set E) :=
      C.smul_mem (hSC hmem) (inv_nonneg.mpr hpos.le)
    rwa [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hCmem
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x₀ + w) atTop (nhds w) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hinv.smul_const x₀).add tendsto_const_nhds
  exact C.isClosed.mem_of_tendsto hlim (Eventually.of_forall hray)

private lemma upperSemicontinuousOn_mul_pos {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → ℝ} (hf : UpperSemicontinuousOn f s) (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (hg : ContinuousOn g s) (hg0 : ∀ x ∈ s, 0 < g x) :
    UpperSemicontinuousOn (fun x ↦ f x * g x) s := by
  intro x hx c hc
  have hgx : 0 < g x := hg0 x hx
  have hfx_lt : f x < c / g x := (lt_div_iff₀ hgx).mpr hc
  set b : ℝ := (f x + c / g x) / 2
  have hfb : f x < b := by dsimp [b]; linarith
  have hbc : b * g x < c := (lt_div_iff₀ hgx).mp (by dsimp [b]; linarith)
  have hb_pos : 0 < b := (hf0 x hx).trans_lt hfb
  have hev1 : ∀ᶠ x' in 𝓝[s] x, f x' < b := hf x hx b hfb
  have hev2 : ∀ᶠ x' in 𝓝[s] x, b * g x' < c :=
    ((continuousWithinAt_const.mul (hg x hx)).tendsto).eventually (Iio_mem_nhds hbc)
  have hev3 : ∀ᶠ x' in 𝓝[s] x, 0 < g x' :=
    (hg x hx).tendsto.eventually (Ioi_mem_nhds hgx)
  exact (hev1.and (hev2.and hev3)).mono fun x' ⟨h1, h2, h3⟩ ↦
    (mul_le_mul_of_nonneg_right h1.le h3.le).trans_lt h2

private lemma exists_nonneg_bound_on_closure_omegaDualCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C))) :
    ∃ B ≥ 0, ∀ u ∈ closure (omegaDualCone C), |g u| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := ((isCompact_closure_omegaDualCone' C).image_of_continuousOn hg.norm).bddAbove
  refine ⟨max B₀ 0, le_max_right B₀ 0, fun u hu ↦ ?_⟩
  have h1 : ‖g u‖ ≤ B₀ := hB₀ (mem_image_of_mem _ hu)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left B₀ 0)

private lemma deriv_nonpos_of_strictAntiOn_Ioi {G : ℝ → ℝ} (hG_c1 : ContDiffOn ℝ 1 G (Set.Ioi 0))
    (hG_anti : StrictAntiOn G (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    deriv G x ≤ 0 := by
  have hd : HasDerivAt G (deriv G x) x :=
    ((hG_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hslope : Tendsto (slope G x) (nhdsWithin x (Set.Ioi x)) (nhds (deriv G x)) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono x fun _ hy ↦ ne_of_gt hy)
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hxy : x < y := hy
  have hGy : G y < G x := hG_anti hx (hx.trans hxy) hxy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hGy.le) (sub_nonneg.mpr hxy.le)

private lemma integral_radialMeasure_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {F : ℝ → ℝ} (hF_meas : Measurable F)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K)
    (hF_nonneg : ∀ x ≥ pseudoConeDist K, 0 ≤ F x)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C))) :
    ∫ u, g u ∂radialMeasure F C K =
      ∫ v in omegaCone C, g (radialGaussMapPC K v) * F (pseudoRadialFun K v.1)
        ∂(volume : Measure E).toSphere := by
  let g₀ : C(closure (omegaDualCone C), ℝ) :=
    ⟨(closure (omegaDualCone C)).domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨g', hg'_ext⟩ := g₀.exists_restrict_eq isClosed_closure
  have hg'_eq : ∀ u ∈ closure (omegaDualCone C), g' u = g u := fun u hu ↦ by
    have h1 := ContinuousMap.congr_fun hg'_ext ⟨u, hu⟩
    simpa [g₀] using h1
  have hnull : radialMeasure F C K (closure (omegaDualCone C))ᶜ = 0 :=
    radialMeasure_compl_closure_omegaDualCone F hsal hK
  have hae_cl : ∀ᵐ u ∂radialMeasure F C K, u ∈ closure (omegaDualCone C) := by
    rw [ae_iff]
    exact hnull
  have hint_lhs : ∫ u, g u ∂radialMeasure F C K = ∫ u, g' u ∂radialMeasure F C K :=
    integral_congr_ae (hae_cl.mono fun u hu ↦ (hg'_eq u hu).symm)
  have hint_rhs :
      ∫ v in omegaCone C, g (radialGaussMapPC K v) * F (pseudoRadialFun K v.1)
          ∂(volume : Measure E).toSphere =
        ∫ v in omegaCone C, g' (radialGaussMapPC K v) * F (pseudoRadialFun K v.1)
          ∂(volume : Measure E).toSphere := by
    refine setIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v hv ↦ ?_
    rw [hg'_eq _ (radialGaussMapPC_mem_closure_omegaDualCone hsal hK hv)]
  rw [hint_lhs, hint_rhs]
  exact integral_radialMeasure hF_meas hK hF_nonneg g'.continuous

/-! ### Section 1: Upper-semicontinuous and bounded closed-domain Wulff shapes -/

section UpperSemicontinuousWulff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If $C$ is a salient proper cone with nonempty interior and $f : \mathrm{cl}\,\Omega_{C^\circ}
\to [0, \infty)$ is bounded above and not identically zero on $\mathrm{cl}\,\Omega_{C^\circ}$,
then the Wulff shape $[f]$ is a $C$-pseudo-cone. -/
theorem isCPseudoCone_closedWulffShape_of_bddAbove
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_bdd : ∃ M, ∀ u ∈ closure (omegaDualCone C), f u ≤ M)
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀) :
    IsCPseudoCone C (closedWulffShape C f) := by
  obtain ⟨u₀, hu₀, hfu₀⟩ := hf_pos
  obtain ⟨M, hM⟩ := hf_bdd
  have hcl_ne : (closure (omegaDualCone C)).Nonempty := ⟨u₀, hu₀⟩
  have hcl_cpt : IsCompact (closure (omegaDualCone C)) := isCompact_closure_omegaDualCone' C
  have hM_pos : 0 < M := hfu₀.trans_le (hM u₀ hu₀)
  obtain ⟨p, hp⟩ := hint
  have hp_neg : ∀ u ∈ closure (omegaDualCone C), ⟪p, u.1⟫ < 0 := fun u hu ↦ by
    have huP : u.1 ∈ polarCone C := by
      rw [closure_omegaDualCone_eq hsal] at hu
      exact hu
    exact (interior_polarCone_iff (polarCone C) p).mp ((polarCone_polarCone C).symm ▸ hp) u.1
      huP (ne_zero_of_mem_sphere'' u)
  have hg_cont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ -⟪p, u.1⟫)
      (closure (omegaDualCone C)) :=
    (continuous_const.inner continuous_subtype_val).neg.continuousOn
  obtain ⟨uMin, huMin, hmin⟩ := hcl_cpt.exists_isMinOn hcl_ne hg_cont
  set a : ℝ := -⟪p, uMin.1⟫
  have ha_pos : 0 < a := neg_pos.mpr (hp_neg uMin huMin)
  have hne : (closedWulffShape C f).Nonempty := by
    refine ⟨(M / a) • p, mem_closedWulffShape.mpr
      ⟨C.smul_mem (interior_subset hp) (by positivity), fun u hu ↦ ?_⟩⟩
    rw [real_inner_smul_left]
    have ha_le : a ≤ -⟪p, u.1⟫ := hmin hu
    have hmul : (M / a) * a = M := div_mul_cancel₀ M ha_pos.ne'
    have hfu_le : f u ≤ M := hM u hu
    have h1 : (M / a) * (-⟪p, u.1⟫) ≥ M := by
      calc (M / a) * (-⟪p, u.1⟫) ≥ (M / a) * a :=
            mul_le_mul_of_nonneg_left ha_le (by positivity)
        _ = M := hmul
    linarith
  have hsub : closedWulffShape C f ⊆ (C : Set E) := fun _ hy ↦ (mem_closedWulffShape.mp hy).1
  have h0 : (0 : E) ∉ closedWulffShape C f := by
    intro hmem
    have hle := (mem_closedWulffShape.mp hmem).2 u₀ hu₀
    rw [inner_zero_left] at hle
    linarith
  have hsmul : ∀ y ∈ closedWulffShape C f, ∀ r : ℝ, 1 ≤ r → r • y ∈ closedWulffShape C f := by
    intro y hy r hr
    obtain ⟨hyC, hyH⟩ := mem_closedWulffShape.mp hy
    refine mem_closedWulffShape.mpr ⟨C.smul_mem hyC (by linarith), fun u hu ↦ ?_⟩
    rw [real_inner_smul_left]
    have hfu : 0 ≤ f u := hf_nonneg u hu
    nlinarith [hyH u hu]
  rw [closedWulffShape_def] at hne hsub h0 hsmul ⊢
  refine ⟨⟨hne, isClosed_closedWulffShape' C f, convex_closedWulffShape' C f, h0, hsmul⟩, ?_⟩
  ext w
  refine ⟨fun hw ↦ recessionCone_subset_properCone'' hne hsub hw, fun hw ↦ ?_⟩
  rw [Set.mem_recessionCone]
  intro y hy t ht
  obtain ⟨hyC, hyH⟩ := mem_closedWulffShape.mp (closedWulffShape_def C f ▸ hy)
  rw [← closedWulffShape_def]
  refine mem_closedWulffShape.mpr ⟨C.add_mem hyC (C.smul_mem hw ht), fun u hu ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left]
  have huP : u.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu
  have hwu : ⟪w, u.1⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact mem_polarCone.mp huP w hw
  nlinarith [hyH u hu]

/-- Upper bound $f(u) / |\langle v, u \rangle| \le \varrho_{[f]}(v)$ on
$\mathrm{cl}\,\Omega_{C^\circ}$ for bounded nonnegative $f$ positive somewhere. -/
theorem div_le_pseudoRadialFun_closedWulffShape_of_bddAbove
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_bdd : ∃ M, ∀ u ∈ closure (omegaDualCone C), f u ≤ M)
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    f u / |⟪v.1, u.1⟫| ≤ pseudoRadialFun (closedWulffShape C f) v.1 := by
  have hW := isCPseudoCone_closedWulffShape_of_bddAbove hsal hint hf_bdd hf_nonneg hf_pos
  have hr_pos : 0 < pseudoRadialFun (closedWulffShape C f) v.1 :=
    pseudoRadialFun_pos_of_mem_omegaCone'' hW hv
  have hden_pos : 0 < |⟪v.1, u.1⟫| :=
    abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu
  have hle : f u ≤ |⟪pseudoRadialMap (closedWulffShape C f) v, u.1⟫| :=
    (le_absPseudoSupportFun_closedWulffShape hsal hW.nonempty hu).trans
      (absPseudoSupportFun_le_abs_inner hW hv hu)
  rw [pseudoRadialMap_def, real_inner_smul_left, abs_mul, abs_of_pos hr_pos] at hle
  exact (div_le_iff₀ hden_pos).mpr hle

/-- Attainment of the maximum of $u \mapsto f(u) / |\langle v, u \rangle|$ on the compact set
$\mathrm{cl}\,\Omega_{C^\circ}$ for a nonnegative upper semicontinuous function $f$. -/
theorem exists_isMaxOn_div_inner_of_upperSemicontinuousOn
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_usc : UpperSemicontinuousOn f (closure (omegaDualCone C)))
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    ∃ uStar ∈ closure (omegaDualCone C),
      IsMaxOn (fun u : Metric.sphere (0 : E) 1 ↦ f u / |⟪v.1, u.1⟫|)
        (closure (omegaDualCone C)) uStar := by
  have hden_cont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v.1, u.1⟫|)
      (closure (omegaDualCone C)) :=
    (continuous_const.inner continuous_subtype_val).abs.continuousOn
  have hinv_cont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ (|⟪v.1, u.1⟫|)⁻¹)
      (closure (omegaDualCone C)) :=
    hden_cont.inv₀ fun u hu ↦
      (abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu).ne'
  have hq_usc : UpperSemicontinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ f u / |⟪v.1, u.1⟫|)
      (closure (omegaDualCone C)) := by
    simpa [div_eq_mul_inv] using upperSemicontinuousOn_mul_pos hf_usc hf_nonneg hinv_cont
      fun u hu ↦ inv_pos.mpr
        (abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu)
  have : Nontrivial E := ⟨⟨v.1, 0, ne_zero_of_mem_sphere'' v⟩⟩
  exact hq_usc.exists_isMaxOn (nonempty_closure_omegaDualCone' hsal)
    (isCompact_closure_omegaDualCone' C)

/-- Radial formula and outer-normal characterization at maximizers for bounded Wulff shapes: if
$u_* \in \mathrm{cl}\,\Omega_{C^\circ}$ maximizes $u \mapsto f(u) / |\langle v, u \rangle|$ on
$\mathrm{cl}\,\Omega_{C^\circ}$, then $\varrho_{[f]}(v) = f(u_*) / |\langle v, u_* \rangle|$,
$f(u_*) = |\langle \varrho_{[f]}(v)v, u_* \rangle|$, and $u_*$ is an outer unit normal of $[f]$ at
$\varrho_{[f]}(v)v$. -/
theorem pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn_of_bddAbove
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_bdd : ∃ M, ∀ u ∈ closure (omegaDualCone C), f u ≤ M)
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {uStar : Metric.sphere (0 : E) 1} (huStar : uStar ∈ closure (omegaDualCone C))
    (hmax : IsMaxOn (fun u : Metric.sphere (0 : E) 1 ↦ f u / |⟪v.1, u.1⟫|)
      (closure (omegaDualCone C)) uStar) :
    pseudoRadialFun (closedWulffShape C f) v.1 = f uStar / |⟪v.1, uStar.1⟫| ∧
      f uStar = |⟪pseudoRadialMap (closedWulffShape C f) v, uStar.1⟫| ∧
      IsPseudoOuterNormal (closedWulffShape C f)
        (pseudoRadialMap (closedWulffShape C f) v) uStar.1 := by
  have hW := isCPseudoCone_closedWulffShape_of_bddAbove hsal hint hf_bdd hf_nonneg hf_pos
  obtain ⟨u₀, hu₀, hfu₀⟩ := hf_pos
  have hden₀ : 0 < |⟪v.1, u₀.1⟫| :=
    abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu₀
  have hdenStar : 0 < |⟪v.1, uStar.1⟫| :=
    abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv huStar
  set rStar : ℝ := f uStar / |⟪v.1, uStar.1⟫|
  have hrStar_pos : 0 < rStar :=
    lt_of_lt_of_le (div_pos hfu₀ hden₀) (hmax hu₀)
  have hrStar_mem : rStar • v.1 ∈ closedWulffShape C f := by
    rw [mem_closedWulffShape_iff_abs_inner hsal]
    refine ⟨C.smul_mem (interior_subset hv) hrStar_pos.le, fun u hu ↦ ?_⟩
    have hden_u : 0 < |⟪v.1, u.1⟫| :=
      abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu
    have hqu : f u / |⟪v.1, u.1⟫| ≤ rStar := hmax hu
    rw [real_inner_smul_left, abs_mul, abs_of_pos hrStar_pos]
    exact (div_le_iff₀ hden_u).mp hqu
  have hr_le : pseudoRadialFun (closedWulffShape C f) v.1 ≤ rStar :=
    (smul_mem_iff_pseudoRadialFun_le hW.isPseudoCone
      (omegaCone_subset_omegaConeSet hW hv) hrStar_pos).mp hrStar_mem
  have hr_ge : rStar ≤ pseudoRadialFun (closedWulffShape C f) v.1 :=
    div_le_pseudoRadialFun_closedWulffShape_of_bddAbove hsal hint hf_bdd hf_nonneg
      ⟨u₀, hu₀, hfu₀⟩ hv huStar
  have hr_eq : pseudoRadialFun (closedWulffShape C f) v.1 = rStar := le_antisymm hr_le hr_ge
  have hf_eq : f uStar = |⟪pseudoRadialMap (closedWulffShape C f) v, uStar.1⟫| := by
    rw [pseudoRadialMap_def, real_inner_smul_left, abs_mul,
      abs_of_pos (pseudoRadialFun_pos_of_mem_omegaCone'' hW hv), hr_eq]
    dsimp [rStar]
    exact (div_mul_cancel₀ (f uStar) hdenStar.ne').symm
  have hsup_eq : absPseudoSupportFun (closedWulffShape C f) uStar.1 = f uStar := by
    refine le_antisymm ?_ (le_absPseudoSupportFun_closedWulffShape hsal hW.nonempty huStar)
    rw [hf_eq]
    exact absPseudoSupportFun_le_abs_inner hW hv huStar
  have hfuStar_pos : 0 < f uStar := (div_pos_iff_of_pos_right hdenStar).mp hrStar_pos
  have hnor : IsPseudoOuterNormal (closedWulffShape C f)
      (pseudoRadialMap (closedWulffShape C f) v) uStar.1 := by
    rw [pseudoRadialMap_def, ← inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff hW hv huStar,
      hsup_eq, hr_eq]
    dsimp [rStar]
    field_simp [hrStar_pos.ne', hdenStar.ne', hfuStar_pos.ne']
  exact ⟨hr_eq, hf_eq, hnor⟩

end UpperSemicontinuousWulff

/-! ### Section 2: Wulff perturbation $h_t(u) = \overline{h}_K(u) e^{t g(u)}$ and radial bounds -/

section WulffPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The perturbed support function $h_t(u) = \overline{h}_K(u) e^{t g(u)}$ on the unit sphere. -/
noncomputable def wulffPerturbFun (K : Set E) (g : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ)
    (u : Metric.sphere (0 : E) 1) : ℝ :=
  absPseudoSupportFun K u.1 * Real.exp (t * g u)

/-- Definitional unfolding of `wulffPerturbFun`. -/
theorem wulffPerturbFun_def (K : Set E) (g : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ) :
    wulffPerturbFun K g t = fun u ↦ absPseudoSupportFun K u.1 * Real.exp (t * g u) := by
  unfold wulffPerturbFun; rfl

@[simp]
theorem wulffPerturbFun_apply (K : Set E) (g : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ)
    (u : Metric.sphere (0 : E) 1) :
    wulffPerturbFun K g t u = absPseudoSupportFun K u.1 * Real.exp (t * g u) := by
  unfold wulffPerturbFun; rfl

/-- The perturbed Wulff shape $K_t = [h_t] = [\overline{h}_K e^{t g}]$ associated with
$(C, h_t)$. -/
noncomputable def wulffPerturb [FiniteDimensional ℝ E] (C : ProperCone ℝ E) (K : Set E)
    (g : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ) : Set E :=
  closedWulffShape C (wulffPerturbFun K g t)

/-- Definitional unfolding of `wulffPerturb`. -/
theorem wulffPerturb_def [FiniteDimensional ℝ E] (C : ProperCone ℝ E) (K : Set E)
    (g : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ) :
    wulffPerturb C K g t = closedWulffShape C (wulffPerturbFun K g t) := by
  unfold wulffPerturb; rfl

/-- At $t = 0$, the perturbed Wulff shape recovers $K$: $[h_0] = [\overline{h}_K] = K$. -/
theorem wulffPerturb_zero [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) (g : Metric.sphere (0 : E) 1 → ℝ) :
    wulffPerturb C K g 0 = K := by
  have hfun : wulffPerturbFun K g 0 = fun u ↦ absPseudoSupportFun K u.1 := by
    ext u
    simp
  rw [wulffPerturb_def, hfun, closedWulffShape_absPseudoSupportFun_eq hsal hK]

variable [FiniteDimensional ℝ E]

/-- Nonnegativity of $h_t$ on $\mathrm{cl}\,\Omega_{C^\circ}$ for $K \in ps(C)$. -/
theorem wulffPerturbFun_nonneg {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) (g : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    0 ≤ wulffPerturbFun K g t u := by
  have huP : u.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu
  exact mul_nonneg (absPseudoSupportFun_nonneg hK.subset huP) (Real.exp_nonneg _)

/-- For $K \in ps(C)$ and continuous $g$ on $\mathrm{cl}\,\Omega_{C^\circ}$, the perturbed
support function $h_t$ is upper semicontinuous on $\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem upperSemicontinuousOn_wulffPerturbFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {g : Metric.sphere (0 : E) 1 → ℝ}
    (hg : ContinuousOn g (closure (omegaDualCone C))) (t : ℝ) :
    UpperSemicontinuousOn (wulffPerturbFun K g t) (closure (omegaDualCone C)) :=
  upperSemicontinuousOn_mul_pos (upperSemicontinuousOn_absPseudoSupportFun hsal hK)
    (fun u hu ↦ by
      have huP : u.1 ∈ polarCone C := by
        rw [closure_omegaDualCone_eq hsal] at hu
        exact hu
      exact absPseudoSupportFun_nonneg hK.subset huP)
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hg))
    (fun u _ ↦ Real.exp_pos _)

/-- Boundedness from above of $h_t$ on $\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem bddAbove_wulffPerturbFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {g : Metric.sphere (0 : E) 1 → ℝ}
    (hg : ContinuousOn g (closure (omegaDualCone C))) (t : ℝ) :
    ∃ M, ∀ u ∈ closure (omegaDualCone C), wulffPerturbFun K g t u ≤ M := by
  obtain ⟨M, hM⟩ := (upperSemicontinuousOn_wulffPerturbFun hsal hK hg t).bddAbove_of_isCompact
    (isCompact_closure_omegaDualCone' C)
  exact ⟨M, fun u hu ↦ hM (mem_image_of_mem _ hu)⟩

/-- Strict positivity of $h_t$ at some point of $\mathrm{cl}\,\Omega_{C^\circ}$ whenever
$\mathrm{int}\,C \neq \emptyset$. -/
theorem exists_pos_wulffPerturbFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (g : Metric.sphere (0 : E) 1 → ℝ) (t : ℝ) :
    ∃ u₀ ∈ closure (omegaDualCone C), 0 < wulffPerturbFun K g t u₀ := by
  have : Nontrivial E := nontrivial_of_isCPseudoCone' hK
  obtain ⟨v, hv⟩ := exists_mem_omegaCone_of_nonempty' hint
  refine ⟨radialGaussMapPC K v, radialGaussMapPC_mem_closure_omegaDualCone hsal hK hv, ?_⟩
  exact mul_pos (absPseudoSupportFun_radialGaussMapPC_pos hK hv) (Real.exp_pos _)

/-- For every $K \in ps(C)$, continuous $g : \mathrm{cl}\,\Omega_{C^\circ} \to \mathbb{R}$, and
$t \in \mathbb{R}$, the perturbed Wulff shape $K_t = [h_t]$ is a $C$-pseudo-cone. -/
theorem isCPseudoCone_wulffPerturb {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    (t : ℝ) :
    IsCPseudoCone C (wulffPerturb C K g t) :=
  isCPseudoCone_closedWulffShape_of_bddAbove hsal hint
    (bddAbove_wulffPerturbFun hsal hK hg t)
    (fun _ hu ↦ wulffPerturbFun_nonneg hsal hK g t hu)
    (exists_pos_wulffPerturbFun hsal hint hK g t)

/-- Lower radial comparison $e^{-|t| B} \varrho_K(v) \le \varrho_{[h_t]}(v)$ when $|g| \le B$ on
$\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem pseudoRadialFun_wulffPerturb_ge_exp_neg_mul {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {B : ℝ} (hB : ∀ u ∈ closure (omegaDualCone C), |g u| ≤ B) (t : ℝ)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    Real.exp (-|t| * B) * pseudoRadialFun K v.1 ≤
      pseudoRadialFun (wulffPerturb C K g t) v.1 := by
  have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
  have hsub : wulffPerturb C K g t ⊆ Real.exp (-|t| * B) • K := by
    have hsmul_eq :
        Real.exp (-|t| * B) • K =
          closedWulffShape C (Real.exp (-|t| * B) • fun u ↦ absPseudoSupportFun K u.1) := by
      rw [closedWulffShape_smul_pos C _ (Real.exp_pos _),
        closedWulffShape_absPseudoSupportFun_eq hsal hK]
    rw [hsmul_eq]
    intro y hy
    rw [wulffPerturb_def, mem_closedWulffShape] at hy
    rw [mem_closedWulffShape]
    refine ⟨hy.1, fun u hu ↦ ?_⟩
    have huP : u.1 ∈ polarCone C := by
      rw [closure_omegaDualCone_eq hsal] at hu
      exact hu
    have hgu : -B ≤ g u := (abs_le.mp (hB u hu)).1
    have htg : -|t| * B ≤ t * g u := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        nlinarith
      · rw [abs_of_nonpos ht]
        have hgu2 : g u ≤ B := (abs_le.mp (hB u hu)).2
        nlinarith
    have hfun_le :
        Real.exp (-|t| * B) * absPseudoSupportFun K u.1 ≤ wulffPerturbFun K g t u := by
      rw [wulffPerturbFun_apply, mul_comm (Real.exp (-|t| * B))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htg)
        (absPseudoSupportFun_nonneg hK.subset huP)
    have h1 := hy.2 u hu
    change ⟪y, u.1⟫ ≤ -(Real.exp (-|t| * B) * absPseudoSupportFun K u.1)
    linarith
  have hmem : pseudoRadialFun (wulffPerturb C K g t) v.1 • v.1 ∈ Real.exp (-|t| * B) • K := by
    have hfr := hKt.isClosed.frontier_subset
      (pseudoRadialMap_mem_frontier hKt.isPseudoCone (omegaCone_subset_omegaConeSet hKt hv))
    rw [pseudoRadialMap_def] at hfr
    exact hsub hfr
  have hr_pos : 0 < pseudoRadialFun (wulffPerturb C K g t) v.1 :=
    pseudoRadialFun_pos_of_mem_omegaCone'' hKt hv
  have hle := (smul_mem_iff_pseudoRadialFun_le (hK.smul_pos (Real.exp_pos _)).isPseudoCone
    (omegaCone_subset_omegaConeSet (hK.smul_pos (Real.exp_pos _)) hv) hr_pos).mp hmem
  rwa [pseudoRadialFun_set_smul (Real.exp_pos _) K v.1] at hle

/-- Upper radial comparison $\varrho_{[h_t]}(v) \le e^{|t| B} \varrho_K(v)$ when $|g| \le B$ on
$\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem pseudoRadialFun_wulffPerturb_le_exp_mul {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {B : ℝ} (hB : ∀ u ∈ closure (omegaDualCone C), |g u| ≤ B) (t : ℝ)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    pseudoRadialFun (wulffPerturb C K g t) v.1 ≤
      Real.exp (|t| * B) * pseudoRadialFun K v.1 := by
  have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
  have hsub : Real.exp (|t| * B) • K ⊆ wulffPerturb C K g t := by
    have hsmul_eq :
        Real.exp (|t| * B) • K =
          closedWulffShape C (Real.exp (|t| * B) • fun u ↦ absPseudoSupportFun K u.1) := by
      rw [closedWulffShape_smul_pos C _ (Real.exp_pos _),
        closedWulffShape_absPseudoSupportFun_eq hsal hK]
    rw [hsmul_eq]
    intro y hy
    rw [mem_closedWulffShape] at hy
    rw [wulffPerturb_def, mem_closedWulffShape]
    refine ⟨hy.1, fun u hu ↦ ?_⟩
    have huP : u.1 ∈ polarCone C := by
      rw [closure_omegaDualCone_eq hsal] at hu
      exact hu
    have hgu : g u ≤ B := (abs_le.mp (hB u hu)).2
    have htg : t * g u ≤ |t| * B := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        nlinarith
      · rw [abs_of_nonpos ht]
        have hgu1 : -B ≤ g u := (abs_le.mp (hB u hu)).1
        nlinarith
    have hfun_le :
        wulffPerturbFun K g t u ≤ Real.exp (|t| * B) * absPseudoSupportFun K u.1 := by
      rw [wulffPerturbFun_apply, mul_comm (Real.exp (|t| * B))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htg)
        (absPseudoSupportFun_nonneg hK.subset huP)
    have h1 : ⟪y, u.1⟫ ≤ -(Real.exp (|t| * B) * absPseudoSupportFun K u.1) := hy.2 u hu
    linarith
  have hK_smul := hK.smul_pos (Real.exp_pos (|t| * B))
  have hmem : pseudoRadialFun (Real.exp (|t| * B) • K) v.1 • v.1 ∈ wulffPerturb C K g t := by
    have hfr := hK_smul.isClosed.frontier_subset
      (pseudoRadialMap_mem_frontier hK_smul.isPseudoCone
        (omegaCone_subset_omegaConeSet hK_smul hv))
    rw [pseudoRadialMap_def] at hfr
    exact hsub hfr
  have hr_pos : 0 < pseudoRadialFun (Real.exp (|t| * B) • K) v.1 :=
    pseudoRadialFun_pos_of_mem_omegaCone'' hK_smul hv
  have hle := (smul_mem_iff_pseudoRadialFun_le hKt.isPseudoCone
    (omegaCone_subset_omegaConeSet hKt hv) hr_pos).mp hmem
  rwa [pseudoRadialFun_set_smul (Real.exp_pos _) K v.1] at hle

/-- Uniform logarithmic bound $|\log \varrho_{[h_t]}(v) - \log \varrho_K(v)| \le B |t|$
for all $t \in \mathbb{R}$ and $v \in \Omega_C$. -/
theorem abs_log_pseudoRadialFun_wulffPerturb_sub_le {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {B : ℝ} (hB : ∀ u ∈ closure (omegaDualCone C), |g u| ≤ B) (t : ℝ)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    |Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
        Real.log (pseudoRadialFun K v.1)| ≤ B * |t| := by
  have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
  have hrK_pos : 0 < pseudoRadialFun K v.1 := pseudoRadialFun_pos_of_mem_omegaCone'' hK hv
  have hrKt_pos : 0 < pseudoRadialFun (wulffPerturb C K g t) v.1 :=
    pseudoRadialFun_pos_of_mem_omegaCone'' hKt hv
  have hlo := pseudoRadialFun_wulffPerturb_ge_exp_neg_mul hsal hint hK hg hB t hv
  have hhi := pseudoRadialFun_wulffPerturb_le_exp_mul hsal hint hK hg hB t hv
  have hlog_lo :
      -|t| * B + Real.log (pseudoRadialFun K v.1) ≤
        Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hrK_pos) hlo
    rwa [Real.log_mul (Real.exp_ne_zero _) hrK_pos.ne', Real.log_exp] at h1
  have hlog_hi :
      Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) ≤
        |t| * B + Real.log (pseudoRadialFun K v.1) := by
    have h1 := Real.log_le_log hrKt_pos hhi
    rwa [Real.log_mul (Real.exp_ne_zero _) hrK_pos.ne', Real.log_exp] at h1
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Continuity of $t \mapsto \varrho_{[h_t]}(v)$ at $t = 0$ for every $v \in \Omega_C$. -/
theorem tendsto_pseudoRadialFun_wulffPerturb {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    Tendsto (fun t ↦ pseudoRadialFun (wulffPerturb C K g t) v.1)
      (nhds 0) (nhds (pseudoRadialFun K v.1)) := by
  obtain ⟨B, _, hB⟩ := exists_nonneg_bound_on_closure_omegaDualCone C hg
  have hlim_lo :
      Tendsto (fun t : ℝ ↦ Real.exp (-|t| * B) * pseudoRadialFun K v.1)
        (nhds 0) (nhds (pseudoRadialFun K v.1)) := by
    have h1 : Tendsto (fun t : ℝ ↦ -|t| * B) (nhds 0) (nhds 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).neg.mul_const B
    simpa using (Real.continuous_exp.tendsto 0 |>.comp h1).mul_const (pseudoRadialFun K v.1)
  have hlim_hi :
      Tendsto (fun t : ℝ ↦ Real.exp (|t| * B) * pseudoRadialFun K v.1)
        (nhds 0) (nhds (pseudoRadialFun K v.1)) := by
    have h1 : Tendsto (fun t : ℝ ↦ |t| * B) (nhds 0) (nhds 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const B
    simpa using (Real.continuous_exp.tendsto 0 |>.comp h1).mul_const (pseudoRadialFun K v.1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi
    (fun t ↦ pseudoRadialFun_wulffPerturb_ge_exp_neg_mul hsal hint hK hg hB t hv)
    (fun t ↦ pseudoRadialFun_wulffPerturb_le_exp_mul hsal hint hK hg hB t hv)

end WulffPerturbation

/-! ### Section 3: Lemma 1 — Logarithmic derivative of perturbed radial functions -/

section RadialLogDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma tendsto_maximizer_wulffPerturb {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) (hns : v ∉ singularRadialDirs K)
    (u : ℝ → Metric.sphere (0 : E) 1)
    (hu_mem : ∀ t, u t ∈ closure (omegaDualCone C))
    (hu_max : ∀ t, IsMaxOn (fun w ↦ wulffPerturbFun K g t w / |⟪v.1, w.1⟫|)
      (closure (omegaDualCone C)) (u t)) :
    Tendsto u (nhds 0) (nhds (radialGaussMapPC K v)) := by
  have : Nontrivial E := nontrivial_of_isCPseudoCone' hK
  obtain ⟨B, _, hB⟩ := exists_nonneg_bound_on_closure_omegaDualCone C hg
  have hrho_eq : ∀ t : ℝ,
      pseudoRadialFun (wulffPerturb C K g t) v.1 =
        wulffPerturbFun K g t (u t) / |⟪v.1, (u t).1⟫| := fun t ↦
    (pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn_of_bddAbove hsal hint
      (bddAbove_wulffPerturbFun hsal hK hg t)
      (fun _ hw ↦ wulffPerturbFun_nonneg hsal hK g t hw)
      (exists_pos_wulffPerturbFun hsal hint hK g t)
      hv (hu_mem t) (hu_max t)).1
  rw [tendsto_iff_seq_tendsto]
  intro tseq htseq
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨u', hu'_cl, ψ, hψ, hw_lim⟩ :=
    (isCompact_closure_omegaDualCone' C).tendsto_subseq fun n ↦ hu_mem (tseq (φ n))
  refine ⟨ψ, ?_⟩
  set s : ℕ → ℝ := fun k ↦ tseq (φ (ψ k))
  set w : ℕ → Metric.sphere (0 : E) 1 := fun k ↦ u (s k)
  have hs_lim : Tendsto s atTop (nhds 0) :=
    htseq.comp (hφ.comp hψ.tendsto_atTop)
  have hr_lim :
      Tendsto (fun k ↦ pseudoRadialFun (wulffPerturb C K g (s k)) v.1)
        atTop (nhds (pseudoRadialFun K v.1)) :=
    (tendsto_pseudoRadialFun_wulffPerturb hsal hint hK hg hv).comp hs_lim
  have hden_lim : Tendsto (fun k ↦ |⟪v.1, (w k).1⟫|) atTop (nhds |⟪v.1, u'.1⟫|) :=
    ((continuous_const.inner continuous_subtype_val).abs.tendsto u').comp hw_lim
  have hsg_lim : Tendsto (fun k ↦ s k * g (w k)) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hB1 : 0 < B + 1 := by linarith
    filter_upwards [(Metric.tendsto_nhds.mp hs_lim) (ε / (B + 1)) (div_pos hε hB1)] with k hk
    rw [Real.dist_eq, sub_zero, abs_mul]
    rw [Real.dist_eq, sub_zero] at hk
    calc |s k| * |g (w k)|
        ≤ |s k| * (B + 1) :=
          mul_le_mul_of_nonneg_left ((hB (w k) (hu_mem (s k))).trans (by linarith)) (abs_nonneg _)
      _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hk hB1
      _ = ε := div_mul_cancel₀ ε hB1.ne'
  have hexp_lim : Tendsto (fun k ↦ Real.exp (-(s k * g (w k)))) atTop (nhds 1) := by
    have hneg : Tendsto (fun k ↦ -(s k * g (w k))) atTop (nhds 0) := by
      simpa using hsg_lim.neg
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp hneg
  have hsupp_eq : ∀ k,
      absPseudoSupportFun K (w k).1 =
        (pseudoRadialFun (wulffPerturb C K g (s k)) v.1 * |⟪v.1, (w k).1⟫|) *
          Real.exp (-(s k * g (w k))) := fun k ↦ by
    have hden_ne : |⟪v.1, (w k).1⟫| ≠ 0 :=
      (abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv (hu_mem (s k))).ne'
    have h1 := hrho_eq (s k)
    change pseudoRadialFun (wulffPerturb C K g (s k)) v.1 =
      absPseudoSupportFun K (w k).1 * Real.exp (s k * g (w k)) / |⟪v.1, (w k).1⟫| at h1
    rw [h1, div_mul_cancel₀ _ hden_ne, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  have hsupp_lim :
      Tendsto (fun k ↦ absPseudoSupportFun K (w k).1)
        atTop (nhds (pseudoRadialFun K v.1 * |⟪v.1, u'.1⟫|)) := by
    have hprod := (hr_lim.mul hden_lim).mul hexp_lim
    rw [mul_one] at hprod
    exact hprod.congr fun k ↦ (hsupp_eq k).symm
  have hsupp_le : absPseudoSupportFun K u'.1 ≤ pseudoRadialFun K v.1 * |⟪v.1, u'.1⟫| := by
    have hle := absPseudoSupportFun_le_abs_inner hK hv hu'_cl
    rwa [pseudoRadialMap_def, real_inner_smul_left, abs_mul,
      abs_of_pos (pseudoRadialFun_pos_of_mem_omegaCone'' hK hv)] at hle
  have hsupp_ge : pseudoRadialFun K v.1 * |⟪v.1, u'.1⟫| ≤ absPseudoSupportFun K u'.1 := by
    by_contra hlt
    push Not at hlt
    set c : ℝ := (absPseudoSupportFun K u'.1 + pseudoRadialFun K v.1 * |⟪v.1, u'.1⟫|) / 2
    have hc1 : absPseudoSupportFun K u'.1 < c := by dsimp [c]; linarith
    have hc2 : c < pseudoRadialFun K v.1 * |⟪v.1, u'.1⟫| := by dsimp [c]; linarith
    have hev_usc : ∀ᶠ z in 𝓝[closure (omegaDualCone C)] u', absPseudoSupportFun K z.1 < c :=
      upperSemicontinuousOn_absPseudoSupportFun hsal hK u' hu'_cl c hc1
    have hw_nhds : Tendsto w atTop (𝓝[closure (omegaDualCone C)] u') :=
      tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall fun k ↦ hu_mem (s k)⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hw_nhds.eventually hev_usc)
    have hlim_le : pseudoRadialFun K v.1 * |⟪v.1, u'.1⟫| ≤ c :=
      le_of_tendsto hsupp_lim (eventually_atTop.mpr ⟨N, fun k hk ↦ (hN k hk).le⟩)
    exact not_le_of_gt hc2 hlim_le
  have hsupp_u' : absPseudoSupportFun K u'.1 = pseudoRadialFun K v.1 * |⟪v.1, u'.1⟫| :=
    le_antisymm hsupp_le hsupp_ge
  have hsupp_u'_pos : 0 < absPseudoSupportFun K u'.1 := by
    rw [hsupp_u']
    exact mul_pos (pseudoRadialFun_pos_of_mem_omegaCone'' hK hv)
      (abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu'_cl)
  have hinv_eq :
      (pseudoRadialFun K v.1)⁻¹ = |⟪v.1, u'.1⟫| / absPseudoSupportFun K u'.1 := by
    rw [hsupp_u']
    have hr_ne : pseudoRadialFun K v.1 ≠ 0 := (pseudoRadialFun_pos_of_mem_omegaCone'' hK hv).ne'
    have hd_ne : |⟪v.1, u'.1⟫| ≠ 0 :=
      (abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu'_cl).ne'
    field_simp [hr_ne, hd_ne]
  have hnor : IsPseudoOuterNormal K (pseudoRadialMap K v) u'.1 := by
    rw [pseudoRadialMap_def]
    exact (inv_pseudoRadialFun_eq_div_iff_isPseudoOuterNormal hK hv hu'_cl hsupp_u'_pos).mp
      hinv_eq
  have hu'_eq : u' = radialGaussMapPC K v := by
    rw [radialGaussMapPC_def]
    exact eq_sphericalImageMap_of_isPseudoOuterNormal
      ⟨pseudoRadialMap_mem_frontier hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv), hns⟩
      hnor
  rwa [← hu'_eq]

/-- **Lemma 1** (`Radial.measures.tex`): for $K \in ps(C)$, continuous
$g : \mathrm{cl}\,\Omega_{C^\circ} \to \mathbb{R}$, and $v \in \Omega_C \setminus \eta_K$,
$\lim_{t \to 0} \frac{\log \varrho_{[h_t]}(v) - \log \varrho_K(v)}{t} = g(\alpha_K(v))$. -/
theorem tendsto_log_pseudoRadialFun_wulffPerturb {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) (hns : v ∉ singularRadialDirs K) :
    Tendsto
      (fun t ↦ (Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
        Real.log (pseudoRadialFun K v.1)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (g (radialGaussMapPC K v))) := by
  have hint : (interior (C : Set E)).Nonempty := ⟨v.1, hv⟩
  have hex_max : ∀ t : ℝ, ∃ uStar ∈ closure (omegaDualCone C),
      IsMaxOn (fun u : Metric.sphere (0 : E) 1 ↦ wulffPerturbFun K g t u / |⟪v.1, u.1⟫|)
        (closure (omegaDualCone C)) uStar := fun t ↦
    exists_isMaxOn_div_inner_of_upperSemicontinuousOn hsal
      (upperSemicontinuousOn_wulffPerturbFun hsal hK hg t)
      (fun _ hw ↦ wulffPerturbFun_nonneg hsal hK g t hw) hv
  choose u hu_mem hu_max using hex_max
  have hrho_eq : ∀ t : ℝ,
      pseudoRadialFun (wulffPerturb C K g t) v.1 =
        wulffPerturbFun K g t (u t) / |⟪v.1, (u t).1⟫| := fun t ↦
    (pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn_of_bddAbove hsal hint
      (bddAbove_wulffPerturbFun hsal hK hg t)
      (fun _ hw ↦ wulffPerturbFun_nonneg hsal hK g t hw)
      (exists_pos_wulffPerturbFun hsal hint hK g t)
      hv (hu_mem t) (hu_max t)).1
  set u₀ : Metric.sphere (0 : E) 1 := radialGaussMapPC K v
  have hu₀_cl : u₀ ∈ closure (omegaDualCone C) :=
    radialGaussMapPC_mem_closure_omegaDualCone hsal hK hv
  have hu_tendsto : Tendsto u (nhds 0) (nhds u₀) :=
    tendsto_maximizer_wulffPerturb hsal hint hK hg hv hns u hu_mem hu_max
  have hlog_squeeze : ∀ t : ℝ, t ≠ 0 →
      |(Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
          Real.log (pseudoRadialFun K v.1)) / t - g u₀| ≤ |g (u t) - g u₀| := by
    intro t ht0
    have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
    have hrK_pos : 0 < pseudoRadialFun K v.1 := pseudoRadialFun_pos_of_mem_omegaCone'' hK hv
    have hrKt_pos : 0 < pseudoRadialFun (wulffPerturb C K g t) v.1 :=
      pseudoRadialFun_pos_of_mem_omegaCone'' hKt hv
    have hden_ut_pos : 0 < |⟪v.1, (u t).1⟫| :=
      abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv (hu_mem t)
    have hden_u0_pos : 0 < |⟪v.1, u₀.1⟫| :=
      abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone' hsal hv hu₀_cl
    have hhi_r :
        pseudoRadialFun (wulffPerturb C K g t) v.1 ≤
          pseudoRadialFun K v.1 * Real.exp (t * g (u t)) := by
      rw [hrho_eq t, wulffPerturbFun_apply, div_le_iff₀ hden_ut_pos]
      have h32 := absPseudoSupportFun_le_abs_inner hK hv (hu_mem t)
      rw [pseudoRadialMap_def, real_inner_smul_left, abs_mul, abs_of_pos hrK_pos] at h32
      calc absPseudoSupportFun K (u t).1 * Real.exp (t * g (u t))
          ≤ (pseudoRadialFun K v.1 * |⟪v.1, (u t).1⟫|) * Real.exp (t * g (u t)) :=
            mul_le_mul_of_nonneg_right h32 (Real.exp_nonneg _)
        _ = pseudoRadialFun K v.1 * Real.exp (t * g (u t)) * |⟪v.1, (u t).1⟫| := by ring
    have hhi_log :
        Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
          Real.log (pseudoRadialFun K v.1) ≤ t * g (u t) := by
      have h1 := Real.log_le_log hrKt_pos hhi_r
      rw [Real.log_mul hrK_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
      linarith
    have hlo_r :
        pseudoRadialFun K v.1 * Real.exp (t * g u₀) ≤
          pseudoRadialFun (wulffPerturb C K g t) v.1 := by
      have h33a := div_le_pseudoRadialFun_closedWulffShape_of_bddAbove hsal hint
        (bddAbove_wulffPerturbFun hsal hK hg t)
        (fun _ hw ↦ wulffPerturbFun_nonneg hsal hK g t hw)
        (exists_pos_wulffPerturbFun hsal hint hK g t) hv hu₀_cl
      rw [← wulffPerturb_def, wulffPerturbFun_apply] at h33a
      have hsup0 : absPseudoSupportFun K u₀.1 = pseudoRadialFun K v.1 * |⟪v.1, u₀.1⟫| :=
        absPseudoSupportFun_radialGaussMapPC_eq hK hv
      rw [hsup0] at h33a
      have heq :
          pseudoRadialFun K v.1 * |⟪v.1, u₀.1⟫| * Real.exp (t * g u₀) / |⟪v.1, u₀.1⟫| =
            pseudoRadialFun K v.1 * Real.exp (t * g u₀) := by
        field_simp [hden_u0_pos.ne']
      rwa [heq] at h33a
    have hlo_log :
        t * g u₀ ≤
          Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
            Real.log (pseudoRadialFun K v.1) := by
      have h1 := Real.log_le_log (mul_pos hrK_pos (Real.exp_pos _)) hlo_r
      rw [Real.log_mul hrK_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
      linarith
    rw [abs_le]
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · have hdiv_lo : g (u t) ≤
          (Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
            Real.log (pseudoRadialFun K v.1)) / t := by
        rw [le_div_iff_of_neg ht_neg]
        linarith
      have hdiv_hi :
          (Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
            Real.log (pseudoRadialFun K v.1)) / t ≤ g u₀ := by
        rw [div_le_iff_of_neg ht_neg]
        linarith
      have habs : g u₀ - g (u t) ≤ |g (u t) - g u₀| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      exact ⟨by linarith, by linarith⟩
    · have hdiv_lo : g u₀ ≤
          (Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
            Real.log (pseudoRadialFun K v.1)) / t := by
        rw [le_div_iff₀ ht_pos]
        linarith
      have hdiv_hi :
          (Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
            Real.log (pseudoRadialFun K v.1)) / t ≤ g (u t) := by
        rw [div_le_iff₀ ht_pos]
        linarith
      have habs : g (u t) - g u₀ ≤ |g (u t) - g u₀| := le_abs_self _
      exact ⟨by linarith, by linarith⟩
  have hgu_nhds : Tendsto (fun t ↦ g (u t)) (nhds 0) (nhds (g u₀)) :=
    (hg u₀ hu₀_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, Eventually.of_forall hu_mem⟩)
  have hgu_within : Tendsto (fun t ↦ g (u t)) (nhdsWithin 0 {0}ᶜ) (nhds (g u₀)) :=
    hgu_nhds.mono_left nhdsWithin_le_nhds
  have hbound_zero : Tendsto (fun t ↦ |g (u t) - g u₀|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hsub : Tendsto (fun t ↦ g (u t) - g u₀) (nhdsWithin 0 {0}ᶜ) (nhds (g u₀ - g u₀)) :=
      hgu_within.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa using hsub.abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hbound_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [Real.norm_eq_abs] using hlog_squeeze t ht

end RadialLogDeriv

/-! ### Section 4: Theorem 1 — First variation of $J_G$ and $\widetilde{V}_q$ -/

section RadialLogDerivHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma pseudoConeDist_wulffPerturb_ge {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {B : ℝ} (hB : ∀ u ∈ closure (omegaDualCone C), |g u| ≤ B)
    {t : ℝ} (ht_ball : t ∈ Metric.closedBall (0 : ℝ) 1) :
    pseudoConeDist K * Real.exp (-B) ≤ pseudoConeDist (wulffPerturb C K g t) := by
  have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht_ball
  have hsub : wulffPerturb C K g t ⊆ Real.exp (-B) • K := by
    have hsmul_eq :
        Real.exp (-B) • K =
          closedWulffShape C (Real.exp (-B) • fun u ↦ absPseudoSupportFun K u.1) := by
      rw [closedWulffShape_smul_pos C _ (Real.exp_pos _),
        closedWulffShape_absPseudoSupportFun_eq hsal hK]
    rw [hsmul_eq]
    intro y hy
    rw [wulffPerturb_def, mem_closedWulffShape] at hy
    rw [mem_closedWulffShape]
    refine ⟨hy.1, fun u hu ↦ ?_⟩
    have huP : u.1 ∈ polarCone C := by
      rw [closure_omegaDualCone_eq hsal] at hu
      exact hu
    have hgu : -B ≤ g u := (abs_le.mp (hB u hu)).1
    have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans (hB u hu)
    have htg : -B ≤ t * g u := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht] at ht_ball
        nlinarith
      · rw [abs_of_nonpos ht] at ht_ball
        have hgu' : g u ≤ B := (abs_le.mp (hB u hu)).2
        nlinarith
    have hfun_le :
        Real.exp (-B) * absPseudoSupportFun K u.1 ≤ wulffPerturbFun K g t u := by
      rw [wulffPerturbFun_apply, mul_comm (Real.exp (-B))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htg)
        (absPseudoSupportFun_nonneg hK.subset huP)
    have h1 := hy.2 u hu
    change ⟪y, u.1⟫ ≤ -(Real.exp (-B) * absPseudoSupportFun K u.1)
    linarith
  rw [pseudoConeDist_def]
  refine le_csInf (hKt.nonempty.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  rcases Set.mem_smul_set.mp (hsub hy) with ⟨z, hzK, rfl⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm (sInf (norm '' K))]
  exact mul_le_mul_of_nonneg_left (pseudoConeDist_le_norm hzK) (Real.exp_nonneg _)

private lemma hasDerivAt_G_pseudoRadialFun_wulffPerturb {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {G : ℝ → ℝ} (hG_c1 : ContDiffOn ℝ 1 G (Set.Ioi 0))
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) (hns : v ∉ singularRadialDirs K) :
    HasDerivAt (fun t ↦ G (pseudoRadialFun (wulffPerturb C K g t) v.1))
      (-(g (radialGaussMapPC K v) *
        (-pseudoRadialFun K v.1 * deriv G (pseudoRadialFun K v.1)))) 0 := by
  have hrK_pos : 0 < pseudoRadialFun K v.1 := pseudoRadialFun_pos_of_mem_omegaCone'' hK hv
  have hlog_deriv :
      HasDerivAt (fun t ↦ Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1))
        (g (radialGaussMapPC K v)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := tendsto_log_pseudoRadialFun_wulffPerturb hsal hK hg hv hns
    refine h1.congr fun t ↦ ?_
    rw [slope_def_field, wulffPerturb_zero hsal hK g, sub_zero, div_eq_inv_mul]
  have hr_deriv :
      HasDerivAt (fun t ↦ pseudoRadialFun (wulffPerturb C K g t) v.1)
        (pseudoRadialFun K v.1 * g (radialGaussMapPC K v)) 0 := by
    have hexp := hlog_deriv.exp
    rw [wulffPerturb_zero hsal hK g, Real.exp_log hrK_pos] at hexp
    refine hexp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
    exact (Real.exp_log (pseudoRadialFun_pos_of_mem_omegaCone'' hKt hv)).symm
  have hG_deriv :
      HasDerivAt G (deriv G (pseudoRadialFun (wulffPerturb C K g 0) v.1))
        (pseudoRadialFun (wulffPerturb C K g 0) v.1) := by
    rw [wulffPerturb_zero hsal hK g]
    exact ((hG_c1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hrK_pos)).hasDerivAt
  have hc := hG_deriv.comp 0 hr_deriv
  rw [wulffPerturb_zero hsal hK g] at hc
  have heq :
      -(g (radialGaussMapPC K v) * (-pseudoRadialFun K v.1 * deriv G (pseudoRadialFun K v.1))) =
        deriv G (pseudoRadialFun K v.1) * (pseudoRadialFun K v.1 * g (radialGaussMapPC K v)) := by
    ring
  rw [heq]
  exact hc

end RadialLogDerivHelper

section FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma integrableOn_G_pseudoRadialFun_wulffPerturb {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {G : ℝ → ℝ} (hG_pos : ∀ x > 0, 0 < G x) (hG_c1 : ContDiffOn ℝ 1 G (Set.Ioi 0))
    (hG_anti : StrictAntiOn G (Set.Ioi 0))
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C)))
    {B : ℝ} (hB : ∀ u ∈ closure (omegaDualCone C), |g u| ≤ B)
    {t : ℝ} (ht_ball : t ∈ Metric.closedBall (0 : ℝ) 1) :
    IntegrableOn
      (fun v : Metric.sphere (0 : E) 1 ↦ G (pseudoRadialFun (wulffPerturb C K g t) v.1))
      (omegaCone C) (volume : Measure E).toSphere := by
  have hd_pos : 0 < pseudoConeDist K := hK.isPseudoCone.pseudoConeDist_pos
  have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
  set a : ℝ := pseudoConeDist K * Real.exp (-B)
  have ha_pos : 0 < a := mul_pos hd_pos (Real.exp_pos _)
  have ha_le_dist : a ≤ pseudoConeDist (wulffPerturb C K g t) :=
    pseudoConeDist_wulffPerturb_ge hsal hint hK hg hB ht_ball
  let G₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).piecewise G 0
  have hG₀_meas : Measurable G₀ :=
    hG_c1.continuousOn.measurable_piecewise continuousOn_const isOpen_Ioi.measurableSet
  refine (integrableOn_comp_pseudoRadialFun_omegaCone (G := G₀) hG₀_meas
    hKt (M := max (G a) 0) ?_).congr_fun
    (fun v hv ↦ Set.piecewise_eq_of_mem (Set.Ioi (0 : ℝ)) G 0
      (pseudoRadialFun_pos_of_mem_omegaCone'' hKt hv))
    (isOpen_omegaCone C).measurableSet
  intro x hx
  have hx_pos : 0 < x := ha_pos.trans_le (ha_le_dist.trans hx)
  dsimp [G₀]
  rw [Set.piecewise_eq_of_mem (Set.Ioi (0 : ℝ)) G 0 hx_pos, abs_of_pos (hG_pos x hx_pos)]
  exact (hG_anti.antitoneOn ha_pos hx_pos (ha_le_dist.trans hx)).trans (le_max_left (G a) 0)

/-- **Theorem 1** (`Radial.measures.tex`): let $G : (0, \infty) \to (0, \infty)$ be $C^1$ and
strictly decreasing such that $F(x) = -x G'(x)$ is bounded above on $[a, \infty)$ for every
$a > 0$. For every $K \in ps(C)$ and continuous $g : \mathrm{cl}\,\Omega_{C^\circ} \to \mathbb{R}$,
$\frac{\mathrm{d}}{\mathrm{d}t} J_G([h_t])\big|_{t=0} =
-\int_{\mathrm{cl}\,\Omega_{C^\circ}} g\,\mathrm{d}\mu_{F,K}$. -/
theorem hasDerivAt_radialWeightFunctional_wulffPerturb
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {G : ℝ → ℝ} (hG_pos : ∀ x > 0, 0 < G x) (hG_c1 : ContDiffOn ℝ 1 G (Set.Ioi 0))
    (hG_anti : StrictAntiOn G (Set.Ioi 0))
    (hF_bdd : ∀ a > 0, BddAbove ((fun x ↦ -x * deriv G x) '' Set.Ici a))
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C))) :
    HasDerivAt (fun t ↦ radialWeightFunctional G C (wulffPerturb C K g t))
      (-∫ u, g u ∂radialMeasure (fun x ↦ -x * deriv G x) C K) 0 := by
  obtain ⟨B, hB_nonneg, hB⟩ := exists_nonneg_bound_on_closure_omegaDualCone C hg
  have hd_pos : 0 < pseudoConeDist K := hK.isPseudoCone.pseudoConeDist_pos
  set yMin : ℝ := Real.log (pseudoConeDist K) - B
  set a : ℝ := Real.exp yMin
  have ha_pos : 0 < a := Real.exp_pos yMin
  obtain ⟨L₀, hL₀⟩ := hF_bdd a ha_pos
  set L : ℝ := max L₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right L₀ 0
  let Ψ : ℝ → ℝ := fun y ↦ G (Real.exp y)
  have hΨ_deriv : ∀ y : ℝ, HasDerivAt Ψ (deriv G (Real.exp y) * Real.exp y) y := fun y ↦
    (((hG_c1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds (Real.exp_pos y))).hasDerivAt).comp y (Real.hasDerivAt_exp y)
  have hΨ_lip : ∀ y₁ ∈ Set.Ici yMin, ∀ y₂ ∈ Set.Ici yMin, |Ψ y₁ - Ψ y₂| ≤ L * |y₁ - y₂| := by
    have hbound : ∀ y ∈ Set.Ici yMin, ‖deriv G (Real.exp y) * Real.exp y‖ ≤ L := by
      intro y hy
      have hexp_ge : a ≤ Real.exp y := Real.exp_le_exp.mpr hy
      have hderiv_nonpos : deriv G (Real.exp y) ≤ 0 :=
        deriv_nonpos_of_strictAntiOn_Ioi hG_c1 hG_anti (Real.exp_pos y)
      have hF_nonneg : 0 ≤ -Real.exp y * deriv G (Real.exp y) :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.exp_nonneg y)) hderiv_nonpos
      have hF_le : -Real.exp y * deriv G (Real.exp y) ≤ L :=
        (hL₀ ⟨Real.exp y, hexp_ge, rfl⟩).trans (le_max_left L₀ 0)
      rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hderiv_nonpos
        (Real.exp_nonneg y))]
      linarith
    intro y₁ hy₁ y₂ hy₂
    have h := (convex_Ici yMin).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hΨ_deriv y).hasDerivWithinAt) hbound hy₂ hy₁
    simpa [Real.norm_eq_abs] using h
  have hy_mem : ∀ t ∈ Metric.closedBall (0 : ℝ) 1, ∀ {v : Metric.sphere (0 : E) 1},
      v ∈ omegaCone C →
      Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) ∈ Set.Ici yMin := by
    intro t ht v hv
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    have hdist_le : pseudoConeDist K ≤ pseudoRadialFun K v.1 :=
      pseudoConeDist_le_pseudoRadialFun' hK hv
    have hlog_dist : Real.log (pseudoConeDist K) ≤ Real.log (pseudoRadialFun K v.1) :=
      Real.log_le_log hd_pos hdist_le
    have hlog_sub := abs_log_pseudoRadialFun_wulffPerturb_sub_le hsal hint hK hg hB t hv
    have h1 : -(B * |t|) ≤
        Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
          Real.log (pseudoRadialFun K v.1) := (abs_le.mp hlog_sub).1
    have hBt : B * |t| ≤ B := mul_le_of_le_one_right hB_nonneg ht
    change yMin ≤ Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1)
    dsimp [yMin]
    linarith
  have hy0_mem : ∀ {v : Metric.sphere (0 : E) 1}, v ∈ omegaCone C →
      Real.log (pseudoRadialFun K v.1) ∈ Set.Ici yMin := by
    intro v hv
    have h := hy_mem 0 (Metric.mem_closedBall_self zero_le_one) hv
    rwa [wulffPerturb_zero hsal hK g] at h
  let μ : Measure (Metric.sphere (0 : E) 1) := sphericalDomainMeasure C
  let F : ℝ → ℝ := fun x ↦ -x * deriv G x
  let qFun : ℝ → Metric.sphere (0 : E) 1 → ℝ := fun t v ↦
    t⁻¹ * (G (pseudoRadialFun (wulffPerturb C K g t) v.1) - G (pseudoRadialFun K v.1))
  let limFun : Metric.sphere (0 : E) 1 → ℝ := fun v ↦
    -(g (radialGaussMapPC K v) * F (pseudoRadialFun K v.1))
  have hq_meas : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, AEStronglyMeasurable (qFun t) μ := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
    have hG_cont : ContinuousOn G (Set.Ioi 0) := hG_c1.continuousOn
    have hcomp_t : ContinuousOn
        (fun v : Metric.sphere (0 : E) 1 ↦ G (pseudoRadialFun (wulffPerturb C K g t) v.1))
        (omegaCone C) :=
      hG_cont.comp (continuousOn_pseudoRadialFun_omegaCone hKt)
        fun v hv ↦ pseudoRadialFun_pos_of_mem_omegaCone'' hKt hv
    have hcomp_0 : ContinuousOn
        (fun v : Metric.sphere (0 : E) 1 ↦ G (pseudoRadialFun K v.1)) (omegaCone C) :=
      hG_cont.comp (continuousOn_pseudoRadialFun_omegaCone hK)
        fun v hv ↦ pseudoRadialFun_pos_of_mem_omegaCone'' hK hv
    have hq_cont : ContinuousOn (qFun t) (omegaCone C) :=
      continuousOn_const.mul (hcomp_t.sub hcomp_0)
    dsimp [μ]
    rw [sphericalDomainMeasure_def]
    exact (hq_cont.aemeasurable (isOpen_omegaCone C).measurableSet).aestronglyMeasurable
  have hq_bound : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, ∀ᵐ v ∂μ, ‖qFun t v‖ ≤ L * B := by
    have hnhds : Metric.closedBall (0 : ℝ) 1 ∩ {0}ᶜ ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one))
        self_mem_nhdsWithin
    filter_upwards [hnhds] with t ⟨ht_ball, ht_ne⟩
    dsimp [μ]
    rw [sphericalDomainMeasure_def, ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    refine Filter.Eventually.of_forall fun v hv ↦ ?_
    have hKt := isCPseudoCone_wulffPerturb hsal hint hK hg t
    have hrK_pos : 0 < pseudoRadialFun K v.1 := pseudoRadialFun_pos_of_mem_omegaCone'' hK hv
    have hrKt_pos : 0 < pseudoRadialFun (wulffPerturb C K g t) v.1 :=
      pseudoRadialFun_pos_of_mem_omegaCone'' hKt hv
    have hdiff_eq :
        G (pseudoRadialFun (wulffPerturb C K g t) v.1) - G (pseudoRadialFun K v.1) =
          Ψ (Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1)) -
            Ψ (Real.log (pseudoRadialFun K v.1)) := by
      dsimp [Ψ]
      rw [Real.exp_log hrKt_pos, Real.exp_log hrK_pos]
    have hlip := hΨ_lip _ (hy_mem t ht_ball hv) _ (hy0_mem hv)
    have hlog_sub := abs_log_pseudoRadialFun_wulffPerturb_sub_le hsal hint hK hg hB t hv
    dsimp [qFun]
    rw [abs_mul, abs_inv, hdiff_eq]
    calc |t|⁻¹ * |Ψ (Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1)) -
            Ψ (Real.log (pseudoRadialFun K v.1))|
        ≤ |t|⁻¹ * (L * |Real.log (pseudoRadialFun (wulffPerturb C K g t) v.1) -
            Real.log (pseudoRadialFun K v.1)|) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
      _ ≤ |t|⁻¹ * (L * (B * |t|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_sub hL_nonneg)
            (inv_nonneg.mpr (abs_nonneg t))
      _ = L * B := by
          have ht_abs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
          field_simp [ht_abs_ne]
  have hbound_int : Integrable (fun _ : Metric.sphere (0 : E) 1 ↦ L * B) μ :=
    integrable_const (L * B)
  have hq_lim : ∀ᵐ v ∂μ, Tendsto (fun t ↦ qFun t v) (nhdsWithin 0 {0}ᶜ) (nhds (limFun v)) := by
    dsimp [μ]
    rw [sphericalDomainMeasure_def, ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    have hnull : (volume : Measure E).toSphere (singularRadialDirs K) = 0 :=
      toSphere_singularRadialDirs_eq_zero hK
    have hae_ns : ∀ᵐ v ∂(volume : Measure E).toSphere, v ∉ singularRadialDirs K := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact hnull
    refine hae_ns.mono fun v hns hv ↦ ?_
    have hcomp_deriv := hasDerivAt_G_pseudoRadialFun_wulffPerturb hsal hint hK hG_c1 hg hv hns
    rw [hasDerivAt_iff_tendsto_slope] at hcomp_deriv
    refine hcomp_deriv.congr fun t ↦ ?_
    dsimp [qFun]
    rw [slope_def_field, wulffPerturb_zero hsal hK g, sub_zero, div_eq_inv_mul]
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L * B)
    hq_meas hq_bound hbound_int hq_lim
  have hslope_eq : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      slope (fun s ↦ radialWeightFunctional G C (wulffPerturb C K g s)) 0 t =
        ∫ v, qFun t v ∂μ := by
    have hnhds : Metric.closedBall (0 : ℝ) 1 ∩ {0}ᶜ ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one))
        self_mem_nhdsWithin
    filter_upwards [hnhds] with t ⟨ht_ball, _⟩
    have hint_t := integrableOn_G_pseudoRadialFun_wulffPerturb hsal hint hK hG_pos hG_c1
      hG_anti hg hB ht_ball
    have hint_0 : IntegrableOn
        (fun v : Metric.sphere (0 : E) 1 ↦ G (pseudoRadialFun K v.1))
        (omegaCone C) (volume : Measure E).toSphere := by
      have h0 := integrableOn_G_pseudoRadialFun_wulffPerturb hsal hint hK hG_pos hG_c1
        hG_anti hg hB (Metric.mem_closedBall_self zero_le_one)
      rwa [wulffPerturb_zero hsal hK g] at h0
    rw [slope_def_field, sub_zero, div_eq_inv_mul, wulffPerturb_zero hsal hK g,
      radialWeightFunctional_def, radialWeightFunctional_def]
    dsimp [μ, qFun]
    rw [sphericalDomainMeasure_def, ← integral_sub hint_t hint_0, ← integral_const_mul]
  have hlim_eq :
      ∫ v, limFun v ∂μ = -∫ u, g u ∂radialMeasure F C K := by
    let F₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).piecewise F 0
    have hF_cont : ContinuousOn F (Set.Ioi 0) :=
      continuousOn_id.neg.mul (hG_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
    have hF₀_meas : Measurable F₀ :=
      hF_cont.measurable_piecewise continuousOn_const isOpen_Ioi.measurableSet
    have hF₀_nonneg : ∀ x ≥ pseudoConeDist K, 0 ≤ F₀ x := fun x hx ↦ by
      have hx_pos : 0 < x := hd_pos.trans_le hx
      dsimp [F₀, F]
      rw [Set.piecewise_eq_of_mem (Set.Ioi (0 : ℝ)) F 0 hx_pos]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hx_pos.le)
        (deriv_nonpos_of_strictAntiOn_Ioi hG_c1 hG_anti hx_pos)
    have hmeas_F : radialMeasure F C K = radialMeasure F₀ C K := by
      rw [radialMeasure_def, radialMeasure_def]
      congr 1
      refine Measure.ext fun s hs ↦ ?_
      rw [radialBaseMeasure_def, radialBaseMeasure_def, withDensity_apply _ hs,
        withDensity_apply _ hs, sphericalDomainMeasure_def, Measure.restrict_restrict hs]
      refine setLIntegral_congr_fun (hs.inter (isOpen_omegaCone C).measurableSet) fun v hv ↦ ?_
      dsimp [F₀]
      rw [Set.piecewise_eq_of_mem (Set.Ioi (0 : ℝ)) F 0
        (pseudoRadialFun_pos_of_mem_omegaCone'' hK hv.2)]
    rw [hmeas_F, integral_radialMeasure_continuousOn hF₀_meas hsal hK hF₀_nonneg hg]
    dsimp [μ, limFun]
    rw [sphericalDomainMeasure_def, integral_neg]
    congr 1
    refine setIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v hv ↦ ?_
    dsimp [F₀]
    rw [Set.piecewise_eq_of_mem (Set.Ioi (0 : ℝ)) F 0
      (pseudoRadialFun_pos_of_mem_omegaCone'' hK hv)]
  rw [hasDerivAt_iff_tendsto_slope, ← hlim_eq]
  exact Tendsto.congr' (EventuallyEq.symm hslope_eq) hdom

/-- **First variation of dual volumes** (`Radial.measures.tex`, Section 4): for $q < 0$,
$K \in ps(C)$, and continuous $g : \mathrm{cl}\,\Omega_{C^\circ} \to \mathbb{R}$,
$\frac{\mathrm{d}}{\mathrm{d}t} \widetilde{V}_q([h_t])\big|_{t=0} =
q \int_{\mathrm{cl}\,\Omega_{C^\circ}} g\,\mathrm{d}\widetilde{C}_q(K, \cdot)$. -/
theorem hasDerivAt_dualVolume_wulffPerturb
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {q : ℝ} (hq : q < 0)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : ContinuousOn g (closure (omegaDualCone C))) :
    HasDerivAt (fun t ↦ dualVolume q C (wulffPerturb C K g t))
      (q * ∫ u, g u ∂dualCurvatureMeasurePC q C K) 0 := by
  have : Nontrivial E := nontrivial_of_isCPseudoCone' hK
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hG_pos : ∀ x > 0, 0 < (fun y : ℝ ↦ y ^ q) x := fun x hx ↦ Real.rpow_pos_of_pos hx q
  have hG_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ q) (Set.Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx
  have hG_anti : StrictAntiOn (fun x : ℝ ↦ x ^ q) (Set.Ioi 0) := fun _ hx _ hy hxy ↦
    Real.rpow_lt_rpow_of_neg hx hxy hq
  have hderiv_eq : ∀ x > 0, -x * deriv (fun y : ℝ ↦ y ^ q) x = |q| * x ^ q := by
    intro x hx
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * x ^ (q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    rw [hd.deriv, abs_of_neg hq]
    calc -x * (q * x ^ (q - 1))
        = (-q) * (x ^ (1 : ℝ) * x ^ (q - 1)) := by rw [Real.rpow_one]; ring
      _ = (-q) * x ^ (1 + (q - 1)) := by rw [← Real.rpow_add hx]
      _ = (-q) * x ^ q := by ring_nf
  have hF_bdd : ∀ a > 0, BddAbove ((fun x ↦ -x * deriv (fun y : ℝ ↦ y ^ q) x) '' Set.Ici a) := by
    intro a ha
    refine ⟨|q| * a ^ q, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hderiv_eq x (ha.trans_le hx)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx hq.le) (abs_nonneg q)
  have hJ := hasDerivAt_radialWeightFunctional_wulffPerturb hsal hint hK hG_pos hG_c1 hG_anti
    hF_bdd hg
  have hmeas_eq :
      radialMeasure (fun x ↦ -x * deriv (fun y : ℝ ↦ y ^ q) x) C K =
        radialMeasure (fun x ↦ |q| * x ^ q) C K := by
    rw [radialMeasure_def, radialMeasure_def]
    congr 1
    refine Measure.ext fun s hs ↦ ?_
    rw [radialBaseMeasure_def, radialBaseMeasure_def, withDensity_apply _ hs,
      withDensity_apply _ hs, sphericalDomainMeasure_def, Measure.restrict_restrict hs]
    refine setLIntegral_congr_fun (hs.inter (isOpen_omegaCone C).measurableSet) fun v hv ↦ ?_
    rw [hderiv_eq _ (pseudoRadialFun_pos_of_mem_omegaCone'' hK hv.2)]
  rw [hmeas_eq, radialMeasure_rpow_eq q C hK, integral_smul_measure,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg q) hn_pos.le)] at hJ
  have hV := hJ.const_mul ((Module.finrank ℝ E : ℝ)⁻¹)
  have hfun_eq :
      (fun t ↦ (Module.finrank ℝ E : ℝ)⁻¹ *
        radialWeightFunctional (fun x ↦ x ^ q) C (wulffPerturb C K g t)) =
      (fun t ↦ dualVolume q C (wulffPerturb C K g t)) := by
    ext t
    rw [radialWeightFunctional_rpow_eq q C, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  rw [hfun_eq] at hV
  convert hV using 1
  rw [abs_of_neg hq, smul_eq_mul]
  field_simp [hn_pos.ne']

end FirstVariation

end Papers.arxiv_2601_06594
