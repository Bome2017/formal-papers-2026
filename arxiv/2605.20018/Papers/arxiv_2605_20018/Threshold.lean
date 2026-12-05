module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20018.Defs
public import PaperLib.Analysis.SpecificLimits.StolzCesaro
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Threshold Condition for Self-Improving and Global Growth Bounds

This module formalizes Section 4.3 (the threshold condition for self-improving growth) and the
Section 1 global vertical growth estimate and sharpness examples from Llorente and Nicolau.
-/

public section

namespace Papers.arxiv_2605_20018

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped Laplacian

/-! ### Section 1: Global vertical growth bound and Bloch growth estimate -/

/-- Vertical derivative bound `|∂_y u(x, t)| ≤ ψ(t) / t` for `u ∈ B_ψ` and `t ∈ (0, 1]`. -/
private lemma abs_partialY_le_div_of_inBClass {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : InBClass ψ u)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    |partialY u x t| ≤ ψ t / t := by
  obtain ⟨h1, hB_all⟩ := (inBClass_iff ψ u).mp hu
  have ht_pos : 0 < t := ht.1
  have hB := hB_all x ht
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hmem : (x, t) ∈ UpperHalfSpaceRd d := (mem_upperHalfSpaceRd).mpr ht_pos
  have hdiff_u : DifferentiableAt ℝ u (x, t) :=
    (h1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero
  have hhas_symm :
      HasFDerivAt (⇑(halfSpaceEquiv d).symm) ((halfSpaceEquiv d).symm :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)
        (halfSpaceEquiv d (x, t)) :=
    (halfSpaceEquiv d).symm.hasFDerivAt
  have hcomp :
      HasFDerivAt (liftHalfSpace u)
        ((fderiv ℝ u (x, t)).comp ((halfSpaceEquiv d).symm :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ))
        (halfSpaceEquiv d (x, t)) := by
    have hdiff_u' : DifferentiableAt ℝ u ((halfSpaceEquiv d).symm (halfSpaceEquiv d (x, t))) := by
      simpa using hdiff_u
    simpa [liftHalfSpace_def, Function.comp_def] using
      hdiff_u'.hasFDerivAt.comp (halfSpaceEquiv d (x, t)) hhas_symm
  have hfderiv :
      fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, t)) =
        (fderiv ℝ u (x, t)).comp ((halfSpaceEquiv d).symm :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ) :=
    hcomp.fderiv
  let v : EuclideanSpace ℝ (Fin (d + 1)) := halfSpaceEquiv d (0, 1)
  have hv_norm : ‖v‖ = 1 := by
    have hv_eq : v = EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [v, halfSpaceEquiv_apply_last]
      · intro j
        simp [v, halfSpaceEquiv_apply_castSucc]
    rw [hv_eq]
    simp [PiLp.norm_single]
  have hval : fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, t)) v = partialY u x t := by
    rw [hfderiv, ContinuousLinearMap.comp_apply, partialY_def]
    simp [v]
  have hle_grad : |partialY u x t| ≤ gradNormHalfSpace u x t := by
    rw [← hval, ← Real.norm_eq_abs, gradNormHalfSpace_def]
    simpa [hv_norm] using
      (fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, t))).le_opNorm v
  rw [le_div_iff₀ ht_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_left hle_grad ht_pos.le).trans hB

/-- **Global vertical bound `(4.5)` (`globalbound`)**: if `u ∈ B_ψ` and `t ↦ ψ(t) / t` is
interval-integrable on `[y, 1]`, then `|u(x, y)| ≤ |u(x, 1)| + ∫ t in y..1, ψ(t) / t` for
`0 < y ≤ 1`. -/
theorem abs_le_abs_one_add_integral_div {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : InBClass ψ u)
    (x : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1)
    (hψ_int : IntervalIntegrable (fun t ↦ ψ t / t) volume y 1) :
    |u (x, y)| ≤ |u (x, 1)| + ∫ t in y..1, ψ t / t := by
  obtain ⟨h1, _⟩ := (inBClass_iff ψ u).mp hu
  have hy_pos : 0 < y := hy.1
  have hy_le : y ≤ 1 := hy.2
  let g : ℝ → ℝ := fun t ↦ u (x, t)
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hcont_fderiv : ContinuousOn (fderiv ℝ u) (UpperHalfSpaceRd d) :=
    h1.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hderiv : ∀ t ∈ uIcc y 1, HasDerivAt g (partialY u x t) t := by
    intro t ht
    rw [uIcc_of_le hy_le] at ht
    have ht_pos : 0 < t := hy_pos.trans_le ht.1
    have hmem : (x, t) ∈ UpperHalfSpaceRd d := (mem_upperHalfSpaceRd).mpr ht_pos
    have hdiff_u : DifferentiableAt ℝ u (x, t) :=
      (h1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp : HasDerivAt g (fderiv ℝ u (x, t) (0, 1)) t :=
      hdiff_u.hasFDerivAt.comp_hasDerivAt t hline
    rwa [partialY_def]
  have hcont_deriv : ContinuousOn (partialY u x) (uIcc y 1) := by
    rw [uIcc_of_le hy_le]
    have hmap : MapsTo (fun t : ℝ ↦ (x, t)) (Icc y 1) (UpperHalfSpaceRd d) := fun t ht ↦
      (mem_upperHalfSpaceRd).mpr (hy_pos.trans_le ht.1)
    have hcont_pair : ContinuousOn (fun t : ℝ ↦ (x, t)) (Icc y 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hcomp_fderiv : ContinuousOn (fun t : ℝ ↦ fderiv ℝ u (x, t)) (Icc y 1) :=
      hcont_fderiv.comp hcont_pair hmap
    have hclm : ContinuousOn (fun t : ℝ ↦ fderiv ℝ u (x, t) (0, 1)) (Icc y 1) :=
      hcomp_fderiv.clm_apply continuousOn_const
    exact hclm.congr fun t _ ↦ partialY_def u x t
  have hint_deriv : IntervalIntegrable (partialY u x) volume y 1 :=
    hcont_deriv.intervalIntegrable
  have hftc : ∫ t in y..1, partialY u x t = u (x, 1) - u (x, y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
  have hint_abs : IntervalIntegrable (fun t ↦ |partialY u x t|) volume y 1 :=
    hint_deriv.abs
  have hmono : ∫ t in y..1, |partialY u x t| ≤ ∫ t in y..1, ψ t / t := by
    refine intervalIntegral.integral_mono_on hy_le hint_abs hψ_int fun t ht ↦ ?_
    exact abs_partialY_le_div_of_inBClass hu x ⟨hy_pos.trans_le ht.1, ht.2⟩
  have habs_sub : |u (x, y)| - |u (x, 1)| ≤ |u (x, 1) - u (x, y)| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub (u (x, y)) (u (x, 1))
  have habs_int : |u (x, 1) - u (x, y)| ≤ ∫ t in y..1, |partialY u x t| := by
    rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hy_le
  linarith

/-- **Bloch global estimate (`main.tex` L186–188)**: if `u ∈ B_B` for a constant `B`,
then `limsup_{y → 0⁺} |u(x, y)| / log(1/y) ≤ B` and eventually `|u(x, y)| / log(1/y) ≤ B + ε`. -/
theorem tendsto_limsup_div_log_le_of_bloch {d : ℕ} {B : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBClass (fun _ ↦ B) u) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.limsup (fun y ↦ ((|u (x, y)| / Real.log (1 / y) : ℝ) : EReal)) (𝓝[>] 0) ≤
        (B : EReal) ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝[>] 0, |u (x, y)| / Real.log (1 / y) ≤ B + ε := by
  have hpoint : ∀ y ∈ Ioo (0 : ℝ) 1,
      |u (x, y)| / Real.log (1 / y) ≤ B + |u (x, 1)| / Real.log (1 / y) := by
    intro y hy
    have hlog_pos : 0 < Real.log (1 / y) := by
      rw [one_div, Real.log_inv, neg_pos]
      exact Real.log_neg hy.1 hy.2
    have h0 : (0 : ℝ) ∉ uIcc y 1 := by
      rw [uIcc_of_le hy.2.le]
      exact fun h ↦ hy.1.not_ge h.1
    have hB_int : IntervalIntegrable (fun t : ℝ ↦ B / t) volume y 1 := by
      simpa only [div_eq_mul_inv] using (intervalIntegral.intervalIntegrable_inv
        (fun t ht htz ↦ h0 (htz ▸ ht)) continuousOn_id).const_mul B
    have hbound := abs_le_abs_one_add_integral_div hu x ⟨hy.1, hy.2.le⟩ hB_int
    have hint : ∫ t in y..1, B / t = B * Real.log (1 / y) := by
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul, integral_inv h0]
      simp [one_div]
    rw [hint] at hbound
    rw [div_le_iff₀ hlog_pos]
    calc
      |u (x, y)| ≤ |u (x, 1)| + B * Real.log (1 / y) := hbound
      _ = (B + |u (x, 1)| / Real.log (1 / y)) * Real.log (1 / y) := by
        field_simp [hlog_pos.ne']
        ring
  have hlog_top : Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun y : ℝ ↦ y⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hcomp := Real.tendsto_log_atTop.comp hinv
    refine hcomp.congr fun y ↦ ?_
    simp [one_div]
  have herr_zero : Tendsto (fun y : ℝ ↦ |u (x, 1)| / Real.log (1 / y)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hev : ∀ ε > 0, ∀ᶠ y in 𝓝[>] 0, |u (x, y)| / Real.log (1 / y) ≤ B + ε := by
    intro ε hε
    have hIoo : ∀ᶠ y in 𝓝[>] 0, y ∈ Ioo (0 : ℝ) 1 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_lt_nhds zero_lt_one] with y hy1 hy0
      exact ⟨hy0, hy1⟩
    have herr_lt : ∀ᶠ y in 𝓝[>] 0, |u (x, 1)| / Real.log (1 / y) < ε :=
      herr_zero.eventually (gt_mem_nhds hε)
    filter_upwards [hIoo, herr_lt] with y hy hlt
    exact (hpoint y hy).trans (by linarith)
  refine ⟨?_, hev⟩
  rw [Filter.limsup_le_iff (by isBoundedDefault) (by isBoundedDefault)]
  intro z hz
  obtain ⟨r, hBr, hrz⟩ := EReal.exists_between_coe_real hz
  have hBr' : B < r := EReal.coe_lt_coe_iff.mp hBr
  have hev_r : ∀ᶠ y in 𝓝[>] 0, |u (x, y)| / Real.log (1 / y) ≤ B + (r - B) :=
    hev (r - B) (sub_pos.mpr hBr')
  filter_upwards [hev_r] with y hy
  have hy' : ((|u (x, y)| / Real.log (1 / y) : ℝ) : EReal) ≤ (r : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith)
  exact hy'.trans_lt hrz

/-! ### Section 4.3: Discrete Threshold Lemma (Lemma 4.3) -/

private noncomputable def discE2 : ℝ := Real.exp (Real.exp 2)
private noncomputable def discH (x : ℝ) : ℝ := x / Real.log (Real.log x)
private noncomputable def discG (x : ℝ) : ℝ := x ^ 2 / Real.log (Real.log x)

private lemma discE2_props {x : ℝ} (hx : discE2 ≤ x) :
    0 < x ∧ 1 < Real.log x ∧ 2 ≤ Real.log (Real.log x) := by
  have hlogx : Real.exp 2 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hx
  have h1x : 1 < Real.log x := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hlogx
  have hlog2 : 2 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogx
  exact ⟨(Real.exp_pos _).trans_le hx, h1x, hlog2⟩

private lemma hasDerivAt_discH {x : ℝ} (hx : discE2 ≤ x) :
    HasDerivAt discH
      ((Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2) x := by
  obtain ⟨hx0, h1x, hlog2⟩ := discE2_props hx
  have hll : HasDerivAt (fun t ↦ Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
    (Real.hasDerivAt_log (zero_lt_one.trans h1x).ne').comp x (Real.hasDerivAt_log hx0.ne')
  refine ((hasDerivAt_id x).div hll (by linarith)).congr_deriv ?_
  dsimp only [id_eq]; field_simp [hx0.ne']

private lemma deriv_discH_ge {x : ℝ} (hx : discE2 ≤ x) :
    (2 * Real.log (Real.log x))⁻¹ ≤
      (Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2 := by
  obtain ⟨_, h1x, hlog2⟩ := discE2_props hx
  have hinv_lt : (Real.log x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1x
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  calc (2 * Real.log (Real.log x))⁻¹
      = ((1 / 2 : ℝ) * Real.log (Real.log x)) / Real.log (Real.log x) ^ 2 := by
        field_simp [hll_pos.ne']
    _ ≤ (Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma strictMonoOn_discH : StrictMonoOn discH (Ici discE2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici discE2)
    (fun x hx ↦ (hasDerivAt_discH hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_discH hx.le).deriv]
  obtain ⟨_, _, hlog2⟩ := discE2_props hx.le
  exact lt_of_lt_of_le (by positivity) (deriv_discH_ge hx.le)

private lemma hasDerivAt_discG {x : ℝ} (hx : discE2 ≤ x) :
    HasDerivAt discG
      (x * (2 * Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2) x := by
  obtain ⟨hx0, h1x, hlog2⟩ := discE2_props hx
  have hll : HasDerivAt (fun t ↦ Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
    (Real.hasDerivAt_log (zero_lt_one.trans h1x).ne').comp x (Real.hasDerivAt_log hx0.ne')
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  refine (hsq.div hll (by linarith)).congr_deriv ?_
  field_simp [hx0.ne']

private lemma deriv_discG_ge_discH {x : ℝ} (hx : discE2 ≤ x) :
    discH x ≤ x * (2 * Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2 := by
  obtain ⟨hx0, h1x, hlog2⟩ := discE2_props hx
  have hinv_lt : (Real.log x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1x
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  calc discH x = x * Real.log (Real.log x) / Real.log (Real.log x) ^ 2 := by
        rw [discH]; field_simp [hll_pos.ne']
    _ ≤ x * (2 * Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hx0.le) (sq_nonneg _)

private lemma strictMonoOn_discG : StrictMonoOn discG (Ici discE2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici discE2)
    (fun x hx ↦ (hasDerivAt_discG hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_discG hx.le).deriv]
  obtain ⟨hx0, _, hlog2⟩ := discE2_props hx.le
  exact lt_of_lt_of_le (div_pos hx0 (by linarith)) (deriv_discG_ge_discH hx.le)

private lemma eventually_log_le_rpow {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound zero_lt_one, eventually_ge_atTop 1]
    with x hbx hx1
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) _)] using hbx

private lemma tendsto_discH_atTop : Tendsto discH atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop discE2,
    eventually_log_le_rpow (by norm_num : (0 : ℝ) < 1 / 2)]
    with x hxE hbx
  obtain ⟨hx0, h1x, hlog2⟩ := discE2_props hxE
  have hll_le : Real.log (Real.log x) ≤ x ^ (1 / 2 : ℝ) :=
    ((Real.log_le_sub_one_of_pos (zero_lt_one.trans h1x)).trans (by linarith)).trans hbx
  have hsq : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
  calc x ^ (1 / 2 : ℝ) = x / x ^ (1 / 2 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hx0 _).ne', hsq]
    _ ≤ x / Real.log (Real.log x) := div_le_div_of_nonneg_left hx0.le (by linarith) hll_le

private lemma tendsto_discG_atTop : Tendsto discG atTop atTop := by
  refine (tendsto_id.atTop_mul_atTop₀ tendsto_discH_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
  simp [discG, discH, pow_two, mul_div_assoc']

private lemma tendsto_nat_div_log_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have h : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_log_le_rpow (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_gt_atTop (1 : ℝ)] with x hbx hx1
    have hsq : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add (zero_lt_one.trans hx1)]; norm_num
    rw [le_div_iff₀ (Real.log_pos hx1)]
    exact (mul_le_mul_of_nonneg_left hbx (Real.rpow_nonneg (zero_le_one.trans hx1.le) _)).trans_eq
      hsq
  exact h.comp tendsto_natCast_atTop_atTop

private lemma disc_lam_bounds {a : ℕ → ℝ} {C : ℝ} (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_mono_doub : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ a (n + 1) ≤ C * a n)
    {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (a k / a (k - 1) - 1) ∧ (a k / a (k - 1) - 1) ≤ C - 1 := by
  obtain ⟨hm, hd⟩ := ha_mono_doub (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hm hd
  exact ⟨by linarith [(one_le_div (ha_pos (k - 1))).mpr hm],
    by linarith [(div_le_iff₀ (ha_pos (k - 1))).mpr hd]⟩

private lemma disc_lam_log_zero {a : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_mono_doub : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ a (n + 1) ≤ C * a n)
    (ha_concav : ∀ n : ℕ, 1 ≤ n → a (n + 1) * a (n - 1) ≤ a n ^ 2)
    (h_thresh : Tendsto (fun n : ℕ ↦ Real.log (a n) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (a n / a (n - 1) - 1) * Real.log (n : ℝ)) atTop (𝓝 0) := by
  let lam : ℕ → ℝ := fun k ↦ a k / a (k - 1) - 1
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hlam_anti : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → lam n ≤ lam m := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hmk ih =>
      have hdiv : a (k + 1) / a k ≤ a k / a (k - 1) := by
        rw [div_le_div_iff₀ (ha_pos k) (ha_pos (k - 1))]
        simpa [sq] using ha_concav k (hm.trans hmk)
      exact (show lam (k + 1) ≤ lam k by dsimp [lam]; linarith).trans ih
  have hsum_lam_le : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 2 n, lam k) ≤ C * (Real.log (a n) - Real.log (a 1)) := by
    intro n hn
    have htelescope : ∑ k ∈ Finset.Icc 2 n, (Real.log (a k) - Real.log (a (k - 1))) =
        Real.log (a n) - Real.log (a 1) := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
    have hsum1 : ∑ k ∈ Finset.Icc 2 n, lam k / C ≤
        ∑ k ∈ Finset.Icc 2 n, (Real.log (a k) - Real.log (a (k - 1))) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨h0, hC1⟩ := disc_lam_bounds ha_pos ha_mono_doub (Finset.mem_Icc.mp hk).1
      have h1lam : 1 + lam k = a k / a (k - 1) := by dsimp [lam]; ring
      have h1p : 0 < 1 + lam k := by linarith
      have hfrac : lam k / C ≤ 1 - (1 + lam k)⁻¹ := by
        rw [show 1 - (1 + lam k)⁻¹ = lam k / (1 + lam k) by field_simp [h1p.ne']; ring]
        exact div_le_div_of_nonneg_left h0 h1p (by linarith)
      exact (hfrac.trans (Real.one_sub_inv_le_log_of_pos h1p)).trans_eq
        (by rw [h1lam, Real.log_div (ha_pos k).ne' (ha_pos (k - 1)).ne'])
    rw [← Finset.sum_div, htelescope, div_le_iff₀ hC_pos, mul_comm] at hsum1
    exact hsum1
  have hlam_sum_o : Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 2 n, lam k) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun n : ℕ ↦ C * ((Real.log (a n) - Real.log (a 1)) / ((n : ℝ) / Real.log (n : ℝ))))
        atTop (𝓝 0) := by
      have ha1 := tendsto_const_nhds (x := Real.log (a 1)).div_atTop tendsto_nat_div_log_atTop
      simpa only [sub_div, sub_zero, mul_zero] using (h_thresh.sub ha1).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      refine div_nonneg (Finset.sum_nonneg fun k hk ↦ ?_)
        (div_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      exact (disc_lam_bounds ha_pos ha_mono_doub (Finset.mem_Icc.mp hk).1).1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (hsum_lam_le n (by omega))
        (div_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  have hprod : Tendsto (fun n : ℕ ↦
      ((∑ k ∈ Finset.Icc 2 n, lam k) / ((n : ℝ) / Real.log (n : ℝ))) *
        ((n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hinv := tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop
      have h1sub : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).inv₀ (by norm_num)
      refine h1sub.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    simpa only [mul_one, zero_mul] using hlam_sum_o.mul hratio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (disc_lam_bounds ha_pos ha_mono_doub hn).1 (Real.log_nonneg (by linarith))
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hsum_lb : ((n : ℝ) - 1) * lam n ≤ ∑ k ∈ Finset.Icc 2 n, lam k := by
      have hcard : ((Finset.Icc 2 n).card : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      exact hlam_anti (by omega) (Finset.mem_Icc.mp hk).2
    have hrew : ((∑ k ∈ Finset.Icc 2 n, lam k) / ((n : ℝ) / Real.log (n : ℝ))) *
        ((n : ℝ) / ((n : ℝ) - 1)) =
        ((∑ k ∈ Finset.Icc 2 n, lam k) / ((n : ℝ) - 1)) * Real.log (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0, hn1_pos.ne', hlog_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hn1_pos).mpr (by linarith)) hlog_pos.le

private lemma disc_sum_props {a : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C) (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_mono_doub : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ a (n + 1) ≤ C * a n) :
    let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k
    StrictMono S ∧ Tendsto S atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, Real.log (Real.log (S n)) ≤ 2 * Real.log (n : ℝ)) := by
  intro S
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have ha_ge : ∀ k : ℕ, 1 ≤ k → a 1 ≤ a k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (ha_mono_doub m hm).1
  have ha_le : ∀ k : ℕ, 1 ≤ k → a k ≤ C ^ (k - 1) * a 1 := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      calc a (m + 1) ≤ C * a m := (ha_mono_doub m hm).2
        _ ≤ C * (C ^ (m - 1) * a 1) := mul_le_mul_of_nonneg_left ih hC_pos.le
        _ = C ^ m * a 1 := by rw [← mul_assoc, ← pow_succ', show m - 1 + 1 = m by omega]
  have hS_mono : StrictMono S := strictMono_nat_of_lt_succ fun n ↦ by
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp [S]; rw [hIcc, Finset.sum_insert (by simp)]; linarith [ha_pos (n + 1)]
  have hS_top : Tendsto S atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const (ha_pos 1))
    filter_upwards [eventually_ge_atTop 1] with n _
    calc (n : ℝ) * a 1 = ∑ _ ∈ Finset.Icc 1 n, a 1 := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, a k := Finset.sum_le_sum fun k hk ↦ ha_ge k (Finset.mem_Icc.mp hk).1
  have hloglogS : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (S n)) ≤ 2 * Real.log (n : ℝ) := by
    let M : ℝ := 2 + Real.log C + |Real.log (a 1)|
    have hM1 : 1 ≤ M := by linarith [Real.log_nonneg hC, abs_nonneg (Real.log (a 1))]
    filter_upwards [hS_top.eventually_ge_atTop discE2, eventually_ge_atTop (max 2 (Nat.ceil M + 1))]
      with n hSn hn
    obtain ⟨hSn_pos, hSn_l1, _⟩ := discE2_props hSn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnM : Nat.ceil M + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hS_ub : S n ≤ (n : ℝ) * C ^ n * a 1 := by
      calc S n ≤ ∑ _ ∈ Finset.Icc 1 n, C ^ n * a 1 := Finset.sum_le_sum fun k hk ↦ by
            have hk' := Finset.mem_Icc.mp hk
            exact (ha_le k hk'.1).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hC (by omega)) (ha_pos 1).le)
        _ = (n : ℝ) * C ^ n * a 1 := by simp [nsmul_eq_mul, mul_assoc]
    have hlogS_le : Real.log (S n) ≤ M * (n : ℝ) := by
      have hlog_le := Real.log_le_log hSn_pos hS_ub
      rw [Real.log_mul (mul_pos hn_pos (pow_pos hC_pos n)).ne' (ha_pos 1).ne',
        Real.log_mul hn_pos.ne' (pow_pos hC_pos n).ne', Real.log_pow] at hlog_le
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have h2 : Real.log (a 1) ≤ (n : ℝ) * |Real.log (a 1)| :=
        (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _)
          (by exact_mod_cast (by omega : 1 ≤ n)))
      nlinarith [Real.log_nonneg hC]
    have hM_le_n : M ≤ (n : ℝ) :=
      (Nat.le_ceil M).trans (by exact_mod_cast (by omega : Nat.ceil M ≤ n))
    calc Real.log (Real.log (S n))
        ≤ Real.log (M * (n : ℝ)) := Real.log_le_log (zero_lt_one.trans hSn_l1) hlogS_le
      _ = Real.log M + Real.log (n : ℝ) := Real.log_mul (by linarith) hn_pos.ne'
      _ ≤ 2 * Real.log (n : ℝ) := by linarith [Real.log_le_log (by linarith) hM_le_n]
  exact ⟨hS_mono, hS_top, hloglogS⟩

private lemma disc_Icc_succ (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (m + 1), f k) - (∑ k ∈ Finset.Icc 1 m, f k) = f (m + 1) := by
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; ring

private lemma disc_ratio_aS {a : ℕ → ℝ} {C : ℝ} (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_mono_doub : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ a (n + 1) ≤ C * a n)
    (hlam_log_zero : Tendsto (fun n : ℕ ↦ (a n / a (n - 1) - 1) * Real.log (n : ℝ)) atTop (𝓝 0))
    {N : ℕ} (hN : ∀ b : ℕ, N ≤ b → discE2 ≤ ∑ k ∈ Finset.Icc 1 b, a k)
    (hS_mono : StrictMono fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k)
    (hS_top : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop)
    (hllS : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (∑ k ∈ Finset.Icc 1 n, a k)) ≤ 2 * Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ a n / discH (∑ k ∈ Finset.Icc 1 n, a k)) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k
  let lam : ℕ → ℝ := fun k ↦ a k / a (k - 1) - 1
  rw [← tendsto_add_atTop_iff_nat N]
  have hb_mono : StrictMono (fun n : ℕ ↦ discH (S (n + N))) := fun m n hmn ↦
    strictMonoOn_discH (hN _ (Nat.le_add_left N m)) (hN _ (Nat.le_add_left N n))
      (hS_mono (by omega))
  have hb_top : Tendsto (fun n : ℕ ↦ discH (S (n + N))) atTop atTop :=
    tendsto_discH_atTop.comp ((tendsto_add_atTop_iff_nat N).mpr hS_top)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hllS
  have hstolz : Tendsto (fun n : ℕ ↦
      (discH (S (n + 1 + N)) - discH (S (n + N)))⁻¹ • (a (n + 1 + N) - a (n + N)))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦
        4 * (lam (n + 1 + N) * Real.log ((n + 1 + N : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hsh : Tendsto (fun n : ℕ ↦ lam (n + 1 + N) * Real.log ((n + 1 + N : ℕ) : ℝ))
          atTop (𝓝 0) := by
        simpa only [add_assoc] using (tendsto_add_atTop_iff_nat (1 + N)).mpr hlam_log_zero
      simpa only [mul_zero] using hsh.const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hdb := sub_pos.mpr (hb_mono (Nat.lt_succ_self n))
      have hma : a (n + N) ≤ a (n + 1 + N) := by
        simpa only [add_assoc, add_comm 1 N] using (ha_mono_doub (n + N) (by omega)).1
      rw [smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr hdb.le) (sub_nonneg.mpr hma)
    · filter_upwards [eventually_ge_atTop (max 1 M)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 M) hn
      have hll_ub := hM (n + 1 + N) (le_trans (le_max_right 1 M) (by omega))
      have hSn := hN (n + N) (Nat.le_add_left N n)
      have hSn1 := hN (n + 1 + N) (by omega)
      have hlt : S (n + N) < S (n + 1 + N) := hS_mono (by omega)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope discH
        (fun x ↦ (Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2) hlt
        (fun x hx ↦ (hasDerivAt_discH (hSn.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hasDerivAt_discH (hSn.trans hx.1.le))
      have hc_ge : discE2 ≤ c := hSn.trans hc.1.le
      have hderiv := deriv_discH_ge hc_ge
      rw [hslope, show S (n + 1 + N) - S (n + N) = a (n + 1 + N) by
        simpa only [add_assoc, add_comm 1 N] using disc_Icc_succ a (n + N)] at hderiv
      obtain ⟨_, hc1, _⟩ := discE2_props hc_ge
      obtain ⟨_, _, hSlog2⟩ := discE2_props hSn1
      have hll_mono : Real.log (Real.log c) ≤ Real.log (Real.log (S (n + 1 + N))) :=
        Real.log_le_log (zero_lt_one.trans hc1)
          (Real.log_le_log ((Real.exp_pos _).trans_le hc_ge) hc.2.le)
      have hinv_le := (inv_anti₀ (by linarith)
        (mul_le_mul_of_nonneg_left hll_mono (by norm_num))).trans hderiv
      have ha1 := ha_pos (n + 1 + N)
      have hdb := sub_pos.mpr (hb_mono (Nat.lt_succ_self n))
      have hinv_H : (discH (S (n + 1 + N)) - discH (S (n + N)))⁻¹ ≤
          2 * Real.log (Real.log (S (n + 1 + N))) / a (n + 1 + N) := by
        rw [le_div_iff₀ ha1, inv_mul_le_iff₀ hdb]
        have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity :
          0 ≤ 2 * Real.log (Real.log (S (n + 1 + N))) * a (n + 1 + N))
        have hll_pos : 0 < Real.log (Real.log (S (n + 1 + N))) := by linarith
        have he1 : 2 * Real.log (Real.log (S (n + 1 + N))) * a (n + 1 + N) *
            (2 * Real.log (Real.log (S (n + 1 + N))))⁻¹ = a (n + 1 + N) := by
          field_simp [hll_pos.ne']
        have he2 : 2 * Real.log (Real.log (S (n + 1 + N))) * a (n + 1 + N) *
            ((discH (S (n + 1 + N)) - discH (S (n + N))) / a (n + 1 + N)) =
            (discH (S (n + 1 + N)) - discH (S (n + N))) *
              (2 * Real.log (Real.log (S (n + 1 + N)))) := by field_simp [ha1.ne']
        linarith
      have hdiff_a : 0 ≤ a (n + 1 + N) - a (n + N) :=
        sub_nonneg.mpr (by
          simpa only [add_assoc, add_comm 1 N] using (ha_mono_doub (n + N) (by omega)).1)
      have hlam_ge := (disc_lam_bounds ha_pos ha_mono_doub (by omega : 2 ≤ n + 1 + N)).1
      have hratio_lam : (a (n + 1 + N) - a (n + N)) / a (n + 1 + N) ≤ lam (n + 1 + N) := by
        rw [show (a (n + 1 + N) - a (n + N)) / a (n + 1 + N) =
            lam (n + 1 + N) / (1 + lam (n + 1 + N)) by
          dsimp [lam]; rw [show n + 1 + N - 1 = n + N by omega]
          field_simp [ha1.ne', (ha_pos (n + N)).ne']; ring]
        exact div_le_self hlam_ge (by linarith)
      rw [smul_eq_mul]
      calc (discH (S (n + 1 + N)) - discH (S (n + N)))⁻¹ * (a (n + 1 + N) - a (n + N))
          ≤ (2 * Real.log (Real.log (S (n + 1 + N))) / a (n + 1 + N)) *
              (a (n + 1 + N) - a (n + N)) := mul_le_mul_of_nonneg_right hinv_H hdiff_a
        _ = 2 * Real.log (Real.log (S (n + 1 + N))) *
              ((a (n + 1 + N) - a (n + N)) / a (n + 1 + N)) := by ring
        _ ≤ 2 * (2 * Real.log ((n + 1 + N : ℕ) : ℝ)) * lam (n + 1 + N) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hll_ub (by norm_num)) hratio_lam
              (div_nonneg hdiff_a ha1.le) (by positivity)
        _ = 4 * (lam (n + 1 + N) * Real.log ((n + 1 + N : ℕ) : ℝ)) := by ring
  refine (Filter.tendsto_stolz_cesaro_atTop (b := fun n ↦ discH (S (n + N)))
    (a := fun n ↦ a (n + N)) hb_mono hb_top hstolz).congr fun n ↦ ?_
  simp only [smul_eq_mul, div_eq_inv_mul, S]

private lemma disc_ratio_TG {a : ℕ → ℝ} {C : ℝ} (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_mono_doub : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ a (n + 1) ≤ C * a n)
    {N : ℕ} (hN : ∀ b : ℕ, N ≤ b → discE2 ≤ ∑ k ∈ Finset.Icc 1 b, a k)
    (hS_mono : StrictMono fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k)
    (hS_top : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop)
    (hratio_aS : Tendsto (fun n : ℕ ↦ a n / discH (∑ k ∈ Finset.Icc 1 n, a k)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, a k ^ 2) / discG (∑ k ∈ Finset.Icc 1 n, a k))
      atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k
  let T : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k ^ 2
  rw [← tendsto_add_atTop_iff_nat N]
  have hb_mono : StrictMono (fun n : ℕ ↦ discG (S (n + N))) := fun m n hmn ↦
    strictMonoOn_discG (hN _ (Nat.le_add_left N m)) (hN _ (Nat.le_add_left N n))
      (hS_mono (by omega))
  have hb_top : Tendsto (fun n : ℕ ↦ discG (S (n + N))) atTop atTop :=
    tendsto_discG_atTop.comp ((tendsto_add_atTop_iff_nat N).mpr hS_top)
  have hstolz : Tendsto (fun n : ℕ ↦
      (discG (S (n + 1 + N)) - discG (S (n + N)))⁻¹ • (T (n + 1 + N) - T (n + N)))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ C * (a (n + N) / discH (S (n + N)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_add_atTop_iff_nat N).mpr hratio_aS).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hdb := sub_pos.mpr (hb_mono (Nat.lt_succ_self n))
      have hdT : T (n + 1 + N) - T (n + N) = a (n + 1 + N) ^ 2 := by
        simpa only [add_assoc, add_comm 1 N] using disc_Icc_succ (fun k ↦ a k ^ 2) (n + N)
      rw [smul_eq_mul, hdT]; exact mul_nonneg (inv_nonneg.mpr hdb.le) (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hSn := hN (n + N) (Nat.le_add_left N n)
      have hlt : S (n + N) < S (n + 1 + N) := hS_mono (by omega)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope discG
        (fun x ↦ x * (2 * Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2) hlt
        (fun x hx ↦ (hasDerivAt_discG (hSn.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hasDerivAt_discG (hSn.trans hx.1.le))
      have hc_ge : discE2 ≤ c := hSn.trans hc.1.le
      have hderiv := ((strictMonoOn_discH.le_iff_le hSn hc_ge).mpr hc.1.le).trans
        (deriv_discG_ge_discH hc_ge)
      rw [hslope, show S (n + 1 + N) - S (n + N) = a (n + 1 + N) by
        simpa only [add_assoc, add_comm 1 N] using disc_Icc_succ a (n + N)] at hderiv
      obtain ⟨hSn_pos, _, hSn_log2⟩ := discE2_props hSn
      have hHS_pos : 0 < discH (S (n + N)) := div_pos hSn_pos (by linarith)
      have ha1 := ha_pos (n + 1 + N)
      have hdG := sub_pos.mpr (hb_mono (Nat.lt_succ_self n))
      have h1 : a (n + 1 + N) * discH (S (n + N)) ≤ discG (S (n + 1 + N)) - discG (S (n + N)) := by
        simpa only [mul_div_cancel₀ _ ha1.ne'] using mul_le_mul_of_nonneg_left hderiv ha1.le
      have hinv_G : (discG (S (n + 1 + N)) - discG (S (n + N)))⁻¹ * a (n + 1 + N) ^ 2 ≤
          a (n + 1 + N) / discH (S (n + N)) := by
        rw [le_div_iff₀ hHS_pos]
        calc (discG (S (n + 1 + N)) - discG (S (n + N)))⁻¹ * a (n + 1 + N) ^ 2 * discH (S (n + N))
            = (discG (S (n + 1 + N)) - discG (S (n + N)))⁻¹ * a (n + 1 + N) *
                (a (n + 1 + N) * discH (S (n + N))) := by ring
          _ ≤ (discG (S (n + 1 + N)) - discG (S (n + N)))⁻¹ * a (n + 1 + N) *
                (discG (S (n + 1 + N)) - discG (S (n + N))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = a (n + 1 + N) := by field_simp [hdG.ne']
      have ha_doub : a (n + 1 + N) ≤ C * a (n + N) := by
        simpa only [add_assoc, add_comm 1 N] using (ha_mono_doub (n + N) (by omega)).2
      rw [smul_eq_mul, show T (n + 1 + N) - T (n + N) = a (n + 1 + N) ^ 2 by
        simpa only [add_assoc, add_comm 1 N] using disc_Icc_succ (fun k ↦ a k ^ 2) (n + N)]
      exact hinv_G.trans (by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right ha_doub hHS_pos.le)
  refine (Filter.tendsto_stolz_cesaro_atTop (b := fun n ↦ discG (S (n + N)))
    (a := fun n ↦ T (n + N)) hb_mono hb_top hstolz).congr fun n ↦ ?_
  simp only [smul_eq_mul, div_eq_inv_mul, S, T]

/-- **Lemma 4.3 (`discrete`, `main.tex` L740–800)**: discrete threshold criterion for the
self-improving LIL bound on positive sequences `a : ℕ → ℝ`. -/
theorem tendsto_discrete_threshold (a : ℕ → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_mono_doub : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ a (n + 1) ≤ C * a n)
    (ha_concav : ∀ n : ℕ, 1 ≤ n → a (n + 1) * a (n - 1) ≤ a n ^ 2)
    (h_thresh : Tendsto (fun n : ℕ ↦ Real.log (a n) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt ((∑ k ∈ Finset.Icc 1 n, a k ^ 2) *
        Real.log (Real.log (∑ k ∈ Finset.Icc 1 n, a k ^ 2))) /
      (∑ k ∈ Finset.Icc 1 n, a k)) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k
  let T : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k ^ 2
  have hlam := disc_lam_log_zero hC ha_pos ha_mono_doub ha_concav h_thresh
  obtain ⟨hS_mono, hS_top, hllS⟩ := disc_sum_props hC ha_pos ha_mono_doub
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hS_top.eventually_ge_atTop discE2)
  have hratio_aS := disc_ratio_aS ha_pos ha_mono_doub hlam hN hS_mono hS_top hllS
  have hratio_TG := disc_ratio_TG ha_pos ha_mono_doub hN hS_mono hS_top hratio_aS
  have hT_top : Tendsto T atTop atTop := by
    have ha_ge : ∀ k : ℕ, 1 ≤ k → a 1 ≤ a k := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact ih.trans (ha_mono_doub m hm).1
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos (ha_pos 1)))
    filter_upwards [eventually_ge_atTop 1] with n _
    calc (n : ℝ) * a 1 ^ 2 = ∑ _ ∈ Finset.Icc 1 n, a 1 ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, a k ^ 2 := Finset.sum_le_sum fun k hk ↦
          pow_le_pow_left₀ (ha_pos 1).le (ha_ge k (Finset.mem_Icc.mp hk).1) 2
  have hT_le_S2 : ∀ n : ℕ, T n ≤ S n ^ 2 := fun n ↦ by
    calc T n = ∑ k ∈ Finset.Icc 1 n, a k * a k := by simp [T, sq]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, a k * S n := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ (ha_pos j).le) hk)
            (ha_pos k).le
      _ = S n ^ 2 := by rw [← Finset.sum_mul, ← sq]
  have hsq_zero : Tendsto (fun n : ℕ ↦ T n * Real.log (Real.log (T n)) / S n ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hratio_TG.const_mul 2) ?_ ?_
    · filter_upwards [hT_top.eventually_ge_atTop discE2] with n hTn
      obtain ⟨hTn_pos, _, hTn_ll⟩ := discE2_props hTn
      exact div_nonneg (mul_nonneg hTn_pos.le (by linarith)) (sq_nonneg _)
    · filter_upwards [hT_top.eventually_ge_atTop discE2, hS_top.eventually_ge_atTop discE2]
        with n hTn hSn
      obtain ⟨hTn_pos, hTn_l1, _⟩ := discE2_props hTn
      obtain ⟨hSn_pos, hSn_l1, hSn_ll⟩ := discE2_props hSn
      have hlogT : Real.log (T n) ≤ 2 * Real.log (S n) := by
        simpa [Real.log_pow] using Real.log_le_log hTn_pos (hT_le_S2 n)
      have hllT : Real.log (Real.log (T n)) ≤ 2 * Real.log (Real.log (S n)) := by
        have hlog2 : Real.log 2 ≤ 2 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        calc Real.log (Real.log (T n)) ≤ Real.log (2 * Real.log (S n)) :=
              Real.log_le_log (zero_lt_one.trans hTn_l1) hlogT
          _ = Real.log 2 + Real.log (Real.log (S n)) :=
              Real.log_mul (by norm_num) (zero_lt_one.trans hSn_l1).ne'
          _ ≤ 2 * Real.log (Real.log (S n)) := by linarith
      rw [show 2 * (T n / discG (S n)) = (2 * (T n * Real.log (Real.log (S n)))) / S n ^ 2 by
        simp only [discG]
        field_simp [hSn_pos.ne', (show Real.log (Real.log (S n)) ≠ 0 by linarith)]]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hllT hTn_pos.le).trans_eq (by ring)) (sq_nonneg _)
  refine (show Tendsto (fun n : ℕ ↦ Real.sqrt (T n * Real.log (Real.log (T n)) / S n ^ 2))
      atTop (𝓝 0) by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero).congr' ?_
  filter_upwards [hS_top.eventually_gt_atTop 0] with n hSn
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hSn.le]

/-! ### Section 4.3: Continuous Threshold Theorem (Theorem 4.1) and Remark 4.1 Witness -/

private lemma dyadic_integral_bounds {ψ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hψ : IsNonincreasingGauge ψ) (hD : HasDoublingBound ψ A) {n : ℕ} (hn : 1 ≤ n)
    {y : ℝ} (hy_lo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ y) (hy_hi : y ≤ (2 : ℝ)⁻¹ ^ n) :
    (Real.log 2 / (2 * A)) * (∑ k ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ k)) ≤
        ∫ t in y..1, ψ t / t ∧
      squareFunctionPsi ψ y ≤
        (Real.log 2 * (1 + 4 * A ^ 2)) * (∑ k ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ k) ^ 2) := by
  obtain ⟨hψ_pos, hψ_anti⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  have hdoub := (hasDoublingBound_iff ψ A).mp hD
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have h2n_le1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy1 : y ≤ 1 := hy_hi.trans h2n_le1
  have hint1 : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun t ↦ ψ t / t) volume a b := fun a b ha hab hb ↦ by
    refine AntitoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    intro s hs t ht hst
    exact div_le_div₀ (hψ_pos s ⟨ha.trans_le hs.1, hs.2.trans hb⟩).le
      (hψ_anti ⟨ha.trans_le hs.1, hs.2.trans hb⟩ ⟨ha.trans_le ht.1, ht.2.trans hb⟩ hst)
      (ha.trans_le hs.1) hst
  have hint2 : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume a b := fun a b ha hab hb ↦ by
    refine AntitoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    intro s hs t ht hst
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨ha.trans_le hs.1, hs.2.trans hb⟩
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ha.trans_le ht.1, ht.2.trans hb⟩
    exact div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (hψ_pos t ht').le (hψ_anti hs' ht' hst) 2) (ha.trans_le hs.1) hst
  have hint_const : ∀ (c a b : ℝ), 0 < a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ c * t⁻¹) volume a b := fun c a b ha hab ↦ by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_inv₀.mono fun t ht ↦ (ha.trans_le ht.1).ne'
    exact hinv.intervalIntegrable.const_mul c
  have htele : ∀ (f : ℝ → ℝ),
      (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b ≤ 1 → IntervalIntegrable f volume a b) →
      ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, ∫ t in ((2 : ℝ)⁻¹ ^ k)..((2 : ℝ)⁻¹ ^ (k - 1)), f t =
          ∫ t in ((2 : ℝ)⁻¹ ^ m)..1, f t := fun f hf m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
          (pow_le_one₀ (by norm_num) (by norm_num)))
        (hf (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) le_rfl)
  constructor
  · have hstep : ∀ k ∈ Finset.Icc 1 n,
        (Real.log 2 / (2 * A)) * ψ ((2 : ℝ)⁻¹ ^ k) ≤
          ∫ t in ((2 : ℝ)⁻¹ ^ k)..((2 : ℝ)⁻¹ ^ (k - 1)), ψ t / t := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
      set a : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
      set b : ℝ := (2 : ℝ)⁻¹ ^ m
      have ha0 : 0 < a := by positivity
      have hb1 : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hab : a ≤ b := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
      have hba : b / 2 = a := by simp only [a, b, pow_succ]; ring
      have hd : ψ a ≤ 2 * A * ψ b := by simpa [hba] using hdoub b ⟨by positivity, hb1⟩
      have hmono : ∫ t in a..b, ψ b * t⁻¹ ≤ ∫ t in a..b, ψ t / t := by
        refine intervalIntegral.integral_mono_on hab (hint_const _ a b ha0 hab)
          (hint1 ha0 hab hb1) fun t ht ↦ ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (hψ_anti ⟨ha0.trans_le ht.1, ht.2.trans hb1⟩ ⟨by positivity, hb1⟩ ht.2)
          (inv_nonneg.mpr (ha0.trans_le ht.1).le)
      have heval : ∫ t in a..b, ψ b * t⁻¹ = Real.log 2 * ψ b := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (by positivity),
          show b / a = 2 by simp only [a, b, pow_succ]; field_simp, mul_comm]
      calc (Real.log 2 / (2 * A)) * ψ a
          ≤ (Real.log 2 / (2 * A)) * (2 * A * ψ b) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = Real.log 2 * ψ b := by field_simp [hA.ne']
        _ = ∫ t in a..b, ψ b * t⁻¹ := heval.symm
        _ ≤ ∫ t in a..b, ψ t / t := hmono
    have hsum : (Real.log 2 / (2 * A)) * (∑ k ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ k)) ≤
        ∫ t in ((2 : ℝ)⁻¹ ^ n)..1, ψ t / t := by
      rw [Finset.mul_sum, ← htele _ hint1 n hn]
      exact Finset.sum_le_sum hstep
    have hsplit : ∫ t in y..1, ψ t / t =
        (∫ t in y..((2 : ℝ)⁻¹ ^ n), ψ t / t) + ∫ t in ((2 : ℝ)⁻¹ ^ n)..1, ψ t / t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint1 hy0 hy_hi h2n_le1) (hint1 (by positivity) h2n_le1 le_rfl)).symm
    have hnonneg : 0 ≤ ∫ t in y..((2 : ℝ)⁻¹ ^ n), ψ t / t :=
      intervalIntegral.integral_nonneg hy_hi fun t ht ↦
        div_nonneg (hψ_pos t ⟨hy0.trans_le ht.1, ht.2.trans h2n_le1⟩).le (hy0.trans_le ht.1).le
    linarith
  · have hstep : ∀ k ∈ Finset.Icc 1 n,
        ∫ t in ((2 : ℝ)⁻¹ ^ k)..((2 : ℝ)⁻¹ ^ (k - 1)), ψ t ^ 2 / t ≤
          Real.log 2 * ψ ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
      set a : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
      set b : ℝ := (2 : ℝ)⁻¹ ^ m
      have ha0 : 0 < a := by positivity
      have hb1 : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hab : a ≤ b := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
      have hmono : ∫ t in a..b, ψ t ^ 2 / t ≤ ∫ t in a..b, ψ a ^ 2 * t⁻¹ := by
        refine intervalIntegral.integral_mono_on hab (hint2 ha0 hab hb1)
          (hint_const _ a b ha0 hab) fun t ht ↦ ?_
        rw [div_eq_mul_inv]
        have hψt := hψ_anti ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans_le ht.1, ht.2.trans hb1⟩ ht.1
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hψ_pos t ⟨ha0.trans_le ht.1, ht.2.trans hb1⟩).le hψt 2)
          (inv_nonneg.mpr (ha0.trans_le ht.1).le)
      have heval : ∫ t in a..b, ψ a ^ 2 * t⁻¹ = Real.log 2 * ψ a ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (by positivity),
          show b / a = 2 by simp only [a, b, pow_succ]; field_simp, mul_comm]
      exact hmono.trans_eq heval
    have htail : ∫ t in ((2 : ℝ)⁻¹ ^ n)..1, ψ t ^ 2 / t ≤
        Real.log 2 * (∑ k ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ k) ^ 2) := by
      rw [← htele _ hint2 n hn, Finset.mul_sum]
      exact Finset.sum_le_sum hstep
    have hhead : ∫ t in y..((2 : ℝ)⁻¹ ^ n), ψ t ^ 2 / t ≤
        Real.log 2 * (4 * A ^ 2) * ψ ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
      have ha0 : 0 < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
      have hab : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
      have hle_ext : ∫ t in y..((2 : ℝ)⁻¹ ^ n), ψ t ^ 2 / t ≤
          ∫ t in ((2 : ℝ)⁻¹ ^ (n + 1))..((2 : ℝ)⁻¹ ^ n), ψ t ^ 2 / t := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hint2 ha0 hy_lo hy1) (hint2 hy0 hy_hi h2n_le1)
        have hnn : 0 ≤ ∫ t in ((2 : ℝ)⁻¹ ^ (n + 1))..y, ψ t ^ 2 / t :=
          intervalIntegral.integral_nonneg hy_lo fun t ht ↦
            div_nonneg (sq_nonneg _) (ha0.trans_le ht.1).le
        linarith
      have hmono : ∫ t in ((2 : ℝ)⁻¹ ^ (n + 1))..((2 : ℝ)⁻¹ ^ n), ψ t ^ 2 / t ≤
          Real.log 2 * ψ ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 := by
        have hm : ∫ t in ((2 : ℝ)⁻¹ ^ (n + 1))..((2 : ℝ)⁻¹ ^ n), ψ t ^ 2 / t ≤
            ∫ t in ((2 : ℝ)⁻¹ ^ (n + 1))..((2 : ℝ)⁻¹ ^ n), ψ ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 * t⁻¹ := by
          refine intervalIntegral.integral_mono_on hab (hint2 ha0 hab h2n_le1)
            (hint_const _ _ _ ha0 hab) fun t ht ↦ ?_
          rw [div_eq_mul_inv]
          have hψt := hψ_anti ⟨ha0, hab.trans h2n_le1⟩ ⟨ha0.trans_le ht.1, ht.2.trans h2n_le1⟩ ht.1
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hψ_pos t ⟨ha0.trans_le ht.1, ht.2.trans h2n_le1⟩).le hψt 2)
            (inv_nonneg.mpr (ha0.trans_le ht.1).le)
        have hev : ∫ t in ((2 : ℝ)⁻¹ ^ (n + 1))..((2 : ℝ)⁻¹ ^ n),
            ψ ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 * t⁻¹ = Real.log 2 * ψ ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (by positivity),
            show (2 : ℝ)⁻¹ ^ n / (2 : ℝ)⁻¹ ^ (n + 1) = 2 by rw [pow_succ]; field_simp, mul_comm]
        exact hm.trans_eq hev
      have hdoub_n : ψ ((2 : ℝ)⁻¹ ^ (n + 1)) ≤ 2 * A * ψ ((2 : ℝ)⁻¹ ^ n) := by
        simpa [pow_succ, div_eq_mul_inv] using hdoub ((2 : ℝ)⁻¹ ^ n) ⟨by positivity, h2n_le1⟩
      have hsq_n : ψ ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 ≤ 4 * A ^ 2 * ψ ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
        have h := pow_le_pow_left₀ (hψ_pos _ ⟨ha0, hab.trans h2n_le1⟩).le hdoub_n 2
        nlinarith
      calc ∫ t in y..((2 : ℝ)⁻¹ ^ n), ψ t ^ 2 / t
          ≤ Real.log 2 * ψ ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 := hle_ext.trans hmono
        _ ≤ Real.log 2 * (4 * A ^ 2 * ψ ((2 : ℝ)⁻¹ ^ n) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_n hlog2.le
        _ = Real.log 2 * (4 * A ^ 2) * ψ ((2 : ℝ)⁻¹ ^ n) ^ 2 := by ring
    have hsingle : ψ ((2 : ℝ)⁻¹ ^ n) ^ 2 ≤ ∑ k ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ k) ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ψ ((2 : ℝ)⁻¹ ^ k) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
    have hsplit : squareFunctionPsi ψ y =
        (∫ t in y..((2 : ℝ)⁻¹ ^ n), ψ t ^ 2 / t) + ∫ t in ((2 : ℝ)⁻¹ ^ n)..1, ψ t ^ 2 / t := by
      rw [squareFunctionPsi_def]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint2 hy0 hy_hi h2n_le1) (hint2 (by positivity) h2n_le1 le_rfl)).symm
    nlinarith [mul_le_mul_of_nonneg_left hsingle (show 0 ≤ Real.log 2 * (4 * A ^ 2) by positivity)]

/-- **Theorem 4.1 (`thmthreshold`, `main.tex` L712–723)**: continuous threshold condition for the
self-improving LIL bound on a non-increasing doubling gauge `ψ` satisfying log-concavity
`ψ(y/2) ψ(2y) ≤ ψ(y)^2`. -/
theorem tendsto_threshold_self_improving (ψ : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hψ : IsNonincreasingGauge ψ) (hD : HasDoublingBound ψ A)
    (hconcav : ∀ y ∈ Ioc (0 : ℝ) (1 / 2), ψ (y / 2) * ψ (2 * y) ≤ ψ y ^ 2)
    (hthresh : Tendsto (fun y : ℝ ↦
      Real.log (ψ y) / (Real.log (1 / y) / Real.log (Real.log (1 / y)))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y : ℝ ↦
      Real.sqrt (squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y))) /
        (∫ t in y..1, ψ t / t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hψ_pos, hψ_anti⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  have hdoub := (hasDoublingBound_iff ψ A).mp hD
  let a : ℕ → ℝ := fun k ↦ ψ ((2 : ℝ)⁻¹ ^ k)
  let C : ℝ := max 1 (2 * A)
  have hC : 1 ≤ C := le_max_left 1 (2 * A)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦
    hψ_pos _ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have ha_mono_doub : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ a (n + 1) ≤ C * a n := fun n _ ↦ by
    have hle : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    have hb1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨hψ_anti ⟨by positivity, hle.trans hb1⟩ ⟨by positivity, hb1⟩ hle, ?_⟩
    have hd : a (n + 1) ≤ 2 * A * a n := by
      simpa only [a, pow_succ', div_eq_mul_inv, mul_comm] using
        hdoub ((2 : ℝ)⁻¹ ^ n) ⟨by positivity, hb1⟩
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * A)) (ha_pos n).le)
  have ha_concav : ∀ n : ℕ, 1 ≤ n → a (n + 1) * a (n - 1) ≤ a n ^ 2 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hmem : (2 : ℝ)⁻¹ ^ (m + 1) ∈ Ioc (0 : ℝ) (1 / 2) :=
      ⟨by positivity, by
        simpa [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
          (Nat.succ_le_succ (Nat.zero_le m))⟩
    have h1 : (2 : ℝ)⁻¹ ^ (m + 1) / 2 = (2 : ℝ)⁻¹ ^ (m + 1 + 1) := by rw [pow_succ]; ring
    have h2 : 2 * (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ m := by rw [pow_succ]; ring
    have hc := hconcav _ hmem
    rw [h1, h2] at hc
    simpa only [a, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hc
  have ha_thresh : Tendsto (fun n : ℕ ↦ Real.log (a n) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have hpow_zero : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n ↦ pow_pos (by norm_num) n⟩
    have hcomp := hthresh.comp hpow_zero
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio : Tendsto (fun n : ℕ ↦
        ((n : ℝ) * Real.log 2 / Real.log ((n : ℝ) * Real.log 2)) /
          ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 (Real.log 2)) := by
      have hlog_ratio : Tendsto (fun n : ℕ ↦
          Real.log (n : ℝ) / (Real.log (n : ℝ) + Real.log (Real.log 2))) atTop (𝓝 1) := by
        have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        have hdiv0 : Tendsto (fun n : ℕ ↦ Real.log (Real.log 2) / Real.log (n : ℝ))
            atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_top
        have hinv : Tendsto (fun n : ℕ ↦ (1 + Real.log (Real.log 2) / Real.log (n : ℝ))⁻¹)
            atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ)).add hdiv0).inv₀ (by norm_num)
        refine hinv.congr' ?_
        filter_upwards [hlog_top.eventually_gt_atTop (1 + |Real.log (Real.log 2)|)] with n hn
        have hlp : 0 < Real.log (n : ℝ) := by linarith [abs_nonneg (Real.log (Real.log 2))]
        have hsum : Real.log (n : ℝ) + Real.log (Real.log 2) ≠ 0 := by
          linarith [neg_abs_le (Real.log (Real.log 2))]
        field_simp [hlp.ne', hsum]
      have hmul_log2 : Tendsto
          (fun n : ℕ ↦ Real.log 2 * (Real.log (n : ℝ) / (Real.log (n : ℝ) + Real.log (Real.log 2))))
          atTop (𝓝 (Real.log 2)) := by
        simpa using hlog_ratio.const_mul (Real.log 2)
      refine hmul_log2.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : (0 : ℝ) < n := by positivity
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [Real.log_mul hn0.ne' hlog2.ne']
      field_simp [hn0.ne', hln.ne']
    have hmul : Tendsto (fun n : ℕ ↦
        (Real.log (a n) /
          (Real.log (1 / (2 : ℝ)⁻¹ ^ n) / Real.log (Real.log (1 / (2 : ℝ)⁻¹ ^ n)))) *
        (((n : ℝ) * Real.log 2 / Real.log ((n : ℝ) * Real.log 2)) /
          ((n : ℝ) / Real.log (n : ℝ)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, a, zero_mul] using hcomp.mul hratio
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hinv_eq : 1 / (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ n := by rw [one_div, inv_pow, inv_inv]
    have hlog_eq : Real.log (1 / (2 : ℝ)⁻¹ ^ n) = (n : ℝ) * Real.log 2 := by
      rw [hinv_eq, Real.log_pow]
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_log2 : 1 < (n : ℝ) * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
    have hll_ne : Real.log ((n : ℝ) * Real.log 2) ≠ 0 := (Real.log_pos hn_log2).ne'
    simp only [hlog_eq]
    field_simp [hll_ne]
  have hdisc := tendsto_discrete_threshold a C hC ha_pos ha_mono_doub ha_concav ha_thresh
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k
  let T : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k ^ 2
  have hT_top : Tendsto T atTop atTop := by
    have ha_ge : ∀ k : ℕ, 1 ≤ k → a 1 ≤ a k := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact ih.trans (ha_mono_doub m hm).1
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos (ha_pos 1)))
    filter_upwards [eventually_ge_atTop 1] with n _
    calc (n : ℝ) * a 1 ^ 2 = ∑ _ ∈ Finset.Icc 1 n, a 1 ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, a k ^ 2 := Finset.sum_le_sum fun k hk ↦
          pow_le_pow_left₀ (ha_pos 1).le (ha_ge k (Finset.mem_Icc.mp hk).1) 2
  let K2 : ℝ := Real.log 2 * (1 + 4 * A ^ 2)
  let K1 : ℝ := Real.log 2 / (2 * A)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1_pos : 0 < K1 := by positivity
  have hK2_pos : 0 < K2 := by positivity
  have hPsi_top : Tendsto (squareFunctionPsi ψ) (𝓝[>] 0) atTop := by
    have hlog_top : Tendsto (fun y : ℝ ↦ ψ 1 ^ 2 * Real.log (1 / y)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (𝓝[>] 0) atTop := by
        simpa only [Function.comp_def, one_div] using
          Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
      exact h1.const_mul_atTop (sq_pos_of_pos (hψ_pos 1 ⟨zero_lt_one, le_rfl⟩))
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog_top
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
    rw [squareFunctionPsi_def]
    have hint_r : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume y 1 := by
      refine AntitoneOn.intervalIntegrable ?_
      rw [uIcc_of_le hy.2]
      intro s hs t ht hst
      exact div_le_div₀ (sq_nonneg _)
        (pow_le_pow_left₀ (hψ_pos t ⟨hy.1.trans_le ht.1, ht.2⟩).le
          (hψ_anti ⟨hy.1.trans_le hs.1, hs.2⟩ ⟨hy.1.trans_le ht.1, ht.2⟩ hst) 2)
        (hy.1.trans_le hs.1) hst
    have hint_l : IntervalIntegrable (fun t : ℝ ↦ ψ 1 ^ 2 * t⁻¹) volume y 1 := by
      have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc y 1) := by
        rw [uIcc_of_le hy.2]
        exact continuousOn_inv₀.mono fun t ht ↦ (hy.1.trans_le ht.1).ne'
      exact hinv.intervalIntegrable.const_mul _
    have hmono : ∫ t in y..1, ψ 1 ^ 2 * t⁻¹ ≤ ∫ t in y..1, ψ t ^ 2 / t :=
      intervalIntegral.integral_mono_on hy.2 hint_l hint_r fun t ht ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hψ_pos 1 ⟨zero_lt_one, le_rfl⟩).le
            (hψ_anti ⟨hy.1.trans_le ht.1, ht.2⟩ ⟨zero_lt_one, le_rfl⟩ ht.2) 2)
          (inv_nonneg.mpr (hy.1.trans_le ht.1).le)
    simpa [intervalIntegral.integral_const_mul, integral_inv_of_pos hy.1 zero_lt_one] using hmono
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Mconst : ℝ := Real.sqrt (2 * K2) / K1
  have hMconst_pos : 0 < Mconst := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hT_top.eventually_ge_atTop (max discE2 (max 1 K2)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hdisc) (ε / Mconst) (div_pos hε hMconst_pos))
  let N0 : ℕ := max 1 (max N1 N2)
  have hδ1 : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioc (0 : ℝ) ((2 : ℝ)⁻¹ ^ N0) :=
    Ioc_mem_nhdsGT (by positivity)
  have hδ2 : ∀ᶠ y : ℝ in 𝓝[>] 0, discE2 ≤ squareFunctionPsi ψ y :=
    hPsi_top.eventually_ge_atTop discE2
  filter_upwards [hδ1, hδ2] with y hy hPsi_ge
  let n : ℕ := Nat.floor (Real.log (1 / y) / Real.log 2)
  have hn_ge_N0 : N0 ≤ n := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog2]
    have hinv_le : (2 : ℝ) ^ N0 ≤ 1 / y := by
      rw [le_div_iff₀ hy.1]
      calc (2 : ℝ) ^ N0 * y ≤ (2 : ℝ) ^ N0 * (2 : ℝ)⁻¹ ^ N0 :=
            mul_le_mul_of_nonneg_left hy.2 (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hinv_le
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge_N0
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge_N0
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge_N0
  have hfloor_nn : 0 ≤ Real.log (1 / y) / Real.log 2 := by
    have hy1 : y ≤ 1 := hy.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
    exact div_nonneg (Real.log_nonneg (one_le_div hy.1 |>.mpr hy1)) hlog2.le
  have hy_hi : y ≤ (2 : ℝ)⁻¹ ^ n := by
    have h1 : (n : ℝ) * Real.log 2 ≤ Real.log (1 / y) :=
      (le_div_iff₀ hlog2).mp (Nat.floor_le hfloor_nn)
    have h2 : (2 : ℝ) ^ n ≤ 1 / y := by
      have := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (div_pos zero_lt_one hy.1), ← Real.log_pow,
        Real.exp_log (by positivity)] at this
    rw [inv_pow]
    exact (le_inv_comm₀ hy.1 (by positivity)).mpr (by simpa [one_div] using h2)
  have hy_lo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ y := by
    have h1 : Real.log (1 / y) < ((n : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
    have h2 : 1 / y ≤ (2 : ℝ) ^ (n + 1) := by
      have := Real.exp_le_exp.mpr h1.le
      rw [Real.exp_log (div_pos zero_lt_one hy.1), show ((n : ℝ) + 1) * Real.log 2 =
        Real.log ((2 : ℝ) ^ (n + 1)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)] at this
      exact this
    rw [inv_pow]
    exact (inv_le_comm₀ (by positivity) hy.1).mpr (by simpa [one_div] using h2)
  obtain ⟨hS_lb, hPsi_ub⟩ := dyadic_integral_bounds hA hψ hD hn1 hy_lo hy_hi
  have hTn_ge := hN1 n hnN1
  have hTn_E2 : discE2 ≤ T n := le_trans (le_max_left _ _) hTn_ge
  have hTn_K2 : K2 ≤ T n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTn_ge
  obtain ⟨hTn_pos, hTn_l1, hTn_ll⟩ := discE2_props hTn_E2
  obtain ⟨hPsi_pos, hPsi_l1, hPsi_ll⟩ := discE2_props hPsi_ge
  have hll_Psi_le : Real.log (Real.log (squareFunctionPsi ψ y)) ≤
      2 * Real.log (Real.log (T n)) := by
    have hlog_ub : Real.log (squareFunctionPsi ψ y) ≤ 2 * Real.log (T n) := by
      have h1 : squareFunctionPsi ψ y ≤ T n ^ 2 := by
        calc squareFunctionPsi ψ y ≤ K2 * T n := hPsi_ub
          _ ≤ T n * T n := mul_le_mul_of_nonneg_right hTn_K2 hTn_pos.le
          _ = T n ^ 2 := (sq (T n)).symm
      simpa [Real.log_pow] using Real.log_le_log hPsi_pos h1
    have hlog2_le : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    calc Real.log (Real.log (squareFunctionPsi ψ y))
        ≤ Real.log (2 * Real.log (T n)) :=
          Real.log_le_log (zero_lt_one.trans hPsi_l1) hlog_ub
      _ = Real.log 2 + Real.log (Real.log (T n)) :=
          Real.log_mul (by norm_num) (zero_lt_one.trans hTn_l1).ne'
      _ ≤ 2 * Real.log (Real.log (T n)) := by linarith
  have hnum_le : Real.sqrt (squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y))) ≤
      Real.sqrt (2 * K2) * Real.sqrt (T n * Real.log (Real.log (T n))) := by
    have hprod : squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y)) ≤
        (2 * K2) * (T n * Real.log (Real.log (T n))) := by
      calc squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y))
          ≤ (K2 * T n) * (2 * Real.log (Real.log (T n))) :=
            mul_le_mul hPsi_ub hll_Psi_le (by linarith) (by positivity)
        _ = (2 * K2) * (T n * Real.log (Real.log (T n))) := by ring
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_mul (by positivity) _)
  have hS_pos : 0 < S n := Finset.sum_pos (fun k _ ↦ ha_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  have hint_pos : 0 < ∫ t in y..1, ψ t / t := lt_of_lt_of_le (mul_pos hK1_pos hS_pos) hS_lb
  have hval_nn : 0 ≤
    Real.sqrt (squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y))) /
      (∫ t in y..1, ψ t / t) := div_nonneg (Real.sqrt_nonneg _) hint_pos.le
  have hdisc_lt : Real.sqrt (T n * Real.log (Real.log (T n))) / S n < ε / Mconst := by
    have hd := hN2 n hnN2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hS_pos.le)] at hd
    exact hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
  calc Real.sqrt (squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y))) /
        (∫ t in y..1, ψ t / t)
      ≤ (Real.sqrt (2 * K2) * Real.sqrt (T n * Real.log (Real.log (T n)))) / (K1 * S n) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos hK1_pos hS_pos) hS_lb
    _ = Mconst * (Real.sqrt (T n * Real.log (Real.log (T n))) / S n) := by
        simp only [Mconst]; ring
    _ < Mconst * (ε / Mconst) := mul_lt_mul_of_pos_left hdisc_lt hMconst_pos
    _ = ε := mul_div_cancel₀ ε hMconst_pos.ne'

/-- **Remark 4.1 concrete witness (`main.tex` L730)**: for every `α > 0`, the logarithmic gauge
`ψ(y) = (exp 1 + log (1/y)) ^ α` satisfies all hypotheses of Theorem 4.1 (`IsNonincreasingGauge`,
`HasDoublingBound`, log-concavity, and the threshold condition `(4.14)`), and hence enjoys the
self-improving bound `(4.12)`. -/
theorem remark_threshold_log_power_witness {α : ℝ} (hα : 0 < α) :
    let ψ : ℝ → ℝ := fun y ↦ (Real.exp 1 + Real.log (1 / y)) ^ α
    let A : ℝ := (2 : ℝ) ^ α
    0 < A ∧ IsNonincreasingGauge ψ ∧ HasDoublingBound ψ A ∧
      (∀ y ∈ Ioc (0 : ℝ) (1 / 2), ψ (y / 2) * ψ (2 * y) ≤ ψ y ^ 2) ∧
      Tendsto (fun y : ℝ ↦
        Real.log (ψ y) / (Real.log (1 / y) / Real.log (Real.log (1 / y)))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦
        Real.sqrt (squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y))) /
          (∫ t in y..1, ψ t / t)) (𝓝[>] 0) (𝓝 0) := by
  intro ψ A
  have hA : 0 < A := by positivity
  have hbase_pos : ∀ y ∈ Ioc (0 : ℝ) 1, 0 < Real.exp 1 + Real.log (1 / y) := fun y hy ↦ by
    linarith [Real.exp_pos 1, Real.log_nonneg ((one_le_div hy.1).mpr hy.2)]
  have hgauge : IsNonincreasingGauge ψ := by
    rw [isNonincreasingGauge_iff]
    refine ⟨fun y hy ↦ Real.rpow_pos_of_pos (hbase_pos y hy) α, fun s hs t ht hst ↦ ?_⟩
    have hlog : Real.log (1 / t) ≤ Real.log (1 / s) :=
      Real.log_le_log (div_pos zero_lt_one ht.1) (one_div_le_one_div_of_le hs.1 hst)
    exact Real.rpow_le_rpow (hbase_pos t ht).le (by linarith) hα.le
  have hdoub : HasDoublingBound ψ A := by
    rw [hasDoublingBound_iff]
    intro y hy
    have hlog2_le : Real.log 2 ≤ Real.exp 1 := by
      have h1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_eq : Real.log (1 / (y / 2)) = Real.log (1 / y) + Real.log 2 := by
      rw [show (1 : ℝ) / (y / 2) = (1 / y) * 2 by field_simp [hy.1.ne'],
        Real.log_mul (div_pos zero_lt_one hy.1).ne' (by norm_num)]
    have hle : Real.exp 1 + Real.log (1 / (y / 2)) ≤ 2 * (Real.exp 1 + Real.log (1 / y)) := by
      rw [hlog_eq]
      linarith [Real.log_nonneg ((one_le_div hy.1).mpr hy.2)]
    have hpos_lhs : 0 ≤ Real.exp 1 + Real.log (1 / (y / 2)) := by
      linarith [hbase_pos y hy, hlog_eq, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    calc ψ (y / 2) = (Real.exp 1 + Real.log (1 / (y / 2))) ^ α := rfl
      _ ≤ (2 * (Real.exp 1 + Real.log (1 / y))) ^ α :=
          Real.rpow_le_rpow hpos_lhs hle hα.le
      _ = (2 : ℝ) ^ α * ψ y := Real.mul_rpow (by norm_num) (hbase_pos y hy).le
      _ ≤ 2 * A * ψ y := by
          have : 0 < ψ y := ((isNonincreasingGauge_iff ψ).mp hgauge).1 y hy
          nlinarith [hA]
  have hconcav : ∀ y ∈ Ioc (0 : ℝ) (1 / 2), ψ (y / 2) * ψ (2 * y) ≤ ψ y ^ 2 := by
    intro y hy
    have hy1 : y ∈ Ioc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
    have h2y1 : 2 * y ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hhy1 : y / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hL1 : Real.log (1 / (y / 2)) = Real.log (1 / y) + Real.log 2 := by
      rw [show (1 : ℝ) / (y / 2) = (1 / y) * 2 by field_simp [hy.1.ne'],
        Real.log_mul (div_pos zero_lt_one hy.1).ne' (by norm_num)]
    have hL2 : Real.log (1 / (2 * y)) = Real.log (1 / y) - Real.log 2 := by
      rw [show (1 : ℝ) / (2 * y) = (1 / y) / 2 by field_simp [hy.1.ne'],
        Real.log_div (div_pos zero_lt_one hy.1).ne' (by norm_num)]
    have hprod : (Real.exp 1 + Real.log (1 / (y / 2))) * (Real.exp 1 + Real.log (1 / (2 * y))) ≤
        (Real.exp 1 + Real.log (1 / y)) ^ 2 := by
      rw [hL1, hL2]; nlinarith [sq_nonneg (Real.log 2)]
    calc ψ (y / 2) * ψ (2 * y)
        = ((Real.exp 1 + Real.log (1 / (y / 2))) * (Real.exp 1 + Real.log (1 / (2 * y)))) ^ α :=
          (Real.mul_rpow (hbase_pos _ hhy1).le (hbase_pos _ h2y1).le).symm
      _ ≤ ((Real.exp 1 + Real.log (1 / y)) ^ 2) ^ α :=
          Real.rpow_le_rpow (mul_nonneg (hbase_pos _ hhy1).le (hbase_pos _ h2y1).le) hprod hα.le
      _ = ψ y ^ 2 := by
          dsimp [ψ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hbase_pos y hy1).le, mul_comm,
            Real.rpow_mul (hbase_pos y hy1).le, Real.rpow_natCast]
  have hthresh : Tendsto (fun y : ℝ ↦
      Real.log (ψ y) / (Real.log (1 / y) / Real.log (Real.log (1 / y)))) (𝓝[>] 0) (𝓝 0) := by
    have hlog_top : Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (𝓝[>] 0) atTop := by
      simpa only [Function.comp_def, one_div] using
        Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have hzero_x : Tendsto (fun x : ℝ ↦ α * (Real.log (Real.exp 1 + x) * Real.log x / x))
        atTop (𝓝 0) := by
      have hlo : (Real.log) =o[atTop] fun x : ℝ ↦ x ^ (1 / 3 : ℝ) :=
        isLittleO_log_rpow_atTop (by norm_num)
      have hupper : Tendsto (fun x : ℝ ↦ α * (2 * x ^ (-(1 / 3 : ℝ)))) atTop (𝓝 0) := by
        simpa only [mul_assoc, mul_zero] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (α * 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have he : 1 ≤ Real.exp 1 + x := by linarith [Real.exp_pos 1]
        exact mul_nonneg hα.le (div_nonneg (mul_nonneg (Real.log_nonneg he) (Real.log_nonneg hx))
          (by linarith))
      · filter_upwards [eventually_log_le_rpow (by norm_num : (0 : ℝ) < 1 / 3),
          eventually_ge_atTop (Real.exp 1)] with x hbx hx
        have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
        have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
        have hlog_ex : Real.log (Real.exp 1 + x) ≤ 2 * x ^ (1 / 3 : ℝ) := by
          have hle1 : Real.exp 1 + x ≤ 2 * x := by linarith
          have hlog2_le : Real.log 2 ≤ x ^ (1 / 3 : ℝ) := by
            have h1 : Real.log 2 ≤ 1 :=
              (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
            have h2 : (1 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
            linarith
          calc Real.log (Real.exp 1 + x) ≤ Real.log (2 * x) :=
                Real.log_le_log (by linarith [Real.exp_pos 1]) hle1
            _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
            _ ≤ 2 * x ^ (1 / 3 : ℝ) := by linarith
        have hprod : Real.log (Real.exp 1 + x) * Real.log x ≤ 2 * x ^ (2 / 3 : ℝ) := by
          have hadd : x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hx0]; norm_num
          calc Real.log (Real.exp 1 + x) * Real.log x
              ≤ (2 * x ^ (1 / 3 : ℝ)) * x ^ (1 / 3 : ℝ) :=
                mul_le_mul hlog_ex hbx (Real.log_nonneg hx1.le) (by positivity)
            _ = 2 * x ^ (2 / 3 : ℝ) := by rw [mul_assoc, hadd]
        have hdiv_le : Real.log (Real.exp 1 + x) * Real.log x / x ≤ 2 * x ^ (-(1 / 3 : ℝ)) := by
          have hrpow : x ^ (2 / 3 : ℝ) / x = x ^ (-(1 / 3 : ℝ)) := by
            conv_lhs => rhs; rw [← Real.rpow_one x]
            rw [← Real.rpow_sub hx0]; norm_num
          calc Real.log (Real.exp 1 + x) * Real.log x / x
              ≤ (2 * x ^ (2 / 3 : ℝ)) / x := div_le_div_of_nonneg_right hprod hx0.le
            _ = 2 * x ^ (-(1 / 3 : ℝ)) := by rw [mul_div_assoc, hrpow]
        exact mul_le_mul_of_nonneg_left hdiv_le hα.le
    refine (hzero_x.comp hlog_top).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (Real.exp_pos (-1))] with y hy
    have hlog1 : 1 ≤ Real.log (1 / y) := by
      have h1 : Real.exp 1 ≤ 1 / y := by
        rw [le_div_iff₀ hy.1]
        calc Real.exp 1 * y ≤ Real.exp 1 * Real.exp (-1) :=
              mul_le_mul_of_nonneg_left hy.2 (Real.exp_pos 1).le
          _ = 1 := by rw [← Real.exp_add]; simp
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    have hbp : 0 < Real.exp 1 + Real.log (1 / y) := by linarith [Real.exp_pos 1]
    simp only [Function.comp_def, ψ, Real.log_rpow hbp, div_div_eq_mul_div]
    ring
  exact ⟨hA, hgauge, hdoub, hconcav, hthresh,
    tendsto_threshold_self_improving ψ A hA hgauge hdoub hconcav hthresh⟩

end Papers.arxiv_2605_20018
