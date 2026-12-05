module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.StoppingTimeProduct
public import Papers.arxiv_2608_20234.RenyiAndMonotonicity

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Small-`p` Shannon Limit (`lem:g-bounds`, `thm:shannon-limit`)

Formalization of Lemma `lem:g-bounds` (L724–754) and Theorem `thm:shannon-limit` (L756–813) from
`arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling
Construction* by Claude Gravel): uniform kernel/log sandwich bounds (`eq:g-sandwich`) and
monotonicity/limit properties for `f(u) = -u log u / (1 - u)`, convergence
`productET π p → C(π) > 1` as `p → 1⁺`, independence from Shannon entropy alone on `Fin 5`, and
explicit bounds `2.83 < C(uniform (Fin 2)) < 2.86` contrasting with
`1.44 < H(uniform (Fin 2))⁻¹ < 1.45`.

## Main declarations

- `gBoundsF`, `gBoundsF_def`, `gBoundsG`, `gBoundsG_def`, `eq_g_sandwich`, `lem_g_bounds`:
  uniform sandwich `0 ≤ ε * f u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) ≤ ε ^ 2 * G u ≤ ε ^ 2`
  (`eq:g-sandwich`), strict monotonicity of `f` on `(0, 1)`, `0 < f u < 1`, and boundary limits
  `f u → 0` (`u → 0⁺`) and `f u → 1` (`u → 1⁻`) (`lem:g-bounds`).
- `shannonPhi`, `shannonLimitIntegrand`, `shannonLimit`, `antitone_integral_Ioi_sandwich`,
  `tendsto_productET_nhdsGT_one`, `exists_shannonEntropy_eq_shannonLimit_lt`,
  `shannonEntropy_uniformFintype_fin2_inv`, `shannonLimit_uniformFintype_fin2_bounds`,
  `thm_shannon_limit`: small-`p` limit `E(T) → C(π) > 1` (`thm:shannon-limit`).

## Source correspondence (`manuscript_arxiv_v2.tex`)

- Section 3 (`\label{lem:g-bounds}`, L724–754): `gBoundsF`, `gBoundsG`,
  `eq_g_sandwich`, `lem_g_bounds`.
- Section 3 (`\label{thm:shannon-limit}`, L756–813): `thm_shannon_limit`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Topology

namespace Papers.arxiv_2608_20234

/-! ### Part 1: Small-`p` Shannon Limit -/

section ShannonLimit

variable {I : Type*}

/-- Exponential-order power sum `φ(s) = ∑_{i ∈ I} π_i^{e^s}`. -/
noncomputable def shannonPhi (π : PMF I) (s : ℝ) : ℝ := ∑' i : I, (π i).toReal ^ (Real.exp s)
/-- Definitional unfolding of `shannonPhi`. -/
lemma shannonPhi_def (π : PMF I) (s : ℝ) :
    shannonPhi π s = ∑' i : I, (π i).toReal ^ (Real.exp s) := by rfl
/-- Identification of `shannonPhi π s` with `renyiOrderSum π (exp s) 1`. -/
lemma shannonPhi_eq_renyiOrderSum (π : PMF I) (s : ℝ) :
    shannonPhi π s = renyiOrderSum π (Real.exp s) 1 := by
  simp [shannonPhi_def, renyiOrderSum_def, powerSum_def]
/-- `shannonPhi π 0 = 1`. -/
@[simp, grind =] lemma shannonPhi_zero (π : PMF I) : shannonPhi π 0 = 1 := by
  simp [shannonPhi_def, tsum_toReal_eq_one π]
/-- `0 < shannonPhi π s` for every `s ≥ 0`. -/
lemma shannonPhi_pos (π : PMF I) {s : ℝ} (hs : 0 ≤ s) : 0 < shannonPhi π s :=
  shannonPhi_eq_renyiOrderSum π s ▸ renyiOrderSum_pos π (Real.one_le_exp hs) 1

/-- `shannonPhi π` is strictly antitone on `[0, ∞)` for non-degenerate `π`. -/
lemma shannonPhi_strictAntiOn {π : PMF I} (hπ : IsNonDegenerate π) :
    StrictAntiOn (shannonPhi π) (Set.Ici 0) := by
  intro s hs t _ hst; have hexp := Real.exp_lt_exp.mpr hst; have hs1 := Real.one_le_exp hs
  obtain ⟨i₀, hi₀⟩ := π.support_nonempty
  have hpi₀_pos := ENNReal.toReal_pos ((π.mem_support_iff i₀).mp hi₀) (π.apply_ne_top i₀)
  have hpi₀_lt : (π i₀).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (π.apply_ne_top i₀) ENNReal.one_ne_top).mpr
      ((isNonDegenerate_def π).mp hπ i₀)
  refine (summable_rpow_toReal π (hs1.trans hexp.le)).tsum_lt_tsum (i := i₀) (fun i ↦ ?_)
    (Real.rpow_lt_rpow_of_exponent_gt hpi₀_pos hpi₀_lt hexp) (summable_rpow_toReal π hs1)
  by_cases hi : (π i).toReal = 0
  · simp [hi, Real.zero_rpow (Real.exp_pos _).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi))
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (π.coe_le_one i)) hexp.le

/-- For non-degenerate `π` and `s > 0`, `shannonPhi π s < 1`. -/
lemma shannonPhi_lt_one {π : PMF I} (hπ : IsNonDegenerate π) {s : ℝ} (hs : 0 < s) :
    shannonPhi π s < 1 := by simpa using shannonPhi_strictAntiOn hπ Set.self_mem_Ici hs.le hs

/-- `shannonPhi π` is continuous on `[0, ∞)`. -/
lemma shannonPhi_continuousOn (π : PMF I) : ContinuousOn (shannonPhi π) (Set.Ici 0) := by
  refine continuousOn_tsum (u := fun i : I ↦ (π i).toReal) (fun i ↦ ?_)
    (ENNReal.summable_toReal π.tsum_coe_ne_top) fun i s hs ↦ ?_
  · by_cases hi : (π i).toReal = 0
    · exact continuousOn_const.congr fun s _ ↦ by rw [hi, Real.zero_rpow (Real.exp_pos s).ne']
    · exact ((Continuous.rpow continuous_const Real.continuous_exp) fun _ ↦ Or.inl hi).continuousOn
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    by_cases hi : (π i).toReal = 0
    · simp [hi, Real.zero_rpow (Real.exp_pos s).ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne ENNReal.toReal_nonneg
        (Ne.symm hi)) (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (π.coe_le_one i))
        (Real.one_le_exp hs)

/-- Exponential decay bound `shannonPhi π s ≤ (⨆ i, (π i).toReal) ^ s` for `s ≥ 0`. -/
lemma shannonPhi_le_iSup_rpow {π : PMF I} (hπ : IsNonDegenerate π) {s : ℝ} (hs : 0 ≤ s) :
    shannonPhi π s ≤ (⨆ i : I, (π i).toReal) ^ s :=
  (shannonPhi_eq_renyiOrderSum π s ▸ renyiOrderSum_le_max π (Real.one_le_exp hs)).trans
    (Real.rpow_le_rpow_of_exponent_ge (iSup_toReal_pos π) (iSup_toReal_lt_one hπ).le
      (by linarith [Real.add_one_le_exp s]))

private noncomputable def shannonKernel (u : ℝ) : ℝ := -(u * Real.log u) / (1 - u)
private lemma lt_shannonKernel {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : u < shannonKernel u := by
  have h := Real.add_one_lt_exp (Real.log_ne_zero_of_pos_of_ne_one hu0 hu1.ne)
  rw [Real.exp_log hu0] at h; rw [shannonKernel, lt_div_iff₀ (sub_pos.mpr hu1)]; nlinarith
private lemma shannonKernel_lt_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : shannonKernel u < 1 := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hu0 hu1.ne))
  rw [Real.exp_neg, Real.exp_log hu0] at h
  have := mul_lt_mul_of_pos_left h hu0; rw [mul_inv_cancel₀ hu0.ne'] at this
  rw [shannonKernel, div_lt_one (sub_pos.mpr hu1)]; linarith
private lemma shannonKernel_continuousOn : ContinuousOn shannonKernel (Set.Ioo 0 1) :=
  (continuousOn_id.mul (Real.continuousOn_log.mono fun _ (h : _ ∈ Set.Ioo (0 : ℝ) 1) ↦
    h.1.ne')).neg.div (continuousOn_const.sub continuousOn_id)
    fun _ (h : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ sub_ne_zero.mpr h.2.ne'
private lemma shannonKernel_strictMonoOn : StrictMonoOn shannonKernel (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) shannonKernel_continuousOn fun u hu ↦ ?_
  rw [interior_Ioo] at hu; obtain ⟨hu0, hu1⟩ := hu; have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have hd : HasDerivAt shannonKernel ((u - 1 - Real.log u) / (1 - u) ^ 2) u :=
    ((((hasDerivAt_id u).mul (Real.hasDerivAt_log hu0.ne')).neg.div ((hasDerivAt_const u 1).sub
      (hasDerivAt_id u)) h1u)).congr_deriv (by simp [hu0.ne']; ring)
  have hlog := Real.add_one_lt_exp (Real.log_ne_zero_of_pos_of_ne_one hu0 hu1.ne)
  rw [Real.exp_log hu0] at hlog; rw [hd.deriv]; exact div_pos (by linarith) (sq_pos_of_ne_zero h1u)
private lemma mul_neg_log_le_one_sub {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    v * (-Real.log v) ≤ 1 - v := by
  have h := (shannonKernel_lt_one hv0 hv1).le; rw [shannonKernel, div_le_one (sub_pos.mpr hv1)] at h
  linarith
private lemma shannonKernel_le_two_sqrt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    shannonKernel u ≤ 2 * Real.sqrt u := by
  set w := Real.sqrt u; have hw0 := Real.sqrt_pos.mpr hu0
  have hw1 : w < 1 := (Real.sqrt_lt_sqrt hu0.le hu1).trans_eq Real.sqrt_one
  have hlog : Real.log u = 2 * Real.log w := by
    rw [← Real.sq_sqrt hu0.le, Real.log_pow]; push_cast; ring
  rw [shannonKernel, div_le_iff₀ (sub_pos.mpr hu1), show -(u * Real.log u) =
    2 * w * (w * (-Real.log w)) by rw [hlog, ← Real.sq_sqrt hu0.le]; ring]
  exact mul_le_mul_of_nonneg_left ((mul_neg_log_le_one_sub hw0 hw1).trans
    (by nlinarith [Real.sq_sqrt hu0.le])) (by positivity)
private lemma log_factor_uniform_bound {u p : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hp : 1 < p) :
    0 ≤ (p - 1) * shannonKernel u - Real.log ((1 - u ^ p) / (1 - u)) ∧
      (p - 1) * shannonKernel u - Real.log ((1 - u ^ p) / (1 - u)) ≤
        9 * (p - 1) ^ 2 * Real.sqrt u := by
  set eps := p - 1; set t := eps * (-Real.log u); set r := u / (1 - u)
  have heps : 0 < eps := sub_pos.mpr hp; have hr : 0 < r := div_pos hu0 (sub_pos.mpr hu1)
  have ht : 0 < t := mul_pos heps (neg_pos.mpr (Real.log_neg hu0 hu1))
  have hup : u ^ p = u * Real.exp (-t) := by
    rw [show p = 1 + eps by ring, Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0]
    congr 2; dsimp [t]; ring
  set x := r * (1 - Real.exp (-t))
  have hg_eq : (1 - u ^ p) / (1 - u) = 1 + x := by
    rw [hup]; dsimp [x, r]; field_simp [(sub_pos.mpr hu1).ne']; ring
  have hx_nn : 0 ≤ x := mul_nonneg hr.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hrt_eq : eps * shannonKernel u = r * t := by dsimp [shannonKernel, r, t]; ring
  have hx_le : x ≤ r * t := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-t)]) hr.le
  refine ⟨by
    rw [hrt_eq, hg_eq]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)], ?_⟩
  let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2 - (z - (1 - Real.exp (-z)))
  have hf z : HasDerivAt f (z - 1 + Real.exp (-z)) z := (((hasDerivAt_pow 2 z).div_const 2).sub
    ((hasDerivAt_id z).sub ((hasDerivAt_const z 1).sub (hasDerivAt_neg z).exp))).congr_deriv
    (by simp; ring)
  have hquad_exp : 0 ≤ t ^ 2 / 2 - (t - (1 - Real.exp (-t))) :=
    (monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ ↦ (hf z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hf z).differentiableAt.differentiableWithinAt) fun z _ ↦ by
        rw [(hf z).deriv]; linarith [Real.add_one_le_exp (-z)])
      Set.self_mem_Ici ht.le ht.le |>.trans_eq' (by simp [f])
  let g : ℝ → ℝ := fun z ↦ Real.log (1 + z) - (z - z ^ 2 / 2)
  have hg : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt g (z ^ 2 / (1 + z)) z := fun z hz ↦
    ((((hasDerivAt_const z 1).add (hasDerivAt_id z)).log
        (by simp; linarith [Set.mem_Ici.mp hz])).sub
      ((hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).div_const 2))).congr_deriv
      (by simp; field_simp [show 1 + z ≠ 0 by linarith [Set.mem_Ici.mp hz]]; ring)
  have hquad_log : 0 ≤ Real.log (1 + x) - (x - x ^ 2 / 2) :=
    (monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z hz ↦ (hg z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hg z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ by
        rw [(hg z (interior_subset hz)).deriv]; have : 0 ≤ z := interior_subset hz; positivity)
      Set.self_mem_Ici hx_nn hx_nn |>.trans_eq' (by simp [g])
  have hulog2 : u * (Real.log u) ^ 2 / (1 - u) ≤ 16 * Real.sqrt u := by
    set w := Real.sqrt (Real.sqrt u); have hsu := Real.sqrt_pos.mpr hu0
    have hw0 := Real.sqrt_pos.mpr hsu; have hw1 : w < 1 := (Real.sqrt_lt_sqrt hsu.le
      ((Real.sqrt_lt_sqrt hu0.le hu1).trans_eq Real.sqrt_one)).trans_eq Real.sqrt_one
    have hsq1 : w ^ 2 = Real.sqrt u := Real.sq_sqrt hsu.le
    have hu4 : u = w ^ 4 := by rw [← Real.sq_sqrt hu0.le, ← hsq1]; ring
    have h1u : (1 - w) ^ 2 ≤ 1 - u := by
      have : 0 ≤ (1 - w) * (2 * w + w ^ 2 + w ^ 3) := mul_nonneg (by linarith) (by positivity)
      rw [hu4]; linarith
    rw [div_le_iff₀ (sub_pos.mpr hu1), show u * (Real.log u) ^ 2 =
      16 * Real.sqrt u * (w * (-Real.log w)) ^ 2 by
      rw [show Real.log u = 4 * Real.log w by rw [hu4, Real.log_pow]; push_cast; ring, ← hsq1, hu4]
      ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0.le
      (neg_nonneg.mpr (Real.log_nonpos hw0.le hw1.le))) (mul_neg_log_le_one_sub hw0 hw1) 2)
      (by positivity)).trans (mul_le_mul_of_nonneg_left h1u (by positivity))
  have hp1 : r * t ^ 2 / 2 ≤ 8 * eps ^ 2 * Real.sqrt u := by
    rw [show r * t ^ 2 / 2 = eps ^ 2 * (u * (Real.log u) ^ 2 / (1 - u)) / 2 by dsimp [r, t]; ring]
    nlinarith [sq_nonneg eps]
  have hp2 : x ^ 2 / 2 ≤ eps ^ 2 * Real.sqrt u := by
    have hk2 : x ^ 2 ≤ (eps * shannonKernel u) ^ 2 := pow_le_pow_left₀ hx_nn (hrt_eq ▸ hx_le) 2
    have := mul_le_mul (shannonKernel_lt_one hu0 hu1).le (shannonKernel_le_two_sqrt hu0 hu1)
      (hu0.trans (lt_shannonKernel hu0 hu1)).le zero_le_one
    nlinarith [sq_nonneg eps]
  rw [hrt_eq, hg_eq]; nlinarith [mul_le_mul_of_nonneg_left hquad_exp hr.le]

/-- Kernel function `f(u) = -u * log u / (1 - u)` from Lemma `\label{lem:g-bounds}`. -/
noncomputable def gBoundsF (u : ℝ) : ℝ := -(u * Real.log u) / (1 - u)

/-- Definitional unfolding of `gBoundsF`. -/
lemma gBoundsF_def (u : ℝ) : gBoundsF u = -(u * Real.log u) / (1 - u) := by rfl

/-- Quadratic error envelope `G(u) = u * (log u)^2 / (2 * (1 - u)) + f(u)^2 / 2` from
Lemma `\label{lem:g-bounds}`. -/
noncomputable def gBoundsG (u : ℝ) : ℝ :=
  u * (Real.log u) ^ 2 / (2 * (1 - u)) + (gBoundsF u) ^ 2 / 2

/-- Definitional unfolding of `gBoundsG`. -/
lemma gBoundsG_def (u : ℝ) :
    gBoundsG u = u * (Real.log u) ^ 2 / (2 * (1 - u)) + (gBoundsF u) ^ 2 / 2 := by rfl

private lemma gBoundsF_eq_shannonKernel : gBoundsF = shannonKernel := rfl

private lemma log_le_sub_inv_div_two {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ (y - y⁻¹) / 2 := by
  let h : ℝ → ℝ := fun z ↦ (z - z⁻¹) / 2 - Real.log z
  have hcont : ContinuousOn h (Set.Ici 1) :=
    ((continuousOn_id.sub (continuousOn_inv₀.mono fun z hz ↦
      (zero_lt_one.trans_le (Set.mem_Ici.mp hz)).ne')).div_const 2).sub
      (Real.continuousOn_log.mono fun z hz ↦ (zero_lt_one.trans_le (Set.mem_Ici.mp hz)).ne')
  have hd : ∀ z ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt h ((z - 1) ^ 2 / (2 * z ^ 2)) z := fun z hz ↦ by
    rw [interior_Ici] at hz
    have hz0 : z ≠ 0 := (zero_lt_one.trans hz).ne'
    exact ((((hasDerivAt_id z).sub (hasDerivAt_inv hz0)).div_const 2).sub
      (Real.hasDerivAt_log hz0)).congr_deriv (by field_simp [hz0]; ring)
  have hmono : MonotoneOn h (Set.Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ by
      rw [(hd z hz).deriv]; positivity
  have h0 := hmono Set.self_mem_Ici hy hy
  dsimp [h] at h0; norm_num at h0; linarith

private lemma mul_log_sq_div_one_sub_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * (Real.log u) ^ 2 / (1 - u) ≤ 1 - u := by
  set w := Real.sqrt u
  have hw0 : 0 < w := Real.sqrt_pos.mpr hu0
  have hw1 : w < 1 := (Real.sqrt_lt_sqrt hu0.le hu1).trans_eq Real.sqrt_one
  have hlogw := log_le_sub_inv_div_two ((one_le_inv₀ hw0).mpr hw1.le)
  have hlog_neg : -Real.log u ≤ (1 - u) / w := by
    have hlog_eq : -Real.log u = 2 * Real.log w⁻¹ := by
      rw [Real.log_inv, show Real.log u = 2 * Real.log w by
        rw [← Real.sq_sqrt hu0.le, Real.log_pow]; push_cast; ring]; ring
    rw [hlog_eq]
    have hrhs : 2 * ((w⁻¹ - (w⁻¹)⁻¹) / 2) = (1 - u) / w := by
      rw [inv_inv, ← Real.sq_sqrt hu0.le]; field_simp [hw0.ne']; ring
    linarith
  have hsq : (Real.log u) ^ 2 ≤ ((1 - u) / w) ^ 2 := by
    rw [← neg_sq]
    exact pow_le_pow_left₀ (neg_nonneg.mpr (Real.log_nonpos hu0.le hu1.le)) hlog_neg 2
  rw [div_le_iff₀ (sub_pos.mpr hu1)]
  calc u * (Real.log u) ^ 2
      ≤ u * ((1 - u) / w) ^ 2 := mul_le_mul_of_nonneg_left hsq hu0.le
    _ = (1 - u) * (1 - u) := by
        rw [div_pow, Real.sq_sqrt hu0.le]; field_simp [hu0.ne']

/-- **Uniform kernel/logarithm sandwich (`\label{eq:g-sandwich}`, L735):**
for `ε > 0` and `u ∈ (0, 1)`,
`0 ≤ ε * gBoundsF u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) ≤ ε ^ 2 * gBoundsG u ≤ ε ^ 2`. -/
theorem eq_g_sandwich {ε u : ℝ} (hε : 0 < ε) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ε * gBoundsF u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) ∧
      ε * gBoundsF u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) ≤ ε ^ 2 * gBoundsG u ∧
      ε ^ 2 * gBoundsG u ≤ ε ^ 2 := by
  obtain ⟨hu0, hu1⟩ := hu
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  have hfpos : 0 < gBoundsF u := by
    rw [gBoundsF_eq_shannonKernel]; exact hu0.trans (lt_shannonKernel hu0 hu1)
  have hflt : gBoundsF u < 1 := by
    rw [gBoundsF_eq_shannonKernel]; exact shannonKernel_lt_one hu0 hu1
  set t := ε * (-Real.log u)
  set r := u / (1 - u)
  have hr : 0 < r := div_pos hu0 (sub_pos.mpr hu1)
  have ht : 0 < t := mul_pos hε (neg_pos.mpr (Real.log_neg hu0 hu1))
  have hup : u ^ (1 + ε) = u * Real.exp (-t) := by
    rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0]
    congr 2; dsimp [t]; ring
  set x := r * (1 - Real.exp (-t))
  have hg_eq : (1 - u ^ (1 + ε)) / (1 - u) = 1 + x := by
    rw [hup]; dsimp [x, r]; field_simp [h1u]; ring
  have hx_nn : 0 ≤ x :=
    mul_nonneg hr.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hrt_eq : ε * gBoundsF u = r * t := by rw [gBoundsF_def]; dsimp [r, t]; ring
  have hx_le : x ≤ r * t :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-t)]) hr.le
  have hlo : 0 ≤ ε * gBoundsF u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) := by
    rw [hrt_eq, hg_eq]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  let φ : ℝ → ℝ := fun z ↦ z ^ 2 / 2 - (z - (1 - Real.exp (-z)))
  have hφ z : HasDerivAt φ (z - 1 + Real.exp (-z)) z :=
    (((hasDerivAt_pow 2 z).div_const 2).sub
      ((hasDerivAt_id z).sub ((hasDerivAt_const z 1).sub (hasDerivAt_neg z).exp))).congr_deriv
      (by simp; ring)
  have hquad_exp : 0 ≤ t ^ 2 / 2 - (t - (1 - Real.exp (-t))) :=
    (monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ ↦ (hφ z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hφ z).differentiableAt.differentiableWithinAt) fun z _ ↦ by
        rw [(hφ z).deriv]; linarith [Real.add_one_le_exp (-z)])
      Set.self_mem_Ici ht.le ht.le |>.trans_eq' (by simp [φ])
  let ψ : ℝ → ℝ := fun z ↦ Real.log (1 + z) - (z - z ^ 2 / 2)
  have hψ : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt ψ (z ^ 2 / (1 + z)) z := fun z hz ↦
    ((((hasDerivAt_const z 1).add (hasDerivAt_id z)).log
        (by simp; linarith [Set.mem_Ici.mp hz])).sub
      ((hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).div_const 2))).congr_deriv
      (by simp; field_simp [show 1 + z ≠ 0 by linarith [Set.mem_Ici.mp hz]]; ring)
  have hquad_log : 0 ≤ Real.log (1 + x) - (x - x ^ 2 / 2) :=
    (monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z hz ↦ (hψ z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hψ z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ by
        rw [(hψ z (interior_subset hz)).deriv]; have : 0 ≤ z := interior_subset hz; positivity)
      Set.self_mem_Ici hx_nn hx_nn |>.trans_eq' (by simp [ψ])
  have hx2 : x ^ 2 ≤ (r * t) ^ 2 := pow_le_pow_left₀ hx_nn hx_le 2
  have hG_eq : ε ^ 2 * gBoundsG u = r * t ^ 2 / 2 + (r * t) ^ 2 / 2 := by
    rw [← hrt_eq, gBoundsG_def, gBoundsF_def]; dsimp [r, t]; field_simp [h1u]
  have hmid : ε * gBoundsF u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) ≤ ε ^ 2 * gBoundsG u := by
    rw [hg_eq, hG_eq, hrt_eq]
    have hx_exp : r * t - x ≤ r * t ^ 2 / 2 := by
      dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left hquad_exp hr.le]
    linarith [hx2, hquad_log]
  have hG_le : gBoundsG u ≤ 1 := by
    have hsq_f : (gBoundsF u) ^ 2 ≤ 1 := by nlinarith
    have h1 := mul_log_sq_div_one_sub_le hu0 hu1
    have hhalf : u * (Real.log u) ^ 2 / (2 * (1 - u)) =
        (u * (Real.log u) ^ 2 / (1 - u)) / 2 := by field_simp [h1u]
    rw [gBoundsG_def, hhalf]; linarith
  exact ⟨hlo, hmid, by nlinarith [sq_nonneg ε]⟩

/-- **Elementary bounds and boundary limits (`\label{lem:g-bounds}`,
L724–754):** for every `ε > 0` and `u ∈ (0, 1)`,
1. `0 ≤ ε * gBoundsF u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) ≤ ε ^ 2 * gBoundsG u ≤ ε ^ 2`;
2. `gBoundsF` is strictly increasing on `(0, 1)` with `0 < gBoundsF u < 1`;
3. `gBoundsF u → 0` as `u → 0⁺` and `gBoundsF u → 1` as `u → 1⁻`. -/
theorem lem_g_bounds :
    (∀ ε : ℝ, 0 < ε → ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ ε * gBoundsF u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) ∧
        ε * gBoundsF u - Real.log ((1 - u ^ (1 + ε)) / (1 - u)) ≤ ε ^ 2 * gBoundsG u ∧
        ε ^ 2 * gBoundsG u ≤ ε ^ 2) ∧
      StrictMonoOn gBoundsF (Set.Ioo 0 1) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < gBoundsF u ∧ gBoundsF u < 1) ∧
      Tendsto gBoundsF (𝓝[>] 0) (𝓝 0) ∧
      Tendsto gBoundsF (𝓝[<] 1) (𝓝 1) := by
  refine ⟨fun ε hε u hu ↦ eq_g_sandwich hε hu,
    gBoundsF_eq_shannonKernel ▸ shannonKernel_strictMonoOn, fun u ⟨hu0, hu1⟩ ↦ ?_, ?_, ?_⟩
  · rw [gBoundsF_eq_shannonKernel]
    exact ⟨hu0.trans (lt_shannonKernel hu0 hu1), shannonKernel_lt_one hu0 hu1⟩
  · have hnum : Tendsto (fun u : ℝ ↦ -(u * Real.log u)) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).neg
    have hden : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 0) (𝓝 1) := by
      simpa using (by fun_prop : Continuous fun u : ℝ ↦ 1 - u).tendsto (0 : ℝ)
    rw [show gBoundsF = fun u : ℝ ↦ -(u * Real.log u) / (1 - u) from funext gBoundsF_def]
    simpa [Pi.div_def] using (hnum.div hden one_ne_zero).mono_left nhdsWithin_le_nhds
  · have hsl : Tendsto (slope Real.log 1) (𝓝[<] 1) (𝓝 1) := by
      simpa using ((Real.hasDerivAt_log one_ne_zero).tendsto_slope).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)
    have hmul : Tendsto (fun u : ℝ ↦ u * slope Real.log 1 u) (𝓝[<] 1) (𝓝 1) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 1)).mul hsl
    refine hmul.congr' (eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ?_)
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu)
    have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hu)
    rw [slope_def_field, Real.log_one, sub_zero, gBoundsF_def]
    field_simp [h1u, hu1]; ring

/-- Integrand `F(s) = -φ(s) * log φ(s) / (1 - φ(s))` for `s > 0` (`1` at `s ≤ 0`). -/
noncomputable def shannonLimitIntegrand (π : PMF I) (s : ℝ) : ℝ :=
  if 0 < s then -(shannonPhi π s * Real.log (shannonPhi π s)) / (1 - shannonPhi π s) else 1
/-- Definitional unfolding of `shannonLimitIntegrand`. -/
lemma shannonLimitIntegrand_def (π : PMF I) (s : ℝ) : shannonLimitIntegrand π s =
    if 0 < s then -(shannonPhi π s * Real.log (shannonPhi π s)) / (1 - shannonPhi π s) else 1 := by
  rfl
/-- Small-`p` limiting constant `C(π) = exp (∫_0^∞ F(s) ds)`. -/
noncomputable def shannonLimit (π : PMF I) : ℝ :=
  Real.exp (∫ s in Set.Ioi (0 : ℝ), shannonLimitIntegrand π s)
/-- Definitional unfolding of `shannonLimit`. -/
lemma shannonLimit_def (π : PMF I) :
    shannonLimit π = Real.exp (∫ s in Set.Ioi (0 : ℝ), shannonLimitIntegrand π s) := by rfl
private lemma shannonLimitIntegrand_eq_kernel {π : PMF I} {s : ℝ} (hs : 0 < s) :
    shannonLimitIntegrand π s = shannonKernel (shannonPhi π s) := by
  simp [shannonLimitIntegrand_def, hs, shannonKernel]

/-- On `[0, ∞)`, `shannonPhi π s ≤ shannonLimitIntegrand π s ≤ 1` for non-degenerate `π`. -/
lemma shannonPhi_le_shannonLimitIntegrand_le_one {π : PMF I} (hπ : IsNonDegenerate π)
    {s : ℝ} (hs : 0 ≤ s) :
    shannonPhi π s ≤ shannonLimitIntegrand π s ∧ shannonLimitIntegrand π s ≤ 1 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [shannonLimitIntegrand_def]
  · rw [shannonLimitIntegrand_eq_kernel hs_pos]
    exact ⟨(lt_shannonKernel (shannonPhi_pos π hs) (shannonPhi_lt_one hπ hs_pos)).le,
      (shannonKernel_lt_one (shannonPhi_pos π hs) (shannonPhi_lt_one hπ hs_pos)).le⟩

/-- `0 < shannonLimitIntegrand π s` on `[0, ∞)` for non-degenerate `π`. -/
lemma shannonLimitIntegrand_pos {π : PMF I} (hπ : IsNonDegenerate π) {s : ℝ} (hs : 0 ≤ s) :
    0 < shannonLimitIntegrand π s :=
  (shannonPhi_pos π hs).trans_le (shannonPhi_le_shannonLimitIntegrand_le_one hπ hs).1

/-- `shannonLimitIntegrand π` is strictly antitone on `[0, ∞)` for non-degenerate `π`. -/
lemma shannonLimitIntegrand_strictAntiOn {π : PMF I} (hπ : IsNonDegenerate π) :
    StrictAntiOn (shannonLimitIntegrand π) (Set.Ici 0) := by
  intro s hs t _ hst; rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
  · rw [shannonLimitIntegrand_eq_kernel hst]; simpa [shannonLimitIntegrand_def] using
      shannonKernel_lt_one (shannonPhi_pos π hst.le) (shannonPhi_lt_one hπ hst)
  · rw [shannonLimitIntegrand_eq_kernel hs_pos, shannonLimitIntegrand_eq_kernel (hs_pos.trans hst)]
    exact shannonKernel_strictMonoOn
      ⟨shannonPhi_pos π (hs_pos.trans hst).le, shannonPhi_lt_one hπ (hs_pos.trans hst)⟩
      ⟨shannonPhi_pos π hs_pos.le, shannonPhi_lt_one hπ hs_pos⟩
      (shannonPhi_strictAntiOn hπ hs (hs_pos.trans hst).le hst)

/-- `shannonLimitIntegrand π` is continuous on `[0, ∞)` for non-degenerate `π`. -/
lemma shannonLimitIntegrand_continuousOn {π : PMF I} (hπ : IsNonDegenerate π) :
    ContinuousOn (shannonLimitIntegrand π) (Set.Ici 0) := by
  intro s hs; rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
  · rw [ContinuousWithinAt, show shannonLimitIntegrand π 0 = 1 by simp [shannonLimitIntegrand_def]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := shannonPhi π)
      (by simpa using (shannonPhi_continuousOn π 0 Set.self_mem_Ici).tendsto) tendsto_const_nhds
      ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with t ht
    exacts [(shannonPhi_le_shannonLimitIntegrand_le_one hπ ht).1,
      (shannonPhi_le_shannonLimitIntegrand_le_one hπ ht).2]
  · have hcomp : ContinuousWithinAt (fun t ↦ shannonKernel (shannonPhi π t)) (Set.Ioi 0) s :=
      (shannonKernel_continuousOn.continuousWithinAt
        ⟨shannonPhi_pos π hs, shannonPhi_lt_one hπ hs_pos⟩).comp
        ((shannonPhi_continuousOn π s hs).mono Set.Ioi_subset_Ici_self)
        fun t ht ↦ ⟨shannonPhi_pos π ht.le, shannonPhi_lt_one hπ ht⟩
    exact ((hcomp.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      shannonLimitIntegrand_eq_kernel ht) (shannonLimitIntegrand_eq_kernel hs_pos)).continuousAt
      (Ioi_mem_nhds hs_pos)).continuousWithinAt

/-- Exponential decay of `shannonLimitIntegrand π` and integrability on `Set.Ioi 0`. -/
lemma shannonLimitIntegrand_integrableOn {π : PMF I} (hπ : IsNonDegenerate π) :
    IntegrableOn (shannonLimitIntegrand π) (Set.Ioi 0) := by
  set q := ⨆ i : I, (π i).toReal; set c := -Real.log q / 2
  have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg (iSup_toReal_pos π)
    (iSup_toReal_lt_one hπ))) two_pos
  refine integrable_of_isBigO_exp_neg hc (shannonLimitIntegrand_continuousOn hπ)
    (Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hphi_le : shannonPhi π s ≤ Real.exp (-2 * c * s) :=
    (shannonPhi_le_iSup_rpow hπ hs.le).trans_eq
      (by rw [Real.rpow_def_of_pos (iSup_toReal_pos π) s]; congr 1; dsimp [c]; ring)
  have hsqrt : Real.sqrt (shannonPhi π s) ≤ Real.exp (-c * s) := by
    rw [← Real.sqrt_sq (Real.exp_pos (-c * s)).le, sq, ← Real.exp_add]
    exact Real.sqrt_le_sqrt (hphi_le.trans_eq (by congr 1; ring))
  rw [Real.norm_of_nonneg (shannonLimitIntegrand_pos hπ hs.le).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, shannonLimitIntegrand_eq_kernel hs]
  exact (shannonKernel_le_two_sqrt (shannonPhi_pos π hs.le) (shannonPhi_lt_one hπ hs)).trans
    (mul_le_mul_of_nonneg_left hsqrt two_pos.le)

/-- Strict lower bound `1 < shannonLimit π` for every non-degenerate `π`. -/
theorem one_lt_shannonLimit {π : PMF I} (hπ : IsNonDegenerate π) : 1 < shannonLimit π := by
  rw [shannonLimit_def, Real.one_lt_exp_iff]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun s ↦ if hs : 0 ≤ s then
    (shannonLimitIntegrand_pos hπ hs).le else by simp [shannonLimitIntegrand_def, show ¬ 0 < s by
      linarith]) (shannonLimitIntegrand_integrableOn hπ)).mpr ?_
  exact (by simp : (0 : ℝ≥0∞) < volume (Set.Ioi (0 : ℝ))).trans_le (measure_mono fun s hs ↦
    ⟨(shannonLimitIntegrand_pos hπ hs.le).ne', hs⟩)

/-- **Antitone integral sandwich on `(0, ∞)`**: for `F` antitone and nonnegative on `[0, ∞)` and
integrable on `(0, ∞)`, and any `h > 0`,
`h * ∑' n, F ((n + 1) * h) ≤ ∫ s in Set.Ioi 0, F s ≤ h * F 0 + h * ∑' n, F ((n + 1) * h)`. -/
theorem antitone_integral_Ioi_sandwich {F : ℝ → ℝ} (hF_anti : AntitoneOn F (Set.Ici 0))
    (hF_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ F s) (hF_int : IntegrableOn F (Set.Ioi 0))
    {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℕ ↦ F ((n + 1 : ℝ) * h)) ∧
      h * ∑' n : ℕ, F ((n + 1 : ℝ) * h) ≤ ∫ s in Set.Ioi (0 : ℝ), F s ∧
      ∫ s in Set.Ioi (0 : ℝ), F s ≤ h * F 0 + h * ∑' n : ℕ, F ((n + 1 : ℝ) * h) := by
  let S : ℕ → Set ℝ := fun n ↦ Set.Ioc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)
  have hIoi : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, S n := by
    ext s; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc, S]
    refine ⟨fun hs ↦ ?_, fun ⟨n, hs1, _⟩ ↦ (mul_nonneg (Nat.cast_nonneg n) hh.le).trans_lt hs1⟩
    set k := Nat.ceil (s / h); have hk := Nat.ceil_pos.mpr (div_pos hs hh)
    exact ⟨k - 1, by rw [← lt_div_iff₀ hh, ← Nat.lt_ceil]; omega,
      by rw [Nat.sub_add_cancel hk, ← div_le_iff₀ hh]; exact Nat.le_ceil (s / h)⟩
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
    have hlt {a b : ℕ} (hab : a < b) : Disjoint (S a) (S b) := Set.disjoint_left.mpr fun _ ha hb ↦
      ((ha.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh.le)).trans_lt hb.1).false
    exact hij.lt_or_gt.elim hlt fun hji ↦ (hlt hji).symm
  have hhas := hIoi ▸ hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj (hIoi ▸ hF_int)
  have hpiece (n : ℕ) : h * F (((n + 1 : ℕ) : ℝ) * h) ≤ ∫ s in S n, F s ∧
      ∫ s in S n, F s ≤ h * F ((n : ℝ) * h) := by
    have hc (c : ℝ) : IntegrableOn (fun _ ↦ c) (S n) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have hvol : ∫ _ in S n, (1 : ℝ) = h := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
        show ((n + 1 : ℕ) : ℝ) * h - (n : ℝ) * h = h by push_cast; ring,
        ENNReal.toReal_ofReal hh.le]
    have hlo := setIntegral_mono_on (hc _) ((hIoi ▸ hF_int).mono_set (Set.subset_iUnion S n))
      measurableSet_Ioc fun s hs ↦ hF_anti (mul_nonneg (Nat.cast_nonneg _) hh.le |>.trans hs.1.le)
        (mul_nonneg (Nat.cast_nonneg _) hh.le) hs.2
    have hhi := setIntegral_mono_on ((hIoi ▸ hF_int).mono_set (Set.subset_iUnion S n)) (hc _)
      measurableSet_Ioc fun s hs ↦ hF_anti (mul_nonneg (Nat.cast_nonneg _) hh.le)
        (mul_nonneg (Nat.cast_nonneg _) hh.le |>.trans hs.1.le) hs.1.le
    rw [setIntegral_const, smul_eq_mul, ← setIntegral_one_eq_measureReal, hvol] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hsum_lo_h := Summable.of_nonneg_of_le (fun n ↦ mul_nonneg hh.le
    (hF_nn _ (Set.mem_Ici.mpr (by positivity)))) (fun n ↦ (hpiece n).1) hhas.summable
  have hsum_lo : Summable (fun n : ℕ ↦ F ((n + 1 : ℝ) * h)) := by
    simpa [Nat.cast_add, Nat.cast_one] using (hsum_lo_h.mul_left h⁻¹).congr fun n ↦ by simp [hh.ne']
  have hsum_hi : Summable (fun n : ℕ ↦ h * F ((n : ℝ) * h)) := by
    rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add, Nat.cast_one] using hsum_lo.mul_left h
  have hhi_eq : (∑' n : ℕ, h * F ((n : ℝ) * h)) = h * F 0 + h * ∑' n : ℕ, F ((n + 1 : ℝ) * h) := by
    rw [hsum_hi.tsum_eq_zero_add, ← tsum_mul_left, Nat.cast_zero, zero_mul]
    congr 2; ext n; push_cast; rfl
  have hlo_eq : (∑' n : ℕ, h * F (((n + 1 : ℕ) : ℝ) * h)) = h * ∑' n : ℕ, F ((n + 1 : ℝ) * h) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by push_cast; rfl
  exact ⟨hsum_lo, hhas.tsum_eq ▸ hlo_eq ▸ hsum_lo_h.tsum_le_tsum (fun n ↦ (hpiece n).1)
    hhas.summable, hhas.tsum_eq ▸ hhi_eq ▸ hhas.summable.tsum_le_tsum (fun n ↦ (hpiece n).2)
    hsum_hi⟩

/-- **Small-`p` Shannon limit**:
as `p → 1⁺`, `productET π p → shannonLimit π`. -/
theorem tendsto_productET_nhdsGT_one {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (productET π) (𝓝[>] 1) (𝓝 (shannonLimit π)) := by
  set L := ∫ s in Set.Ioi (0 : ℝ), shannonLimitIntegrand π s
  set q := ⨆ i : I, (π i).toReal; set c := -Real.log q / 2
  have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg (iSup_toReal_pos π)
    (iSup_toReal_lt_one hπ))) two_pos
  have hlog_tend : Tendsto Real.log (𝓝[>] 1) (𝓝 0) := by
    simpa [ContinuousWithinAt, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).continuousWithinAt
  have hratio_tend : Tendsto (fun p : ℝ ↦ (p - 1) / Real.log p) (𝓝[>] 1) (𝓝 1) :=
    ((by simpa using (((Real.hasDerivAt_log one_ne_zero).tendsto_slope).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).inv₀ (by norm_num) :
      Tendsto (fun p : ℝ ↦ (slope Real.log 1 p)⁻¹) (𝓝[>] 1) (𝓝 1))).congr'
      (eventually_of_mem self_mem_nhdsWithin fun p _ ↦ by
        rw [slope_def_field, Real.log_one, sub_zero, inv_div])
  have hsand_eq {p : ℝ} (hp : 1 < p) := antitone_integral_Ioi_sandwich
    (shannonLimitIntegrand_strictAntiOn hπ).antitoneOn
    (fun s hs ↦ (shannonLimitIntegrand_pos hπ hs).le)
    (shannonLimitIntegrand_integrableOn hπ) (Real.log_pos hp)
  have hsand_tend : Tendsto (fun p : ℝ ↦ Real.log p *
      ∑' n : ℕ, shannonLimitIntegrand π ((n + 1 : ℝ) * Real.log p)) (𝓝[>] 1) (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [L] using tendsto_const_nhds.sub hlog_tend) tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with p hp
    · have h2 := (hsand_eq (Set.mem_Ioi.mp hp)).2.2
      rw [show shannonLimitIntegrand π 0 = 1 by simp [shannonLimitIntegrand_def], mul_one] at h2
      linarith
    · exact (hsand_eq (Set.mem_Ioi.mp hp)).2.1
  let A : ℝ → ℝ := fun p ↦ (p - 1) * ∑' n : ℕ, shannonLimitIntegrand π ((n + 1) * Real.log p)
  let B : ℝ → ℝ := fun p ↦ ∑' n : ℕ,
    Real.log ((1 - (renyiOrderSum π p (n + 1)) ^ p) / (1 - renyiOrderSum π p (n + 1)))
  have hA_tend : Tendsto A (𝓝[>] 1) (𝓝 L) := by
    have hmul := hratio_tend.mul hsand_tend; rw [one_mul] at hmul
    refine hmul.congr' (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_)
    have : Real.log p ≠ 0 := (Real.log_pos (Set.mem_Ioi.mp hp)).ne'; dsimp [A]; field_simp
  have hrem_upper_tend : Tendsto (fun p : ℝ ↦
      9 * (p - 1) ^ 2 * (Real.exp (-c * Real.log p) / (1 - Real.exp (-c * Real.log p))))
      (𝓝[>] 1) (𝓝 0) := by
    have hcl := (tendsto_const_nhds (x := -c)).mul hlog_tend
    have h1 : Tendsto (fun p : ℝ ↦ (Real.exp (-c * Real.log p) - 1) / (-c * Real.log p))
        (𝓝[>] 1) (𝓝 1) := ((by simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope :
        Tendsto (slope Real.exp 0) (𝓝[≠] 0) (𝓝 1)).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun p ↦ -c * Real.log p)
          (by simpa using hcl) (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ mul_ne_zero
            (neg_ne_zero.mpr hc.ne') (Real.log_pos (Set.mem_Ioi.mp hp)).ne'))).congr fun p ↦ by
        simp [slope_def_field]
    have hden_tend : Tendsto (fun p : ℝ ↦ (p - 1) / (1 - Real.exp (-c * Real.log p)))
        (𝓝[>] 1) (𝓝 c⁻¹) := by
      have hdiv0 := (hratio_tend.const_mul c⁻¹).div h1 one_ne_zero; rw [mul_one, div_one] at hdiv0
      refine hdiv0.congr' (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_)
      have hp1 : 1 < p := Set.mem_Ioi.mp hp; have : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
      have : 1 - Real.exp (-c * Real.log p) ≠ 0 := sub_ne_zero.mpr
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hc)
          (Real.log_pos hp1))).ne'
      rw [Pi.div_apply, show Real.exp (-c * Real.log p) - 1 =
        -(1 - Real.exp (-c * Real.log p)) by ring]; field_simp
    have hp_sub : Tendsto (fun p : ℝ ↦ 9 * (p - 1)) (𝓝[>] 1) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 1)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 9
    simpa [mul_assoc] using ((hp_sub.mul (by simpa using hcl.rexp)).mul hden_tend).congr
      fun p ↦ by simp only [div_eq_mul_inv]; ring
  have hU_eq {p : ℝ} (hp : 1 < p) (n : ℕ) :
      renyiOrderSum π p (n + 1) = shannonPhi π ((n + 1 : ℝ) * Real.log p) := by
    rw [shannonPhi_eq_renyiOrderSum, renyiOrderSum_def, powerSum_def, renyiOrderSum_def,
      powerSum_def, pow_one, show Real.exp ((n + 1 : ℝ) * Real.log p) = p ^ (n + 1) by
        rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by norm_cast, Real.exp_nat_mul,
          Real.exp_log (zero_lt_one.trans hp)]]
  have hAB_tend : Tendsto (fun p : ℝ ↦ A p - B p) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem_upper_tend ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with p hp
    · have hp1 : 1 < p := Set.mem_Ioi.mp hp; have hsF := (hsand_eq hp1).1.mul_left (p - 1)
      dsimp only [A, B]; rw [← tsum_mul_left, ← hsF.tsum_sub (summable_log_productET_factor hπ hp1)]
      refine tsum_nonneg fun n ↦ ?_
      have hs_pos : 0 < (n + 1 : ℝ) * Real.log p := mul_pos (by positivity) (Real.log_pos hp1)
      rw [shannonLimitIntegrand_eq_kernel hs_pos, ← hU_eq hp1 n]
      exact (log_factor_uniform_bound (renyiOrderSum_pos π hp1.le (n + 1))
        (renyiOrderSum_lt_one hπ hp1 (Nat.le_add_left 1 n)) hp1).1
    · have hp1 : 1 < p := Set.mem_Ioi.mp hp; have hsF := (hsand_eq hp1).1.mul_left (p - 1)
      have hsB := summable_log_productET_factor hπ hp1; set r := Real.exp (-c * Real.log p)
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.log_pos hp1])
      have hgeom : Summable (fun n : ℕ ↦ 9 * (p - 1) ^ 2 * (r * r ^ n)) :=
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left r).mul_left _
      dsimp only [A, B]; rw [← tsum_mul_left, ← hsF.tsum_sub hsB]
      refine ((hsF.sub hsB).tsum_le_tsum (fun n ↦ ?_) hgeom).trans_eq (by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr1]; ring)
      have hs_pos : 0 < (n + 1 : ℝ) * Real.log p := mul_pos (by positivity) (Real.log_pos hp1)
      have hphi : shannonPhi π ((n + 1 : ℝ) * Real.log p) ≤ (r * r ^ n) ^ 2 :=
        (shannonPhi_le_iSup_rpow hπ hs_pos.le).trans_eq (by
          rw [Real.rpow_def_of_pos (iSup_toReal_pos π)]; dsimp [r]; rw [← Real.exp_nat_mul,
            ← Real.exp_add, sq, ← Real.exp_add]; congr 1; dsimp [c]; ring)
      have hsqrt : Real.sqrt (renyiOrderSum π p (n + 1)) ≤ r * r ^ n := by
        rw [hU_eq hp1 n]; exact (Real.sqrt_le_sqrt hphi).trans_eq (Real.sqrt_sq (by positivity))
      rw [shannonLimitIntegrand_eq_kernel hs_pos, ← hU_eq hp1 n]
      exact (log_factor_uniform_bound (renyiOrderSum_pos π hp1.le (n + 1))
        (renyiOrderSum_lt_one hπ hp1 (Nat.le_add_left 1 n)) hp1).2.trans
        (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hlogET_tend : Tendsto (fun p : ℝ ↦ Real.log (productET π p)) (𝓝[>] 1) (𝓝 L) :=
    ((by simpa using hlog_tend.add (hA_tend.sub hAB_tend) :
        Tendsto (fun p : ℝ ↦ Real.log p + (A p - (A p - B p))) (𝓝[>] 1) (𝓝 L))).congr'
      (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ by
        dsimp only; rw [log_productET_eq hπ (Set.mem_Ioi.mp hp)]; dsimp [B]; ring)
  exact hlogET_tend.rexp.congr' (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ Real.exp_log
    ((zero_lt_one.trans (Set.mem_Ioi.mp hp)).trans (lt_productET hπ (Set.mem_Ioi.mp hp))))

/-- Explicit `Fin 5` distributions `(1/4, 1/4, 1/4, 1/4, 0)` and `(1/2, 1/8, 1/8, 1/8, 1/8)`
having equal Shannon entropy `2 * log 2` and strictly different `shannonLimit` (`C(π₁) < C(π₂)`). -/
theorem exists_shannonEntropy_eq_shannonLimit_lt :
    ∃ π₁ π₂ : PMF (Fin 5), IsNonDegenerate π₁ ∧ IsNonDegenerate π₂ ∧
      shannonEntropy π₁ = shannonEntropy π₂ ∧ shannonLimit π₁ < shannonLimit π₂ := by
  let x₁ : Fin 5 → ℝ := fun i ↦ if i.1 < 4 then 4⁻¹ else 0
  let x₂ : Fin 5 → ℝ := fun i ↦ if i.1 = 0 then 2⁻¹ else 8⁻¹
  let π₁ := pmfOfSimplex x₁ (fun i ↦ by dsimp [x₁]; split_ifs <;> norm_num)
    (by simp [Fin.sum_univ_five, x₁]; norm_num)
  let π₂ := pmfOfSimplex x₂ (fun i ↦ by dsimp [x₂]; split_ifs <;> norm_num)
    (by simp [Fin.sum_univ_five, x₂]; norm_num)
  have hπ₁ : IsNonDegenerate π₁ :=
    (isNonDegenerate_pmfOfSimplex_iff _ _ _).mpr fun i ↦ by dsimp [x₁]; split_ifs <;> norm_num
  have hπ₂ : IsNonDegenerate π₂ :=
    (isNonDegenerate_pmfOfSimplex_iff _ _ _).mpr fun i ↦ by dsimp [x₂]; split_ifs <;> norm_num
  have hH_eq : shannonEntropy π₁ = shannonEntropy π₂ := by
    have hH1 : InformationTheory.pmfShannonEntropyReal π₁ = 2 * Real.log 2 := by
      simp only [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_five, π₁,
        toReal_pmfOfSimplex_apply, x₁, Real.negMulLog]; norm_num
      rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
    have hH2 : InformationTheory.pmfShannonEntropyReal π₂ = 2 * Real.log 2 := by
      simp only [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_five, π₂,
        toReal_pmfOfSimplex_apply, x₂, Real.negMulLog]; norm_num
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num,
        Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
    simp only [shannonEntropy_def,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, hH1, hH2]
  have hF_lt : ∀ s ∈ Set.Ioi (0 : ℝ), shannonLimitIntegrand π₁ s < shannonLimitIntegrand π₂ s := by
    intro s hs; set e := Real.exp s; set t := (2⁻¹ : ℝ) ^ e
    have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) e
    have ht_lt : t < 2⁻¹ := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
        (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) (Real.one_lt_exp_iff.mpr hs)
    have hpowk (k : ℕ) : ((2⁻¹ : ℝ) ^ k) ^ e = t ^ k := by
      rw [← Real.rpow_natCast (2⁻¹ : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hp1 : shannonPhi π₁ s = 4 * t ^ 2 := by
      rw [shannonPhi_def, tsum_fintype, Fin.sum_univ_five]
      simp only [π₁, toReal_pmfOfSimplex_apply, x₁]; norm_num
      rw [show (1 / 4 : ℝ) = (2⁻¹ : ℝ) ^ (2 : ℕ) by norm_num, hpowk 2]; ring
    have hp2 : shannonPhi π₂ s = t + 4 * t ^ 3 := by
      rw [shannonPhi_def, tsum_fintype, Fin.sum_univ_five]
      simp only [π₂, toReal_pmfOfSimplex_apply, x₂]; norm_num
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 / 8 : ℝ) = (2⁻¹ : ℝ) ^ (3 : ℕ) by norm_num,
        hpowk 3]; ring
    have hphi_lt : shannonPhi π₁ s < shannonPhi π₂ s := by
      have : 0 < t * (2 * t - 1) ^ 2 := mul_pos ht0 (sq_pos_of_ne_zero (by linarith))
      linarith [show shannonPhi π₂ s - shannonPhi π₁ s = t * (2 * t - 1) ^ 2 by rw [hp1, hp2]; ring]
    rw [shannonLimitIntegrand_eq_kernel hs, shannonLimitIntegrand_eq_kernel hs]
    exact shannonKernel_strictMonoOn ⟨shannonPhi_pos π₁ hs.le, shannonPhi_lt_one hπ₁ hs⟩
      ⟨shannonPhi_pos π₂ hs.le, shannonPhi_lt_one hπ₂ hs⟩ hphi_lt
  have hint1 := shannonLimitIntegrand_integrableOn hπ₁
  have hint2 := shannonLimitIntegrand_integrableOn hπ₂
  have hpos_int : 0 < ∫ s in Set.Ioi (0 : ℝ),
      (shannonLimitIntegrand π₂ s - shannonLimitIntegrand π₁ s) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint2.sub hint1)).mpr ?_
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun s hs ↦ sub_nonneg.mpr (hF_lt s hs).le
    · exact (by simp : (0 : ℝ≥0∞) < volume (Set.Ioi (0 : ℝ))).trans_le (measure_mono fun s hs ↦
        ⟨sub_ne_zero.mpr (hF_lt s hs).ne', hs⟩)
  rw [integral_sub hint2 hint1, sub_pos] at hpos_int
  exact ⟨π₁, π₂, hπ₁, hπ₂, hH_eq, Real.exp_lt_exp.mpr hpos_int⟩

/-- For the symmetric binary source `PMF.uniformFintype (Fin 2)`,
`1 / H(π) = (Real.log 2)⁻¹ ∈ (1.44, 1.45)`. -/
theorem shannonEntropy_uniformFintype_fin2_inv :
    (shannonEntropy (PMF.uniformFintype (Fin 2))).toReal⁻¹ = (Real.log 2)⁻¹ ∧
      1.44 < (shannonEntropy (PMF.uniformFintype (Fin 2))).toReal⁻¹ ∧
      (shannonEntropy (PMF.uniformFintype (Fin 2))).toReal⁻¹ < 1.45 := by
  have hH : shannonEntropy (PMF.uniformFintype (Fin 2)) = ENNReal.ofReal (Real.log 2) := by
    rw [shannonEntropy_def]; simpa [Fintype.card_fin] using
      InformationTheory.pmfRenyiEntropy_of_apply_eq_inv_card 1
        (fun i : Fin 2 ↦ PMF.uniformFintype_apply i)
  have htoReal : (shannonEntropy (PMF.uniformFintype (Fin 2))).toReal = Real.log 2 := by
    rw [hH, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hlo : (1.44 : ℝ) < (Real.log 2)⁻¹ := (lt_inv_comm₀ (by norm_num)
    (Real.log_pos (by norm_num))).mpr (Real.log_two_lt_d9.trans (by norm_num))
  have hhi : (Real.log 2)⁻¹ < (1.45 : ℝ) := (inv_lt_comm₀ (Real.log_pos (by norm_num))
    (by norm_num)).mpr ((by norm_num : (1.45 : ℝ)⁻¹ < 0.6931471803).trans Real.log_two_gt_d9)
  exact ⟨by rw [htoReal], by rwa [htoReal], by rwa [htoReal]⟩

private noncomputable def binF (y : ℝ) : ℝ := (Real.log 2 + y)⁻¹
private noncomputable def binG (y : ℝ) : ℝ := if y = 0 then 1 else y / (Real.exp y - 1)
private noncomputable def binH (y : ℝ) : ℝ := binF y * binG y
private lemma binF_pos {y : ℝ} (hy : 0 ≤ y) : 0 < binF y :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) hy)
private lemma binG_pos {y : ℝ} (hy : 0 ≤ y) : 0 < binG y :=
  (eq_or_lt_of_le hy).elim (fun h ↦ by simp [binG, ← h])
    fun h ↦ by simp [binG, h.ne', div_pos h (sub_pos.mpr (Real.one_lt_exp_iff.mpr h))]
private lemma binF_convexOn : ConvexOn ℝ (Set.Ici 0) binF := by
  have hc2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (ContinuousOn.inv₀
    (continuousOn_const.add continuousOn_id) fun _ hy ↦ (add_pos_of_pos_of_nonneg hc2 hy).ne')
    (f' := fun y ↦ -((Real.log 2 + y) ^ 2)⁻¹) (f'' := fun y ↦ 2 * ((Real.log 2 + y) ^ 3)⁻¹)
    (fun y hy ↦ (((hasDerivAt_const y (Real.log 2)).add (hasDerivAt_id y)).inv
      (add_pos hc2 (by rwa [interior_Ici] at hy)).ne').congr_deriv
      (by simp [div_eq_mul_inv]) |>.hasDerivWithinAt)
    (fun y hy ↦ ((((hasDerivAt_const y (Real.log 2)).add (hasDerivAt_id y)).pow 2).inv
      (pow_ne_zero 2 (add_pos hc2 (by rwa [interior_Ici] at hy)).ne')).neg.congr_deriv
      (by simp; field_simp) |>.hasDerivWithinAt)
    fun y hy ↦ by have := add_pos hc2 (by rwa [interior_Ici] at hy); positivity
private lemma binG_continuousOn : ContinuousOn binG (Set.Ici 0) := by
  intro y hy; rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hy_pos
  · rw [ContinuousWithinAt, show binG 0 = 1 by simp [binG]]
    have h1 : Tendsto (fun z : ℝ ↦ (Real.exp z - 1) / z) (𝓝[>] 0) (𝓝 1) :=
      ((by simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope :
        Tendsto (slope Real.exp 0) (𝓝[≠] 0) (𝓝 1)).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).congr'
        (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by simp [slope_def_field])
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have h2 : Tendsto (fun z : ℝ ↦ z / (Real.exp z - 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa [inv_div] using h1.inv₀ one_ne_zero
    obtain ⟨d, hd, hsp⟩ := Metric.tendsto_nhdsWithin_nhds.mp h2 ε hε
    exact ⟨d, hd, fun z hz hd' ↦ (eq_or_lt_of_le (Set.mem_Ici.mp hz)).elim
      (fun h0 ↦ by subst h0; simpa [binG] using hε)
      (fun hz' ↦ by simpa [binG, hz'.ne'] using hsp hz' hd')⟩
  · exact (((ContinuousWithinAt.div continuousWithinAt_id
      (Real.continuous_exp.continuousWithinAt.sub continuousWithinAt_const)
      (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hy_pos).ne')).congr_of_eventuallyEq
      (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ by
        simp [binG, (Set.mem_Ioi.mp hz).ne']) (by simp [binG, hy_pos.ne'])).continuousAt
      (Ioi_mem_nhds hy_pos)).continuousWithinAt
private lemma binG_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt binG (((1 - y) * Real.exp y - 1) / (Real.exp y - 1) ^ 2) y :=
  (((hasDerivAt_id y).div ((Real.hasDerivAt_exp y).sub (hasDerivAt_const y (1 : ℝ)))
    (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hy).ne')).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hy) fun _ hz ↦
      by simp [binG, (Set.mem_Ioi.mp hz).ne'])).congr_deriv (by simp; ring)
private lemma binG_antitoneOn : AntitoneOn binG (Set.Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0) binG_continuousOn (fun _ hy ↦
    (binG_hasDerivAt (by rwa [interior_Ici] at hy)).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by
      rw [interior_Ici] at hy; rw [(binG_hasDerivAt hy).deriv]
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos y).ne'] at h1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
private lemma binG_convexOn : ConvexOn ℝ (Set.Ici 0) binG :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) binG_continuousOn
    (f' := fun y ↦ ((1 - y) * Real.exp y - 1) / (Real.exp y - 1) ^ 2)
    (f'' := fun y ↦ Real.exp y * ((y - 2) * Real.exp y + y + 2) / (Real.exp y - 1) ^ 3)
    (fun _ hy ↦ (binG_hasDerivAt (by rwa [interior_Ici] at hy)).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [interior_Ici] at hy
      have hn : HasDerivAt (fun z : ℝ ↦ (1 - z) * Real.exp z - 1) (-y * Real.exp y) y :=
        ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).mul (Real.hasDerivAt_exp y)).sub
          (hasDerivAt_const y (1 : ℝ))).congr_deriv (by simp; ring)
      have hd : HasDerivAt (fun z : ℝ ↦ (Real.exp z - 1) ^ 2)
          (2 * (Real.exp y - 1) * Real.exp y) y :=
        (((Real.hasDerivAt_exp y).sub (hasDerivAt_const y (1 : ℝ))).pow 2).congr_deriv (by simp)
      exact ((hn.div hd (pow_ne_zero 2 (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hy).ne'))
        ).congr_deriv (by field_simp; ring)).hasDerivWithinAt)
    fun y hy ↦ by
      rw [interior_Ici] at hy; let P : ℝ → ℝ := fun z ↦ (z - 2) * Real.exp z + (z + 2)
      have hP : MonotoneOn P (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun z _ ↦ by
          have hd : HasDerivAt P ((z - 1) * Real.exp z + 1) z :=
            ((((hasDerivAt_id z).sub (hasDerivAt_const z (2 : ℝ))).mul (Real.hasDerivAt_exp z)).add
              ((hasDerivAt_id z).add (hasDerivAt_const z (2 : ℝ)))).congr_deriv (by simp; ring)
          have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
          rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos z).ne'] at h1; rw [hd.deriv]; linarith
      have h0 := hP Set.self_mem_Ici hy.le hy.le; dsimp [P] at h0; norm_num at h0
      exact div_nonneg (mul_nonneg (Real.exp_pos y).le (by linarith))
        (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp hy.le)) 3)
private lemma binH_convexOn : ConvexOn ℝ (Set.Ici 0) binH :=
  binF_convexOn.mul binG_convexOn (fun _ hy ↦ (binF_pos hy).le) (fun _ hy ↦ (binG_pos hy).le)
    fun _ hx _ hy hlt ↦ inv_anti₀ (add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) hy)
      (by linarith [not_lt.mp fun hxy ↦ hlt.not_ge (binG_antitoneOn hx hy hxy.le)])
private lemma binH_continuousOn : ContinuousOn binH (Set.Ici 0) :=
  (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun _ hy ↦
    (add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) hy).ne').mul binG_continuousOn
private lemma binH_le_two_exp_neg {y : ℝ} (hy : 1 ≤ y) : binH y ≤ 2 * Real.exp (-y) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hF : binF y * y ≤ 1 := by
    rw [binF, inv_mul_le_one₀ (add_pos (Real.log_pos (by norm_num)) hy0)]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hexp : Real.exp y / 2 ≤ Real.exp y - 1 := by
    linarith [(by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr hy)]
  have hG : (Real.exp y - 1)⁻¹ ≤ 2 * Real.exp (-y) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy0)) (Real.exp_pos y)]; linarith
  rw [binH, binG, ite_eq_right_iff.mpr fun h ↦ absurd h hy0.ne', ← mul_div_assoc,
    div_eq_mul_inv (binF y * y)]
  exact (mul_le_mul hF hG (inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp hy0.le)))
    zero_le_one).trans_eq (by ring)
private lemma binH_integrableOn : IntegrableOn binH (Set.Ioi 0) := by
  refine integrable_of_isBigO_exp_neg one_pos binH_continuousOn (Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have hnn := mul_nonneg (binF_pos (by linarith)).le (binG_pos (by linarith)).le
  dsimp only [binH]; rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.exp_pos _).le,
    show -1 * y = -y by ring]; exact binH_le_two_exp_neg hy
private lemma integral_bin_eq_binH :
    (∫ s in Set.Ioi (0 : ℝ), shannonLimitIntegrand (PMF.uniformFintype (Fin 2)) s) =
      ∫ y in Set.Ioi (0 : ℝ), binH y := by
  let y : ℝ → ℝ := fun s ↦ Real.log 2 * (Real.exp s - 1)
  let y' : ℝ → ℝ := fun s ↦ Real.log 2 * Real.exp s
  have hc0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy_tend : Tendsto y atTop atTop := Filter.tendsto_atTop.mpr fun B ↦
    (Real.tendsto_exp_atTop.eventually_ge_atTop (B / Real.log 2 + 1)).mono fun s hs ↦ by
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hs 1) hc0.le
      rwa [add_sub_cancel_right, mul_div_cancel₀ _ hc0.ne'] at this
  have hy_eq {z : ℝ} (hz : 0 ≤ z) : y (Real.log (1 + z / Real.log 2)) = z := by
    dsimp [y]; rw [Real.exp_log (by linarith [div_nonneg hz hc0.le]), add_sub_cancel_left,
      mul_div_cancel₀ _ hc0.ne']
  have hy_im_Ici : y '' Set.Ici 0 = Set.Ici 0 := Set.ext fun z ↦
    ⟨by rintro ⟨s, hs, rfl⟩; exact mul_nonneg hc0.le (sub_nonneg.mpr (Real.one_le_exp hs)),
     fun hz ↦ ⟨Real.log (1 + z / Real.log 2),
       Real.log_nonneg (by linarith [div_nonneg hz hc0.le]), hy_eq hz⟩⟩
  have hy_im_Ioi : y '' Set.Ioi 0 = Set.Ioi 0 := Set.ext fun z ↦
    ⟨by rintro ⟨s, hs, rfl⟩; exact mul_pos hc0 (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)),
     fun hz ↦ ⟨Real.log (1 + z / Real.log 2), Real.log_pos (by linarith [div_pos hz hc0]),
       hy_eq hz.le⟩⟩
  have hcomp_eq : Set.EqOn (fun s ↦ (binH ∘ y) s * y' s)
      (shannonLimitIntegrand (PMF.uniformFintype (Fin 2))) (Set.Ioi 0) := fun s hs ↦ by
    have hys : 0 < y s := mul_pos hc0 (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs))
    have hphi : shannonPhi (PMF.uniformFintype (Fin 2)) s = Real.exp (-y s) := by
      rw [shannonPhi_def, tsum_fintype, Fin.sum_univ_two]
      simp only [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      rw [← two_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Real.log_inv,
        show (2 : ℝ) * Real.exp (-Real.log 2 * Real.exp s) = Real.exp (Real.log 2) *
          Real.exp (-Real.log 2 * Real.exp s) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
      congr 1; dsimp [y]; ring
    rw [shannonLimitIntegrand_eq_kernel hs, shannonKernel, hphi, Real.log_exp]
    dsimp [Function.comp, binH, binF, binG]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hys.ne', show y' s = Real.log 2 + y s by
      dsimp [y, y']; ring, Real.exp_neg]
    have : Real.log 2 + y s ≠ 0 := (add_pos hc0 hys).ne'
    have : Real.exp (y s) - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hys).ne'
    have : 1 - (Real.exp (y s))⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hys)).ne'
    field_simp
  have hchg := MeasureTheory.integral_comp_mul_deriv_Ioi (f' := y') (by fun_prop) hy_tend
    (fun s _ ↦ (((Real.hasDerivAt_exp s).sub (hasDerivAt_const s (1 : ℝ))).const_mul
      (Real.log 2)).congr_deriv (by simp [y']) |>.hasDerivWithinAt)
    (by rw [hy_im_Ioi]; exact binH_continuousOn.mono Set.Ioi_subset_Ici_self)
    (by rw [hy_im_Ici, integrableOn_Ici_iff_integrableOn_Ioi]; exact binH_integrableOn)
    (by rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (shannonLimitIntegrand_integrableOn (isNonDegenerate_uniformFintype (I := Fin 2)
          (by norm_num))).congr_fun (fun s hs ↦ (hcomp_eq hs).symm) measurableSet_Ioi)
  rw [show y 0 = 0 by simp [y]] at hchg
  exact (setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ (hcomp_eq hs)).symm.trans hchg
private lemma binH_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable binH volume a b :=
  (binH_continuousOn.mono fun _ hx ↦ ha.trans (Set.mem_Icc.mp (Set.uIcc_of_le hab ▸ hx)).1
    ).intervalIntegrable
private lemma convexOn_midpoint_le_integral {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    (b - a) * binH ((a + b) / 2) ≤ ∫ y in a..b, binH y := by
  have hint := binH_int ha hab
  have hrev_int : IntervalIntegrable (fun x ↦ binH (a + b - x)) volume a b :=
    (binH_continuousOn.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦ Set.mem_Ici.mpr
      (by have h := Set.mem_Icc.mp (Set.uIcc_of_le hab ▸ hx); change 0 ≤ a + b - x; linarith)
      ).intervalIntegrable
  have hle := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := 2 * binH ((a + b) / 2))) (hint.add hrev_int) fun x hx ↦ by
      have hc := binH_convexOn.2 (ha.trans hx.1) (by linarith [hx.2] : 0 ≤ a + b - x)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      simp only [smul_eq_mul] at hc
      rw [show 2⁻¹ * x + 2⁻¹ * (a + b - x) = (a + b) / 2 by ring] at hc; linarith
  have hrev : (∫ x in a..b, binH (a + b - x)) = ∫ y in a..b, binH y := by
    rw [intervalIntegral.integral_comp_sub_left]; simp
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hint hrev_int,
    hrev] at hle; linarith
private lemma convexOn_integral_le_trapezoid {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) :
    (∫ y in a..b, binH y) ≤ (b - a) / 2 * (binH a + binH b) := by
  have hba : b - a ≠ 0 := by linarith
  let L : ℝ → ℝ := fun y ↦ ((b - y) / (b - a)) * binH a + ((y - a) / (b - a)) * binH b
  have hL : IntervalIntegrable L volume a b := Continuous.intervalIntegrable (by fun_prop) a b
  have hle := intervalIntegral.integral_mono_on hab.le (binH_int ha hab.le) hL fun y hy ↦ by
    have hc := binH_convexOn.2 ha (ha.trans hab.le)
      (div_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hab.le))
      (div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hab.le)) (by field_simp [hba]; ring)
    simp only [smul_eq_mul] at hc
    rwa [show (b - y) / (b - a) * a + (y - a) / (b - a) * b = y by field_simp [hba]; ring] at hc
  let F : ℝ → ℝ := fun y ↦
    (-(b - y) ^ 2 / (2 * (b - a))) * binH a + ((y - a) ^ 2 / (2 * (b - a))) * binH b
  have hF : ∀ y ∈ Set.uIcc a b, HasDerivAt F (L y) y := fun y _ ↦
    ((((((hasDerivAt_const y b).sub (hasDerivAt_id y)).pow 2).neg.div_const
      (2 * (b - a))).mul_const (binH a)).add (((((hasDerivAt_id y).sub
      (hasDerivAt_const y a)).pow 2).div_const (2 * (b - a))).mul_const (binH b))).congr_deriv
      (by dsimp [L]; simp; field_simp)
  exact (hle.trans_eq (intervalIntegral.integral_eq_sub_of_hasDerivAt hF hL)).trans_eq
    (by dsimp [F]; field_simp; ring)

private def binExpDen (k : ℕ) : ℕ := 10000 ^ (k / 32) * 100000 ^ (k % 32)
private def binExpNum (a b k : ℕ) : ℕ := a ^ (k / 32) * b ^ (k % 32)
private def binHApprox (c a b k : ℕ) : ℕ := if k = 0 then 10000000000 / c
  else (k * 3125 * binExpDen k * 100000) / ((c + 3125 * k) * (binExpNum a b k - binExpDen k))
private def binNatSumLo (cur : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d * binHApprox 69315 27183 103175 (cur + d / 2) + binNatSumLo (cur + d) ds
private def binNatSumHi (cur : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d * (binHApprox 69314 27182 103174 cur + 1 +
      (binHApprox 69314 27182 103174 (cur + d) + 1)) + binNatSumHi (cur + d) ds
private def binGrid32 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 8, 16, 16, 16, 16,
   32, 32, 32, 32, 32]
private lemma bin_constants_bounds :
    (69314 : ℝ) / 100000 < Real.log 2 ∧ Real.log 2 < (69315 : ℝ) / 100000 ∧
      (27182 : ℝ) / 10000 < Real.exp 1 ∧ Real.exp 1 < (27183 : ℝ) / 10000 ∧
      (103174 : ℝ) / 100000 < Real.exp (32⁻¹ : ℝ) ∧
      Real.exp (32⁻¹ : ℝ) < (103175 : ℝ) / 100000 := by
  have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 32⁻¹) 5
  have h2 := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 32⁻¹) (by norm_num : (32⁻¹ : ℝ) ≤ 1)
    (by norm_num : 0 < 5)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  exact ⟨Real.log_two_gt_d9.trans' (by norm_num), Real.log_two_lt_d9.trans (by norm_num),
    Real.exp_one_gt_d9.trans' (by norm_num), Real.exp_one_lt_d9.trans (by norm_num),
    by linarith, by linarith⟩
private lemma binExpDen_lt {a b k : ℕ} (hk : 0 < k) (ha : 10000 < a) (hb : 100000 < b) :
    binExpDen k < binExpNum a b k := by
  dsimp [binExpDen, binExpNum]; rcases Nat.eq_zero_or_pos (k / 32) with hq | hq
  · exact Nat.mul_lt_mul_of_le_of_lt' (Nat.pow_le_pow_left ha.le _)
      (Nat.pow_lt_pow_left hb (by omega)) (by positivity)
  · exact Nat.mul_lt_mul_of_lt_of_le' (Nat.pow_lt_pow_left ha hq.ne')
      (Nat.pow_le_pow_left hb.le _) (by positivity)
private lemma binExp_bounds (k : ℕ) :
    (binExpNum 27182 103174 k : ℝ) / binExpDen k ≤ Real.exp ((k : ℝ) / 32) ∧
      Real.exp ((k : ℝ) / 32) ≤ (binExpNum 27183 103175 k : ℝ) / binExpDen k := by
  obtain ⟨_, _, he1_lo, he1_hi, he32_lo, he32_hi⟩ := bin_constants_bounds
  have hk_eq : (k : ℝ) / 32 = ((k / 32 : ℕ) : ℝ) * 1 + ((k % 32 : ℕ) : ℝ) * (32⁻¹ : ℝ) := by
    nth_rw 1 [← Nat.div_add_mod k 32]; push_cast; ring
  rw [hk_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]; dsimp [binExpNum, binExpDen]
  push_cast; refine ⟨?_, ?_⟩ <;> rw [mul_div_mul_comm, ← div_pow, ← div_pow]
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) he1_lo.le _)
      (pow_le_pow_left₀ (by positivity) he32_lo.le _) (by positivity) (by positivity)
  · exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he1_hi.le _)
      (pow_le_pow_left₀ (Real.exp_pos _).le he32_hi.le _) (by positivity) (by positivity)
private lemma binH_pos_eq {k : ℕ} (hk : 0 < k) : binH ((k : ℝ) / 32) =
    ((k : ℝ) / 32) * ((Real.log 2 + (k : ℝ) / 32) * (Real.exp ((k : ℝ) / 32) - 1))⁻¹ := by
  rw [binH, binF, binG,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity : (0 : ℝ) < k / 32).ne',
    div_eq_mul_inv, mul_inv]; ring
private lemma binApprox_real_eq {k c num den : ℕ} (hk : 0 < k) (hden : 0 < den) (hlt : den < num) :
    ((k : ℝ) * 3125 * den * 100000 / ((c + 3125 * k) * ((num : ℝ) - den))) / 100000 =
      ((k : ℝ) / 32) * (((c + 3125 * (k : ℝ)) / 100000) * (((num : ℝ) - den) / den))⁻¹ := by
  have : (0 : ℝ) < den := by exact_mod_cast hden
  have : (num : ℝ) - den ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  have : (c : ℝ) + 3125 * k ≠ 0 := by positivity
  field_simp; ring
private lemma binHApprox_lo {k : ℕ} :
    (binHApprox 69315 27183 103175 k : ℝ) / 100000 ≤ binH ((k : ℝ) / 32) := by
  obtain ⟨_, hc_hi, _, _, _, _⟩ := bin_constants_bounds
  rcases eq_or_ne k 0 with rfl | hk0
  · have hnat : ((10000000000 / 69315 : ℕ) : ℝ) ≤ 10000000000 / 69315 :=
      (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self _ 69315)
    simpa [binHApprox, binH, binF, binG] using
      (div_le_div_of_nonneg_right hnat (by positivity)).trans
      ((by norm_num : (10000000000 / 69315 : ℝ) / 100000 = ((69315 : ℝ) / 100000)⁻¹).trans_le
        (inv_anti₀ (Real.log_pos (by norm_num)) hc_hi.le))
  · set num := binExpNum 27183 103175 k; set den := binExpDen k; have hk := Nat.pos_of_ne_zero hk0
    have hden : 0 < den := by dsimp [den, binExpDen]; positivity
    have hlt := binExpDen_lt (a := 27183) (b := 103175) hk (by norm_num) (by norm_num)
    have hsub : ((num - den : ℕ) : ℝ) = (num : ℝ) - den := Nat.cast_sub hlt.le
    have hnat : ((binHApprox 69315 27183 103175 k : ℕ) : ℝ) ≤
        (k : ℝ) * 3125 * den * 100000 / ((69315 + 3125 * k) * ((num : ℝ) - den)) := by
      simp only [binHApprox, hk0, ↓reduceIte]
      rw [le_div_iff₀ (by rw [← hsub]; exact_mod_cast Nat.mul_pos (by positivity) (by omega)),
        ← hsub]
      exact_mod_cast Nat.div_mul_le_self _ ((69315 + 3125 * k) * (num - den))
    have hk_pos : (0 : ℝ) < (k : ℝ) / 32 := by positivity
    have hexp_le : Real.exp ((k : ℝ) / 32) - 1 ≤ ((num : ℝ) - den) / den := by
      have : (0 : ℝ) < den := by exact_mod_cast hden
      have : (num : ℝ) / den - 1 = ((num : ℝ) - den) / den := by field_simp
      linarith [(binExp_bounds k).2]
    have hlog_le : Real.log 2 + (k : ℝ) / 32 ≤ (69315 + 3125 * (k : ℝ)) / 100000 := by
      rw [show (k : ℝ) / 32 = 3125 * (k : ℝ) / 100000 by ring]; linarith
    have hinv := inv_anti₀ (mul_pos (add_pos (Real.log_pos (by norm_num)) hk_pos)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hk_pos))) (mul_le_mul hlog_le hexp_le
      (sub_nonneg.mpr (Real.one_le_exp hk_pos.le)) (by positivity))
    exact (div_le_div_of_nonneg_right hnat (by positivity)).trans <|
      (binApprox_real_eq hk hden hlt).symm ▸
        (mul_le_mul_of_nonneg_left hinv hk_pos.le).trans_eq (binH_pos_eq hk).symm
private lemma binHApprox_hi {k : ℕ} :
    binH ((k : ℝ) / 32) ≤ (binHApprox 69314 27182 103174 k + 1 : ℝ) / 100000 := by
  obtain ⟨hc_lo, _, _, _, _, _⟩ := bin_constants_bounds
  rcases eq_or_ne k 0 with rfl | hk0
  · have hnat : (10000000000 : ℝ) / 69314 ≤ ((10000000000 / 69314 : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by norm_num), add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (by norm_num : 0 < 69314)).le
    simpa [binHApprox, binH, binF, binG] using (inv_anti₀ (by norm_num) hc_lo.le).trans
      ((by norm_num : ((69314 : ℝ) / 100000)⁻¹ = ((10000000000 : ℝ) / 69314) / 100000).trans_le
        (div_le_div_of_nonneg_right hnat (by positivity)))
  · set num := binExpNum 27182 103174 k; set den := binExpDen k; have hk := Nat.pos_of_ne_zero hk0
    have hden : 0 < den := by dsimp [den, binExpDen]; positivity
    have hlt := binExpDen_lt (a := 27182) (b := 103174) hk (by norm_num) (by norm_num)
    have hden_nat : 0 < (69314 + 3125 * k) * (num - den) := Nat.mul_pos (by positivity) (by omega)
    have hsub : ((num - den : ℕ) : ℝ) = (num : ℝ) - den := Nat.cast_sub hlt.le
    have hnat : (k : ℝ) * 3125 * den * 100000 / ((69314 + 3125 * k) * ((num : ℝ) - den)) ≤
        ((binHApprox 69314 27182 103174 k : ℕ) : ℝ) + 1 := by
      simp only [binHApprox, hk0, ↓reduceIte]
      rw [div_le_iff₀ (by rw [← hsub]; exact_mod_cast hden_nat), ← hsub, add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add hden_nat).le
    have hk_pos : (0 : ℝ) < (k : ℝ) / 32 := by positivity
    have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
    have hnd_pos : (0 : ℝ) < (num : ℝ) - den := sub_pos.mpr (by exact_mod_cast hlt)
    have hexp_ge : ((num : ℝ) - den) / den ≤ Real.exp ((k : ℝ) / 32) - 1 := by
      have : ((num : ℝ) - den) / den = (num : ℝ) / den - 1 := by field_simp
      linarith [(binExp_bounds k).1]
    have hlog_ge : (69314 + 3125 * (k : ℝ)) / 100000 ≤ Real.log 2 + (k : ℝ) / 32 := by
      rw [show (k : ℝ) / 32 = 3125 * (k : ℝ) / 100000 by ring]; linarith
    have hinv := inv_anti₀ (mul_pos (by positivity) (div_pos hnd_pos hden_r)) (mul_le_mul hlog_ge
      hexp_ge (div_nonneg hnd_pos.le hden_r.le) (add_pos (Real.log_pos (by norm_num)) hk_pos).le)
    exact ((binH_pos_eq hk).symm ▸ mul_le_mul_of_nonneg_left hinv hk_pos.le).trans
      ((binApprox_real_eq hk hden hlt).symm ▸ div_le_div_of_nonneg_right hnat (by positivity))
private lemma binSumBounds_sound : ∀ (ws : List ℕ) (cur : ℕ), (∀ d ∈ ws, 0 < d ∧ Even d) →
    (binNatSumLo cur ws : ℝ) / 3200000 ≤
        ∫ y in ((cur : ℝ) / 32)..(((cur + ws.sum : ℕ) : ℝ) / 32), binH y ∧
      ∫ y in ((cur : ℝ) / 32)..(((cur + ws.sum : ℕ) : ℝ) / 32), binH y ≤
        (binNatSumHi cur ws : ℝ) / 6400000
  | [], cur, _ => by simp [binNatSumLo, binNatSumHi]
  | d :: ds, cur, hws => by
    obtain ⟨hd_pos, m, rfl⟩ := hws d (by simp)
    have hih := binSumBounds_sound ds (cur + (m + m)) fun x hx ↦ hws x (by simp [hx])
    let a : ℝ := (cur : ℝ) / 32; let b : ℝ := ((cur + (m + m) : ℕ) : ℝ) / 32
    let c : ℝ := ((cur + ((m + m) :: ds).sum : ℕ) : ℝ) / 32
    rw [show ((cur + (m + m) + ds.sum : ℕ) : ℝ) / 32 = c by dsimp [c]; simp [add_assoc]] at hih
    have hab : a < b := by dsimp [a, b]; gcongr; exact_mod_cast Nat.lt_add_of_pos_right hd_pos
    have hbc : b ≤ c := by
      dsimp [b, c]; rw [div_le_div_iff_of_pos_right (by norm_num)]
      exact_mod_cast show cur + (m + m) ≤ cur + ((m + m) :: ds).sum by simp [List.sum_cons]
    have hsplit : (∫ y in a..c, binH y) = (∫ y in a..b, binH y) + ∫ y in b..c, binH y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (binH_int (by positivity) hab.le) (binH_int (by positivity) hbc)).symm
    have hmid_le : ((m : ℝ) + m) *
        (binHApprox 69315 27183 103175 (cur + (m + m) / 2) : ℝ) / 3200000 ≤
          ∫ y in a..b, binH y := by
      have h1 := mul_le_mul_of_nonneg_left (binHApprox_lo (k := cur + (m + m) / 2))
        (by positivity : 0 ≤ ((m + m : ℕ) : ℝ) / 32)
      have h2 := convexOn_midpoint_le_integral hab.le (by positivity : 0 ≤ a)
      rw [show (a + b) / 2 = ((cur + (m + m) / 2 : ℕ) : ℝ) / 32 by
        rw [show (m + m) / 2 = m by omega]; dsimp [a, b]; push_cast; ring,
        show b - a = ((m + m : ℕ) : ℝ) / 32 by dsimp [a, b]; push_cast; ring] at h2
      push_cast at h1 h2; linarith
    have htrap_ge : ∫ y in a..b, binH y ≤ ((m : ℝ) + m) *
        ((binHApprox 69314 27182 103174 cur : ℝ) + 1 +
          ((binHApprox 69314 27182 103174 (cur + (m + m)) : ℝ) + 1)) / 6400000 := by
      have h1 := convexOn_integral_le_trapezoid hab (by positivity : 0 ≤ a)
      have h2 := binHApprox_hi (k := cur); have h3 := binHApprox_hi (k := cur + (m + m))
      rw [show (b - a) / 2 = ((m + m : ℕ) : ℝ) / 64 by dsimp [a, b]; push_cast; ring] at h1
      change binH a ≤ _ at h2; change binH b ≤ _ at h3
      exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)).trans_eq
        (by push_cast; ring))
    change _ ≤ ∫ y in a..c, binH y ∧ ∫ y in a..c, binH y ≤ _
    simp only [binNatSumLo, binNatSumHi, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [hsplit, add_div, add_div]; exact ⟨add_le_add hmid_le hih.1, add_le_add htrap_ge hih.2⟩

/-- Symmetric binary source `PMF.uniformFintype (Fin 2)` satisfies
`2.83 < shannonLimit (PMF.uniformFintype (Fin 2)) < 2.86` (`\label{thm:shannon-limit}`, L771). -/
theorem shannonLimit_uniformFintype_fin2_bounds :
    2.83 < shannonLimit (PMF.uniformFintype (Fin 2)) ∧
      shannonLimit (PMF.uniformFintype (Fin 2)) < 2.86 := by
  have hsum := binSumBounds_sound binGrid32 0 (by decide)
  have hlen : (0 + binGrid32.sum : ℕ) = 320 := by decide
  have hlo_nat : 3337600 < binNatSumLo 0 binGrid32 := by decide
  have hhi_nat : binNatSumHi 0 binGrid32 + 583 < 6720000 := by decide
  rw [show ((0 : ℕ) : ℝ) / 32 = 0 by norm_num,
    show (((0 + binGrid32.sum : ℕ) : ℝ) / 32) = 10 by rw [hlen]; norm_num] at hsum
  have hint_split : (∫ y in Set.Ioi (0 : ℝ), binH y) =
      (∫ y in (0 : ℝ)..10, binH y) + ∫ y in Set.Ioi (10 : ℝ), binH y := by
    have hI : Set.Ioi (0 : ℝ) = Set.Ioc 0 10 ∪ Set.Ioi 10 := by
      ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hy ↦ if hy10 : y ≤ 10 then Or.inl ⟨hy, hy10⟩ else Or.inr (by linarith),
        fun h ↦ h.elim (·.1) fun h2 ↦ (by norm_num : (0 : ℝ) < 10).trans h2⟩
    rw [hI, setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc (0 : ℝ) 10)
        (h2 : _ ∈ Set.Ioi (10 : ℝ)) ↦ h2.not_ge h1.2) measurableSet_Ioi
      (binH_integrableOn.mono_set Set.Ioc_subset_Ioi_self)
      (binH_integrableOn.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 10))),
      intervalIntegral.integral_of_le (by norm_num)]
  have htail_nn : 0 ≤ ∫ y in Set.Ioi (10 : ℝ), binH y := setIntegral_nonneg measurableSet_Ioi
    fun _ hy ↦ mul_nonneg (binF_pos (by linarith [hy.out])).le (binG_pos (by linarith [hy.out])).le
  obtain ⟨_, _, he1_lo, _, _, _⟩ := bin_constants_bounds
  have htail_le : ∫ y in Set.Ioi (10 : ℝ), binH y ≤ (91 : ℝ) / 1000000 := by
    have hle1 := setIntegral_mono_on
      (binH_integrableOn.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 10)))
      (((exp_neg_integrableOn_Ioi 10 one_pos).congr_fun (fun _ _ ↦ congrArg Real.exp (by ring))
        measurableSet_Ioi).const_mul 2) measurableSet_Ioi
      fun y hy ↦ binH_le_two_exp_neg (by linarith [hy.out])
    have hder := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (10 : ℝ))
      (g := fun y ↦ -(2 * Real.exp (-y))) (g' := fun y ↦ 2 * Real.exp (-y))
      (fun y _ ↦ (((hasDerivAt_neg y).exp.const_mul (2 : ℝ)).neg).congr_deriv (by simp))
      (fun _ _ ↦ by positivity)
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2 |>.neg)
    have hexp10 : 2 * Real.exp (-10) ≤ (91 : ℝ) / 1000000 := by
      rw [Real.exp_neg, show Real.exp 10 = (Real.exp 1) ^ 10 by
        rw [← Real.exp_nat_mul, mul_one]; norm_num]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num)
        he1_lo.le 10)) two_pos.le).trans (by norm_num)
    linarith
  have hint_lo : (1.043 : ℝ) < ∫ y in Set.Ioi (0 : ℝ), binH y := by
    have : (3337600 : ℝ) < (binNatSumLo 0 binGrid32 : ℝ) := by exact_mod_cast hlo_nat
    linarith [hsum.1, hint_split, htail_nn]
  have hint_hi : (∫ y in Set.Ioi (0 : ℝ), binH y) < (1.050 : ℝ) := by
    have : (binNatSumHi 0 binGrid32 : ℝ) + 583 < 6720000 := by exact_mod_cast hhi_nat
    linarith [hsum.2, hint_split, htail_le]
  rw [shannonLimit_def, integral_bin_eq_binH]
  have hexp_lo : (2.83 : ℝ) < Real.exp 1.043 := by
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 43 / 1000) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    rw [show (1.043 : ℝ) = 1 + 43 / 1000 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hexp_hi : Real.exp 1.050 < (2.86 : ℝ) := by
    have h2 := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num : (1 / 20 : ℝ) ≤ 1)
      (by norm_num : 0 < 4)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    rw [show (1.050 : ℝ) = 1 + 1 / 20 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  exact ⟨hexp_lo.trans (Real.exp_lt_exp.mpr hint_lo), (Real.exp_lt_exp.mpr hint_hi).trans hexp_hi⟩

/-- **Small-`p` Shannon Limit (`\label{thm:shannon-limit}`, L756–813):**
for any non-degenerate `π : PMF I`, `productET π p → shannonLimit π > 1` as `p → 1⁺`; `shannonLimit`
depends on the full distribution `π` rather than `shannonEntropy π` alone (witnessed on `Fin 5`);
and for the symmetric binary source `PMF.uniformFintype (Fin 2)`, `2.83 < shannonLimit < 2.86` while
`1.44 < H(π)⁻¹ < 1.45` (so `shannonLimit π ≠ (shannonEntropy π).toReal⁻¹`). -/
theorem thm_shannon_limit {π : PMF I} (hπ : IsNonDegenerate π) :
    Tendsto (productET π) (𝓝[>] 1) (𝓝 (shannonLimit π)) ∧
      1 < shannonLimit π ∧
      (∃ π₁ π₂ : PMF (Fin 5), IsNonDegenerate π₁ ∧ IsNonDegenerate π₂ ∧
        shannonEntropy π₁ = shannonEntropy π₂ ∧ shannonLimit π₁ < shannonLimit π₂) ∧
      (let π_bin := PMF.uniformFintype (Fin 2)
       2.83 < shannonLimit π_bin ∧ shannonLimit π_bin < 2.86 ∧
       1.44 < (shannonEntropy π_bin).toReal⁻¹ ∧ (shannonEntropy π_bin).toReal⁻¹ < 1.45 ∧
       shannonLimit π_bin ≠ (shannonEntropy π_bin).toReal⁻¹) := by
  refine ⟨tendsto_productET_nhdsGT_one hπ, one_lt_shannonLimit hπ,
    exists_shannonEntropy_eq_shannonLimit_lt, ?_⟩
  obtain ⟨_, h1, h2⟩ := shannonEntropy_uniformFintype_fin2_inv
  obtain ⟨h3, h4⟩ := shannonLimit_uniformFintype_fin2_bounds
  exact ⟨h3, h4, h1, h2, by linarith⟩

end ShannonLimit

end Papers.arxiv_2608_20234
