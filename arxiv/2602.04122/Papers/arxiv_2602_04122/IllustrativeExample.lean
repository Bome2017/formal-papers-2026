/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, He-Yi Liu, Bo Zeng, "New Outer
   Approximation Algorithms for Nonsmooth Convex MINLP Problems", arXiv:2602.04122,
   https://arxiv.org/abs/2602.04122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04122/README.md.
-/

public import Papers.arxiv_2602_04122.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Example 3.1: Concrete Convex MINLP and Outer Approximation Cuts (`arXiv:2602.04122v1`)

Formalizes Example 3.1 (`\eqref{3.36-251216}`, lines 1176–1237, Figures 1–4) of
`New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`) on
`JointSpace 1 1`. Outside `[0, ∞) × [0, ∞)`, `0.275 * y^(3/2) - 10 * (x + 0.1)^(1/2)` is extended
via `C¹` convex piecewise functions `ex31g3TermY` and `ex31g3TermX`.

## Main declarations

- Formulation & standing hypotheses: `Papers.arxiv_2602_04122.ex31Vec`,
  `Papers.arxiv_2602_04122.ex31X`, `Papers.arxiv_2602_04122.ex31Y`,
  `Papers.arxiv_2602_04122.ex31g3TermY`, `Papers.arxiv_2602_04122.ex31g3TermX`,
  `Papers.arxiv_2602_04122.ex31f`, `Papers.arxiv_2602_04122.ex31g`,
  `Papers.arxiv_2602_04122.ex31GradF`, `Papers.arxiv_2602_04122.ex31GradG`,
  `Papers.arxiv_2602_04122.ex31_isMINLPStanding`.
- Feasibility & Slater CQ: `Papers.arxiv_2602_04122.ex31_mem_feasibleYSet_iff`,
  `Papers.arxiv_2602_04122.ex31_mem_infeasibleYSet_iff`,
  `Papers.arxiv_2602_04122.ex31_not_hasMINLPSlater`,
  `Papers.arxiv_2602_04122.ex31_init_isNLPOptimal`.
- Global optimality: `Papers.arxiv_2602_04122.ex31OptZ`,
  `Papers.arxiv_2602_04122.ex31_isMINLPOptimal`,
  `Papers.arxiv_2602_04122.ex31_isMINLPOptimal_unique`,
  `Papers.arxiv_2602_04122.ex31_optVal_eq`, `Papers.arxiv_2602_04122.ex31_optVal_bounds`.
- Iteration 2 (`y₂ = 17`), scaling, and cuts: `Papers.arxiv_2602_04122.ex31Iter2Z`,
  `Papers.arxiv_2602_04122.ex31_iter2_isNLPOptimal`,
  `Papers.arxiv_2602_04122.ex31_iter2_isFeasibleKKT`,
  `Papers.arxiv_2602_04122.ex31_iter2_piParam_eq`,
  `Papers.arxiv_2602_04122.ex31_iter2_rhoParam_eq`,
  `Papers.arxiv_2602_04122.ex31_iter2_rho_and_fig4_bounds`,
  `Papers.arxiv_2602_04122.ex31_iter2_g2_cut_examples`,
  `Papers.arxiv_2602_04122.ex31_iter2_inactive_cut_weaker`,
  `Papers.arxiv_2602_04122.ex31_iter2_inactive_cut_rhoParam_all`.

## Source correspondence

Formalizes Example 3.1 (`\eqref{3.36-251216}`, lines 1176–1237, Figures 1–4) of
`New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`).

## Formalization Notes

See `README.md#formalization-notes`: Slater's condition `(A1)` fails at `y = 4`
(`ex31_not_hasMINLPSlater`), and the Figure 4 caption ratio `2.3464 / 12.8289 ≈ 0.1829`
corresponds to `-g₀(x₂, 17) / (-g₁(x₂, 17))` rather than `\eqref{3.33-251030}`, which evaluates
to `rhoParam = 1201368988271 / 9801038268271 ≈ 0.1226` (`ex31_iter2_rho_and_fig4_bounds`).
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2602_04122

/-! ### 1. Problem Formulation `(3.36-251216)` -/

/-- Canonical embedding `t ↦ (t)` into `EuclideanSpace ℝ (Fin 1)`. -/
def ex31Vec (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
lemma ex31Vec_def (t : ℝ) : ex31Vec t = WithLp.toLp 2 (fun _ ↦ t) := by rfl
@[simp] lemma ex31Vec_apply (t : ℝ) (i : Fin 1) : ex31Vec t i = t := by rfl
lemma eq_ex31Vec (v : EuclideanSpace ℝ (Fin 1)) : v = ex31Vec (v 0) := by
  ext i; fin_cases i; exact (ex31Vec_apply (v 0) 0).symm
lemma ex31Vec_inj {s t : ℝ} : ex31Vec s = ex31Vec t ↔ s = t :=
  ⟨fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h, fun h ↦ h ▸ rfl⟩

/-- Box domain `X = [0, 20] ⊆ ℝ¹` of Example 3.1. -/
def ex31X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 20}
lemma ex31X_def : ex31X = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 20} := by rfl
@[simp] lemma mem_ex31X_iff {x} : x ∈ ex31X ↔ 0 ≤ x 0 ∧ x 0 ≤ 20 := by exact Iff.rfl

/-- Box domain `Y = [0, 20] ⊆ ℝ¹` of Example 3.1. -/
def ex31Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 ≤ y 0 ∧ y 0 ≤ 20}
lemma ex31Y_def : ex31Y = {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0 ∧ y 0 ≤ 20} := by rfl
@[simp] lemma mem_ex31Y_iff {y} : y ∈ ex31Y ↔ 0 ≤ y 0 ∧ y 0 ≤ 20 := by exact Iff.rfl

/-- Global `C¹` convex extension of `t ↦ 0.275 * t^(3/2)` from `[0, ∞)` to `ℝ`. -/
noncomputable def ex31g3TermY (t : ℝ) : ℝ := if 0 ≤ t then (11 / 40) * t * Real.sqrt t else 0
lemma ex31g3TermY_def (t : ℝ) :
    ex31g3TermY t = if 0 ≤ t then (11 / 40) * t * Real.sqrt t else 0 := by rfl
@[simp] lemma ex31g3TermY_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ex31g3TermY t = (11 / 40) * t * Real.sqrt t := by
  rw [ex31g3TermY_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
@[simp] lemma ex31g3TermY_of_neg {t : ℝ} (ht : t < 0) : ex31g3TermY t = 0 := by
  rw [ex31g3TermY_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge]

/-- Global `C¹` convex extension of `x ↦ -10 * (x + 0.1)^(1/2)` from `[0, ∞)` to `ℝ`. -/
noncomputable def ex31g3TermX (x : ℝ) : ℝ :=
  if 0 ≤ x then -10 * Real.sqrt (x + 1 / 10)
  else -10 * Real.sqrt (1 / 10) - (5 / Real.sqrt (1 / 10)) * x
lemma ex31g3TermX_def (x : ℝ) : ex31g3TermX x = if 0 ≤ x then -10 * Real.sqrt (x + 1 / 10)
    else -10 * Real.sqrt (1 / 10) - (5 / Real.sqrt (1 / 10)) * x := by rfl
@[simp] lemma ex31g3TermX_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ex31g3TermX x = -10 * Real.sqrt (x + 1 / 10) := by
  rw [ex31g3TermX_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
@[simp] lemma ex31g3TermX_of_neg {x : ℝ} (hx : x < 0) :
    ex31g3TermX x = -10 * Real.sqrt (1 / 10) - (5 / Real.sqrt (1 / 10)) * x := by
  rw [ex31g3TermX_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]

/-- Objective function `f(x, y) = x² / 10 - y / 4.5 + 2 + 0.001 y²` of Example 3.1. -/
noncomputable def ex31f (z : JointSpace 1 1) : ℝ :=
  (z.fst 0) ^ 2 / 10 - z.snd 0 / (9 / 2) + 2 + (1 / 1000) * (z.snd 0) ^ 2
@[simp] lemma ex31f_apply (z : JointSpace 1 1) :
    ex31f z = (z.fst 0) ^ 2 / 10 - z.snd 0 / (9 / 2) + 2 + (1 / 1000) * (z.snd 0) ^ 2 := by rfl

/-- Constraint family `(g₀, g₁, g₂)` of Example 3.1 (`\eqref{3.36-251216}`). -/
noncomputable def ex31g (i : Fin 3) (z : JointSpace 1 1) : ℝ := match i with
  | 0 => (z.fst 0) ^ 2 / 20 + z.snd 0 - 20
  | 1 => (z.fst 0 - 1) ^ 2 / 40 - z.snd 0 + 4
  | 2 => ex31g3TermY (z.snd 0) + ex31g3TermX (z.fst 0)
@[simp] lemma ex31g_zero (z) : ex31g 0 z = (z.fst 0) ^ 2 / 20 + z.snd 0 - 20 := by rfl
@[simp] lemma ex31g_one (z) : ex31g 1 z = (z.fst 0 - 1) ^ 2 / 40 - z.snd 0 + 4 := by rfl
@[simp] lemma ex31g_two (z) : ex31g 2 z = ex31g3TermY (z.snd 0) + ex31g3TermX (z.fst 0) := by rfl

/-- On `[0, ∞) × [0, ∞)`, `ex31g 2` agrees with `0.275 y^(1.5) - 10 (x + 0.1)^(0.5)`. -/
theorem ex31g_two_eq_rpow {z : JointSpace 1 1} (hx : 0 ≤ z.fst 0) (hy : 0 ≤ z.snd 0) :
    ex31g 2 z = (275 / 1000 : ℝ) * (z.snd 0) ^ ((3 : ℝ) / 2) -
      10 * (z.fst 0 + 1 / 10) ^ ((1 : ℝ) / 2) := by
  rw [ex31g_two, ex31g3TermY_of_nonneg hy, ex31g3TermX_of_nonneg hx, mul_assoc, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, show z.snd 0 * (z.snd 0) ^ ((1 : ℝ) / 2) = (z.snd 0) ^ ((3 : ℝ) / 2) by
      nth_rw 1 [← Real.rpow_one (z.snd 0)]
      rw [← Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num)]; norm_num]; ring

/-! ### 2. Gradients, Global Convexity, Polyhedrality, and Standing Assumptions -/

private noncomputable def ex31ProjX : JointSpace 1 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)
private noncomputable def ex31ProjY : JointSpace 1 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)
private lemma ex31ProjX_apply (z : JointSpace 1 1) : ex31ProjX z = z.fst 0 := rfl
private lemma ex31ProjY_apply (z : JointSpace 1 1) : ex31ProjY z = z.snd 0 := rfl

private lemma inner_jointSpace1_eq (u v : JointSpace 1 1) :
    ⟪u, v⟫_ℝ = u.fst 0 * v.fst 0 + u.snd 0 * v.snd 0 := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]; simp [mul_comm]

private lemma ex31g3TermY_hasDerivAt (t : ℝ) :
    HasDerivAt ex31g3TermY (if 0 ≤ t then (33 / 80) * Real.sqrt t else 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun _ hs ↦ ex31g3TermY_of_neg hs)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : (0 : ℝ) ≤ 0) h, Real.sqrt_zero, mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun h : ℝ ↦ (11 / 40) * Real.sqrt h) := by fun_prop
    have ht0 : Tendsto (fun h : ℝ ↦ (11 / 40) * Real.sqrt h) (𝓝[≠] 0) (𝓝 0) := by
      simpa [show (11 / 40 : ℝ) * Real.sqrt 0 = 0 by simp] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_; filter_upwards [self_mem_nhdsWithin] with h hh
    rcases lt_or_gt_of_ne hh with hn | hp
    · simp [hn, hn.le, Real.sqrt_eq_zero']
    · rw [zero_add, ex31g3TermY_of_nonneg hp.le, ex31g3TermY_of_nonneg le_rfl]
      simp [smul_eq_mul]; field_simp [hp.ne']
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
    have hm : HasDerivAt (fun s ↦ (11 / 40) * s * Real.sqrt s)
        ((11 / 40 * 1) * Real.sqrt t + (11 / 40 * t) * (1 / (2 * Real.sqrt t))) t :=
      ((hasDerivAt_id t).const_mul (11 / 40)).mul (Real.hasDerivAt_sqrt ht.ne')
    rw [show (11 / 40 * 1) * Real.sqrt t + (11 / 40 * t) * (1 / (2 * Real.sqrt t)) =
        (33 / 80) * Real.sqrt t by
      field_simp [(Real.sqrt_pos.2 ht).ne']; nlinarith [Real.mul_self_sqrt ht.le]] at hm
    exact hm.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht)
      fun _ hs ↦ ex31g3TermY_of_nonneg hs.le)

private lemma ex31g3TermY_convexOn : ConvexOn ℝ Set.univ ex31g3TermY := by
  refine Monotone.convexOn_univ_of_deriv (fun t ↦ (ex31g3TermY_hasDerivAt t).differentiableAt)
    fun a b hab ↦ ?_
  rw [(ex31g3TermY_hasDerivAt a).deriv, (ex31g3TermY_hasDerivAt b).deriv]
  split_ifs with ha hb hb <;>
    [exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (by norm_num);
     exact absurd (ha.trans hab) hb; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg b); rfl]

private lemma ex31g3TermX_hasDerivAt (x : ℝ) :
    HasDerivAt ex31g3TermX
      (if 0 ≤ x then -5 / Real.sqrt (x + 1 / 10) else -5 / Real.sqrt (1 / 10)) x := by
  have h_pos {u : ℝ} (hu : -(1 / 10) < u) :
      HasDerivAt (fun s ↦ -10 * Real.sqrt (s + 1 / 10)) (-5 / Real.sqrt (u + 1 / 10)) u := by
    have hadd : HasDerivAt (fun s : ℝ ↦ s + 1 / 10) 1 u := (hasDerivAt_id u).add_const (1 / 10)
    have hm := ((Real.hasDerivAt_sqrt (by linarith)).comp u hadd).const_mul (-10 : ℝ)
    rwa [show (-10 : ℝ) * (1 / (2 * Real.sqrt (u + 1 / 10)) * 1) = -5 / Real.sqrt (u + 1 / 10)
      by field_simp [(Real.sqrt_pos.2 (by linarith : 0 < u + 1 / 10)).ne']; ring] at hm
  have h_neg (u : ℝ) : HasDerivAt (fun s ↦ -10 * Real.sqrt (1 / 10) -
      (5 / Real.sqrt (1 / 10)) * s) (-5 / Real.sqrt (1 / 10)) u := by
    simpa [neg_div] using ((hasDerivAt_id u).const_mul (5 / Real.sqrt (1 / 10))).const_sub _
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]
    exact (h_neg x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ hs ↦ ex31g3TermX_of_neg hs)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : (0 : ℝ) ≤ 0) h, zero_add]
    have hR : HasDerivWithinAt ex31g3TermX (-5 / Real.sqrt (1 / 10)) (Set.Ici 0) 0 := by
      have hp := h_pos (by norm_num : -(1 / 10 : ℝ) < 0); rw [zero_add] at hp
      exact hp.hasDerivWithinAt.congr (fun _ hs ↦ ex31g3TermX_of_nonneg hs) (by simp)
    have hL : HasDerivWithinAt ex31g3TermX (-5 / Real.sqrt (1 / 10)) (Set.Iic 0) 0 :=
      (h_neg 0).hasDerivWithinAt.congr (fun s hs ↦ by
        rcases eq_or_lt_of_le hs with rfl | hlt <;> simp [*]) (by simp)
    have hu := hL.union hR; rw [Set.Iic_union_Ici] at hu; exact hu.hasDerivAt Filter.univ_mem
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    exact (h_pos (by linarith)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioi.mem_nhds hx) fun _ hs ↦ ex31g3TermX_of_nonneg hs.le)

private lemma ex31g3TermX_convexOn : ConvexOn ℝ Set.univ ex31g3TermX := by
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ (ex31g3TermX_hasDerivAt x).differentiableAt)
    fun a b hab ↦ ?_
  rw [(ex31g3TermX_hasDerivAt a).deriv, (ex31g3TermX_hasDerivAt b).deriv]
  split_ifs with ha hb hb <;> [skip; exact absurd (ha.trans hab) hb; skip; rfl] <;>
    · rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by linarith))
        (Real.sqrt_le_sqrt (by linarith))

private lemma convexOn_real_quad (a b c : ℝ) (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ a * t ^ 2 + b * t + c) :=
  ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ by
    obtain rfl : v = 1 - u := eq_sub_of_add_eq' huv; simp only [smul_eq_mul]
    linarith [show 0 ≤ a * u * (1 - u) * (x - y) ^ 2 by positivity,
      show u * (a * x ^ 2 + b * x + c) + (1 - u) * (a * y ^ 2 + b * y + c) -
        (a * (u * x + (1 - u) * y) ^ 2 + b * (u * x + (1 - u) * y) + c) =
        a * u * (1 - u) * (x - y) ^ 2 by ring]⟩

private lemma convexOn_add_proj {φ ψ : ℝ → ℝ} {f : JointSpace 1 1 → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hψ : ConvexOn ℝ Set.univ ψ)
    (hf : ∀ w, f w = φ (w.fst 0) + ψ (w.snd 0)) : ConvexOn ℝ Set.univ f :=
  ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    simp only [hf, smul_eq_mul]
    have h1 := hφ.2 (Set.mem_univ (ex31ProjX u)) (Set.mem_univ (ex31ProjX v)) ha hb hab
    have h2 := hψ.2 (Set.mem_univ (ex31ProjY u)) (Set.mem_univ (ex31ProjY v)) ha hb hab
    rw [← ex31ProjX.map_smul, ← ex31ProjX.map_smul, ← ex31ProjX.map_add] at h1
    rw [← ex31ProjY.map_smul, ← ex31ProjY.map_smul, ← ex31ProjY.map_add] at h2
    simp only [ex31ProjX_apply, ex31ProjY_apply, smul_eq_mul] at h1 h2; linarith⟩

/-- Explicit gradient vector `∇f(x, y)` of `ex31f` on `JointSpace 1 1`. -/
noncomputable def ex31GradF (z : JointSpace 1 1) : JointSpace 1 1 :=
  WithLp.toLp 2 (ex31Vec (z.fst 0 / 5), ex31Vec (-(2 / 9) + z.snd 0 / 500))
lemma ex31GradF_def (z : JointSpace 1 1) : ex31GradF z =
    WithLp.toLp 2 (ex31Vec (z.fst 0 / 5), ex31Vec (-(2 / 9) + z.snd 0 / 500)) := by rfl
@[simp] lemma ex31GradF_fst (z : JointSpace 1 1) : (ex31GradF z).fst 0 = z.fst 0 / 5 := by rfl
@[simp] lemma ex31GradF_snd (z) : (ex31GradF z).snd 0 = -(2 / 9) + z.snd 0 / 500 := by rfl

/-- Explicit gradient vector `∇gᵢ(x, y)` of `ex31g i` on `JointSpace 1 1`. -/
noncomputable def ex31GradG (i : Fin 3) (z : JointSpace 1 1) : JointSpace 1 1 := match i with
  | 0 => WithLp.toLp 2 (ex31Vec (z.fst 0 / 10), ex31Vec 1)
  | 1 => WithLp.toLp 2 (ex31Vec ((z.fst 0 - 1) / 20), ex31Vec (-1))
  | 2 => WithLp.toLp 2 (ex31Vec (if 0 ≤ z.fst 0 then -5 / Real.sqrt (z.fst 0 + 1 / 10)
      else -5 / Real.sqrt (1 / 10)),
    ex31Vec (if 0 ≤ z.snd 0 then (33 / 80) * Real.sqrt (z.snd 0) else 0))
@[simp] lemma ex31GradG_zero (z) :
    ex31GradG 0 z = WithLp.toLp 2 (ex31Vec (z.fst 0 / 10), ex31Vec 1) := by rfl
@[simp] lemma ex31GradG_one (z) :
    ex31GradG 1 z = WithLp.toLp 2 (ex31Vec ((z.fst 0 - 1) / 20), ex31Vec (-1)) := by rfl
@[simp] lemma ex31GradG_two (z) : ex31GradG 2 z = WithLp.toLp 2
    (ex31Vec (if 0 ≤ z.fst 0 then -5 / Real.sqrt (z.fst 0 + 1 / 10) else -5 / Real.sqrt (1 / 10)),
     ex31Vec (if 0 ≤ z.snd 0 then (33 / 80) * Real.sqrt (z.snd 0) else 0)) := by rfl

private lemma hasGradientAt_add_proj {φ ψ : ℝ → ℝ} {a b : ℝ} {z : JointSpace 1 1}
    (hφ : HasDerivAt φ a (z.fst 0)) (hψ : HasDerivAt ψ b (z.snd 0)) :
    HasGradientAt (fun w : JointSpace 1 1 ↦ φ (w.fst 0) + ψ (w.snd 0))
      (WithLp.toLp 2 (ex31Vec a, ex31Vec b)) z := by
  rw [hasGradientAt_iff_hasFDerivAt, show InnerProductSpace.toDual ℝ (JointSpace 1 1)
      (WithLp.toLp 2 (ex31Vec a, ex31Vec b)) = a • ex31ProjX + b • ex31ProjY by
    ext w; rw [InnerProductSpace.toDual_apply_apply, inner_jointSpace1_eq]
    simp [ex31ProjX_apply, ex31ProjY_apply]]
  exact (by simpa [Function.comp_def, ex31ProjX_apply, smul_eq_mul] using
      hφ.comp_hasFDerivAt z ex31ProjX.hasFDerivAt :
      HasFDerivAt (fun w : JointSpace 1 1 ↦ φ (w.fst 0)) (a • ex31ProjX) z).add
    (by simpa [Function.comp_def, ex31ProjY_apply, smul_eq_mul] using
      hψ.comp_hasFDerivAt z ex31ProjY.hasFDerivAt)

private lemma hasGradientAt_add_quad (ax bx cx ay by_ cy : ℝ) {z : JointSpace 1 1}
    {φ : JointSpace 1 1 → ℝ} {gx gy : ℝ}
    (hφ : ∀ w, φ w = (ax * (w.fst 0) ^ 2 + bx * (w.fst 0) + cx) +
      (ay * (w.snd 0) ^ 2 + by_ * (w.snd 0) + cy))
    (hgx : 2 * ax * z.fst 0 + bx = gx) (hgy : 2 * ay * z.snd 0 + by_ = gy) :
    HasGradientAt φ (WithLp.toLp 2 (ex31Vec gx, ex31Vec gy)) z := by
  have qd (a b c t : ℝ) : HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * t + b) t := by
    convert (((hasDerivAt_pow 2 t).const_mul a).add
      ((hasDerivAt_id t).const_mul b)).add_const c using 1 <;> [simp; (simp; ring)]
  rw [funext hφ, ← hgx, ← hgy]
  exact hasGradientAt_add_proj (qd ax bx cx (z.fst 0)) (qd ay by_ cy (z.snd 0))

/-- Global gradient formula for `ex31f`. -/
theorem ex31f_hasGradientAt (z : JointSpace 1 1) : HasGradientAt ex31f (ex31GradF z) z :=
  hasGradientAt_add_quad (1 / 10) 0 2 (1 / 1000) (-(2 / 9)) 0
    (fun w ↦ by simp [ex31f_apply]; ring) (by ring) (by ring)

/-- Global gradient formula for each `ex31g i`. -/
theorem ex31g_hasGradientAt (i : Fin 3) (z : JointSpace 1 1) :
    HasGradientAt (ex31g i) (ex31GradG i z) z := by
  fin_cases i <;> dsimp
  · exact hasGradientAt_add_quad (1 / 20) 0 (-20) 0 1 0
      (fun w ↦ by simp; ring) (by ring) (by ring)
  · exact hasGradientAt_add_quad (1 / 40) (-(1 / 20)) (161 / 40) 0 (-1) 0
      (fun w ↦ by simp; ring) (by ring) (by ring)
  · rw [show ex31g 2 = fun w : JointSpace 1 1 ↦
        ex31g3TermX (w.fst 0) + ex31g3TermY (w.snd 0) by ext w; simp; ring]
    exact hasGradientAt_add_proj (ex31g3TermX_hasDerivAt (z.fst 0))
      (ex31g3TermY_hasDerivAt (z.snd 0))

/-- The box `ex31X = [0, 20]` is a convex polyhedron in `ℝ¹`. -/
theorem ex31_isConvexPolyhedron_X : IsConvexPolyhedron ex31X := by
  let p := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousAffineMap
  let gX : Fin 2 → (EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ) :=
    ![-p, p - ContinuousAffineMap.const ℝ _ 20]
  rw [show ex31X = {x | ∀ i, gX i x ≤ 0} by ext x; simp [Fin.forall_fin_two, gX, p]]
  exact isConvexPolyhedron_setOf_forall gX

/-- The box `ex31Y = [0, 20]` is a convex polyhedron in `ℝ¹`. -/
theorem ex31_isConvexPolyhedron_Y : IsConvexPolyhedron ex31Y := ex31_isConvexPolyhedron_X

/-- Global convexity of the objective `ex31f`. -/
theorem ex31_convexOn_f : ConvexOn ℝ Set.univ ex31f :=
  convexOn_add_proj (convexOn_real_quad (1 / 10) 0 2 (by norm_num))
    (convexOn_real_quad (1 / 1000) (-(2 / 9)) 0 (by norm_num)) fun w ↦ by simp; ring

/-- Global continuity of the objective `ex31f`. -/
theorem ex31_continuous_f : Continuous ex31f := continuous_iff_continuousAt.2 fun z ↦
  (ex31f_hasGradientAt z).hasFDerivAt.differentiableAt.continuousAt

/-- Global convexity of each constraint `ex31g i`. -/
theorem ex31_convexOn_g (i : Fin 3) : ConvexOn ℝ Set.univ (ex31g i) := by
  fin_cases i <;> dsimp
  · exact convexOn_add_proj (convexOn_real_quad (1 / 20) 0 (-20) (by norm_num))
      (convexOn_real_quad 0 1 0 le_rfl) fun w ↦ by simp; ring
  · exact convexOn_add_proj (convexOn_real_quad (1 / 40) (-(1 / 20)) (161 / 40) (by norm_num))
      (convexOn_real_quad 0 (-1) 0 le_rfl) fun w ↦ by simp; ring
  · exact convexOn_add_proj ex31g3TermX_convexOn ex31g3TermY_convexOn fun w ↦ by simp; ring

/-- Global continuity of each constraint `ex31g i`. -/
theorem ex31_continuous_g (i : Fin 3) : Continuous (ex31g i) :=
  continuous_iff_continuousAt.2 fun z ↦
    (ex31g_hasGradientAt i z).hasFDerivAt.differentiableAt.continuousAt

/-- Example 3.1 satisfies all standing hypotheses `IsMINLPStanding` of problem `(P)`. -/
theorem ex31_isMINLPStanding : IsMINLPStanding ex31f ex31g ex31X ex31Y := by
  rw [isMINLPStanding_iff]
  refine ⟨ex31_convexOn_f, ex31_continuous_f, ex31_convexOn_g, ex31_continuous_g,
    ex31_isConvexPolyhedron_X, ⟨ex31Vec 0, by simp⟩, ?_, ex31_isConvexPolyhedron_Y⟩
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 20)).subset
    fun x hx ↦ ?_
  rw [mem_ex31X_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x, show ‖x‖ ^ 2 ≤ (20 : ℝ) ^ 2 by
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] using
      show (x 0) ^ 2 ≤ (20 : ℝ) ^ 2 by nlinarith [hx.1, hx.2]]

/-! ### 3. Integer Lattice, Feasible/Infeasible `y` Partition, and Slater CQ -/

/-- Exact characterization of `intSubset ex31Y = {0, 1, …, 20}`. -/
theorem ex31_mem_intSubset_iff {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ intSubset ex31Y ↔ ∃ k : ℕ, k ≤ 20 ∧ y 0 = k := by
  rw [mem_intSubset_iff, mem_ex31Y_iff, isIntegralVec_iff]; constructor
  · rintro ⟨⟨hy0, hy20⟩, hint⟩; obtain ⟨z, hz⟩ := hint 0
    have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ hy0)
    have hz20 : z ≤ 20 := by exact_mod_cast (hz ▸ hy20)
    exact ⟨z.toNat, by omega, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]⟩
  · rintro ⟨k, hk, hyk⟩; exact ⟨⟨by rw [hyk]; positivity, by rw [hyk]; exact_mod_cast hk⟩,
      fun i ↦ by fin_cases i; exact ⟨(k : ℤ), by simpa using hyk⟩⟩

/-- The integer lattice `intSubset ex31Y` is finite. -/
theorem ex31_intSubset_finite : (intSubset ex31Y).Finite :=
  ((Set.finite_le_nat 20).image (fun k : ℕ ↦ ex31Vec k)).subset fun y hy ↦ by
    obtain ⟨k, hk, hyk⟩ := ex31_mem_intSubset_iff.1 hy; exact ⟨k, hk, by rw [eq_ex31Vec y, hyk]⟩

private lemma ex31g2_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((11 / 40 : ℝ) * y * Real.sqrt y) ^ 2 = (121 / 1600 : ℝ) * y ^ 3 ∧
      (10 * Real.sqrt (x + 1 / 10)) ^ 2 = 100 * (x + 1 / 10) :=
  ⟨by nlinarith [Real.sq_sqrt hy, sq_nonneg y],
   by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x + 1 / 10)]⟩

private lemma ex31g2_le_zero_iff_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ex31g3TermY y + ex31g3TermX x ≤ 0 ↔ (121 : ℝ) * y ^ 3 / 160000 - 1 / 10 ≤ x := by
  rw [ex31g3TermY_of_nonneg hy, ex31g3TermX_of_nonneg hx]
  have hs := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ (11 / 40) * y * Real.sqrt y)
    (by positivity : (0 : ℝ) ≤ 10 * Real.sqrt (x + 1 / 10))).symm
  rw [(ex31g2_sq_eq hx hy).1, (ex31g2_sq_eq hx hy).2] at hs
  exact ⟨fun h ↦ by linarith [hs.1 (by linarith)], fun h ↦ by linarith [hs.2 (by linarith)]⟩

/-- Initial point `(x₀, y₀) = (1, 4)` from Example 3.1. -/
noncomputable def ex31InitZ : JointSpace 1 1 := WithLp.toLp 2 (ex31Vec 1, ex31Vec 4)
lemma ex31InitZ_def : ex31InitZ = WithLp.toLp 2 (ex31Vec 1, ex31Vec 4) := by rfl

/-- The initial point `(1, 4)` is feasible for `(P)`. -/
theorem ex31_init_mem_minlpFeasibleSet : ex31InitZ ∈ minlpFeasibleSet ex31g ex31X ex31Y := by
  rw [mem_minlpFeasibleSet_iff]
  refine ⟨by simp [ex31InitZ_def],
    ex31_mem_intSubset_iff.2 ⟨4, by omega, by simp [ex31InitZ_def]⟩, fun i ↦ ?_⟩
  fin_cases i <;> dsimp <;> [simp [ex31InitZ_def]; simp [ex31InitZ_def];
    (rw [ex31InitZ_def, ex31g_two, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply,
      ex31Vec_apply, ex31g2_le_zero_iff_nonneg (by norm_num) (by norm_num)])] <;> norm_num

/-- Strict Slater witness `x = 5` holds uniformly for every integer `5 ≤ k ≤ 18`. -/
theorem ex31_hasSlaterCondition_of_ge_five {k : ℕ} (hk5 : 5 ≤ k) (hk18 : k ≤ 18) :
    HasSlaterCondition ex31X (fun i x ↦ ex31g i (WithLp.toLp 2 (x, ex31Vec k))) := by
  rw [hasSlaterCondition_iff]; refine ⟨ex31Vec 5, ⟨by simp, by norm_num⟩, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · simp only [ex31g_zero, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply]
    linarith [show (k : ℝ) ≤ 18 by exact_mod_cast hk18]
  · simp only [ex31g_one, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply]
    linarith [show (5 : ℝ) ≤ k by exact_mod_cast hk5]
  · simp only [ex31g_two, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply]
    rw [ex31g3TermY_of_nonneg (by positivity), ex31g3TermX_of_nonneg (by norm_num)]
    linarith [(sq_lt_sq₀ (by positivity : (0 : ℝ) ≤ (11 / 40) * k * Real.sqrt k)
      (by positivity : (0 : ℝ) ≤ 10 * Real.sqrt (5 + 1 / 10))).1 (by
        rw [(ex31g2_sq_eq (x := 5) (y := k) (by norm_num) (by positivity)).1,
          (ex31g2_sq_eq (x := 5) (y := k) (by norm_num) (by positivity)).2]
        nlinarith [pow_le_pow_left₀ (by positivity)
          (show (k : ℝ) ≤ 18 by exact_mod_cast hk18) 3])]

/-- Exact classification of the feasible integer set `T = feasibleYSet ex31g ex31X ex31Y`. -/
theorem ex31_mem_feasibleYSet_iff {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ feasibleYSet ex31g ex31X ex31Y ↔ ∃ k : ℕ, 4 ≤ k ∧ k ≤ 18 ∧ y 0 = k := by
  rw [mem_feasibleYSet_iff, ex31_mem_intSubset_iff]; constructor
  · rintro ⟨⟨k, _, hyk⟩, ⟨x, hxg⟩⟩
    rw [mem_nlpFeasibleSet_iff, mem_ex31X_iff,
      show y = ex31Vec k by rw [eq_ex31Vec y, hyk]] at hxg
    have hk4 : 4 ≤ k := by
      by_contra hlt; have h1 := hxg.2 1
      simp only [ex31g_one, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply] at h1
      nlinarith [sq_nonneg (x 0 - 1), show (k : ℝ) ≤ 3 by exact_mod_cast (by omega : k ≤ 3)]
    have hk18 : k ≤ 18 := by
      by_contra hgt; have h0 := hxg.2 0; have h2 := hxg.2 2
      simp only [ex31g_zero, ex31g_two, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply] at h0 h2
      rw [ex31g2_le_zero_iff_nonneg hxg.1.1 (by positivity)] at h2
      rcases (by omega : k = 19 ∨ k = 20) with rfl | rfl
      · norm_num at h2; nlinarith [hxg.1.1]
      · norm_num [show x 0 = 0 by nlinarith [sq_nonneg (x 0)]] at h2
    exact ⟨k, hk4, hk18, hyk⟩
  · rintro ⟨k, hk4, hk18, hyk⟩; refine ⟨⟨k, by omega, hyk⟩, ?_⟩
    rw [show y = ex31Vec k by rw [eq_ex31Vec y, hyk]]
    rcases eq_or_lt_of_le hk4 with rfl | hk5
    · exact ⟨ex31Vec 1, mem_nlpFeasibleSet_iff.2 ⟨by simp, fun i ↦ by
        simpa [ex31InitZ_def] using
          (mem_minlpFeasibleSet_iff.1 ex31_init_mem_minlpFeasibleSet).2.2 i⟩⟩
    · obtain ⟨x, hxX, hxlt⟩ :=
        hasSlaterCondition_iff.1 (ex31_hasSlaterCondition_of_ge_five hk5 hk18)
      exact ⟨x, mem_nlpFeasibleSet_iff.2 ⟨hxX, fun i ↦ (hxlt i).le⟩⟩

/-- Exact classification of the infeasible integer set `S = infeasibleYSet ex31g ex31X ex31Y`. -/
theorem ex31_mem_infeasibleYSet_iff {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ infeasibleYSet ex31g ex31X ex31Y ↔ ∃ k : ℕ, (k ≤ 3 ∨ k = 19 ∨ k = 20) ∧ y 0 = k := by
  rw [mem_infeasibleYSet_iff, ex31_mem_intSubset_iff]; constructor
  · rintro ⟨⟨k, _, hyk⟩, hy_inf⟩
    have : ¬(4 ≤ k ∧ k ≤ 18) := fun ⟨h4, h18⟩ ↦
      hy_inf (mem_feasibleYSet_iff.1 (ex31_mem_feasibleYSet_iff.2 ⟨k, h4, h18, hyk⟩)).2
    exact ⟨k, by omega, hyk⟩
  · rintro ⟨k, hk, hyk⟩
    refine ⟨⟨k, by omega, hyk⟩, fun hfeas ↦ ?_⟩
    obtain ⟨j, hj4, hj18, hyj⟩ := ex31_mem_feasibleYSet_iff.1
      (mem_feasibleYSet_iff.2 ⟨ex31_mem_intSubset_iff.2 ⟨k, by omega, hyk⟩, hfeas⟩)
    have := Nat.cast_injective (R := ℝ) (hyj.symm.trans hyk); omega

/-- Slater qualification `(A1)` fails at the initial slice `y = 4` because `g₁(x, 4) ≥ 0`. -/
theorem ex31_not_hasSlaterCondition_four :
    ¬ HasSlaterCondition ex31X (fun i x ↦ ex31g i (WithLp.toLp 2 (x, ex31Vec 4))) := by
  rw [hasSlaterCondition_iff]; rintro ⟨x, _, hlt⟩; have h1 := hlt 1
  simp only [ex31g_one, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply] at h1
  nlinarith [sq_nonneg (x 0 - 1)]

/-- Consequently, global Slater condition `HasMINLPSlater` fails for Example 3.1 at `y = 4`. -/
theorem ex31_not_hasMINLPSlater : ¬ HasMINLPSlater ex31g ex31X ex31Y := fun h ↦
  ex31_not_hasSlaterCondition_four ((hasMINLPSlater_iff.1 h) (ex31Vec 4)
    (ex31_mem_feasibleYSet_iff.2 ⟨4, le_rfl, by omega, rfl⟩))

/-- The initial point `x₀ = 1` uniquely solves `NLP(4)`. -/
theorem ex31_init_isNLPOptimal : IsNLPOptimal ex31f ex31g ex31X (ex31Vec 4) (ex31Vec 1) := by
  rw [isNLPOptimal_iff]
  refine ⟨mem_nlpFeasibleSet_iff.2 ⟨by simp, fun i ↦ by
      simpa [ex31InitZ_def] using
        (mem_minlpFeasibleSet_iff.1 ex31_init_mem_minlpFeasibleSet).2.2 i⟩, fun x hx ↦ ?_⟩
  have h1 := (mem_nlpFeasibleSet_iff.1 hx).2 1
  simp only [ex31g_one, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply] at h1
  change ex31f (WithLp.toLp 2 (ex31Vec 1, ex31Vec 4)) ≤ ex31f (WithLp.toLp 2 (x, ex31Vec 4))
  rw [show x = ex31Vec 1 from
    (eq_ex31Vec x).trans (congrArg ex31Vec (by nlinarith [sq_nonneg (x 0 - 1)]))]

/-! ### 4. Global Optimality for Example 3.1 -/

/-- Exact optimal continuous coordinate `x^* = (11/400)^2 · 14³ - 1/10 = 39503 / 20000`. -/
noncomputable def ex31OptX : ℝ := 39503 / 20000
/-- Exact optimal integer coordinate `y^* = 14`. -/
noncomputable def ex31OptY : ℝ := 14
/-- Exact optimal joint point `(x^*, y^*)` of Example 3.1. -/
noncomputable def ex31OptZ : JointSpace 1 1 := WithLp.toLp 2 (ex31Vec ex31OptX, ex31Vec ex31OptY)
lemma ex31OptX_def : ex31OptX = 39503 / 20000 := by rfl
lemma ex31OptY_def : ex31OptY = 14 := by rfl
lemma ex31OptZ_def : ex31OptZ = WithLp.toLp 2 (ex31Vec ex31OptX, ex31Vec ex31OptY) := by rfl

private noncomputable def ex31MinSliceX (k : ℕ) : ℝ :=
  max 0 ((121 : ℝ) * (k : ℝ) ^ 3 / 160000 - 1 / 10)

/-- The point `(x^*, y^*)` belongs to the MINLP feasible set. -/
theorem ex31_optZ_mem_minlpFeasibleSet : ex31OptZ ∈ minlpFeasibleSet ex31g ex31X ex31Y := by
  rw [mem_minlpFeasibleSet_iff]
  refine ⟨by simp [ex31OptZ_def, ex31OptX_def]; norm_num,
    ex31_mem_intSubset_iff.2 ⟨14, by omega, by simp [ex31OptZ_def, ex31OptY_def]⟩, fun i ↦ ?_⟩
  fin_cases i <;> dsimp <;> [simp [ex31OptZ_def, ex31OptX_def, ex31OptY_def];
    simp [ex31OptZ_def, ex31OptX_def, ex31OptY_def];
    (rw [ex31OptZ_def, ex31g_two, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply,
      ex31Vec_apply, ex31OptX_def, ex31OptY_def,
      ex31g2_le_zero_iff_nonneg (by norm_num) (by norm_num)])] <;> norm_num

private lemma ex31f_slice_lower_bound {z : JointSpace 1 1} {k : ℕ}
    (hz : z ∈ minlpFeasibleSet ex31g ex31X ex31Y) (hyk : z.snd 0 = k) :
    ex31f (WithLp.toLp 2 (ex31Vec (ex31MinSliceX k), ex31Vec k)) ≤ ex31f z := by
  rw [mem_minlpFeasibleSet_iff, mem_ex31X_iff] at hz; have h2 := hz.2.2 2
  rw [ex31g_two, hyk, ex31g2_le_zero_iff_nonneg hz.1.1 (by positivity)] at h2
  have hsq : (ex31MinSliceX k) ^ 2 ≤ (z.fst 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le hz.1.1 h2) 2
  simp only [ex31f_apply, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply, hyk]; linarith

private lemma ex31_feasible_slice_k {z : JointSpace 1 1}
    (hz : z ∈ minlpFeasibleSet ex31g ex31X ex31Y) : ∃ k : ℕ, 4 ≤ k ∧ k ≤ 18 ∧ z.snd 0 = k := by
  have hzm := mem_minlpFeasibleSet_iff.1 hz
  exact ex31_mem_feasibleYSet_iff.1
    (mem_feasibleYSet_iff.2 ⟨hzm.2.1, ⟨z.fst, mem_nlpFeasibleSet_iff.2 ⟨hzm.1, hzm.2.2⟩⟩⟩)

/-- Global optimality of `(x^*, y^*) = (39503/20000, 14)` for Example 3.1. -/
theorem ex31_isMINLPOptimal : IsMINLPOptimal ex31f ex31g ex31X ex31Y ex31OptZ := by
  rw [isMINLPOptimal_iff]; refine ⟨ex31_optZ_mem_minlpFeasibleSet, fun z hz ↦ ?_⟩
  obtain ⟨k, hk4, hk18, hyk⟩ := ex31_feasible_slice_k hz
  refine le_trans ?_ (ex31f_slice_lower_bound hz hyk)
  simp only [ex31f_apply, ex31OptZ_def, ex31OptX_def, ex31OptY_def, ex31MinSliceX,
    WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply]
  interval_cases k <;> norm_num

/-- Uniqueness of the global optimizer `ex31OptZ` for Example 3.1. -/
theorem ex31_isMINLPOptimal_unique {z : JointSpace 1 1}
    (hz : IsMINLPOptimal ex31f ex31g ex31X ex31Y z) : z = ex31OptZ := by
  have hz_feas := (isMINLPOptimal_iff.1 hz).1; have hzm := mem_minlpFeasibleSet_iff.1 hz_feas
  obtain ⟨k, hk4, hk18, hyk⟩ := ex31_feasible_slice_k hz_feas
  have hle : ex31f z ≤ ex31f ex31OptZ :=
    (isMINLPOptimal_iff.1 hz).2 ex31_optZ_mem_minlpFeasibleSet
  have hk14 : k = 14 := by
    by_contra hne
    have hst : ex31f ex31OptZ < ex31f (WithLp.toLp 2 (ex31Vec (ex31MinSliceX k), ex31Vec k)) := by
      simp only [ex31f_apply, ex31OptZ_def, ex31OptX_def, ex31OptY_def, ex31MinSliceX,
        WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply]
      interval_cases k <;> first | contradiction | norm_num
    linarith [ex31f_slice_lower_bound hz_feas hyk]
  subst hk14; have h2 := hzm.2.2 2
  rw [ex31g_two, hyk, ex31g2_le_zero_iff_nonneg (mem_ex31X_iff.1 hzm.1).1 (by norm_num)] at h2
  have hx_eq : z.fst 0 = ex31OptX := by
    simp only [ex31f_apply, hyk, ex31OptZ_def, ex31OptY_def, WithLp.toLp_fst, WithLp.toLp_snd,
      ex31Vec_apply] at hle; rw [ex31OptX_def] at hle ⊢; norm_num at h2; nlinarith
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective (by
    ext i <;> fin_cases i <;> [exact hx_eq; exact hyk])

/-- Exact rational optimal objective value `-18899616919 / 36000000000`. -/
theorem ex31_optVal_eq : ex31f ex31OptZ = -18899616919 / 36000000000 := by
  simp [ex31OptZ_def, ex31OptX_def, ex31OptY_def]; norm_num

/-- Extended-real optimal value `minlpOptVal` for Example 3.1. -/
theorem ex31_minlpOptVal_eq :
    minlpOptVal ex31f ex31g ex31X ex31Y = ((-18899616919 / 36000000000 : ℝ) : EReal) := by
  rw [minlpOptVal_eq_coe_of_isMINLPOptimal ex31_isMINLPOptimal, ex31_optVal_eq]

/-- Four-decimal bracket matching `f^* = -0.5249` (truncated) in Example 3.1. -/
theorem ex31_optVal_bounds :
    (-525 : ℝ) / 1000 < ex31f ex31OptZ ∧ ex31f ex31OptZ < -5249 / 10000 := by
  rw [ex31_optVal_eq]; norm_num

/-! ### 5. Subdifferentials, Iteration 2 (`y₂ = 17`), Scaling Parameters, and Cut Behavior -/

private lemma convex_hasGradientAt_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {g z : H} (hg : HasGradientAt φ g z) :
    g ∈ subdifferential (innerₗ H) (fun w ↦ (φ w : EReal)) z := by
  rw [mem_subdifferential_coe_iff]; intro y
  have hψ : HasDerivAt (fun t : ℝ ↦ φ (z + t • (y - z))) ⟪g, y - z⟫_ℝ 0 := by
    have h0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ H g) (z + (0 : ℝ) • (y - z)) := by
      simpa using hg.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h0.comp_hasDerivAt 0 h1
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ (z + t • (y - z)) - φ z) ≤ φ y - φ z := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht0, ht1⟩
    have hc := hφ.2 (Set.mem_univ z) (Set.mem_univ y) (sub_nonneg.2 ht1.le) ht0.le (by ring)
    rw [show (1 - t) • z + t • y = z + t • (y - z) by rw [sub_smul, one_smul, smul_sub]; abel,
      smul_eq_mul, smul_eq_mul] at hc
    simpa [← mul_assoc, ht0.ne'] using mul_le_mul_of_nonneg_left
      (by linarith : φ (z + t • (y - z)) - φ z ≤ t * (φ y - φ z)) (inv_nonneg.2 ht0.le)
  have ht : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (z + t • (y - z)) - φ z))
      (𝓝[>] 0) (𝓝 ⟪g, y - z⟫_ℝ) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hψ).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.1 ht))
  have hle := le_of_tendsto ht hle_ev; rw [innerₗ_apply_apply, real_inner_comm]; linarith

/-- `ex31GradF z` belongs to the joint subdifferential of `ex31f` at `z`. -/
theorem ex31f_grad_mem_subdifferential (z : JointSpace 1 1) :
    ex31GradF z ∈ subdifferential (innerₗ (JointSpace 1 1)) (fun w ↦ (ex31f w : EReal)) z :=
  convex_hasGradientAt_mem_subdifferential ex31_convexOn_f (ex31f_hasGradientAt z)

/-- `ex31GradG i z` belongs to the joint subdifferential of `ex31g i` at `z`. -/
theorem ex31g_grad_mem_subdifferential (i : Fin 3) (z : JointSpace 1 1) :
    ex31GradG i z ∈ subdifferential (innerₗ (JointSpace 1 1)) (fun w ↦ (ex31g i w : EReal)) z :=
  convex_hasGradientAt_mem_subdifferential (ex31_convexOn_g i) (ex31g_hasGradientAt i z)

/-- Iteration-2 continuous coordinate `x₂ = (11/400)^2 · 17³ - 1/10 = 578473 / 160000`. -/
noncomputable def ex31Iter2X : ℝ := 578473 / 160000
/-- Iteration-2 joint point `(x₂, 17)` of Example 3.1. -/
noncomputable def ex31Iter2Z : JointSpace 1 1 := WithLp.toLp 2 (ex31Vec ex31Iter2X, ex31Vec 17)
lemma ex31Iter2X_def : ex31Iter2X = 578473 / 160000 := by rfl
lemma ex31Iter2Z_def : ex31Iter2Z = WithLp.toLp 2 (ex31Vec ex31Iter2X, ex31Vec 17) := by rfl

private lemma ex31Iter2_sqrt_eq :
    Real.sqrt (ex31Iter2X + 1 / 10) = (187 / 400 : ℝ) * Real.sqrt 17 := by
  rw [ex31Iter2X_def, show (578473 / 160000 : ℝ) + 1 / 10 = (187 / 400 : ℝ) ^ 2 * 17 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Iteration-2 constraint value `g₀(x₂, 17)`. -/
theorem ex31_iter2_g0_eq : ex31g 0 ex31Iter2Z = -1201368988271 / 512000000000 := by
  simp [ex31Iter2Z_def, ex31Iter2X_def]; norm_num

/-- Iteration-2 constraint value `g₁(x₂, 17)`. -/
theorem ex31_iter2_g1_eq : ex31g 1 ex31Iter2Z = -13136880348271 / 1024000000000 := by
  simp [ex31Iter2Z_def, ex31Iter2X_def]; norm_num

/-- Iteration-2 constraint value `g₂(x₂, 17) = 0`. -/
theorem ex31_iter2_g2_eq : ex31g 2 ex31Iter2Z = 0 := by
  simp only [ex31g_two, ex31Iter2Z_def, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply]
  rw [ex31g3TermY_of_nonneg (by norm_num),
    ex31g3TermX_of_nonneg (by rw [ex31Iter2X_def]; norm_num), ex31Iter2_sqrt_eq]; ring

/-- `x₂ = 578473 / 160000` is optimal for `NLP(17)`. -/
theorem ex31_iter2_isNLPOptimal :
    IsNLPOptimal ex31f ex31g ex31X (ex31Vec 17) (ex31Vec ex31Iter2X) := by
  rw [isNLPOptimal_iff, mem_nlpFeasibleSet_iff]
  refine ⟨⟨by simp [ex31Iter2X_def]; norm_num, fun i ↦ ?_⟩, fun x hx ↦ ?_⟩
  · fin_cases i <;> dsimp <;> [have h := ex31_iter2_g0_eq; have h := ex31_iter2_g1_eq;
      have h := ex31_iter2_g2_eq] <;> rw [ex31Iter2Z_def] at h <;> linarith
  · rw [mem_nlpFeasibleSet_iff, mem_ex31X_iff] at hx; have h2 := hx.2 2
    rw [ex31g_two, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply,
      ex31g2_le_zero_iff_nonneg hx.1.1 (by norm_num)] at h2
    change ex31f (WithLp.toLp 2 (ex31Vec ex31Iter2X, ex31Vec 17)) ≤
      ex31f (WithLp.toLp 2 (x, ex31Vec 17))
    simp only [ex31f_apply, WithLp.toLp_fst, WithLp.toLp_snd, ex31Vec_apply]
    linarith [pow_le_pow_left₀ (by rw [ex31Iter2X_def]; norm_num)
      (show ex31Iter2X ≤ x 0 by rw [ex31Iter2X_def]; norm_num at h2 ⊢; exact h2) 2]

/-- Active constraint indices at `(x₂, 17)`: `I(x₂) = {2}`. -/
theorem ex31_iter2_activeIndices :
    activeIndices ex31g (ex31Vec ex31Iter2X) (ex31Vec 17) = {2} := by
  ext i; rw [mem_activeIndices_iff, Finset.mem_singleton]
  have h0 := ex31_iter2_g0_eq; have h1 := ex31_iter2_g1_eq; rw [ex31Iter2Z_def] at h0 h1
  fin_cases i <;> dsimp <;> [exact ⟨fun h ↦ absurd (h0 ▸ h) (by norm_num), by simp⟩;
    exact ⟨fun h ↦ absurd (h1 ▸ h) (by norm_num), by simp⟩;
    exact ⟨fun _ ↦ rfl, fun _ ↦ ex31_iter2_g2_eq⟩]

/-- Inactive constraint indices at `(x₂, 17)`: `J(x₂) = {0, 1}`. -/
theorem ex31_iter2_inactiveIndices :
    inactiveIndices ex31g (ex31Vec ex31Iter2X) (ex31Vec 17) = {0, 1} := by
  rw [inactiveIndices_def, ex31_iter2_activeIndices]; decide

/-- Exact gradient-based KKT tuple at `(x₂, 17)`. -/
theorem ex31_iter2_isFeasibleKKT :
    let lam : Fin 3 → ℝ := ![0, 0, ex31Iter2X * Real.sqrt (ex31Iter2X + 1 / 10) / 25]
    IsFeasibleKKT ex31f ex31g ex31X (ex31Vec ex31Iter2X) (ex31Vec 17)
      lam (ex31GradF ex31Iter2Z).fst (ex31GradF ex31Iter2Z).snd
      (fun i ↦ (ex31GradG i ex31Iter2Z).fst) (fun i ↦ (ex31GradG i ex31Iter2Z).snd) := by
  intro lam; rw [isFeasibleKKT_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i <;> [simp [lam]; simp [lam]; (dsimp [lam]; rw [ex31Iter2X_def]; positivity)]
  · fin_cases i <;> [simp [lam]; simp [lam];
      simpa [ex31Iter2Z_def] using mul_eq_zero_of_right (lam 2) ex31_iter2_g2_eq]
  · rw [show (ex31GradF ex31Iter2Z).fst +
        ∑ i : Fin 3, lam i • (ex31GradG i ex31Iter2Z).fst = 0 by
      ext j; fin_cases j; rw [Fin.sum_univ_three]
      have hg2 : (ex31GradG 2 ex31Iter2Z).fst 0 = -5 / Real.sqrt (ex31Iter2X + 1 / 10) := by
        simp only [ex31GradG_two, ex31Iter2Z_def, WithLp.toLp_fst, ex31Vec_apply]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by rw [ex31Iter2X_def]; norm_num) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      dsimp [lam]; rw [hg2]; simp only [ex31GradF_fst, ex31GradG_zero, ex31GradG_one,
        ex31Iter2Z_def, WithLp.toLp_fst, ex31Vec_apply, zero_mul, zero_add]
      rw [ex31Iter2_sqrt_eq]; field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 17)).ne']
      ring, neg_zero]
    exact zero_mem_normalCone (by simp [ex31Iter2X_def]; norm_num)
  · simpa [ex31Iter2Z_def] using ex31f_grad_mem_subdifferential ex31Iter2Z
  · simpa [ex31Iter2Z_def] using ex31g_grad_mem_subdifferential i ex31Iter2Z

private lemma ex31_iter2_piSet_le {v : ℝ}
    (hv : v ∈ piSet ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17)
      (fun i ↦ (ex31GradG i ex31Iter2Z).fst) (fun i ↦ (ex31GradG i ex31Iter2Z).snd)) :
    v ≤ 9801038268271 / 512000000000 := by
  rw [mem_piSet_iff, ex31_iter2_inactiveIndices] at hv
  rcases hv with ⟨i, hi, x, hxX, y, hyY, rfl⟩
  rw [mem_ex31X_iff] at hxX; rw [mem_intSubset_iff, mem_ex31Y_iff] at hyY
  rw [inner_jointSpace1_eq]; simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.sub_apply,
    ex31Vec_apply]
  rcases (by simpa using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [ex31Iter2Z_def, ex31Iter2X_def] <;> nlinarith [hxX.2, hyY.1.1, hyY.1.2]

/-- Exact value of `Π₂` (`piParam`) at `(x₂, 17)`. -/
theorem ex31_iter2_piParam_eq :
    piParam ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17)
      (fun i ↦ (ex31GradG i ex31Iter2Z).fst) (fun i ↦ (ex31GradG i ex31Iter2Z).snd) =
      9801038268271 / 512000000000 := by
  rw [piParam_def]
  have hmem : (9801038268271 / 512000000000 : ℝ) ∈
      piSet ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17)
        (fun i ↦ (ex31GradG i ex31Iter2Z).fst) (fun i ↦ (ex31GradG i ex31Iter2Z).snd) := by
    rw [mem_piSet_iff, ex31_iter2_inactiveIndices]
    refine ⟨1, by simp, ex31Vec 20, by simp, ex31Vec 0, ex31_mem_intSubset_iff.2 ⟨0, by omega,
      by simp⟩, by rw [inner_jointSpace1_eq]; simp [ex31Iter2Z_def, ex31Iter2X_def]; norm_num⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ fun _ hv ↦ ex31_iter2_piSet_le hv)
    (le_csSup ⟨_, fun _ hv ↦ ex31_iter2_piSet_le hv⟩ hmem)

/-- Exact value of `ρ₂` (`rhoParam`) at `(x₂, 17)` from `\eqref{3.33-251030}`. -/
theorem ex31_iter2_rhoParam_eq :
    rhoParam ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17)
      (fun i ↦ (ex31GradG i ex31Iter2Z).fst) (fun i ↦ (ex31GradG i ex31Iter2Z).snd) =
      1201368988271 / 9801038268271 := by
  rw [rhoParam_def, ex31_iter2_inactiveIndices, ex31_iter2_piParam_eq]; dsimp only
  split_ifs with h
  · have h0 := ex31_iter2_g0_eq; have h1 := ex31_iter2_g1_eq; rw [ex31Iter2Z_def] at h0 h1
    rw [Finset.sup'_insert (H := by simp), Finset.sup'_singleton,
      sup_eq_left.2 (by rw [h0, h1]; norm_num), h0]; norm_num
  · exact absurd ⟨by simp, by norm_num⟩ h

/-- Comparison of `rhoParam` (`≈ 0.1226`) and Fig. 4 caption ratio `-g₀ / (-g₁)` (`≈ 0.1829`). -/
theorem ex31_iter2_rho_and_fig4_bounds :
    ((1225 / 10000 : ℝ) < rhoParam ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17)
      (fun i ↦ (ex31GradG i ex31Iter2Z).fst) (fun i ↦ (ex31GradG i ex31Iter2Z).snd) ∧
     rhoParam ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17)
      (fun i ↦ (ex31GradG i ex31Iter2Z).fst) (fun i ↦ (ex31GradG i ex31Iter2Z).snd) <
      1226 / 10000) ∧
    ((1829 / 10000 : ℝ) < (-ex31g 0 ex31Iter2Z) / (-ex31g 1 ex31Iter2Z) ∧
     (-ex31g 0 ex31Iter2Z) / (-ex31g 1 ex31Iter2Z) < 183 / 1000) := by
  rw [ex31_iter2_rhoParam_eq, ex31_iter2_g0_eq, ex31_iter2_g1_eq]; norm_num

/-- Because `g₂(x₂, 17) = 0`, any `r > 0` yields the exact `g₂`-cut
`x ≥ 578473 / 160000 + (104907 / 160000) * (y - 17)`. -/
theorem ex31_iter2_g2_cut_iff {r : ℝ} (hr : 0 < r) (w : JointSpace 1 1) :
    ex31g 2 ex31Iter2Z + r * ⟪ex31GradG 2 ex31Iter2Z, w - ex31Iter2Z⟫_ℝ ≤ 0 ↔
      578473 / 160000 + (104907 / 160000) * (w.snd 0 - 17) ≤ w.fst 0 := by
  rw [ex31_iter2_g2_eq, zero_add]
  have hs : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  have hinner : ⟪ex31GradG 2 ex31Iter2Z, w - ex31Iter2Z⟫_ℝ =
      ((-2000 / 187) * (w.fst 0 - 578473 / 160000) + (561 / 80) * (w.snd 0 - 17)) /
        Real.sqrt 17 := by
    rw [inner_jointSpace1_eq]; simp only [ex31GradG_two, ex31Iter2Z_def, WithLp.toLp_fst,
      WithLp.toLp_snd, ex31Vec_apply]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [ex31Iter2X_def]; norm_num) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, ex31Iter2_sqrt_eq, ex31Iter2X_def]
    change (-5 / ((187 / 400 : ℝ) * Real.sqrt 17)) * (w.fst 0 - 578473 / 160000) +
        ((33 / 80) * Real.sqrt 17) * (w.snd 0 - 17) = _
    field_simp [hs.ne']; rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hinner, ← mul_div_assoc, mul_div_right_comm]
  exact ⟨fun h ↦ by linarith [nonpos_of_mul_nonpos_right h (div_pos hr hs)],
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos (div_pos hr hs).le (by linarith)⟩

/-- Specialization of the `g₂`-cut at `y = 15`: satisfied iff `368659 / 160000 ≤ x`. -/
theorem ex31_iter2_g2_cut_y15_iff {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ex31g 2 ex31Iter2Z + r * ⟪ex31GradG 2 ex31Iter2Z,
        WithLp.toLp 2 (ex31Vec x, ex31Vec 15) - ex31Iter2Z⟫_ℝ ≤ 0 ↔ 368659 / 160000 ≤ x := by
  rw [ex31_iter2_g2_cut_iff hr]; simp; norm_num

/-- Specialization of the `g₂`-cut at `y = 13`: satisfied iff `31769 / 32000 ≤ x`. -/
theorem ex31_iter2_g2_cut_y13_iff {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ex31g 2 ex31Iter2Z + r * ⟪ex31GradG 2 ex31Iter2Z,
        WithLp.toLp 2 (ex31Vec x, ex31Vec 13) - ex31Iter2Z⟫_ℝ ≤ 0 ↔ 31769 / 32000 ≤ x := by
  rw [ex31_iter2_g2_cut_iff hr]; simp; norm_num

/-- `(x^*, 14)` satisfies the `g₂`-cut, while `(3/2, 15)` and `(9/10, 13)` are cut off. -/
theorem ex31_iter2_g2_cut_examples {r : ℝ} (hr : 0 < r) :
    (ex31g 2 ex31Iter2Z + r * ⟪ex31GradG 2 ex31Iter2Z, ex31OptZ - ex31Iter2Z⟫_ℝ ≤ 0) ∧
    (0 < ex31g 2 ex31Iter2Z + r * ⟪ex31GradG 2 ex31Iter2Z,
      WithLp.toLp 2 (ex31Vec (3 / 2), ex31Vec 15) - ex31Iter2Z⟫_ℝ) ∧
    (0 < ex31g 2 ex31Iter2Z + r * ⟪ex31GradG 2 ex31Iter2Z,
      WithLp.toLp 2 (ex31Vec (9 / 10), ex31Vec 13) - ex31Iter2Z⟫_ℝ) :=
  ⟨by rw [ex31_iter2_g2_cut_iff hr]; simp [ex31OptZ_def, ex31OptX_def, ex31OptY_def]; norm_num,
   by rw [← not_le, ex31_iter2_g2_cut_y15_iff hr]; norm_num,
   by rw [← not_le, ex31_iter2_g2_cut_y13_iff hr]; norm_num⟩

/-- For inactive `i ∈ {0, 1}` at `(x₂, 17)`, any `0 ≤ r ≤ 1` weakens the unscaled OA cut. -/
theorem ex31_iter2_inactive_cut_weaker {i : Fin 3} (hi : i = 0 ∨ i = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w : JointSpace 1 1)
    (hOA : ex31g i ex31Iter2Z + ⟪ex31GradG i ex31Iter2Z, w - ex31Iter2Z⟫_ℝ ≤ 0) :
    ex31g i ex31Iter2Z + r * ⟪ex31GradG i ex31Iter2Z, w - ex31Iter2Z⟫_ℝ ≤ 0 := by
  have hgi : ex31g i ex31Iter2Z ≤ 0 := by
    rcases hi with rfl | rfl <;> [rw [ex31_iter2_g0_eq]; rw [ex31_iter2_g1_eq]] <;> norm_num
  rcases le_total 0 ⟪ex31GradG i ex31Iter2Z, w - ex31Iter2Z⟫_ℝ with h | h <;>
    [linarith [mul_le_of_le_one_left h hr1]; linarith [mul_nonpos_of_nonneg_of_nonpos hr0 h]]

/-- With `ρ₂ = rhoParam`, both inactive cuts (`i = 0, 1`) at `(x₂, 17)` hold across the entire box
`ex31X × intSubset ex31Y`. -/
theorem ex31_iter2_inactive_cut_rhoParam_all {i : Fin 3} (hi : i = 0 ∨ i = 1)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ex31X)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ intSubset ex31Y) :
    ex31g i ex31Iter2Z +
      rhoParam ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17)
          (fun j ↦ (ex31GradG j ex31Iter2Z).fst) (fun j ↦ (ex31GradG j ex31Iter2Z).snd) *
        ⟪ex31GradG i ex31Iter2Z, WithLp.toLp 2 (x, y) - ex31Iter2Z⟫_ℝ ≤ 0 := by
  rw [ex31_iter2_rhoParam_eq]
  have hmem : ⟪ex31GradG i ex31Iter2Z, WithLp.toLp 2 (x, y) - ex31Iter2Z⟫_ℝ ∈
      piSet ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17)
        (fun j ↦ (ex31GradG j ex31Iter2Z).fst) (fun j ↦ (ex31GradG j ex31Iter2Z).snd) :=
    mem_piSet_iff.2 ⟨i, by rw [ex31_iter2_inactiveIndices]; rcases hi with rfl | rfl <;> simp,
      x, hx, y, hy, by simp [ex31Iter2Z_def, ex31Iter2X_def]⟩
  have hmul := mul_le_mul_of_nonneg_left (ex31_iter2_piSet_le hmem)
    (by norm_num : (0 : ℝ) ≤ 1201368988271 / 9801038268271)
  rcases hi with rfl | rfl <;> [rw [ex31_iter2_g0_eq]; rw [ex31_iter2_g1_eq]] <;> linarith

end Papers.arxiv_2602_04122
