/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35064.Basic
public import Papers.arxiv_2610_35064.Isoperimetric
public import Papers.arxiv_2610_35064.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Type-II Singularity Formation under Slow Anisotropic Gage Flows

Formalization of the Type-I/Type-II blow-up dichotomy, blow-up lower bound, Type-I rescaling
analysis, positive lower bound for the Type-I rescaled speed, and the Type-II blow-up theorem
for immersed locally convex curves evolving under the generalized anisotropic Gage area-preserving
flow

`∂_t X = (κ_σ^α - λ(t)) N`  (`0 < α ≤ 1`).

## Main declarations

* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.IsTypeISingularity`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.IsTypeIISingularity`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.isTypeIISingularity_iff_v`: Type-I and Type-II
  finite-time singularity predicates (`\eqref{eq:type-I-definition}`,
  `\eqref{eq:type-II-definition}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.exists_blowup_lower_bound`: blow-up rate lower
  bound `sup_θ v(θ, t) ≥ c (T - t)^{-1/p}` (`\eqref{eq:lower-blowup}`).
* `Papers.«arxiv-2610.35064».typeIScale`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.typeISpeed`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.typeISpeed_C1_bound`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.typeISpeed_positive_max`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.exists_typeI_limit_curve`: Type-I rescaled
  variables `r(t) = (T - t)^{1/(α+1)}` and `U(θ, t) = r(t)^α v(θ, t)`, uniform `C¹` and lower
  bounds, and convergence to the limiting curve `X_T` (`\eqref{eq:rU}`–`\eqref{eq:X-limit-rate}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.typeISpeed_lower_bound`: uniform positive lower
  bound `U(θ, t) ≥ c > 0` near `T` under the Type-I and length lower bound assumptions
  (`\label{lem:U-lower}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.typeII_blowup_of_length_lower_bound`: every
  finite-time singularity with `inf_{t < T} L(t) > 0` is of Type-II (`\label{thm:typeII}`,
  `\eqref{eq:typeII-main}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.typeII_blowup_of_area_ne_zero`: every finite-time
  singularity with nonzero initial signed area `A(0) ≠ 0` is of Type-II (`Section 1.2`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`).
* Section 1.1 (`\eqref{eq:type-I-definition}`, `\eqref{eq:type-II-definition}`), Section 1.2
  (Theorem 1.1 `\label{thm:typeII}` and area corollary), and Section 3 (`\label{sec:typeII}`,
  Lemma 3.1 `\label{lem:U-lower}`, `\eqref{eq:rU}`–`\eqref{eq:Yidentity}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff Interval Real

/-! ### Type-I and Type-II singularity predicates (`\eqref{eq:type-I-definition}`,
`\eqref{eq:type-II-definition}`) -/

namespace AnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α T : ℝ} (flow : AnisotropicGageFlow m a α T)

/-- A finite-time singularity at `T` is of **Type-I** if the flow is maximal and `(T - t) κ(θ, t)^{α
+ 1}` stays uniformly bounded on `ℝ × [0, T)`. -/
@[expose] def IsTypeISingularity : Prop :=
  flow.IsMaximalFlow ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T, ∀ θ : ℝ, (T - t) * (flow.κ θ t) ^ (α + 1) ≤ C

theorem isTypeISingularity_def :
    flow.IsTypeISingularity ↔
      flow.IsMaximalFlow ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T, ∀ θ : ℝ, (T - t) * (flow.κ θ t) ^ (α + 1) ≤ C :=
  Iff.rfl

/-- A finite-time singularity at `T` is of **Type-II** if the flow is maximal and fails to be of
Type-I. -/
@[expose] def IsTypeIISingularity : Prop :=
  flow.IsMaximalFlow ∧ ¬ flow.IsTypeISingularity

theorem isTypeIISingularity_def :
    flow.IsTypeIISingularity ↔ flow.IsMaximalFlow ∧ ¬ flow.IsTypeISingularity :=
  Iff.rfl

private lemma κ_rpow_alpha_add_one {θ t : ℝ} (ht : t ∈ Ico 0 T) :
    (flow.κ θ t) ^ (α + 1) = (flow.v θ t) ^ flow.p / (a.φ θ) ^ (α + 1) := by
  have hv_pos : 0 < flow.v θ t := flow.v_pos θ t ht
  have hφ_pos : 0 < a.φ θ := a.φ_pos θ
  rw [flow.p_def]
  change ((flow.v θ t) ^ (1 / α) / a.φ θ) ^ (α + 1) =
    (flow.v θ t) ^ (1 + 1 / α) / (a.φ θ) ^ (α + 1)
  rw [Real.div_rpow (Real.rpow_nonneg hv_pos.le _) hφ_pos.le, ← Real.rpow_mul hv_pos.le]
  have hexp : (1 / α) * (α + 1) = 1 + 1 / α := by
    field_simp [flow.hα_pos.ne']
  rw [hexp]

private lemma v_rpow_one_div_alpha_eq_κ_mul_φ (θ t : ℝ) :
    (flow.v θ t) ^ (1 / α) = flow.κ θ t * a.φ θ := by
  have hφ_ne : a.φ θ ≠ 0 := (a.φ_pos θ).ne'
  change flow.κσ θ t = (flow.κσ θ t / a.φ θ) * a.φ θ
  rw [div_mul_cancel₀ _ hφ_ne]

/-- Equivalence between `IsMaximalFlow` (`sup κ = ∞`) and unboundedness of `v = κ_σ^α`. -/
theorem isMaximalFlow_iff_v :
    flow.IsMaximalFlow ↔ ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ θ : ℝ, M < flow.v θ t := by
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  constructor
  · intro hmax M
    let M' : ℝ := (max M 1) ^ (1 / α) / φ_min
    obtain ⟨t, ht, θ, hκ_gt⟩ := hmax M'
    refine ⟨t, ht, θ, ?_⟩
    have hv_pos : 0 < flow.v θ t := flow.v_pos θ t ht
    have hκ_pos : 0 < flow.κ θ t := flow.κ_pos ht
    have h1 : (max M 1) ^ (1 / α) < flow.κ θ t * φ_min := (div_lt_iff₀ hφ_min_pos).mp hκ_gt
    have h2 : flow.κ θ t * φ_min ≤ (flow.v θ t) ^ (1 / α) := by
      rw [flow.v_rpow_one_div_alpha_eq_κ_mul_φ]
      exact mul_le_mul_of_nonneg_left (hφ_bounds θ).1 hκ_pos.le
    have h3 : ((max M 1) ^ (1 / α)) ^ α < ((flow.v θ t) ^ (1 / α)) ^ α :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) (lt_of_lt_of_le h1 h2) flow.hα_pos
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hv_pos.le,
      one_div_mul_cancel flow.hα_pos.ne', Real.rpow_one, Real.rpow_one] at h3
    exact lt_of_le_of_lt (le_max_left M 1) h3
  · intro hv_unb M
    let M' : ℝ := (max (M * φ_max) 1) ^ α
    obtain ⟨t, ht, θ, hv_gt⟩ := hv_unb M'
    refine ⟨t, ht, θ, ?_⟩
    have hv_pos : 0 < flow.v θ t := flow.v_pos θ t ht
    have h1 : (M' : ℝ) ^ (1 / α) < (flow.v θ t) ^ (1 / α) :=
      Real.rpow_lt_rpow (by positivity) hv_gt (one_div_pos.mpr flow.hα_pos)
    dsimp only [M'] at h1
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel flow.hα_pos.ne', Real.rpow_one,
      flow.v_rpow_one_div_alpha_eq_κ_mul_φ] at h1
    have h2 : M * φ_max < flow.κ θ t * φ_max := by
      calc M * φ_max ≤ max (M * φ_max) 1 := le_max_left _ _
        _ < flow.κ θ t * a.φ θ := h1
        _ ≤ flow.κ θ t * φ_max :=
            mul_le_mul_of_nonneg_left (hφ_bounds θ).2 (flow.κ_pos ht).le
    exact (mul_lt_mul_iff_left₀ hφ_max_pos).mp h2

/-- Type-II singularity characterization in terms of `(T - t) κ(θ, t)^{α + 1}`. -/
theorem isTypeIISingularity_iff_kappa :
    flow.IsTypeIISingularity ↔
      flow.IsMaximalFlow ∧
        ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ θ : ℝ, M < (T - t) * (flow.κ θ t) ^ (α + 1) := by
  constructor
  · rintro ⟨hmax, hnotI⟩
    refine ⟨hmax, fun M ↦ ?_⟩
    by_contra hle; push Not at hle
    apply hnotI
    exact ⟨hmax, max M 0, le_max_right _ _, fun t ht θ ↦ (hle t ht θ).trans (le_max_left _ _)⟩
  · rintro ⟨hmax, hunb⟩
    refine ⟨hmax, fun ⟨_, C, _, hC⟩ ↦ ?_⟩
    obtain ⟨t, ht, θ, hgt⟩ := hunb C
    linarith [hC t ht θ]

/-- Type-II singularity characterization in terms of `(T - t) v(θ, t)^p`, using `0 < φ_min ≤ φ ≤
φ_max` and `(κ_σ)^α = v`, `p = 1 + 1 / α`. -/
theorem isTypeIISingularity_iff_v :
    flow.IsTypeIISingularity ↔
      flow.IsMaximalFlow ∧
        ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ θ : ℝ, M < (T - t) * (flow.v θ t) ^ flow.p := by
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  have hα1_pos : 0 < α + 1 := by linarith [flow.hα_pos]
  rw [flow.isTypeIISingularity_iff_kappa]
  refine and_congr_right fun _ ↦ ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨t', ht', θ', hgt'⟩ := h (M / φ_min ^ (α + 1))
    refine ⟨t', ht', θ', ?_⟩
    have hdt'_pos : 0 < T - t' := sub_pos.mpr ht'.2
    have hv'_pow_pos : 0 < (flow.v θ' t') ^ flow.p := Real.rpow_pos_of_pos (flow.v_pos θ' t' ht') _
    rw [flow.κ_rpow_alpha_add_one ht'] at hgt'
    have hstep' : M / φ_min ^ (α + 1) <
        (T - t') * (flow.v θ' t') ^ flow.p / φ_min ^ (α + 1) := by
      calc M / φ_min ^ (α + 1)
          < (T - t') * ((flow.v θ' t') ^ flow.p / (a.φ θ') ^ (α + 1)) := hgt'
        _ = (T - t') * (flow.v θ' t') ^ flow.p / (a.φ θ') ^ (α + 1) := by ring
        _ ≤ (T - t') * (flow.v θ' t') ^ flow.p / φ_min ^ (α + 1) :=
            div_le_div_of_nonneg_left (mul_pos hdt'_pos hv'_pow_pos).le
              (Real.rpow_pos_of_pos hφ_min_pos _)
              (Real.rpow_le_rpow hφ_min_pos.le (hφ_bounds θ').1 hα1_pos.le)
    exact (div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos hφ_min_pos _)).mp hstep'
  · obtain ⟨t, ht, θ, hgt⟩ := h (M * φ_max ^ (α + 1))
    refine ⟨t, ht, θ, ?_⟩
    have hdt_pos : 0 < T - t := sub_pos.mpr ht.2
    have hv_pow_pos : 0 < (flow.v θ t) ^ flow.p := Real.rpow_pos_of_pos (flow.v_pos θ t ht) _
    rw [flow.κ_rpow_alpha_add_one ht]
    have hdiv : M < (T - t) * (flow.v θ t) ^ flow.p / φ_max ^ (α + 1) :=
      (lt_div_iff₀ (Real.rpow_pos_of_pos hφ_max_pos _)).mpr hgt
    calc M < (T - t) * (flow.v θ t) ^ flow.p / φ_max ^ (α + 1) := hdiv
      _ ≤ (T - t) * (flow.v θ t) ^ flow.p / (a.φ θ) ^ (α + 1) :=
          div_le_div_of_nonneg_left (mul_pos hdt_pos hv_pow_pos).le
            (Real.rpow_pos_of_pos (a.φ_pos θ) _)
            (Real.rpow_le_rpow (a.φ_pos θ).le (hφ_bounds θ).2 hα1_pos.le)
      _ = (T - t) * ((flow.v θ t) ^ flow.p / (a.φ θ) ^ (α + 1)) := by ring

/-! ### Blow-up lower bound (`\eqref{eq:lower-blowup}`) -/

/-- Blow-up rate lower bound: along any maximal finite-time flow, there exists `c > 0` such that
`sup_θ v(θ, t) ≥ c (T - t)^{-1/p}` for all `t ∈ [0, T)`. -/
theorem exists_blowup_lower_bound (hmax : flow.IsMaximalFlow) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∃ θ : ℝ, c * (T - t) ^ (-1 / flow.p) ≤ flow.v θ t := by
  obtain ⟨φ_min, _, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
  have hden_pos : 0 < 2 * α * flow.p := mul_pos (mul_pos two_pos flow.hα_pos) hp_pos
  let c : ℝ := (φ_min / (2 * α * flow.p)) ^ (1 / flow.p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hφ_min_pos hden_pos) _
  refine ⟨c, hc_pos, fun t₀ ht₀ ↦ ?_⟩
  by_contra hno; push Not at hno
  have hdt₀_pos : 0 < T - t₀ := sub_pos.mpr ht₀.2
  let M₀ : ℝ := c * (T - t₀) ^ (-1 / flow.p)
  have hM₀_pos : 0 < M₀ := mul_pos hc_pos (Real.rpow_pos_of_pos hdt₀_pos _)
  have hc_pow : c ^ flow.p = φ_min / (2 * α * flow.p) := by
    dsimp only [c]
    rw [← Real.rpow_mul (div_nonneg hφ_min_pos.le hden_pos.le),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hM₀_pow : α * flow.p * M₀ ^ flow.p * (T - t₀) = φ_min / 2 := by
    dsimp only [M₀]
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hdt₀_pos.le _),
      ← Real.rpow_mul hdt₀_pos.le, hc_pow]
    have hexp : (-1 / flow.p) * flow.p = (-1 : ℝ) := by field_simp [hp_pos.ne']
    rw [hexp, Real.rpow_neg_one]
    field_simp [flow.hα_pos.ne', hp_pos.ne', hdt₀_pos.ne']
  have hv_tail : ∀ t ∈ Ico t₀ T, ∀ θ : ℝ, flow.v θ t ≤ M₀ * (1 / 2 : ℝ) ^ (-1 / flow.p) := by
    intro t ht θ
    have hdt_le : t - t₀ ≤ T - t₀ := sub_le_sub_right ht.2.le t₀
    have hcoeff_nn : 0 ≤ α * flow.p * M₀ ^ flow.p :=
      mul_nonneg (mul_nonneg flow.hα_pos.le hp_pos.le) (Real.rpow_nonneg hM₀_pos.le _)
    have hblow : α * flow.p * M₀ ^ flow.p * (t - t₀) < φ_min := by
      calc α * flow.p * M₀ ^ flow.p * (t - t₀)
          ≤ α * flow.p * M₀ ^ flow.p * (T - t₀) :=
            mul_le_mul_of_nonneg_left hdt_le hcoeff_nn
        _ = φ_min / 2 := hM₀_pow
        _ < φ_min := half_lt_self hφ_min_pos
    have hcomp := flow.v_upper_comparison hφ_min_pos (fun x ↦ (hφ_bounds x).1) ht₀ hM₀_pos
      (fun x ↦ (hno x).le) (θ := θ) ht hblow
    have hbase_ge : (1 / 2 : ℝ) ≤ 1 - (α * flow.p * M₀ ^ flow.p / φ_min) * (t - t₀) := by
      have hterm : (α * flow.p * M₀ ^ flow.p / φ_min) * (t - t₀) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hφ_min_pos]
        calc α * flow.p * M₀ ^ flow.p * (t - t₀)
            ≤ φ_min / 2 := (mul_le_mul_of_nonneg_left hdt_le hcoeff_nn).trans hM₀_pow.le
          _ = 1 / 2 * φ_min := by ring
      linarith
    have hrpow_le : (1 - (α * flow.p * M₀ ^ flow.p / φ_min) * (t - t₀)) ^ (-1 / flow.p) ≤
        (1 / 2 : ℝ) ^ (-1 / flow.p) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hbase_ge
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_pos.le)
    exact hcomp.trans (mul_le_mul_of_nonneg_left hrpow_le hM₀_pos.le)
  have hv_init_cont : ContinuousOn (uncurry flow.v) (Icc 0 (period m) ×ˢ Icc 0 t₀) :=
    flow.v_smooth.continuousOn.mono (prod_mono (subset_univ _) (Icc_subset_Ico_right ht₀.2))
  have hR_ne : (Icc 0 (period m) ×ˢ Icc 0 t₀).Nonempty :=
    (nonempty_Icc.mpr (period_nonneg m)).prod (nonempty_Icc.mpr ht₀.1)
  obtain ⟨⟨θ₁, s₁⟩, _, hmax_init⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hR_ne hv_init_cont
  let M₁ : ℝ := max (flow.v θ₁ s₁) (M₀ * (1 / 2 : ℝ) ^ (-1 / flow.p))
  have hv_unif : ∀ t ∈ Ico 0 T, ∀ θ : ℝ, flow.v θ t ≤ M₁ := by
    intro t ht θ
    rcases le_or_gt t t₀ with hle | hgt
    · obtain ⟨y, hy, hy_eq⟩ := (flow.v_periodic t ht).exists_mem_Ico (period_pos flow.hm) θ 0
      rw [zero_add] at hy
      have hmem : (y, t) ∈ Icc 0 (period m) ×ˢ Icc 0 t₀ := ⟨Ico_subset_Icc_self hy, ⟨ht.1, hle⟩⟩
      calc flow.v θ t = flow.v y t := hy_eq
        _ ≤ flow.v θ₁ s₁ := hmax_init hmem
        _ ≤ M₁ := le_max_left _ _
    · exact (hv_tail t ⟨hgt.le, ht.2⟩ θ).trans (le_max_right _ _)
  obtain ⟨t_big, ht_big, θ_big, hbig⟩ := (flow.isMaximalFlow_iff_v.mp hmax) M₁
  linarith [hv_unif t_big ht_big θ_big]

end AnisotropicGageFlow

/-! ### Type-I rescaled variables and limit curve (`\eqref{eq:rU}`–`\eqref{eq:X-limit-rate}`) -/

/-- Type-I parabolic length scale `r(t):= (T - t)^{1 / (α + 1)}`. -/
@[expose] def typeIScale (α T t : ℝ) : ℝ := (T - t) ^ (1 / (α + 1))

theorem typeIScale_def (α T t : ℝ) : typeIScale α T t = (T - t) ^ (1 / (α + 1)) := rfl

lemma typeIScale_pos {α T t : ℝ} (ht : t < T) : 0 < typeIScale α T t :=
  Real.rpow_pos_of_pos (sub_pos.mpr ht) _

lemma typeIScale_rpow_alpha {α T t : ℝ} (hα : 0 < α) (ht : t < T) :
    (typeIScale α T t) ^ α = (T - t) ^ (1 / (1 + 1 / α)) := by
  unfold typeIScale
  rw [← Real.rpow_mul (sub_nonneg.mpr ht.le)]
  congr 1
  have hα1 : α + 1 ≠ 0 := by linarith
  field_simp [hα.ne', hα1]

namespace AnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α T : ℝ} (flow : AnisotropicGageFlow m a α T)

/-- Type-I rescaled curvature speed `U(θ, t):= r(t)^α v(θ, t)`. -/
@[expose] def typeISpeed (θ t : ℝ) : ℝ := (typeIScale α T t) ^ α * flow.v θ t

theorem typeISpeed_def (θ t : ℝ) :
    flow.typeISpeed θ t = (typeIScale α T t) ^ α * flow.v θ t := rfl

lemma typeISpeed_pos {θ t : ℝ} (ht : t ∈ Ico 0 T) : 0 < flow.typeISpeed θ t :=
  mul_pos (Real.rpow_pos_of_pos (typeIScale_pos ht.2) _) (flow.v_pos θ t ht)

lemma typeISpeed_periodic {t : ℝ} (ht : t ∈ Ico 0 T) :
    Periodic (fun θ ↦ flow.typeISpeed θ t) (period m) := fun θ ↦ by
  simp only [typeISpeed, flow.v_periodic t ht θ]

lemma typeISpeed_slice_smooth {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (fun θ ↦ flow.typeISpeed θ t) :=
  contDiff_const.mul (flow.v_slice_smooth ht)

lemma deriv_typeISpeed_eq {θ t : ℝ} :
    deriv (fun θ' ↦ flow.typeISpeed θ' t) θ =
      (typeIScale α T t) ^ α * deriv (fun θ' ↦ flow.v θ' t) θ := by
  have heq : (fun θ' ↦ flow.typeISpeed θ' t) =
      fun θ' ↦ (typeIScale α T t) ^ α * flow.v θ' t := rfl
  rw [heq, deriv_const_mul_field]

/-- Uniform `C¹` bound on the Type-I rescaled speed `U(θ, t)`. -/
theorem typeISpeed_C1_bound (hTypeI : flow.IsTypeISingularity) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ θ : ℝ,
      flow.typeISpeed θ t ≤ C ∧ |deriv (fun θ' ↦ flow.typeISpeed θ' t) θ| ≤ C := by
  obtain ⟨_, C_κ, hCκ_nn, hCκ⟩ := hTypeI
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  obtain ⟨M_dφ, hMdφ_nn, hMdφ⟩ := a.exists_deriv_φ_bound flow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
  have hα1_pos : 0 < α + 1 := by linarith [flow.hα_pos]
  let M_U : ℝ := (C_κ * φ_max ^ (α + 1)) ^ (1 / flow.p) + 1
  have hMU_pos : 0 < M_U := by positivity
  have hU_le : ∀ t ∈ Ico 0 T, ∀ θ : ℝ, flow.typeISpeed θ t ≤ M_U := by
    intro t ht θ
    have hdt_pos : 0 < T - t := sub_pos.mpr ht.2
    have hU_pos : 0 < flow.typeISpeed θ t := flow.typeISpeed_pos ht
    have hU_pow : (flow.typeISpeed θ t) ^ flow.p ≤ C_κ * φ_max ^ (α + 1) := by
      dsimp only [typeISpeed]
      rw [Real.mul_rpow (Real.rpow_nonneg (typeIScale_pos ht.2).le _) (flow.v_pos θ t ht).le,
        typeIScale_rpow_alpha flow.hα_pos ht.2, ← flow.p_def,
        ← Real.rpow_mul hdt_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hκ_eq := flow.κ_rpow_alpha_add_one (θ := θ) ht
      have hv_eq : (flow.v θ t) ^ flow.p = (flow.κ θ t) ^ (α + 1) * (a.φ θ) ^ (α + 1) :=
        (div_eq_iff (Real.rpow_pos_of_pos (a.φ_pos θ) _).ne').mp hκ_eq.symm
      rw [hv_eq, ← mul_assoc]
      exact mul_le_mul (hCκ t ht θ)
        (Real.rpow_le_rpow (a.φ_pos θ).le (hφ_bounds θ).2 hα1_pos.le)
        (Real.rpow_nonneg (a.φ_pos θ).le _) hCκ_nn
    have h1 : ((flow.typeISpeed θ t) ^ flow.p) ^ (1 / flow.p) ≤
        (C_κ * φ_max ^ (α + 1)) ^ (1 / flow.p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hU_pos.le _) hU_pow (one_div_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_mul hU_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
    dsimp only [M_U]; linarith
  have ht0_ico : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, flow.hT_pos⟩
  have hcont0 : Continuous (fun θ ↦ gradientEnergy flow θ 0) := by
    simp only [gradientEnergy_def]
    exact ((flow.v_slice_smooth ht0_ico).continuous.pow 2).add
      (((flow.v_slice_smooth ht0_ico).iterate_deriv 1).continuous.pow 2)
  obtain ⟨θ_init, _, hmax_init⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (period_nonneg m)) hcont0.continuousOn
  let C_I : ℝ := max 0 (gradientEnergy flow θ_init 0)
  have hCI_nn : 0 ≤ C_I := le_max_left _ _
  have hge_per : Periodic (fun θ ↦ gradientEnergy flow θ 0) (period m) := fun θ ↦ by
    have hv_diff : Differentiable ℝ (fun θ' ↦ flow.v θ' 0) :=
      (flow.v_slice_smooth ht0_ico).differentiable (by simp)
    have hdv_per :
        deriv (fun θ' ↦ flow.v θ' 0) (θ + period m) = deriv (fun θ' ↦ flow.v θ' 0) θ := by
      have hplus : HasDerivAt (fun x ↦ x + period m) 1 θ := by
        simpa using (hasDerivAt_id θ).add_const (period m)
      have hc : deriv ((fun θ' ↦ flow.v θ' 0) ∘ fun x ↦ x + period m) θ =
          deriv (fun θ' ↦ flow.v θ' 0) (θ + period m) := by
        simpa using ((hv_diff (θ + period m)).hasDerivAt.scomp θ hplus).deriv
      have heq : ((fun θ' ↦ flow.v θ' 0) ∘ fun x ↦ x + period m) = fun θ' ↦ flow.v θ' 0 :=
        funext (flow.v_periodic 0 ht0_ico)
      rw [← hc, heq]
    simp only [gradientEnergy_def, flow.v_periodic 0 ht0_ico θ, hdv_per]
  have hCI : ∀ θ, gradientEnergy flow θ 0 ≤ C_I := fun θ ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hge_per.exists_mem_Ico (period_pos flow.hm) θ 0
    rw [zero_add] at hy; rw [hy_eq]
    exact (hmax_init (Ico_subset_Icc_self hy)).trans (le_max_right _ _)
  let C_φ : ℝ := 1 + M_dφ ^ 2 / (4 * φ_min ^ 2)
  have hCφ_nn : 0 ≤ C_φ := by dsimp [C_φ]; positivity
  let R_T : ℝ := (typeIScale α T 0) ^ α
  have hRT_pos : 0 < R_T := Real.rpow_pos_of_pos (typeIScale_pos flow.hT_pos) _
  let C_grad : ℝ := Real.sqrt (C_φ * M_U ^ 2 + R_T ^ 2 * C_I) + 1
  refine ⟨max M_U C_grad, lt_of_lt_of_le hMU_pos (le_max_left _ _), fun t ht θ ↦ ?_⟩
  refine ⟨(hU_le t ht θ).trans (le_max_left _ _), ?_⟩
  have hr_pos : 0 < (typeIScale α T t) ^ α := Real.rpow_pos_of_pos (typeIScale_pos ht.2) _
  let M_v : ℝ := M_U / (typeIScale α T t) ^ α
  have hv_le : ∀ θ', ∀ s ∈ Icc 0 t, flow.v θ' s ≤ M_v := by
    intro θ' s hs
    have hs_ico : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hrs_pos : 0 < (typeIScale α T s) ^ α := Real.rpow_pos_of_pos (typeIScale_pos hs_ico.2) _
    have hr_mono : (typeIScale α T t) ^ α ≤ (typeIScale α T s) ^ α :=
      Real.rpow_le_rpow (typeIScale_pos ht.2).le
        (Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (sub_le_sub_left hs.2 T)
          (one_div_nonneg.mpr hα1_pos.le))
        flow.hα_pos.le
    calc flow.v θ' s = flow.typeISpeed θ' s / (typeIScale α T s) ^ α := by
          dsimp [typeISpeed]; rw [mul_div_cancel_left₀ _ hrs_pos.ne']
      _ ≤ M_U / (typeIScale α T s) ^ α :=
          div_le_div_of_nonneg_right (hU_le s hs_ico θ') hrs_pos.le
      _ ≤ M_U / (typeIScale α T t) ^ α :=
          div_le_div_of_nonneg_left hMU_pos.le hr_pos hr_mono
  have hgrad := flow.gradient_estimate hφ_min_pos (fun x ↦ (hφ_bounds x).1)
    hMdφ_nn hMdφ ht (div_nonneg hMU_pos.le hr_pos.le) hv_le hCI_nn hCI θ t ⟨ht.1, le_rfl⟩
  have hdv_sq : (deriv (fun θ' ↦ flow.v θ' t) θ) ^ 2 ≤ C_φ * M_v ^ 2 + C_I := by
    have h1 : (deriv (fun θ' ↦ flow.v θ' t) θ) ^ 2 ≤ gradientEnergy flow θ t := by
      simp only [gradientEnergy_def]; linarith [sq_nonneg (flow.v θ t)]
    have h2 : max (C_φ * M_v ^ 2) C_I ≤ C_φ * M_v ^ 2 + C_I := by
      have : 0 ≤ C_φ * M_v ^ 2 := by positivity
      exact max_le (by linarith) (by linarith)
    exact h1.trans (hgrad.trans h2)
  have hr_le_RT : (typeIScale α T t) ^ α ≤ R_T :=
    Real.rpow_le_rpow (typeIScale_pos ht.2).le
      (Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (by linarith [ht.1, flow.hT_pos])
        (one_div_nonneg.mpr hα1_pos.le))
      flow.hα_pos.le
  have hdU_sq : (deriv (fun θ' ↦ flow.typeISpeed θ' t) θ) ^ 2 ≤
      C_φ * M_U ^ 2 + R_T ^ 2 * C_I := by
    rw [flow.deriv_typeISpeed_eq, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hdv_sq (sq_nonneg ((typeIScale α T t) ^ α))
    have hcancel : ((typeIScale α T t) ^ α) ^ 2 * (C_φ * M_v ^ 2 + C_I) =
        C_φ * M_U ^ 2 + ((typeIScale α T t) ^ α) ^ 2 * C_I := by
      dsimp only [M_v]; field_simp [hr_pos.ne']
    rw [hcancel] at hmul
    have hr_sq : ((typeIScale α T t) ^ α) ^ 2 ≤ R_T ^ 2 :=
      pow_le_pow_left₀ hr_pos.le hr_le_RT 2
    nlinarith [mul_le_mul_of_nonneg_right hr_sq hCI_nn]
  have habs_le : |deriv (fun θ' ↦ flow.typeISpeed θ' t) θ| ≤ C_grad := by
    have hsq_le : |deriv (fun θ' ↦ flow.typeISpeed θ' t) θ| ^ 2 ≤ C_grad ^ 2 := by
      rw [sq_abs]
      dsimp only [C_grad]
      have hnonneg : 0 ≤ C_φ * M_U ^ 2 + R_T ^ 2 * C_I := by positivity
      calc (deriv (fun θ' ↦ flow.typeISpeed θ' t) θ) ^ 2
          ≤ C_φ * M_U ^ 2 + R_T ^ 2 * C_I := hdU_sq
        _ = (Real.sqrt (C_φ * M_U ^ 2 + R_T ^ 2 * C_I)) ^ 2 :=
            (Real.sq_sqrt hnonneg).symm
        _ ≤ (Real.sqrt (C_φ * M_U ^ 2 + R_T ^ 2 * C_I) + 1) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    nlinarith [abs_nonneg (deriv (fun θ' ↦ flow.typeISpeed θ' t) θ),
      show 0 ≤ C_grad by dsimp [C_grad]; positivity]
  exact habs_le.trans (le_max_right _ _)

/-- Positive spatial maximum of `U(·, t)`. -/
theorem typeISpeed_positive_max (hTypeI : flow.IsTypeISingularity) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t ∈ Ico 0 T, ∃ θ : ℝ, c₀ ≤ flow.typeISpeed θ t := by
  obtain ⟨c, hc_pos, hblow⟩ := flow.exists_blowup_lower_bound hTypeI.1
  refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := hblow t ht
  refine ⟨θ, ?_⟩
  have hdt_pos : 0 < T - t := sub_pos.mpr ht.2
  have hr_pos : 0 < (typeIScale α T t) ^ α := Real.rpow_pos_of_pos (typeIScale_pos ht.2) _
  have hexp0 : 1 / flow.p + -1 / flow.p = 0 := by ring
  dsimp only [typeISpeed]
  calc c = (T - t) ^ (1 / flow.p) * (c * (T - t) ^ (-1 / flow.p)) := by
        rw [mul_left_comm, ← Real.rpow_add hdt_pos, hexp0, Real.rpow_zero, mul_one]
    _ = (typeIScale α T t) ^ α * (c * (T - t) ^ (-1 / flow.p)) := by
        rw [typeIScale_rpow_alpha flow.hα_pos ht.2, ← flow.p_def]
    _ ≤ (typeIScale α T t) ^ α * flow.v θ t :=
        mul_le_mul_of_nonneg_left hθ hr_pos.le

/-- Uniform time-derivative bound `‖∂_t X(θ, t)‖ ≤ C (T - t)^{-α / (α + 1)}`. -/
theorem norm_deriv_X_le_of_typeI (hTypeI : flow.IsTypeISingularity)
    (hL : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, ∀ t ∈ Ioo 0 T,
      ‖deriv (flow.X θ) t‖ ≤ C * (T - t) ^ (-α / (α + 1)) := by
  obtain ⟨C_U, hCU_pos, hCU⟩ := flow.typeISpeed_C1_bound hTypeI
  obtain ⟨l₀, hl₀_pos, hl₀⟩ := hL
  have hα1_pos : 0 < α + 1 := by linarith [flow.hα_pos]
  let Λ : ℝ := (a.totalAnisotropicCurvature / l₀) ^ α
  have hΛ_nn : 0 ≤ Λ := Real.rpow_nonneg
    (div_nonneg (a.totalAnisotropicCurvature_pos flow.hm).le hl₀_pos.le) _
  let C : ℝ := 2 * C_U + Λ * T ^ (α / (α + 1))
  have hC_pos : 0 < C := by
    have : 0 ≤ Λ * T ^ (α / (α + 1)) := mul_nonneg hΛ_nn (Real.rpow_nonneg flow.hT_pos.le _)
    linarith
  refine ⟨C, hC_pos, fun θ t ht ↦ ?_⟩
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hdt_pos : 0 < T - t := sub_pos.mpr ht.2
  have hr_pos : 0 < (typeIScale α T t) ^ α := Real.rpow_pos_of_pos (typeIScale_pos ht.2) _
  have hr_inv : ((typeIScale α T t) ^ α)⁻¹ = (T - t) ^ (-α / (α + 1)) := by
    unfold typeIScale
    rw [← Real.rpow_mul hdt_pos.le, ← Real.rpow_neg hdt_pos.le]
    congr 1; ring
  have hv_le : flow.v θ t ≤ C_U * (T - t) ^ (-α / (α + 1)) := by
    calc flow.v θ t = ((typeIScale α T t) ^ α)⁻¹ * flow.typeISpeed θ t := by
          dsimp [typeISpeed]; rw [inv_mul_cancel_left₀ hr_pos.ne']
      _ ≤ (T - t) ^ (-α / (α + 1)) * C_U := by
          rw [hr_inv]; exact mul_le_mul_of_nonneg_left (hCU t ht_ico θ).1
            (Real.rpow_nonneg hdt_pos.le _)
      _ = C_U * (T - t) ^ (-α / (α + 1)) := mul_comm _ _
  have hdv_le : |deriv (fun θ' ↦ flow.v θ' t) θ| ≤ C_U * (T - t) ^ (-α / (α + 1)) := by
    have heq : deriv (fun θ' ↦ flow.typeISpeed θ' t) θ =
        (typeIScale α T t) ^ α * deriv (fun θ' ↦ flow.v θ' t) θ := flow.deriv_typeISpeed_eq
    have habs : |deriv (fun θ' ↦ flow.v θ' t) θ| =
        ((typeIScale α T t) ^ α)⁻¹ * |deriv (fun θ' ↦ flow.typeISpeed θ' t) θ| := by
      rw [heq, abs_mul, abs_of_pos hr_pos, inv_mul_cancel_left₀ hr_pos.ne']
    rw [habs, hr_inv]
    calc (T - t) ^ (-α / (α + 1)) * |deriv (fun θ' ↦ flow.typeISpeed θ' t) θ|
        ≤ (T - t) ^ (-α / (α + 1)) * C_U :=
          mul_le_mul_of_nonneg_left (hCU t ht_ico θ).2 (Real.rpow_nonneg hdt_pos.le _)
      _ = C_U * (T - t) ^ (-α / (α + 1)) := mul_comm _ _
  have hlam_le : flow.lam t ≤ Λ * T ^ (α / (α + 1)) * (T - t) ^ (-α / (α + 1)) := by
    have hlam1 : flow.lam t ≤ Λ := (flow.lam_le_rpow_div ht_ico).trans
      (Real.rpow_le_rpow (div_nonneg (a.totalAnisotropicCurvature_pos flow.hm).le
        (flow.L_pos ht_ico).le)
        (div_le_div_of_nonneg_left (a.totalAnisotropicCurvature_pos flow.hm).le hl₀_pos
          (hl₀ t ht_ico))
        flow.hα_pos.le)
    have hdt_pow : (T - t) ^ (α / (α + 1)) ≤ T ^ (α / (α + 1)) :=
      Real.rpow_le_rpow hdt_pos.le (by linarith [ht.1]) (div_nonneg flow.hα_pos.le hα1_pos.le)
    have hsplit : (1 : ℝ) = (T - t) ^ (α / (α + 1)) * (T - t) ^ (-α / (α + 1)) := by
      have hexp0 : α / (α + 1) + -α / (α + 1) = 0 := by ring
      rw [← Real.rpow_add hdt_pos, hexp0, Real.rpow_zero]
    calc flow.lam t ≤ Λ * 1 := by linarith
      _ = Λ * ((T - t) ^ (α / (α + 1)) * (T - t) ^ (-α / (α + 1))) := by rw [← hsplit]
      _ ≤ Λ * (T ^ (α / (α + 1)) * (T - t) ^ (-α / (α + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdt_pow (Real.rpow_nonneg hdt_pos.le _)) hΛ_nn
      _ = Λ * T ^ (α / (α + 1)) * (T - t) ^ (-α / (α + 1)) := by ring
  rw [flow.X_evol θ t ht]
  have hnorm_sub := norm_sub_le
    ((flow.v θ t - nonlocalTerm m a α (fun θ' ↦ flow.v θ' t)) • innerNormal θ)
    (deriv (fun θ' ↦ flow.v θ' t) θ • unitTangent θ)
  rw [norm_smul, norm_smul, norm_innerNormal, norm_unitTangent, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs] at hnorm_sub
  have habs_vlam : |flow.v θ t - nonlocalTerm m a α (fun θ' ↦ flow.v θ' t)| ≤
      flow.v θ t + flow.lam t := by
    change |flow.v θ t - flow.lam t| ≤ flow.v θ t + flow.lam t
    rw [abs_le]
    refine ⟨by linarith [flow.v_pos θ t ht_ico, flow.lam_pos ht_ico],
      by linarith [flow.lam_pos ht_ico]⟩
  calc ‖(flow.v θ t - nonlocalTerm m a α (fun θ' ↦ flow.v θ' t)) • innerNormal θ -
          deriv (fun θ' ↦ flow.v θ' t) θ • unitTangent θ‖
      ≤ flow.v θ t + flow.lam t + |deriv (fun θ' ↦ flow.v θ' t) θ| := by linarith
    _ ≤ C_U * (T - t) ^ (-α / (α + 1)) +
          Λ * T ^ (α / (α + 1)) * (T - t) ^ (-α / (α + 1)) +
          C_U * (T - t) ^ (-α / (α + 1)) := by linarith
    _ = C * (T - t) ^ (-α / (α + 1)) := by dsimp [C]; ring

/-- Existence of the continuous `2mπ`-periodic limiting curve `X_T` with convergence rate `‖X(θ, t)
- X_T(θ)‖ ≤ C r(t)`. -/
theorem exists_typeI_limit_curve (hTypeI : flow.IsTypeISingularity)
    (hL : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t) :
    ∃ X_T : ℝ → EuclideanSpace ℝ (Fin 2),
      Continuous X_T ∧ Periodic X_T (period m) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ θ : ℝ,
          ‖flow.X θ t - X_T θ‖ ≤ C * typeIScale α T t := by
  obtain ⟨C_Xt, hCXt_pos, hCXt⟩ := flow.norm_deriv_X_le_of_typeI hTypeI hL
  have hα1_pos : 0 < α + 1 := by linarith [flow.hα_pos]
  let C : ℝ := C_Xt * (α + 1)
  have hC_pos : 0 < C := mul_pos hCXt_pos hα1_pos
  let B : ℝ → ℝ := fun s ↦ -C * typeIScale α T s
  have hB_deriv : ∀ s < T, HasDerivAt B (C_Xt * (T - s) ^ (-α / (α + 1))) s := by
    intro s hs
    have hdt_pos : 0 < T - s := sub_pos.mpr hs
    have hsub_d : HasDerivAt (fun r ↦ T - r) (-1) s := by
      convert (hasDerivAt_const s T).sub (hasDerivAt_id s) using 1
      · ext x; rfl
      · norm_num
    have hr_d := ((Real.hasDerivAt_rpow_const (p := 1 / (α + 1)) (Or.inl hdt_pos.ne')).comp
      s hsub_d).const_mul (-C)
    refine hr_d.congr_deriv ?_
    have hexp : 1 / (α + 1) - 1 = -α / (α + 1) := by field_simp [hα1_pos.ne']; ring
    dsimp only [C]
    rw [hexp]
    field_simp [hα1_pos.ne']
  have hB_cont : ContinuousOn B (Iic T) := by
    have hsub_c : ContinuousOn (fun s ↦ T - s) (Iic T) :=
      (continuous_const.sub continuous_id).continuousOn
    exact continuousOn_const.mul (hsub_c.rpow_const fun s hs ↦
      Or.inr (div_nonneg zero_le_one hα1_pos.le))
  have hX_diff : ∀ θ : ℝ, ∀ t₁ ∈ Ico 0 T, ∀ t₂ ∈ Ico 0 T, t₁ ≤ t₂ →
      ‖flow.X θ t₂ - flow.X θ t₁‖ ≤ C * (typeIScale α T t₁ - typeIScale α T t₂) := by
    intro θ t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hX_cont : ContinuousOn (flow.X θ) (Icc t₁ t₂) := by
        have hmap : ContinuousOn (fun s : ℝ ↦ (θ, s)) (Icc t₁ t₂) :=
          (continuous_const.prodMk continuous_id).continuousOn
        exact flow.X_smooth.continuousOn.comp hmap fun s hs ↦
          ⟨mem_univ θ, Icc_subset_Ico ht₁.1 ht₂.2 hs⟩
      have hsub_step : ∀ δ : ℝ, 0 < δ → δ < t₂ - t₁ →
          ‖flow.X θ t₂ - flow.X θ (t₁ + δ)‖ ≤
            C * (typeIScale α T (t₁ + δ) - typeIScale α T t₂) := by
        intro δ hδ_pos hδ_lt
        let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ flow.X θ s - flow.X θ (t₁ + δ)
        let G : ℝ → ℝ := fun s ↦ B s - B (t₁ + δ)
        have hf_cont : ContinuousOn f (Icc (t₁ + δ) t₂) :=
          (hX_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).sub continuousOn_const
        have hG_cont : ContinuousOn G (Icc (t₁ + δ) t₂) :=
          (hB_cont.mono fun _ (hs : _ ∈ Icc (t₁ + δ) t₂) ↦ hs.2.trans ht₂.2.le).sub
            continuousOn_const
        have hf_deriv : ∀ s ∈ Ico (t₁ + δ) t₂,
            HasDerivWithinAt f (deriv (flow.X θ) s) (Ici s) s := by
          intro s hs
          have hs_ioo : s ∈ Ioo 0 T := ⟨by linarith [ht₁.1, hs.1], lt_trans hs.2 ht₂.2⟩
          have hmap : ContDiffAt ℝ ∞ (fun r : ℝ ↦ (θ, r)) s :=
            contDiffAt_const.prodMk contDiffAt_id
          have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
          have hX_at := ((flow.X_smooth.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)).contDiffAt
            (hopen.mem_nhds ⟨mem_univ θ, hs_ioo⟩)).comp s hmap
          exact ((hX_at.differentiableAt (by simp)).hasDerivAt.sub_const _).hasDerivWithinAt
        have hG_deriv : ∀ s ∈ Ico (t₁ + δ) t₂,
            HasDerivWithinAt G (C_Xt * (T - s) ^ (-α / (α + 1))) (Ici s) s := by
          intro s hs
          exact ((hB_deriv s (lt_trans hs.2 ht₂.2)).sub_const _).hasDerivWithinAt
        have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
          hf_cont hf_deriv (by simp [f, G]) hG_cont hG_deriv
          (fun s hs ↦ hCXt θ s ⟨by linarith [ht₁.1, hs.1], lt_trans hs.2 ht₂.2⟩)
          ⟨by linarith, le_rfl⟩
        dsimp only [f, G, B] at hfence
        linarith
      have hlim_lhs : Tendsto (fun n : ℕ ↦ ‖flow.X θ t₂ - flow.X θ (t₁ + (t₂ - t₁) / (n + 2))‖)
          atTop (𝓝 ‖flow.X θ t₂ - flow.X θ t₁‖) := by
        have hseq : Tendsto (fun n : ℕ ↦ t₁ + (t₂ - t₁) / (n + 2 : ℝ)) atTop (𝓝 t₁) := by
          have h0 : Tendsto (fun n : ℕ ↦ (t₂ - t₁) / (n + 2 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        have hmem : ∀ n : ℕ, t₁ + (t₂ - t₁) / (n + 2 : ℝ) ∈ Icc t₁ t₂ := fun n ↦ by
          have hn_pos : (0 : ℝ) < n + 2 := by positivity
          have hn_ge2 : (2 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          refine ⟨by linarith [div_nonneg (sub_nonneg.mpr hlt.le) hn_pos.le], ?_⟩
          have hdiv_le : (t₂ - t₁) / (n + 2 : ℝ) ≤ t₂ - t₁ :=
            div_le_self (sub_nonneg.mpr hlt.le) (by linarith)
          linarith
        have hcont_norm : ContinuousWithinAt (fun s ↦ ‖flow.X θ t₂ - flow.X θ s‖) (Icc t₁ t₂) t₁ :=
          (continuous_const.continuousWithinAt.sub (hX_cont t₁ (left_mem_Icc.mpr hlt.le))).norm
        exact hcont_norm.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hseq (Eventually.of_forall hmem))
      have hlim_rhs : Tendsto
          (fun n : ℕ ↦ C * (typeIScale α T (t₁ + (t₂ - t₁) / (n + 2)) - typeIScale α T t₂))
          atTop (𝓝 (C * (typeIScale α T t₁ - typeIScale α T t₂))) := by
        have hseq : Tendsto (fun n : ℕ ↦ t₁ + (t₂ - t₁) / (n + 2 : ℝ)) atTop (𝓝 t₁) := by
          have h0 : Tendsto (fun n : ℕ ↦ (t₂ - t₁) / (n + 2 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        have hr_cont : ContinuousAt (typeIScale α T) t₁ :=
          ((continuous_const.sub continuous_id).continuousAt.rpow_const
            (Or.inl (sub_pos.mpr ht₁.2).ne'))
        exact (tendsto_const_nhds.mul ((hr_cont.tendsto.comp hseq).sub tendsto_const_nhds))
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
      have hn_pos : (0 : ℝ) < n + 2 := by positivity
      have hn_gt1 : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact hsub_step ((t₂ - t₁) / (n + 2)) (div_pos (sub_pos.mpr hlt) hn_pos)
        (div_lt_self (sub_pos.mpr hlt) hn_gt1)
  let seq : ℕ → ℝ := fun n ↦ T * (1 - 1 / (n + 2 : ℝ))
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ico 0 T := fun n ↦ by
    have hn_pos : (0 : ℝ) < n + 2 := by positivity
    have hn_gt1 : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < 1 / (n + 2 : ℝ) := one_div_pos.mpr hn_pos
    have hdiv_lt1 : 1 / (n + 2 : ℝ) < 1 := (div_lt_one hn_pos).mpr hn_gt1
    refine ⟨mul_nonneg flow.hT_pos.le (by linarith), ?_⟩
    nlinarith [flow.hT_pos]
  have hseq_mono : Monotone seq := fun i j hij ↦ by
    have hi_pos : (0 : ℝ) < i + 2 := by positivity
    have hj_pos : (0 : ℝ) < j + 2 := by positivity
    have hij' : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    have hdiv : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le hi_pos hij'
    dsimp only [seq]
    exact mul_le_mul_of_nonneg_left (by linarith) flow.hT_pos.le
  have hseq_tendsto : Tendsto seq atTop (𝓝 T) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ T * (1 - 1 / (n + 2 : ℝ))) atTop (𝓝 (T * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simpa [seq] using h1
  have hr_seq_tendsto : Tendsto (fun n : ℕ ↦ typeIScale α T (seq n)) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun n : ℕ ↦ T - seq n) atTop (𝓝 0) := by
      convert tendsto_const_nhds.sub hseq_tendsto using 1
      simp
    have h0_rpow : (0 : ℝ) ^ (1 / (α + 1)) = 0 :=
      Real.zero_rpow (one_div_pos.mpr hα1_pos).ne'
    rw [← h0_rpow]
    exact (Real.continuous_rpow_const (one_div_nonneg.mpr hα1_pos.le)).tendsto 0 |>.comp hsub0
  have hCauchy : ∀ θ : ℝ, CauchySeq (fun n : ℕ ↦ flow.X θ (seq n)) := by
    intro θ
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.mp ((tendsto_const_nhds (x := C)).mul hr_seq_tendsto) ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rcases le_total i j with hij | hji
    · rw [dist_comm, dist_eq_norm]
      have h1 := hX_diff θ (seq i) (hseq_mem i) (seq j) (hseq_mem j) (hseq_mono hij)
      have h2 : C * (typeIScale α T (seq i) - typeIScale α T (seq j)) ≤
          C * typeIScale α T (seq i) := by
        nlinarith [(typeIScale_pos (α := α) (hseq_mem j).2).le]
      have h3 := hN i hi
      rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg
        (mul_nonneg hC_pos.le (typeIScale_pos (hseq_mem i).2).le)] at h3
      linarith
    · rw [dist_eq_norm]
      have h1 := hX_diff θ (seq j) (hseq_mem j) (seq i) (hseq_mem i) (hseq_mono hji)
      have h2 : C * (typeIScale α T (seq j) - typeIScale α T (seq i)) ≤
          C * typeIScale α T (seq j) := by
        nlinarith [(typeIScale_pos (α := α) (hseq_mem i).2).le]
      have h3 := hN j hj
      rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg
        (mul_nonneg hC_pos.le (typeIScale_pos (hseq_mem j).2).le)] at h3
      linarith
  let X_T : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ limUnder atTop (fun n : ℕ ↦ flow.X θ (seq n))
  have hXT_lim : ∀ θ : ℝ, Tendsto (fun n : ℕ ↦ flow.X θ (seq n)) atTop (𝓝 (X_T θ)) := fun θ ↦
    (hCauchy θ).tendsto_limUnder
  have hrate : ∀ t ∈ Ico 0 T, ∀ θ : ℝ, ‖flow.X θ t - X_T θ‖ ≤ C * typeIScale α T t := by
    intro t ht θ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_order.mp hseq_tendsto |>.1 t ht.2)
    have hlim : Tendsto (fun n : ℕ ↦ ‖flow.X θ t - flow.X θ (seq n)‖) atTop
        (𝓝 ‖flow.X θ t - X_T θ‖) :=
      (tendsto_const_nhds.sub (hXT_lim θ)).norm
    refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hX_diff θ t ht (seq n) (hseq_mem n) (hN n hn).le
    rw [norm_sub_rev] at h1
    nlinarith [(typeIScale_pos (α := α) (hseq_mem n).2).le]
  have hXT_unif : TendstoUniformly (fun n : ℕ ↦ fun θ ↦ flow.X θ (seq n)) X_T atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.mp ((tendsto_const_nhds (x := C)).mul hr_seq_tendsto) ε hε
    filter_upwards [eventually_ge_atTop N] with n hn θ
    rw [dist_comm, dist_eq_norm]
    have h3 := hN n hn
    rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg
      (mul_nonneg hC_pos.le (typeIScale_pos (hseq_mem n).2).le)] at h3
    exact lt_of_le_of_lt (hrate (seq n) (hseq_mem n) θ) h3
  have hXT_cont : Continuous X_T :=
    hXT_unif.continuous
      (Eventually.of_forall fun n ↦ (flow.X_slice_smooth (hseq_mem n)).continuous).frequently
  have hXT_per : Periodic X_T (period m) := fun θ ↦ by
    apply tendsto_nhds_unique (hXT_lim (θ + period m))
    have heq : (fun n : ℕ ↦ flow.X (θ + period m) (seq n)) = fun n : ℕ ↦ flow.X θ (seq n) :=
      funext fun n ↦ flow.X_periodic (seq n) (hseq_mem n) θ
    rw [heq]; exact hXT_lim θ
  exact ⟨X_T, hXT_cont, hXT_per, C, hC_pos, hrate⟩

/-! ### Positive lower bound for Type-I rescaled speed (`\label{lem:U-lower}`) and Type-II
blow-up theorem (`\label{thm:typeII}`) -/

/-- Derivative identity for the rescaled deviation `Y(θ) = (X(θ, s) - x_*) / r(s)`: `(d/dθ) ⟨Y(θ),
T(θ)⟩ = φ(θ) / U(θ, s)^{1/α} + ⟨Y(θ), N(θ)⟩`. -/
theorem hasDerivAt_inner_typeI_deviation {s : ℝ} (hs : s ∈ Ico 0 T)
    (x_star : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    HasDerivAt
      (fun θ' ↦ inner ℝ ((typeIScale α T s)⁻¹ • (flow.X θ' s - x_star)) (unitTangent θ'))
      (a.φ θ / (flow.typeISpeed θ s) ^ (1 / α) +
        inner ℝ ((typeIScale α T s)⁻¹ • (flow.X θ s - x_star)) (innerNormal θ)) θ := by
  have hr_pos : 0 < typeIScale α T s := typeIScale_pos hs.2
  have hv_pos : 0 < flow.v θ s := flow.v_pos θ s hs
  have hX_d : HasDerivAt (fun θ' ↦ flow.X θ' s)
      ((a.φ θ / (flow.v θ s) ^ (1 / α)) • unitTangent θ) θ := by
    have hd := ((flow.X_slice_smooth hs).differentiable (by simp) θ).hasDerivAt
    rwa [flow.X_tangent θ s hs] at hd
  have hY_d : HasDerivAt (fun θ' ↦ (typeIScale α T s)⁻¹ • (flow.X θ' s - x_star))
      ((typeIScale α T s)⁻¹ • ((a.φ θ / (flow.v θ s) ^ (1 / α)) • unitTangent θ)) θ :=
    (hX_d.sub_const x_star).const_smul (typeIScale α T s)⁻¹
  have hinner := hY_d.inner (𝕜 := ℝ) (hasDerivAt_unitTangent θ)
  convert hinner using 1
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_unitTangent_self, mul_one, add_comm ((typeIScale α T s)⁻¹ * _)]
  congr 1
  dsimp only [typeISpeed]
  rw [Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) hv_pos.le,
    ← Real.rpow_mul hr_pos.le, mul_one_div_cancel flow.hα_pos.ne', Real.rpow_one]
  field_simp [hr_pos.ne', (Real.rpow_pos_of_pos hv_pos _).ne']

private lemma exists_uniform_subseq_on_Icc (hm : 0 < m) {C_U : ℝ} (hCU_pos : 0 < C_U)
    {u : ℕ → ℝ → ℝ} (hu_cont : ∀ j, Continuous (u j))
    (hu_per : ∀ j, Periodic (u j) (period m))
    (hu_nonneg : ∀ j θ, 0 ≤ u j θ) (hu_le : ∀ j θ, u j θ ≤ C_U)
    (hu_lip : ∀ j θ₁ θ₂, |u j θ₁ - u j θ₂| ≤ C_U * |θ₁ - θ₂|) :
    ∃ (φ : ℕ → ℕ) (U_inf : ℝ → ℝ),
      StrictMono φ ∧ Continuous U_inf ∧ Periodic U_inf (period m) ∧
        (∀ θ, 0 ≤ U_inf θ) ∧
        (∀ θ₁ θ₂, |U_inf θ₁ - U_inf θ₂| ≤ C_U * |θ₁ - θ₂|) ∧
        TendstoUniformly (fun j ↦ u (φ j)) U_inf atTop := by
  let K := Icc (0 : ℝ) (period m)
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : ℕ → (K →ᵇ ℝ) := fun j ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ u j (x : ℝ), (hu_cont j).comp continuous_subtype_val⟩
  have h_in_s : ∀ g : K →ᵇ ℝ, ∀ x : K, g ∈ range f → g x ∈ Icc (0 : ℝ) C_U := by
    rintro _ x ⟨j, rfl⟩
    exact ⟨hu_nonneg j (x : ℝ), hu_le j (x : ℝ)⟩
  have h_equi : Equicontinuous ((↑) : range f → K → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / C_U, div_pos hε hCU_pos, fun y hy ⟨_, j, rfl⟩ ↦ ?_⟩
    rw [Real.dist_eq]
    have hdist : |(y : ℝ) - (x : ℝ)| < ε / C_U := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hy
    calc |u j (x : ℝ) - u j (y : ℝ)| ≤ C_U * |(x : ℝ) - (y : ℝ)| := hu_lip j (x : ℝ) (y : ℝ)
      _ = C_U * |(y : ℝ) - (x : ℝ)| := by rw [abs_sub_comm]
      _ < C_U * (ε / C_U) := mul_lt_mul_of_pos_left hdist hCU_pos
      _ = ε := mul_div_cancel₀ _ hCU_pos.ne'
  have h_comp : IsCompact (closure (range f)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (0 : ℝ) C_U) isCompact_Icc (range f) h_in_s h_equi
  obtain ⟨g_inf, _, φ, hφ_mono, hφ_lim⟩ :=
    h_comp.tendsto_subseq (fun j ↦ subset_closure (mem_range_self j))
  have hP_pos : 0 < period m := period_pos hm
  have h_shift : ∀ θ : ℝ, θ - (⌊θ / period m⌋ : ℝ) * period m ∈ K := fun θ ↦ by
    have hfl_le : (⌊θ / period m⌋ : ℝ) ≤ θ / period m := Int.floor_le _
    have hlt_fl : θ / period m < (⌊θ / period m⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨?_, ?_⟩
    · have : (⌊θ / period m⌋ : ℝ) * period m ≤ θ := (le_div_iff₀ hP_pos).mp hfl_le
      linarith
    · have : θ < ((⌊θ / period m⌋ : ℝ) + 1) * period m := (div_lt_iff₀ hP_pos).mp hlt_fl
      linarith
  let U_inf : ℝ → ℝ := fun θ ↦ g_inf ⟨θ - (⌊θ / period m⌋ : ℝ) * period m, h_shift θ⟩
  have h_unif : TendstoUniformly (fun j ↦ u (φ j)) U_inf atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    filter_upwards [eventually_ge_atTop N] with j hj θ
    let y : K := ⟨θ - (⌊θ / period m⌋ : ℝ) * period m, h_shift θ⟩
    have hu_eq : u (φ j) θ = f (φ j) y :=
      ((hu_per (φ j)).sub_int_mul_eq ⌊θ / period m⌋).symm
    rw [dist_comm, hu_eq]
    exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist y) (hN j hj)
  have hU_cont : Continuous U_inf :=
    h_unif.continuous
      (Eventually.of_forall (p := fun j ↦ Continuous (u (φ j))) fun j ↦ hu_cont (φ j)).frequently
  have hU_per : Periodic U_inf (period m) := fun θ ↦ by
    apply tendsto_nhds_unique (h_unif.tendsto_at (θ + period m))
    have heq : (fun j ↦ u (φ j) (θ + period m)) = fun j ↦ u (φ j) θ :=
      funext fun j ↦ hu_per (φ j) θ
    rw [heq]
    exact h_unif.tendsto_at θ
  have hU_nonneg : ∀ θ, 0 ≤ U_inf θ := fun θ ↦
    ge_of_tendsto' (h_unif.tendsto_at θ) fun j ↦ hu_nonneg (φ j) θ
  have hU_lip : ∀ θ₁ θ₂, |U_inf θ₁ - U_inf θ₂| ≤ C_U * |θ₁ - θ₂| := fun θ₁ θ₂ ↦ by
    have hlim1 := h_unif.tendsto_at θ₁
    have hlim2 := h_unif.tendsto_at θ₂
    exact le_of_tendsto' (hlim1.sub hlim2).abs fun j ↦ hu_lip (φ j) θ₁ θ₂
  exact ⟨φ, U_inf, hφ_mono, hU_cont, hU_per, hU_nonneg, hU_lip, h_unif⟩

private lemma exists_pos_interval_of_nonvanishing_and_zero {U_inf : ℝ → ℝ} {P θ₀ θ_plus : ℝ}
    (hU_cont : Continuous U_inf) (hU_per : Periodic U_inf P) (hP_pos : 0 < P)
    (hU_nonneg : ∀ θ, 0 ≤ U_inf θ) (hU_θ₀ : U_inf θ₀ = 0) (hU_plus : 0 < U_inf θ_plus) :
    ∃ a_end b_end : ℝ,
      a_end < θ_plus ∧ θ_plus < b_end ∧ U_inf a_end = 0 ∧ U_inf b_end = 0 ∧
        b_end - a_end ≤ P ∧ ∀ θ ∈ Ioo a_end b_end, 0 < U_inf θ := by
  let k : ℤ := ⌊(θ_plus - θ₀) / P⌋
  let L₀ : ℝ := θ₀ + (k : ℝ) * P
  let R₀ : ℝ := θ₀ + ((k : ℝ) + 1) * P
  have hL₀_zero : U_inf L₀ = 0 := by
    dsimp only [L₀]; rw [hU_per.int_mul k θ₀, hU_θ₀]
  have hR₀_zero : U_inf R₀ = 0 := by
    have heq : R₀ = L₀ + P := by dsimp only [R₀, L₀]; ring
    rw [heq, hU_per L₀, hL₀_zero]
  have hL₀_lt : L₀ < θ_plus := by
    have h1 : (k : ℝ) * P ≤ θ_plus - θ₀ := (le_div_iff₀ hP_pos).mp (Int.floor_le _)
    have hle : L₀ ≤ θ_plus := by dsimp only [L₀]; linarith
    exact lt_of_le_of_ne hle fun h ↦ by rw [h] at hL₀_zero; linarith
  have hR₀_gt : θ_plus < R₀ := by
    have h1 : θ_plus - θ₀ < ((k : ℝ) + 1) * P := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one _)
    dsimp only [R₀]; linarith
  let S_L : Set ℝ := {x ∈ Icc L₀ θ_plus | U_inf x = 0}
  let S_R : Set ℝ := {x ∈ Icc θ_plus R₀ | U_inf x = 0}
  have hSL_ne : S_L.Nonempty := ⟨L₀, ⟨le_rfl, hL₀_lt.le⟩, hL₀_zero⟩
  have hSR_ne : S_R.Nonempty := ⟨R₀, ⟨hR₀_gt.le, le_rfl⟩, hR₀_zero⟩
  have hSL_closed : IsClosed S_L := isClosed_Icc.inter (isClosed_singleton.preimage hU_cont)
  have hSR_closed : IsClosed S_R := isClosed_Icc.inter (isClosed_singleton.preimage hU_cont)
  let a_end : ℝ := sSup S_L
  let b_end : ℝ := sInf S_R
  have ha_mem : a_end ∈ S_L :=
    hSL_closed.csSup_mem hSL_ne ⟨θ_plus, fun _ (hx : _ ∈ S_L) ↦ hx.1.2⟩
  have hb_mem : b_end ∈ S_R :=
    hSR_closed.csInf_mem hSR_ne ⟨θ_plus, fun _ (hx : _ ∈ S_R) ↦ hx.1.1⟩
  have ha_lt_plus : a_end < θ_plus :=
    lt_of_le_of_ne ha_mem.1.2 fun h ↦ by rw [h] at ha_mem; linarith [ha_mem.2]
  have hplus_lt_b : θ_plus < b_end :=
    lt_of_le_of_ne hb_mem.1.1 fun h ↦ by rw [← h] at hb_mem; linarith [hb_mem.2]
  refine ⟨a_end, b_end, ha_lt_plus, hplus_lt_b, ha_mem.2, hb_mem.2, ?_, ?_⟩
  · have : R₀ - L₀ = P := by dsimp only [R₀, L₀]; ring
    linarith [ha_mem.1.1, hb_mem.1.2]
  · intro θ hθ
    rcases lt_trichotomy θ θ_plus with hlt | rfl | hgt
    · refine lt_of_le_of_ne (hU_nonneg θ) (Ne.symm fun h0 ↦ ?_)
      have hle := le_csSup ⟨θ_plus, fun _ (hx : _ ∈ S_L) ↦ hx.1.2⟩
        (⟨⟨ha_mem.1.1.trans hθ.1.le, hlt.le⟩, h0⟩ : θ ∈ S_L)
      linarith [hθ.1]
    · exact hU_plus
    · refine lt_of_le_of_ne (hU_nonneg θ) (Ne.symm fun h0 ↦ ?_)
      have hge := csInf_le ⟨θ_plus, fun _ (hx : _ ∈ S_R) ↦ hx.1.1⟩
        (⟨⟨hgt.le, hθ.2.le.trans hb_mem.1.2⟩, h0⟩ : θ ∈ S_R)
      linarith [hθ.2]

private lemma limit_curve_const_on_pos_interval
    {s_sub : ℕ → ℝ} (hs_ico : ∀ j, s_sub j ∈ Ico 0 T) (hs_lim : Tendsto s_sub atTop (𝓝 T))
    {U_inf : ℝ → ℝ} (hU_cont : Continuous U_inf)
    (hU_unif : TendstoUniformly (fun j θ ↦ flow.typeISpeed θ (s_sub j)) U_inf atTop)
    {X_T : ℝ → EuclideanSpace ℝ (Fin 2)} {C_X : ℝ}
    (hrate : ∀ t ∈ Ico 0 T, ∀ θ : ℝ, ‖flow.X θ t - X_T θ‖ ≤ C_X * typeIScale α T t)
    {a_end b_end θ_plus : ℝ} (ha_lt : a_end < θ_plus) (hb_gt : θ_plus < b_end)
    (hU_pos : ∀ θ ∈ Ioo a_end b_end, 0 < U_inf θ) :
    ∀ θ ∈ Ioo a_end b_end, X_T θ = X_T θ_plus := by
  obtain ⟨_, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  have hα1_pos : 0 < α + 1 := by linarith [flow.hα_pos]
  have hr_lim : Tendsto (fun j : ℕ ↦ typeIScale α T (s_sub j)) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun j : ℕ ↦ T - s_sub j) atTop (𝓝 0) := by
      convert tendsto_const_nhds.sub hs_lim using 1
      simp
    rw [← Real.zero_rpow (one_div_pos.mpr hα1_pos).ne']
    exact (Real.continuous_rpow_const (one_div_nonneg.mpr hα1_pos.le)).tendsto 0 |>.comp hsub0
  have hpair : ∀ x y : ℝ, a_end < x → x ≤ y → y < b_end → X_T y = X_T x := by
    intro x y hx hy hyb
    rcases eq_or_lt_of_le hy with rfl | hxy
    · rfl
    · obtain ⟨θ_m, hθm_mem, hmin_U⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hy) hU_cont.continuousOn
      let δ : ℝ := U_inf θ_m
      have hδ_pos : 0 < δ :=
        hU_pos θ_m ⟨lt_of_lt_of_le hx hθm_mem.1, lt_of_le_of_lt hθm_mem.2 hyb⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hU_unif (δ / 2) (half_pos hδ_pos))
      let K_arc : ℝ := φ_max / (δ / 2) ^ (1 / α) * (y - x)
      have hK_nn : 0 ≤ K_arc := by positivity
      have hdist_le : ∀ j ≥ N, ‖flow.X y (s_sub j) - flow.X x (s_sub j)‖ ≤
          K_arc * typeIScale α T (s_sub j) := by
        intro j hj
        have hX_diff : Differentiable ℝ (fun θ' ↦ flow.X θ' (s_sub j)) :=
          (flow.X_slice_smooth (hs_ico j)).differentiable (by simp)
        have hbound_d : ∀ θ' ∈ Ico x y,
            ‖derivWithin (fun θ'' ↦ flow.X θ'' (s_sub j)) (Icc x y) θ'‖ ≤
              (φ_max / (δ / 2) ^ (1 / α)) * typeIScale α T (s_sub j) := by
          intro θ' hθ'
          rw [(hX_diff θ').derivWithin (uniqueDiffOn_Icc hxy θ' (Ico_subset_Icc_self hθ')),
            flow.X_tangent θ' (s_sub j) (hs_ico j), norm_smul, norm_unitTangent, mul_one]
          have hr_j : 0 < typeIScale α T (s_sub j) := typeIScale_pos (hs_ico j).2
          have hv_j : 0 < flow.v θ' (s_sub j) := flow.v_pos θ' (s_sub j) (hs_ico j)
          have hu_j_ge : δ / 2 ≤ flow.typeISpeed θ' (s_sub j) := by
            have h1 := hN j hj θ'
            rw [Real.dist_eq] at h1
            have h2 : δ ≤ U_inf θ' := hmin_U (Ico_subset_Icc_self hθ')
            linarith [(abs_lt.mp h1).2]
          have hu_eq : (flow.typeISpeed θ' (s_sub j)) ^ (1 / α) =
              typeIScale α T (s_sub j) * (flow.v θ' (s_sub j)) ^ (1 / α) := by
            dsimp only [typeISpeed]
            rw [Real.mul_rpow (Real.rpow_nonneg hr_j.le _) hv_j.le,
              ← Real.rpow_mul hr_j.le, mul_one_div_cancel flow.hα_pos.ne', Real.rpow_one]
          have hfrac : a.φ θ' / (flow.v θ' (s_sub j)) ^ (1 / α) =
              (a.φ θ' / (flow.typeISpeed θ' (s_sub j)) ^ (1 / α)) * typeIScale α T (s_sub j) := by
            rw [hu_eq]; field_simp [hr_j.ne', (Real.rpow_pos_of_pos hv_j _).ne']
          have hφ_nn : 0 ≤ a.φ θ' := (a.φ_pos θ').le
          have hnn : 0 ≤ a.φ θ' / (flow.v θ' (s_sub j)) ^ (1 / α) :=
            div_nonneg hφ_nn (Real.rpow_nonneg hv_j.le _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn, hfrac]
          refine mul_le_mul_of_nonneg_right ?_ hr_j.le
          exact div_le_div₀ hφ_max_pos.le (hφ_bounds θ').2
            (Real.rpow_pos_of_pos (half_pos hδ_pos) _)
            (Real.rpow_le_rpow (half_pos hδ_pos).le hu_j_ge (one_div_nonneg.mpr flow.hα_pos.le))
        have hseg := norm_image_sub_le_of_norm_deriv_le_segment
          (hX_diff.differentiableOn) hbound_d y ⟨hy, le_rfl⟩
        calc ‖flow.X y (s_sub j) - flow.X x (s_sub j)‖
            ≤ (φ_max / (δ / 2) ^ (1 / α)) * typeIScale α T (s_sub j) * (y - x) := hseg
          _ = K_arc * typeIScale α T (s_sub j) := by dsimp [K_arc]; ring
      have hlim_norm : Tendsto (fun j : ℕ ↦ ‖flow.X y (s_sub j) - flow.X x (s_sub j)‖) atTop
          (𝓝 ‖X_T y - X_T x‖) := by
        have hlim_z : ∀ z : ℝ, Tendsto (fun j : ℕ ↦ flow.X z (s_sub j)) atTop (𝓝 (X_T z)) := by
          intro z
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun j ↦ hrate (s_sub j) (hs_ico j) z) ?_
          simpa using tendsto_const_nhds.mul hr_lim
        exact ((hlim_z y).sub (hlim_z x)).norm
      have hlim_rhs : Tendsto (fun j : ℕ ↦ K_arc * typeIScale α T (s_sub j)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hr_lim
      have h0 : ‖X_T y - X_T x‖ ≤ 0 :=
        le_of_tendsto_of_tendsto hlim_norm hlim_rhs (eventually_ge_atTop N |>.mono hdist_le)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  intro θ hθ
  rcases le_total θ θ_plus with hle | hge
  · exact (hpair θ θ_plus hθ.1 hle hb_gt).symm
  · exact hpair θ_plus θ ha_lt hge hθ.2

private lemma integral_blowup_contradiction_of_lipschitz_zero
    {U_inf : ℝ → ℝ} (hU_cont : Continuous U_inf)
    {φ_min C_U C_int a_end b₀ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hφ_pos : 0 < φ_min) (hφ_min : ∀ θ, φ_min ≤ a.φ θ)
    (hCU_pos : 0 < C_U) (ha_lt_b₀ : a_end < b₀) (hb₀_sub_le : b₀ - a_end ≤ 1)
    (hU_pos : ∀ θ ∈ Ioc a_end b₀, 0 < U_inf θ)
    (hU_lip : ∀ θ ∈ Ioc a_end b₀, U_inf θ ≤ C_U * (θ - a_end))
    (hint_le : ∀ a' : ℝ, a_end < a' → a' ≤ b₀ →
      ∫ θ in a'..b₀, a.φ θ / (U_inf θ) ^ (1 / α) ≤ C_int) :
    False := by
  have hq_ge1 : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  have hq_pos : 0 < 1 / α := one_div_pos.mpr hα_pos
  let c_low : ℝ := φ_min / C_U ^ (1 / α)
  have hclow_pos : 0 < c_low := div_pos hφ_pos (Real.rpow_pos_of_pos hCU_pos _)
  let L : ℝ := b₀ - a_end
  have hL_pos : 0 < L := sub_pos.mpr ha_lt_b₀
  let ε : ℝ := min (L / 2) (L * Real.exp (-(max C_int 0 + 1) / c_low))
  have hε_pos : 0 < ε := lt_min (half_pos hL_pos) (mul_pos hL_pos (Real.exp_pos _))
  have hε_lt_L : ε < L := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hL_pos)
  let a' : ℝ := a_end + ε
  have ha_lt_a' : a_end < a' := by dsimp only [a']; linarith
  have ha'_lt_b₀ : a' < b₀ := by dsimp only [a', L] at *; linarith
  have hlog_eval : (∫ θ in a'..b₀, (θ - a_end)⁻¹) = Real.log (L / ε) := by
    have hshift :=
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x⁻¹) a_end (a := a') (b := b₀)
    have ha'_sub : a' - a_end = ε := by dsimp only [a']; ring
    rw [ha'_sub] at hshift
    rw [hshift, show b₀ - a_end = L from rfl, integral_inv_of_pos hε_pos hL_pos]
  have hpoint : ∀ θ ∈ Icc a' b₀, c_low * (θ - a_end)⁻¹ ≤ a.φ θ / (U_inf θ) ^ (1 / α) := by
    intro θ hθ
    have hθ_ioc : θ ∈ Ioc a_end b₀ := ⟨lt_of_lt_of_le ha_lt_a' hθ.1, hθ.2⟩
    have hdx_pos : 0 < θ - a_end := sub_pos.mpr hθ_ioc.1
    have hdx_le1 : θ - a_end ≤ 1 := by linarith [hθ.2, hb₀_sub_le]
    have hdx_rpow : (θ - a_end) ^ (1 / α) ≤ θ - a_end := by
      calc (θ - a_end) ^ (1 / α) ≤ (θ - a_end) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hdx_pos hdx_le1 hq_ge1
        _ = θ - a_end := Real.rpow_one _
    have hU_rpow : (U_inf θ) ^ (1 / α) ≤ C_U ^ (1 / α) * (θ - a_end) := by
      calc (U_inf θ) ^ (1 / α) ≤ (C_U * (θ - a_end)) ^ (1 / α) :=
            Real.rpow_le_rpow (hU_pos θ hθ_ioc).le (hU_lip θ hθ_ioc) hq_pos.le
        _ = C_U ^ (1 / α) * (θ - a_end) ^ (1 / α) :=
            Real.mul_rpow hCU_pos.le hdx_pos.le
        _ ≤ C_U ^ (1 / α) * (θ - a_end) :=
            mul_le_mul_of_nonneg_left hdx_rpow (Real.rpow_nonneg hCU_pos.le _)
    have hden_pos : 0 < C_U ^ (1 / α) * (θ - a_end) :=
      mul_pos (Real.rpow_pos_of_pos hCU_pos _) hdx_pos
    calc c_low * (θ - a_end)⁻¹
        = φ_min / (C_U ^ (1 / α) * (θ - a_end)) := by
            dsimp only [c_low]
            field_simp [hclow_pos.ne', (Real.rpow_pos_of_pos hCU_pos _).ne', hdx_pos.ne']
      _ ≤ a.φ θ / (U_inf θ) ^ (1 / α) :=
            div_le_div₀ (a.φ_pos θ).le (hφ_min θ)
              (Real.rpow_pos_of_pos (hU_pos θ hθ_ioc) _) hU_rpow
  have hint_lhs : IntervalIntegrable (fun θ ↦ c_low * (θ - a_end)⁻¹) volume a' b₀ := by
    refine ContinuousOn.intervalIntegrable_of_Icc ha'_lt_b₀.le ?_
    refine continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.inv₀ ?_)
    intro θ hθ; exact (sub_pos.mpr (lt_of_lt_of_le ha_lt_a' hθ.1)).ne'
  have hint_rhs : IntervalIntegrable (fun θ ↦ a.φ θ / (U_inf θ) ^ (1 / α)) volume a' b₀ := by
    refine ContinuousOn.intervalIntegrable_of_Icc ha'_lt_b₀.le ?_
    refine a.φ_smooth.continuous.continuousOn.div
      ((hU_cont.rpow_const fun _ ↦ Or.inr hq_pos.le).continuousOn) ?_
    intro θ hθ
    exact (Real.rpow_pos_of_pos (hU_pos θ ⟨lt_of_lt_of_le ha_lt_a' hθ.1, hθ.2⟩) _).ne'
  have hmono := intervalIntegral.integral_mono_on ha'_lt_b₀.le hint_lhs hint_rhs hpoint
  rw [intervalIntegral.integral_const_mul, hlog_eval] at hmono
  have hε_le_exp : ε ≤ L * Real.exp (-(max C_int 0 + 1) / c_low) := min_le_right _ _
  have hratio : Real.exp ((max C_int 0 + 1) / c_low) ≤ L / ε := by
    rw [le_div_iff₀ hε_pos]
    calc Real.exp ((max C_int 0 + 1) / c_low) * ε
        ≤ Real.exp ((max C_int 0 + 1) / c_low) * (L * Real.exp (-(max C_int 0 + 1) / c_low)) :=
          mul_le_mul_of_nonneg_left hε_le_exp (Real.exp_pos _).le
      _ = L * (Real.exp ((max C_int 0 + 1) / c_low) * Real.exp (-(max C_int 0 + 1) / c_low)) := by
          ring
      _ = L * Real.exp ((max C_int 0 + 1) / c_low + -(max C_int 0 + 1) / c_low) := by
          rw [← Real.exp_add]
      _ = L := by
          have h0 : (max C_int 0 + 1) / c_low + -(max C_int 0 + 1) / c_low = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
  have hlog_ge : (max C_int 0 + 1) / c_low ≤ Real.log (L / ε) := by
    rw [← Real.log_exp ((max C_int 0 + 1) / c_low)]
    exact Real.log_le_log (Real.exp_pos _) hratio
  have hbig : max C_int 0 + 1 ≤ c_low * Real.log (L / ε) := by
    calc max C_int 0 + 1 = c_low * ((max C_int 0 + 1) / c_low) := by field_simp [hclow_pos.ne']
      _ ≤ c_low * Real.log (L / ε) := mul_le_mul_of_nonneg_left hlog_ge hclow_pos.le
  linarith [hint_le a' ha_lt_a' ha'_lt_b₀.le, le_max_left C_int 0]

/-- Uniform positive lower bound on the Type-I rescaled speed: under the Type-I singularity
assumption and a uniform positive length lower bound `inf_{t < T} L(t) > 0`, the rescaled curvature
speed `U(θ, t)` is uniformly bounded below by a positive constant `c > 0` for `t` close to `T`. -/
theorem typeISpeed_lower_bound (hTypeI : flow.IsTypeISingularity)
    (hL : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ ∈ Ico 0 T, ∀ θ : ℝ, ∀ t ∈ Ico t₀ T, c ≤ flow.typeISpeed θ t := by
  by_contra hno; push Not at hno
  obtain ⟨C_U, hCU_pos, hCU⟩ := flow.typeISpeed_C1_bound hTypeI
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := flow.typeISpeed_positive_max hTypeI
  obtain ⟨X_T, _, _, C_X, hCX_pos, hrate⟩ := flow.exists_typeI_limit_curve hTypeI hL
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  have hP_pos : 0 < period m := period_pos flow.hm
  let t_min : ℕ → ℝ := fun j ↦ T * (1 - 1 / (j + 2 : ℝ))
  have ht_min_mem : ∀ j : ℕ, t_min j ∈ Ico 0 T := fun j ↦ by
    have hj_pos : (0 : ℝ) < j + 2 := by positivity
    have hj_gt1 : (1 : ℝ) < j + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨mul_nonneg flow.hT_pos.le (by linarith [(div_lt_one hj_pos).mpr hj_gt1]), ?_⟩
    nlinarith [flow.hT_pos, one_div_pos.mpr hj_pos]
  choose θ_raw t_seq ht_seq_mem hU_small using
    fun j : ℕ ↦ hno (1 / (j + 1 : ℝ)) (by positivity) (t_min j) (ht_min_mem j)
  have ht_ico : ∀ j : ℕ, t_seq j ∈ Ico 0 T := fun j ↦
    ⟨le_trans (ht_min_mem j).1 (ht_seq_mem j).1, (ht_seq_mem j).2⟩
  have ht_tendsto : Tendsto t_seq atTop (𝓝 T) := by
    have ht_min_lim : Tendsto t_min atTop (𝓝 T) := by
      have h0 : Tendsto (fun j : ℕ ↦ 1 / (j + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun j : ℕ ↦ T * (1 - 1 / (j + 2 : ℝ))) atTop (𝓝 (T * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
      simpa only [sub_zero, mul_one] using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_min_lim tendsto_const_nhds
      (fun j ↦ (ht_seq_mem j).1) (fun j ↦ (ht_seq_mem j).2.le)
  let u : ℕ → ℝ → ℝ := fun j θ ↦ flow.typeISpeed θ (t_seq j)
  have hu_lip : ∀ j θ₁ θ₂, |u j θ₁ - u j θ₂| ≤ C_U * |θ₁ - θ₂| := by
    intro j θ₁ θ₂
    have hu_diff : Differentiable ℝ (u j) :=
      (flow.typeISpeed_slice_smooth (ht_ico j)).differentiable (by simp)
    rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
    · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (u j) (deriv (u j)) hlt
        hu_diff.continuous.continuousOn fun x _ ↦ (hu_diff x).hasDerivAt
      have hsub_pos : 0 < θ₂ - θ₁ := sub_pos.mpr hlt
      have heq : u j θ₁ - u j θ₂ = -deriv (u j) ξ * (θ₂ - θ₁) := by
        rw [hslope]
        field_simp [hsub_pos.ne']
        ring
      rw [heq, abs_mul, abs_neg, abs_of_pos hsub_pos,
        (show |θ₁ - θ₂| = θ₂ - θ₁ by rw [abs_sub_comm, abs_of_pos hsub_pos])]
      exact mul_le_mul_of_nonneg_right (hCU (t_seq j) (ht_ico j) ξ).2 hsub_pos.le
    · simp
    · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (u j) (deriv (u j)) hgt
        hu_diff.continuous.continuousOn fun x _ ↦ (hu_diff x).hasDerivAt
      have hsub_pos : 0 < θ₁ - θ₂ := sub_pos.mpr hgt
      have heq : u j θ₁ - u j θ₂ = deriv (u j) ξ * (θ₁ - θ₂) := by
        rw [hslope]
        field_simp [hsub_pos.ne']
      rw [heq, abs_mul, abs_of_pos hsub_pos]
      exact mul_le_mul_of_nonneg_right (hCU (t_seq j) (ht_ico j) ξ).2 hsub_pos.le
  obtain ⟨φ, U_inf, hφ_mono, hU_cont, hU_per, hU_nonneg, hU_lip, hU_unif⟩ :=
    exists_uniform_subseq_on_Icc flow.hm hCU_pos
      (fun j ↦ (flow.typeISpeed_slice_smooth (ht_ico j)).continuous)
      (fun j ↦ flow.typeISpeed_periodic (ht_ico j))
      (fun j θ ↦ (flow.typeISpeed_pos (ht_ico j)).le)
      (fun j θ ↦ (hCU (t_seq j) (ht_ico j) θ).1)
      hu_lip
  have hshift : ∀ j : ℕ, ∃ y ∈ Icc (0 : ℝ) (period m), u (φ j) y < 1 / (φ j + 1 : ℝ) := by
    intro j
    obtain ⟨y, hy, hy_eq⟩ :=
      (flow.typeISpeed_periodic (ht_ico (φ j))).exists_mem_Ico hP_pos (θ_raw (φ j)) 0
    rw [zero_add] at hy
    refine ⟨y, Ico_subset_Icc_self hy, ?_⟩
    change flow.typeISpeed y (t_seq (φ j)) < 1 / (φ j + 1 : ℝ)
    rw [← hy_eq]; exact hU_small (φ j)
  choose y hy_mem hy_small using hshift
  obtain ⟨θ₀, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hy_mem
  have hU_θ₀ : U_inf θ₀ = 0 := by
    refine le_antisymm ?_ (hU_nonneg θ₀)
    have hlim_zero : Tendsto (fun k : ℕ ↦
        C_U * |θ₀ - y (ψ k)| + |U_inf (y (ψ k)) - u (φ (ψ k)) (y (ψ k))| +
          (1 / (φ (ψ k) + 1 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ C_U * |θ₀ - y (ψ k)|) atTop (𝓝 0) := by
        simpa using
          (tendsto_const_nhds (x := C_U)).mul ((tendsto_const_nhds (x := θ₀)).sub hψ_lim).abs
      have h2 : Tendsto (fun k : ℕ ↦ |U_inf (y (ψ k)) - u (φ (ψ k)) (y (ψ k))|) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hU_unif ε hε)
        refine ⟨N, fun k hk ↦ ?_⟩
        have h3 := hN (ψ k) (hk.trans (hψ_mono.id_le k)) (y (ψ k))
        rw [Real.dist_eq] at h3
        rw [Real.dist_eq, sub_zero, abs_abs]
        exact h3
      have h3 : Tendsto (fun k : ℕ ↦ (1 / (φ (ψ k) + 1 : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).comp
            hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa using (h1.add h2).add h3
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero (Eventually.of_forall fun k ↦ ?_)
    have htri1 : U_inf θ₀ ≤ |U_inf θ₀ - U_inf (y (ψ k))| + U_inf (y (ψ k)) := by
      linarith [le_abs_self (U_inf θ₀ - U_inf (y (ψ k)))]
    have htri2 : U_inf (y (ψ k)) ≤ |U_inf (y (ψ k)) - u (φ (ψ k)) (y (ψ k))| +
        u (φ (ψ k)) (y (ψ k)) := by
      linarith [le_abs_self (U_inf (y (ψ k)) - u (φ (ψ k)) (y (ψ k)))]
    linarith [hU_lip θ₀ (y (ψ k)), hy_small (ψ k)]
  obtain ⟨θ_plus, _, hmax_U⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (period_nonneg m)) hU_cont.continuousOn
  have hU_plus_pos : c₀ ≤ U_inf θ_plus := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hU_unif ε hε)
    obtain ⟨w, hw⟩ := hc₀ (t_seq (φ N)) (ht_ico (φ N))
    obtain ⟨z, hz, hz_eq⟩ := hU_per.exists_mem_Ico hP_pos w 0
    rw [zero_add] at hz
    have h1 := hN N le_rfl w
    rw [Real.dist_eq] at h1
    have h2 : U_inf w = U_inf z := hz_eq
    have h3 : U_inf z ≤ U_inf θ_plus := hmax_U (Ico_subset_Icc_self hz)
    linarith [(abs_lt.mp h1).1]
  obtain ⟨a_end, b_end, ha_lt_plus, hplus_lt_b, ha_zero, _, hba_le_P, hU_pos_Ioo⟩ :=
    exists_pos_interval_of_nonvanishing_and_zero hU_cont hU_per hP_pos hU_nonneg hU_θ₀
      (lt_of_lt_of_le hc₀_pos hU_plus_pos)
  let s_sub : ℕ → ℝ := fun j ↦ t_seq (φ j)
  have hs_ico : ∀ j : ℕ, s_sub j ∈ Ico 0 T := fun j ↦ ht_ico (φ j)
  let x_star : EuclideanSpace ℝ (Fin 2) := X_T θ_plus
  have hXT_const : ∀ θ ∈ Ioo a_end b_end, X_T θ = x_star :=
    flow.limit_curve_const_on_pos_interval hs_ico (ht_tendsto.comp hφ_mono.tendsto_atTop)
      hU_cont hU_unif hrate ha_lt_plus hplus_lt_b hU_pos_Ioo
  let b₀ : ℝ := min θ_plus (a_end + 1)
  have ha_lt_b₀ : a_end < b₀ := lt_min ha_lt_plus (by linarith)
  have hb₀_lt_b : b₀ < b_end := lt_of_le_of_lt (min_le_left _ _) hplus_lt_b
  have hb₀_sub_le : b₀ - a_end ≤ 1 := by linarith [min_le_right θ_plus (a_end + 1)]
  let C_int : ℝ := C_X * (2 + period m)
  have h_subint_bound : ∀ a' : ℝ, a_end < a' → a' ≤ b₀ →
      ∫ θ in a'..b₀, a.φ θ / (U_inf θ) ^ (1 / α) ≤ C_int := by
    intro a' ha' ha'b₀
    obtain ⟨θ_m, hθm_mem, hmin_U⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha'b₀) hU_cont.continuousOn
    let δ : ℝ := U_inf θ_m
    have hδ_pos : 0 < δ :=
      hU_pos_Ioo θ_m ⟨lt_of_lt_of_le ha' hθm_mem.1, lt_of_le_of_lt hθm_mem.2 hb₀_lt_b⟩
    have h_j_bound : ∀ j : ℕ, ∫ θ in a'..b₀, a.φ θ / (u (φ j) θ) ^ (1 / α) ≤ C_int := by
      intro j
      let r_j : ℝ := typeIScale α T (s_sub j)
      have hrj_pos : 0 < r_j := typeIScale_pos (hs_ico j).2
      let Y_j : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ r_j⁻¹ • (flow.X θ (s_sub j) - x_star)
      have hY_bound : ∀ θ ∈ Ioo a_end b_end, ‖Y_j θ‖ ≤ C_X := by
        intro θ hθ
        dsimp only [Y_j]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrj_pos.le), ← hXT_const θ hθ]
        calc r_j⁻¹ * ‖flow.X θ (s_sub j) - X_T θ‖
            ≤ r_j⁻¹ * (C_X * r_j) :=
              mul_le_mul_of_nonneg_left (hrate (s_sub j) (hs_ico j) θ) (inv_nonneg.mpr hrj_pos.le)
          _ = C_X := by field_simp [hrj_pos.ne']
      have hu_cont_j : Continuous (u (φ j)) :=
        (flow.typeISpeed_slice_smooth (hs_ico j)).continuous
      have hint1 : IntervalIntegrable (fun θ ↦ a.φ θ / (u (φ j) θ) ^ (1 / α)) volume a' b₀ :=
        (a.φ_smooth.continuous.div
          (hu_cont_j.rpow_const fun θ ↦ Or.inl (flow.typeISpeed_pos (hs_ico j)).ne')
          fun θ ↦ (Real.rpow_pos_of_pos (flow.typeISpeed_pos (hs_ico j)) _).ne').intervalIntegrable
          _ _
      have hint2 : IntervalIntegrable (fun θ ↦ inner ℝ (Y_j θ) (innerNormal θ)) volume a' b₀ :=
        (((continuous_const (y := r_j⁻¹)).smul ((flow.X_slice_smooth (hs_ico j)).continuous.sub
          (continuous_const (y := x_star)))).inner (𝕜 := ℝ)
          contDiff_innerNormal.continuous).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ flow.hasDerivAt_inner_typeI_deviation (hs_ico j) x_star θ) (hint1.add hint2)
      rw [intervalIntegral.integral_add hint1 hint2] at hftc
      have hb_term : inner ℝ (Y_j b₀) (unitTangent b₀) ≤ C_X := by
        calc inner ℝ (Y_j b₀) (unitTangent b₀)
            ≤ |inner ℝ (Y_j b₀) (unitTangent b₀)| := le_abs_self _
          _ ≤ ‖Y_j b₀‖ * ‖unitTangent b₀‖ := abs_real_inner_le_norm _ _
          _ ≤ C_X * 1 := by
              rw [norm_unitTangent]
              exact mul_le_mul_of_nonneg_right (hY_bound b₀ ⟨ha_lt_b₀, hb₀_lt_b⟩) zero_le_one
          _ = C_X := mul_one _
      have ha_term : -inner ℝ (Y_j a') (unitTangent a') ≤ C_X := by
        calc -inner ℝ (Y_j a') (unitTangent a')
            ≤ |inner ℝ (Y_j a') (unitTangent a')| := neg_le_abs _
          _ ≤ ‖Y_j a'‖ * ‖unitTangent a'‖ := abs_real_inner_le_norm _ _
          _ ≤ C_X * 1 := by
              rw [norm_unitTangent]
              exact mul_le_mul_of_nonneg_right
                (hY_bound a' ⟨ha', lt_of_le_of_lt ha'b₀ hb₀_lt_b⟩) zero_le_one
          _ = C_X := mul_one _
      have hN_term : -∫ θ in a'..b₀, inner ℝ (Y_j θ) (innerNormal θ) ≤ C_X * period m := by
        have hconst : (∫ _ in a'..b₀, C_X) = C_X * (b₀ - a') := by
          rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring
        calc -∫ θ in a'..b₀, inner ℝ (Y_j θ) (innerNormal θ)
            ≤ |∫ θ in a'..b₀, inner ℝ (Y_j θ) (innerNormal θ)| := neg_le_abs _
          _ ≤ ∫ θ in a'..b₀, ‖inner ℝ (Y_j θ) (innerNormal θ)‖ := by
              rw [← Real.norm_eq_abs]
              exact intervalIntegral.norm_integral_le_integral_norm ha'b₀
          _ ≤ ∫ _ in a'..b₀, C_X := by
              refine intervalIntegral.integral_mono_on ha'b₀ hint2.norm
                (continuous_const.intervalIntegrable _ _) fun θ hθ ↦ ?_
              rw [Real.norm_eq_abs]
              calc |inner ℝ (Y_j θ) (innerNormal θ)|
                  ≤ ‖Y_j θ‖ * ‖innerNormal θ‖ := abs_real_inner_le_norm _ _
                _ ≤ C_X * 1 := by
                    rw [norm_innerNormal]
                    exact mul_le_mul_of_nonneg_right
                      (hY_bound θ ⟨lt_of_lt_of_le ha' hθ.1, lt_of_le_of_lt hθ.2 hb₀_lt_b⟩)
                      zero_le_one
                _ = C_X := mul_one _
          _ = C_X * (b₀ - a') := hconst
          _ ≤ C_X * period m := mul_le_mul_of_nonneg_left
              (by linarith [hba_le_P, hb₀_lt_b]) hCX_pos.le
      dsimp only [C_int]; linarith
    have hint_lim : Tendsto (fun j : ℕ ↦ ∫ θ in a'..b₀, a.φ θ / (u (φ j) θ) ^ (1 / α)) atTop
        (𝓝 (∫ θ in a'..b₀, a.φ θ / (U_inf θ) ^ (1 / α))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K_sub := Icc (δ / 2) C_U
      have huc : UniformContinuousOn (fun x : ℝ ↦ x ^ (-1 / α)) K_sub :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          ((Continuous.continuousOn (f := fun x : ℝ ↦ x) continuous_id).rpow_const fun x hx ↦
            Or.inl (by linarith [hx.1, half_pos hδ_pos]))
      let η : ℝ := ε / (φ_max * (b₀ - a') + 1)
      have hη_pos : 0 < η := div_pos hε (by positivity)
      obtain ⟨γ, hγ_pos, hγ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hU_unif (min (δ / 2) γ) (lt_min (half_pos hδ_pos) hγ_pos))
      refine ⟨M, fun j hj ↦ ?_⟩
      have hf_int : IntervalIntegrable (fun θ ↦ a.φ θ / (u (φ j) θ) ^ (1 / α)) volume a' b₀ :=
        (a.φ_smooth.continuous.div
          ((flow.typeISpeed_slice_smooth (hs_ico j)).continuous.rpow_const fun θ ↦
            Or.inl (flow.typeISpeed_pos (hs_ico j)).ne')
          fun θ ↦ (Real.rpow_pos_of_pos (flow.typeISpeed_pos (hs_ico j)) _).ne').intervalIntegrable
          _ _
      have hg_int : IntervalIntegrable (fun θ ↦ a.φ θ / (U_inf θ) ^ (1 / α)) volume a' b₀ := by
        refine ContinuousOn.intervalIntegrable_of_Icc ha'b₀ ?_
        refine a.φ_smooth.continuous.continuousOn.div
          ((hU_cont.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr flow.hα_pos.le)).continuousOn) ?_
        intro θ hθ
        exact (Real.rpow_pos_of_pos (hU_pos_Ioo θ
          ⟨lt_of_lt_of_le ha' hθ.1, lt_of_le_of_lt hθ.2 hb₀_lt_b⟩) _).ne'
      have hdiff_pt : ∀ θ ∈ Icc a' b₀,
          ‖a.φ θ / (u (φ j) θ) ^ (1 / α) - a.φ θ / (U_inf θ) ^ (1 / α)‖ ≤ φ_max * η := by
        intro θ hθ
        have h1 := hM j hj θ
        rw [Real.dist_eq] at h1
        have hU_ge : δ ≤ U_inf θ := hmin_U hθ
        have hU_mem : U_inf θ ∈ K_sub :=
          ⟨by linarith [half_pos hδ_pos],
            le_of_tendsto' (hU_unif.tendsto_at θ) fun k ↦ (hCU (s_sub k) (hs_ico k) θ).1⟩
        have hu_mem : u (φ j) θ ∈ K_sub :=
          ⟨by linarith [(abs_lt.mp (lt_min_iff.mp h1).1).2],
            (hCU (s_sub j) (hs_ico j) θ).1⟩
        have hrpow_diff : |(u (φ j) θ) ^ (-1 / α) - (U_inf θ) ^ (-1 / α)| < η := by
          have hd : dist (u (φ j) θ) (U_inf θ) < γ := by
            rw [dist_comm, Real.dist_eq]
            exact lt_of_lt_of_le h1 (min_le_right _ _)
          simpa [Real.dist_eq] using hγ (u (φ j) θ) hu_mem (U_inf θ) hU_mem hd
        have hu_nn : 0 ≤ u (φ j) θ := (flow.typeISpeed_pos (hs_ico j)).le
        have heq : a.φ θ / (u (φ j) θ) ^ (1 / α) - a.φ θ / (U_inf θ) ^ (1 / α) =
            a.φ θ * ((u (φ j) θ) ^ (-1 / α) - (U_inf θ) ^ (-1 / α)) := by
          rw [neg_div, Real.rpow_neg hu_nn, Real.rpow_neg (hU_nonneg θ),
            div_eq_mul_inv, div_eq_mul_inv]
          ring
        have hφ_pos' : 0 < a.φ θ := a.φ_pos θ
        rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos hφ_pos']
        exact mul_le_mul (hφ_bounds θ).2 hrpow_diff.le (abs_nonneg _) hφ_max_pos.le
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hf_int hg_int]
      have hconst_int : (∫ _ in a'..b₀, φ_max * η) = (φ_max * η) * (b₀ - a') := by
        rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring
      calc |∫ θ in a'..b₀, (a.φ θ / (u (φ j) θ) ^ (1 / α) - a.φ θ / (U_inf θ) ^ (1 / α))|
          ≤ ∫ θ in a'..b₀,
              ‖a.φ θ / (u (φ j) θ) ^ (1 / α) - a.φ θ / (U_inf θ) ^ (1 / α)‖ := by
            rw [← Real.norm_eq_abs]
            exact intervalIntegral.norm_integral_le_integral_norm ha'b₀
        _ ≤ ∫ _ in a'..b₀, φ_max * η :=
            intervalIntegral.integral_mono_on ha'b₀ (hf_int.sub hg_int).norm
              (continuous_const.intervalIntegrable _ _) hdiff_pt
        _ = (φ_max * η) * (b₀ - a') := hconst_int
        _ < ε := by
            dsimp only [η]
            have hden_pos : 0 < φ_max * (b₀ - a') + 1 := by positivity
            rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
            nlinarith [sub_nonneg.mpr ha'b₀]
    exact le_of_tendsto' hint_lim h_j_bound
  exact integral_blowup_contradiction_of_lipschitz_zero hU_cont flow.hα_pos flow.hα_le
    hφ_min_pos (fun θ ↦ (hφ_bounds θ).1) hCU_pos ha_lt_b₀ hb₀_sub_le
    (fun θ hθ ↦ hU_pos_Ioo θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hb₀_lt_b⟩)
    (fun θ hθ ↦ by
      have h1 := hU_lip θ a_end
      rw [ha_zero, sub_zero, abs_of_pos (hU_pos_Ioo θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hb₀_lt_b⟩),
        abs_of_pos (sub_pos.mpr hθ.1)] at h1
      exact h1)
    h_subint_bound

/-- Type-II blow-up criterion: every finite-time singularity with a uniform positive Euclidean
length lower bound `inf_{t < T} L(t) > 0` is of Type-II. -/
theorem typeII_blowup_of_length_lower_bound
    (hmax : flow.IsMaximalFlow)
    (hL : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t) :
    flow.IsTypeIISingularity := by
  refine ⟨hmax, fun hTypeI ↦ ?_⟩
  obtain ⟨l₀, hl₀_pos, hl₀⟩ := hL
  obtain ⟨c, hc_pos, t₀, ht₀, hc⟩ := flow.typeISpeed_lower_bound hTypeI ⟨l₀, hl₀_pos, hl₀⟩
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  have hP_pos : 0 < period m := period_pos flow.hm
  have hα1_pos : 0 < α + 1 := by linarith [flow.hα_pos]
  let C_L : ℝ := period m * (φ_max / c ^ (1 / α))
  have hCL_pos : 0 < C_L := mul_pos hP_pos (div_pos hφ_max_pos (Real.rpow_pos_of_pos hc_pos _))
  have hL_le : ∀ t ∈ Ico t₀ T, flow.L t ≤ C_L * typeIScale α T t := by
    intro t ht
    have ht_ico : t ∈ Ico 0 T := ⟨le_trans ht₀.1 ht.1, ht.2⟩
    have hr_pos : 0 < typeIScale α T t := typeIScale_pos ht.2
    have hv_pos : ∀ θ, 0 < flow.v θ t := fun θ ↦ flow.v_pos θ t ht_ico
    have hpt : ∀ θ : ℝ, a.φ θ / (flow.v θ t) ^ (1 / α) ≤
        (φ_max / c ^ (1 / α)) * typeIScale α T t := by
      intro θ
      have hu_ge : c ≤ (typeIScale α T t) ^ α * flow.v θ t := hc θ t ht
      have hu_rpow : c ^ (1 / α) ≤ typeIScale α T t * (flow.v θ t) ^ (1 / α) := by
        calc c ^ (1 / α) ≤ ((typeIScale α T t) ^ α * flow.v θ t) ^ (1 / α) :=
              Real.rpow_le_rpow hc_pos.le hu_ge (one_div_nonneg.mpr flow.hα_pos.le)
          _ = ((typeIScale α T t) ^ α) ^ (1 / α) * (flow.v θ t) ^ (1 / α) :=
              Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (hv_pos θ).le
          _ = typeIScale α T t * (flow.v θ t) ^ (1 / α) := by
              rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel flow.hα_pos.ne', Real.rpow_one]
      have hdiv_v : 1 / (flow.v θ t) ^ (1 / α) ≤ typeIScale α T t / c ^ (1 / α) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (hv_pos θ) _) (Real.rpow_pos_of_pos hc_pos _)]
        linarith [one_mul (c ^ (1 / α))]
      calc a.φ θ / (flow.v θ t) ^ (1 / α)
          = a.φ θ * (1 / (flow.v θ t) ^ (1 / α)) := by ring
        _ ≤ φ_max * (typeIScale α T t / c ^ (1 / α)) :=
            mul_le_mul (hφ_bounds θ).2 hdiv_v
              (one_div_nonneg.mpr (Real.rpow_nonneg (hv_pos θ).le _)) hφ_max_pos.le
        _ = (φ_max / c ^ (1 / α)) * typeIScale α T t := by ring
    have hint_rhs : (∫ _ in (0 : ℝ)..period m, (φ_max / c ^ (1 / α)) * typeIScale α T t) =
        C_L * typeIScale α T t := by
      rw [intervalIntegral.integral_const]; simp [smul_eq_mul, C_L]; ring
    change (∫ θ in (0 : ℝ)..period m, a.φ θ / (flow.v θ t) ^ (1 / α)) ≤ C_L * typeIScale α T t
    rw [← hint_rhs]
    refine intervalIntegral.integral_mono_on hP_pos.le ?_
      (continuous_const.intervalIntegrable _ _) fun θ _ ↦ hpt θ
    exact (a.φ_smooth.continuous.div
      ((flow.v_slice_smooth ht_ico).continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne')
      fun θ ↦ (Real.rpow_pos_of_pos (hv_pos θ) _).ne').intervalIntegrable _ _
  let δ_t : ℝ := min ((T - t₀) / 2) ((l₀ / (2 * C_L)) ^ (α + 1))
  have hdt₀_pos : 0 < T - t₀ := sub_pos.mpr ht₀.2
  have hδt_pos : 0 < δ_t :=
    lt_min (half_pos hdt₀_pos)
      (Real.rpow_pos_of_pos (div_pos hl₀_pos (mul_pos two_pos hCL_pos)) _)
  let t₁ : ℝ := T - δ_t
  have ht₁_mem : t₁ ∈ Ico t₀ T := by
    have h1 : δ_t ≤ (T - t₀) / 2 := min_le_left _ _
    dsimp only [t₁]; exact ⟨by linarith, by linarith⟩
  have hT_sub_t₁ : T - t₁ = δ_t := by dsimp only [t₁]; ring
  have hr_t₁_le : typeIScale α T t₁ ≤ l₀ / (2 * C_L) := by
    unfold typeIScale
    rw [hT_sub_t₁]
    calc δ_t ^ (1 / (α + 1))
        ≤ ((l₀ / (2 * C_L)) ^ (α + 1)) ^ (1 / (α + 1)) :=
          Real.rpow_le_rpow hδt_pos.le (min_le_right _ _) (one_div_nonneg.mpr hα1_pos.le)
      _ = l₀ / (2 * C_L) := by
          rw [← Real.rpow_mul (div_pos hl₀_pos (mul_pos two_pos hCL_pos)).le,
            mul_one_div_cancel hα1_pos.ne', Real.rpow_one]
  have hL_t₁ : flow.L t₁ ≤ l₀ / 2 := by
    calc flow.L t₁ ≤ C_L * typeIScale α T t₁ := hL_le t₁ ht₁_mem
      _ ≤ C_L * (l₀ / (2 * C_L)) := mul_le_mul_of_nonneg_left hr_t₁_le hCL_pos.le
      _ = l₀ / 2 := by field_simp [hCL_pos.ne']
  linarith [hl₀ t₁ ⟨le_trans ht₀.1 ht₁_mem.1, ht₁_mem.2⟩]

/-- Type-II blow-up for nonzero initial signed area: every finite-time singularity with nonzero
initial signed area `A(0) ≠ 0` is of Type-II. -/
theorem typeII_blowup_of_area_ne_zero
    (hmax : flow.IsMaximalFlow)
    (hA0 : flow.A 0 ≠ 0) :
    flow.IsTypeIISingularity :=
  flow.typeII_blowup_of_length_lower_bound hmax
    (flow.length_lower_bound_of_area_ne_zero (fun _ ht ↦ flow.area_preserved ht) hA0)

end AnisotropicGageFlow

end Papers.arxiv_2610_35064

end
