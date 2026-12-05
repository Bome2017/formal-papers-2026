module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2604_25668.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Kernel Analysis, Capacity Bounds, and Optimal Recovery Kernel

Establishes analytical properties of the optimal recovery kernel `optKernel`, kernel coefficients
`lambdaCoeff`, normalization `bigLambda`, semimetric `semimetric`, lower bandwidth bounds
(Lemma `sigmageq`), measurability and detection-region equivalence for `multiscaleStat` and
`multiscaleTest` (Remark 2.2), the metric capacity bound `(iii)` via the bounded-variation
Stieltjes measure, and the Riemann discretization error for `optKernel`.

## Main declarations

* `optKernel` & approximants: `holderWith_optKernel`, `isAdmissibleKernel_optKernel`,
  `continuousOn_optConst`, `isMinOn_realL2Sq_optKernel`, `exists_smooth_holderKernel`.
* Kernel sums, semimetric & lower bounds (Lemma 4.3): `bigLambdaSq_le_one`,
  `bigLambdaSq_le_mul_realL2Sq`, `abs_sub_bigLambda_le_semimetric`, `kernelScaleConst`,
  `kernelLowerConst`, `bigLambdaSq_ge_inv_n`, `bigLambdaSq_ge_mul_h`.
* Measurability, Remark 2.2, capacity `(iii)` & Riemann error: `dense_rat_indexSet`,
  `measurable_multiscaleStat`, `multiscaleTest_eq_one_iff_detectionRegion_nonempty`,
  `exists_capacity_bound`, `exists_finite_net_sublevel`, `abs_bigLambdaSq_optKernel_sub_le`.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Equations `(2.2)` (`\label{eq:sigma_n}`),
  `(3.1)` (`\label{eq:optimal_constant}`), `(3.2)` (`\label{eq:optimal_recovery_kernel}`),
  Remark 2.2, Lemma 4.3 (`\label{lemma:sigmageq}`), capacity bound `(iii)` in Theorem 2.1,
  and `\label{eq_proof:upper8}`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2604_25668

/-! ### Private analytical utilities -/

private theorem psiScale_eq (ψ : ℝ → ℝ) (t h : ℝ) : psiScale ψ t h = fun s ↦ ψ ((s - t) / h) :=
  funext fun s ↦ psiScale_def ψ t h s

private theorem continuous_psiScale {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t h : ℝ) :
    Continuous (psiScale ψ t h) :=
  (psiScale_eq ψ t h).symm ▸ hψ.comp ((continuous_id.sub continuous_const).div_const h)

private theorem hasCompactSupport_sq {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  hf.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)

private theorem integral_pos_of_continuous_hasCompactSupport {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hf_nn : ∀ x, 0 ≤ f x) (hf0 : 0 < f 0) :
    0 < ∫ x : ℝ, f x := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn
    (hf_cont.integrable_of_hasCompactSupport hf_supp)]
  exact hf_cont.isOpen_support.measure_pos volume ⟨0, ne_of_gt hf0⟩

private theorem continuousOn_finset_sum_apply {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  rw [show (fun x ↦ ∑ i ∈ t, f i x) = ∑ i ∈ t, f i from
    funext fun x ↦ (Finset.sum_apply x t f).symm]
  exact Finset.sum_induction (s := t) f (fun g ↦ ContinuousOn g s)
    (fun _ _ ha hb ↦ ha.add hb) continuousOn_const hf

private theorem eq_zero_of_support_subset_Icc {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hsupp : Function.support ψ ⊆ Icc (-1 : ℝ) 1) {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) : ψ x = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hlt⟩ := Metric.continuousAt_iff.mp hcont.continuousAt |ψ x| (abs_pos.mpr hne)
  have hfalse (y : ℝ) (hy0 : ψ y = 0) (hdy : |y - x| < δ) : False := by
    have hd := hlt (by rwa [Real.dist_eq]); rw [hy0, Real.dist_eq, zero_sub, abs_neg] at hd
    exact lt_irrefl _ hd
  rcases hx with hxL | hxR
  · refine hfalse (x - δ / 2)
      (by_contra fun h ↦ by linarith [(hsupp (Function.mem_support.mpr h)).1])
      (by rw [show x - δ / 2 - x = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
  · refine hfalse (x + δ / 2)
      (by_contra fun h ↦ by linarith [(hsupp (Function.mem_support.mpr h)).2])
      (by rw [show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (half_pos hδ)]; linarith)

private theorem rpow_neg_two {x : ℝ} (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]

private theorem integrableOn_Ioc_const (a b c : ℝ) : IntegrableOn (fun _ ↦ c) (Ioc a b) :=
  integrableOn_const (C := c) measure_Ioc_lt_top.ne

private theorem integral_sq_psiScale {ψ : ℝ → ℝ} (t : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ s : ℝ, (psiScale ψ t h s) ^ 2 = h * realL2Sq ψ := by
  simp_rw [psiScale_def]
  rw [realL2Sq_def, MeasureTheory.integral_sub_right_eq_self (fun s ↦ (ψ (s / h)) ^ 2) t,
    MeasureTheory.Measure.integral_comp_div (fun u ↦ (ψ u) ^ 2) h, smul_eq_mul, abs_of_pos hh]

/-! ### Properties of the optimal recovery kernel `optKernel` -/

/-- Nonnegativity of `optKernel β` for `0 ≤ β`. -/
theorem optKernel_nonneg {β x : ℝ} (hβ : 0 ≤ β) : 0 ≤ optKernel β x := by
  rw [optKernel_def]
  split_ifs with hx <;> [exact sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg x) hx hβ); exact le_rfl]

/-- Value of `optKernel β` at `0` for `0 < β`. -/
@[simp]
theorem optKernel_zero {β : ℝ} (hβ : 0 < β) : optKernel β 0 = 1 := by
  simp [optKernel_def, hβ.ne']

/-- Upper bound `optKernel β x ≤ 1`. -/
theorem optKernel_le_one (β x : ℝ) : optKernel β x ≤ 1 := by
  rw [optKernel_def]
  split_ifs <;> [exact sub_le_self 1 (Real.rpow_nonneg (abs_nonneg x) β); exact zero_le_one]

/-- Absolute-value bound `|optKernel β x| ≤ 1` for `0 ≤ β`. -/
theorem abs_optKernel_le_one {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : |optKernel β x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [optKernel_nonneg (x := x) hβ], optKernel_le_one β x⟩

/-- Vanishing of `optKernel β` outside `[-1, 1]`. -/
theorem optKernel_eq_zero_of_one_lt {β x : ℝ} (hx : 1 < |x|) : optKernel β x = 0 := by
  simp [optKernel_def, not_le_of_gt hx]

/-- Support of `optKernel β` is contained in `[-1, 1]`. -/
theorem support_optKernel_subset (β : ℝ) : Function.support (optKernel β) ⊆ Icc (-1 : ℝ) 1 := by
  intro x hx; by_contra hnot
  exact hx (optKernel_eq_zero_of_one_lt (not_le.mp fun h ↦ hnot (abs_le.mp h)))

/-- Symmetry `optKernel β (-x) = optKernel β x`. -/
@[simp]
theorem optKernel_neg (β x : ℝ) : optKernel β (-x) = optKernel β x := by
  simp [optKernel_def, abs_neg]

/-- Positive-part representation `optKernel β x = max (1 - |x| ^ β) 0` for `0 < β`. -/
theorem optKernel_eq_max {β : ℝ} (hβ : 0 < β) (x : ℝ) : optKernel β x = max (1 - |x| ^ β) 0 := by
  rw [optKernel_def]; split_ifs with hx
  · exact (max_eq_left (sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg x) hx hβ.le))).symm
  · exact (max_eq_right (sub_nonpos.mpr (Real.one_lt_rpow (not_le.mp hx) hβ).le)).symm

/-- Continuity of `optKernel β` for `0 < β`. -/
theorem continuous_optKernel {β : ℝ} (hβ : 0 < β) : Continuous (optKernel β) := by
  rw [show optKernel β = fun x ↦ max (1 - |x| ^ β) 0 from funext (optKernel_eq_max hβ)]
  exact (continuous_const.sub ((Real.continuous_rpow_const hβ.le).comp continuous_abs)).max
    continuous_const

/-- Compact support of `optKernel β`. -/
theorem hasCompactSupport_optKernel (β : ℝ) : HasCompactSupport (optKernel β) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_optKernel_subset β)

/-- `optKernel β` is `β`-Hölder continuous with constant `1` for `0 < β ≤ 1`. -/
theorem holderWith_optKernel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HolderWith 1 β.toNNReal (optKernel β) := by
  have hbase := TauCeti.holderWith_norm_rpow (E := ℝ) (Real.toNNReal_le_one.mpr hβ1)
  rw [← holderOnWith_univ]; refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.coe_toNNReal β hβ0.le, optKernel_eq_max hβ0,
    optKernel_eq_max hβ0, Real.dist_eq]
  have hmax (u v : ℝ) : |max (1 - u) 0 - max (1 - v) 0| ≤ |u - v| := abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (1 - v) 0, neg_le_abs (u - v)])
      (by linarith [le_max_right (1 - v) 0, abs_nonneg (u - v)])),
     sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (1 - u) 0, le_abs_self (u - v)])
      (by linarith [le_max_right (1 - u) 0, abs_nonneg (u - v)]))⟩
  have hdist := hbase.dist_le x y
  rw [NNReal.coe_one, one_mul, Real.coe_toNNReal β hβ0.le, Real.norm_eq_abs, Real.dist_eq] at hdist
  exact (hmax _ _).trans hdist

/-- For `0 < β ≤ 1`, `strictFloor β = 0`. -/
theorem strictFloor_eq_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : strictFloor β = 0 := by
  rw [strictFloor_def, le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hβ1)) (Nat.ceil_pos.mpr hβ0)]

/-- Membership `optKernel β ∈ HolderClass β 1` for `0 < β ≤ 1`. -/
theorem optKernel_mem_holderClass {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    optKernel β ∈ HolderClass β 1 := by
  simp only [mem_holderClass_iff, strictFloor_eq_zero hβ0 hβ1, Nat.cast_zero, sub_zero,
    iteratedDeriv_zero, Real.toNNReal_one]
  exact ⟨contDiff_zero.mpr (continuous_optKernel hβ0), holderWith_optKernel hβ0 hβ1⟩

/-- Bounded variation of `optKernel β` on `ℝ` for `0 ≤ β`. -/
theorem boundedVariationOn_optKernel {β : ℝ} (hβ : 0 ≤ β) :
    BoundedVariationOn (optKernel β) univ := by
  have hmono_neg : MonotoneOn (optKernel β) (Iic 0) := fun x hx y hy hxy ↦ by
    have habs : |y| ≤ |x| := by rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith
    by_cases h1 : |x| ≤ 1 <;> by_cases h2 : |y| ≤ 1 <;>
      simp only [optKernel_def, h1, h2, ↓reduceIte]
    · exact sub_le_sub_left (Real.rpow_le_rpow (abs_nonneg y) habs hβ) 1
    · exact absurd (habs.trans h1) h2
    · exact sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg y) h2 hβ)
    · exact le_rfl
  have hmono_pos : MonotoneOn (fun x ↦ -optKernel β x) (Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only; rw [neg_le_neg_iff, ← optKernel_neg β x, ← optKernel_neg β y]
    exact hmono_neg (neg_nonpos.mpr hy) (neg_nonpos.mpr hx) (neg_le_neg hxy)
  have hbv1 := hmono_neg.boundedVariationOn (C := 1) fun x _ ↦ abs_optKernel_le_one hβ x
  have hbv2 : BoundedVariationOn (optKernel β) (Ici 0) := by
    simpa [BoundedVariationOn, eVariationOn, edist_neg] using hmono_pos.boundedVariationOn (C := 1)
      fun x _ ↦ by rw [abs_neg]; exact abs_optKernel_le_one hβ x
  rw [BoundedVariationOn, ← Iic_union_Ici (a := (0 : ℝ)),
    eVariationOn.union (optKernel β) isGreatest_Iic isLeast_Ici]
  exact ENNReal.add_ne_top.mpr ⟨hbv1, hbv2⟩

/-- Admissibility of `optKernel β` for `0 < β ≤ 1`. -/
theorem isAdmissibleKernel_optKernel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsAdmissibleKernel (optKernel β) :=
  isAdmissibleKernel_iff.mpr ⟨fun _ ↦ optKernel_nonneg hβ0.le, optKernel_zero hβ0,
    optKernel_le_one β, support_optKernel_subset β, boundedVariationOn_optKernel hβ0.le,
    ⟨β.toNNReal, Real.toNNReal_pos.mpr hβ0, Real.toNNReal_le_one.mpr hβ1,
      holderWith_optKernel hβ0 hβ1⟩⟩

/-- Positivity of `realL2Sq (optKernel β)` for `0 < β`. -/
theorem realL2Sq_optKernel_pos {β : ℝ} (hβ : 0 < β) : 0 < realL2Sq (optKernel β) := by
  rw [realL2Sq_def]
  refine integral_pos_of_continuous_hasCompactSupport ((continuous_optKernel hβ).pow 2)
    (hasCompactSupport_sq (hasCompactSupport_optKernel β)) (fun _ ↦ sq_nonneg _) ?_
  rw [optKernel_zero hβ]; norm_num

/-- Positivity of `optConst β L` for `0 < β` and `0 < L`. -/
theorem optConst_pos {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) : 0 < optConst β L := by
  rw [optConst_def]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hL _))
    (mul_pos (by linarith) (realL2Sq_optKernel_pos hβ))) _

private theorem integral_optKernel_sq_Icc (β : ℝ) :
    realL2Sq (optKernel β) = ∫ x in Icc (-1 : ℝ) 1, (optKernel β x) ^ 2 := by
  rw [realL2Sq_def]
  exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have h0 : optKernel β x = 0 :=
      by_contra fun hne ↦ hx (support_optKernel_subset β (Function.mem_support.mpr hne))
    simp [h0]).symm

/-- Continuity of `β ↦ realL2Sq (optKernel β)` on `(0, ∞)` by dominated convergence on `[-1, 1]`. -/
theorem continuousOn_realL2Sq_optKernel_Ioi :
    ContinuousOn (fun β ↦ realL2Sq (optKernel β)) (Ioi (0 : ℝ)) := by
  simp_rw [integral_optKernel_sq_Icc]
  refine MeasureTheory.continuousOn_of_dominated
    (μ := volume.restrict (Icc (-1 : ℝ) 1)) (bound := fun _ ↦ (1 : ℝ))
    (fun β hβ ↦ ((continuous_optKernel hβ).pow 2).aestronglyMeasurable)
    (fun β hβ ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow, sq_le_one_iff_abs_le_one, abs_abs]
      exact abs_optKernel_le_one (le_of_lt hβ) x)
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne) (ae_of_all _ fun x β₀ hβ₀ ↦ ?_)
  by_cases hx0 : x = 0
  · subst hx0; exact ((continuousOn_const (c := (1 : ℝ))).congr fun β hβ ↦ by
      rw [optKernel_zero hβ, one_pow]) β₀ hβ₀
  · by_cases hx1 : |x| ≤ 1
    · have hc : ContinuousOn (fun β : ℝ ↦ (1 - |x| ^ β) ^ 2) (Ioi 0) :=
        (continuousOn_const.sub (continuousOn_const.rpow continuousOn_id fun _ _ ↦
          Or.inl (abs_ne_zero.mpr hx0))).pow 2
      exact (hc.congr fun β _ ↦ by simp [optKernel_def, hx1]) β₀ hβ₀
    · exact ((continuousOn_const (c := (0 : ℝ))).congr fun β _ ↦ by
        simp [optKernel_def, hx1]) β₀ hβ₀

/-- Continuity of `β ↦ realL2Sq (optKernel β)` on `(0, 1]`. -/
theorem continuousOn_realL2Sq_optKernel :
    ContinuousOn (fun β ↦ realL2Sq (optKernel β)) (Ioc (0 : ℝ) 1) :=
  continuousOn_realL2Sq_optKernel_Ioi.mono Ioc_subset_Ioi_self

/-- Continuity of `(β, L) ↦ optConst β L` on `(0, 1] × (0, ∞)`. -/
theorem continuousOn_optConst :
    ContinuousOn (fun p : ℝ × ℝ ↦ optConst p.1 p.2) (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
  rw [show (fun p : ℝ × ℝ ↦ optConst p.1 p.2) = fun p : ℝ × ℝ ↦ ((4 * p.2 ^ (1 / p.1)) /
      ((2 * p.1 + 1) * realL2Sq (optKernel p.1))) ^ (p.1 / (2 * p.1 + 1)) from
    funext fun p ↦ optConst_def p.1 p.2]
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Ioc 0 1 ×ˢ Ioi 0) := continuous_fst.continuousOn
  have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Ioc 0 1 ×ˢ Ioi 0) := continuous_snd.continuousOn
  refine ContinuousOn.rpow
    ((continuousOn_const.mul (hsnd.rpow (continuousOn_const.div hfst fun _ hp ↦ hp.1.1.ne')
      fun _ hp ↦ Or.inl hp.2.ne')).div (((continuousOn_const.mul hfst).add continuousOn_const).mul
      (continuousOn_realL2Sq_optKernel.comp hfst fun _ hp ↦ hp.1))
      fun _ hp ↦ mul_ne_zero (by linarith [hp.1.1]) (realL2Sq_optKernel_pos hp.1.1).ne')
    (hfst.div ((continuousOn_const.mul hfst).add continuousOn_const)
      fun _ hp ↦ by linarith [hp.1.1])
    fun _ hp ↦ Or.inl (div_ne_zero (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hp.2 _).ne')
      (mul_ne_zero (by linarith [hp.1.1]) (realL2Sq_optKernel_pos hp.1.1).ne'))

/-- `optKernel β` minimizes the squared `L^2(ℝ)` norm over `HolderClass β 1` functions with
`1 ≤ ψ 0` for `0 < β ≤ 1`. -/
theorem isMinOn_realL2Sq_optKernel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {ψ : ℝ → ℝ}
    (hψ_mem : ψ ∈ HolderClass β 1) (hψ0 : 1 ≤ ψ 0) (hψ_int : Integrable (fun x ↦ (ψ x) ^ 2)) :
    realL2Sq (optKernel β) ≤ realL2Sq ψ := by
  simp only [mem_holderClass_iff, strictFloor_eq_zero hβ0 hβ1, Nat.cast_zero, sub_zero,
    iteratedDeriv_zero, Real.toNNReal_one] at hψ_mem
  have hint_opt : Integrable (fun x ↦ (optKernel β x) ^ 2) :=
    ((continuous_optKernel hβ0).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq (hasCompactSupport_optKernel β))
  rw [realL2Sq_def, realL2Sq_def]; refine MeasureTheory.integral_mono hint_opt hψ_int fun x ↦ ?_
  rw [optKernel_def]; split_ifs with hx
  · have hdist := hψ_mem.2.dist_le x 0
    rw [NNReal.coe_one, one_mul, Real.coe_toNNReal β hβ0.le, Real.dist_eq, Real.dist_eq,
      sub_zero] at hdist
    have hlow : 1 - |x| ^ β ≤ ψ x := by linarith [abs_sub_comm (ψ x) (ψ 0), le_abs_self (ψ 0 - ψ x)]
    exact sq_le_sq' (by linarith [sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg x) hx hβ0.le)]) hlow
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _

private theorem iteratedDeriv_eq_zero_of_eventually_zero {m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, f y = 0) : iteratedDeriv m f x = 0 := by
  induction m generalizing x with
  | zero => simpa [iteratedDeriv_zero] using hf.self_of_nhds
  | succ m ih =>
    rw [iteratedDeriv_succ]; obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp hf
    have hzero : iteratedDeriv m f =ᶠ[𝓝 x] 0 := eventually_nhds_iff.mpr
      ⟨U, fun y hy ↦ ih (eventually_nhds_iff.mpr ⟨U, hU_sub, hU_open, hy⟩), hU_open, hxU⟩
    rw [hzero.deriv_eq]; simp

/-- For every `β > 0`, there exists a smooth compactly supported kernel in `HolderClass β 1`
taking values in `[0, 1]` with `ψ 0 = 1`, `0 < ∫ x, ψ x`, and `0 < realL2Sq ψ`. -/
theorem exists_smooth_holderKernel {β : ℝ} (hβ : 0 < β) :
    ∃ ψ : ℝ → ℝ, ∃ R > 0, (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧ ψ 0 = 1 ∧
      Function.support ψ ⊆ Icc (-R) R ∧ ψ ∈ HolderClass β 1 ∧
      0 < ∫ x, ψ x ∧ 0 < realL2Sq ψ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let k : ℕ := strictFloor β; let α : ℝ := β - (k : ℝ)
  have hk_sub : α = β - ((Nat.ceil β : ℝ) - 1) := by
    simp [α, k, strictFloor_def, Nat.cast_sub (Nat.ceil_pos.mpr hβ)]
  have hα_pos : 0 < α := by linarith [Nat.ceil_lt_add_one hβ.le]
  have hα_le : α ≤ 1 := by linarith [Nat.le_ceil β]
  have hb_bd (m : ℕ) : ∃ M ≥ 0, ∀ x : ℝ, |iteratedDeriv m b x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (b.contDiff.continuous_iteratedDeriv m (mod_cast le_top)).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : |x| ≤ 2
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM x (abs_le.mp hx)) (le_max_left _ _)
    · rw [iteratedDeriv_eq_zero_of_eventually_zero (eventually_nhds_iff.mpr ⟨{y : ℝ | 1 < |y|},
        fun y hy ↦ b.zero_of_le_dist (by simpa [Real.dist_eq] using hy.le),
        isOpen_lt continuous_const continuous_abs, lt_of_le_of_lt (by norm_num) (not_le.mp hx)⟩),
        abs_zero]; exact le_max_right _ _
  obtain ⟨M₀, _, hM₀_bd⟩ := hb_bd k; obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := hb_bd (k + 1)
  let g : ℝ → ℝ := iteratedDeriv k b
  have hg_lip (u v : ℝ) : |g u - g v| ≤ M₁ * |u - v| := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ b.contDiff.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) x)
      (fun x _ ↦ by rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact hM₁_bd x)
      (mem_univ v) (mem_univ u)
  let C : ℝ := M₁ ^ α * (2 * M₀) ^ (1 - α); let R : ℝ := max 1 ((C + 1) ^ (1 / β))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ψ : ℝ → ℝ := fun x ↦ b (R⁻¹ * x)
  have hb0_one : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hsupp_ψ : Function.support ψ ⊆ Icc (-R) R := fun x hx ↦ by
    have hmem : R⁻¹ * x ∈ Function.support b := hx
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos (inv_pos.mpr hR_pos), inv_mul_lt_iff₀ hR_pos, mul_one] at hmem
    exact abs_le.mp hmem.le
  have hψ_cont : Continuous ψ := b.continuous.comp (continuous_const.mul continuous_id)
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_ψ
  refine ⟨ψ, R, hR_pos, fun _ ↦ b.nonneg, fun _ ↦ b.le_one, by simp [ψ, hb0_one],
    hsupp_ψ, ?_, integral_pos_of_continuous_hasCompactSupport hψ_cont hψ_supp
      (fun _ ↦ b.nonneg) (by simp [ψ, hb0_one]), ?_⟩
  · rw [mem_holderClass_iff]
    refine ⟨(b.contDiff.of_le (mod_cast le_top)).comp (contDiff_const.mul contDiff_id), ?_⟩
    rw [Real.toNNReal_one, ← holderOnWith_univ]; refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.coe_toNNReal α hα_pos.le, Real.dist_eq, Real.dist_eq]
    have hit : iteratedDeriv k ψ = fun z ↦ R⁻¹ ^ k * g (R⁻¹ * z) := by
      simpa [ψ, g] using iteratedDeriv_comp_const_mul (b.contDiff.of_le (mod_cast le_top)) R⁻¹
    rw [hit, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hR_pos.le) k)]
    have hinterp : |g (R⁻¹ * x) - g (R⁻¹ * y)| ≤ C * R⁻¹ ^ α * |x - y| ^ α := by
      set a := |g (R⁻¹ * x) - g (R⁻¹ * y)|
      by_cases ha : a = 0
      · rw [ha]; positivity
      · have h1 : a ≤ M₁ * R⁻¹ * |x - y| := (hg_lip _ _).trans_eq
          (by rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hR_pos)]; ring)
        have h2 : a ≤ 2 * M₀ :=
          (abs_sub _ _).trans (by linarith [hM₀_bd (R⁻¹ * x), hM₀_bd (R⁻¹ * y)])
        calc a = a ^ (α + (1 - α)) := by rw [add_sub_cancel, Real.rpow_one]
          _ = a ^ α * a ^ (1 - α) := Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm ha)) _ _
          _ ≤ (M₁ * R⁻¹ * |x - y|) ^ α * (2 * M₀) ^ (1 - α) := by gcongr
          _ = C * R⁻¹ ^ α * |x - y| ^ α := by
              rw [Real.mul_rpow (by positivity) (abs_nonneg _),
                Real.mul_rpow hM₁_nn (inv_nonneg.mpr hR_pos.le)]; dsimp [C]; ring
    have hR_pow : C * R⁻¹ ^ β ≤ 1 := by
      have hC_nn : 0 ≤ C := by positivity
      have hRp : C + 1 ≤ R ^ β := (by rw [← Real.rpow_mul (by linarith),
          one_div_mul_cancel hβ.ne', Real.rpow_one] : C + 1 = ((C + 1) ^ (1 / β)) ^ β).trans_le
        (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hβ.le)
      rw [Real.inv_rpow hR_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hR_pos β)]
      linarith
    have hpow_sum : R⁻¹ ^ (k : ℕ) * R⁻¹ ^ α = R⁻¹ ^ β := by
      rw [← Real.rpow_natCast R⁻¹ k, ← Real.rpow_add (inv_pos.mpr hR_pos)]; congr 1; dsimp [α]; ring
    calc R⁻¹ ^ k * |g (R⁻¹ * x) - g (R⁻¹ * y)|
        ≤ R⁻¹ ^ k * (C * R⁻¹ ^ α * |x - y| ^ α) := by gcongr
      _ = (C * R⁻¹ ^ β) * |x - y| ^ α := by rw [← hpow_sum]; ring
      _ ≤ |x - y| ^ α := mul_le_of_le_one_left (by positivity) hR_pow
  · rw [realL2Sq_def]
    exact integral_pos_of_continuous_hasCompactSupport (hψ_cont.pow 2)
      (hasCompactSupport_sq hψ_supp) (fun _ ↦ sq_nonneg _) (by simp [ψ, hb0_one])

/-! ### Basic properties of `lambdaCoeff`, `bigLambda`, and `semimetric` -/

/-- Continuity of an admissible kernel. -/
theorem IsAdmissibleKernel.continuous {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) : Continuous ψ :=
  let ⟨_, hβ0, _, hhold⟩ := (isAdmissibleKernel_iff.mp hψ).2.2.2.2.2; hhold.continuous hβ0

/-- Compact support of an admissible kernel. -/
theorem IsAdmissibleKernel.hasCompactSupport {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    HasCompactSupport ψ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (isAdmissibleKernel_iff.mp hψ).2.2.2.1

/-- Uniform bound `|ψ x| ≤ 1` for an admissible kernel. -/
theorem IsAdmissibleKernel.abs_le_one {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) (x : ℝ) :
    |ψ x| ≤ 1 := by
  rw [isAdmissibleKernel_iff] at hψ; exact abs_le.mpr ⟨by linarith [hψ.1 x], hψ.2.2.1 x⟩

private theorem sum_integral_gridCells {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : IntegrableOn f (Ioc (0 : ℝ) 1) volume) :
    ∑ k : Fin n, ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), f s =
      ∫ s in Ioc (0 : ℝ) 1, f s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let S : Fin n → Set ℝ := fun k ↦ Ioc (gridPoint n k) (gridPoint n (k + 1))
  have hS_disj : Pairwise (Disjoint on S) := fun j k hjk ↦ Set.disjoint_left.mpr fun s hsj hsk ↦ by
    have hgp {a b : ℕ} (h : a < b) : gridPoint n (a + 1) ≤ gridPoint n b := by
      rw [gridPoint_def, gridPoint_def]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hn_pos.le
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt <;>
      linarith [hsj.1, hsj.2, hsk.1, hsk.2, hgp hlt]
  have hS_union : (⋃ k : Fin n, S k) = Ioc (0 : ℝ) 1 := by
    refine Subset.antisymm (iUnion_subset fun k s hs ↦ ⟨lt_of_le_of_lt (by
      rw [gridPoint_def]; positivity) hs.1, hs.2.trans (by
      rw [gridPoint_def, div_le_one hn_pos]; exact Nat.cast_le.mpr k.isLt)⟩) fun s hs ↦ ?_
    have hns_pos : 0 < (n : ℝ) * s := mul_pos hn_pos hs.1
    have hk0_lt : Nat.ceil ((n : ℝ) * s) - 1 < n := by
      have := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left hs.2 hn_pos.le); omega
    refine mem_iUnion.mpr ⟨⟨Nat.ceil ((n : ℝ) * s) - 1, hk0_lt⟩, ?_, ?_⟩
    · rw [gridPoint_def, div_lt_iff₀ hn_pos, Nat.cast_sub (Nat.ceil_pos.mpr hns_pos),
        Nat.cast_one]; linarith [Nat.ceil_lt_add_one hns_pos.le]
    · rw [gridPoint_def, le_div_iff₀ hn_pos, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (Nat.ceil_pos.mpr hns_pos), Nat.cast_one, sub_add_cancel, mul_comm]
      exact Nat.le_ceil _
  rw [← hS_union, MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_Ioc) hS_disj
    (hS_union ▸ hf), tsum_fintype]

private theorem volume_real_gridCell {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    volume.real (Ioc (gridPoint n k) (gridPoint n (k + 1))) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : gridPoint n k ≤ gridPoint n (k + 1) := by
    rw [gridPoint_def, gridPoint_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hn_pos.le
  rw [Real.volume_real_Ioc_of_le hle, gridPoint_def, gridPoint_def]; push_cast; field_simp; ring

private theorem sq_mul_integral_gridCell_le {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (hf : IntegrableOn (fun s ↦ (f s) ^ 2) (Ioc (gridPoint n k) (gridPoint n (k + 1)))) :
    (√(n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), f s) ^ 2 ≤
      ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), (f s) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mul_pow, Real.sq_sqrt hn_pos.le]
  have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq f
    (Ioc (gridPoint n k) (gridPoint n (k + 1))) (measure_Ioc_lt_top (μ := volume)).ne hf
  rw [volume_real_gridCell hn k] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs hn_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul

/-- Small-cell bound `|lambdaCoeff ψ n t h k| ≤ 1 / √n` when `|ψ| ≤ 1` and `ψ` is measurable. -/
theorem abs_lambdaCoeff_le {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_bd : ∀ x, |ψ x| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (t h : ℝ) (k : Fin n) :
    |lambdaCoeff ψ n t h k| ≤ 1 / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hint : IntegrableOn (psiScale ψ t h) (Ioc (gridPoint n k) (gridPoint n (k + 1))) :=
    IntegrableOn.of_bound measure_Ioc_lt_top (by
      rw [psiScale_eq]
      exact (hψ_meas.comp ((measurable_id.sub_const t).div_const h)).aestronglyMeasurable)
      1 (ae_of_all _ fun s ↦ by rw [psiScale_def, Real.norm_eq_abs]; exact hψ_bd _)
  have hnorm : |∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), psiScale ψ t h s| ≤
      1 / (n : ℝ) := by
    rw [← Real.norm_eq_abs]; refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hle := MeasureTheory.setIntegral_mono_on hint.norm (integrableOn_Ioc_const _ _ 1)
      measurableSet_Ioc fun s _ ↦ by rw [psiScale_def, Real.norm_eq_abs]; exact hψ_bd _
    simpa [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_gridCell hn k] using hle
  rw [lambdaCoeff_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg n)).trans_eq ?_
  rw [mul_one_div, div_eq_div_iff hn_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]

/-- `lambdaCoeff ψ n t h k = 0` when `ψ` is supported in `[-1, 1]` and `(k/n, (k+1)/n)` is
disjoint from `(t - h, t + h)`. -/
theorem lambdaCoeff_eq_zero_of_disjoint {ψ : ℝ → ℝ} (hsupp : Function.support ψ ⊆ Icc (-1 : ℝ) 1)
    {n : ℕ} {t h : ℝ} (hh : 0 < h) (k : Fin n)
    (hdisj : gridPoint n (k + 1) ≤ t - h ∨ t + h ≤ gridPoint n k) :
    lambdaCoeff ψ n t h k = 0 := by
  rw [lambdaCoeff_def, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_, mul_zero]
  rw [psiScale_def]; by_contra hne
  have hmem := hsupp (Function.mem_support.mpr hne)
  rw [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh] at hmem
  rcases hdisj with hleft | hright <;> linarith [hs.1, hs.2]

/-- Nonnegativity `0 ≤ bigLambdaSq ψ n t h`. -/
theorem bigLambdaSq_nonneg (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) : 0 ≤ bigLambdaSq ψ n t h :=
  bigLambdaSq_def ψ n t h ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity `0 ≤ bigLambda ψ n t h`. -/
theorem bigLambda_nonneg (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) : 0 ≤ bigLambda ψ n t h :=
  bigLambda_def ψ n t h ▸ Real.sqrt_nonneg _

/-- Normalization upper bound `bigLambdaSq ψ n t h ≤ 1` whenever `|ψ| ≤ 1` and `ψ` is
measurable. -/
theorem bigLambdaSq_le_one {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_bd : ∀ x, |ψ x| ≤ 1)
    (n : ℕ) (t h : ℝ) : bigLambdaSq ψ n t h ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [bigLambdaSq_def]
  rw [bigLambdaSq_def]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne')])
  calc (lambdaCoeff ψ n t h k) ^ 2 = |lambdaCoeff ψ n t h k| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / √(n : ℝ)) ^ 2 := by gcongr; exact abs_lambdaCoeff_le hψ_meas hψ_bd hn_pos t h k
    _ = 1 / (n : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Normalization upper bound `bigLambda ψ n t h ≤ 1`. -/
theorem bigLambda_le_one {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_bd : ∀ x, |ψ x| ≤ 1)
    (n : ℕ) (t h : ℝ) : bigLambda ψ n t h ≤ 1 :=
  (bigLambda_def ψ n t h).symm ▸ Real.sqrt_le_one.mpr (bigLambdaSq_le_one hψ_meas hψ_bd n t h)

/-- Jensen bound `bigLambdaSq ψ n t h ≤ h * realL2Sq ψ` for continuous compactly supported `ψ`
and `h > 0`. -/
theorem bigLambdaSq_le_mul_realL2Sq {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    bigLambdaSq ψ n t h ≤ h * realL2Sq ψ := by
  have h1 : Integrable (fun s ↦ (ψ s) ^ 2) volume :=
    (hψ_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hψ_supp)
  have h2 : Integrable (fun s ↦ (ψ (s / h)) ^ 2) volume := by
    simpa [div_eq_mul_inv] using MeasureTheory.Integrable.comp_mul_right' h1 (inv_ne_zero hh.ne')
  have hsq_int : Integrable (fun s ↦ (psiScale ψ t h s) ^ 2) := by
    simpa [sub_eq_add_neg, add_div, psiScale_def] using h2.comp_sub_right t
  calc bigLambdaSq ψ n t h = ∑ k : Fin n, (lambdaCoeff ψ n t h k) ^ 2 := bigLambdaSq_def _ _ _ _
    _ ≤ ∑ k : Fin n, ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), (psiScale ψ t h s) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [lambdaCoeff_def]; exact sq_mul_integral_gridCell_le hn k hsq_int.integrableOn
    _ = ∫ s in Ioc (0 : ℝ) 1, (psiScale ψ t h s) ^ 2 :=
        sum_integral_gridCells hn hsq_int.integrableOn
    _ ≤ ∫ s : ℝ, (psiScale ψ t h s) ^ 2 :=
        MeasureTheory.setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    _ = h * realL2Sq ψ := integral_sq_psiScale t hh

private noncomputable def lambdaVec (ψ : ℝ → ℝ) (n : ℕ) (r : ℝ × ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ lambdaCoeff ψ n r.1 r.2 k)

private theorem norm_lambdaVec (ψ : ℝ → ℝ) (n : ℕ) (r : ℝ × ℝ) :
    ‖lambdaVec ψ n r‖ = bigLambda ψ n r.1 r.2 := by
  rw [EuclideanSpace.norm_eq, bigLambda_def, bigLambdaSq_def]; simp [lambdaVec, Real.norm_eq_abs]

private theorem norm_lambdaVec_sub (ψ : ℝ → ℝ) (n : ℕ) (p q : ℝ × ℝ) :
    ‖lambdaVec ψ n p - lambdaVec ψ n q‖ = semimetric ψ n p q := by
  rw [EuclideanSpace.norm_eq, semimetric_def, semimetricSq_def]; simp [lambdaVec, Real.norm_eq_abs]

/-- Reverse triangle inequality
`|bigLambda ψ n p.1 p.2 - bigLambda ψ n q.1 q.2| ≤ semimetric ψ n p q`. -/
theorem abs_sub_bigLambda_le_semimetric (ψ : ℝ → ℝ) (n : ℕ) (p q : ℝ × ℝ) :
    |bigLambda ψ n p.1 p.2 - bigLambda ψ n q.1 q.2| ≤ semimetric ψ n p q := by
  rw [← norm_lambdaVec, ← norm_lambdaVec, ← norm_lambdaVec_sub]; exact abs_norm_sub_norm_le _ _

/-- Nonnegativity of `semimetric`. -/
theorem semimetric_nonneg (ψ : ℝ → ℝ) (n : ℕ) (p q : ℝ × ℝ) : 0 ≤ semimetric ψ n p q :=
  semimetric_def ψ n p q ▸ Real.sqrt_nonneg _

/-- Reflexivity `semimetric ψ n p p = 0`. -/
@[simp]
theorem semimetric_self (ψ : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : semimetric ψ n p p = 0 := by
  simp [semimetric_def, semimetricSq_def]

/-- Symmetry `semimetric ψ n p q = semimetric ψ n q p`. -/
theorem semimetric_symm (ψ : ℝ → ℝ) (n : ℕ) (p q : ℝ × ℝ) :
    semimetric ψ n p q = semimetric ψ n q p := by
  rw [semimetric_def, semimetric_def, semimetricSq_def, semimetricSq_def]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ sub_sq_comm _ _

/-- Triangle inequality for `semimetric`. -/
theorem semimetric_triangle (ψ : ℝ → ℝ) (n : ℕ) (p q r : ℝ × ℝ) :
    semimetric ψ n p r ≤ semimetric ψ n p q + semimetric ψ n q r := by
  rw [← norm_lambdaVec_sub, ← norm_lambdaVec_sub, ← norm_lambdaVec_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Continuity of `(t, h) ↦ lambdaCoeff ψ n t h k` on `ℝ × (0, ∞)` for continuous `ψ`. -/
theorem continuousOn_lambdaCoeff {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ) (k : Fin n) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lambdaCoeff ψ n p.1 p.2 k) (univ ×ˢ Ioi (0 : ℝ)) := by
  rw [show (fun p : ℝ × ℝ ↦ lambdaCoeff ψ n p.1 p.2 k) = fun p : ℝ × ℝ ↦
      √(n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), psiScale ψ p.1 p.2 s from
    funext fun p ↦ lambdaCoeff_def ψ n p.1 p.2 k]
  refine continuousOn_const.mul fun ⟨t₀, h₀⟩ hp₀ ↦ ?_
  have hh₀ : 0 < h₀ := hp₀.2
  let K : Set (ℝ × ℝ) := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (h₀ / 2) (h₀ + 1)
  have hmap_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ |psiScale ψ q.1.1 q.1.2 q.2|)
      (K ×ˢ Icc (gridPoint n k) (gridPoint n (k + 1))) := by
    simp_rw [psiScale_def]
    exact (hψ.continuousOn.comp ((continuousOn_snd.sub (continuous_fst.comp
      continuous_fst).continuousOn).div (continuous_snd.comp continuous_fst).continuousOn
      fun q hq ↦ by have : h₀ / 2 ≤ q.1.2 := hq.1.2.1; change q.1.2 ≠ 0; linarith)
      (mapsTo_univ _ _)).abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
    isCompact_Icc).exists_bound_of_continuousOn hmap_cont
  have hU : ∀ᶠ p in 𝓝[univ ×ˢ Ioi (0 : ℝ)] (t₀, h₀),
      p ∈ Ioo (t₀ - 1) (t₀ + 1) ×ˢ Ioo (h₀ / 2) (h₀ + 1) :=
    Filter.eventually_mem_set.mpr (nhdsWithin_le_nhds (prod_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds (by linarith) (by linarith))))
  refine MeasureTheory.continuousWithinAt_of_dominated
    (μ := volume.restrict (Ioc (gridPoint n k) (gridPoint n (k + 1)))) (bound := fun _ ↦ max M 0)
    (hU.mono fun p _ ↦ (continuous_psiScale hψ p.1 p.2).aestronglyMeasurable)
    (hU.mono fun p hp ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ by
      have hbd := (hM (p, s) ⟨⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩,
        Ioc_subset_Icc_self hs⟩).trans (le_max_left M 0)
      rw [Real.norm_eq_abs, abs_abs] at hbd; rw [Real.norm_eq_abs]; exact hbd))
    (integrableOn_Ioc_const _ _ (max M 0)) (ae_of_all _ fun s ↦ by
      simp_rw [psiScale_def]
      exact hψ.continuousAt.continuousWithinAt.comp
        ((continuousWithinAt_const.sub continuousWithinAt_fst).div continuousWithinAt_snd hh₀.ne')
        (mapsTo_univ _ _))

/-- Continuity of `(t, h) ↦ bigLambdaSq ψ n t h` on `ℝ × (0, ∞)`. -/
theorem continuousOn_bigLambdaSq {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bigLambdaSq ψ n p.1 p.2) (univ ×ˢ Ioi (0 : ℝ)) := by
  rw [show (fun p : ℝ × ℝ ↦ bigLambdaSq ψ n p.1 p.2) =
      fun p ↦ ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k) ^ 2 from
    funext fun p ↦ bigLambdaSq_def ψ n p.1 p.2]
  exact continuousOn_finset_sum_apply Finset.univ fun k _ ↦ (continuousOn_lambdaCoeff hψ n k).pow 2

/-- Continuity of `(t, h) ↦ bigLambda ψ n t h` on `ℝ × (0, ∞)`. -/
theorem continuousOn_bigLambda {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bigLambda ψ n p.1 p.2) (univ ×ˢ Ioi (0 : ℝ)) := by
  rw [show (fun p : ℝ × ℝ ↦ bigLambda ψ n p.1 p.2) = fun p ↦ √(bigLambdaSq ψ n p.1 p.2) from
    funext fun p ↦ bigLambda_def ψ n p.1 p.2]
  exact (continuousOn_bigLambdaSq hψ n).sqrt

/-! ### Lower bounds on `bigLambda` (Lemma 4.3, `lemma:sigmageq`) -/

private def kernelHalfWidth (ψ : ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ ∀ x ∈ Icc (-r) r, 1 / 2 ≤ ψ x}

/-- Scale threshold `K_ψ = 3 / c_ψ` for an admissible kernel `ψ`. -/
def kernelScaleConst (ψ : ℝ → ℝ) : ℝ := 3 / kernelHalfWidth ψ

private lemma kernelScaleConst_def (ψ : ℝ → ℝ) : kernelScaleConst ψ = 3 / kernelHalfWidth ψ := (rfl)

/-- Lower constant `C(ψ) = c_ψ / 3` for `bigLambdaSq ψ n t h ≥ C(ψ) * h`. -/
def kernelLowerConst (ψ : ℝ → ℝ) : ℝ := kernelHalfWidth ψ / 3

private lemma kernelLowerConst_def (ψ : ℝ → ℝ) : kernelLowerConst ψ = kernelHalfWidth ψ / 3 := (rfl)

private theorem kernelHalfWidth_bounds {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    0 < kernelHalfWidth ψ ∧ kernelHalfWidth ψ ≤ 1 ∧
      ∀ x ∈ Icc (-kernelHalfWidth ψ) (kernelHalfWidth ψ), 1 / 2 ≤ ψ x := by
  have hψ' := isAdmissibleKernel_iff.mp hψ; obtain ⟨β, hβ0, _, hhold⟩ := hψ'.2.2.2.2.2
  let c₀ : ℝ := (1 / 2 : ℝ) ^ (1 / (β : ℝ))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ ∀ x ∈ Icc (-r) r, 1 / 2 ≤ ψ x}
  have hc₀_mem : c₀ ∈ S := ⟨hc₀_pos.le,
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity), fun x hx ↦ by
      have hdist := hhold.dist_le x 0
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_zero, hψ'.2.1] at hdist
      have hpow := Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) β.coe_nonneg
      have hc₀_pow : c₀ ^ (β : ℝ) = 1 / 2 := by
        dsimp [c₀]; rw [← Real.rpow_mul (by norm_num),
          one_div_mul_cancel (NNReal.coe_pos.mpr hβ0).ne', Real.rpow_one]
      linarith [le_abs_self (1 - ψ x), abs_sub_comm 1 (ψ x)]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hr ↦ hr.2.1⟩
  have hw_pos : 0 < kernelHalfWidth ψ := lt_of_lt_of_le hc₀_pos (le_csSup hS_bdd hc₀_mem)
  refine ⟨hw_pos, csSup_le ⟨c₀, hc₀_mem⟩ fun _ hr ↦ hr.2.1, fun x hx ↦ ?_⟩
  rw [← closure_Ioo (by linarith : -kernelHalfWidth ψ ≠ kernelHalfWidth ψ)] at hx
  exact (isClosed_le continuous_const (hhold.continuous hβ0)).closure_subset_iff.mpr
    (fun y hy ↦ let ⟨r, hrS, hxr⟩ := (lt_csSup_iff hS_bdd ⟨c₀, hc₀_mem⟩).mp (abs_lt.mpr hy)
      hrS.2.2 y (abs_le.mp hxr.le)) hx

/-- Positivity of `kernelScaleConst ψ` for admissible `ψ`. -/
theorem kernelScaleConst_pos {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) : 0 < kernelScaleConst ψ :=
  kernelScaleConst_def ψ ▸ div_pos (by norm_num) (kernelHalfWidth_bounds hψ).1

/-- Positivity of `kernelLowerConst ψ` for admissible `ψ`. -/
theorem kernelLowerConst_pos {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) : 0 < kernelLowerConst ψ :=
  kernelLowerConst_def ψ ▸ div_pos (kernelHalfWidth_bounds hψ).1 (by norm_num)

private theorem bigLambdaSq_ge_half_sub {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {n : ℕ}
    {t h : ℝ} (hn : 1 ≤ n) (hh : 0 < h) (ht : t ∈ Icc h (1 - h)) :
    (kernelHalfWidth ψ * h - 1 / (n : ℝ)) / 2 ≤ bigLambdaSq ψ n t h := by
  obtain ⟨hw_pos, hw_le, hw_mem⟩ := kernelHalfWidth_bounds hψ
  let c : ℝ := kernelHalfWidth ψ; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k0 : ℕ := Nat.ceil ((n : ℝ) * (t - c * h)); let k1 : ℕ := Nat.floor ((n : ℝ) * (t + c * h))
  have hch : c * h ≤ h := mul_le_of_le_one_left hh.le hw_le
  have hleft_nn : 0 ≤ (n : ℝ) * (t - c * h) := mul_nonneg hn_pos.le (by linarith [ht.1])
  have hright_nn : 0 ≤ (n : ℝ) * (t + c * h) :=
    mul_nonneg hn_pos.le (by linarith [ht.1, mul_nonneg hw_pos.le hh.le])
  have hk1_le : k1 ≤ n := Nat.floor_le_of_le (by
    exact_mod_cast (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t + c * h ≤ 1)
      hn_pos.le).trans_eq (mul_one _))
  have hcell_ge : ∀ k ∈ Finset.Ico k0 k1, ∃ hk : k < n,
      1 / (4 * (n : ℝ)) ≤ (lambdaCoeff ψ n t h ⟨k, hk⟩) ^ 2 := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk; have hk_lt : k < n := lt_of_lt_of_le hk.2 hk1_le; refine ⟨hk_lt, ?_⟩
    have hlow : t - c * h ≤ gridPoint n k := by
      rw [gridPoint_def, le_div_iff₀ hn_pos, mul_comm]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hk.1)
    have hup : gridPoint n (k + 1) ≤ t + c * h := by
      rw [gridPoint_def, div_le_iff₀ hn_pos, mul_comm]
      exact (Nat.cast_le.mpr hk.2).trans (Nat.floor_le hright_nn)
    have hint_ge : (1 / 2 : ℝ) * (1 / (n : ℝ)) ≤
        ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), psiScale ψ t h s := by
      have hconst := MeasureTheory.setIntegral_mono_on
        (integrableOn_Ioc_const (gridPoint n k) (gridPoint n (k + 1)) (1 / 2))
        (continuous_psiScale hψ.continuous t h).integrableOn_Ioc measurableSet_Ioc fun s hs ↦ by
          rw [psiScale_def]; exact hw_mem _ ⟨by rw [le_div_iff₀ hh]; linarith [hs.1],
            by rw [div_le_iff₀ hh]; linarith [hs.2]⟩
      rwa [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_gridCell hn k, mul_comm]
        at hconst
    have hlam_ge : 1 / (2 * √(n : ℝ)) ≤ lambdaCoeff ψ n t h ⟨k, hk_lt⟩ := by
      rw [lambdaCoeff_def]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hint_ge (Real.sqrt_nonneg n))
      field_simp; rw [Real.sq_sqrt hn_pos.le]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hlam_ge 2)
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
  let S_fin : Finset (Fin n) := (Finset.Ico k0 k1).attach.map
    ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hk1_le⟩,
      fun _ _ hxy ↦ Subtype.ext (Fin.mk.inj hxy)⟩
  have hcard_ge : 2 * (n : ℝ) * c * h - 2 ≤ (S_fin.card : ℝ) := by
    rw [show S_fin.card = (Finset.Ico k0 k1).card by simp [S_fin], Nat.card_Ico]
    have hk1_gt := Nat.lt_floor_add_one ((n : ℝ) * (t + c * h))
    have hk0_lt := Nat.ceil_lt_add_one hleft_nn
    by_cases hk01 : k0 ≤ k1
    · rw [Nat.cast_sub hk01]; linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk01), Nat.cast_zero]
      have hk_le : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hk01
      linarith [(by ring : 2 * (n : ℝ) * c * h = (n : ℝ) * (t + c * h) - (n : ℝ) * (t - c * h))]
  have hsum_ge : (S_fin.card : ℝ) * (1 / (4 * (n : ℝ))) ≤ bigLambdaSq ψ n t h := by
    have h1 : (S_fin.card : ℝ) * (1 / (4 * (n : ℝ))) ≤
        ∑ k ∈ S_fin, (lambdaCoeff ψ n t h k) ^ 2 := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum S_fin _ (1 / (4 * (n : ℝ))) fun k hk ↦ by
        rcases Finset.mem_map.mp hk with ⟨⟨m, hm⟩, _, rfl⟩; exact (hcell_ge m hm).2
    rw [bigLambdaSq_def]
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ sq_nonneg _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hcard_ge (by positivity)).trans hsum_ge)
  exact le_of_eq (by field_simp; ring)

/-- Bandwidth lower bound `kernelLowerConst ψ * h ≤ bigLambdaSq ψ n t h` on
`indexSet n (kernelScaleConst ψ)`. -/
theorem bigLambdaSq_ge_mul_h {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {n : ℕ} {t h : ℝ}
    (hp : (t, h) ∈ indexSet n (kernelScaleConst ψ)) :
    kernelLowerConst ψ * h ≤ bigLambdaSq ψ n t h := by
  simp only [mem_indexSet_iff] at hp; rcases hp with ⟨hn, ⟨hh_low, _⟩, ht⟩
  have hh_pos := lt_of_lt_of_le (div_pos (kernelScaleConst_pos hψ) (Nat.cast_pos.mpr hn)) hh_low
  have hw_pos := (kernelHalfWidth_bounds hψ).1
  have hh' : (3 / kernelHalfWidth ψ) / (n : ℝ) ≤ h := by simpa [kernelScaleConst_def] using hh_low
  have hinv_le : 1 / (n : ℝ) ≤ (kernelHalfWidth ψ / 3) * h :=
    (by field_simp : 1 / (n : ℝ) = (kernelHalfWidth ψ / 3) *
      ((3 / kernelHalfWidth ψ) / (n : ℝ))).trans_le (mul_le_mul_of_nonneg_left hh' (by positivity))
  rw [kernelLowerConst_def]; linarith [bigLambdaSq_ge_half_sub hψ hn hh_pos ht]

/-- Lower bound `1 / n ≤ bigLambdaSq ψ n t h` on `indexSet n (kernelScaleConst ψ)`. -/
theorem bigLambdaSq_ge_inv_n {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {n : ℕ} {t h : ℝ}
    (hp : (t, h) ∈ indexSet n (kernelScaleConst ψ)) :
    1 / (n : ℝ) ≤ bigLambdaSq ψ n t h := by
  have hp' := mem_indexSet_iff.mp hp; have hw_pos := (kernelHalfWidth_bounds hψ).1
  have hh' : (3 / kernelHalfWidth ψ) / (n : ℝ) ≤ h := by
    simpa [kernelScaleConst_def] using hp'.2.1.1
  calc 1 / (n : ℝ) = kernelLowerConst ψ * ((3 / kernelHalfWidth ψ) / (n : ℝ)) := by
        rw [kernelLowerConst_def]; field_simp
    _ ≤ kernelLowerConst ψ * h := mul_le_mul_of_nonneg_left hh' (kernelLowerConst_pos hψ).le
    _ ≤ bigLambdaSq ψ n t h := bigLambdaSq_ge_mul_h hψ hp

/-- Lower bound `1 / n ≤ bigLambda ψ n t h` on `indexSet n (kernelScaleConst ψ)`. -/
theorem bigLambda_ge_inv_n {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {n : ℕ} {t h : ℝ}
    (hp : (t, h) ∈ indexSet n (kernelScaleConst ψ)) :
    1 / (n : ℝ) ≤ bigLambda ψ n t h := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (mem_indexSet_iff.mp hp).1
  have hsq : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  rw [bigLambda_def]; exact Real.le_sqrt_of_sq_le (hsq.trans (bigLambdaSq_ge_inv_n hψ hp))

/-- Strict positivity `0 < bigLambda ψ n t h` on `indexSet n (kernelScaleConst ψ)`. -/
theorem bigLambda_pos_of_mem_indexSet {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {n : ℕ} {t h : ℝ}
    (hp : (t, h) ∈ indexSet n (kernelScaleConst ψ)) : 0 < bigLambda ψ n t h :=
  lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr (mem_indexSet_iff.mp hp).1))
    (bigLambda_ge_inv_n hψ hp)

/-! ### Rational density, measurability, and Remark 2.2 -/

/-- Rational points inside `indexSet n K`. -/
def ratIndexSet (n : ℕ) (K : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ indexSet n K | ∃ q : ℚ × ℚ, p = ((q.1 : ℝ), (q.2 : ℝ))}

lemma ratIndexSet_def (n : ℕ) (K : ℝ) :
    ratIndexSet n K = {p ∈ indexSet n K | ∃ q : ℚ × ℚ, p = ((q.1 : ℝ), (q.2 : ℝ))} := (rfl)

/-- Nonemptiness of `indexSet n K` when `1 ≤ n` and `2 * K < n`. -/
theorem indexSet_nonempty {n : ℕ} {K : ℝ} (hn : 1 ≤ n) (hK : 2 * K < (n : ℝ)) :
    (indexSet n K).Nonempty := by
  have hmax : max (K / (n : ℝ)) 0 < 1 / 2 :=
    max_lt ((div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num)).mpr (by linarith)) (by norm_num)
  exact ⟨(1 / 2, max (K / (n : ℝ)) 0),
    mem_indexSet_iff.mpr ⟨hn, ⟨le_max_left _ _, hmax⟩, hmax.le, by linarith⟩⟩

/-- Every point of `indexSet n K` lies in the closure of `ratIndexSet n K`. -/
theorem indexSet_subset_closure_ratIndexSet (n : ℕ) (K : ℝ) :
    indexSet n K ⊆ closure (ratIndexSet n K) := by
  rintro ⟨t, h⟩ hp; rcases mem_indexSet_iff.mp hp with ⟨hn, ⟨hh_low, hh_high⟩, ⟨ht_low, ht_high⟩⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨q2, hq2_low, hq2_high⟩ := exists_rat_btwn (lt_min hh_high (by linarith : h < h + ε / 2))
  have hq2_lt : (q2 : ℝ) < 1 / 2 := hq2_high.trans_le (min_le_left _ _)
  have hq2_eps : (q2 : ℝ) < h + ε / 2 := hq2_high.trans_le (min_le_right _ _)
  obtain ⟨q1, hq1_low, hq1_high⟩ := exists_rat_btwn (max_lt (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith)) : max (q2 : ℝ) (t - ε) < min (1 - (q2 : ℝ)) (t + ε))
  refine ⟨((q1 : ℝ), (q2 : ℝ)), ⟨mem_indexSet_iff.mpr ⟨hn, ⟨hh_low.trans hq2_low.le, hq2_lt⟩,
    (le_max_left _ _).trans hq1_low.le, hq1_high.le.trans (min_le_left _ _)⟩,
    ⟨(q1, q2), rfl⟩⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt, Real.dist_eq, abs_lt]
  have ht1 := (le_max_right (q2 : ℝ) (t - ε)).trans_lt hq1_low
  have ht2 := hq1_high.trans_le (min_le_right (1 - (q2 : ℝ)) (t + ε))
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Density of `ratIndexSet n K` in `indexSet n K`. -/
theorem dense_rat_indexSet (n : ℕ) (K : ℝ) :
    Dense (Subtype.val ⁻¹' ratIndexSet n K : Set (indexSet n K)) := by
  rw [dense_iff_closure_eq]; ext ⟨p, hp⟩; simp only [mem_univ, iff_true]
  rw [Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image,
    (Subtype.image_preimage_coe (indexSet n K) (ratIndexSet n K)).trans
      (inter_eq_right.mpr fun _ hq ↦ hq.1)]
  exact indexSet_subset_closure_ratIndexSet n K hp

private noncomputable def localStatBound (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  (1 / √2) * √(∑ k : Fin n, ((n : ℝ) * (discreteIncrement z k) ^ 2 - cSq) ^ 2) / |cSq|

private theorem abs_localStat_le (ψ : ℝ → ℝ) (n : ℕ) (t h cSq : ℝ) (z : Fin (n + 1) → ℝ) :
    |localStat ψ n t h cSq z| ≤ localStatBound n cSq z := by
  rw [localStat_def]
  by_cases hden : cSq * bigLambda ψ n t h = 0
  · rw [hden, div_zero, abs_zero]; dsimp [localStatBound]; positivity
  · have hcSq := left_ne_zero_of_mul hden
    have hlam_pos := lt_of_le_of_ne (bigLambda_nonneg ψ n t h) (Ne.symm (right_ne_zero_of_mul hden))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ lambdaCoeff ψ n t h k)
      (fun k ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 - cSq)
    rw [← bigLambdaSq_def] at hcs
    have hsum_abs : |∑ k : Fin n, lambdaCoeff ψ n t h k *
        ((n : ℝ) * (discreteIncrement z k) ^ 2 - cSq)| ≤ bigLambda ψ n t h *
        √(∑ k : Fin n, ((n : ℝ) * (discreteIncrement z k) ^ 2 - cSq) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, bigLambda_def, ← Real.sqrt_mul (bigLambdaSq_nonneg ψ n t h)]
      exact Real.sqrt_le_sqrt hcs
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2), abs_mul,
      abs_of_pos hlam_pos]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_abs (by positivity))
      (by positivity)).trans_eq (by dsimp [localStatBound]; field_simp [hlam_pos.ne', hcSq])

/-- Upper boundedness of `localCorrectedStat` on `indexSet n K` when `|ψ| ≤ 1` and `ψ` is
measurable. -/
theorem bddAbove_localCorrectedStat {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ x, |ψ x| ≤ 1) (K : ℝ) (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ) :
    BddAbove ((fun p : ℝ × ℝ ↦ localCorrectedStat ψ n p.1 p.2 cSq z) '' indexSet n K) := by
  refine ⟨localStatBound n cSq z, ?_⟩
  rintro _ ⟨p, _, rfl⟩; dsimp only; rw [localCorrectedStat_def]
  have hlog_nn : 0 ≤ 2 * Real.log (1 / bigLambda ψ n p.1 p.2) := by
    rcases eq_or_lt_of_le (bigLambda_nonneg ψ n p.1 p.2) with h0 | hpos
    · rw [← h0, div_zero, Real.log_zero, mul_zero]
    · exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hpos).mpr
        (bigLambda_le_one hψ_meas hψ_bd n p.1 p.2)))
  have hcorr_nn : 0 ≤ corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2))
      (bigLambda ψ n p.1 p.2) := by
    rw [corrTerm_def]; have : 0 < max (1 : ℝ) (√(n : ℝ) * bigLambda ψ n p.1 p.2) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _); positivity
  linarith [abs_localStat_le ψ n p.1 p.2 cSq z]

private theorem measurable_sSup_image_indexSet {K : ℝ} {n : ℕ}
    (F : ℝ × ℝ → (Fin (n + 1) → ℝ) → ℝ) (hF_meas : ∀ p ∈ indexSet n K, Measurable (F p))
    (hF_cont : ∀ z, ContinuousOn (fun p ↦ F p z) (indexSet n K))
    (hF_bdd : ∀ z, BddAbove ((fun p ↦ F p z) '' indexSet n K)) :
    Measurable (fun z ↦ sSup ((fun p ↦ F p z) '' indexSet n K)) := by
  by_cases hne : (indexSet n K).Nonempty
  · have hD_sub : ratIndexSet n K ⊆ indexSet n K := fun _ hp ↦ hp.1
    have hcl := indexSet_subset_closure_ratIndexSet n K
    have hD_ne : (ratIndexSet n K).Nonempty := by
      obtain ⟨q, hq, _⟩ := Metric.mem_closure_iff.mp (hcl hne.some_mem) 1 zero_lt_one
      exact ⟨q, hq⟩
    let Q := {q : ℚ × ℚ // ((q.1 : ℝ), (q.2 : ℝ)) ∈ indexSet n K}
    let toPt : Q → ℝ × ℝ := fun q ↦ ((q.1.1 : ℝ), (q.1.2 : ℝ))
    have hrange : range toPt = ratIndexSet n K := by
      ext p; simp only [mem_range, ratIndexSet_def, mem_sep_iff]
      exact ⟨by rintro ⟨⟨q, hq⟩, rfl⟩; exact ⟨hq, q, rfl⟩,
        by rintro ⟨hp, q, rfl⟩; exact ⟨⟨q, hp⟩, rfl⟩⟩
    have heq : (fun z ↦ sSup ((fun p ↦ F p z) '' indexSet n K)) =
        fun z ↦ ⨆ q : Q, F (toPt q) z := by
      ext z; have hle1 := csSup_le_csSup (hF_bdd z) (hD_ne.image _) (image_mono hD_sub)
      have hle2 : sSup ((fun p ↦ F p z) '' indexSet n K) ≤
          sSup ((fun p ↦ F p z) '' ratIndexSet n K) := by
        refine csSup_le (hne.image _) ?_; rintro _ ⟨p, hp, rfl⟩
        have hnb : (𝓝[ratIndexSet n K] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl hp)
        refine le_of_tendsto ((hF_cont z p hp).mono_left (nhdsWithin_mono p hD_sub)) ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact le_csSup ((hF_bdd z).mono (image_mono hD_sub)) ⟨r, hr, rfl⟩
      rw [le_antisymm hle2 hle1, ← hrange, ← range_comp]; rfl
    rw [heq]; exact Measurable.iSup fun q ↦ hF_meas (toPt q) q.2
  · simp [not_nonempty_iff_eq_empty.mp hne, measurable_const]

private theorem measurable_estConstVarSq (n : ℕ) : Measurable (estConstVarSq n) := by
  rw [show estConstVarSq n = fun z ↦ ∑ k : Fin n, (z k.succ - z k.castSucc) ^ 2 from
    funext fun z ↦ by simp only [estConstVarSq_def, discreteIncrement_def]]
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k.succ).sub (measurable_pi_apply k.castSucc)).pow_const 2

private theorem measurable_localStat (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ)
    (cSq : (Fin (n + 1) → ℝ) → ℝ) (hcSq : Measurable cSq) :
    Measurable (fun z ↦ localStat ψ n t h (cSq z) z) := by
  rw [show (fun z ↦ localStat ψ n t h (cSq z) z) = fun z ↦ ((1 / √2) * ∑ k : Fin n,
      lambdaCoeff ψ n t h k * ((n : ℝ) * (z k.succ - z k.castSucc) ^ 2 - cSq z)) /
        (cSq z * bigLambda ψ n t h) from
    funext fun z ↦ by simp only [localStat_def, discreteIncrement_def]]
  exact (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
    ((measurable_const.mul (((measurable_pi_apply k.succ).sub
      (measurable_pi_apply k.castSucc)).pow_const 2)).sub hcSq))).div (hcSq.mul measurable_const)

private theorem indexSet_subset_Ioi {K : ℝ} (hK : 0 < K) (n : ℕ) :
    indexSet n K ⊆ univ ×ˢ Ioi (0 : ℝ) := by
  rintro ⟨t, h⟩ hp; rcases mem_indexSet_iff.mp hp with ⟨hn, ⟨hh_low, _⟩, _⟩
  exact ⟨mem_univ _, lt_of_lt_of_le (div_pos hK (Nat.cast_pos.mpr hn)) hh_low⟩

private theorem continuousOn_localStat_indexSet {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {K : ℝ} (hK : 0 < K) (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ)
    (hpos : ∀ p ∈ indexSet n K, 0 < bigLambda ψ n p.1 p.2) :
    ContinuousOn (fun p : ℝ × ℝ ↦ localStat ψ n p.1 p.2 cSq z) (indexSet n K) := by
  rw [show (fun p : ℝ × ℝ ↦ localStat ψ n p.1 p.2 cSq z) = fun p ↦ ((1 / √2) * ∑ k : Fin n,
      lambdaCoeff ψ n p.1 p.2 k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - cSq)) /
        (cSq * bigLambda ψ n p.1 p.2) from funext fun p ↦ localStat_def ψ n p.1 p.2 cSq z]
  by_cases hcSq : cSq = 0
  · subst hcSq; exact (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by simp
  · refine (continuousOn_const.mul (continuousOn_finset_sum_apply Finset.univ fun k _ ↦
      ((continuousOn_lambdaCoeff hψ n k).mono (indexSet_subset_Ioi hK n)).mul
        continuousOn_const)).div
      (continuousOn_const.mul ((continuousOn_bigLambda hψ n).mono (indexSet_subset_Ioi hK n)))
      fun p hp ↦ mul_ne_zero hcSq (hpos p hp).ne'

private theorem continuousOn_localCorrectedStat_indexSet {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {K : ℝ} (hK : 0 < K) (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ)
    (hpos : ∀ p ∈ indexSet n K, 0 < bigLambda ψ n p.1 p.2) :
    ContinuousOn (fun p : ℝ × ℝ ↦ localCorrectedStat ψ n p.1 p.2 cSq z) (indexSet n K) := by
  rw [show (fun p : ℝ × ℝ ↦ localCorrectedStat ψ n p.1 p.2 cSq z) = fun p ↦
      |localStat ψ n p.1 p.2 cSq z| - (√(2 * (2 * Real.log (1 / bigLambda ψ n p.1 p.2))) +
        (2 * (2 * Real.log (1 / bigLambda ψ n p.1 p.2))) /
          max 1 (√(n : ℝ) * bigLambda ψ n p.1 p.2)) from
    funext fun p ↦ by rw [localCorrectedStat_def, corrTerm_def]]
  have hlam := (continuousOn_bigLambda hψ n).mono (indexSet_subset_Ioi hK n)
  have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * Real.log (1 / bigLambda ψ n p.1 p.2))
      (indexSet n K) := continuousOn_const.mul (ContinuousOn.log
    (continuousOn_const.div hlam fun p hp ↦ (hpos p hp).ne')
    fun p hp ↦ one_div_ne_zero (hpos p hp).ne')
  refine (continuousOn_localStat_indexSet hψ hK n cSq z hpos).abs.sub
    ((continuousOn_const.mul hlog).sqrt.add ((continuousOn_const.mul hlog).div
      (continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuousOn_const.mul hlam)))
      fun _ _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))

private theorem measurable_sup_localCorrectedStat {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bd : ∀ x, |ψ x| ≤ 1) {K : ℝ} (hK : 0 < K) (n : ℕ)
    (cSq : (Fin (n + 1) → ℝ) → ℝ) (hcSq : Measurable cSq)
    (hpos : ∀ p ∈ indexSet n K, 0 < bigLambda ψ n p.1 p.2) :
    Measurable (fun z ↦
      sSup ((fun p : ℝ × ℝ ↦ localCorrectedStat ψ n p.1 p.2 (cSq z) z) '' indexSet n K)) := by
  refine measurable_sSup_image_indexSet _ (fun p _ ↦ ?_)
    (fun z ↦ continuousOn_localCorrectedStat_indexSet hψ_cont hK n (cSq z) z hpos)
    (fun z ↦ bddAbove_localCorrectedStat hψ_cont.measurable hψ_bd K n (cSq z) z)
  rw [show (fun z ↦ localCorrectedStat ψ n p.1 p.2 (cSq z) z) = fun z ↦
      |localStat ψ n p.1 p.2 (cSq z) z| - corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2))
        (bigLambda ψ n p.1 p.2) from funext fun z ↦ localCorrectedStat_def _ _ _ _ _ _]
  exact (continuous_abs.measurable.comp (measurable_localStat ψ n p.1 p.2 cSq hcSq)).sub
    measurable_const

/-- Measurability of `multiscaleStat ψ K n` on `Fin (n + 1) → ℝ`. -/
theorem measurable_multiscaleStat {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bd : ∀ x, |ψ x| ≤ 1) {K : ℝ} (hK : 0 < K) (n : ℕ)
    (hpos : ∀ p ∈ indexSet n K, 0 < bigLambda ψ n p.1 p.2) :
    Measurable (multiscaleStat ψ K n) := by
  rw [show multiscaleStat ψ K n = fun z ↦ sSup ((fun p ↦ localCorrectedStat ψ n p.1 p.2
      (estConstVarSq n z) z) '' indexSet n K) from funext fun z ↦ multiscaleStat_def ψ K n z]
  exact measurable_sup_localCorrectedStat hψ_cont hψ_bd hK n _ (measurable_estConstVarSq n) hpos

/-- Measurability of `multiscaleStatKnown ψ K n cSq` on `Fin (n + 1) → ℝ`. -/
theorem measurable_multiscaleStatKnown {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bd : ∀ x, |ψ x| ≤ 1) {K : ℝ} (hK : 0 < K) (n : ℕ) (cSq : ℝ)
    (hpos : ∀ p ∈ indexSet n K, 0 < bigLambda ψ n p.1 p.2) :
    Measurable (multiscaleStatKnown ψ K n cSq) := by
  rw [show multiscaleStatKnown ψ K n cSq = fun z ↦ sSup ((fun p ↦ localCorrectedStat ψ n p.1 p.2
      cSq z) '' indexSet n K) from funext fun z ↦ multiscaleStatKnown_def ψ K n cSq z]
  exact measurable_sup_localCorrectedStat hψ_cont hψ_bd hK n _ measurable_const hpos

/-- Measurability of `multiscaleDriftDiff ψ K n cSq` on `Fin (n + 1) → ℝ`. -/
theorem measurable_multiscaleDriftDiff {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    {K : ℝ} (hK : 0 < K) (n : ℕ) (cSq : ℝ)
    (hpos : ∀ p ∈ indexSet n K, 0 < bigLambda ψ n p.1 p.2) :
    Measurable (multiscaleDriftDiff ψ K n cSq) := by
  rw [show multiscaleDriftDiff ψ K n cSq = fun z ↦ sSup ((fun p ↦ |localStat ψ n p.1 p.2 cSq z -
      localStat ψ n p.1 p.2 (estConstVarSq n z) z|) '' indexSet n K) from
    funext fun z ↦ multiscaleDriftDiff_def ψ K n cSq z]
  refine measurable_sSup_image_indexSet _
    (fun p _ ↦ continuous_abs.measurable.comp ((measurable_localStat ψ n p.1 p.2 _
      measurable_const).sub (measurable_localStat ψ n p.1 p.2 _ (measurable_estConstVarSq n))))
    (fun z ↦ ((continuousOn_localStat_indexSet hψ_cont hK n cSq z hpos).sub
      (continuousOn_localStat_indexSet hψ_cont hK n (estConstVarSq n z) z hpos)).abs)
    fun z ↦ ⟨localStatBound n cSq z + localStatBound n (estConstVarSq n z) z, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (abs_localStat_le ψ n p.1 p.2 cSq z)
    (abs_localStat_le ψ n p.1 p.2 (estConstVarSq n z) z))

/-- Remark 2.2: `T_n(Z_n) = 1` if and only if the simultaneous detection family `𝒟_n^α` is
nonempty. -/
theorem multiscaleTest_eq_one_iff_detectionRegion_nonempty {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_bd : ∀ x, |ψ x| ≤ 1) {K : ℝ} (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hK : 2 * K < (n : ℝ)) (z : Fin (n + 1) → ℝ) :
    multiscaleTest ψ K α n z = 1 ↔ (detectionRegion ψ K α n z).Nonempty := by
  rw [multiscaleTest_def]
  have hite : (if critValue ψ K α n < multiscaleStat ψ K n z then (1 : ℝ) else 0) = 1 ↔
      critValue ψ K α n < multiscaleStat ψ K n z := by split_ifs with h <;> simp [h]
  rw [hite, multiscaleStat_def,
    lt_csSup_iff (bddAbove_localCorrectedStat hψ_meas hψ_bd K n (estConstVarSq n z) z)
      ((indexSet_nonempty hn hK).image _)]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hlt⟩; dsimp only at hlt; rw [localCorrectedStat_def] at hlt
    exact ⟨p, mem_detectionRegion_iff.mpr ⟨hp, by linarith⟩⟩
  · rintro ⟨p, hp⟩; rw [mem_detectionRegion_iff] at hp
    refine ⟨localCorrectedStat ψ n p.1 p.2 (estConstVarSq n z) z, ⟨p, hp.1, rfl⟩, ?_⟩
    rw [localCorrectedStat_def]; linarith [hp.2]

/-! ### Capacity bound `(iii)` via the bounded-variation Stieltjes measure -/

/-- Discretized semimetric `semimetricSq ψ n p q` is bounded by the `L^2([0, 1])` distance
between the rescaled kernels `psiScale ψ p.1 p.2` and `psiScale ψ q.1 q.2`. -/
theorem semimetricSq_le_integral {ψ : ℝ → ℝ} (hψ : Continuous ψ) {n : ℕ} (hn : 1 ≤ n)
    (p q : ℝ × ℝ) :
    semimetricSq ψ n p q ≤
      ∫ s in Ioc (0 : ℝ) 1, (psiScale ψ p.1 p.2 s - psiScale ψ q.1 q.2 s) ^ 2 := by
  have hp_cont := continuous_psiScale hψ p.1 p.2; have hq_cont := continuous_psiScale hψ q.1 q.2
  calc semimetricSq ψ n p q
      = ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k - lambdaCoeff ψ n q.1 q.2 k) ^ 2 :=
        semimetricSq_def ψ n p q
    _ ≤ ∑ k : Fin n, ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)),
          (psiScale ψ p.1 p.2 s - psiScale ψ q.1 q.2 s) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [lambdaCoeff_def, lambdaCoeff_def, ← mul_sub,
            ← MeasureTheory.integral_sub hp_cont.integrableOn_Ioc hq_cont.integrableOn_Ioc]
          exact sq_mul_integral_gridCell_le hn k ((hp_cont.sub hq_cont).pow 2).integrableOn_Ioc
    _ = ∫ s in Ioc (0 : ℝ) 1, (psiScale ψ p.1 p.2 s - psiScale ψ q.1 q.2 s) ^ 2 :=
        sum_integral_gridCells hn ((hp_cont.sub hq_cont).pow 2).integrableOn_Ioc

/-- Total-variation `L^2([0, 1])` bound via `BoundedVariationOn.stieltjesFunctionRightLim`,
Cauchy–Schwarz, and Fubini (`integral_integral_swap`). -/
theorem integral_sq_psiScale_sub_le {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {p q : ℝ × ℝ}
    (hp : 0 < p.2) (hq : 0 < q.2) :
    ∫ s in Ioc (0 : ℝ) 1, (psiScale ψ p.1 p.2 s - psiScale ψ q.1 q.2 s) ^ 2 ≤
      (eVariationOn ψ univ).toReal ^ 2 *
        max |(p.1 - p.2) - (q.1 - q.2)| |(p.1 + p.2) - (q.1 + q.2)| := by
  have hψ_cont := hψ.continuous; have hψ' := isAdmissibleKernel_iff.mp hψ
  have hψ_supp := hψ'.2.2.2.1; have hψ_bv := hψ'.2.2.2.2.1
  have hright : ψ.rightLim = ψ := funext fun x ↦ hψ_cont.continuousAt.continuousWithinAt.rightLim_eq
  let F : StieltjesFunction ℝ := hψ_bv.stieltjesFunctionRightLim 0; let μ : Measure ℝ := F.measure
  have hF_eval {a b : ℝ} (hab : a ≤ b) : F b - F a = (eVariationOn ψ (univ ∩ Icc a b)).toReal := by
    simp only [F, BoundedVariationOn.stieltjesFunctionRightLim_apply, hright]
    rw [variationOnFromTo.sub_right hψ_bv.locallyBoundedVariationOn (mem_univ 0) (mem_univ b)
      (mem_univ a), variationOnFromTo.eq_of_le ψ univ hab]
  have hF_const {a b : ℝ} (hab : a ≤ b) (hz : ∀ x ∈ Icc a b, ψ x = 0) : F b = F a := by
    have hev : eVariationOn ψ (univ ∩ Icc a b) = 0 :=
      (eVariationOn.eq_zero_iff ψ).mpr fun x hx y hy ↦ by rw [edist_eq_zero, hz x hx.2, hz y hy.2]
    have hsub := hF_eval hab; rw [hev, ENNReal.toReal_zero] at hsub; linarith
  have hμ_compl : μ (Ioc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [show (Ioc (-1 : ℝ) 1)ᶜ = Iic (-1) ∪ Ioi 1 from by
      ext x; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]
      exact ⟨fun h ↦ (le_or_gt x (-1)).imp_right fun hx ↦ lt_of_not_ge fun h1 ↦ h ⟨hx, h1⟩,
        fun h ⟨h1, h2⟩ ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩]
    refine measure_union_null (by dsimp only [μ]; rw [StieltjesFunction.measure_Iic F
      (tendsto_nhds_of_eventually_eq (eventually_atBot.mpr ⟨-1, fun x hx ↦ (hF_const hx fun y hy ↦
        eq_zero_of_support_subset_Icc hψ_cont hψ_supp (Or.inl hy.2)).symm⟩)) (-1),
      sub_self, ENNReal.ofReal_zero]) (by dsimp only [μ]; rw [StieltjesFunction.measure_Ioi F
      (tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨1, fun x hx ↦ hF_const hx fun y hy ↦
        eq_zero_of_support_subset_Icc hψ_cont hψ_supp (Or.inr hy.1)⟩)) 1,
      sub_self, ENNReal.ofReal_zero])
  have hμ_Ioc_fin : μ (Ioc (-1 : ℝ) 1) < (⊤ : ℝ≥0∞) := by
    dsimp only [μ]; rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top
  have hμ_real_Ioc1 : μ.real (Ioc (-1 : ℝ) 1) ≤ (eVariationOn ψ univ).toReal := by
    dsimp only [μ]; rw [Measure.real, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono (by norm_num))), hF_eval (by norm_num)]
    exact ENNReal.toReal_mono hψ_bv (eVariationOn.mono _ inter_subset_left)
  have hdiff_le (a b : ℝ) : |ψ a - ψ b| ≤ μ.real (Ioc (min a b) (max a b)) := by
    have hof {u v : ℝ} (huv : u ≤ v) : |ψ u - ψ v| ≤ μ.real (Ioc u v) := by
      rw [← Real.dist_eq, dist_edist]
      refine (ENNReal.toReal_mono (hψ_bv.mono inter_subset_left) (eVariationOn.edist_le ψ
        (s := univ ∩ Icc u v) ⟨mem_univ _, le_rfl, huv⟩ ⟨mem_univ _, huv, le_rfl⟩)).trans_eq ?_
      dsimp only [μ]; rw [← hF_eval huv, Measure.real, StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono huv))]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, max_eq_right hab]; exact hof hab
    · rw [abs_sub_comm, min_eq_right hab, max_eq_left hab]; exact hof hab
  have hμ_real_eq (a b : ℝ) : μ.real (Ioc a b) =
      ∫ r in Ioc (-1 : ℝ) 1, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) r ∂μ := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Measure.real]; congr 1
    rw [← MeasureTheory.measure_inter_add_sdiff (Ioc a b) (measurableSet_Ioc (a := (-1 : ℝ))
      (b := 1)), MeasureTheory.measure_mono_null (s := Ioc a b \ Ioc (-1 : ℝ) 1)
      (fun _ hx ↦ hx.2) hμ_compl, add_zero, inter_comm]
  let Φ : ℝ → ℝ → ℝ := fun s r ↦ (Ioc (min ((s - p.1) / p.2) ((s - q.1) / q.2))
    (max ((s - p.1) / p.2) ((s - q.1) / q.2))).indicator (fun _ ↦ (1 : ℝ)) r
  have hpt (s : ℝ) : (psiScale ψ p.1 p.2 s - psiScale ψ q.1 q.2 s) ^ 2 ≤
      μ.real (Ioc (-1 : ℝ) 1) * ∫ r in Ioc (-1 : ℝ) 1, Φ s r ∂μ := by
    rw [psiScale_def, psiScale_def]
    have hdl := hdiff_le ((s - p.1) / p.2) ((s - q.1) / q.2)
    have h1 : (ψ ((s - p.1) / p.2) - ψ ((s - q.1) / q.2)) ^ 2 ≤
        (∫ r in Ioc (-1 : ℝ) 1, Φ s r ∂μ) ^ 2 := by
      rw [← hμ_real_eq]; exact sq_le_sq' (abs_le.mp hdl).1 (abs_le.mp hdl).2
    have hΦ_sq : (fun r ↦ (Φ s r) ^ 2) = Φ s := funext fun r ↦ by
      dsimp [Φ]; rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hΦ_int_on : IntegrableOn (Φ s) (Ioc (-1 : ℝ) 1) μ := IntegrableOn.of_bound hμ_Ioc_fin
      (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable 1 (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs]; dsimp [Φ]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
    have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (Φ s) (Ioc (-1 : ℝ) 1) hμ_Ioc_fin.ne (hΦ_sq.symm ▸ hΦ_int_on)
    rw [hΦ_sq] at hcs; exact h1.trans hcs
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ρ : Measure ℝ := μ.restrict (Ioc (-1 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hρ_fin : IsFiniteMeasure ρ := ⟨by simp [ρ, hμ_Ioc_fin]⟩
  let S_prod : Set (ℝ × ℝ) := {z : ℝ × ℝ | min ((z.1 - p.1) / p.2) ((z.1 - q.1) / q.2) < z.2 ∧
    z.2 ≤ max ((z.1 - p.1) / p.2) ((z.1 - q.1) / q.2)}
  have hS_meas : MeasurableSet S_prod :=
    (isOpen_lt (((continuous_fst.sub continuous_const).div_const p.2).min
      ((continuous_fst.sub continuous_const).div_const q.2)) continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd (((continuous_fst.sub continuous_const).div_const p.2).max
        ((continuous_fst.sub continuous_const).div_const q.2))).measurableSet
  have hΦ_int : Integrable (uncurry Φ) (ν.prod ρ) := by
    rw [show uncurry Φ = S_prod.indicator (fun _ ↦ (1 : ℝ)) from funext fun ⟨s, r⟩ ↦ by
      simp only [uncurry, Φ, S_prod, Set.indicator_apply, mem_Ioc, Set.mem_ofPred_eq]]
    exact (integrable_const (1 : ℝ)).indicator hS_meas
  let M_diff : ℝ := max |(p.1 - p.2) - (q.1 - q.2)| |(p.1 + p.2) - (q.1 + q.2)|
  have hinner : ∀ r ∈ Ioc (-1 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1, Φ s r ≤ M_diff := fun r hr ↦ by
    let u : ℝ := p.1 + r * p.2; let v : ℝ := q.1 + r * q.2
    have hiff (s : ℝ) : r ∈ Ioc (min ((s - p.1) / p.2) ((s - q.1) / q.2))
        (max ((s - p.1) / p.2) ((s - q.1) / q.2)) ↔ s ∈ Ico (min u v) (max u v) := by
      simp only [mem_Ioc, mem_Ico, min_lt_iff, le_max_iff, min_le_iff, lt_max_iff,
        div_lt_iff₀ hp, div_lt_iff₀ hq, le_div_iff₀ hp, le_div_iff₀ hq]
      constructor <;> rintro ⟨h1, h2⟩ <;> dsimp [u, v] at * <;> exact
        ⟨h2.elim (fun _ ↦ Or.inl (by linarith)) (fun _ ↦ Or.inr (by linarith)),
         h1.elim (fun _ ↦ Or.inl (by linarith)) (fun _ ↦ Or.inr (by linarith))⟩
    rw [show (fun s : ℝ ↦ Φ s r) = (Ico (min u v) (max u v)).indicator (fun _ ↦ (1 : ℝ)) from
      funext fun s ↦ by simp only [Φ, Set.indicator_apply, hiff s]]
    have hle1 : ∫ s in Ioc (0 : ℝ) 1, (Ico (min u v) (max u v)).indicator (fun _ ↦ (1 : ℝ)) s ≤
        |u - v| := by
      refine (MeasureTheory.setIntegral_le_integral ((integrableOn_const (C := (1 : ℝ))
        measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico)
        (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans_eq ?_
      rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs, abs_sub_comm]
    refine hle1.trans ?_
    rw [show u - v = ((1 - r) / 2) * ((p.1 - p.2) - (q.1 - q.2)) +
      ((1 + r) / 2) * ((p.1 + p.2) - (q.1 + q.2)) by dsimp [u, v]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (1 - r) / 2 by linarith [hr.2]),
      abs_mul, abs_of_nonneg (show 0 ≤ (1 + r) / 2 by linarith [hr.1])]
    calc ((1 - r) / 2) * |(p.1 - p.2) - (q.1 - q.2)| +
          ((1 + r) / 2) * |(p.1 + p.2) - (q.1 + q.2)|
        ≤ ((1 - r) / 2) * M_diff + ((1 + r) / 2) * M_diff := by
          gcongr
          · linarith [hr.2]
          · exact le_max_left _ _
          · linarith [hr.1]
          · exact le_max_right _ _
      _ = M_diff := by ring
  calc ∫ s in Ioc (0 : ℝ) 1, (psiScale ψ p.1 p.2 s - psiScale ψ q.1 q.2 s) ^ 2
      ≤ ∫ s in Ioc (0 : ℝ) 1, μ.real (Ioc (-1 : ℝ) 1) * ∫ r in Ioc (-1 : ℝ) 1, Φ s r ∂μ :=
        MeasureTheory.setIntegral_mono (((continuous_psiScale hψ_cont p.1 p.2).sub
          (continuous_psiScale hψ_cont q.1 q.2)).pow 2).integrableOn_Ioc
          (hΦ_int.integral_prod_left.const_mul _) hpt
    _ = μ.real (Ioc (-1 : ℝ) 1) * ∫ r in Ioc (-1 : ℝ) 1, (∫ s in Ioc (0 : ℝ) 1, Φ s r) ∂μ := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hΦ_int]
    _ ≤ μ.real (Ioc (-1 : ℝ) 1) * (μ.real (Ioc (-1 : ℝ) 1) * M_diff) :=
        mul_le_mul_of_nonneg_left ((MeasureTheory.setIntegral_mono_on hΦ_int.integral_prod_right
          (integrableOn_const (μ := μ) (C := M_diff) hμ_Ioc_fin.ne) measurableSet_Ioc
          hinner).trans_eq (by rw [MeasureTheory.setIntegral_const, smul_eq_mul]))
          measureReal_nonneg
    _ ≤ (eVariationOn ψ univ).toReal ^ 2 * M_diff := by rw [← mul_assoc, ← sq]; gcongr

private noncomputable def capacityConst (ψ : ℝ → ℝ) : ℝ :=
  ((eVariationOn ψ univ).toReal ^ 2 + 1) *
    (2 * (eVariationOn ψ univ).toReal ^ 2 / kernelLowerConst ψ + 2)

private theorem capacityConst_pos {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    0 < capacityConst ψ := by
  have := kernelLowerConst_pos hψ; dsimp [capacityConst]; positivity

private theorem card_separated_le_capacityConst {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    (n : ℕ) {u δ : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (A₀ : Finset (ℝ × ℝ))
    (hA₀_sub : (↑A₀ : Set (ℝ × ℝ)) ⊆
      {p ∈ indexSet n (kernelScaleConst ψ) | bigLambda ψ n p.1 p.2 ≤ δ})
    (hA₀_sep : ∀ p ∈ A₀, ∀ q ∈ A₀, p ≠ q → u * δ < semimetric ψ n p q) :
    (A₀.card : ℝ) ≤ capacityConst ψ * u ^ (-4 : ℝ) * δ ^ (-2 : ℝ) := by
  have hψ' := isAdmissibleKernel_iff.mp hψ; let TV : ℝ := (eVariationOn ψ univ).toReal
  have hTV_pos : 0 < TV := lt_of_lt_of_le zero_lt_one (by
    have hψ1 := eq_zero_of_support_subset_Icc hψ.continuous hψ'.2.2.2.1 (Or.inr le_rfl)
    rw [show (1 : ℝ) = dist (ψ 0) (ψ 1) by rw [hψ'.2.1, hψ1, Real.dist_eq, sub_zero, abs_one],
      dist_edist]
    exact ENNReal.toReal_mono hψ'.2.2.2.2.1 (eVariationOn.edist_le ψ (mem_univ 0) (mem_univ 1)))
  have hClow_pos := kernelLowerConst_pos hψ
  let η : ℝ := (u * δ) ^ 2 / TV ^ 2; have hη_pos : 0 < η := by positivity
  let idx : ℝ × ℝ → ℕ × ℕ := fun p ↦
    (Nat.floor ((p.1 - p.2) / η), Nat.floor ((p.1 + p.2) / η) - Nat.floor ((p.1 - p.2) / η))
  have hmem_props : ∀ p ∈ A₀, 1 ≤ n ∧ 0 < p.2 ∧ 0 ≤ p.1 - p.2 ∧ p.1 + p.2 ≤ 1 ∧
      p.2 ≤ δ ^ 2 / kernelLowerConst ψ := fun p hp ↦ by
    obtain ⟨hp_idx, hp_lam⟩ := hA₀_sub hp
    rcases mem_indexSet_iff.mp hp_idx with ⟨hn, ⟨hh_low, _⟩, ht⟩; rw [bigLambda_def] at hp_lam
    refine ⟨hn, lt_of_lt_of_le (div_pos (kernelScaleConst_pos hψ) (Nat.cast_pos.mpr hn)) hh_low,
      by linarith [ht.1], by linarith [ht.2], (le_div_iff₀' hClow_pos).mpr
      ((bigLambdaSq_ge_mul_h hψ hp_idx).trans (Real.sqrt_le_iff.mp hp_lam).2)⟩
  have hinj : Set.InjOn idx (↑A₀ : Set (ℝ × ℝ)) := fun p hp q hq hpq ↦ by
    by_contra hne
    obtain ⟨hn, hp2, hp_sub, _, _⟩ := hmem_props p hp
    obtain ⟨_, hq2, hq_sub, _, _⟩ := hmem_props q hq
    dsimp only [idx] at hpq
    have hfl1 := congrArg Prod.fst hpq
    have hfl2 : Nat.floor ((p.1 + p.2) / η) = Nat.floor ((q.1 + q.2) / η) := by
      have := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith : p.1 - p.2 ≤ p.1 + p.2)
        hη_pos.le)
      have := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith : q.1 - q.2 ≤ q.1 + q.2)
        hη_pos.le)
      have := congrArg Prod.snd hpq; omega
    have hdiff_eta {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
        (hfl : Nat.floor (x / η) = Nat.floor (y / η)) : |x - y| ≤ η := by
      have ha1 := Nat.floor_le (div_nonneg hx hη_pos.le); have ha2 := Nat.lt_floor_add_one (x / η)
      have hb1 := Nat.floor_le (div_nonneg hy hη_pos.le); have hb2 := Nat.lt_floor_add_one (y / η)
      rw [hfl] at ha1 ha2
      have hc : |x / η - y / η| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [← sub_div, abs_div, abs_of_pos hη_pos, div_le_one hη_pos] at hc
    have h1 := hdiff_eta hp_sub hq_sub hfl1
    have h2 := hdiff_eta (by linarith : 0 ≤ p.1 + p.2) (by linarith : 0 ≤ q.1 + q.2) hfl2
    have hsem_sq : semimetricSq ψ n p q ≤ (u * δ) ^ 2 :=
      (semimetricSq_le_integral hψ.continuous hn p q).trans
        ((integral_sq_psiScale_sub_le hψ hp2 hq2).trans
        ((mul_le_mul_of_nonneg_left (max_le h1 h2) (sq_nonneg _)).trans_eq
        (by dsimp [η, TV]; field_simp [show (eVariationOn ψ univ).toReal ≠ 0 from hTV_pos.ne'])))
    exact absurd (hA₀_sep p hp q hq hne) (not_lt_of_ge (by
      rw [semimetric_def]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsem_sq⟩))
  let N₁ : ℕ := Nat.floor (1 / η) + 1
  let N₂ : ℕ := Nat.floor (2 * TV ^ 2 / kernelLowerConst ψ * u ^ (-2 : ℝ) + 1) + 1
  have hmaps : ∀ p ∈ A₀, idx p ∈ Finset.range N₁ ×ˢ Finset.range N₂ := fun p hp ↦ by
    obtain ⟨_, _, _, hp_sum, hp_bd⟩ := hmem_props p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith)
      hη_pos.le)), Nat.lt_succ_of_le ?_⟩
    dsimp only [idx]
    by_cases hfl : Nat.floor ((p.1 - p.2) / η) ≤ Nat.floor ((p.1 + p.2) / η)
    · refine Nat.le_floor ?_; rw [Nat.cast_sub hfl]
      have hk0 := Nat.lt_floor_add_one ((p.1 - p.2) / η)
      have hk1 := Nat.floor_le (div_nonneg (by linarith) hη_pos.le : 0 ≤ (p.1 + p.2) / η)
      have hdiff_eq : (p.1 + p.2) / η - ((p.1 - p.2) / η - 1) = 2 * p.2 / η + 1 := by ring
      have h2le : 2 * p.2 / η + 1 ≤ 2 * (δ ^ 2 / kernelLowerConst ψ) / η + 1 := by gcongr
      have hη_eq : 2 * (δ ^ 2 / kernelLowerConst ψ) / η + 1 =
          2 * TV ^ 2 / kernelLowerConst ψ * u ^ (-2 : ℝ) + 1 := by
        dsimp [η]; rw [rpow_neg_two hu0.le]; field_simp
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hfl)]; exact Nat.zero_le _
  have h1_le : (1 : ℝ) ≤ u ^ (-2 : ℝ) := by
    rw [rpow_neg_two hu0.le]; exact (one_le_inv₀ (sq_pos_of_pos hu0)).mpr (pow_le_one₀ hu0.le hu1)
  have h1_le' : (1 : ℝ) ≤ u ^ (-2 : ℝ) * δ ^ (-2 : ℝ) := by
    rw [rpow_neg_two hu0.le, rpow_neg_two hδ0.le, ← mul_inv]
    exact (one_le_inv₀ (by positivity)).mpr ((mul_le_mul (pow_le_one₀ hu0.le hu1)
      (pow_le_one₀ hδ0.le hδ1) (by positivity) zero_le_one).trans_eq (one_mul 1))
  have hN1 : (N₁ : ℝ) ≤ (TV ^ 2 + 1) * u ^ (-2 : ℝ) * δ ^ (-2 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / η)
    have h1 : (N₁ : ℝ) ≤ 1 / η + 1 := by dsimp [N₁]; push_cast; linarith
    have h2 : 1 / η = TV ^ 2 * (u ^ (-2 : ℝ) * δ ^ (-2 : ℝ)) := by
      dsimp [η]; rw [rpow_neg_two hu0.le, rpow_neg_two hδ0.le]; field_simp
    linarith
  have hN2 : (N₂ : ℝ) ≤ (2 * TV ^ 2 / kernelLowerConst ψ + 2) * u ^ (-2 : ℝ) := by
    have hfl := Nat.floor_le (by positivity :
      0 ≤ 2 * TV ^ 2 / kernelLowerConst ψ * u ^ (-2 : ℝ) + 1)
    have h1 : (N₂ : ℝ) ≤ 2 * TV ^ 2 / kernelLowerConst ψ * u ^ (-2 : ℝ) + 2 := by
      dsimp [N₂]; push_cast; linarith
    nlinarith
  have hcard : (A₀.card : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := by
    exact_mod_cast (Finset.card_le_card_of_injOn idx hmaps hinj).trans_eq (by simp)
  have hu4 : u ^ (-2 : ℝ) * u ^ (-2 : ℝ) = u ^ (-4 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
  refine (hcard.trans (mul_le_mul hN1 hN2 (Nat.cast_nonneg N₂) (by positivity))).trans_eq ?_
  dsimp [capacityConst, TV]; rw [← hu4]; ring

/-- Capacity bound `(iii)`: any `(u * δ)`-separated finite subset of
`{p ∈ indexSet n (kernelScaleConst ψ) | bigLambda ψ n p.1 p.2 ≤ δ}` has cardinality at most
`C_cap * u ^ (-4) * δ ^ (-2)`. -/
theorem exists_capacity_bound {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    ∃ C_cap > 0, ∀ (n : ℕ) (u δ : ℝ), 0 < u → u ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ A₀ : Finset (ℝ × ℝ),
        (↑A₀ : Set (ℝ × ℝ)) ⊆ {p ∈ indexSet n (kernelScaleConst ψ) | bigLambda ψ n p.1 p.2 ≤ δ} →
        (∀ p ∈ A₀, ∀ q ∈ A₀, p ≠ q → u * δ < semimetric ψ n p q) →
        (A₀.card : ℝ) ≤ C_cap * u ^ (-4 : ℝ) * δ ^ (-2 : ℝ) :=
  ⟨capacityConst ψ, capacityConst_pos hψ, fun n _ _ ↦ card_separated_le_capacityConst hψ n⟩

/-- Existence of a finite `(u * δ)`-net `N` inside
`{p ∈ indexSet n (kernelScaleConst ψ) | bigLambda ψ n p.1 p.2 ≤ δ}` with cardinality at most
`C_cap * u ^ (-4) * δ ^ (-2)`. -/
theorem exists_finite_net_sublevel {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    ∃ C_cap > 0, ∀ (n : ℕ) (u δ : ℝ), 0 < u → u ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ N : Finset (ℝ × ℝ),
        (↑N : Set (ℝ × ℝ)) ⊆ {p ∈ indexSet n (kernelScaleConst ψ) | bigLambda ψ n p.1 p.2 ≤ δ} ∧
        (∀ p ∈ {p ∈ indexSet n (kernelScaleConst ψ) | bigLambda ψ n p.1 p.2 ≤ δ},
          ∃ q ∈ N, semimetric ψ n p q ≤ u * δ) ∧
        (N.card : ℝ) ≤ C_cap * u ^ (-4 : ℝ) * δ ^ (-2 : ℝ) := by
  refine ⟨capacityConst ψ, capacityConst_pos hψ, fun n u δ hu0 hu1 hδ0 hδ1 ↦ ?_⟩
  let A : Set (ℝ × ℝ) := {p ∈ indexSet n (kernelScaleConst ψ) | bigLambda ψ n p.1 p.2 ≤ δ}
  let M : ℕ := Nat.floor (capacityConst ψ * u ^ (-4 : ℝ) * δ ^ (-2 : ℝ))
  let validCard (k : ℕ) : Prop := ∃ A₀ : Finset (ℝ × ℝ), (↑A₀ : Set (ℝ × ℝ)) ⊆ A ∧
    (∀ p ∈ A₀, ∀ q ∈ A₀, p ≠ q → u * δ < semimetric ψ n p q) ∧ A₀.card = k
  have hvalid_le : ∀ k ∈ {k : ℕ | validCard k}, k ≤ M := fun _ ⟨A₀, hsub, hsep, hcard⟩ ↦
    hcard ▸ Nat.le_floor (card_separated_le_capacityConst hψ n hu0 hu1 hδ0 hδ1 A₀ hsub hsep)
  obtain ⟨N, hN_sub, hN_sep, hN_card⟩ :=
    Nat.sSup_mem (⟨0, ⟨∅, by simp, by simp, rfl⟩⟩ : {k : ℕ | validCard k}.Nonempty) ⟨M, hvalid_le⟩
  refine ⟨N, hN_sub, ?_, card_separated_le_capacityConst hψ n hu0 hu1 hδ0 hδ1 N hN_sub hN_sep⟩
  intro p hp; by_contra hfar; push Not at hfar
  have hp_not : p ∉ N := fun hpN ↦ by
    linarith [hfar p hpN, semimetric_self ψ n p, mul_pos hu0 hδ0]
  have hN'_sep : ∀ x ∈ insert p N, ∀ y ∈ insert p N, x ≠ y → u * δ < semimetric ψ n x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxN <;> rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact False.elim (hxy rfl)
    · exact hfar y hyN
    · exact (semimetric_symm ψ n _ _).symm ▸ hfar x hxN
    · exact hN_sep x hxN y hyN hxy
  have hle : sSup {k : ℕ | validCard k} + 1 ≤ sSup {k : ℕ | validCard k} := le_csSup ⟨M, hvalid_le⟩
    ⟨insert p N, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hp, hN_sub⟩, hN'_sep,
      by rw [Finset.card_insert_of_notMem hp_not, hN_card]⟩
  omega

/-! ### Riemann discretization error for `optKernel` (`eq_proof:upper8`) -/

private theorem realL2Sq_optKernel_le_two {β : ℝ} (hβ0 : 0 < β) : realL2Sq (optKernel β) ≤ 2 := by
  rw [integral_optKernel_sq_Icc]
  have hconst := MeasureTheory.setIntegral_mono_on
    ((continuous_optKernel hβ0).pow 2).integrableOn_Icc
    (integrableOn_const (s := Icc (-1 : ℝ) 1) (C := (1 : ℝ)) (measure_Icc_lt_top (μ := volume)).ne)
    measurableSet_Icc fun x _ ↦ (sq_le_one_iff_abs_le_one _).mpr (abs_optKernel_le_one hβ0.le x)
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by norm_num)] at hconst
  dsimp only [Pi.pow_apply] at hconst; linarith

/-- Riemann discretization error bound
`|bigLambdaSq (optKernel β) n t h - h * realL2Sq (optKernel β)| ≤ 6 * h / ((n : ℝ) * h) ^ β`
for `0 < β ≤ 1`, `t ∈ [h, 1 - h]`, `n ≥ 1`, and `0 < h`. -/
theorem abs_bigLambdaSq_optKernel_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) {t h : ℝ} (ht : t ∈ Icc h (1 - h)) (hh : 0 < h) :
    |bigLambdaSq (optKernel β) n t h - h * realL2Sq (optKernel β)| ≤
      6 * h / ((n : ℝ) * h) ^ β := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnh_pos : 0 < (n : ℝ) * h := mul_pos hn_pos hh
  have hnh_pow_pos : 0 < ((n : ℝ) * h) ^ β := Real.rpow_pos_of_pos hnh_pos β
  by_cases hnh_le : (n : ℝ) * h ≤ 2
  · have hlam_le := bigLambdaSq_le_mul_realL2Sq (continuous_optKernel hβ0)
      (hasCompactSupport_optKernel β) hn t hh
    have hpow_le2 : ((n : ℝ) * h) ^ β ≤ 2 := ((Real.rpow_le_rpow hnh_pos.le hnh_le hβ0.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1)).trans_eq (Real.rpow_one 2)
    rw [abs_of_nonpos (sub_nonpos.mpr hlam_le), neg_sub]
    refine (sub_le_self _ (bigLambdaSq_nonneg _ _ _ _)).trans ((mul_le_mul_of_nonneg_left
      (realL2Sq_optKernel_le_two hβ0) hh.le).trans ?_)
    rw [show h * 2 = 4 * h / 2 by ring]; gcongr; norm_num
  · let g : ℝ → ℝ := psiScale (optKernel β) t h
    have hg_cont : Continuous g := continuous_psiScale (continuous_optKernel hβ0) t h
    have hg_supp : Function.support g ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦ by
      have hm := support_optKernel_subset β (by simpa [g, psiScale_def] using hs)
      rw [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh] at hm
      refine ⟨lt_of_le_of_ne (by linarith [ht.1, hm.1]) fun h0 ↦ ?_, by linarith [ht.2, hm.2]⟩
      have hth : t = h := by linarith [ht.1, hm.1]
      simp [g, hth, ← h0, psiScale_def, optKernel_def, neg_div, div_self hh.ne',
        Real.one_rpow] at hs
    have hg_sq_int : Integrable (fun s ↦ (g s) ^ 2) :=
      (hg_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          (hg_supp.trans Ioc_subset_Icc_self)))
    have hL2_eq : h * realL2Sq (optKernel β) = ∫ s in Ioc (0 : ℝ) 1, (g s) ^ 2 := by
      rw [← integral_sq_psiScale t hh]
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_).symm
      have h0 : g s = 0 := by_contra fun hne ↦ hs (hg_supp (Function.mem_support.mpr hne))
      dsimp only [g] at h0; rw [h0, zero_pow two_ne_zero]
    rw [hL2_eq, ← sum_integral_gridCells hn hg_sq_int.integrableOn, bigLambdaSq_def,
      ← Finset.sum_sub_distrib]
    let IcoSet := Finset.Ico (Nat.floor ((n : ℝ) * (t - h))) (Nat.ceil ((n : ℝ) * (t + h)))
    have hcell_bound (k : Fin n) : |(lambdaCoeff (optKernel β) n t h k) ^ 2 -
        ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), (g s) ^ 2| ≤
        if k.1 ∈ IcoSet then 2 / ((n : ℝ) * ((n : ℝ) * h) ^ β) else 0 := by
      let a := gridPoint n k; let b := gridPoint n (k + 1)
      split_ifs with hk_mem
      · let mk : ℝ := (n : ℝ) * ∫ s in Ioc a b, g s
        have hg_Ioc : IntegrableOn g (Ioc a b) := hg_cont.integrableOn_Ioc
        have hg01 (s : ℝ) : 0 ≤ g s ∧ g s ≤ 1 := by
          simp only [g, psiScale_def]; exact ⟨optKernel_nonneg hβ0.le, optKernel_le_one β _⟩
        have hmk_mem : 0 ≤ mk ∧ mk ≤ 1 := by
          have hhi := MeasureTheory.setIntegral_mono_on hg_Ioc (integrableOn_Ioc_const a b 1)
            measurableSet_Ioc fun s _ ↦ (hg01 s).2
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
            volume_real_gridCell hn k] at hhi
          exact ⟨mul_nonneg hn_pos.le (MeasureTheory.setIntegral_nonneg measurableSet_Ioc
            fun s _ ↦ (hg01 s).1), (mul_le_mul_of_nonneg_left hhi hn_pos.le).trans_eq
            (mul_one_div_cancel hn_pos.ne')⟩
        have hlam_sq : (lambdaCoeff (optKernel β) n t h k) ^ 2 = (1 / (n : ℝ)) * mk ^ 2 := by
          rw [lambdaCoeff_def, mul_pow, Real.sq_sqrt hn_pos.le]
          dsimp [mk, a, b, g]; field_simp [hn_pos.ne']
        have hosc : ∀ s ∈ Ioc a b, |g s - mk| ≤ 1 / ((n : ℝ) * h) ^ β := fun s hs ↦ by
          have hmk_eq : g s - mk = (n : ℝ) * ∫ x in Ioc a b, (g s - g x) := by
            rw [MeasureTheory.integral_sub (integrableOn_Ioc_const a b (g s)) hg_Ioc,
              MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_gridCell hn k,
              mul_sub, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
          have hint_le : ‖∫ x in Ioc a b, (g s - g x)‖ ≤
              (1 / ((n : ℝ) * h) ^ β) * volume.real (Ioc a b) :=
            MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun x hx ↦ by
              have hba : b - a = 1 / (n : ℝ) := by
                dsimp [a, b]; rw [gridPoint_def, gridPoint_def]; push_cast; field_simp; ring
              have hdist : |((s - t) / h) - ((x - t) / h)| ≤ 1 / ((n : ℝ) * h) := by
                rw [show (s - t) / h - (x - t) / h = (s - x) / h by ring, abs_div, abs_of_pos hh]
                exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1, hx.2, hba],
                  by linarith [hs.2, hx.1, hba]⟩) hh.le).trans_eq (div_div _ _ _)
              have hhold := (holderWith_optKernel hβ0 hβ1).dist_le ((s - t) / h) ((x - t) / h)
              simp only [NNReal.coe_one, one_mul, Real.coe_toNNReal β hβ0.le, Real.dist_eq,
                Real.norm_eq_abs, g, psiScale_def] at hhold ⊢
              exact hhold.trans ((Real.rpow_le_rpow (abs_nonneg _) hdist hβ0.le).trans_eq
                (by rw [Real.div_rpow zero_le_one hnh_pos.le, Real.one_rpow]))
          rw [Real.norm_eq_abs, volume_real_gridCell hn k] at hint_le
          have hmul := (mul_le_mul_of_nonneg_left hint_le hn_pos.le).trans_eq (by
            rw [mul_comm (1 / _), ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul])
          rwa [hmk_eq, abs_mul, abs_of_pos hn_pos]
        have hdiff_id : (∫ s in Ioc a b, (g s) ^ 2) - (lambdaCoeff (optKernel β) n t h k) ^ 2 =
            ∫ s in Ioc a b, (g s - mk) * (g s + mk) := by
          simp_rw [show ∀ s, (g s - mk) * (g s + mk) = (g s) ^ 2 - mk ^ 2 from fun _ ↦ by ring]
          rw [MeasureTheory.integral_sub hg_sq_int.integrableOn
            (integrableOn_Ioc_const a b (mk ^ 2)), MeasureTheory.setIntegral_const,
            smul_eq_mul, volume_real_gridCell hn k, hlam_sq]
        have hnorm_diff : ‖∫ s in Ioc a b, (g s - mk) * (g s + mk)‖ ≤
            (2 / ((n : ℝ) * h) ^ β) * volume.real (Ioc a b) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top
            fun s hs ↦ by
              have hsum_le : |g s + mk| ≤ 2 := by
                linarith [abs_of_nonneg (add_nonneg (hg01 s).1 hmk_mem.1), (hg01 s).2, hmk_mem.2]
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (hosc s hs) hsum_le (abs_nonneg _) (by positivity)).trans_eq
                (by ring)
        rw [abs_sub_comm, ← Real.norm_eq_abs]; dsimp only [a, b] at hdiff_id hnorm_diff
        rw [hdiff_id]; exact hnorm_diff.trans_eq (by rw [volume_real_gridCell hn k]; ring)
      · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk_mem
        have hdisj : b ≤ t - h ∨ t + h ≤ a := by
          rcases hk_mem with hlt | hge
          · left; dsimp [b]; rw [gridPoint_def, div_le_iff₀ hn_pos, mul_comm]
            exact (Nat.cast_le.mpr hlt).trans (Nat.floor_le
              (mul_nonneg hn_pos.le (by linarith [ht.1])))
          · right; dsimp [a]; rw [gridPoint_def, le_div_iff₀ hn_pos, mul_comm]
            exact (Nat.le_ceil _).trans (by exact_mod_cast hge)
        rw [lambdaCoeff_eq_zero_of_disjoint (support_optKernel_subset β) hh k hdisj,
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_,
          zero_pow two_ne_zero, sub_zero, abs_zero]
        have hgs0 : g s = 0 := by_contra fun hne ↦ by
          have hm := support_optKernel_subset β (by simpa [g, psiScale_def] using hne)
          rw [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh] at hm
          rcases hdisj with h1 | h2 <;> linarith [hs.1, hs.2]
        simp [hgs0]
    have hcard_le : (IcoSet.card : ℝ) ≤ 3 * (n : ℝ) * h := by
      dsimp [IcoSet]; rw [Nat.card_Ico]
      by_cases hfl : Nat.floor ((n : ℝ) * (t - h)) ≤ Nat.ceil ((n : ℝ) * (t + h))
      · rw [Nat.cast_sub hfl]
        have h1 := Nat.ceil_lt_add_one (mul_nonneg hn_pos.le (by linarith [ht.1, hh] : 0 ≤ t + h))
        linarith [Nat.lt_floor_add_one ((n : ℝ) * (t - h))]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hfl), Nat.cast_zero]; positivity
    have hfilt : ((Finset.univ.filter fun k : Fin n ↦ k.1 ∈ IcoSet).card : ℝ) ≤ 3 * (n : ℝ) * h :=
      (Nat.cast_le.mpr (Finset.card_le_card_of_injOn Fin.val
        (fun _ hk ↦ (Finset.mem_filter.mp hk).2) fun _ _ _ _ h' ↦ Fin.ext h')).trans hcard_le
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hcell_bound k).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hfilt (by positivity)).trans_eq
      (by field_simp [hn_pos.ne', hnh_pow_pos.ne']; ring)

end Papers.arxiv_2604_25668

end
end
