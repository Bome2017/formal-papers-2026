module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851,
   https://arxiv.org/abs/2602.07851. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Double-Integrator Constraint Sets and Closed-Form Hilbert Projections for `(PDI)`

Constraint sets $\mathcal{A}$ (`diDynamicsSet`) and $\mathcal{B}$ (`diBoxSet`) for the double
integrator optimal control problem `(PDI)` from Section 3 (`\label{sec:DI}`, lines 339–358) and
their closed-form Hilbert nearest-point projections (`\eqref{eqn:projA}`, `\eqref{eqn:projB}`,
lines 865–886) from Section 4.1 of Burachik--Caldwell--Kaya--Moursi
(*Best Approximation Optimal Control for Infeasible Double Integrator and Douglas--Rachford
Algorithm*, `arXiv:2602.07851`).

## Main declarations

* `Papers.«arxiv-2602.07851».diDynamicsSet`,
  `Papers.«arxiv-2602.07851».mem_diDynamicsSet_iff_integrals`,
  `Papers.«arxiv-2602.07851».convex_diDynamicsSet`,
  `Papers.«arxiv-2602.07851».isClosed_diDynamicsSet`,
  `Papers.«arxiv-2602.07851».nonempty_diDynamicsSet`
* `Papers.«arxiv-2602.07851».diBoxSet`, `Papers.«arxiv-2602.07851».convex_diBoxSet`,
  `Papers.«arxiv-2602.07851».isClosed_diBoxSet`, `Papers.«arxiv-2602.07851».nonempty_diBoxSet`
* `Papers.«arxiv-2602.07851».diProjACoeff1`, `Papers.«arxiv-2602.07851».diProjACoeff2`,
  `Papers.«arxiv-2602.07851».nearestPointProj_diDynamicsSet_ae_eq`,
  `Papers.«arxiv-2602.07851».nearestPointProj_diBoxSet_ae_eq`

## Source correspondence

* `infeasible_DI.tex`:
  * Section 3 (`\label{sec:DI}`), `(PDI)`: `diDynamicsSet`, `diBoxSet`, and their convexity,
    closedness, and nonemptiness.
  * Section 4.1, `\label{eqn:projA}` (eq. (47)), `\label{eqn:projB}` (eq. (48)): `diProjACoeff1`,
    `diProjACoeff2`, `nearestPointProj_diDynamicsSet_ae_eq`, `nearestPointProj_diBoxSet_ae_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_07851

section ConstraintSets

private lemma isFiniteMeasure_restrict_Icc : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

private lemma integrableOn_Icc_of_lp (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntegrableOn u (Icc (0 : ℝ) 1) :=
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc
  (Lp.memLp u).integrable fact_one_le_two_ennreal.elim

private lemma intervalIntegrable_of_lp (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable u volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (integrableOn_Icc_of_lp u)

private lemma intervalIntegrable_one_sub_mul_of_lp
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ (1 - t) * u t) volume 0 1 :=
  (intervalIntegrable_of_lp u).continuousOn_mul (by fun_prop)

private lemma ae_Ioc_of_ae_Icc {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), P t) :
    ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → P t := by
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integral_Icc_eq_intervalIntegral {f : ℝ → ℝ} :
    ∫ t, f t ∂volume.restrict (Icc (0 : ℝ) 1) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma memLp_of_continuousOn_Icc_real {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hM t ht).trans (le_max_left M 0)

private lemma intervalIntegral_toLp_eq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (∫ t in (0 : ℝ)..1, (hf.toLp f : ℝ → ℝ) t) = ∫ t in (0 : ℝ)..1, f t :=
  intervalIntegral.integral_congr_ae (ae_Ioc_of_ae_Icc hf.coeFn_toLp)

private lemma intervalIntegral_one_sub_mul_toLp_eq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (∫ t in (0 : ℝ)..1, (1 - t) * (hf.toLp f : ℝ → ℝ) t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * f t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_Ioc_of_ae_Icc hf.coeFn_toLp] with t ht hm; rw [ht hm]

private lemma integral_affine_zero_one (c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (c₁ * t + c₂)) = c₁ / 2 + c₂ := by
  have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ c₁ / 2 * x ^ 2 + c₂ * x) (c₁ * t + c₂) t := fun t ↦ by
    have hd := ((hasDerivAt_pow 2 t).const_mul (c₁ / 2)).add ((hasDerivAt_id' t).const_mul c₂)
    convert hd using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma integral_one_sub_mul_affine_zero_one (c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * (c₁ * t + c₂)) = c₁ / 6 + c₂ / 2 := by
  have hrew : (fun t : ℝ ↦ (1 - t) * (c₁ * t + c₂)) =
      fun t : ℝ ↦ c₁ * t + c₂ - c₁ * t ^ 2 - c₂ * t := by ext t; ring
  rw [hrew]
  have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ c₁ / 2 * x ^ 2 + c₂ * x - c₁ / 3 * x ^ 3 - c₂ / 2 * x ^ 2)
      (c₁ * t + c₂ - c₁ * t ^ 2 - c₂ * t) t := fun t ↦ by
    have hd := ((((hasDerivAt_pow 2 t).const_mul (c₁ / 2)).add
      ((hasDerivAt_id' t).const_mul c₂)).sub ((hasDerivAt_pow 3 t).const_mul (c₁ / 3))).sub
      ((hasDerivAt_pow 2 t).const_mul (c₂ / 2))
    convert hd using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num; ring

/-- The affine dynamics constraint set `diDynamicsSet s₀ sf v₀ vf` in
`Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
def diDynamicsSet (s₀ sf v₀ vf : ℝ) :
    Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  {u | ∃ x₁ x₂ : ℝ → ℝ,
    AbsolutelyContinuousOnInterval x₁ 0 1 ∧
    AbsolutelyContinuousOnInterval x₂ 0 1 ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₁ (x₂ t) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₂ (u t) t) ∧
    x₁ 0 = s₀ ∧ x₁ 1 = sf ∧ x₂ 0 = v₀ ∧ x₂ 1 = vf}

/-- Definitional unfolding of `diDynamicsSet`. -/
lemma diDynamicsSet_def (s₀ sf v₀ vf : ℝ) :
    diDynamicsSet s₀ sf v₀ vf =
      {u | ∃ x₁ x₂ : ℝ → ℝ,
        AbsolutelyContinuousOnInterval x₁ 0 1 ∧
        AbsolutelyContinuousOnInterval x₂ 0 1 ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₁ (x₂ t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₂ (u t) t) ∧
        x₁ 0 = s₀ ∧ x₁ 1 = sf ∧ x₂ 0 = v₀ ∧ x₂ 1 = vf} := rfl

/-- Membership characterization of `diDynamicsSet`. -/
@[simp, grind =]
lemma mem_diDynamicsSet_iff {s₀ sf v₀ vf : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ diDynamicsSet s₀ sf v₀ vf ↔
      ∃ x₁ x₂ : ℝ → ℝ,
        AbsolutelyContinuousOnInterval x₁ 0 1 ∧
        AbsolutelyContinuousOnInterval x₂ 0 1 ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₁ (x₂ t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₂ (u t) t) ∧
        x₁ 0 = s₀ ∧ x₁ 1 = sf ∧ x₂ 0 = v₀ ∧ x₂ 1 = vf := Iff.rfl

private lemma ac_one_sub : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) 0 1 := by
  have h : LipschitzWith 1 (fun t : ℝ ↦ 1 - t) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg,
      NNReal.coe_one, one_mul]
  exact h.lipschitzOnWith.absolutelyContinuousOnInterval

private lemma ae_hasDerivAt_one_sub :
    ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t :=
  ae_of_all _ fun t _ ↦ by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)

/-- Integral moment characterization of `diDynamicsSet`. -/
theorem mem_diDynamicsSet_iff_integrals {s₀ sf v₀ vf : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ diDynamicsSet s₀ sf v₀ vf ↔
      (∫ t in (0 : ℝ)..1, u t = vf - v₀) ∧
        (∫ t in (0 : ℝ)..1, (1 - t) * u t = sf - s₀ - v₀) := by
  have hu_int : IntegrableOn u (Icc (0 : ℝ) 1) := integrableOn_Icc_of_lp u
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, hd₁, hd₂, h10, h11, h20, h21⟩
    have hx₂_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hu_int).mp ⟨hx₂, hd₂⟩
    have hfirst : ∫ t in (0 : ℝ)..1, u t = vf - v₀ := by
      have h := hx₂_eq 1 ⟨zero_le_one, le_rfl⟩; linarith
    have hx₂_int : IntegrableOn x₂ (Icc (0 : ℝ) 1) := by
      have hc := hx₂.continuousOn; rw [uIcc_of_le zero_le_one] at hc; exact hc.integrableOn_Icc
    have hx₁_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hx₂_int).mp ⟨hx₁, hd₁⟩
    have hx₁_int : ∫ t in (0 : ℝ)..1, x₂ t = sf - s₀ := by
      have h := hx₁_eq 1 ⟨zero_le_one, le_rfl⟩; linarith
    have hibp := ac_one_sub.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hx₂
      ae_hasDerivAt_one_sub (ae_Ioc_of_ae_Icc hd₂)
    have hneg : ∫ t in (0 : ℝ)..1, (-1 : ℝ) * x₂ t = -(sf - s₀) := by
      rw [intervalIntegral.integral_const_mul, hx₁_int]; ring
    exact ⟨hfirst, by linarith⟩
  · rintro ⟨h1, h2⟩
    let x₂ : ℝ → ℝ := fun t ↦ v₀ + ∫ τ in (0 : ℝ)..t, u τ
    have hx₂_prop :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x₂) zero_le_one hu_int).mpr fun t _ ↦ by simp [x₂]
    have hx₂_int : IntegrableOn x₂ (Icc (0 : ℝ) 1) := by
      have hc := hx₂_prop.1.continuousOn; rw [uIcc_of_le zero_le_one] at hc
      exact hc.integrableOn_Icc
    let x₁ : ℝ → ℝ := fun t ↦ s₀ + ∫ τ in (0 : ℝ)..t, x₂ τ
    have hx₁_prop :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x₁) zero_le_one hx₂_int).mpr fun t _ ↦ by simp [x₁]
    have hibp := ac_one_sub.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hx₂_prop.1
      ae_hasDerivAt_one_sub (ae_Ioc_of_ae_Icc hx₂_prop.2)
    have hneg : ∫ t in (0 : ℝ)..1, (-1 : ℝ) * x₂ t = -(∫ t in (0 : ℝ)..1, x₂ t) := by
      rw [intervalIntegral.integral_const_mul]; ring
    exact ⟨x₁, x₂, hx₁_prop.1, hx₂_prop.1, hx₁_prop.2, hx₂_prop.2, by simp [x₁],
      by dsimp only [x₁]; linarith [show x₂ 0 = v₀ by simp [x₂], show x₂ 1 = vf by simp [x₂, h1]],
      by simp [x₂], by simp [x₂, h1]⟩

private lemma toLp_mem_diDynamicsSet_of_integrals {s₀ sf v₀ vf : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (h1 : ∫ t in (0 : ℝ)..1, f t = vf - v₀)
    (h2 : ∫ t in (0 : ℝ)..1, (1 - t) * f t = sf - s₀ - v₀) :
    hf.toLp f ∈ diDynamicsSet s₀ sf v₀ vf := by
  rw [mem_diDynamicsSet_iff_integrals, intervalIntegral_toLp_eq,
    intervalIntegral_one_sub_mul_toLp_eq]
  exact ⟨h1, h2⟩

/-- `diDynamicsSet s₀ sf v₀ vf` is convex. -/
theorem convex_diDynamicsSet (s₀ sf v₀ vf : ℝ) :
    Convex ℝ (diDynamicsSet s₀ sf v₀ vf) := by
  intro u hu v hv a b _ _ hab
  rw [mem_diDynamicsSet_iff_integrals] at hu hv ⊢
  have hau : (a • u + b • v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ a * u t + b * v t := by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v] with
      t hadd hsu hsv
    simp only [hadd, Pi.add_apply, hsu, hsv, Pi.smul_apply, smul_eq_mul]
  have hi₁ : (∫ t in (0 : ℝ)..1, (a • u + b • v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) =
      ∫ t in (0 : ℝ)..1, (a * u t + b * v t) :=
    intervalIntegral.integral_congr_ae (ae_Ioc_of_ae_Icc hau)
  have hi₂ : (∫ t in (0 : ℝ)..1, (1 - t) *
        (a • u + b • v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) =
      ∫ t in (0 : ℝ)..1, (a * ((1 - t) * u t) + b * ((1 - t) * v t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_Ioc_of_ae_Icc hau] with t ht hmem; rw [ht hmem]; ring
  rw [hi₁, hi₂, intervalIntegral.integral_add
      ((intervalIntegrable_of_lp u).const_mul a) ((intervalIntegrable_of_lp v).const_mul b),
    intervalIntegral.integral_add ((intervalIntegrable_one_sub_mul_of_lp u).const_mul a)
      ((intervalIntegrable_one_sub_mul_of_lp v).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hu.1, hv.1, hu.2, hv.2]
  exact ⟨by linear_combination (vf - v₀) * hab, by linear_combination (sf - s₀ - v₀) * hab⟩

/-- `diDynamicsSet s₀ sf v₀ vf` is closed. -/
theorem isClosed_diDynamicsSet (s₀ sf v₀ vf : ℝ) :
    IsClosed (diDynamicsSet s₀ sf v₀ vf) := by
  let h1 := memLp_of_continuousOn_Icc_real (continuousOn_const (c := (1 : ℝ)))
  let h2 := memLp_of_continuousOn_Icc_real
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc 0 1))
  let φ₁ := h1.toLp fun _ ↦ 1
  let φ₂ := h2.toLp fun t ↦ 1 - t
  have hφ₁ : ∀ u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)), ⟪φ₁, u⟫_ℝ = ∫ t in (0 : ℝ)..1, u t :=
    fun u ↦ by
      rw [L2.inner_def, ← integral_Icc_eq_intervalIntegral]
      refine integral_congr_ae ?_
      filter_upwards [h1.coeFn_toLp] with t ht
      rw [ht]; simp only [RCLike.inner_apply, conj_trivial, mul_one]
  have hφ₂ : ∀ u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      ⟪φ₂, u⟫_ℝ = ∫ t in (0 : ℝ)..1, (1 - t) * u t := fun u ↦ by
    rw [L2.inner_def, ← integral_Icc_eq_intervalIntegral]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with t ht
    rw [ht]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hset : diDynamicsSet s₀ sf v₀ vf =
      ((innerSL ℝ φ₁ ⁻¹' {vf - v₀}) ∩ (innerSL ℝ φ₂ ⁻¹' {sf - s₀ - v₀})) := by
    ext u
    simp only [mem_diDynamicsSet_iff_integrals, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, innerSL_apply_apply, hφ₁, hφ₂]
  rw [hset]
  exact (isClosed_singleton.preimage (innerSL ℝ φ₁).continuous).inter
    (isClosed_singleton.preimage (innerSL ℝ φ₂).continuous)

/-- `diDynamicsSet s₀ sf v₀ vf` is nonempty for all boundary data. -/
theorem nonempty_diDynamicsSet (s₀ sf v₀ vf : ℝ) : (diDynamicsSet s₀ sf v₀ vf).Nonempty := by
  let α : ℝ := 6 * (v₀ + vf) - 12 * (sf - s₀)
  let β : ℝ := 6 * (sf - s₀) - 4 * v₀ - 2 * vf
  refine ⟨_, toLp_mem_diDynamicsSet_of_integrals
    (memLp_of_continuousOn_Icc_real
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ α * t + β) (Icc 0 1))) ?_ ?_⟩
  · rw [integral_affine_zero_one]; dsimp only [α, β]; ring
  · rw [integral_one_sub_mul_affine_zero_one]; dsimp only [α, β]; ring

/-- The $L^2$ box constraint set `{u | |u(t)| ≤ a a.e. on [0, 1]}` for Problem `(PDI)`. -/
def diBoxSet (a : ℝ) : Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  {u | ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |u t| ≤ a}

/-- Definitional unfolding of `diBoxSet`. -/
lemma diBoxSet_def (a : ℝ) :
    diBoxSet a = {u | ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |u t| ≤ a} := rfl

/-- Membership characterization of `diBoxSet`. -/
@[simp, grind =]
lemma mem_diBoxSet_iff {a : ℝ} {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ diBoxSet a ↔ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |u t| ≤ a := Iff.rfl

/-- `diBoxSet a` is convex. -/
theorem convex_diBoxSet (a : ℝ) : Convex ℝ (diBoxSet a) := by
  intro u hu v hv α β hα hβ hab
  rw [mem_diBoxSet_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (α • u) (β • v), Lp.coeFn_smul α u, Lp.coeFn_smul β v]
    with t hut hvt hadd hsu hsv
  have hval : (α • u + β • v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t =
      α * u t + β * v t := by simp only [hadd, Pi.add_apply, hsu, hsv, Pi.smul_apply, smul_eq_mul]
  rw [hval]
  calc |α * u t + β * v t| ≤ |α * u t| + |β * v t| := abs_add_le _ _
    _ = α * |u t| + β * |v t| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    _ ≤ α * a + β * a := by gcongr
    _ = a := by rw [← add_mul, hab, one_mul]

/-- `diBoxSet a` is closed. -/
theorem isClosed_diBoxSet (a : ℝ) : IsClosed (diBoxSet a) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f u hf hlim
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmem_all : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ n : ℕ, |f (φ n) t| ≤ a :=
    ae_all_iff.mpr fun n ↦ hf (φ n)
  rw [mem_diBoxSet_iff]
  filter_upwards [hφ_ae, hmem_all] with t ht_lim ht_mem
  exact le_of_tendsto' ht_lim.abs ht_mem

/-- `diBoxSet a` is nonempty whenever `0 ≤ a`. -/
theorem nonempty_diBoxSet {a : ℝ} (ha : 0 ≤ a) : (diBoxSet a).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_diBoxSet_iff]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))] with t ht
  rw [ht, Pi.zero_apply, abs_zero]; exact ha

/-- First affine-gap coefficient `c₁` in the closed-form projection onto `diDynamicsSet`. -/
noncomputable def diProjACoeff1 (s₀ sf v₀ vf : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ :=
  12 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) -
    6 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ)

/-- Definitional unfolding of `diProjACoeff1`. -/
lemma diProjACoeff1_def (s₀ sf v₀ vf : ℝ) (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diProjACoeff1 s₀ sf v₀ vf u =
      12 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) -
        6 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ) := rfl

/-- Evaluation formula for `diProjACoeff1`. -/
@[simp, grind =]
lemma diProjACoeff1_apply (s₀ sf v₀ vf : ℝ) (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diProjACoeff1 s₀ sf v₀ vf u =
      12 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) -
        6 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ) := rfl

/-- Second affine-gap coefficient `c₂` in the closed-form projection onto `diDynamicsSet`. -/
noncomputable def diProjACoeff2 (s₀ sf v₀ vf : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ :=
  -6 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) +
    2 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ)

/-- Definitional unfolding of `diProjACoeff2`. -/
lemma diProjACoeff2_def (s₀ sf v₀ vf : ℝ) (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diProjACoeff2 s₀ sf v₀ vf u =
      -6 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) +
        2 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ) := rfl

/-- Evaluation formula for `diProjACoeff2`. -/
@[simp, grind =]
lemma diProjACoeff2_apply (s₀ sf v₀ vf : ℝ) (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diProjACoeff2 s₀ sf v₀ vf u =
      -6 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) +
        2 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ) := rfl

private lemma inner_affine_sub_eq_zero_of_mem_diDynamicsSet {s₀ sf v₀ vf c₁ c₂ : ℝ}
    {v p q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hp : p ∈ diDynamicsSet s₀ sf v₀ vf) (hq : q ∈ diDynamicsSet s₀ sf v₀ vf)
    (hv : v =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂) :
    ⟪v, q - p⟫_ℝ = 0 := by
  rw [mem_diDynamicsSet_iff_integrals] at hq hp
  have hq₁ : ∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    calc ∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
      _ = ∫ t in (0 : ℝ)..1, (q t - p t) := intervalIntegral.integral_congr_ae
          (ae_Ioc_of_ae_Icc (Lp.coeFn_sub q p))
      _ = 0 := by rw [intervalIntegral.integral_sub (intervalIntegrable_of_lp q)
          (intervalIntegrable_of_lp p), hq.1, hp.1, sub_self]
  have hq₂ : ∫ t in (0 : ℝ)..1,
      (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    calc ∫ t in (0 : ℝ)..1, (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
      _ = ∫ t in (0 : ℝ)..1, ((1 - t) * q t - (1 - t) * p t) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_Ioc_of_ae_Icc (Lp.coeFn_sub q p)] with t ht hmem
          rw [ht hmem, Pi.sub_apply]; ring
      _ = 0 := by rw [intervalIntegral.integral_sub (intervalIntegrable_one_sub_mul_of_lp q)
          (intervalIntegrable_one_sub_mul_of_lp p), hq.2, hp.2, sub_self]
  have hqt : ∫ t in (0 : ℝ)..1,
      t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    have hsub : (fun t : ℝ ↦ t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) =
        fun t : ℝ ↦ (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t -
          (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t := by ext t; ring
    rw [hsub, intervalIntegral.integral_sub (intervalIntegrable_of_lp (q - p))
      (intervalIntegrable_one_sub_mul_of_lp (q - p)), hq₁, hq₂, sub_zero]
  rw [L2.inner_def, integral_Icc_eq_intervalIntegral]
  have hint_eq : (∫ t in (0 : ℝ)..1, ⟪v t, (q - p) t⟫_ℝ) =
      c₁ * (∫ t in (0 : ℝ)..1, t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) +
        c₂ * (∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) := by
    rw [← intervalIntegral.integral_const_mul c₁, ← intervalIntegral.integral_const_mul c₂,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_of_lp (q - p)).continuousOn_mul (by fun_prop) |>.const_mul c₁)
        ((intervalIntegrable_of_lp (q - p)).const_mul c₂)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_Ioc_of_ae_Icc hv] with t ht hmem
    rw [RCLike.inner_apply, conj_trivial, ht hmem]; ring
  rw [hint_eq, hqt, hq₁, mul_zero, mul_zero, add_zero]

/-- Closed-form Hilbert nearest-point projection onto `diDynamicsSet s₀ sf v₀ vf`
(`\eqref{eqn:projA}`). -/
theorem nearestPointProj_diDynamicsSet_ae_eq (s₀ sf v₀ vf : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) u =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ u t + diProjACoeff1 s₀ sf v₀ vf u * t + diProjACoeff2 s₀ sf v₀ vf u := by
  let c₁ := diProjACoeff1 s₀ sf v₀ vf u
  let c₂ := diProjACoeff2 s₀ sf v₀ vf u
  have haff_memLp := memLp_of_continuousOn_Icc_real
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ c₁ * t + c₂) (Icc 0 1))
  let affLp := haff_memLp.toLp fun t ↦ c₁ * t + c₂
  let p := u + affLp
  have hp_ae : p =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ u t + c₁ * t + c₂ := by
    filter_upwards [Lp.coeFn_add u affLp, haff_memLp.coeFn_toLp] with t hadd hto
    dsimp only [p]; rw [hadd, Pi.add_apply, hto]; ring
  have hp_mem : p ∈ diDynamicsSet s₀ sf v₀ vf := by
    rw [mem_diDynamicsSet_iff_integrals]
    have hi₁ : (∫ t in (0 : ℝ)..1, (p : ℝ → ℝ) t) =
        (∫ t in (0 : ℝ)..1, u t) + (∫ t in (0 : ℝ)..1, (c₁ * t + c₂)) := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_of_lp u)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_Ioc_of_ae_Icc hp_ae] with t ht hmem; rw [ht hmem]; ring
    have hi₂ : (∫ t in (0 : ℝ)..1, (1 - t) * (p : ℝ → ℝ) t) =
        (∫ t in (0 : ℝ)..1, (1 - t) * u t) + (∫ t in (0 : ℝ)..1, (1 - t) * (c₁ * t + c₂)) := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_one_sub_mul_of_lp u)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_Ioc_of_ae_Icc hp_ae] with t ht hmem; rw [ht hmem]; ring
    rw [hi₁, hi₂, integral_affine_zero_one, integral_one_sub_mul_affine_zero_one]
    dsimp only [c₁, c₂, diProjACoeff1_apply, diProjACoeff2_apply]
    constructor <;> ring
  have hup_ae : u - p =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ (-c₁) * t + (-c₂) := by
    have hsub : u - p = -affLp := by dsimp only [p]; abel
    filter_upwards [Lp.coeFn_neg affLp, haff_memLp.coeFn_toLp] with t hneg hto
    rw [hsub, hneg, Pi.neg_apply, hto]; ring
  have hp_proj : p ∈ Metric.metricProjSet (diDynamicsSet s₀ sf v₀ vf) u := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_diDynamicsSet s₀ sf v₀ vf)]
    exact ⟨hp_mem, fun q hq ↦ (inner_affine_sub_eq_zero_of_mem_diDynamicsSet hp_mem hq hup_ae).le⟩
  have hunp : u ∈ Metric.unpSet (diDynamicsSet s₀ sf v₀ vf) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_diDynamicsSet s₀ sf v₀ vf)
      (isClosed_diDynamicsSet s₀ sf v₀ vf) (convex_diDynamicsSet s₀ sf v₀ vf)]
    trivial
  rw [← Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_proj]
  exact hp_ae

/-- Closed-form Hilbert nearest-point projection onto `diBoxSet a` for `0 ≤ a`
(`\eqref{eqn:projB}`). -/
theorem nearestPointProj_diBoxSet_ae_eq {a : ℝ} (ha : 0 ≤ a)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Metric.nearestPointProj (diBoxSet a) u =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ if a ≤ u t then a else if u t ≤ -a then -a else u t := by
  have ha2 : -a ≤ a := by linarith
  let pFun : ℝ → ℝ := fun t ↦ (Set.projIcc (-a) a ha2 (u t) : ℝ)
  have hpFun_eq : ∀ t, pFun t = if a ≤ u t then a else if u t ≤ -a then -a else u t := fun t ↦ by
    dsimp only [pFun]; split_ifs with h1 h2
    · exact congrArg Subtype.val (Set.projIcc_of_right_le ha2 h1)
    · exact congrArg Subtype.val (Set.projIcc_of_le_left ha2 h2)
    · exact congrArg Subtype.val (Set.projIcc_of_mem ha2 ⟨(not_le.mp h2).le, (not_le.mp h1).le⟩)
  have hpFun_bound : ∀ t, |pFun t| ≤ a := fun t ↦
    abs_le.mpr (Set.projIcc (-a) a ha2 (u t)).property
  have hpFun_memLp : MemLp pFun 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc
    MemLp.of_bound (continuous_projIcc.subtype_val.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)) a (ae_of_all _ hpFun_bound)
  let p := hpFun_memLp.toLp pFun
  have hp_ae : p =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] pFun := hpFun_memLp.coeFn_toLp
  have hp_mem : p ∈ diBoxSet a := by
    rw [mem_diBoxSet_iff]; filter_upwards [hp_ae] with t ht; rw [ht]; exact hpFun_bound t
  have hp_proj : p ∈ Metric.metricProjSet (diBoxSet a) u := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_diBoxSet a)]
    refine ⟨hp_mem, fun q hq ↦ ?_⟩
    rw [L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hp_ae, hq, Lp.coeFn_sub u p, Lp.coeFn_sub q p] with t ht hqt hup hqp
    change ⟪(u - p) t, (q - p) t⟫_ℝ ≤ 0
    rw [hup, hqp, Pi.sub_apply, Pi.sub_apply, ht, RCLike.inner_apply, conj_trivial]
    have hq_icc : q t ∈ Icc (-a) a := abs_le.mp hqt
    dsimp only [pFun]
    rcases le_total (u t) (-a) with hle | hge
    · rw [congrArg Subtype.val (Set.projIcc_of_le_left ha2 hle)]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq_icc.1) (sub_nonpos.mpr hle)
    · rcases le_total (u t) a with hle2 | hge2
      · rw [congrArg Subtype.val (Set.projIcc_of_mem ha2 ⟨hge, hle2⟩), sub_self, mul_zero]
      · rw [congrArg Subtype.val (Set.projIcc_of_right_le ha2 hge2)]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq_icc.2) (sub_nonneg.mpr hge2)
  have hunp : u ∈ Metric.unpSet (diBoxSet a) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_diBoxSet ha)
      (isClosed_diBoxSet a) (convex_diBoxSet a)]
    trivial
  rw [← Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_proj]
  filter_upwards [hp_ae] with t ht; rw [ht, hpFun_eq]

end ConstraintSets

end Papers.arxiv_2602_07851
