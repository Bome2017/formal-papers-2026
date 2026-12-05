module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import PaperLib.Geometry.PlanarCurve.ConvexCurve
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_07603.BilliardBasics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Interval

/-!
# Closed Convex Smooth Planar Caustic Curves

Geometric framework for closed strictly convex smooth planar curves with non-vanishing curvature
used as billiard caustics in Grigoriy Yakovlev, *"Mathematical Billiards"* (`arXiv:2608.07603`,
Section 2, Lemma 2, `main.tex` lines 212–262): shared planar calculus helpers,
`ClosedConvexSmoothCurve`, orientation reversal `reverse` and canonical orientation `orient`,
Jordan-curve / `TauCeti.filledHull` identification, `unitTangent` and `turningAngle`, strict
convexity relative to tangent lines, and instantiation on ellipses `ellipseClosedConvexSmoothCurve`.

## Main declarations

- `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve`, `ClosedConvexSmoothCurve.reverse`,
  `ClosedConvexSmoothCurve.orient`, `ClosedConvexSmoothCurve.unitTangent`,
  `ClosedConvexSmoothCurve.turningAngle`, `ClosedConvexSmoothCurve.planarDet_deriv_sub_pos`,
  `Papers.arxiv_2608_07603.ellipseClosedConvexSmoothCurve`.

## Source correspondence

`main.tex`, lines 212–262.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Shared planar calculus and bilinear helpers on `ℝ × ℝ` -/

section PlanarCalculusHelpers

/-- Continuous `ℝ`-linear equivalence `(ℝ × ℝ) ≃L[ℝ] ℂ` identifying `(x, y)` with `x + i y`. -/
def complexOfProdCLE : (ℝ × ℝ) ≃L[ℝ] ℂ where
  toFun := complexOfProd
  invFun := prodOfComplex
  left_inv := prodOfComplex_complexOfProd
  right_inv := complexOfProd_prodOfComplex
  map_add' := complexOfProd_add
  map_smul' c p := by apply Complex.ext <;> simp
  continuous_toFun := by
    have hc : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
    refine hc.congr fun p ↦ Complex.ext ?_ ?_ <;> simp
  continuous_invFun := Complex.continuous_re.prodMk Complex.continuous_im

@[simp] lemma complexOfProdCLE_apply (p : ℝ × ℝ) : complexOfProdCLE p = complexOfProd p := rfl
@[simp] lemma complexOfProdCLE_symm_apply (z : ℂ) : complexOfProdCLE.symm z = prodOfComplex z := rfl

/-- Derivative of `complexOfProd ∘ f` equals `complexOfProd (deriv f t)`. -/
lemma complexOfProd_comp_deriv {f : ℝ → ℝ × ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ complexOfProd (f s)) t = complexOfProd (deriv f t) :=
  (complexOfProdCLE.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

/-- Product rule for `HasDerivAt` into a product of normed spaces. -/
lemma hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s, g s)) (f', g') t :=
  ((hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt).congr_deriv (by simp)

/-- If `f : ℝ → E` is `C^∞`, then `deriv f` is also `C^∞`. -/
lemma contDiff_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  rw [contDiff_infty] at hf ⊢; intro n
  exact (contDiff_succ_iff_deriv.mp (hf (n + 1) : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) f)).2.2

/-- If `f : ℝ → ℝ` is `C^∞`, then `x ↦ ∫ t in a..x, f t` is `C^∞`. -/
lemma contDiff_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in a..x, f t) := by
  rw [contDiff_infty]; intro n
  have hder : ∀ x : ℝ, HasDerivAt (fun y ↦ ∫ t in a..y, f t) (f x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a x)
      (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuous.continuousAt
  induction n with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦ (hder x).continuousAt)
  | succ m _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hder x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun y ↦ ∫ t in a..y, f t) = f from funext fun x ↦ (hder x).deriv]
    exact (contDiff_infty.mp hf m).of_le (by simp)

/-- `Dynamics.planarNorm` is `C^∞` at every nonzero point `p ∈ ℝ × ℝ`. -/
lemma contDiffAt_planarNorm {p : ℝ × ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ Dynamics.planarNorm p := by
  rw [show Dynamics.planarNorm = fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) from
    funext Dynamics.planarNorm_apply]
  exact (Real.contDiffAt_sqrt (Dynamics.planarNormSq_eq_zero_iff.not.mpr hp)).comp p
    ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))

lemma planarDet_smul_left (c : ℝ) (u v : ℝ × ℝ) :
    Dynamics.planarDet (c • u) v = c * Dynamics.planarDet u v := by
  simp only [Dynamics.planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma planarDet_smul_right (u : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    Dynamics.planarDet u (c • v) = c * Dynamics.planarDet u v := by
  simp only [Dynamics.planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma planarDet_add_right (u v₁ v₂ : ℝ × ℝ) :
    Dynamics.planarDet u (v₁ + v₂) = Dynamics.planarDet u v₁ + Dynamics.planarDet u v₂ := by
  simp only [Dynamics.planarDet_apply, Prod.fst_add, Prod.snd_add]; ring
lemma planarDet_sub_right (u v₁ v₂ : ℝ × ℝ) :
    Dynamics.planarDet u (v₁ - v₂) = Dynamics.planarDet u v₁ - Dynamics.planarDet u v₂ := by
  simp only [Dynamics.planarDet_apply, Prod.fst_sub, Prod.snd_sub]; ring
lemma planarDot_smul_left (c : ℝ) (u v : ℝ × ℝ) :
    Dynamics.planarDot (c • u) v = c * Dynamics.planarDot u v := by
  simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma planarDot_smul_right (u : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    Dynamics.planarDot u (c • v) = c * Dynamics.planarDot u v := by
  simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma planarDot_add_right (u v₁ v₂ : ℝ × ℝ) :
    Dynamics.planarDot u (v₁ + v₂) = Dynamics.planarDot u v₁ + Dynamics.planarDot u v₂ := by
  simp only [Dynamics.planarDot_apply, Prod.fst_add, Prod.snd_add]; ring
lemma planarDot_sub_right (u v₁ v₂ : ℝ × ℝ) :
    Dynamics.planarDot u (v₁ - v₂) = Dynamics.planarDot u v₁ - Dynamics.planarDot u v₂ := by
  simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub]; ring

end PlanarCalculusHelpers

/-! ### Closed Convex Smooth Planar Curves with Non-Zero Curvature -/

section ClosedConvexSmoothCurves

/-- A `T`-periodic (`0 < T`) smooth (`C^∞`) regular simple closed planar curve with non-vanishing
curvature whose trace is the frontier of a compact convex planar region with nonempty interior. -/
structure ClosedConvexSmoothCurve where
  /-- Smooth periodic parameterization `ℝ → ℝ × ℝ`. -/
  curve : ℝ → ℝ × ℝ
  /-- Fundamental positive period `T > 0`. -/
  period : ℝ
  /-- Compact convex region bounded by `Set.range curve`. -/
  region : Set (ℝ × ℝ)
  /-- Positivity of the period. -/
  period_pos : 0 < period
  /-- Smoothness (`C^∞`) of the parameterization. -/
  contDiff : ContDiff ℝ ∞ curve
  /-- Periodicity `curve (t + period) = curve t`. -/
  periodic : Function.Periodic curve period
  /-- Non-vanishing velocity `deriv curve t ≠ 0` everywhere. -/
  regular : ∀ t : ℝ, deriv curve t ≠ 0
  /-- Simplicity of the closed curve on `[0, period)`. -/
  injOn : Set.InjOn curve (Set.Ico 0 period)
  /-- Non-vanishing planar curvature determinant `det(γ'(t), γ''(t)) ≠ 0`. -/
  curvature_ne_zero : ∀ t : ℝ, Dynamics.planarDet (deriv curve t) (deriv (deriv curve) t) ≠ 0
  /-- Compactness of the enclosed region. -/
  isCompact_region : IsCompact region
  /-- Convexity of the enclosed region. -/
  convex_region : Convex ℝ region
  /-- Nonemptiness of the interior of the enclosed region. -/
  interior_nonempty : (interior region).Nonempty
  /-- Identification of `Set.range curve` with `frontier region`. -/
  range_eq_frontier : Set.range curve = frontier region

namespace ClosedConvexSmoothCurve

lemma mem_region (γ : ClosedConvexSmoothCurve) (t : ℝ) : γ.curve t ∈ γ.region :=
  γ.isCompact_region.isClosed.frontier_subset (γ.range_eq_frontier ▸ Set.mem_range_self t)
lemma notMem_interior (γ : ClosedConvexSmoothCurve) (t : ℝ) : γ.curve t ∉ interior γ.region :=
  (γ.range_eq_frontier ▸ Set.mem_range_self t).2

/-- Period-reduction of an arbitrary parameter `s` into `[t₀, t₀ + period)`. -/
lemma exists_mem_Ico_curve_eq (γ : ClosedConvexSmoothCurve) (t₀ s : ℝ) :
    ∃ r ∈ Set.Ico t₀ (t₀ + γ.period), γ.curve s = γ.curve r ∧
      ∃ k : ℤ, s = r + k * γ.period := by
  let k : ℤ := ⌊(s - t₀) / γ.period⌋; let r : ℝ := s - (k : ℝ) * γ.period
  have h1 := (le_div_iff₀ γ.period_pos).mp (Int.floor_le ((s - t₀) / γ.period))
  have h2 := (div_lt_iff₀ γ.period_pos).mp (Int.lt_floor_add_one ((s - t₀) / γ.period))
  refine ⟨r, ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩, ?_, k, by dsimp [r]; ring⟩
  conv_lhs => rw [show s = r + (k : ℝ) * γ.period by dsimp [r]; ring]
  exact γ.periodic.int_mul k r

lemma curve_eq_iff (γ : ClosedConvexSmoothCurve) {s t : ℝ} :
    γ.curve s = γ.curve t ↔ ∃ k : ℤ, s = t + k * γ.period := by
  refine ⟨fun hst ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ γ.periodic.int_mul k t⟩
  obtain ⟨rs, hrs, hrs_eq, ks, hks⟩ := γ.exists_mem_Ico_curve_eq 0 s
  obtain ⟨rt, hrt, hrt_eq, kt, hkt⟩ := γ.exists_mem_Ico_curve_eq 0 t
  have h0 := γ.injOn (by simpa using hrs) (by simpa using hrt)
    (hrs_eq.symm.trans (hst.trans hrt_eq))
  exact ⟨ks - kt, by push_cast; linarith⟩

lemma image_Icc_eq_range (γ : ClosedConvexSmoothCurve) :
    γ.curve '' Set.Icc 0 γ.period = Set.range γ.curve := by
  refine Subset.antisymm (image_subset_range _ _) fun _ ⟨t, ht⟩ ↦ ?_
  obtain ⟨r, hr, hr_eq, _⟩ := γ.exists_mem_Ico_curve_eq 0 t
  exact ⟨r, Ico_subset_Icc_self (by simpa using hr), ht ▸ hr_eq.symm⟩

lemma continuous_deriv (γ : ClosedConvexSmoothCurve) : Continuous (deriv γ.curve) :=
  (contDiff_deriv_infty γ.contDiff).continuous
lemma periodic_deriv (γ : ClosedConvexSmoothCurve) :
    Function.Periodic (deriv γ.curve) γ.period := fun t ↦ by
  have h := (γ.contDiff.differentiable (by simp) (t + γ.period)).hasDerivAt.scomp t
    ((hasDerivAt_id' t).add_const γ.period)
  rw [show (γ.curve ∘ fun x ↦ x + γ.period) = γ.curve from funext γ.periodic, one_smul] at h
  exact h.deriv.symm

/-- A `ClosedConvexSmoothCurve` is positively oriented (counterclockwise) when its signed
curvature determinant `det(γ'(t), γ''(t))` is strictly positive everywhere. -/
def IsPositivelyOriented (γ : ClosedConvexSmoothCurve) : Prop :=
  ∀ t : ℝ, 0 < Dynamics.planarDet (deriv γ.curve t) (deriv (deriv γ.curve) t)
lemma isPositivelyOriented_def (γ : ClosedConvexSmoothCurve) :
    γ.IsPositivelyOriented =
      (∀ t : ℝ, 0 < Dynamics.planarDet (deriv γ.curve t) (deriv (deriv γ.curve) t)) := rfl
@[simp, grind =] lemma isPositivelyOriented_iff (γ : ClosedConvexSmoothCurve) :
    γ.IsPositivelyOriented ↔
      ∀ t : ℝ, 0 < Dynamics.planarDet (deriv γ.curve t) (deriv (deriv γ.curve) t) := Iff.rfl

private lemma curvature_sign_const (γ : ClosedConvexSmoothCurve) :
    (∀ t : ℝ, 0 < Dynamics.planarDet (deriv γ.curve t) (deriv (deriv γ.curve) t)) ∨
    (∀ t : ℝ, Dynamics.planarDet (deriv γ.curve t) (deriv (deriv γ.curve) t) < 0) := by
  let f : ℝ → ℝ := fun t ↦ Dynamics.planarDet (deriv γ.curve t) (deriv (deriv γ.curve) t)
  have hf_cont : Continuous f := by
    have := γ.continuous_deriv
    have := (contDiff_deriv_infty (contDiff_deriv_infty γ.contDiff)).continuous
    change Continuous fun t ↦ (deriv γ.curve t).1 * (deriv (deriv γ.curve) t).2 -
      (deriv γ.curve t).2 * (deriv (deriv γ.curve) t).1; fun_prop
  have hsame : ∀ t : ℝ, 0 < f 0 * f t := fun t ↦ by
    by_contra hle; push Not at hle
    have h0 : (0 : ℝ) ∈ Set.uIcc (f 0) (f t) := by
      rcases lt_or_gt_of_ne (γ.curvature_ne_zero 0) with ha | ha <;>
      rcases lt_or_gt_of_ne (γ.curvature_ne_zero t) with hb | hb
      · exact absurd (mul_pos_of_neg_of_neg ha hb) hle.not_gt
      · exact Set.mem_uIcc.mpr (Or.inl ⟨ha.le, hb.le⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨hb.le, ha.le⟩)
      · exact absurd (mul_pos ha hb) hle.not_gt
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hf_cont.continuousOn h0
    exact γ.curvature_ne_zero c hc
  rcases lt_or_gt_of_ne (γ.curvature_ne_zero 0) with hneg | hpos
  · exact Or.inr fun t ↦ neg_of_mul_pos_right (hsame t) hneg.le
  · exact Or.inl fun t ↦ pos_of_mul_pos_right (hsame t) hpos.le

private lemma reverse_deriv_eq (γ : ClosedConvexSmoothCurve) :
    deriv (fun s ↦ γ.curve (-s)) = fun s ↦ -deriv γ.curve (-s) := funext fun s ↦ by
  simpa only [Function.comp_def, neg_one_smul] using
    ((γ.contDiff.differentiable (by simp) (-s)).hasDerivAt.scomp s (hasDerivAt_neg s)).deriv

private lemma reverse_curvature_det (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    Dynamics.planarDet (deriv (fun s ↦ γ.curve (-s)) t)
      (deriv (deriv (fun s ↦ γ.curve (-s))) t) =
      -Dynamics.planarDet (deriv γ.curve (-t)) (deriv (deriv γ.curve) (-t)) := by
  have hdd : deriv (deriv (fun s ↦ γ.curve (-s))) t = deriv (deriv γ.curve) (-t) := by
    rw [γ.reverse_deriv_eq]
    have h := (((contDiff_deriv_infty γ.contDiff).differentiable (by simp) (-t)).hasDerivAt.scomp
      t (hasDerivAt_neg t)).neg
    simpa only [Function.comp_def, Pi.neg_def, neg_one_smul, neg_neg] using h.deriv
  rw [hdd, γ.reverse_deriv_eq]; simp only [Dynamics.planarDet_apply, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Orientation reversal `t ↦ γ.curve (-t)` of a `ClosedConvexSmoothCurve`. -/
def reverse (γ : ClosedConvexSmoothCurve) : ClosedConvexSmoothCurve where
  curve t := γ.curve (-t)
  period := γ.period
  region := γ.region
  period_pos := by exact γ.period_pos
  contDiff := by exact γ.contDiff.comp contDiff_neg
  periodic := by
    intro t; change γ.curve (-(t + γ.period)) = γ.curve (-t)
    rw [γ.curve_eq_iff]; exact ⟨-1, by push_cast; ring⟩
  regular := by intro t; rw [γ.reverse_deriv_eq]; exact neg_ne_zero.mpr (γ.regular (-t))
  injOn := by
    intro s hs t ht hst
    obtain ⟨k, hk⟩ := γ.curve_eq_iff.mp hst
    have h1 : (-1 : ℤ) < k := Int.cast_lt.mp (by
      simpa using (show (-1 : ℝ) < k by nlinarith [γ.period_pos, hs.2, ht.1, hk]))
    have h2 : k < (1 : ℤ) := Int.cast_lt.mp (by
      simpa using (show (k : ℝ) < 1 by nlinarith [γ.period_pos, hs.1, ht.2, hk]))
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk; linarith
  curvature_ne_zero := by
    intro t; rw [γ.reverse_curvature_det]; exact neg_ne_zero.mpr (γ.curvature_ne_zero (-t))
  isCompact_region := by exact γ.isCompact_region
  convex_region := by exact γ.convex_region
  interior_nonempty := by exact γ.interior_nonempty
  range_eq_frontier := by
    rw [← γ.range_eq_frontier]; ext p
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩

@[simp] lemma reverse_curve (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    γ.reverse.curve t = γ.curve (-t) := rfl
@[simp] lemma reverse_period (γ : ClosedConvexSmoothCurve) : γ.reverse.period = γ.period := rfl
@[simp] lemma reverse_region (γ : ClosedConvexSmoothCurve) : γ.reverse.region = γ.region := rfl

lemma isPositivelyOriented_or_reverse (γ : ClosedConvexSmoothCurve) :
    γ.IsPositivelyOriented ∨ γ.reverse.IsPositivelyOriented := by
  rcases γ.curvature_sign_const with hpos | hneg
  · exact Or.inl hpos
  · exact Or.inr fun t ↦ by
      change 0 < Dynamics.planarDet (deriv (fun s ↦ γ.curve (-s)) t)
        (deriv (deriv (fun s ↦ γ.curve (-s))) t)
      rw [γ.reverse_curvature_det]; exact neg_pos.mpr (hneg (-t))

/-! #### Jordan curve, filledHull, and turning angle -/

private lemma frontier_interior_eq_frontier (γ : ClosedConvexSmoothCurve) :
    frontier (interior γ.region) = frontier γ.region := by
  have hcl : closure (interior γ.region) = γ.region := by
    rw [γ.convex_region.closure_interior_eq_closure_of_nonempty_interior γ.interior_nonempty,
      γ.isCompact_region.isClosed.closure_eq]
  simp only [frontier, hcl, interior_interior, γ.isCompact_region.isClosed.closure_eq]

lemma isJordanCurve_complex (γ : ClosedConvexSmoothCurve) :
    TauCeti.IsJordanCurve (complexOfProd '' Set.range γ.curve) := by
  let cγ : ℝ → ℂ := fun t ↦ complexOfProd (γ.curve t)
  rw [show complexOfProd '' Set.range γ.curve = cγ '' Set.Icc 0 γ.period by
    rw [← γ.image_Icc_eq_range, Set.image_image]]
  exact TauCeti.isJordanCurve_image_Icc γ.period_pos
    (complexOfProdCLE.continuous.comp γ.contDiff.continuous).continuousOn
    (by simp [cγ, ← γ.periodic 0])
    fun s hs t ht hst ↦ γ.injOn hs ht (complexOfProd_injective hst)

lemma interior_complex_eq_filledHull_sdiff (γ : ClosedConvexSmoothCurve) :
    complexOfProd '' interior γ.region =
      TauCeti.filledHull (complexOfProd '' Set.range γ.curve) \
        (complexOfProd '' Set.range γ.curve) := by
  let C : Set ℂ := complexOfProd '' Set.range γ.curve
  have hC : TauCeti.IsJordanCurve C := γ.isJordanCurve_complex
  have hfr : frontier (complexOfProd '' interior γ.region) = C := by
    change frontier (complexOfProdCLE.toHomeomorph '' interior γ.region) = C
    rw [← complexOfProdCLE.toHomeomorph.image_frontier, γ.frontier_interior_eq_frontier,
      ← γ.range_eq_frontier]; rfl
  have hbdd : Bornology.IsBounded (complexOfProd '' interior γ.region) :=
    (γ.isCompact_region.image complexOfProdCLE.continuous).isBounded.subset
      (Set.image_mono interior_subset)
  have h := (hfr ▸ hC).eq_filledHull_sdiff_of_isOpen_of_isBounded
    (complexOfProdCLE.toHomeomorph.isOpenMap _ isOpen_interior) hbdd
  rwa [hfr] at h

lemma filledHull_complex_eq (γ : ClosedConvexSmoothCurve) :
    TauCeti.filledHull (complexOfProd '' Set.range γ.curve) = complexOfProd '' γ.region := by
  have hcl : closure (complexOfProd '' interior γ.region) = complexOfProd '' γ.region := by
    change closure (complexOfProdCLE.toHomeomorph '' interior γ.region) = _
    rw [← complexOfProdCLE.toHomeomorph.image_closure,
      γ.convex_region.closure_interior_eq_closure_of_nonempty_interior γ.interior_nonempty,
      γ.isCompact_region.isClosed.closure_eq]; rfl
  rw [← γ.isJordanCurve_complex.closure_filledHull_sdiff,
    ← γ.interior_complex_eq_filledHull_sdiff, hcl]

lemma isConvexSimpleClosedCurve (γ : ClosedConvexSmoothCurve) :
    Geometry.IsConvexSimpleClosedCurve (complexOfProd '' Set.range γ.curve) := by
  rw [Geometry.isConvexSimpleClosedCurve_iff]
  refine ⟨γ.isJordanCurve_complex, ?_⟩
  rw [← γ.interior_complex_eq_filledHull_sdiff]
  exact γ.convex_region.interior.linear_image complexOfProdCLE.toLinearMap

/-- Unit tangent vector `u(t) = (1 / planarNorm (γ'(t))) • γ'(t)`. -/
def unitTangent (γ : ClosedConvexSmoothCurve) (t : ℝ) : ℝ × ℝ :=
  (1 / Dynamics.planarNorm (deriv γ.curve t)) • deriv γ.curve t
lemma unitTangent_def (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    γ.unitTangent t = (1 / Dynamics.planarNorm (deriv γ.curve t)) • deriv γ.curve t := rfl
lemma planarNorm_unitTangent (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    Dynamics.planarNorm (γ.unitTangent t) = 1 := by
  have hn := Dynamics.planarNorm_pos_of_ne_zero (γ.regular t)
  rw [unitTangent_def, Dynamics.planarNorm_smul, abs_of_pos (one_div_pos.mpr hn), one_div,
    inv_mul_cancel₀ hn.ne']
lemma unitTangent_ne_zero (γ : ClosedConvexSmoothCurve) (t : ℝ) : γ.unitTangent t ≠ 0 := fun h0 ↦ by
  have h1 := γ.planarNorm_unitTangent t; rw [h0, Dynamics.planarNorm_zero] at h1; norm_num at h1
lemma deriv_eq_planarNorm_smul_unitTangent (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    deriv γ.curve t = Dynamics.planarNorm (deriv γ.curve t) • γ.unitTangent t := by
  have hn := Dynamics.planarNorm_pos_of_ne_zero (γ.regular t)
  rw [unitTangent_def, smul_smul, one_div, mul_inv_cancel₀ hn.ne', one_smul]
lemma periodic_unitTangent (γ : ClosedConvexSmoothCurve) :
    Function.Periodic γ.unitTangent γ.period := fun t ↦ by
  simp only [unitTangent_def, γ.periodic_deriv t]
lemma contDiff_unitTangent (γ : ClosedConvexSmoothCurve) : ContDiff ℝ ∞ γ.unitTangent := by
  have hd_cd := contDiff_deriv_infty γ.contDiff
  have hn_cd : ContDiff ℝ ∞ (fun t ↦ Dynamics.planarNorm (deriv γ.curve t)) :=
    contDiff_iff_contDiffAt.mpr fun t ↦
      (contDiffAt_planarNorm (γ.regular t)).comp t hd_cd.contDiffAt
  exact (contDiff_const.div hn_cd fun t ↦
    (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t)).ne').smul hd_cd

/-- Turning angle `θ(t) = ∫ τ in 0..t, angleDeriv (deriv (complexOfProd ∘ γ.curve)) τ`. -/
def turningAngle (γ : ClosedConvexSmoothCurve) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, TauCeti.angleDeriv (deriv (fun s ↦ complexOfProd (γ.curve s))) τ
lemma turningAngle_def (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    γ.turningAngle t =
      ∫ τ in (0 : ℝ)..t, TauCeti.angleDeriv (deriv (fun s ↦ complexOfProd (γ.curve s))) τ := rfl
@[simp] lemma turningAngle_zero (γ : ClosedConvexSmoothCurve) : γ.turningAngle 0 = 0 := by
  simp [turningAngle_def]

lemma angleDeriv_eq_planarDet_div (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    TauCeti.angleDeriv (deriv (fun s ↦ complexOfProd (γ.curve s))) t =
      Dynamics.planarDet (deriv γ.curve t) (deriv (deriv γ.curve) t) /
        Dynamics.planarNormSq (deriv γ.curve t) := by
  have hd_eq : deriv (fun s ↦ complexOfProd (γ.curve s)) =
      fun s ↦ complexOfProd (deriv γ.curve s) := funext fun s ↦
    complexOfProd_comp_deriv (γ.contDiff.differentiable (by simp) s)
  have hdd_eq : deriv (fun s ↦ complexOfProd (deriv γ.curve s)) t =
      complexOfProd (deriv (deriv γ.curve) t) :=
    complexOfProd_comp_deriv ((contDiff_deriv_infty γ.contDiff).differentiable (by simp) t)
  rw [TauCeti.angleDeriv_apply, hd_eq, hdd_eq, planarDet_eq_im_conj_mul,
    norm_complexOfProd, Dynamics.sq_planarNorm, Dynamics.planarNormSq_apply]

lemma contDiff_angleDeriv (γ : ClosedConvexSmoothCurve) :
    ContDiff ℝ ∞ (TauCeti.angleDeriv (deriv (fun s ↦ complexOfProd (γ.curve s)))) := by
  rw [show TauCeti.angleDeriv (deriv (fun s ↦ complexOfProd (γ.curve s))) =
      fun t ↦ Dynamics.planarDet (deriv γ.curve t) (deriv (deriv γ.curve) t) /
        Dynamics.planarNormSq (deriv γ.curve t) from funext γ.angleDeriv_eq_planarDet_div]
  have hd_cd := contDiff_deriv_infty γ.contDiff
  have hdd_cd := contDiff_deriv_infty hd_cd
  exact (((contDiff_fst.comp hd_cd).mul (contDiff_snd.comp hdd_cd)).sub
    ((contDiff_snd.comp hd_cd).mul (contDiff_fst.comp hdd_cd))).div
    (((contDiff_fst.comp hd_cd).pow 2).add ((contDiff_snd.comp hd_cd).pow 2))
    fun t ↦ Dynamics.planarNormSq_eq_zero_iff.not.mpr (γ.regular t)

lemma periodic_angleDeriv (γ : ClosedConvexSmoothCurve) :
    Function.Periodic (TauCeti.angleDeriv (deriv (fun s ↦ complexOfProd (γ.curve s))))
      γ.period := fun t ↦ by
  have hdd_per : Function.Periodic (deriv (deriv γ.curve)) γ.period := fun s ↦ by
    have h := ((contDiff_deriv_infty γ.contDiff).differentiable
      (by simp) (s + γ.period)).hasDerivAt.scomp s ((hasDerivAt_id' s).add_const γ.period)
    rw [show (deriv γ.curve ∘ fun x ↦ x + γ.period) = deriv γ.curve from funext γ.periodic_deriv,
      one_smul] at h; exact h.deriv.symm
  simp only [γ.angleDeriv_eq_planarDet_div, γ.periodic_deriv t, hdd_per t]

lemma contDiff_turningAngle (γ : ClosedConvexSmoothCurve) : ContDiff ℝ ∞ γ.turningAngle :=
  contDiff_intervalIntegral γ.contDiff_angleDeriv 0
lemma hasDerivAt_turningAngle (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    HasDerivAt γ.turningAngle
      (TauCeti.angleDeriv (deriv (fun s ↦ complexOfProd (γ.curve s))) t) t := by
  have hc := γ.contDiff_angleDeriv.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
lemma deriv_turningAngle_pos {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    (t : ℝ) : 0 < deriv γ.turningAngle t := by
  rw [(γ.hasDerivAt_turningAngle t).deriv, γ.angleDeriv_eq_planarDet_div]
  exact div_pos (hpos t) (lt_of_le_of_ne (Dynamics.planarNormSq_nonneg _)
    (Ne.symm (Dynamics.planarNormSq_eq_zero_iff.not.mpr (γ.regular t))))
lemma strictMono_turningAngle {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented) :
    StrictMono γ.turningAngle := strictMono_of_deriv_pos (γ.deriv_turningAngle_pos hpos)

private lemma turningIntegral_eq_and_jordanSign (γ : ClosedConvexSmoothCurve) :
    let cγ : ℝ → ℂ := fun s ↦ complexOfProd (γ.curve s)
    (∫ t in (0 : ℝ)..γ.period, TauCeti.angleDeriv (deriv cγ) t =
      2 * Real.pi * (TauCeti.Contour.jordanSign cγ 0 γ.period : ℝ)) ∧
    (TauCeti.Contour.jordanSign cγ 0 γ.period = 1 ∨
      TauCeti.Contour.jordanSign cγ 0 γ.period = -1) := by
  intro cγ
  have hcγ_cd : ContDiff ℝ 2 cγ :=
    (complexOfProdCLE.contDiff.of_le le_top).comp (γ.contDiff.of_le (by simp))
  have hcγ_per : Function.Periodic cγ γ.period := fun t ↦ congrArg complexOfProd (γ.periodic t)
  have hcγ_reg : ∀ t, deriv cγ t ≠ 0 := fun t ↦ by
    rw [complexOfProd_comp_deriv (γ.contDiff.differentiable (by simp) t)]
    exact complexOfProd_eq_zero_iff.not.mpr (γ.regular t)
  have hcγ_inj : Set.InjOn cγ (Set.Ico 0 γ.period) :=
    fun s hs t ht hst ↦ γ.injOn hs ht (complexOfProd_injective hst)
  have hturn := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign γ.period_pos hcγ_cd hcγ_per
    hcγ_reg hcγ_inj
  rw [TauCeti.turningIntegral_def] at hturn
  have hγ_ac : AbsolutelyContinuousOnInterval cγ 0 γ.period := by
    have hd_cont : Continuous (deriv cγ) := (hcγ_cd.of_le (by norm_num)).continuous_deriv le_rfl
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hd_cont.continuousOn
    set K : NNReal := ⟨max C 0, le_max_right _ _⟩
    exact (Convex.lipschitzOnWith_of_nnNorm_deriv_le (C := K)
      (fun x _ ↦ hcγ_cd.differentiable (by norm_num) x)
      (fun x hx ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hC x hx).trans (le_max_left _ _))
      (convex_uIcc 0 γ.period)).absolutelyContinuousOnInterval
  exact ⟨hturn, hγ_ac.jordanSign_eq_one_or_neg_one γ.period_pos
    (by simpa using (hcγ_per 0).symm) hcγ_inj⟩

private lemma intervalIntegral_pos_of_pos {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hfc : Continuous f) (hf : ∀ t, 0 < f t) : 0 < ∫ t in (0 : ℝ)..T, f t := by
  rw [intervalIntegral.integral_of_le hT.le]
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun t ↦ (hf t).le) hfc.integrableOn_Ioc).mpr ?_
  have hsupp : Function.support f ∩ Set.Ioc 0 T = Set.Ioc 0 T := by
    ext t; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioc, and_iff_right_iff_imp]
    exact fun _ ↦ (hf t).ne'
  rw [hsupp, Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_pos.mpr hT

lemma isPositivelyOriented_iff_jordanSign_eq_one (γ : ClosedConvexSmoothCurve) :
    γ.IsPositivelyOriented ↔
      TauCeti.Contour.jordanSign (fun s ↦ complexOfProd (γ.curve s)) 0 γ.period = 1 := by
  obtain ⟨hturn, hsign⟩ := γ.turningIntegral_eq_and_jordanSign
  refine ⟨fun hpos ↦ ?_, fun hj ↦ ?_⟩
  · have hint_pos := intervalIntegral_pos_of_pos γ.period_pos γ.contDiff_angleDeriv.continuous
      fun t ↦ (γ.hasDerivAt_turningAngle t).deriv ▸ γ.deriv_turningAngle_pos hpos t
    rw [hturn] at hint_pos
    rcases hsign with h1 | hm1
    · exact h1
    · rw [hm1] at hint_pos; norm_num at hint_pos; linarith [Real.pi_pos]
  · refine γ.curvature_sign_const.resolve_right fun hneg ↦ ?_
    have hint_neg : 0 < ∫ t in (0 : ℝ)..γ.period,
        -TauCeti.angleDeriv (deriv (fun s ↦ complexOfProd (γ.curve s))) t :=
      intervalIntegral_pos_of_pos γ.period_pos γ.contDiff_angleDeriv.continuous.neg fun t ↦ by
        rw [γ.angleDeriv_eq_planarDet_div, neg_div']
        exact div_pos (neg_pos.mpr (hneg t)) (lt_of_le_of_ne (Dynamics.planarNormSq_nonneg _)
          (Ne.symm (Dynamics.planarNormSq_eq_zero_iff.not.mpr (γ.regular t))))
    rw [intervalIntegral.integral_neg, hturn, hj] at hint_neg
    norm_num at hint_neg; linarith [Real.pi_pos]

/-- Canonical positively oriented representative of `γ`: either `γ` itself or `γ.reverse`. -/
def orient (γ : ClosedConvexSmoothCurve) : ClosedConvexSmoothCurve :=
  if TauCeti.Contour.jordanSign (fun s ↦ complexOfProd (γ.curve s)) 0 γ.period = 1 then
    γ else γ.reverse
lemma orient_isPositivelyOriented (γ : ClosedConvexSmoothCurve) :
    γ.orient.IsPositivelyOriented := by
  dsimp only [orient]; split_ifs with h
  · exact γ.isPositivelyOriented_iff_jordanSign_eq_one.mpr h
  · exact γ.isPositivelyOriented_or_reverse.resolve_left
      (mt γ.isPositivelyOriented_iff_jordanSign_eq_one.mp h)
lemma orient_eq_self {γ : ClosedConvexSmoothCurve} (h : γ.IsPositivelyOriented) :
    γ.orient = γ := by simp [orient, γ.isPositivelyOriented_iff_jordanSign_eq_one.mp h]
@[simp] lemma orient_region (γ : ClosedConvexSmoothCurve) : γ.orient.region = γ.region := by
  dsimp only [orient]; split_ifs <;> rfl
@[simp] lemma orient_period (γ : ClosedConvexSmoothCurve) : γ.orient.period = γ.period := by
  dsimp only [orient]; split_ifs <;> rfl

lemma isCausticForCurve_orient_iff {γ : ClosedConvexSmoothCurve} {Γ : ℝ → ℝ × ℝ} {sΓ : Set ℝ} :
    IsCausticForCurve Γ γ.orient.curve sΓ Set.univ ↔
      IsCausticForCurve Γ γ.curve sΓ Set.univ := by
  dsimp only [orient]; split_ifs
  · rfl
  · have hd_rev : ∀ t, deriv γ.reverse.curve t = -deriv γ.curve (-t) :=
      fun t ↦ congrFun γ.reverse_deriv_eq t
    have hdet_neg : ∀ u w : ℝ × ℝ, Dynamics.planarDet (-u) w = -Dynamics.planarDet u w :=
      fun u w ↦ by simp only [Dynamics.planarDet_apply, Prod.fst_neg, Prod.snd_neg]; ring
    have htan : ∀ P v, IsTangentToCurve γ.reverse.curve Set.univ P v ↔
        IsTangentToCurve γ.curve Set.univ P v := fun P v ↦ by
      simp only [isTangentToCurve_iff, Set.mem_univ, true_and]
      refine ⟨fun ⟨hv, t, _, _, ⟨k, hk⟩, hdet⟩ ↦
        ⟨hv, -t, γ.contDiff.differentiable (by simp) (-t), γ.regular (-t), ⟨k, hk⟩,
          by rwa [hd_rev, hdet_neg, neg_eq_zero] at hdet⟩,
        fun ⟨hv, t, _, _, ⟨k, hk⟩, hdet⟩ ↦
          ⟨hv, -t, γ.reverse.contDiff.differentiable (by simp) (-t), γ.reverse.regular (-t),
            ⟨k, by simpa using hk⟩, by rw [hd_rev, neg_neg, hdet_neg, hdet, neg_zero]⟩⟩
    simp only [isCausticForCurve_iff, isBilliardCausticAt_iff, htan]

lemma turningAngle_add_period {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    (t : ℝ) : γ.turningAngle (t + γ.period) = γ.turningAngle t + 2 * Real.pi := by
  obtain ⟨hturn, _⟩ := γ.turningIntegral_eq_and_jordanSign
  rw [γ.isPositivelyOriented_iff_jordanSign_eq_one.mp hpos, Int.cast_one, mul_one] at hturn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (γ.contDiff_angleDeriv.continuous.intervalIntegrable 0 t)
    (γ.contDiff_angleDeriv.continuous.intervalIntegrable t (t + γ.period))
  have hshift := γ.periodic_angleDeriv.intervalIntegral_add_eq t 0
  rw [zero_add] at hshift
  linarith [γ.turningAngle_def t, γ.turningAngle_def (t + γ.period)]

lemma turningAngle_add_int_mul_period {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    (k : ℤ) (t : ℝ) :
    γ.turningAngle (t + k * γ.period) = γ.turningAngle t + 2 * Real.pi * k := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    have ih' := ih t
    rw [show t + ((n + 1 : ℤ) : ℝ) * γ.period = (t + (n : ℝ) * γ.period) + γ.period by
      push_cast; ring, γ.turningAngle_add_period hpos]
    push_cast at ih' ⊢; linarith
  | pred n ih =>
    have hstep := γ.turningAngle_add_period hpos (t + ((-n - 1 : ℤ) : ℝ) * γ.period)
    have ih' := ih t
    rw [show t + ((-n - 1 : ℤ) : ℝ) * γ.period + γ.period = t + ((-n : ℤ) : ℝ) * γ.period by
      push_cast; ring] at hstep
    push_cast at ih' hstep ⊢; linarith

lemma unitTangent_complex_exp (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    complexOfProd (γ.unitTangent t₂) =
      Complex.exp (Complex.I * ((γ.turningAngle t₂ - γ.turningAngle t₁ : ℝ) : ℂ)) *
        complexOfProd (γ.unitTangent t₁) := by
  let cγ : ℝ → ℂ := fun s ↦ complexOfProd (γ.curve s)
  have hd_eq : deriv cγ = fun s ↦ complexOfProd (deriv γ.curve s) := funext fun s ↦
    complexOfProd_comp_deriv (γ.contDiff.differentiable (by simp) s)
  have hu_eq : ∀ s, (‖deriv cγ s‖⁻¹ : ℝ) • deriv cγ s = complexOfProd (γ.unitTangent s) :=
    fun s ↦ by
      rw [hd_eq, norm_complexOfProd, unitTangent_def, one_div, complexOfProd_smul,
        Complex.real_smul]
  have hd_diff : Differentiable ℝ (deriv γ.curve) :=
    (contDiff_deriv_infty γ.contDiff).differentiable (by simp)
  have hcalc : ∀ a b : ℝ, a ≤ b →
      Complex.exp (Complex.I * ((γ.turningAngle b - γ.turningAngle a : ℝ) : ℂ)) *
        complexOfProd (γ.unitTangent a) = complexOfProd (γ.unitTangent b) := fun a b hab ↦ by
    have hsub : γ.turningAngle b - γ.turningAngle a =
        ∫ τ in a..b, TauCeti.angleDeriv (deriv cγ) τ := by
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (γ.contDiff_angleDeriv.continuous.intervalIntegrable 0 a)
        (γ.contDiff_angleDeriv.continuous.intervalIntegrable a b)
      linarith [γ.turningAngle_def a, γ.turningAngle_def b]
    rw [hsub, ← hu_eq a, ← hu_eq b]
    refine TauCeti.exp_I_mul_integral_angleDeriv hab
      (fun τ _ ↦ by
        rw [hd_eq]
        exact (complexOfProdCLE.hasFDerivAt.comp_hasDerivAt τ
          (hd_diff τ).hasDerivAt).differentiableAt)
      ((complexOfProdCLE.continuous.comp
        (contDiff_deriv_infty (contDiff_deriv_infty γ.contDiff)).continuous).continuousOn.congr
        fun τ _ ↦ by rw [hd_eq]; exact complexOfProd_comp_deriv (hd_diff τ))
      (fun τ _ ↦ by rw [hd_eq]; exact complexOfProd_eq_zero_iff.not.mpr (γ.regular τ))
  rcases le_total t₁ t₂ with hle | hle
  · exact (hcalc t₁ t₂ hle).symm
  · have hmul := congrArg
      (Complex.exp (Complex.I * ((γ.turningAngle t₂ - γ.turningAngle t₁ : ℝ) : ℂ)) * ·)
      (hcalc t₂ t₁ hle)
    rw [← mul_assoc, ← Complex.exp_add,
      show Complex.I * ((γ.turningAngle t₂ - γ.turningAngle t₁ : ℝ) : ℂ) +
        Complex.I * ((γ.turningAngle t₁ - γ.turningAngle t₂ : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul] at hmul
    exact hmul

private lemma conj_unitTangent_mul (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    starRingEnd ℂ (complexOfProd (γ.unitTangent t₁)) * complexOfProd (γ.unitTangent t₂) =
      Complex.exp (Complex.I * ((γ.turningAngle t₂ - γ.turningAngle t₁ : ℝ) : ℂ)) := by
  rw [γ.unitTangent_complex_exp t₁ t₂]
  have hconj : starRingEnd ℂ (complexOfProd (γ.unitTangent t₁)) *
      complexOfProd (γ.unitTangent t₁) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_complexOfProd,
      γ.planarNorm_unitTangent]; norm_num
  linear_combination Complex.exp (Complex.I * ↑(γ.turningAngle t₂ - γ.turningAngle t₁)) * hconj

lemma planarDot_unitTangent (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    Dynamics.planarDot (γ.unitTangent t₁) (γ.unitTangent t₂) =
      Real.cos (γ.turningAngle t₂ - γ.turningAngle t₁) := by
  rw [planarDot_eq_re_conj_mul, γ.conj_unitTangent_mul, mul_comm, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

lemma planarDet_unitTangent (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    Dynamics.planarDet (γ.unitTangent t₁) (γ.unitTangent t₂) =
      Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) := by
  rw [planarDet_eq_im_conj_mul, γ.conj_unitTangent_mul, mul_comm, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

lemma hasDerivAt_unitTangent (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    HasDerivAt γ.unitTangent
      (deriv γ.turningAngle t • (-(γ.unitTangent t).2, (γ.unitTangent t).1)) t := by
  have hθ : HasDerivAt (fun s ↦ γ.turningAngle s - γ.turningAngle t) (deriv γ.turningAngle t) t :=
    ((γ.hasDerivAt_turningAngle t).sub_const _).congr_deriv
      (γ.hasDerivAt_turningAngle t).deriv.symm
  have hexp : HasDerivAt
      (fun s ↦ Complex.exp (Complex.I * ((γ.turningAngle s - γ.turningAngle t : ℝ) : ℂ)) *
        complexOfProd (γ.unitTangent t))
      ((Complex.I * ((deriv γ.turningAngle t : ℝ) : ℂ)) * complexOfProd (γ.unitTangent t)) t := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hθ).const_mul Complex.I).cexp
    simpa [mul_comm, mul_assoc] using h1.mul_const (complexOfProd (γ.unitTangent t))
  have hcomp : HasDerivAt γ.unitTangent
      (complexOfProdCLE.symm ((Complex.I * ((deriv γ.turningAngle t : ℝ) : ℂ)) *
        complexOfProd (γ.unitTangent t))) t :=
    (complexOfProdCLE.symm.hasFDerivAt.comp_hasDerivAt t hexp).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        change γ.unitTangent s = prodOfComplex _
        dsimp only
        rw [← γ.unitTangent_complex_exp t s, prodOfComplex_complexOfProd])
  refine hcomp.congr_deriv ?_
  change prodOfComplex _ = _
  apply Prod.ext <;> simp [Complex.I_mul]

lemma planarDet_unitTangent_deriv_unitTangent (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    Dynamics.planarDet (γ.unitTangent t) (deriv γ.unitTangent t) = deriv γ.turningAngle t := by
  rw [(γ.hasDerivAt_unitTangent t).deriv]
  simp only [Dynamics.planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hsq : (γ.unitTangent t).1 ^ 2 + (γ.unitTangent t).2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (γ.planarNorm_unitTangent t)
    rwa [Dynamics.sq_planarNorm, one_pow] at h
  linear_combination deriv γ.turningAngle t * hsq

/-! #### Strict convexity relative to tangent lines -/

lemma planarDet_deriv_sub_pos {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    (t : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo t (t + γ.period)) :
    0 < Dynamics.planarDet (deriv γ.curve t) (γ.curve s - γ.curve t) := by
  let ψ : ℝ → ℝ := fun x ↦ Dynamics.planarDet (γ.unitTangent t) (γ.curve x - γ.curve t)
  have hψ_d : ∀ x : ℝ, HasDerivAt ψ
      (Dynamics.planarNorm (deriv γ.curve x) * Real.sin (γ.turningAngle x - γ.turningAngle t)) x :=
    fun x ↦ by
      let L : (ℝ × ℝ) →L[ℝ] ℝ :=
        (γ.unitTangent t).1 • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (γ.unitTangent t).2 • ContinuousLinearMap.fst ℝ ℝ ℝ
      have hL : ∀ w, L w = Dynamics.planarDet (γ.unitTangent t) w :=
        fun w ↦ by simp [L, Dynamics.planarDet_apply]
      have hc := (L.hasFDerivAt.comp_hasDerivAt x
        ((γ.contDiff.differentiable (by simp) x).hasDerivAt.sub_const
          (γ.curve t))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hL _).symm)
      refine hc.congr_deriv ?_
      conv_lhs => rw [hL, γ.deriv_eq_planarNorm_smul_unitTangent x, planarDet_smul_right,
        γ.planarDet_unitTangent]
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ (hψ_d x).continuousAt
  have hψ0 : ψ t = 0 := by simp [ψ]
  have hψT : ψ (t + γ.period) = 0 := by simp [ψ, γ.periodic t]
  have hθ_mono := γ.strictMono_turningAngle hpos
  have hθT := γ.turningAngle_add_period hpos t
  obtain ⟨m, hm, hm_eq⟩ : ∃ m ∈ Set.Ioo t (t + γ.period),
      γ.turningAngle m - γ.turningAngle t = Real.pi := by
    have hpi : Real.pi ∈ Set.Icc (γ.turningAngle t - γ.turningAngle t)
        (γ.turningAngle (t + γ.period) - γ.turningAngle t) := by
      rw [sub_self, hθT, add_sub_cancel_left]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    obtain ⟨m, hm, hm_eq⟩ := intermediate_value_Icc (by linarith [γ.period_pos])
      (γ.contDiff_turningAngle.continuous.sub continuous_const).continuousOn hpi
    change γ.turningAngle m - γ.turningAngle t = Real.pi at hm_eq
    exact ⟨m, ⟨lt_of_le_of_ne hm.1 fun h ↦ by rw [← h, sub_self] at hm_eq; linarith [Real.pi_pos],
      lt_of_le_of_ne hm.2 fun h ↦ by
        rw [h, hθT, add_sub_cancel_left] at hm_eq; linarith [Real.pi_pos]⟩, hm_eq⟩
  have hmono_left : StrictMonoOn ψ (Set.Icc t m) :=
    strictMonoOn_of_deriv_pos (convex_Icc t m) hψ_cont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hψ_d x).deriv]
      exact mul_pos (Dynamics.planarNorm_pos_of_ne_zero (γ.regular x))
        (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hθ_mono hx.1))
          (by linarith [hθ_mono hx.2, hm_eq]))
  have hanti_right : StrictAntiOn ψ (Set.Icc m (t + γ.period)) :=
    strictAntiOn_of_deriv_neg (convex_Icc m (t + γ.period)) hψ_cont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hψ_d x).deriv]
      refine mul_neg_of_pos_of_neg (Dynamics.planarNorm_pos_of_ne_zero (γ.regular x)) ?_
      rw [show Real.sin (γ.turningAngle x - γ.turningAngle t) =
          -Real.sin (γ.turningAngle x - γ.turningAngle t - Real.pi) by
        rw [← Real.sin_add_pi (γ.turningAngle x - γ.turningAngle t - Real.pi), sub_add_cancel],
        neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_mono hx.1, hm_eq])
        (by linarith [hθ_mono hx.2, hθT])
  have hψs_pos : 0 < ψ s := by
    rcases le_or_gt s m with hsm | hms
    · linarith [hmono_left (left_mem_Icc.mpr hm.1.le) ⟨hs.1.le, hsm⟩ hs.1, hψ0]
    · linarith [hanti_right ⟨hms.le, hs.2.le⟩ (right_mem_Icc.mpr hm.2.le) hs.2, hψT]
  rw [γ.deriv_eq_planarNorm_smul_unitTangent t, planarDet_smul_left]
  exact mul_pos (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t)) hψs_pos

lemma planarDet_unitTangent_sub_pos {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    (t : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo t (t + γ.period)) :
    0 < Dynamics.planarDet (γ.unitTangent t) (γ.curve s - γ.curve t) := by
  have h := γ.planarDet_deriv_sub_pos hpos t hs
  rw [γ.deriv_eq_planarNorm_smul_unitTangent t, planarDet_smul_left] at h
  exact pos_of_mul_pos_right h (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t)).le

lemma planarDet_deriv_sub_nonneg {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    (t s : ℝ) : 0 ≤ Dynamics.planarDet (deriv γ.curve t) (γ.curve s - γ.curve t) := by
  obtain ⟨r, hr, hreq, _⟩ := γ.exists_mem_Ico_curve_eq t s
  rw [hreq]; rcases eq_or_lt_of_le hr.1 with rfl | hlt
  · simp
  · exact (γ.planarDet_deriv_sub_pos hpos t ⟨hlt, hr.2⟩).le

lemma planarDet_deriv_sub_region_nonneg {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ γ.region) :
    0 ≤ Dynamics.planarDet (deriv γ.curve t) (p - γ.curve t) := by
  have hp_cl : complexOfProd p ∈ closedConvexHull ℝ (complexOfProd '' Set.range γ.curve) :=
    TauCeti.filledHull_subset_closedConvexHull (K := complexOfProd '' Set.range γ.curve)
      ⟨complexOfProd (γ.curve 0), γ.curve 0, Set.mem_range_self 0, rfl⟩
      (by rw [γ.filledHull_complex_eq]; exact ⟨p, hp, rfl⟩)
  let φ : ℂ → ℝ := fun z ↦ Dynamics.planarDet (deriv γ.curve t) (prodOfComplex z - γ.curve t)
  have hφ_cont : Continuous φ := by
    change Continuous fun z ↦ (deriv γ.curve t).1 * (Complex.im z - (γ.curve t).2) -
      (deriv γ.curve t).2 * (Complex.re z - (γ.curve t).1); fun_prop
  have hφ_conv : Convex ℝ {z : ℂ | 0 ≤ φ z} := fun x hx y hy a b ha hb hab ↦ by
    change 0 ≤ Dynamics.planarDet (deriv γ.curve t) (prodOfComplex (a • x + b • y) - γ.curve t)
    have hmap : prodOfComplex (a • x + b • y) = a • prodOfComplex x + b • prodOfComplex y := by
      rw [← complexOfProdCLE_symm_apply, map_add, map_smul, map_smul]; rfl
    have hlin : prodOfComplex (a • x + b • y) - γ.curve t =
        a • (prodOfComplex x - γ.curve t) + b • (prodOfComplex y - γ.curve t) := by
      rw [hmap, smul_sub, smul_sub]; conv_lhs => rw [← one_smul ℝ (γ.curve t), ← hab, add_smul]
      abel
    rw [hlin, planarDet_add_right, planarDet_smul_right, planarDet_smul_right]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  refine closedConvexHull_min ?_ hφ_conv (isClosed_le continuous_const hφ_cont) hp_cl
  rintro _ ⟨q, ⟨s, rfl⟩, rfl⟩; simpa [φ] using γ.planarDet_deriv_sub_nonneg hpos t s

lemma planarDet_deriv_sub_interior_pos {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ interior γ.region) :
    0 < Dynamics.planarDet (deriv γ.curve t) (p - γ.curve t) := by
  refine lt_of_le_of_ne (γ.planarDet_deriv_sub_region_nonneg hpos t (interior_subset hp)) ?_
  intro h0; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let d := deriv γ.curve t; let n : ℝ × ℝ := (-d.2, d.1)
  have hn0 : n ≠ 0 := fun h ↦ γ.regular t (Prod.ext (by simpa [n] using congrArg Prod.snd h)
    (by simpa [n] using neg_eq_zero.mp (congrArg Prod.fst h)))
  let δ := r / (2 * ‖n‖); have hδ : 0 < δ := by positivity [norm_pos_iff.mpr hn0]
  have hq_nonneg := γ.planarDet_deriv_sub_region_nonneg hpos t (interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, show p - δ • n - p = -(δ • n) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    dsimp [δ]; field_simp [(norm_pos_iff.mpr hn0).ne']; linarith)))
  have hdet_q : Dynamics.planarDet d ((p - δ • n) - γ.curve t) =
      Dynamics.planarDet d (p - γ.curve t) - δ * Dynamics.planarNormSq d := by
    simp only [Dynamics.planarDet_apply, Dynamics.planarNormSq_apply, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, d, n]; ring
  rw [hdet_q, ← h0, zero_sub] at hq_nonneg
  have hsq : 0 < Dynamics.planarNormSq d := lt_of_le_of_ne (Dynamics.planarNormSq_nonneg d)
    (Ne.symm (Dynamics.planarNormSq_eq_zero_iff.not.mpr (γ.regular t)))
  nlinarith

lemma planarDet_unitTangent_sub_interior_pos {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ interior γ.region) :
    0 < Dynamics.planarDet (γ.unitTangent t) (p - γ.curve t) := by
  have h := γ.planarDet_deriv_sub_interior_pos hpos t hp
  rw [γ.deriv_eq_planarNorm_smul_unitTangent t, planarDet_smul_left] at h
  exact pos_of_mul_pos_right h (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t)).le

lemma planarDet_deriv_sub_region_eq_zero_iff {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ γ.region) :
    Dynamics.planarDet (deriv γ.curve t) (p - γ.curve t) = 0 ↔ p = γ.curve t := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases hp_int : p ∈ interior γ.region
  · exact absurd h0 (γ.planarDet_deriv_sub_interior_pos hpos t hp_int).ne'
  · have hp_fr : p ∈ Set.range γ.curve := γ.range_eq_frontier.symm ▸ ⟨subset_closure hp, hp_int⟩
    obtain ⟨s, rfl⟩ := hp_fr; obtain ⟨r, hr, hreq, _⟩ := γ.exists_mem_Ico_curve_eq t s
    rw [hreq] at h0 ⊢; rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · rfl
    · exact absurd h0 (γ.planarDet_deriv_sub_pos hpos t ⟨hlt, hr.2⟩).ne'

end ClosedConvexSmoothCurve

/-! #### Instantiation on every non-degenerate ellipse -/

private lemma ellipseParam_curvature_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < Dynamics.planarDet (deriv (ellipseParam a b) t) (deriv (deriv (ellipseParam a b)) t) := by
  have hd : deriv (ellipseParam a b) = fun s ↦ (-a * Real.sin s, b * Real.cos s) :=
    funext fun s ↦ (hasDerivAt_ellipseParam a b s).deriv
  have hdd : deriv (deriv (ellipseParam a b)) t = (-a * Real.cos t, -b * Real.sin t) := by
    rw [hd]
    have h2 : HasDerivAt (fun s ↦ b * Real.cos s) (-b * Real.sin t) t := by
      convert (Real.hasDerivAt_cos t).const_mul b using 1; ring
    exact (hasDerivAt_prodMk ((Real.hasDerivAt_sin t).const_mul (-a)) h2).deriv
  rw [hdd, hd, Dynamics.planarDet_apply]
  have hval : (-a * Real.sin t) * (-b * Real.sin t) - (b * Real.cos t) * (-a * Real.cos t) =
      a * b * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
  rw [hval, Real.cos_sq_add_sin_sq, mul_one]; exact mul_pos ha hb

/-- Every non-degenerate axis-aligned ellipse `ellipseParam a b` (`0 < a`, `0 < b`) is a
positively oriented `ClosedConvexSmoothCurve`. -/
def ellipseClosedConvexSmoothCurve {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ClosedConvexSmoothCurve where
  curve := ellipseParam a b
  period := 2 * Real.pi
  region := {p : ℝ × ℝ | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ≤ 1}
  period_pos := by positivity
  contDiff := by
    exact ((contDiff_const.mul Real.contDiff_cos).prodMk
      (contDiff_const.mul Real.contDiff_sin)).of_le le_top
  periodic := by intro t; simp only [ellipseParam_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  regular := by
    intro t; rw [(hasDerivAt_ellipseParam a b t).deriv]; intro h0
    have h1 := (mul_eq_zero.mp (by simpa using congrArg Prod.fst h0)).resolve_left
      (neg_ne_zero.mpr ha.ne')
    have h2 := (mul_eq_zero.mp (by simpa using congrArg Prod.snd h0)).resolve_left hb.ne'
    have hsq := Real.cos_sq_add_sin_sq t; rw [h1, h2] at hsq; norm_num at hsq
  injOn := by
    intro s hs t ht hst; simp only [ellipseParam_def, Prod.ext_iff] at hst
    have hexp : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_left_cancel₀ ha.ne' hst.1,
        mul_left_cancel₀ hb.ne' hst.2]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, Complex.mul_re, sub_zero] at him
    have h1 : (-1 : ℤ) < k := Int.cast_lt.mp (by
      simpa using (show (-1 : ℝ) < k by nlinarith [Real.pi_pos, hs.1, ht.2, him]))
    have h2 : k < (1 : ℤ) := Int.cast_lt.mp (by
      simpa using (show (k : ℝ) < 1 by nlinarith [Real.pi_pos, hs.2, ht.1, him]))
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at him; exact him
  curvature_ne_zero := by intro t; exact (ellipseParam_curvature_pos ha hb t).ne'
  isCompact_region := by
    refine isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_Iic.preimage (show Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 by
        fun_prop),
      (isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨max a b, fun p hp ↦ ?_⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : p.1 ^ 2 ≤ a ^ 2 := (div_le_one (sq_pos_of_pos ha)).mp (by
      linarith [show p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ≤ 1 from hp,
        div_nonneg (sq_nonneg p.2) (sq_nonneg b)])
    have h2 : p.2 ^ 2 ≤ b ^ 2 := (div_le_one (sq_pos_of_pos hb)).mp (by
      linarith [show p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ≤ 1 from hp,
        div_nonneg (sq_nonneg p.1) (sq_nonneg a)])
    exact ⟨(sq_le_sq.mp h1).trans (by rw [abs_of_pos ha]; exact le_max_left a b),
      (sq_le_sq.mp h2).trans (by rw [abs_of_pos hb]; exact le_max_right a b)⟩
  convex_region := by
    let T : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun p ↦ ⟨p.1 / a, p.2 / b⟩
        map_add' := fun p q ↦ by apply Complex.ext <;> simp <;> ring
        map_smul' := fun c p ↦ by apply Complex.ext <;> simp <;> ring }
    have heq : {p : ℝ × ℝ | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ≤ 1} =
        T ⁻¹' Metric.closedBall (0 : ℂ) 1 := by
      ext p; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Complex.norm_def,
        Complex.normSq_apply, Real.sqrt_le_one, Set.mem_ofPred_eq, T, LinearMap.coe_mk,
        AddHom.coe_mk]
      constructor <;> intro h <;> linarith [show p.1 / a * (p.1 / a) + p.2 / b * (p.2 / b) =
        p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 by ring]
    rw [heq]; exact (convex_closedBall (0 : ℂ) 1).linear_preimage T
  interior_nonempty := by
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2
    exact ⟨(0, 0), interior_maximal (t := {q : ℝ × ℝ | f q < 1})
      (fun q (hq : f q < 1) ↦ show f q ≤ 1 from le_of_lt hq)
      (isOpen_lt (by fun_prop) continuous_const) (by simp [f])⟩
  range_eq_frontier := by
    rw [range_ellipseParam ha.ne' hb.ne']
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2
    have hf : Continuous f := by fun_prop
    have hcl : closure {p : ℝ × ℝ | f p ≤ 1} = {p : ℝ × ℝ | f p ≤ 1} :=
      (isClosed_Iic.preimage hf).closure_eq
    ext p; rw [mem_ellipseSet_iff, frontier, hcl]
    refine ⟨fun hp ↦ ⟨hp.le, fun hp_int ↦ ?_⟩, fun ⟨hle, hni⟩ ↦ le_antisymm hle ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      have hp0 : p ≠ 0 := fun h ↦ by rw [h] at hp; norm_num at hp
      let δ := r / (2 * ‖p‖); have hδ : 0 < δ := by positivity [norm_pos_iff.mpr hp0]
      have hq_mem : f ((1 + δ) • p) ≤ 1 := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, show (1 + δ) • p - p = δ • p by
          rw [add_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        dsimp [δ]; field_simp [(norm_pos_iff.mpr hp0).ne']; linarith))
      have hfq : f ((1 + δ) • p) = (1 + δ) ^ 2 * (p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2) := by
        simp only [f, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hfq, hp, mul_one] at hq_mem; nlinarith
    · by_contra hlt; push Not at hlt
      exact hni (interior_maximal (t := {q : ℝ × ℝ | f q < 1})
        (fun q (hq : f q < 1) ↦ show f q ≤ 1 from le_of_lt hq)
        (isOpen_lt hf continuous_const) hlt)

@[simp] lemma ellipseClosedConvexSmoothCurve_curve {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ellipseClosedConvexSmoothCurve ha hb).curve = ellipseParam a b := rfl
@[simp] lemma ellipseClosedConvexSmoothCurve_period {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ellipseClosedConvexSmoothCurve ha hb).period = 2 * Real.pi := rfl
@[simp] lemma ellipseClosedConvexSmoothCurve_region {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ellipseClosedConvexSmoothCurve ha hb).region =
      {p : ℝ × ℝ | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ≤ 1} := rfl

lemma ellipseClosedConvexSmoothCurve_isPositivelyOriented {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ellipseClosedConvexSmoothCurve ha hb).IsPositivelyOriented := fun t ↦
  ellipseParam_curvature_pos ha hb t

end ClosedConvexSmoothCurves

end Papers.arxiv_2608_07603
