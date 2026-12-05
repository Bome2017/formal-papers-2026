/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.AddCircle
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Single Lie Brackets on the Circle `AddCircle L`

Formalization of the explicit one-dimensional circle construction from Section 1 of
`main.tex` (Zeyu Zeng, *Single Lie Brackets on Closed Manifolds*,
lines 79–117): every smooth vector field `X = h(t) ∂_t` on `ℝ / Lℤ` (`0 < L`) is a single Lie
bracket `[Y, Z]` of smooth vector fields, using `[∂_t, H ∂_t]` when `∫_0^L h = 0` and
`[r cos θ ∂_t, r sin θ ∂_t]` when `∫_0^L h ≠ 0`.

## Main declarations

* `AddCircle.exists_mlieBracket_eq`: every smooth vector field on `AddCircle L` (`0 < L`) is a
  single Lie bracket `[Y, Z]` of smooth vector fields on `AddCircle L`.

## Source correspondence

* `main.tex`, Section 1, lines 79–117 (one-dimensional circle case
  on `ℝ / Lℤ`).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace AddCircle

private theorem contMDiff_coe_tangentSpace {L : ℝ} [Fact (0 < L)]
    (X : Cₛ^∞⟮𝓘(ℝ); ℝ, TangentSpace 𝓘(ℝ) (M := AddCircle L)⟯) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : AddCircle L ↦ (X x : ℝ)) := by
  intro x₀
  have hX : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ) (AddCircle L))) Set.univ :=
    X.contMDiff.contMDiffOn
  have hp := hX.contDiffOn_mpullback_extChartAt_symm (x := x₀) (m := ∞) (n := ∞)
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
  rw [Set.preimage_univ, Set.inter_univ, (isOpen_extChartAt_target x₀).interior_eq] at hp
  have hcm : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
      (VectorField.mpullback 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm X ∘ extChartAt 𝓘(ℝ) x₀)
      (extChartAt 𝓘(ℝ) x₀).source :=
    hp.contMDiffOn.comp (by simpa only [extChartAt_source] using contMDiffOn_extChartAt)
      (fun y hy ↦ (extChartAt 𝓘(ℝ) x₀).map_source hy)
  refine (hcm.contMDiffAt (extChartAt_source_mem_nhds x₀)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ)) x₀] with y hy
  have hzy : extChartAt 𝓘(ℝ) x₀ y ∈ (extChartAt 𝓘(ℝ) x₀).target :=
    (extChartAt 𝓘(ℝ) x₀).map_source hy
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ y) =
      ContinuousLinearMap.id ℝ ℝ := mfderiv_extChartAt_symm x₀ hzy
  let R : TangentSpace 𝓘(ℝ) ((extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ y)) →L[ℝ]
      TangentSpace 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀ y) := ContinuousLinearMap.id ℝ ℝ
  have hLR : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ y)).comp R =
      ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    exact DFunLike.congr_fun hmf v
  have hRL : R.comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ y)) =
      ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    exact DFunLike.congr_fun hmf v
  have hinv := ContinuousLinearMap.inverse_eq hLR hRL
  have hpull : VectorField.mpullback 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm X
      (extChartAt 𝓘(ℝ) x₀ y) =
      R (X ((extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ y))) := by
    rw [VectorField.mpullback_apply, hinv]
  change (X y : ℝ) = VectorField.mpullback 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x₀).symm X
    (extChartAt 𝓘(ℝ) x₀ y)
  rw [hpull]
  change (X y : ℝ) = (X ((extChartAt 𝓘(ℝ) x₀).symm (extChartAt 𝓘(ℝ) x₀ y)) : ℝ)
  rw [(extChartAt 𝓘(ℝ) x₀).left_inv hy]

private theorem contMDiff_periodic_lift {L : ℝ} [Fact (0 < L)] {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hper : Function.Periodic F L) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ hper.lift := by
  rw [← (isLocalDiffeomorph_coe L ∞).contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl]
  have hcomp : hper.lift ∘ ((↑) : ℝ → AddCircle L) = F := funext hper.lift_coe
  rw [hcomp]
  exact hF.contMDiff

private theorem mvfderiv_periodic_lift_timeVectorField {L : ℝ} [Fact (0 < L)] {F : ℝ → ℝ}
    (hper : Function.Periodic F L) (t : ℝ) :
    mvfderiv 𝓘(ℝ) hper.lift (t : AddCircle L) (timeVectorField L t) = deriv F t := by
  have hcomp : hper.lift ∘ ((↑) : ℝ → AddCircle L) = F := funext hper.lift_coe
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) hper.lift (t : AddCircle L) = mfderiv 𝓘(ℝ) 𝓘(ℝ) F t := by
    rw [← mfderiv_comp_coe (p := L) (g := hper.lift) (t := t), hcomp]
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ) hper.lift (t : AddCircle L)) (timeVectorField L t) = deriv F t
  rw [hmf, timeVectorField_apply, mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv

private theorem mlieBracket_smul_timeVectorField {L : ℝ} [Fact (0 < L)]
    {f g : AddCircle L → ℝ} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ g)
    (x : AddCircle L) :
    VectorField.mlieBracket 𝓘(ℝ) (fun y ↦ f y • timeVectorField L y)
      (fun y ↦ g y • timeVectorField L y) x =
      (f x * mvfderiv 𝓘(ℝ) g x (timeVectorField L x) -
        g x * mvfderiv 𝓘(ℝ) f x (timeVectorField L x)) • timeVectorField L x := by
  have hT : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun y ↦ (⟨y, timeVectorField L y⟩ : TangentBundle 𝓘(ℝ) (AddCircle L))) :=
    (contMDiff_timeVectorField L).of_le le_top
  have hTmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (fun y ↦ (⟨y, timeVectorField L y⟩ : TangentBundle 𝓘(ℝ) (AddCircle L))) x :=
    hT.mdifferentiable (by simp) x
  have hfd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f x := hf.mdifferentiable (by simp) x
  have hgd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g x := hg.mdifferentiable (by simp) x
  have h1 := VectorField.mlieBracket_smul_right (I := 𝓘(ℝ))
    (V := f • timeVectorField L) (W := timeVectorField L) (f := g) hgd hTmd
  have h2 := VectorField.mlieBracket_smul_left (I := 𝓘(ℝ))
    (V := timeVectorField L) (W := timeVectorField L) (f := f) hfd hTmd
  change VectorField.mlieBracket 𝓘(ℝ) (f • timeVectorField L) (g • timeVectorField L) x = _
  rw [h1, h2, VectorField.mlieBracket_self, Pi.zero_apply, smul_zero, add_zero,
    Pi.smul_apply', map_smul, smul_eq_mul, smul_smul, mul_neg, neg_smul, sub_smul]
  abel

private theorem mlieBracket_timeVectorField_smul {L : ℝ} [Fact (0 < L)]
    {g : AddCircle L → ℝ} (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ g) (x : AddCircle L) :
    VectorField.mlieBracket 𝓘(ℝ) (timeVectorField L) (fun y ↦ g y • timeVectorField L y) x =
      mvfderiv 𝓘(ℝ) g x (timeVectorField L x) • timeVectorField L x := by
  have hT : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun y ↦ (⟨y, timeVectorField L y⟩ : TangentBundle 𝓘(ℝ) (AddCircle L))) :=
    (contMDiff_timeVectorField L).of_le le_top
  have hTmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (fun y ↦ (⟨y, timeVectorField L y⟩ : TangentBundle 𝓘(ℝ) (AddCircle L))) x :=
    hT.mdifferentiable (by simp) x
  have hgd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g x := hg.mdifferentiable (by simp) x
  change VectorField.mlieBracket 𝓘(ℝ) (timeVectorField L) (g • timeVectorField L) x = _
  rw [VectorField.mlieBracket_smul_right (I := 𝓘(ℝ)) (V := timeVectorField L)
    (W := timeVectorField L) (f := g) hgd hTmd, VectorField.mlieBracket_self, Pi.zero_apply,
    smul_zero, add_zero]

/-- Every smooth vector field on the circle `AddCircle L` (`0 < L`) is a single Lie bracket
`[Y, Z]` of smooth vector fields on `AddCircle L`. -/
theorem exists_mlieBracket_eq {L : ℝ} [Fact (0 < L)]
    (X : Cₛ^∞⟮𝓘(ℝ); ℝ, TangentSpace 𝓘(ℝ) (M := AddCircle L)⟯) :
    ∃ Y Z : Cₛ^∞⟮𝓘(ℝ); ℝ, TangentSpace 𝓘(ℝ) (M := AddCircle L)⟯,
      VectorField.mlieBracket 𝓘(ℝ) Y Z = ⇑X := by
  let h : AddCircle L → ℝ := fun x ↦ X x
  have hh : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ h := contMDiff_coe_tangentSpace X
  have hXeq : ∀ x : AddCircle L, h x • timeVectorField L x = X x := fun x ↦ by
    have h1 : h x • timeVectorField L x = (h x : ℝ) * (1 : ℝ) := by
      rw [timeVectorField_apply]
      rfl
    rw [h1, mul_one]
  let hR : ℝ → ℝ := fun t ↦ h (t : AddCircle L)
  have hhR : ContDiff ℝ ∞ hR :=
    contMDiff_iff_contDiff.mp (hh.comp (contMDiff_coe L ∞))
  have hhRc : Continuous hR := hhR.continuous
  have hhRper : Function.Periodic hR L := fun t ↦ congrArg h (coe_add_period L t)
  let I : ℝ := ∫ t in (0 : ℝ)..L, hR t
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, hR s
  have hHderiv : ∀ t : ℝ, HasDerivAt H (hR t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hhRc.intervalIntegrable _ _)
      (hhRc.stronglyMeasurableAtFilter _ _) hhRc.continuousAt
  have hHdiff : ContDiff ℝ ∞ H :=
    contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hHderiv t).differentiableAt,
      (funext fun t ↦ (hHderiv t).deriv) ▸ hhR⟩
  have hHstep : ∀ t : ℝ, H (t + L) - H t = I := fun t ↦ by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hhRc.intervalIntegrable 0 t) (hhRc.intervalIntegrable t (t + L))
    have h2 : ∫ s in t..(t + L), hR s = I := by
      simpa [I, zero_add] using hhRper.intervalIntegral_add_eq t 0
    change H t + ∫ s in t..(t + L), hR s = H (t + L) at h1
    linarith
  have hT : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun x ↦ (⟨x, timeVectorField L x⟩ : TangentBundle 𝓘(ℝ) (AddCircle L))) :=
    (contMDiff_timeVectorField L).of_le le_top
  by_cases hI : I = 0
  · have hHper : Function.Periodic H L := fun t ↦ by
      have ht := hHstep t
      rw [hI, sub_eq_zero] at ht
      exact ht
    have hHtilde : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ hHper.lift := contMDiff_periodic_lift hHdiff hHper
    refine ⟨⟨timeVectorField L, hT⟩,
      ⟨fun x ↦ hHper.lift x • timeVectorField L x, hHtilde.smul_section hT⟩, ?_⟩
    funext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change VectorField.mlieBracket 𝓘(ℝ) (timeVectorField L)
      (fun y ↦ hHper.lift y • timeVectorField L y) (t : AddCircle L) = X (t : AddCircle L)
    rw [mlieBracket_timeVectorField_smul hHtilde,
      mvfderiv_periodic_lift_timeVectorField hHper t, (hHderiv t).deriv, hXeq]
  · let r : ℝ := Real.sqrt (|I| / (2 * Real.pi))
    have hrpos : 0 < r := Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hI) Real.two_pi_pos)
    have hr2 : r ^ 2 = |I| / (2 * Real.pi) :=
      Real.sq_sqrt (div_nonneg (abs_nonneg I) Real.two_pi_pos.le)
    let sgn : ℝ := if 0 < I then 1 else -1
    let θ : ℝ → ℝ := fun t ↦ r⁻¹ ^ 2 * H t
    have hθdiff : ContDiff ℝ ∞ θ := contDiff_const.mul hHdiff
    have hθderiv : ∀ t : ℝ, HasDerivAt θ (r⁻¹ ^ 2 * hR t) t := fun t ↦
      (hHderiv t).const_mul (r⁻¹ ^ 2)
    have hθstep : ∀ t : ℝ, θ (t + L) = θ t + sgn * (2 * Real.pi) := fun t ↦ by
      have hmul : r⁻¹ ^ 2 * I = sgn * (2 * Real.pi) := by
        rw [inv_pow, hr2]
        rcases lt_or_gt_of_ne hI with hneg | hpos
        · simp only [sgn, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le)),
            abs_of_neg hneg]
          field_simp [hI]
        · simp only [sgn, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), abs_of_pos hpos]
          field_simp [hI]
      calc θ (t + L) = r⁻¹ ^ 2 * (H t + (H (t + L) - H t)) := by simp only [θ]; ring
        _ = r⁻¹ ^ 2 * H t + r⁻¹ ^ 2 * I := by rw [hHstep t, mul_add]
        _ = θ t + sgn * (2 * Real.pi) := by rw [hmul]
    let fR : ℝ → ℝ := fun t ↦ r * Real.cos (θ t)
    let gR : ℝ → ℝ := fun t ↦ r * Real.sin (θ t)
    have hfRdiff : ContDiff ℝ ∞ fR := contDiff_const.mul (Real.contDiff_cos.comp hθdiff)
    have hgRdiff : ContDiff ℝ ∞ gR := contDiff_const.mul (Real.contDiff_sin.comp hθdiff)
    have hfRper : Function.Periodic fR L := fun t ↦ by
      simp only [fR, hθstep t]
      rcases lt_or_gt_of_ne hI with hneg | hpos
      · simp only [sgn, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le)),
          neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_two_pi]
      · simp only [sgn, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
          one_mul, Real.cos_add_two_pi]
    have hgRper : Function.Periodic gR L := fun t ↦ by
      simp only [gR, hθstep t]
      rcases lt_or_gt_of_ne hI with hneg | hpos
      · simp only [sgn, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le)),
          neg_one_mul, ← sub_eq_add_neg, Real.sin_sub_two_pi]
      · simp only [sgn, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
          one_mul, Real.sin_add_two_pi]
    have hfRderiv : ∀ t : ℝ, HasDerivAt fR (-(r * Real.sin (θ t)) * (r⁻¹ ^ 2 * hR t)) t :=
      fun t ↦ by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Real.hasDerivAt_cos (θ t)).comp t (hθderiv t)).const_mul r
    have hgRderiv : ∀ t : ℝ, HasDerivAt gR (r * Real.cos (θ t) * (r⁻¹ ^ 2 * hR t)) t :=
      fun t ↦ by
        simpa [mul_assoc] using ((Real.hasDerivAt_sin (θ t)).comp t (hθderiv t)).const_mul r
    have hftilde : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ hfRper.lift := contMDiff_periodic_lift hfRdiff hfRper
    have hgtilde : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ hgRper.lift := contMDiff_periodic_lift hgRdiff hgRper
    refine ⟨⟨fun x ↦ hfRper.lift x • timeVectorField L x, hftilde.smul_section hT⟩,
      ⟨fun x ↦ hgRper.lift x • timeVectorField L x, hgtilde.smul_section hT⟩, ?_⟩
    funext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change VectorField.mlieBracket 𝓘(ℝ) (fun y ↦ hfRper.lift y • timeVectorField L y)
      (fun y ↦ hgRper.lift y • timeVectorField L y) (t : AddCircle L) = X (t : AddCircle L)
    rw [mlieBracket_smul_timeVectorField hftilde hgtilde,
      mvfderiv_periodic_lift_timeVectorField hfRper t,
      mvfderiv_periodic_lift_timeVectorField hgRper t,
      (hfRderiv t).deriv, (hgRderiv t).deriv, hfRper.lift_coe, hgRper.lift_coe]
    have hcoeff : fR t * (r * Real.cos (θ t) * (r⁻¹ ^ 2 * hR t)) -
        gR t * (-(r * Real.sin (θ t)) * (r⁻¹ ^ 2 * hR t)) = hR t := by
      have hid : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp [hrpos.ne']
      calc fR t * (r * Real.cos (θ t) * (r⁻¹ ^ 2 * hR t)) -
            gR t * (-(r * Real.sin (θ t)) * (r⁻¹ ^ 2 * hR t))
          = (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * (r ^ 2 * r⁻¹ ^ 2) * hR t := by
            simp only [fR, gR]; ring
        _ = 1 * 1 * hR t := by rw [Real.cos_sq_add_sin_sq, hid]
        _ = hR t := by ring
    rw [hcoeff]
    exact hXeq (t : AddCircle L)

end AddCircle

end Papers.arxiv_2609_05958
