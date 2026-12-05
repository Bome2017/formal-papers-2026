module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahya Saleh,
"Convergence theory for Hermite approximations under adaptive coordinate transformations",
arXiv:2604.16975 (v1), https://arxiv.org/abs/2604.16975. Original paper copyright (c) 2026
Yahya Saleh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted Composition Operators `W_g` and Adaptive Orthonormal Hermite Bases

This module formalizes `C¹` diffeomorphisms `OpenC1Diffeomorph Ω` from an open subset `Ω ⊆ ℝ`
onto `ℝ`, the unitary weighted composition operator `W_g : L²(ℝ) ≃ₗᵢ[ℝ] L²(Ω)` acting by
`(W_g u)(x) = u(g(x)) √|g'(x)|`, the whole-line inverse identity `W_g⁻¹ = W_{g⁻¹}`, and the
adaptive orthonormal Hermite `HilbertBasis` `weightedHermiteBasis g` of `L²(Ω)` from Section 2.2
and Appendix B of `arXiv:2604.16975v1`.

## Main declarations

* `MeasureTheory.OpenC1Diffeomorph`, `MeasureTheory.OpenC1Diffeomorph.id`,
  `MeasureTheory.OpenC1Diffeomorph.symm`, `MeasureTheory.OpenC1Diffeomorph.ofGlobal`,
  `MeasureTheory.OpenC1Diffeomorph.logIoi`: `C¹` diffeomorphisms `Ω → ℝ` and concrete half-line
  witness `Real.log : (0, ∞) → ℝ`.
* `MeasureTheory.weightedCompLIE`, `MeasureTheory.coeFn_weightedCompLIE`,
  `MeasureTheory.coeFn_weightedCompLIE_symm`, `MeasureTheory.weightedCompLIEUniv`,
  `MeasureTheory.weightedCompLIEUniv_symm_eq`, `MeasureTheory.weightedCompLIE_symm_eq`:
  unitary weighted composition operators `W_g` and their inverses.
* `MeasureTheory.weightedHermiteBasis`, `MeasureTheory.coeFn_weightedHermiteBasis`,
  `MeasureTheory.orthonormal_weightedHermiteBasis`,
  `MeasureTheory.hasSum_weightedHermiteBasis_expansion`,
  `MeasureTheory.eq_inner_weightedHermiteBasis_of_hasSum`,
  `MeasureTheory.coeFn_weightedHermiteBasis_logIoi`: adaptive orthonormal Hermite basis and
  unique `L²(Ω)` expansion.

## Source correspondence

From `Schwartz.tex` (`arXiv:2604.16975v1`):

* `\label{eq:induced_ons}`, `\label{lem:props_Wg}`: `OpenC1Diffeomorph`, `weightedCompLIE`,
  `weightedCompLIEUniv`, `weightedCompLIEUniv_symm_eq`, `weightedHermiteBasis`,
  `hasSum_weightedHermiteBasis_expansion`.
-/

public section

namespace Papers.arxiv_2604_16975

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

private noncomputable def piecewiseZeroW (Ω : Set ℝ) (g : ℝ → ℝ) : ℝ → ℝ := by
  classical exact Ω.piecewise g 0

private lemma measurable_piecewiseZeroW {Ω : Set ℝ} {g : ℝ → ℝ} (hΩ : IsOpen Ω)
    (hg : DifferentiableOn ℝ g Ω) : Measurable (piecewiseZeroW Ω g) := by
  classical exact hg.continuousOn.measurable_piecewise continuous_zero.continuousOn hΩ.measurableSet

private lemma piecewiseZeroW_apply_of_mem {Ω : Set ℝ} (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ω) :
    piecewiseZeroW Ω g x = g x := by
  classical exact Set.piecewise_eq_of_mem _ _ _ hx

private lemma measurable_abs_derivW (g : ℝ → ℝ) : Measurable (fun x ↦ |deriv g x|) :=
  continuous_abs.measurable.comp (measurable_deriv g)

/-- A `C¹` diffeomorphism from an open subset `Ω ⊆ ℝ` onto `ℝ`, carrying explicit forward and
inverse maps `toFun` and `invFun`. -/
@[ext]
structure OpenC1Diffeomorph (Ω : Set ℝ) where
  /-- Forward coordinate map `g : ℝ → ℝ` (acting on `Ω`). -/
  toFun : ℝ → ℝ
  /-- Inverse coordinate map `g⁻¹ : ℝ → Ω`. -/
  invFun : ℝ → ℝ
  /-- Openness of the source domain `Ω`. -/
  isOpen_source : IsOpen Ω
  /-- `invFun` maps every real number into `Ω`. -/
  mapsTo_inv : ∀ y, invFun y ∈ Ω
  /-- Left-inverse law `g⁻¹(g(x)) = x` on `Ω`. -/
  left_inv : ∀ x ∈ Ω, invFun (toFun x) = x
  /-- Right-inverse law `g(g⁻¹(y)) = y` on `ℝ`. -/
  right_inv : ∀ y, toFun (invFun y) = y
  /-- `C¹` regularity of `toFun` on `Ω`. -/
  contDiffOn_toFun : ContDiffOn ℝ 1 toFun Ω
  /-- Global `C¹` regularity of `invFun` on `ℝ`. -/
  contDiff_invFun : ContDiff ℝ 1 invFun

namespace OpenC1Diffeomorph

/-- The identity `C¹` diffeomorphism on `Set.univ`. -/
def id : OpenC1Diffeomorph Set.univ where
  toFun := _root_.id
  invFun := _root_.id
  isOpen_source := isOpen_univ
  mapsTo_inv _ := mem_univ _
  left_inv _ _ := rfl
  right_inv _ := rfl
  contDiffOn_toFun := contDiff_id.contDiffOn
  contDiff_invFun := contDiff_id

/-- Definitional equation for `OpenC1Diffeomorph.id`. -/
theorem id_def : (id : OpenC1Diffeomorph Set.univ) =
    ⟨_root_.id, _root_.id, isOpen_univ, fun _ ↦ mem_univ _, fun _ _ ↦ rfl, fun _ ↦ rfl,
      contDiff_id.contDiffOn, contDiff_id⟩ := by rfl

@[simp, grind =] theorem id_toFun : (id : OpenC1Diffeomorph Set.univ).toFun = _root_.id := by rfl
@[simp, grind =] theorem id_invFun : (id : OpenC1Diffeomorph Set.univ).invFun = _root_.id := by rfl

/-- Symmetry of global `C¹` diffeomorphisms on `Set.univ`, swapping `toFun` and `invFun`. -/
def symm (g : OpenC1Diffeomorph Set.univ) : OpenC1Diffeomorph Set.univ where
  toFun := g.invFun
  invFun := g.toFun
  isOpen_source := isOpen_univ
  mapsTo_inv _ := mem_univ _
  left_inv y _ := g.right_inv y
  right_inv x := g.left_inv x (mem_univ x)
  contDiffOn_toFun := g.contDiff_invFun.contDiffOn
  contDiff_invFun := contDiffOn_univ.mp g.contDiffOn_toFun

/-- Definitional equation for `OpenC1Diffeomorph.symm`. -/
theorem symm_def (g : OpenC1Diffeomorph Set.univ) :
    g.symm = ⟨g.invFun, g.toFun, isOpen_univ, fun _ ↦ mem_univ _, fun y _ ↦ g.right_inv y,
      fun x ↦ g.left_inv x (mem_univ x), g.contDiff_invFun.contDiffOn,
      contDiffOn_univ.mp g.contDiffOn_toFun⟩ := by rfl

@[simp, grind =]
theorem symm_toFun (g : OpenC1Diffeomorph Set.univ) : g.symm.toFun = g.invFun := by rfl

@[simp, grind =]
theorem symm_invFun (g : OpenC1Diffeomorph Set.univ) : g.symm.invFun = g.toFun := by rfl

@[simp] theorem symm_symm (g : OpenC1Diffeomorph Set.univ) : g.symm.symm = g := by rfl

/-- Construct an `OpenC1Diffeomorph Set.univ` from mutually inverse `C¹` maps on `ℝ`. -/
def ofGlobal (toFun invFun : ℝ → ℝ) (left_inv : Function.LeftInverse invFun toFun)
    (right_inv : Function.RightInverse invFun toFun)
    (h_to : ContDiff ℝ 1 toFun) (h_inv : ContDiff ℝ 1 invFun) :
    OpenC1Diffeomorph Set.univ where
  toFun := toFun
  invFun := invFun
  isOpen_source := isOpen_univ
  mapsTo_inv _ := mem_univ _
  left_inv x _ := left_inv x
  right_inv y := right_inv y
  contDiffOn_toFun := h_to.contDiffOn
  contDiff_invFun := h_inv

/-- Definitional equation for `OpenC1Diffeomorph.ofGlobal`. -/
theorem ofGlobal_def (toFun invFun : ℝ → ℝ) (left_inv : Function.LeftInverse invFun toFun)
    (right_inv : Function.RightInverse invFun toFun)
    (h_to : ContDiff ℝ 1 toFun) (h_inv : ContDiff ℝ 1 invFun) :
    ofGlobal toFun invFun left_inv right_inv h_to h_inv =
      ⟨toFun, invFun, isOpen_univ, fun _ ↦ mem_univ _, fun x _ ↦ left_inv x,
        fun y ↦ right_inv y, h_to.contDiffOn, h_inv⟩ := by rfl

@[simp, grind =]
theorem ofGlobal_toFun (toFun invFun : ℝ → ℝ) (left_inv : Function.LeftInverse invFun toFun)
    (right_inv : Function.RightInverse invFun toFun)
    (h_to : ContDiff ℝ 1 toFun) (h_inv : ContDiff ℝ 1 invFun) :
    (ofGlobal toFun invFun left_inv right_inv h_to h_inv).toFun = toFun := by rfl

@[simp, grind =]
theorem ofGlobal_invFun (toFun invFun : ℝ → ℝ) (left_inv : Function.LeftInverse invFun toFun)
    (right_inv : Function.RightInverse invFun toFun)
    (h_to : ContDiff ℝ 1 toFun) (h_inv : ContDiff ℝ 1 invFun) :
    (ofGlobal toFun invFun left_inv right_inv h_to h_inv).invFun = invFun := by rfl

/-- Genuine nonlinear half-line `C¹` diffeomorphism `Real.log : (0, ∞) → ℝ` with inverse
`Real.exp`. -/
noncomputable def logIoi : OpenC1Diffeomorph (Set.Ioi 0) where
  toFun := Real.log
  invFun := Real.exp
  isOpen_source := isOpen_Ioi
  mapsTo_inv y := Real.exp_pos y
  left_inv _ hx := Real.exp_log hx
  right_inv y := Real.log_exp y
  contDiffOn_toFun := Real.contDiffOn_log.mono fun _ (hx : 0 < _) ↦ hx.ne'
  contDiff_invFun := Real.contDiff_exp

/-- Definitional equation for `OpenC1Diffeomorph.logIoi`. -/
theorem logIoi_def : logIoi =
    ⟨Real.log, Real.exp, isOpen_Ioi, fun y ↦ Real.exp_pos y, fun _ hx ↦ Real.exp_log hx,
      fun y ↦ Real.log_exp y, Real.contDiffOn_log.mono fun _ (hx : 0 < _) ↦ hx.ne',
      Real.contDiff_exp⟩ := by rfl

@[simp, grind =] theorem logIoi_toFun : logIoi.toFun = Real.log := by rfl
@[simp, grind =] theorem logIoi_invFun : logIoi.invFun = Real.exp := by rfl

/-- Injectivity of `g.toFun` on `Ω`. -/
theorem injOn {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) : Set.InjOn g.toFun Ω :=
  fun x₁ hx₁ x₂ hx₂ h ↦ by rw [← g.left_inv x₁ hx₁, ← g.left_inv x₂ hx₂, h]

/-- Surjectivity of `g.toFun` from `Ω` onto `ℝ`. -/
theorem image_eq_univ {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) : g.toFun '' Ω = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ ⟨g.invFun y, g.mapsTo_inv y, g.right_inv y⟩

/-- Differentiability of `g.toFun` on `Ω`. -/
theorem differentiableOn_toFun {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    DifferentiableOn ℝ g.toFun Ω := g.contDiffOn_toFun.differentiableOn one_ne_zero

/-- Pointwise differentiability of `g.toFun` at every `x ∈ Ω`. -/
theorem differentiableAt_toFun {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) {x : ℝ} (hx : x ∈ Ω) :
    DifferentiableAt ℝ g.toFun x :=
  (g.differentiableOn_toFun x hx).differentiableAt (g.isOpen_source.mem_nhds hx)

/-- Global differentiability of `g.invFun` on `ℝ`. -/
theorem differentiable_invFun {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    Differentiable ℝ g.invFun := g.contDiff_invFun.differentiable one_ne_zero

/-- Chain-rule identity `(g⁻¹)'(g(x)) * g'(x) = 1` for every `x ∈ Ω`. -/
theorem deriv_invFun_mul_deriv_toFun {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) {x : ℝ} (hx : x ∈ Ω) :
    deriv g.invFun (g.toFun x) * deriv g.toFun x = 1 :=
  ((g.differentiable_invFun (g.toFun x)).hasDerivAt.comp x
    (g.differentiableAt_toFun hx).hasDerivAt).unique ((hasDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (g.isOpen_source.mem_nhds hx) fun z hz ↦ g.left_inv z hz))

/-- Chain-rule identity `g'(g⁻¹(y)) * (g⁻¹)'(y) = 1` for every `y ∈ ℝ`. -/
theorem deriv_toFun_mul_deriv_invFun {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) (y : ℝ) :
    deriv g.toFun (g.invFun y) * deriv g.invFun y = 1 :=
  ((g.differentiableAt_toFun (g.mapsTo_inv y)).hasDerivAt.comp y
    (g.differentiable_invFun y).hasDerivAt).unique
    ((hasDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall g.right_inv))

/-- Nonvanishing of `deriv g.toFun x` at every `x ∈ Ω`. -/
theorem deriv_toFun_ne_zero {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) {x : ℝ} (hx : x ∈ Ω) :
    deriv g.toFun x ≠ 0 := right_ne_zero_of_mul_eq_one (g.deriv_invFun_mul_deriv_toFun hx)

/-- Inverse-derivative formula `deriv g.invFun y = (deriv g.toFun (g.invFun y))⁻¹` on `ℝ`. -/
theorem deriv_invFun_eq_inv {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) (y : ℝ) :
    deriv g.invFun y = (deriv g.toFun (g.invFun y))⁻¹ :=
  eq_inv_of_mul_eq_one_right (g.deriv_toFun_mul_deriv_invFun y)

end OpenC1Diffeomorph

private lemma measurePreserving_piecewiseZeroW_withDensity {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    MeasurePreserving (piecewiseZeroW Ω g.toFun)
      ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal |deriv g.toFun x|) volume := by
  have hgm := measurable_piecewiseZeroW g.isOpen_source g.differentiableOn_toFun
  refine ⟨hgm, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply hgm ht, withDensity_apply _ (hgm ht), Measure.restrict_restrict (hgm ht)]
  have hpre : piecewiseZeroW Ω g.toFun ⁻¹' t ∩ Ω = g.toFun ⁻¹' t ∩ Ω := by
    ext x; simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [piecewiseZeroW_apply_of_mem g.toFun h2] at h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [piecewiseZeroW_apply_of_mem g.toFun h2], h2⟩⟩
  rw [hpre]
  have hE_meas : MeasurableSet (g.toFun ⁻¹' t ∩ Ω) :=
    hpre ▸ (hgm ht).inter g.isOpen_source.measurableSet
  have hcov : volume (g.toFun '' (g.toFun ⁻¹' t ∩ Ω)) =
      ∫⁻ x in g.toFun ⁻¹' t ∩ Ω, ENNReal.ofReal |deriv g.toFun x| := by
    simpa using lintegral_image_eq_lintegral_abs_deriv_mul hE_meas
      (fun x hx ↦ (g.differentiableAt_toFun hx.2).hasDerivAt.hasDerivWithinAt)
      (g.injOn.mono inter_subset_right) 1
  have himg : g.toFun '' (g.toFun ⁻¹' t ∩ Ω) = t := by
    ext y
    refine ⟨fun ⟨_, ⟨hxt, _⟩, h⟩ ↦ h ▸ hxt, fun hyt ↦
      ⟨g.invFun y, ⟨by simpa [g.right_inv y] using hyt, g.mapsTo_inv y⟩, g.right_inv y⟩⟩
  rw [← hcov, himg]

private lemma measurePreserving_invFun_withDensity {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    MeasurePreserving g.invFun volume
      ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal |deriv g.toFun x|) := by
  have him : Measurable g.invFun := g.contDiff_invFun.continuous.measurable
  refine ⟨him, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply him ht, withDensity_apply _ ht, Measure.restrict_restrict ht]
  have hpre : g.invFun ⁻¹' t = g.toFun '' (t ∩ Ω) := by
    ext y
    refine ⟨fun hyt ↦ ⟨g.invFun y, ⟨hyt, g.mapsTo_inv y⟩, g.right_inv y⟩,
      fun ⟨x, ⟨hxt, hxΩ⟩, h⟩ ↦ by rw [← h]; simpa [g.left_inv x hxΩ] using hxt⟩
  rw [hpre]
  simpa using lintegral_image_eq_lintegral_abs_deriv_mul (ht.inter g.isOpen_source.measurableSet)
    (fun x hx ↦ (g.differentiableAt_toFun hx.2).hasDerivAt.hasDerivWithinAt)
    (g.injOn.mono inter_subset_right) 1

private lemma ae_abs_deriv_toFun_pos {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    ∀ᵐ x ∂volume.restrict Ω, 0 < |deriv g.toFun x| := by
  filter_upwards [ae_restrict_mem g.isOpen_source.measurableSet] with x hxΩ
  exact abs_pos.mpr (g.deriv_toFun_ne_zero hxΩ)

/-- Unitary weighted composition operator `W_g : L²(ℝ) ≃ₗᵢ[ℝ] L²(Ω)` induced by an
`OpenC1Diffeomorph Ω`, sending `u` to `(u ∘ g) √|g'|`. -/
noncomputable def weightedCompLIE {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_piecewiseZeroW_withDensity g)
    (measurePreserving_invFun_withDensity g)
    (Eventually.of_forall fun y ↦ by
      simp [piecewiseZeroW_apply_of_mem g.toFun (g.mapsTo_inv y), g.right_inv y])).trans
    (TauCeti.weightL2Isometry ℝ (volume.restrict Ω) (fun x ↦ |deriv g.toFun x|)
      (ae_abs_deriv_toFun_pos g) (measurable_abs_derivW g.toFun).aemeasurable)

/-- Almost-everywhere evaluation of `weightedCompLIE`: `(W_g u)(x) = u(g(x)) * √|g'(x)|`. -/
theorem coeFn_weightedCompLIE {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(weightedCompLIE g u) =ᵐ[volume.restrict Ω]
      fun x ↦ u (g.toFun x) * Real.sqrt |deriv g.toFun x| := by
  have hac := absolutelyContinuous_withDensity_ofReal
    (measurable_abs_derivW g.toFun).aemeasurable (ae_abs_deriv_toFun_pos g)
  have he1 := (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_piecewiseZeroW_withDensity g) (measurePreserving_invFun_withDensity g)
    (Eventually.of_forall fun y ↦ by
      simp [piecewiseZeroW_apply_of_mem g.toFun (g.mapsTo_inv y), g.right_inv y])
    u).filter_mono hac.ae_le
  have he2 : ⇑(weightedCompLIE g u) =ᵐ[volume.restrict Ω]
      fun x ↦ Real.sqrt |deriv g.toFun x| •
        ((Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_piecewiseZeroW_withDensity g)
          (measurePreserving_invFun_withDensity g)
          (Eventually.of_forall fun y ↦ by
            simp [piecewiseZeroW_apply_of_mem g.toFun (g.mapsTo_inv y), g.right_inv y]) u :
          ℝ → ℝ) x) :=
    TauCeti.coeFn_weightL2Isometry ℝ (volume.restrict Ω) (fun x ↦ |deriv g.toFun x|)
      (ae_abs_deriv_toFun_pos g) (measurable_abs_derivW g.toFun).aemeasurable _
  filter_upwards [he2, he1, ae_restrict_mem g.isOpen_source.measurableSet] with x h2 h1 hxΩ
  rw [h2, smul_eq_mul, h1, Function.comp_apply, piecewiseZeroW_apply_of_mem g.toFun hxΩ, mul_comm]

/-- Almost-everywhere evaluation of `(weightedCompLIE g).symm`:
`(W_g⁻¹ f)(y) = f(g⁻¹(y)) * √|(g⁻¹)'(y)|` on `ℝ`. -/
theorem coeFn_weightedCompLIE_symm {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    ⇑((weightedCompLIE g).symm f) =ᵐ[volume]
      fun y ↦ f (g.invFun y) * Real.sqrt |deriv g.invFun y| := by
  have hqmp : QuasiMeasurePreserving g.invFun volume (volume.restrict Ω) :=
    (measurePreserving_invFun_withDensity g).quasiMeasurePreserving.mono_right
      (withDensity_absolutelyContinuous _ _)
  have he2 := TauCeti.coeFn_weightL2Isometry_symm ℝ (volume.restrict Ω)
    (fun x ↦ |deriv g.toFun x|) (ae_abs_deriv_toFun_pos g)
    (measurable_abs_derivW g.toFun).aemeasurable f
  have he1 : ⇑((weightedCompLIE g).symm f) =ᵐ[volume]
      ⇑((TauCeti.weightL2Isometry ℝ (volume.restrict Ω) (fun x ↦ |deriv g.toFun x|)
        (ae_abs_deriv_toFun_pos g)
        (measurable_abs_derivW g.toFun).aemeasurable).symm f) ∘ g.invFun :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ
      (measurePreserving_piecewiseZeroW_withDensity g) (measurePreserving_invFun_withDensity g)
      (Eventually.of_forall fun y ↦ by
        simp [piecewiseZeroW_apply_of_mem g.toFun (g.mapsTo_inv y), g.right_inv y]) _
  filter_upwards [he1, hqmp.ae_eq_comp he2] with y h1 h2
  refine h1.trans (h2.trans ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  rw [g.deriv_invFun_eq_inv y, abs_inv, Real.sqrt_inv, mul_comm]

/-- Whole-line weighted composition operator `W_g : L²(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)` for a global `C¹`
diffeomorphism `g : OpenC1Diffeomorph Set.univ`. -/
noncomputable def weightedCompLIEUniv (g : OpenC1Diffeomorph Set.univ) :
    Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (weightedCompLIE g).trans (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ)

/-- Almost-everywhere evaluation of `weightedCompLIEUniv`:
`(W_g u)(x) = u(g(x)) * √|g'(x)|` on `ℝ`. -/
theorem coeFn_weightedCompLIEUniv (g : OpenC1Diffeomorph Set.univ)
    (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(weightedCompLIEUniv g u) =ᵐ[volume]
      fun x ↦ u (g.toFun x) * Real.sqrt |deriv g.toFun x| := by
  have hae : ⇑(weightedCompLIE g u) =ᵐ[volume]
      fun x ↦ u (g.toFun x) * Real.sqrt |deriv g.toFun x| :=
    (coeFn_weightedCompLIE g u).filter_mono (by rw [Measure.restrict_univ])
  filter_upwards [hae] with x hx
  exact (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ _ x).trans hx

/-- Whole-line inverse identity `W_g⁻¹ = W_{g⁻¹}` for `weightedCompLIEUniv`. -/
theorem weightedCompLIEUniv_symm_eq (g : OpenC1Diffeomorph Set.univ) :
    (weightedCompLIEUniv g).symm = weightedCompLIEUniv g.symm := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  have h0 := coeFn_weightedCompLIE_symm g (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ.symm f)
  have h1 : ⇑((weightedCompLIEUniv g).symm f) =ᵐ[volume]
      fun y ↦ f (g.invFun y) * Real.sqrt |deriv g.invFun y| := by
    filter_upwards [h0] with y hy
    have hcast : ((weightedCompLIEUniv g).symm f : ℝ → ℝ) y =
        ((weightedCompLIE g).symm
          (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ.symm f) : ℝ → ℝ) y := by
      rw [← TauCeti.castLpₗᵢ_symm (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ]; rfl
    rw [hcast, hy, TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ)]
  exact h1.trans (coeFn_weightedCompLIEUniv g.symm f).symm

/-- Inverse identity for `weightedCompLIE` on `Set.univ` transported across
`Measure.restrict_univ`. -/
theorem weightedCompLIE_symm_eq (g : OpenC1Diffeomorph Set.univ) :
    ((TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ.symm).trans (weightedCompLIE g).symm).trans
      (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ.symm) = weightedCompLIE g.symm := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  have h := LinearIsometryEquiv.congr_fun (weightedCompLIEUniv_symm_eq g) f
  simpa [weightedCompLIEUniv] using
    congrArg (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ.symm) h

/-- Adaptive orthonormal Hermite `HilbertBasis` of `L²(Ω)` induced by `g : OpenC1Diffeomorph Ω`,
transporting `TauCeti.hermiteHilbertBasis ℝ` along `weightedCompLIE g`. -/
noncomputable def weightedHermiteBasis {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
  (TauCeti.hermiteHilbertBasis ℝ).mapₗᵢ (weightedCompLIE g)

/-- Definitional equation for `MeasureTheory.weightedHermiteBasis`. -/
theorem weightedHermiteBasis_def {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    weightedHermiteBasis g = (TauCeti.hermiteHilbertBasis ℝ).mapₗᵢ (weightedCompLIE g) := by rfl

@[simp, grind =]
theorem weightedHermiteBasis_apply {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) (n : ℕ) :
    weightedHermiteBasis g n = weightedCompLIE g (TauCeti.hermiteFunctionLp ℝ n) := by
  rw [weightedHermiteBasis_def, HilbertBasis.mapₗᵢ_apply, TauCeti.coe_hermiteHilbertBasis]

/-- Almost-everywhere formula `χ_n(x) = h_n(g(x)) * √|g'(x)|` for `weightedHermiteBasis`. -/
theorem coeFn_weightedHermiteBasis {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) (n : ℕ) :
    ⇑(weightedHermiteBasis g n) =ᵐ[volume.restrict Ω]
      fun x ↦ TauCeti.hermiteFunction n (g.toFun x) * Real.sqrt |deriv g.toFun x| := by
  rw [weightedHermiteBasis_apply]
  have hqmp : QuasiMeasurePreserving (piecewiseZeroW Ω g.toFun) (volume.restrict Ω) volume :=
    (measurePreserving_piecewiseZeroW_withDensity g).quasiMeasurePreserving.mono_left
      (absolutelyContinuous_withDensity_ofReal (measurable_abs_derivW g.toFun).aemeasurable
        (ae_abs_deriv_toFun_pos g))
  filter_upwards [coeFn_weightedCompLIE g (TauCeti.hermiteFunctionLp ℝ n),
    hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp_real n),
    ae_restrict_mem g.isOpen_source.measurableSet] with x h1 h2 hxΩ
  rw [h1, (by simpa [piecewiseZeroW_apply_of_mem g.toFun hxΩ] using h2 :
    (TauCeti.hermiteFunctionLp ℝ n : ℝ → ℝ) (g.toFun x) = TauCeti.hermiteFunction n (g.toFun x))]

/-- Orthonormality of `weightedHermiteBasis g` in `L²(Ω)`. -/
theorem orthonormal_weightedHermiteBasis {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    Orthonormal ℝ (weightedHermiteBasis g) := (weightedHermiteBasis g).orthonormal

/-- Unconditional `L²(Ω)` series expansion `f = ∑' n, ⟪f, χ_n⟫_ℝ • χ_n` in
`weightedHermiteBasis g`. -/
theorem hasSum_weightedHermiteBasis_expansion {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    HasSum (fun n ↦ ⟪f, weightedHermiteBasis g n⟫_ℝ • weightedHermiteBasis g n) f :=
  ((weightedHermiteBasis g).hasSum_repr f).congr_fun fun n ↦ by
    rw [(weightedHermiteBasis g).repr_apply_apply f n, real_inner_comm]

/-- Uniqueness of expansion coefficients in `weightedHermiteBasis g`. -/
theorem eq_inner_weightedHermiteBasis_of_hasSum {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    {f : Lp ℝ 2 (volume.restrict Ω)} {a : ℕ → ℝ}
    (ha : HasSum (fun n ↦ a n • weightedHermiteBasis g n) f) (n : ℕ) :
    a n = ⟪f, weightedHermiteBasis g n⟫_ℝ := by
  have hpair := (innerSL ℝ (weightedHermiteBasis g n)).hasSum ha
  have horth : (fun m ↦ (innerSL ℝ (weightedHermiteBasis g n))
      (a m • weightedHermiteBasis g m)) = fun m ↦ if m = n then a n else 0 := by
    ext m
    rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left,
      orthonormal_iff_ite.mp (weightedHermiteBasis g).orthonormal]
    split_ifs with hmn
    · subst hmn; ring
    · ring
  rw [horth, innerSL_apply_apply, real_inner_comm] at hpair
  exact (hasSum_ite_eq n (a n)).unique hpair

/-- Non-vacuity specialization of `weightedHermiteBasis` on `(0, ∞)` via
`OpenC1Diffeomorph.logIoi`. -/
theorem coeFn_weightedHermiteBasis_logIoi (n : ℕ) :
    ⇑(weightedHermiteBasis OpenC1Diffeomorph.logIoi n) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x ↦ TauCeti.hermiteFunction n (Real.log x) * Real.sqrt x⁻¹ := by
  filter_upwards [coeFn_weightedHermiteBasis OpenC1Diffeomorph.logIoi n,
    ae_restrict_mem isOpen_Ioi.measurableSet] with x hx (hx_pos : 0 < x)
  rw [hx, OpenC1Diffeomorph.logIoi_toFun, Real.deriv_log, abs_of_pos (inv_pos.mpr hx_pos)]

end Papers.arxiv_2604_16975
