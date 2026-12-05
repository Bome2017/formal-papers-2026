/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Rubinstein, Gershon Wolansky,
   "Weighted least action principle for Maxwell equations", arXiv:2606.10745 (v1),
   https://arxiv.org/abs/2606.10745v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge

/-!
# Basic Carriers and Transport Class for Weighted Least Action in Maxwell Optics

Canonical 2D and 3D Euclidean carriers, divergence operators, intensity measures, the
pushforward transport class `\mathcal{C}`, the Jacobian density identity, and the general Monge
functional for `arXiv:2606.10745v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_10745.Vec2`, `Papers.arxiv_2606_10745.Vec3`: canonical 2D and 3D
  Euclidean spaces `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2606_10745.pack3`, `proj2`, `coord3`: continuous linear decomposition of 3D
  vectors `x = (x₁, x₂, z)` into 2D transverse coordinates and propagation coordinate `z`.
* `Papers.arxiv_2606_10745.div2`, `div3`: Fréchet-derivative divergences on `Vec2` and `Vec3`.
* `Papers.arxiv_2606_10745.intensityMeasure`: Borel measure `I dx` on a domain `Ω ⊆ Vec2`.
* `Papers.arxiv_2606_10745.TransformClass`: class `\mathcal{C}` of maps transforming `I₁` on
  `Ω₁` to `I₂` on `Ω₂`, proved equivalent to `ProbabilityTheory.HasLaw` on intensity measures
  (`mem_transformClass_iff_hasLaw`) and yielding the Jacobian equation
  `I₁ x = I₂ (T x) * |(fderiv ℝ T x).det|` (`jacobian_eq_of_mem_transformClass`,
  `mem_transformClass_of_jacobian_eq`).
* `Papers.arxiv_2606_10745.mongeFunctional`: weighted Monge objective
  `∫ x in Ω₁, I₁ x * C x (T x)` and its link to `TauCeti.transportMapCost`.

## Source correspondence

* `monge_maxwell_k.tex`, Section 1: equations `(1)`, `(2)`, `(3)`, and the 2D/3D vector
  convention on line 119.

## Formalization Notes

None for Section 1 definitions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2606_10745

/-- Canonical 2D Euclidean space for transverse plane coordinates
`\mathbf{x}, \mathbf{p}, \mathbf{v}`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Canonical 3D Euclidean space for full spatial coordinates `x, p, q`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Pack a 2D transverse vector `x` and longitudinal coordinate `z` into a 3D vector
`(x₀, x₁, z)`. -/
def pack3 (x : Vec2) (z : ℝ) : Vec3 :=
  !₂[x 0, x 1, z]

/-- Continuous linear equivalence packing `(x, z) : Vec2 × ℝ` into `Vec3`. -/
def pack3CLM : (Vec2 × ℝ) ≃L[ℝ] Vec3 where
  toFun xz := pack3 xz.1 xz.2
  invFun y := (!₂[y 0, y 1], y 2)
  left_inv xz := by
    rcases xz with ⟨x, z⟩
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  right_inv y := by
    ext i
    fin_cases i <;> rfl
  map_add' xz₁ xz₂ := by
    ext i
    fin_cases i <;> simp [pack3]
  map_smul' r xz := by
    ext i
    fin_cases i <;> simp [pack3]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
    · exact continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ (PiLp.continuous_apply 2 _ 2)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact PiLp.continuous_apply 2 _ 1

/-- Project a 3D vector to its first two coordinates. -/
def proj2 : Vec3 →L[ℝ] Vec2 :=
  (ContinuousLinearMap.fst ℝ Vec2 ℝ).comp pack3CLM.symm.toContinuousLinearMap

/-- Extract the third coordinate `z = x₃` of a 3D vector. -/
def coord3 : Vec3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Vec2 ℝ).comp pack3CLM.symm.toContinuousLinearMap

theorem pack3_def (x : Vec2) (z : ℝ) :
    pack3 x z = !₂[x 0, x 1, z] := by
  unfold pack3
  rfl

@[simp]
theorem pack3_zero_coord (x : Vec2) (z : ℝ) : pack3 x z 0 = x 0 := by
  rw [pack3_def]
  rfl

@[simp]
theorem pack3_one_coord (x : Vec2) (z : ℝ) : pack3 x z 1 = x 1 := by
  rw [pack3_def]
  rfl

@[simp]
theorem pack3_two_coord (x : Vec2) (z : ℝ) : pack3 x z 2 = z := by
  rw [pack3_def]
  rfl

@[simp]
theorem pack3CLM_apply (xz : Vec2 × ℝ) : pack3CLM xz = pack3 xz.1 xz.2 := by
  unfold pack3CLM
  rfl

theorem proj2_apply (y : Vec3) : proj2 y = !₂[y 0, y 1] := by
  unfold proj2 pack3CLM
  rfl

@[simp]
theorem proj2_zero_coord (y : Vec3) : proj2 y 0 = y 0 := by
  rw [proj2_apply]
  rfl

@[simp]
theorem proj2_one_coord (y : Vec3) : proj2 y 1 = y 1 := by
  rw [proj2_apply]
  rfl

@[simp]
theorem proj2_pack3 (x : Vec2) (z : ℝ) : proj2 (pack3 x z) = x := by
  rw [proj2_apply]
  ext i
  fin_cases i <;> simp

theorem coord3_apply (y : Vec3) : coord3 y = y 2 := by
  unfold coord3 pack3CLM
  rfl

@[simp]
theorem coord3_pack3 (x : Vec2) (z : ℝ) : coord3 (pack3 x z) = z := by
  rw [coord3_apply]
  simp

@[simp]
theorem pack3_proj2_coord3 (y : Vec3) : pack3 (proj2 y) (coord3 y) = y := by
  rw [pack3_def, proj2_apply, coord3_apply]
  ext i
  fin_cases i <;> rfl

/-- Divergence of a vector field `v : Vec2 → Vec2` via coordinate partial derivatives. -/
def div2 (v : Vec2 → Vec2) (x : Vec2) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1)

theorem div2_def (v : Vec2 → Vec2) (x : Vec2) :
    div2 v x = ∑ i : Fin 2, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1) := by
  unfold div2
  rfl

/-- Divergence of a vector field `F : Vec3 → Vec3` via coordinate partial derivatives. -/
def div3 (F : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

theorem div3_def (F : Vec3 → Vec3) (x : Vec3) :
    div3 F x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
  unfold div3
  rfl

/-- The nonnegative Borel measure on `Vec2` with density `I` restricted to `Ω`. -/
def intensityMeasure (Ω : Set Vec2) (I : Vec2 → ℝ) : Measure Vec2 :=
  (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (I x)

theorem intensityMeasure_def (Ω : Set Vec2) (I : Vec2 → ℝ) :
    intensityMeasure Ω I =
      (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (I x) := by
  unfold intensityMeasure
  rfl

/-- Finiteness of `intensityMeasure Ω I` when `I` is integrable on `Ω`. -/
theorem isFiniteMeasure_intensityMeasure {Ω : Set Vec2} {I : Vec2 → ℝ}
    (hI : IntegrableOn I Ω) :
    IsFiniteMeasure (intensityMeasure Ω I) := by
  rw [intensityMeasure_def]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (lintegral_mono fun x ↦ ?_).trans_lt hI.2
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- Integration against `intensityMeasure Ω I` reduces to Lebesgue integration of `I * g` over
`Ω` whenever `I ≥ 0` on `Ω`. -/
theorem integral_intensityMeasure {Ω : Set Vec2} (hΩ : MeasurableSet Ω) {I : Vec2 → ℝ}
    (hI_nonneg : ∀ x ∈ Ω, 0 ≤ I x) (hI_meas : AEStronglyMeasurable I (volume.restrict Ω))
    (g : Vec2 → ℝ) :
    ∫ x, g x ∂(intensityMeasure Ω I) = ∫ x in Ω, I x * g x := by
  rw [intensityMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hI_meas.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx
  simp [ENNReal.toReal_ofReal (hI_nonneg x hx), smul_eq_mul]

/-- A mapping `T : Vec2 → Vec2` belongs to the mass-transport class `\mathcal{C}` transforming
intensity `I₁` on `Ω₁` to `I₂` on `Ω₂` if `T` maps `Ω₁` into `Ω₂`, is a.e. measurable on `Ω₁`,
and satisfies `∫ x in Ω₁, I₁ x * φ (T x) = ∫ y in Ω₂, I₂ y * φ y` for every bounded continuous
test function `φ : Vec2 →ᵇ ℝ`. -/
structure TransformClass (Ω₁ Ω₂ : Set Vec2) (I₁ I₂ : Vec2 → ℝ) (T : Vec2 → Vec2) : Prop where
  mapsTo : MapsTo T Ω₁ Ω₂
  measurableOn : AEMeasurable T (volume.restrict Ω₁)
  pushforward_eq :
    ∀ φ : Vec2 →ᵇ ℝ, ∫ x in Ω₁, I₁ x * φ (T x) = ∫ y in Ω₂, I₂ y * φ y

/-- Equivalence between membership in `TransformClass` and `ProbabilityTheory.HasLaw` for
the associated intensity measures. -/
theorem mem_transformClass_hasLaw {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁)
    (hΩ₂ : MeasurableSet Ω₂) {I₁ I₂ : Vec2 → ℝ}
    (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_int : IntegrableOn I₁ Ω₁) (hI₂_int : IntegrableOn I₂ Ω₂)
    {T : Vec2 → Vec2} (hT : TransformClass Ω₁ Ω₂ I₁ I₂ T) :
    HasLaw T (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁) := by
  have hTm : AEMeasurable T (intensityMeasure Ω₁ I₁) := by
    rw [intensityMeasure_def]
    exact hT.measurableOn.mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨hTm, ?_⟩
  have hfin₁ : IsFiniteMeasure (intensityMeasure Ω₁ I₁) := isFiniteMeasure_intensityMeasure hI₁_int
  have hfin₂ : IsFiniteMeasure (intensityMeasure Ω₂ I₂) := isFiniteMeasure_intensityMeasure hI₂_int
  have hfin_map : IsFiniteMeasure ((intensityMeasure Ω₁ I₁).map T) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
  rw [integral_map hTm φ.continuous.aestronglyMeasurable,
    integral_intensityMeasure hΩ₁ hI₁_nonneg hI₁_int.aestronglyMeasurable (fun x ↦ φ (T x)),
    integral_intensityMeasure hΩ₂ hI₂_nonneg hI₂_int.aestronglyMeasurable (fun y ↦ φ y)]
  exact hT.pushforward_eq φ

/-- Converse: if `T` pushes `intensityMeasure Ω₁ I₁` to `intensityMeasure Ω₂ I₂` (`HasLaw`)
and maps `Ω₁` to `Ω₂`, then `T ∈ TransformClass Ω₁ Ω₂ I₁ I₂`. -/
theorem transformClass_of_hasLaw {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁)
    (hΩ₂ : MeasurableSet Ω₂) {I₁ I₂ : Vec2 → ℝ}
    (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_meas : AEStronglyMeasurable I₁ (volume.restrict Ω₁))
    (hI₂_meas : AEStronglyMeasurable I₂ (volume.restrict Ω₂))
    {T : Vec2 → Vec2} (hmaps : MapsTo T Ω₁ Ω₂) (hTm : AEMeasurable T (volume.restrict Ω₁))
    (hlaw : HasLaw T (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁)) :
    TransformClass Ω₁ Ω₂ I₁ I₂ T := by
  refine ⟨hmaps, hTm, fun φ ↦ ?_⟩
  rw [← integral_intensityMeasure hΩ₁ hI₁_nonneg hI₁_meas (fun x ↦ φ (T x)),
    ← integral_intensityMeasure hΩ₂ hI₂_nonneg hI₂_meas (fun y ↦ φ y),
    ← hlaw.map_eq, integral_map hlaw.aemeasurable φ.continuous.aestronglyMeasurable]

/-- **Jacobian equation `(2)`**: if `T ∈ TransformClass Ω₁ Ω₂ I₁ I₂` is injective and
differentiable on `Ω₁` with image `T '' Ω₁ = Ω₂`, then `I₁ x = I₂ (T x) * |(T' x).det|`
for Lebesgue-almost every `x ∈ Ω₁`. -/
theorem jacobian_ae_eq_of_mem_transformClass {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁)
    (hΩ₂ : MeasurableSet Ω₂) {I₁ I₂ : Vec2 → ℝ}
    (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_int : IntegrableOn I₁ Ω₁) (hI₂_int : IntegrableOn I₂ Ω₂)
    {T : Vec2 → Vec2} {T' : Vec2 → (Vec2 →L[ℝ] Vec2)}
    (hT : TransformClass Ω₁ Ω₂ I₁ I₂ T)
    (hT' : ∀ x ∈ Ω₁, HasFDerivWithinAt T (T' x) Ω₁ x)
    (hTinj : InjOn T Ω₁) (hTimg : T '' Ω₁ = Ω₂) :
    ∀ᵐ x ∂(volume.restrict Ω₁), I₁ x = I₂ (T x) * |(T' x).det| := by
  have hlaw := mem_transformClass_hasLaw hΩ₁ hΩ₂ hI₁_nonneg hI₂_nonneg hI₁_int hI₂_int hT
  have hmeas_int : ∀ s : Set Vec2, MeasurableSet s →
      ∫ x in Ω₁ ∩ s, I₁ x = ∫ x in Ω₁ ∩ s, I₂ (T x) * |(T' x).det| := by
    intro s hs
    let s₁ := Ω₁ ∩ s
    have hs₁ : MeasurableSet s₁ := hΩ₁.inter hs
    have hemb₁ := measurableEmbedding_of_fderivWithin hs₁
      (fun x hx ↦ (hT' x hx.1).mono inter_subset_left) (hTinj.mono inter_subset_left)
    have hTs₁_meas : MeasurableSet (T '' s₁) := by
      rw [show T '' s₁ = range (s₁.domRestrict T) by ext y; simp]
      exact hemb₁.measurableSet_range
    have h_lhs :
        ∫ y, (T '' s₁).indicator (fun _ ↦ (1 : ℝ)) y ∂((intensityMeasure Ω₁ I₁).map T) =
          ∫ x in s₁, I₁ x := by
      rw [integral_map hlaw.aemeasurable
        ((measurable_const.indicator hTs₁_meas).aestronglyMeasurable),
        integral_intensityMeasure hΩ₁ hI₁_nonneg hI₁_int.aestronglyMeasurable]
      have h_ind : (∫ x in Ω₁, I₁ x * (T '' s₁).indicator (fun _ ↦ (1 : ℝ)) (T x)) =
          ∫ x in Ω₁, s₁.indicator I₁ x := by
        refine setIntegral_congr_fun hΩ₁ fun x hx ↦ ?_
        by_cases hxs : x ∈ s₁
        · simp [Set.indicator_of_mem hxs, Set.indicator_of_mem (mem_image_of_mem T hxs)]
        · have hTx : T x ∉ T '' s₁ := by
            rintro ⟨y, hy, hyx⟩
            exact hxs (hTinj hy.1 hx hyx ▸ hy)
          simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hTx]
      rw [h_ind, setIntegral_indicator hs₁, inter_eq_self_of_subset_right inter_subset_left]
    have h_rhs :
        ∫ y, (T '' s₁).indicator (fun _ ↦ (1 : ℝ)) y ∂(intensityMeasure Ω₂ I₂) =
          ∫ x in s₁, |(T' x).det| * I₂ (T x) := by
      rw [integral_intensityMeasure hΩ₂ hI₂_nonneg hI₂_int.aestronglyMeasurable]
      have hsub_img : T '' s₁ ⊆ Ω₂ := by
        rw [← hTimg]
        exact image_mono inter_subset_left
      have h_ind : (∫ y in Ω₂, I₂ y * (T '' s₁).indicator (fun _ ↦ (1 : ℝ)) y) =
          ∫ y in T '' s₁, I₂ y := by
        have h_eq : (∫ y in Ω₂, I₂ y * (T '' s₁).indicator (fun _ ↦ (1 : ℝ)) y) =
            ∫ y in Ω₂, (T '' s₁).indicator I₂ y := by
          refine setIntegral_congr_fun hΩ₂ fun y _ ↦ ?_
          by_cases hy : y ∈ T '' s₁
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy]
        rw [h_eq, setIntegral_indicator hTs₁_meas, inter_eq_self_of_subset_right hsub_img]
      rw [h_ind, integral_image_eq_integral_abs_det_fderiv_smul volume hs₁
        (fun x hx ↦ (hT' x hx.1).mono inter_subset_left) (hTinj.mono inter_subset_left) I₂]
      simp [smul_eq_mul]
    rw [← hlaw.map_eq] at h_rhs
    have heq := h_lhs.symm.trans h_rhs
    simpa only [s₁, mul_comm (I₂ (T _)) |(T' _).det|] using heq
  have hint_rhs : Integrable (fun x ↦ I₂ (T x) * |(T' x).det|) (volume.restrict Ω₁) := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hΩ₁ hT' hTinj
      I₂).1 (hTimg.symm ▸ hI₂_int)
    simpa [IntegrableOn, smul_eq_mul, mul_comm] using h1
  refine MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq I₁
    (fun x ↦ I₂ (T x) * |(T' x).det|) hI₁_int hint_rhs fun s hs _ ↦ ?_
  simpa only [Measure.restrict_restrict hs, inter_comm s Ω₁] using hmeas_int s hs

/-- Converse Jacobian identity: if `T` is injective and differentiable on `Ω₁` with `T '' Ω₁ = Ω₂`
and `I₁ x = I₂ (T x) * |(T' x).det|` on `Ω₁`, then `T ∈ TransformClass Ω₁ Ω₂ I₁ I₂`. -/
theorem mem_transformClass_of_jacobian_eq {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁)
    {I₁ I₂ : Vec2 → ℝ} {T : Vec2 → Vec2} {T' : Vec2 → (Vec2 →L[ℝ] Vec2)}
    (hT' : ∀ x ∈ Ω₁, HasFDerivWithinAt T (T' x) Ω₁ x)
    (hTinj : InjOn T Ω₁) (hTimg : T '' Ω₁ = Ω₂)
    (hjac : ∀ x ∈ Ω₁, I₁ x = I₂ (T x) * |(T' x).det|) :
    TransformClass Ω₁ Ω₂ I₁ I₂ T := by
  have hmaps : MapsTo T Ω₁ Ω₂ := by
    intro x hx
    rw [← hTimg]
    exact mem_image_of_mem T hx
  have hTcont : ContinuousOn T Ω₁ := fun x hx ↦ (hT' x hx).continuousWithinAt
  have hTm : AEMeasurable T (volume.restrict Ω₁) := hTcont.aemeasurable hΩ₁
  refine ⟨hmaps, hTm, fun φ ↦ ?_⟩
  rw [← hTimg, integral_image_eq_integral_abs_det_fderiv_smul volume hΩ₁ hT' hTinj
    (fun y ↦ I₂ y * φ y)]
  refine setIntegral_congr_fun hΩ₁ fun x hx ↦ ?_
  rw [smul_eq_mul, hjac x hx]
  ring

/-- The weighted Monge functional `M(T) = ∫ x in Ω₁, I₁ x * C x (T x)` over `Ω₁`. -/
def mongeFunctional (Ω₁ : Set Vec2) (I₁ : Vec2 → ℝ) (C : Vec2 → Vec2 → ℝ)
    (T : Vec2 → Vec2) : ℝ :=
  ∫ x in Ω₁, I₁ x * C x (T x)

theorem mongeFunctional_def (Ω₁ : Set Vec2) (I₁ : Vec2 → ℝ) (C : Vec2 → Vec2 → ℝ)
    (T : Vec2 → Vec2) :
    mongeFunctional Ω₁ I₁ C T = ∫ x in Ω₁, I₁ x * C x (T x) := by
  unfold mongeFunctional
  rfl

/-- For nonnegative cost `C` and nonnegative integrable intensity `I₁` on `Ω₁`, `ENNReal.ofReal`
of `mongeFunctional Ω₁ I₁ C T` coincides with `TauCeti.transportMapCost` against
`intensityMeasure Ω₁ I₁`. -/
theorem ofReal_mongeFunctional_eq_transportMapCost {Ω₁ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁)
    {I₁ : Vec2 → ℝ} (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x)
    (hI₁_meas : AEStronglyMeasurable I₁ (volume.restrict Ω₁))
    {C : Vec2 → Vec2 → ℝ} (hC_nonneg : ∀ x y, 0 ≤ C x y)
    {T : Vec2 → Vec2} (hC_meas : AEMeasurable (fun x ↦ C x (T x)) (volume.restrict Ω₁))
    (hint : IntegrableOn (fun x ↦ I₁ x * C x (T x)) Ω₁) :
    ENNReal.ofReal (mongeFunctional Ω₁ I₁ C T) =
      TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (C z.1 z.2))
        (intensityMeasure Ω₁ I₁) T := by
  rw [mongeFunctional_def, TauCeti.transportMapCost_def, intensityMeasure_def,
    ofReal_integral_eq_lintegral_ofReal hint, lintegral_withDensity_eq_lintegral_mul₀']
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ₁] with x hx
    simp [ENNReal.ofReal_mul (hI₁_nonneg x hx)]
  · exact hI₁_meas.aemeasurable.ennreal_ofReal
  · exact (hC_meas.ennreal_ofReal).mono_ac (withDensity_absolutelyContinuous _ _)
  · filter_upwards [ae_restrict_mem hΩ₁] with x hx
    exact mul_nonneg (hI₁_nonneg x hx) (hC_nonneg x (T x))

end Papers.arxiv_2606_10745
