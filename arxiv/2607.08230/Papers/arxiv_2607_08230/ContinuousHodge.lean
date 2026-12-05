module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Marina Meila, "Selecting
   Interpretable Circular Coordinates from Data", arXiv:2607.08230v1,
   https://arxiv.org/abs/2607.08230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Geometry.Hodge.Harmonic
public import PaperLib.Geometry.Riemannian.HodgeDecomposition
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.IndexTheory.ModelReduction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-! # Continuous Hodge Formulation, Matroid Reduction, and Noisy Homology Classes
Continuous Hodge-theoretic and matroidal formulation of circular coordinate selection on smooth
compact Riemannian manifolds (`SelectingCircularCoordinates.tex`, lines 122–239), orthogonality of
noisy singular homology classes (`circular-discrete.tex`, lines 165–213), and non-vacuity witnesses
on `Circle`, formalized from `arXiv:2607.08230v1`. -/

public section
noncomputable section
open Bundle CategoryTheory MeasureTheory Module Set
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2607_08230
section FormL2
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
private theorem continuous_alternatingFormInner_apply
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (α β : TauCeti.SmoothForm I M ℝ 1) : Continuous (fun x : M ↦
      TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)) := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (α.isSmoothForm.contMDiff_alternatingFormInner β.isSmoothForm).continuous
section WithVolume
variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
variable (I) in
/-- The `L²` inner product of two smooth real `1`-forms against `riemannianVolume`. -/
def formL2Inner [LindelofSpace M] (α β : TauCeti.SmoothForm I M ℝ 1) : ℝ :=
  ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)
    ∂TauCeti.riemannianVolume I M
theorem formL2Inner_def [LindelofSpace M] (α β : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I α β = ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x)
      ∂TauCeti.riemannianVolume I M := by rfl
variable (I) in
/-- The squared `L²` norm of a smooth real `1`-form against `riemannianVolume`. -/
def formL2NormSq [LindelofSpace M] (α : TauCeti.SmoothForm I M ℝ 1) : ℝ := formL2Inner I α α
theorem formL2NormSq_def [LindelofSpace M] (α : TauCeti.SmoothForm I M ℝ 1) :
    formL2NormSq I α = formL2Inner I α α := by rfl
theorem formL2Inner_comm [LindelofSpace M] (α β : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I α β = formL2Inner I β α := by
  simp only [formL2Inner_def, TauCeti.alternatingFormInner_comm]
@[simp] theorem formL2Inner_smul_left [LindelofSpace M] (c : ℝ)
    (α β : TauCeti.SmoothForm I M ℝ 1) : formL2Inner I (c • α) β = c * formL2Inner I α β := by
  simp only [formL2Inner_def, Submodule.coe_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, MeasureTheory.integral_const_mul]
@[simp] theorem formL2Inner_smul_right [LindelofSpace M] (c : ℝ)
    (α β : TauCeti.SmoothForm I M ℝ 1) : formL2Inner I α (c • β) = c * formL2Inner I α β := by
  rw [formL2Inner_comm, formL2Inner_smul_left, formL2Inner_comm]
@[simp] theorem formL2Inner_zero_left [LindelofSpace M] (β : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I (0 : TauCeti.SmoothForm I M ℝ 1) β = 0 := by
  simpa using formL2Inner_smul_left (I := I) 0 0 β
@[simp] theorem formL2Inner_zero_right [LindelofSpace M] (α : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I α (0 : TauCeti.SmoothForm I M ℝ 1) = 0 := by
  rw [formL2Inner_comm, formL2Inner_zero_left]
theorem formL2NormSq_nonneg [LindelofSpace M] (α : TauCeti.SmoothForm I M ℝ 1) :
    0 ≤ formL2NormSq I α :=
  MeasureTheory.integral_nonneg fun x ↦ TauCeti.alternatingFormInner_self_nonneg (α.1 x)
@[simp] theorem formL2NormSq_smul [LindelofSpace M] (c : ℝ) (α : TauCeti.SmoothForm I M ℝ 1) :
    formL2NormSq I (c • α) = c ^ 2 * formL2NormSq I α := by
  rw [formL2NormSq_def, formL2NormSq_def, formL2Inner_smul_left, formL2Inner_smul_right]; ring

section SmoothMetric
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
theorem formL2Inner_add_left (α β γ : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I (α + β) γ = formL2Inner I α γ + formL2Inner I β γ := by
  simp only [formL2Inner_def, Submodule.coe_add, Pi.add_apply, map_add, LinearMap.add_apply]
  exact MeasureTheory.integral_add
    ((continuous_alternatingFormInner_apply α γ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_alternatingFormInner_apply β γ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
theorem formL2Inner_add_right (α β γ : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I α (β + γ) = formL2Inner I α β + formL2Inner I α γ := by
  rw [formL2Inner_comm, formL2Inner_add_left, formL2Inner_comm, formL2Inner_comm γ α]
theorem formL2Inner_sub_left (α β γ : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I (α - β) γ = formL2Inner I α γ - formL2Inner I β γ := by
  rw [sub_eq_add_neg, formL2Inner_add_left, ← neg_one_smul ℝ β, formL2Inner_smul_left]; ring
theorem formL2Inner_sub_right (α β γ : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I α (β - γ) = formL2Inner I α β - formL2Inner I α γ := by
  rw [formL2Inner_comm, formL2Inner_sub_left, formL2Inner_comm, formL2Inner_comm γ α]
theorem formL2Inner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.SmoothForm I M ℝ 1) (β : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I (∑ i ∈ s, f i) β = ∑ i ∈ s, formL2Inner I (f i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, formL2Inner_add_left, ih, Finset.sum_insert ha]
theorem formL2Inner_sum_right {ι : Type*} (s : Finset ι)
    (α : TauCeti.SmoothForm I M ℝ 1) (f : ι → TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I α (∑ i ∈ s, f i) = ∑ i ∈ s, formL2Inner I α (f i) := by
  rw [formL2Inner_comm, formL2Inner_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ formL2Inner_comm _ _
theorem formL2NormSq_add (α β : TauCeti.SmoothForm I M ℝ 1) :
    formL2NormSq I (α + β) = formL2NormSq I α + 2 * formL2Inner I α β + formL2NormSq I β := by
  rw [formL2NormSq_def, formL2Inner_add_left, formL2Inner_add_right, formL2Inner_add_right,
    formL2Inner_comm β α, ← formL2NormSq_def, ← formL2NormSq_def]; ring
/-- `formL2Inner` equals the oriented top-form integral against `riemannianVolumeForm`. -/
theorem formL2Inner_eq_integralTopForm {m : ℕ} [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (α β : TauCeti.SmoothForm I M ℝ 1) :
    formL2Inner I α β = TauCeti.integralTopForm o (fun x ↦
      TauCeti.alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x) •
        TauCeti.riemannianVolumeForm o x) :=
  (TauCeti.integralTopForm_smul_riemannianVolumeForm o
    (continuous_alternatingFormInner_apply α β)).symm
/-- `formL2Inner` equals the oriented integral of `α ∧ ⋆β` when `1 + l = m`. -/
theorem formL2Inner_eq_integralTopForm_wedge_hodgeStar {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (α β : TauCeti.SmoothForm I M ℝ 1) : formL2Inner I α β = TauCeti.integralTopForm o
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) h1l
        (TauCeti.SmoothForm.wedge α (TauCeti.SmoothForm.hodgeStar o h1l β)) :
          TauCeti.RoughForm I M ℝ m) := by
  have : NeZero m := ⟨by omega⟩
  rw [formL2Inner_eq_integralTopForm o α β,
    TauCeti.SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o h1l α β]

section ClosedManifold
variable [BoundarylessManifold I M] [T2Space M] {m l : ℕ}
/-- On harmonic `1`-forms, `formL2Inner` agrees with the Poincaré pairing against `⋆`. -/
theorem formL2Inner_eq_poincarePairing_hodgeStar
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (α β : TauCeti.harmonicForms o h1l) : formL2Inner I α.1 β.1 =
      TauCeti.poincarePairing I M (o.reindex (finCongr h1l.symm))
        (TauCeti.harmonicForms.toDeRhamCohomology o h1l α)
        (TauCeti.harmonicForms.toCompactlySupportedDeRhamCohomologyDual o h1l β) := by
  have : NeZero m := ⟨by omega⟩
  rw [formL2Inner_eq_integralTopForm o α.1 β.1,
    TauCeti.harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm o h1l α β]
/-- Harmonic `1`-forms are `L²`-orthogonal to exact `1`-forms on a closed oriented manifold. -/
theorem formL2Inner_eq_zero_of_mem_harmonicForms_of_mem_exactForms
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {h η : TauCeti.SmoothForm I M ℝ 1}
    (hh : h ∈ TauCeti.harmonicForms o h1l) (hη : η ∈ TauCeti.exactForms I M 1) :
    formL2Inner I h η = 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [TauCeti.exactForms_succ, LinearMap.mem_range] at hη; obtain ⟨f, rfl⟩ := hη
  rw [formL2Inner_comm, formL2Inner_eq_integralTopForm o]
  exact TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero
    o h1l f (TauCeti.codifferential_eq_zero_of_mem_harmonicForms o h1l hh)
    (.inr (by simp [TauCeti.compactlySupportedForms_eq_top]))
/-- Every nonzero harmonic `1`-form on a closed oriented manifold has positive `formL2NormSq`. -/
theorem formL2NormSq_pos_of_ne_zero
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {α : TauCeti.harmonicForms o h1l} (hα : α ≠ 0) : 0 < formL2NormSq I α.1 := by
  have : NeZero m := ⟨by omega⟩
  rw [formL2NormSq_def, formL2Inner_eq_poincarePairing_hodgeStar o h1l α α]
  exact TauCeti.harmonicForms.poincarePairing_hodgeStar_self_pos o h1l hα
end ClosedManifold
end SmoothMetric
end WithVolume
end FormL2

section AngularForm
/-- The standard period-`1` closed angular `1`-form `(2π)⁻¹ dθ` on `Circle`. -/
def unitAngularClosedForm : TauCeti.closedForms (𝓡 1) Circle 1 :=
  ((2 * Real.pi)⁻¹ : ℝ) • TauCeti.circleAngularClosedForm
theorem unitAngularClosedForm_def :
    unitAngularClosedForm = ((2 * Real.pi)⁻¹ : ℝ) • TauCeti.circleAngularClosedForm := by rfl
/-- The standard winding-`1` loop `t ↦ exp(2π i t)` based at `1` on `Circle`. -/
def standardCircleLoop : Path (1 : Circle) (1 : Circle) :=
  { toFun := fun t ↦ Circle.exp (2 * Real.pi * t), continuous_toFun := by fun_prop,
    source' := by simp, target' := by simp [Circle.exp_two_pi] }
@[simp] theorem standardCircleLoop_apply (t : unitInterval) :
    standardCircleLoop t = Circle.exp (2 * Real.pi * t) := by rfl
/-- `unitAngularClosedForm` integrates to `1` around `standardCircleLoop`. -/
theorem pathClassIntegral_unitAngularClosedForm_standardCircleLoop :
    TauCeti.pathClassIntegral (unitAngularClosedForm.1 : TauCeti.RoughForm (𝓡 1) Circle ℝ 1)
      (.mk standardCircleLoop) = 1 := by
  have hvel : ∀ t : ℝ,
      TauCeti.Manifold.curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (2 * Real.pi * s)) t =
        (2 * Real.pi) • TauCeti.Manifold.curveVelocity (𝓡 1) Circle.exp (2 * Real.pi * t) :=
    fun t ↦ TauCeti.Manifold.curveVelocity_comp
      (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))
      ((contMDiff_circleExp (m := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
  have hpt : ∀ t : ℝ, TauCeti.circleAngularForm (Circle.exp (2 * Real.pi * t))
      (fun _ ↦ TauCeti.Manifold.curveVelocity (𝓡 1)
        (fun s : ℝ ↦ Circle.exp (2 * Real.pi * s)) t) = 2 * Real.pi := fun t ↦ by
    rw [hvel t]
    have hsm := (TauCeti.circleAngularForm (Circle.exp (2 * Real.pi * t))).map_smul_univ
      (fun _ ↦ 2 * Real.pi)
      (fun _ ↦ TauCeti.Manifold.curveVelocity (𝓡 1) Circle.exp (2 * Real.pi * t))
    rw [TauCeti.circleAngularForm_apply_curveVelocity_circleExp] at hsm; simpa using hsm
  have hcl : TauCeti.mextDeriv TauCeti.circleAngularForm = 0 := by
    simpa [TauCeti.coe_circleAngularClosedForm] using
      (TauCeti.mem_closedForms (𝓡 1) TauCeti.circleAngularClosedForm.1).mp
        TauCeti.circleAngularClosedForm.2
  have hpci : TauCeti.pathClassIntegral TauCeti.circleAngularForm (.mk standardCircleLoop) =
      2 * Real.pi := by
    rw [TauCeti.pathClassIntegral_mk_eq_pathIntegral
      (TauCeti.isSmoothForm_circleAngularForm.of_le (by simp)) hcl
      ((contMDiff_circleExp (m := 1)).comp (contDiff_const.mul contDiff_id).contMDiff)
      (c := fun s : ℝ ↦ Circle.exp (2 * Real.pi * s)) (γ := standardCircleLoop) (fun _ ↦ rfl),
      TauCeti.pathIntegral_def]
    simp_rw [hpt, intervalIntegral.integral_const (2 * Real.pi), sub_zero, one_smul]
  rw [show (unitAngularClosedForm.1 : TauCeti.RoughForm (𝓡 1) Circle ℝ 1) =
      (2 * Real.pi)⁻¹ • TauCeti.circleAngularForm by
        rw [unitAngularClosedForm_def, Submodule.coe_smul, Submodule.coe_smul,
          TauCeti.coe_circleAngularClosedForm],
    TauCeti.pathClassIntegral_smul, hpci, smul_eq_mul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

section PullbackAngular
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Smooth pullback `ω(g) = g^* dθ` of `unitAngularClosedForm` along `g : M → Circle`. -/
def pulledBackAngularForm (g : M → Circle) (hg : ContMDiff I (𝓡 1) ∞ g) :
    TauCeti.SmoothForm I M ℝ 1 := TauCeti.SmoothForm.mpullback g hg unitAngularClosedForm.1
theorem pulledBackAngularForm_def (g : M → Circle) (hg : ContMDiff I (𝓡 1) ∞ g) :
    pulledBackAngularForm g hg = TauCeti.SmoothForm.mpullback g hg unitAngularClosedForm.1 := by rfl
theorem pulledBackAngularForm_mem_closedForms (g : M → Circle) (hg : ContMDiff I (𝓡 1) ∞ g) :
    pulledBackAngularForm g hg ∈ TauCeti.closedForms I M 1 := by
  rw [TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero, pulledBackAngularForm_def,
    TauCeti.SmoothForm.mextDerivₗ_mpullback,
    (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero (𝓡 1) _).mp unitAngularClosedForm.2, map_zero]
/-- The pulled-back angular `1`-form packaged in `TauCeti.closedForms I M 1`. -/
def pulledBackAngularClosedForm (g : M → Circle) (hg : ContMDiff I (𝓡 1) ∞ g) :
    TauCeti.closedForms I M 1 :=
  ⟨pulledBackAngularForm g hg, pulledBackAngularForm_mem_closedForms g hg⟩
@[simp] theorem coe_pulledBackAngularClosedForm (g : M → Circle) (hg : ContMDiff I (𝓡 1) ∞ g) :
    (pulledBackAngularClosedForm g hg : TauCeti.SmoothForm I M ℝ 1) =
      pulledBackAngularForm g hg := by rfl
/-- The real de Rham cohomology class `[ω(g)] ∈ H¹_dR(M)` of `g : M → Circle`. -/
def pulledBackAngularClass (g : M → Circle) (hg : ContMDiff I (𝓡 1) ∞ g) :
    TauCeti.deRhamCohomology I M 1 :=
  TauCeti.deRhamCohomology.mk I 1 (pulledBackAngularClosedForm g hg)
theorem pulledBackAngularClass_def (g : M → Circle) (hg : ContMDiff I (𝓡 1) ∞ g) :
    pulledBackAngularClass g hg =
      TauCeti.deRhamCohomology.mk I 1 (pulledBackAngularClosedForm g hg) := by rfl
@[simp] theorem pulledBackAngularForm_id :
    pulledBackAngularForm (I := 𝓡 1) (id : Circle → Circle) contMDiff_id =
      unitAngularClosedForm.1 := by
  rw [pulledBackAngularForm_def, TauCeti.SmoothForm.mpullback_id, LinearMap.id_apply]
theorem pulledBackAngularForm_comp {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (i : M → M') (hi : ContMDiff I I' ∞ i) (g : M' → Circle) (hg : ContMDiff I' (𝓡 1) ∞ g) :
    pulledBackAngularForm (g ∘ i) (hg.comp hi) =
      TauCeti.SmoothForm.mpullback i hi (pulledBackAngularForm g hg) :=
  (TauCeti.SmoothForm.mpullback_mpullback i g hi hg unitAngularClosedForm.1).symm
end PullbackAngular
end AngularForm

section IntegerPeriods
variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
/-- A smooth `1`-form `α` has integer periods if it is closed and integrates to an integer on
every singular `1`-homology class in `H₁(M; ℤ)`. -/
def HasIntegerPeriods (α : TauCeti.SmoothForm I M ℝ 1) : Prop :=
  α ∈ TauCeti.closedForms I M 1 ∧ ∀ c : ((TauCeti.singularChains ℤ).obj (.of M)).homology 1,
    ∃ n : ℤ, TauCeti.homologyPeriodHom (α.1 : TauCeti.RoughForm I M ℝ 1) c = (n : ℝ)
theorem hasIntegerPeriods_iff (α : TauCeti.SmoothForm I M ℝ 1) :
    HasIntegerPeriods α ↔ α ∈ TauCeti.closedForms I M 1 ∧
      ∀ c : ((TauCeti.singularChains ℤ).obj (.of M)).homology 1,
        ∃ n : ℤ, TauCeti.homologyPeriodHom (α.1 : TauCeti.RoughForm I M ℝ 1) c = (n : ℝ) := by rfl
/-- Circular coordinate `M → ℝ / ℤ` defined by path integration from `x₀` modulo `ℤ`. -/
def circularCoordOfForm [PathConnectedSpace M] (x₀ : M) (α : TauCeti.SmoothForm I M ℝ 1)
    (x : M) : AddCircle (1 : ℝ) :=
  ((TauCeti.pathClassIntegral (F := ℝ) (α.1 : TauCeti.RoughForm I M ℝ 1)
    (.mk (PathConnectedSpace.somePath x₀ x)) : ℝ) : AddCircle (1 : ℝ))
theorem circularCoordOfForm_def [PathConnectedSpace M] (x₀ : M)
    (α : TauCeti.SmoothForm I M ℝ 1) (x : M) : circularCoordOfForm x₀ α x =
      ((TauCeti.pathClassIntegral (F := ℝ) (α.1 : TauCeti.RoughForm I M ℝ 1)
        (.mk (PathConnectedSpace.somePath x₀ x)) : ℝ) : AddCircle (1 : ℝ)) := by rfl
/-- Path independence of `circularCoordOfForm` when `α` has integer periods. -/
theorem circularCoordOfForm_eq_of_path [PathConnectedSpace M] (x₀ : M)
    {α : TauCeti.SmoothForm I M ℝ 1} (hα : HasIntegerPeriods α) {x : M} (γ : Path x₀ x) :
    ((TauCeti.pathClassIntegral (F := ℝ) (α.1 : TauCeti.RoughForm I M ℝ 1) (.mk γ) : ℝ) :
        AddCircle (1 : ℝ)) = circularCoordOfForm x₀ α x := by
  let γ₀ : Path x₀ x := PathConnectedSpace.somePath x₀ x
  obtain ⟨n, hn⟩ := hα.2 (TauCeti.HurewiczOne.H₁AddEquivHomology (.of M)
    (TauCeti.HurewiczOne.loopClass (X := .of M) (γ.trans γ₀.symm)))
  have hloop : TauCeti.pathClassIntegral (F := ℝ) (α.1 : TauCeti.RoughForm I M ℝ 1)
      (.mk (γ.trans γ₀.symm)) = (n : ℝ) := by
    rw [← TauCeti.homologyPeriodHom_loopClass (φ := (α.1 : TauCeti.RoughForm I M ℝ 1))]; exact hn
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    TauCeti.pathClassIntegral_trans, TauCeti.pathClassIntegral_symm] at hloop
  rw [circularCoordOfForm_def]
  change (QuotientAddGroup.mk _ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-n, by simp only [zsmul_eq_mul, Int.cast_neg, mul_one]; linarith⟩
theorem circularCoordOfForm_basepoint [PathConnectedSpace M] (x₀ : M)
    {α : TauCeti.SmoothForm I M ℝ 1} (hα : HasIntegerPeriods α) :
    circularCoordOfForm x₀ α x₀ = 0 := by
  rw [← circularCoordOfForm_eq_of_path x₀ hα (Path.refl x₀)]
  change ((TauCeti.pathClassIntegral (F := ℝ) (α.1 : TauCeti.RoughForm I M ℝ 1) (.refl x₀) : ℝ) :
    AddCircle (1 : ℝ)) = 0
  rw [TauCeti.pathClassIntegral_refl]; rfl
end IntegerPeriods

section ContinuousMatroid
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
/-- Total Dirichlet energy `∑_{j ∈ S} ‖ω(g_j)‖²_{L²}` of a subset `S` of circular coordinates. -/
def dirichletEnergy {J : ℕ} (g : Fin J → M → Circle)
    (hg : ∀ j, ContMDiff I (𝓡 1) ∞ (g j)) (S : Finset (Fin J)) : ℝ :=
  ∑ j ∈ S, formL2NormSq I (pulledBackAngularForm (g j) (hg j))
theorem dirichletEnergy_def {J : ℕ} (g : Fin J → M → Circle)
    (hg : ∀ j, ContMDiff I (𝓡 1) ∞ (g j)) (S : Finset (Fin J)) :
    dirichletEnergy g hg S = ∑ j ∈ S, formL2NormSq I (pulledBackAngularForm (g j) (hg j)) := by rfl
theorem dirichletEnergy_nonneg {J : ℕ} (g : Fin J → M → Circle)
    (hg : ∀ j, ContMDiff I (𝓡 1) ∞ (g j)) (S : Finset (Fin J)) : 0 ≤ dirichletEnergy g hg S :=
  Finset.sum_nonneg fun _ _ ↦ formL2NormSq_nonneg _

section GramDefs
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m l k : ℕ}
/-- The Gram matrix `Q_{ij} = ⟨b_i, b_j⟩_{L²}` of a basis `b` of harmonic `1`-forms. -/
def gramMatrix (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ formL2Inner I (b i).1 (b j).1
@[simp] theorem gramMatrix_apply (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l)) (i j : Fin k) :
    gramMatrix o h1l b i j = formL2Inner I (b i).1 (b j).1 := by rfl
theorem gramMatrix_isHermitian (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l)) :
    (gramMatrix o h1l b).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrix_apply]
  exact formL2Inner_comm (b j).1 (b i).1
theorem dotProduct_gramMatrix_mulVec (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (x y : Fin k → ℝ) : dotProduct x ((gramMatrix o h1l b).mulVec y) =
      formL2Inner I (∑ i, x i • (b i).1) (∑ j, y j • (b j).1) := by
  rw [formL2Inner_sum_left]
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, formL2Inner_sum_right,
    formL2Inner_smul_left, formL2Inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Projection coordinate vector `Q⁻¹ (⟨b_i, φ⟩_{L²})_i ∈ ℝ^k` of `φ` onto `b`. -/
def harmonicProj (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (φ : TauCeti.SmoothForm I M ℝ 1) : Fin k → ℝ :=
  (gramMatrix o h1l b)⁻¹.mulVec (fun i ↦ formL2Inner I (b i).1 φ)
theorem harmonicProj_def (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (φ : TauCeti.SmoothForm I M ℝ 1) : harmonicProj o h1l b φ =
      (gramMatrix o h1l b)⁻¹.mulVec (fun i ↦ formL2Inner I (b i).1 φ) := by rfl
/-- Harmonic representative `∑_i P(φ)_i b_i` obtained from the Gram projection of `φ`. -/
def harmonicRep (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (φ : TauCeti.SmoothForm I M ℝ 1) : TauCeti.SmoothForm I M ℝ 1 :=
  ∑ i, harmonicProj o h1l b φ i • (b i).1
theorem harmonicRep_def (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (φ : TauCeti.SmoothForm I M ℝ 1) :
    harmonicRep o h1l b φ = ∑ i, harmonicProj o h1l b φ i • (b i).1 := by rfl
theorem harmonicRep_mem_harmonicForms (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (φ : TauCeti.SmoothForm I M ℝ 1) : harmonicRep o h1l b φ ∈ TauCeti.harmonicForms o h1l :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b i).2
theorem harmonicProj_add (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (φ₁ φ₂ : TauCeti.SmoothForm I M ℝ 1) :
    harmonicProj o h1l b (φ₁ + φ₂) = harmonicProj o h1l b φ₁ + harmonicProj o h1l b φ₂ := by
  simp only [harmonicProj_def, ← Matrix.mulVec_add]
  exact congrArg _ (funext fun i ↦ formL2Inner_add_right (b i).1 φ₁ φ₂)
/-- Quadratic Gram identity `P(φ)ᵀ Q P(φ) = ‖h(φ)‖²_{L²}`. -/
theorem dotProduct_gramMatrix_harmonicProj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (φ : TauCeti.SmoothForm I M ℝ 1) : dotProduct (harmonicProj o h1l b φ)
      ((gramMatrix o h1l b).mulVec (harmonicProj o h1l b φ)) =
        formL2NormSq I (harmonicRep o h1l b φ) := by
  rw [dotProduct_gramMatrix_mulVec, ← harmonicRep_def, formL2NormSq_def]
/-- Determinant criterion for `{P(g_j)}_{j ∈ S}` (`|S| = k`) to form a basis of `ℝ^k`. -/
theorem basis_harmonicProj_iff_det_ne_zero {J : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (g : Fin J → M → Circle) (hg : ∀ j, ContMDiff I (𝓡 1) ∞ (g j))
    (S : Finset (Fin J)) (σ : Fin k ≃ S) :
    (LinearIndependent ℝ
        (fun s : S ↦ harmonicProj o h1l b (pulledBackAngularForm (g s.1) (hg s.1))) ∧
      Submodule.span ℝ (Set.range
        (fun s : S ↦ harmonicProj o h1l b (pulledBackAngularForm (g s.1) (hg s.1)))) = ⊤) ↔
      (Matrix.of fun i j : Fin k ↦
        harmonicProj o h1l b (pulledBackAngularForm (g (σ j).1) (hg (σ j).1)) i).det ≠ 0 := by
  let v := fun j ↦ harmonicProj o h1l b (pulledBackAngularForm (g (σ j).1) (hg (σ j).1))
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ v j i
  have hcol : A.col = v := funext fun _ ↦ funext fun _ ↦ rfl
  have hdet : A.det ≠ 0 ↔ LinearIndependent ℝ v := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
      Matrix.mulVec_injective_iff, hcol]
  rw [hdet, (linearIndependent_equiv σ).symm]; refine ⟨And.left, fun hv ↦ ⟨hv, ?_⟩⟩
  have hr : Set.range (fun s : S ↦ harmonicProj o h1l b
      (pulledBackAngularForm (g s.1) (hg s.1))) = Set.range v := by
    ext y; exact ⟨fun ⟨s, hs⟩ ↦ ⟨σ.symm s, by simpa [v] using hs⟩, fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩⟩
  rw [hr]; exact hv.span_eq_top_of_card_eq_finrank' (by simp)

section GramAndMatroid
variable [T2Space M] [BoundarylessManifold I M]
/-- Positive definiteness of the harmonic Gram matrix. -/
theorem gramMatrix_posDef (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l)) :
    (gramMatrix o h1l b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix_isHermitian o h1l b, fun x hx ↦ ?_⟩
  simp only [star_trivial]; rw [dotProduct_gramMatrix_mulVec]
  let α : TauCeti.harmonicForms o h1l := ∑ i, x i • b i
  rw [show (∑ i, x i • (b i).1) = α.1 by simp [α], ← formL2NormSq_def]
  exact formL2NormSq_pos_of_ne_zero o h1l fun h0 ↦
    hx (funext (Fintype.linearIndependent_iff.mp b.linearIndependent x h0))
theorem isUnit_det_gramMatrix (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l)) :
    IsUnit (gramMatrix o h1l b).det :=
  isUnit_iff_ne_zero.mpr (gramMatrix_posDef o h1l b).det_pos.ne'
theorem gramMatrix_inv_mul (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l)) :
    (gramMatrix o h1l b)⁻¹ * gramMatrix o h1l b = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix o h1l b)
theorem gramMatrix_mul_inv (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l)) :
    gramMatrix o h1l b * (gramMatrix o h1l b)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix o h1l b)
theorem harmonicProj_harmonic (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (α : TauCeti.harmonicForms o h1l) : harmonicProj o h1l b α.1 = b.equivFun α := by
  have hvec : (fun i ↦ formL2Inner I (b i).1 α.1) =
      (gramMatrix o h1l b).mulVec (b.equivFun α) := funext fun i ↦ by
    have hsum : α.1 = ∑ j, b.equivFun α j • (b j).1 := by
      have h := congrArg Subtype.val (b.sum_equivFun α).symm; rwa [Submodule.coe_sum] at h
    rw [hsum, formL2Inner_sum_right]
    simp only [Matrix.mulVec, dotProduct, gramMatrix_apply, formL2Inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [harmonicProj_def, hvec, Matrix.mulVec_mulVec, gramMatrix_inv_mul, Matrix.one_mulVec]
theorem harmonicProj_eq_zero_of_mem_exactForms (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    {η : TauCeti.SmoothForm I M ℝ 1} (hη : η ∈ TauCeti.exactForms I M 1) :
    harmonicProj o h1l b η = 0 := by
  rw [harmonicProj_def, show (fun i ↦ formL2Inner I (b i).1 η) = 0 from funext fun i ↦
    formL2Inner_eq_zero_of_mem_harmonicForms_of_mem_exactForms o h1l (b i).2 hη,
    Matrix.mulVec_zero]
theorem harmonicProj_eq_equivFun_toDeRhamCohomologyEquiv_symm
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l)) (φ : TauCeti.closedForms I M 1) :
    harmonicProj o h1l b φ.1 =
      b.equivFun ((TauCeti.harmonicForms.toDeRhamCohomologyEquiv o h1l).symm
        (TauCeti.deRhamCohomology.mk I 1 φ)) := by
  let h : TauCeti.harmonicForms o h1l :=
    (TauCeti.harmonicForms.toDeRhamCohomologyEquiv o h1l).symm (TauCeti.deRhamCohomology.mk I 1 φ)
  have hmk : TauCeti.deRhamCohomology.mk I 1 ⟨h.1, TauCeti.harmonicForms_le_closedForms o h1l h.2⟩ =
      TauCeti.deRhamCohomology.mk I 1 φ := by
    have h1 := (TauCeti.harmonicForms.toDeRhamCohomologyEquiv o h1l).apply_symm_apply
      (TauCeti.deRhamCohomology.mk I 1 φ)
    rwa [TauCeti.harmonicForms.toDeRhamCohomologyEquiv_apply,
      TauCeti.harmonicForms.toDeRhamCohomology_apply] at h1
  have hex : φ.1 - h.1 ∈ TauCeti.exactForms I M 1 :=
    (TauCeti.deRhamCohomology.mk_eq_zero_iff I 1
      (φ - ⟨h.1, TauCeti.harmonicForms_le_closedForms o h1l h.2⟩)).mp
      (by rw [map_sub, hmk, sub_self])
  rw [show φ.1 = h.1 + (φ.1 - h.1) by abel, harmonicProj_add, harmonicProj_harmonic,
    harmonicProj_eq_zero_of_mem_exactForms o h1l b hex, add_zero]
/-- **Hodge decomposition via Gram projection**: `φ = harmonicRep o h1l b φ + df` for closed `φ`. -/
theorem exists_hodge_decomp_eq_harmonicRep (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    {φ : TauCeti.SmoothForm I M ℝ 1} (hφ : φ ∈ TauCeti.closedForms I M 1) :
    ∃ f : TauCeti.SmoothForm I M ℝ 0, φ = harmonicRep o h1l b φ + TauCeti.mextDerivₗ I 0 f := by
  rcases Submodule.mem_sup.mp
    ((TauCeti.closedForms_eq_harmonicForms_sup_exactForms o h1l) ▸ hφ) with ⟨h, hh, η, hη, rfl⟩
  rw [TauCeti.exactForms_succ, LinearMap.mem_range] at hη; obtain ⟨f, rfl⟩ := hη; refine ⟨f, ?_⟩
  have hrep : harmonicRep o h1l b (h + TauCeti.mextDerivₗ I 0 f) = h := by
    rw [harmonicRep_def, harmonicProj_add, harmonicProj_harmonic o h1l b ⟨h, hh⟩,
      harmonicProj_eq_zero_of_mem_exactForms o h1l b
        (by rw [TauCeti.exactForms_succ]; exact ⟨f, rfl⟩), add_zero]
    have hsum := congrArg Subtype.val (b.sum_equivFun ⟨h, hh⟩); rwa [Submodule.coe_sum] at hsum
  rw [hrep]
/-- **Hodge Pythagorean identity**: `‖φ‖²_{L²} = ‖h(φ)‖²_{L²} + ‖φ - h(φ)‖²_{L²}` for closed `φ`. -/
theorem formL2NormSq_eq_harmonic_add_exact (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    {φ : TauCeti.SmoothForm I M ℝ 1} (hφ : φ ∈ TauCeti.closedForms I M 1) :
    formL2NormSq I φ = formL2NormSq I (harmonicRep o h1l b φ) +
      formL2NormSq I (φ - harmonicRep o h1l b φ) := by
  obtain ⟨f, hf⟩ := exists_hodge_decomp_eq_harmonicRep o h1l b hφ
  conv_lhs => rw [show φ = harmonicRep o h1l b φ + (φ - harmonicRep o h1l b φ) by abel]
  rw [formL2NormSq_add, formL2Inner_eq_zero_of_mem_harmonicForms_of_mem_exactForms o h1l
    (harmonicRep_mem_harmonicForms o h1l b φ)
    (by rw [sub_eq_of_eq_add' hf, TauCeti.exactForms_succ]; exact ⟨f, rfl⟩), mul_zero, add_zero]
/-- `{[ω(g_j)]}_{j ∈ S}` is a basis of `H¹_dR(M)` iff `{P(g_j)}_{j ∈ S}` is a basis of `ℝ^k`. -/
theorem basis_deRham_iff_basis_harmonicProj {J : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (g : Fin J → M → Circle) (hg : ∀ j, ContMDiff I (𝓡 1) ∞ (g j)) (S : Finset (Fin J)) :
    (LinearIndependent ℝ (fun s : S ↦ pulledBackAngularClass (g s.1) (hg s.1)) ∧
        Submodule.span ℝ (Set.range (fun s : S ↦ pulledBackAngularClass (g s.1) (hg s.1))) = ⊤) ↔
      (LinearIndependent ℝ
          (fun s : S ↦ harmonicProj o h1l b (pulledBackAngularForm (g s.1) (hg s.1))) ∧
        Submodule.span ℝ (Set.range
          (fun s : S ↦ harmonicProj o h1l b (pulledBackAngularForm (g s.1) (hg s.1)))) = ⊤) := by
  let e := (TauCeti.harmonicForms.toDeRhamCohomologyEquiv o h1l).symm.trans b.equivFun
  have hcomp : (fun s : S ↦ harmonicProj o h1l b (pulledBackAngularForm (g s.1) (hg s.1))) =
      e.toLinearMap ∘ (fun s : S ↦ pulledBackAngularClass (g s.1) (hg s.1)) :=
    funext fun s ↦ harmonicProj_eq_equivFun_toDeRhamCohomologyEquiv_symm o h1l b
      (pulledBackAngularClosedForm (g s.1) (hg s.1))
  rw [hcomp, LinearMap.linearIndependent_iff e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)]
  refine and_congr Iff.rfl ?_; rw [Set.range_comp, ← Submodule.map_span]
  refine ⟨fun htop ↦ by rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective],
    fun htop ↦ Submodule.map_injective_of_injective e.injective ?_⟩
  rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
/-- When the dictionary spans `H¹_dR(M)`, bases of `Matroid.vectorMatroid` on harmonic projections
coincide with subsets forming a basis of `H¹_dR(M)`. -/
theorem isBase_vectorMatroid_iff_basis_deRham {J : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (g : Fin J → M → Circle) (hg : ∀ j, ContMDiff I (𝓡 1) ∞ (g j))
    (hspan : Submodule.span ℝ
      (Set.range (fun j : Fin J ↦ pulledBackAngularClass (g j) (hg j))) = ⊤)
    (S : Finset (Fin J)) :
    (Matroid.vectorMatroid ℝ
        (fun j ↦ harmonicProj o h1l b (pulledBackAngularForm (g j) (hg j))) Set.univ).IsBase
        (S : Set (Fin J)) ↔
      (LinearIndependent ℝ (fun s : S ↦ pulledBackAngularClass (g s.1) (hg s.1)) ∧
        Submodule.span ℝ
          (Set.range (fun s : S ↦ pulledBackAngularClass (g s.1) (hg s.1))) = ⊤) := by
  let v := fun j ↦ harmonicProj o h1l b (pulledBackAngularForm (g j) (hg j))
  let Mv := Matroid.vectorMatroid ℝ v Set.univ
  have hvspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    let e := (TauCeti.harmonicForms.toDeRhamCohomologyEquiv o h1l).symm.trans b.equivFun
    have hcomp : v = e.toLinearMap ∘ (fun j : Fin J ↦ pulledBackAngularClass (g j) (hg j)) :=
      funext fun j ↦ harmonicProj_eq_equivFun_toDeRhamCohomologyEquiv_symm o h1l b
        (pulledBackAngularClosedForm (g j) (hg j))
    rw [hcomp, Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  rw [basis_deRham_iff_basis_harmonicProj o h1l b g hg S,
    show Set.range (fun s : S ↦ v s.1) = v '' (S : Set (Fin J)) by ext; simp]
  refine ⟨fun hB ↦ ?_, fun ⟨hli, hSspan⟩ ↦ ?_⟩
  · have hli := (Matroid.vectorMatroid_indep_iff.mp hB.indep).2
    refine ⟨hli, eq_top_iff.mpr ?_⟩; rw [← hvspan, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ (S : Set (Fin J))
    · exact Submodule.subset_span ⟨j, hj, rfl⟩
    · have hnot : ¬ Mv.Indep (insert j (S : Set (Fin J))) := fun hins ↦
        hj ((hB.eq_of_subset_indep hins (Set.subset_insert j (S : Set (Fin J)))) ▸
          Set.mem_insert j (S : Set (Fin J)))
      rw [Matroid.vectorMatroid_indep_iff_linearIndepOn] at hnot
      by_contra hmem; exact hnot ⟨Set.subset_univ _, (linearIndepOn_insert hj).mpr ⟨hli, hmem⟩⟩
  · rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨Matroid.vectorMatroid_indep_iff.mpr ⟨Set.subset_univ _, hli⟩, fun T hT hST j hjT ↦ ?_⟩
    by_contra hjS
    have hnotmem := ((linearIndepOn_insert hjS).mp
      ((Matroid.vectorMatroid_indep_iff_linearIndepOn.mp hT).2.mono (Set.insert_subset hjT hST))).2
    rw [hSspan] at hnotmem; exact hnotmem Submodule.mem_top
/-- **Vector-matroid greedy optimality**: greedy selection sorted by nondecreasing `‖ω(g_j)‖²_{L²}`
yields a basis of `H¹_dR(M)` minimizing `dirichletEnergy` over all bases of `H¹_dR(M)`. -/
theorem dirichletEnergy_min_basis_eq_greedy {J : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (b : Module.Basis (Fin k) ℝ (TauCeti.harmonicForms o h1l))
    (g : Fin J → M → Circle) (hg : ∀ j, ContMDiff I (𝓡 1) ∞ (g j))
    (hspan : Submodule.span ℝ
      (Set.range (fun j : Fin J ↦ pulledBackAngularClass (g j) (hg j))) = ⊤)
    (τ : Fin J ≃ Fin J)
    (hτ : Monotone (fun i ↦ formL2NormSq I (pulledBackAngularForm (g (τ i)) (hg (τ i))))) :
    let Mv := Matroid.vectorMatroid ℝ
      (fun j ↦ harmonicProj o h1l b (pulledBackAngularForm (g j) (hg j))) Set.univ
    let Sgreedy := greedyFinset {S : Finset (Fin J) | Mv.Indep (S : Set (Fin J))} τ
    (LinearIndependent ℝ (fun s : Sgreedy ↦ pulledBackAngularClass (g s.1) (hg s.1)) ∧
      Submodule.span ℝ
        (Set.range (fun s : Sgreedy ↦ pulledBackAngularClass (g s.1) (hg s.1))) = ⊤) ∧
      ∀ S : Finset (Fin J),
        (LinearIndependent ℝ (fun s : S ↦ pulledBackAngularClass (g s.1) (hg s.1)) ∧
          Submodule.span ℝ
            (Set.range (fun s : S ↦ pulledBackAngularClass (g s.1) (hg s.1))) = ⊤) →
        dirichletEnergy g hg Sgreedy ≤ dirichletEnergy g hg S := by
  intro Mv Sgreedy
  exact ⟨(isBase_vectorMatroid_iff_basis_deRham o h1l b g hg hspan Sgreedy).mp
      (Mv.isBase_greedyFinset τ),
    fun S hS ↦ Mv.sum_greedyFinset_le_sum_of_isBase
      (c := fun j ↦ formL2NormSq I (pulledBackAngularForm (g j) (hg j))) hτ
      ((isBase_vectorMatroid_iff_basis_deRham o h1l b g hg hspan S).mpr hS)⟩
end GramAndMatroid
end GramDefs
end ContinuousMatroid

section HomologyPeriodReal
variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
/-- The `ℝ`-linear singular homology period pairing `H₁(M; ℝ) →ₗ[ℝ] ℝ` induced by `φ`. -/
def homologyPeriodReal (φ : TauCeti.RoughForm I M ℝ 1) :
    ((TauCeti.singularChains ℝ).obj (.of M)).homology 1 →ₗ[ℝ] ℝ :=
  LinearMap.liftOfSurjective (R := ℝ)
    (f := (((TauCeti.singularChains ℝ).obj (.of M)).homologyπ 1).hom)
    (((TauCeti.singularChains ℝ).obj (.of M)).moduleCat_homologyπ_surjective 1)
    ⟨(TauCeti.chainsDesc (k := ℝ) fun s ↦
        TauCeti.pathClassIntegral φ (.mk (TauCeti.TopCat.path₁ s))) ∘ₗ
      (((TauCeti.singularChains ℝ).obj (.of M)).iCycles 1).hom, fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz ⊢
      obtain ⟨y, hy⟩ := (((TauCeti.singularChains ℝ).obj (.of M)).moduleCat_homologyπ_eq_zero_iff
        (m := 2) (by simp) z).mp hz
      rw [LinearMap.comp_apply, ← hy,
        ((TauCeti.singularChains ℝ).obj (.of M)).moduleCat_iCycles_toCycles_apply]
      refine LinearMap.congr_fun (f := (TauCeti.chainsDesc (k := ℝ) fun s ↦
          TauCeti.pathClassIntegral φ (.mk (TauCeti.TopCat.path₁ s))) ∘ₗ
          (((TauCeti.singularChains ℝ).obj (.of M)).d 2 1).hom) (g := 0)
        (TauCeti.singularChains_linearMap_ext fun τ ↦ ?_) y
      have hz' := TauCeti.HurewiczOne.chainsDesc_path₁_d (X := .of M)
        (f := fun q ↦ TauCeti.pathClassIntegral φ q)
        (fun p q ↦ TauCeti.pathClassIntegral_trans p q) (TauCeti.simplexChain (k := ℤ) τ (1 : ℤ))
      rw [LinearMap.comp_apply, LinearMap.zero_apply, ← hz',
        TauCeti.singularChains_d_simplexChain (n := 1), Fin.sum_univ_three,
        TauCeti.singularChains_d_simplexChain (n := 1), Fin.sum_univ_three]
      simp only [map_add, map_neg, map_zsmul, one_zsmul, neg_smul,
        TauCeti.chainsDesc_simplexChain_one, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
        Fin.val_two, even_two, Even.neg_pow, one_pow]⟩
@[simp] theorem homologyPeriodReal_homologyπ (φ : TauCeti.RoughForm I M ℝ 1)
    (z : ((TauCeti.singularChains ℝ).obj (.of M)).cycles 1) :
    homologyPeriodReal φ ((((TauCeti.singularChains ℝ).obj (.of M)).homologyπ 1).hom z) =
      TauCeti.chainsDesc (k := ℝ)
        (fun s ↦ TauCeti.pathClassIntegral φ (.mk (TauCeti.TopCat.path₁ s)))
        ((((TauCeti.singularChains ℝ).obj (.of M)).iCycles 1).hom z) :=
  LinearMap.equivOfSurjective_apply _ _
theorem homologyPeriodReal_add {φ ψ : TauCeti.RoughForm I M ℝ 1}
    (hφ : TauCeti.IsSmoothForm I 1 φ) (hφc : TauCeti.mextDeriv φ = 0)
    (hψ : TauCeti.IsSmoothForm I 1 ψ) (hψc : TauCeti.mextDeriv ψ = 0) :
    homologyPeriodReal (φ + ψ) = homologyPeriodReal φ + homologyPeriodReal ψ := by
  ext h
  obtain ⟨z, rfl⟩ := ((TauCeti.singularChains ℝ).obj (.of M)).moduleCat_homologyπ_surjective 1 h
  rw [LinearMap.add_apply, homologyPeriodReal_homologyπ, homologyPeriodReal_homologyπ,
    homologyPeriodReal_homologyπ, ← LinearMap.add_apply]
  refine LinearMap.congr_fun (TauCeti.singularChains_linearMap_ext fun s ↦ ?_) _
  rw [LinearMap.add_apply, TauCeti.chainsDesc_simplexChain_one,
    TauCeti.chainsDesc_simplexChain_one, TauCeti.chainsDesc_simplexChain_one,
    TauCeti.pathClassIntegral_add hφ hφc hψ hψc]
@[simp] theorem homologyPeriodReal_smul (a : ℝ) (φ : TauCeti.RoughForm I M ℝ 1) :
    homologyPeriodReal (a • φ) = a • homologyPeriodReal φ := by
  ext h
  obtain ⟨z, rfl⟩ := ((TauCeti.singularChains ℝ).obj (.of M)).moduleCat_homologyπ_surjective 1 h
  rw [LinearMap.smul_apply, homologyPeriodReal_homologyπ, homologyPeriodReal_homologyπ,
    ← LinearMap.smul_apply]
  refine LinearMap.congr_fun (TauCeti.singularChains_linearMap_ext fun s ↦ ?_) _
  rw [LinearMap.smul_apply, TauCeti.chainsDesc_simplexChain_one,
    TauCeti.chainsDesc_simplexChain_one, TauCeti.pathClassIntegral_smul]
theorem homologyPeriodReal_eq_zero_of_mem_exactForms {φ : TauCeti.SmoothForm I M ℝ 1}
    (hφ : φ ∈ TauCeti.exactForms I M 1) :
    homologyPeriodReal (φ.1 : TauCeti.RoughForm I M ℝ 1) = 0 := by
  rw [TauCeti.exactForms_succ, LinearMap.mem_range] at hφ; obtain ⟨ψ, rfl⟩ := hφ
  rw [TauCeti.mextDerivₗ_apply]
  have hstokes : TauCeti.chainsDesc (k := ℝ) (fun s ↦ TauCeti.pathClassIntegral
        (TauCeti.mextDeriv ψ.1) (.mk (TauCeti.TopCat.path₁ s))) =
      TauCeti.chainsDesc (k := ℝ) (fun v ↦ ψ.1 (_root_.TopCat.toSSetObj₀Equiv v) 0) ∘ₗ
        (((TauCeti.singularChains ℝ).obj (.of M)).d 1 0).hom :=
    TauCeti.singularChains_linearMap_ext fun s ↦ by
      rw [LinearMap.comp_apply, TauCeti.singularChains_d_simplexChain (n := 0), Fin.sum_univ_two]
      simp only [map_add, map_neg, one_zsmul, neg_smul, TauCeti.chainsDesc_simplexChain_one,
        Fin.val_zero, pow_zero, Fin.val_one, pow_one]
      rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, TauCeti.TopCat.toSSetObj₀Equiv_δ_one,
        TauCeti.pathClassIntegral_mextDeriv (ψ.isSmoothForm.of_le (by simp))]; abel
  ext h
  obtain ⟨z, rfl⟩ := ((TauCeti.singularChains ℝ).obj (.of M)).moduleCat_homologyπ_surjective 1 h
  rw [LinearMap.zero_apply, homologyPeriodReal_homologyπ, hstokes, LinearMap.comp_apply,
    ((TauCeti.singularChains ℝ).obj (.of M)).moduleCat_d_iCycles_apply 1 0 z, map_zero]
/-- Singular `1`-homology class in `H₁(M; ℝ)` represented by a continuous loop `γ`. -/
def realLoopClass {x : M} (γ : Path x x) :
    ((TauCeti.singularChains ℝ).obj (.of M)).homology 1 :=
  (((TauCeti.singularChains ℝ).obj (.of M)).homologyπ 1).hom
    (((TauCeti.singularChains ℝ).obj (.of M)).moduleCatCyclesMk
      (TauCeti.pathChain ℝ (X := .of M) γ.toContinuousMap) 0 (by simp)
      (by rw [TauCeti.singularChains_d_pathChain]; simp))
@[simp] theorem homologyPeriodReal_realLoopClass (φ : TauCeti.RoughForm I M ℝ 1)
    {x : M} (γ : Path x x) :
    homologyPeriodReal φ (realLoopClass γ) = TauCeti.pathClassIntegral φ (.mk γ) := by
  rw [realLoopClass, homologyPeriodReal_homologyπ,
    ((TauCeti.singularChains ℝ).obj (.of M)).iCycles_moduleCatCyclesMk]
  change TauCeti.chainsDesc (k := ℝ)
    (fun s ↦ TauCeti.pathClassIntegral φ (.mk (TauCeti.TopCat.path₁ s)))
    (TauCeti.simplexChain (X := .of M) (TauCeti.TopCat.simplex₁ (X := .of M) γ.toContinuousMap)
      (1 : ℝ)) = _
  rw [TauCeti.chainsDesc_simplexChain_one]
  exact TauCeti.pathClassIntegral_mk_eq_of_apply_eq _ _ fun t ↦ by
    rw [TauCeti.TopCat.path₁_simplex₁_apply]; rfl
/-- **Naturality of real singular homology periods**: `∫_h i^* η = ∫_{i_* h} η`. -/
theorem homologyPeriodReal_singularHomologyMap {E_N H_N : Type*} {N : Type}
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N] [IsManifold I_N ∞ N]
    {i : N → M} (hi : ContMDiff I_N I 2 i)
    {η : TauCeti.RoughForm I M ℝ 1} (hη : TauCeti.IsSmoothForm I 1 η)
    (hclosed : TauCeti.mextDeriv η = 0)
    (h : ((TauCeti.singularChains ℝ).obj (.of N)).homology 1) :
    homologyPeriodReal (TauCeti.mpullback I_N I i η) h =
      homologyPeriodReal η (ContinuousMap.singularHomologyMap ℝ 1 ⟨i, hi.continuous⟩ h) := by
  obtain ⟨z, rfl⟩ := ((TauCeti.singularChains ℝ).obj (.of N)).moduleCat_homologyπ_surjective 1 h
  let f : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨i, hi.continuous⟩
  have hmap := HomologicalComplex.moduleCat_homologyMap_homologyπ
    ((TauCeti.singularChains ℝ).map f) 1 z
  have hicyc := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply
    ((TauCeti.singularChains ℝ).obj (.of N)) 1 ((TauCeti.singularChains ℝ).map f) z
  change ContinuousMap.singularHomologyMap ℝ 1 ⟨i, hi.continuous⟩
      ((((TauCeti.singularChains ℝ).obj (.of N)).homologyπ 1).hom z) =
    (((TauCeti.singularChains ℝ).obj (.of M)).homologyπ 1).hom
      (HomologicalComplex.cyclesMap ((TauCeti.singularChains ℝ).map f) 1 z) at hmap
  change (((TauCeti.singularChains ℝ).obj (.of M)).iCycles 1).hom
      (HomologicalComplex.cyclesMap ((TauCeti.singularChains ℝ).map f) 1 z) =
    (((TauCeti.singularChains ℝ).map f).f 1).hom
      ((((TauCeti.singularChains ℝ).obj (.of N)).iCycles 1).hom z) at hicyc
  rw [hmap, homologyPeriodReal_homologyπ, homologyPeriodReal_homologyπ, hicyc]
  refine LinearMap.congr_fun (f := TauCeti.chainsDesc (k := ℝ) fun s ↦
      TauCeti.pathClassIntegral (TauCeti.mpullback I_N I i η) (.mk (TauCeti.TopCat.path₁ s)))
    (g := (TauCeti.chainsDesc (k := ℝ) fun s ↦
      TauCeti.pathClassIntegral η (.mk (TauCeti.TopCat.path₁ s))) ∘ₗ
      (((TauCeti.singularChains ℝ).map f).f 1).hom)
    (TauCeti.singularChains_linearMap_ext fun s ↦ ?_) _
  rw [LinearMap.comp_apply, TauCeti.singularChains_map_f_simplexChain,
    TauCeti.chainsDesc_simplexChain_one, TauCeti.chainsDesc_simplexChain_one,
    TauCeti.pathClassIntegral_mpullback hi hη hclosed, ← Path.Homotopic.Quotient.mk_map]
  refine (TauCeti.pathClassIntegral_mk_eq_of_apply_eq _ _ fun t ↦ ?_).symm
  conv_lhs => rw [← TauCeti.TopCat.simplex₁_path₁ s]
  rw [TauCeti.TopCat.toSSet_map_app_simplex₁, TauCeti.TopCat.path₁_simplex₁_apply]; rfl
end HomologyPeriodReal

section NoisyHomologyTheorem
variable {E H : Type*} {N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I_N : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [CompactSpace N] [T2Space N] [BoundarylessManifold I_N N] [MeasurableSpace N] [BorelSpace N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E (fun x : N ↦ TangentSpace I_N x)]
  [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I_N x)] {m l : ℕ}
/-- Unique harmonic `1`-form `α_h ∈ ℋ¹(N)` associated to `h ∈ H₁(N; ℝ)` via
`⟨α_h, φ⟩_{L²} = ∫_h φ`. -/
def associatedHarmonicForm (o : TauCeti.Manifold.Orientation I_N N (Fin m)) (h1l : 1 + l = m)
    (h : ((TauCeti.singularChains ℝ).obj (.of N)).homology 1) : TauCeti.harmonicForms o h1l :=
  let _ : Module.Finite ℝ (TauCeti.harmonicForms o h1l) := TauCeti.finite_harmonicForms o h1l
  let b := Module.finBasis ℝ (TauCeti.harmonicForms o h1l)
  ∑ i, ((gramMatrix o h1l b)⁻¹.mulVec (fun j ↦ homologyPeriodReal (b j).1.1 h)) i • b i
theorem formL2Inner_associatedHarmonicForm_harmonic
    (o : TauCeti.Manifold.Orientation I_N N (Fin m)) (h1l : 1 + l = m)
    (h : ((TauCeti.singularChains ℝ).obj (.of N)).homology 1)
    (φ : TauCeti.harmonicForms o h1l) :
    formL2Inner I_N (associatedHarmonicForm o h1l h).1 φ.1 =
      homologyPeriodReal (φ.1.1 : TauCeti.RoughForm I_N N ℝ 1) h := by
  let _ : Module.Finite ℝ (TauCeti.harmonicForms o h1l) := TauCeti.finite_harmonicForms o h1l
  let b := Module.finBasis ℝ (TauCeti.harmonicForms o h1l)
  let L : TauCeti.harmonicForms o h1l →ₗ[ℝ] ℝ :=
    { toFun := fun ψ ↦ homologyPeriodReal (ψ.1.1 : TauCeti.RoughForm I_N N ℝ 1) h
      map_add' := fun ψ₁ ψ₂ ↦ by
        change homologyPeriodReal (ψ₁.1.1 + ψ₂.1.1) h = _
        rw [homologyPeriodReal_add (ψ₁.1.isSmoothForm.of_le (by simp))
          ((TauCeti.mem_closedForms I_N ψ₁.1).mp (TauCeti.harmonicForms_le_closedForms o h1l ψ₁.2))
          (ψ₂.1.isSmoothForm.of_le (by simp))
          ((TauCeti.mem_closedForms I_N ψ₂.1).mp (TauCeti.harmonicForms_le_closedForms o h1l ψ₂.2)),
          LinearMap.add_apply]
      map_smul' := fun c ψ ↦ by
        change homologyPeriodReal (c • ψ.1.1) h = c • _
        rw [homologyPeriodReal_smul, LinearMap.smul_apply] }
  let rhs := fun j ↦ L (b j)
  have hα : (associatedHarmonicForm o h1l h).1 =
      ∑ i, ((gramMatrix o h1l b)⁻¹.mulVec rhs) i • (b i).1 := by
    simp [associatedHarmonicForm, rhs, L, b]
  have hφ : φ.1 = ∑ j, b.equivFun φ j • (b j).1 := by
    have hsum := congrArg Subtype.val (b.sum_equivFun φ).symm; rwa [Submodule.coe_sum] at hsum
  have hsym : (gramMatrix o h1l b)ᵀ = gramMatrix o h1l b := by
    simpa using (gramMatrix_isHermitian o h1l b).eq
  have hper : L φ = dotProduct (b.equivFun φ) rhs := by
    conv_lhs => rw [← b.sum_equivFun φ]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, rhs]
  conv_lhs => rw [hα, hφ, ← dotProduct_gramMatrix_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, Matrix.mulVec_mulVec,
    gramMatrix_mul_inv, Matrix.one_mulVec, dotProduct_comm, ← hper]
  rfl
theorem associatedHarmonicForm_unique (o : TauCeti.Manifold.Orientation I_N N (Fin m))
    (h1l : 1 + l = m) (h : ((TauCeti.singularChains ℝ).obj (.of N)).homology 1)
    {α : TauCeti.harmonicForms o h1l} (hα : ∀ φ : TauCeti.harmonicForms o h1l,
      formL2Inner I_N α.1 φ.1 = homologyPeriodReal (φ.1.1 : TauCeti.RoughForm I_N N ℝ 1) h) :
    α = associatedHarmonicForm o h1l h := by
  by_contra hne
  let δ : TauCeti.harmonicForms o h1l := α - associatedHarmonicForm o h1l h
  have hcoe : δ.1 = α.1 - (associatedHarmonicForm o h1l h).1 := rfl
  refine (formL2NormSq_pos_of_ne_zero o h1l (sub_ne_zero.mpr hne)).ne' ?_
  rw [formL2NormSq_def, hcoe, formL2Inner_sub_left, ← hcoe, hα δ,
    formL2Inner_associatedHarmonicForm_harmonic o h1l h δ, sub_self]
/-- Existence and uniqueness of the harmonic `1`-form representing `∫_h` under `formL2Inner`. -/
theorem existsUnique_associatedHarmonicForm (o : TauCeti.Manifold.Orientation I_N N (Fin m))
    (h1l : 1 + l = m) (h : ((TauCeti.singularChains ℝ).obj (.of N)).homology 1) :
    ∃! α : TauCeti.harmonicForms o h1l, ∀ φ : TauCeti.harmonicForms o h1l,
      formL2Inner I_N α.1 φ.1 = homologyPeriodReal (φ.1.1 : TauCeti.RoughForm I_N N ℝ 1) h :=
  ⟨associatedHarmonicForm o h1l h, formL2Inner_associatedHarmonicForm_harmonic o h1l h,
    fun _ hα ↦ associatedHarmonicForm_unique o h1l h hα⟩
theorem formL2Inner_associatedHarmonicForm_eq_homologyPeriodReal
    (o : TauCeti.Manifold.Orientation I_N N (Fin m)) (h1l : 1 + l = m)
    (h : ((TauCeti.singularChains ℝ).obj (.of N)).homology 1)
    {β : TauCeti.SmoothForm I_N N ℝ 1} (hβ : β ∈ TauCeti.closedForms I_N N 1) :
    formL2Inner I_N (associatedHarmonicForm o h1l h).1 β =
      homologyPeriodReal (β.1 : TauCeti.RoughForm I_N N ℝ 1) h := by
  rcases Submodule.mem_sup.mp
    ((TauCeti.closedForms_eq_harmonicForms_sup_exactForms o h1l) ▸ hβ) with ⟨φ, hφ, η, hη, rfl⟩
  rw [formL2Inner_add_right, formL2Inner_eq_zero_of_mem_harmonicForms_of_mem_exactForms o h1l
    (associatedHarmonicForm o h1l h).2 hη, add_zero,
    formL2Inner_associatedHarmonicForm_harmonic o h1l h ⟨φ, hφ⟩, Submodule.coe_add,
    homologyPeriodReal_add (φ.isSmoothForm.of_le (by simp))
      ((TauCeti.mem_closedForms I_N φ).mp (TauCeti.harmonicForms_le_closedForms o h1l hφ))
      (η.isSmoothForm.of_le (by simp))
      ((TauCeti.mem_closedForms I_N η).mp (TauCeti.exactForms_le_closedForms I_N 1 hη)),
    LinearMap.add_apply, homologyPeriodReal_eq_zero_of_mem_exactForms hη, LinearMap.zero_apply,
    add_zero]
/-- **Orthogonality of noisy homology classes**: if `i_* h = 0` in `H₁(M; ℝ)`, then `α_h` is
`L²`-orthogonal to `β = (g ∘ i)^* dθ = i^* (g^* dθ)` for every smooth `g : M → Circle`. -/
theorem noisy_homology_class_orthogonal {E_M H_M : Type*} {M : Type}
    [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M] [TopologicalSpace H_M]
    {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M]
    [IsManifold I_M ∞ M] (o : TauCeti.Manifold.Orientation I_N N (Fin m)) (h1l : 1 + l = m)
    {i : N → M} (hi : ContMDiff I_N I_M ∞ i)
    (h : ((TauCeti.singularChains ℝ).obj (.of N)).homology 1)
    {g : M → Circle} (hg : ContMDiff I_M (𝓡 1) ∞ g)
    (hh : ContinuousMap.singularHomologyMap ℝ 1 ⟨i, hi.continuous⟩ h = 0) :
    formL2Inner I_N (associatedHarmonicForm o h1l h).1
      (pulledBackAngularForm (g ∘ i) (hg.comp hi)) = 0 := by
  rw [formL2Inner_associatedHarmonicForm_eq_homologyPeriodReal o h1l h
    (pulledBackAngularForm_mem_closedForms (g ∘ i) (hg.comp hi)),
    pulledBackAngularForm_comp i hi g hg, TauCeti.SmoothForm.coe_mpullback,
    homologyPeriodReal_singularHomologyMap (hi.of_le (by simp))
      ((pulledBackAngularForm g hg).isSmoothForm.of_le (by simp))
      ((TauCeti.mem_closedForms I_M _).mp (pulledBackAngularForm_mem_closedForms g hg)) h,
    hh, map_zero]
end NoisyHomologyTheorem

section CircleNonVacuity
attribute [local instance] finrank_real_complex_fact'
/-- Local Riemannian bundle instance on `Circle` for the non-vacuity witness. -/
local instance instRiemannianBundleCircleContinuousHodge :
    RiemannianBundle (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  TauCeti.instRiemannianBundleSphere (E := ℂ) (n := 1)
local instance instIsContMDiffRiemannianBundleCircleContinuousHodge :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)
local instance instIsContinuousRiemannianBundleCircleContinuousHodge :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  TauCeti.instIsContinuousRiemannianBundleSphere (E := ℂ) (n := 1)
/-- Fundamental singular `1`-homology class `[standardCircleLoop] ∈ H₁(Circle; ℝ)`. -/
def standardCircleHomologyClass :
    ((TauCeti.singularChains ℝ).obj (.of Circle)).homology 1 := realLoopClass standardCircleLoop
theorem homologyPeriodReal_unitAngularClosedForm_standardCircleHomologyClass :
    homologyPeriodReal (unitAngularClosedForm.1 : TauCeti.RoughForm (𝓡 1) Circle ℝ 1)
      standardCircleHomologyClass = 1 := by
  rw [standardCircleHomologyClass, homologyPeriodReal_realLoopClass,
    pathClassIntegral_unitAngularClosedForm_standardCircleLoop]
theorem standardCircleHomologyClass_ne_zero : standardCircleHomologyClass ≠ 0 := fun h0 ↦ by
  have h1 := homologyPeriodReal_unitAngularClosedForm_standardCircleHomologyClass
  rw [h0, map_zero] at h1; exact zero_ne_one h1
/-- Non-vacuity witness on `Circle`: `standardCircleHomologyClass ≠ 0` is killed by `Circle → ℂ`
(so orthogonal to every smooth `g : ℂ → Circle`), yet pairs nontrivially (`≠ 0`) with `id`. -/
theorem exists_circle_nonvacuity_witness :
    ∃ h : ((TauCeti.singularChains ℝ).obj (.of Circle)).homology 1,
      h ≠ 0 ∧ ContinuousMap.singularHomologyMap ℝ 1
        ⟨(fun z : Circle ↦ (z : ℂ)), continuous_subtype_val⟩ h = 0 ∧
      (∀ (g : ℂ → Circle) (hg : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ g),
        formL2Inner (𝓡 1)
          (associatedHarmonicForm TauCeti.circleOrientation (Nat.add_zero 1) h).1
          (pulledBackAngularForm (g ∘ fun z : Circle ↦ (z : ℂ))
            (hg.comp (contMDiff_coe_sphere (E := ℂ) (n := 1)))) = 0) ∧
      formL2Inner (𝓡 1)
        (associatedHarmonicForm TauCeti.circleOrientation (Nat.add_zero 1) h).1
        (pulledBackAngularForm (id : Circle → Circle) contMDiff_id) ≠ 0 := by
  have : Subsingleton (((TauCeti.singularChains ℝ).obj (.of ℂ)).homology 1) :=
    ModuleCat.subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℝ ℝ) (TopCat.of ℂ) 0
  refine ⟨standardCircleHomologyClass, standardCircleHomologyClass_ne_zero, Subsingleton.elim _ 0,
    fun g hg ↦ noisy_homology_class_orthogonal TauCeti.circleOrientation (Nat.add_zero 1)
      (contMDiff_coe_sphere (E := ℂ) (n := 1)) standardCircleHomologyClass hg
      (Subsingleton.elim _ 0), ?_⟩
  rw [formL2Inner_associatedHarmonicForm_eq_homologyPeriodReal TauCeti.circleOrientation
    (Nat.add_zero 1) standardCircleHomologyClass
    (pulledBackAngularForm_mem_closedForms id contMDiff_id),
    pulledBackAngularForm_id,
    homologyPeriodReal_unitAngularClosedForm_standardCircleHomologyClass]
  exact one_ne_zero
end CircleNonVacuity
end Papers.arxiv_2607_08230
