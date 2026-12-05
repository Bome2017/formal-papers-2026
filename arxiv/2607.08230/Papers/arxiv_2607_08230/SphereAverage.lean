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

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Sphere-Average Identity, Kernel Moments, and Radial Ball Integrals

Euclidean and tangent-space integration identities underlying the continuum kernel localization
analysis: canonical Euclidean Haar and unit sphere surface measures (`euclideanHaarMeasure`,
`unitSphereMeasure`, `tangentSphereMeasure`), the sphere-average identity for 1-covectors
(`sphereAverage_alternatingFormInner`, `sphereAverage_tangentSpace`), kernel profile moments
`m_0, m_2` and Vietoris--Rips closed-form formulas (`vrKernel`), and odd-cancellation / radial
power / quadratic Euclidean ball integrals. All results use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2607_08230

open MeasureTheory Set
open scoped Bundle RealInnerProductSpace

/-! ### Canonical Euclidean and Tangent-Space Sphere Surface Measures -/

section CanonicalMeasures

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Canonical Euclidean Haar measure on `V`, giving volume `1` to any orthonormal unit cube. -/
noncomputable def euclideanHaarMeasure : Measure V := (stdOrthonormalBasis ℝ V).toBasis.addHaar

/-- Definitional formula for `euclideanHaarMeasure`. -/
theorem euclideanHaarMeasure_def :
    euclideanHaarMeasure V = (stdOrthonormalBasis ℝ V).toBasis.addHaar := by rfl

/-- `euclideanHaarMeasure V` agrees with Mathlib's canonical `volume` on `V`. -/
theorem euclideanHaarMeasure_eq_volume : euclideanHaarMeasure V = (volume : Measure V) :=
  (stdOrthonormalBasis ℝ V).addHaar_eq_volume

/-- `euclideanHaarMeasure V` is independent of the choice of orthonormal basis. -/
theorem euclideanHaarMeasure_eq_addHaar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    euclideanHaarMeasure V = b.toBasis.addHaar := by
  rw [euclideanHaarMeasure_eq_volume, b.addHaar_eq_volume]

/-- `euclideanHaarMeasure V` is the pushforward of Euclidean volume under `b.repr.symm`. -/
theorem euclideanHaarMeasure_eq_map_repr_symm {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    euclideanHaarMeasure V = (volume : Measure (EuclideanSpace ℝ ι)).map b.repr.symm := by
  rw [euclideanHaarMeasure_eq_volume, b.measurePreserving_repr_symm.map_eq]

/-- `euclideanHaarMeasure V` is an additive Haar measure on `V`. -/
instance instIsAddHaarMeasureEuclideanHaarMeasure : (euclideanHaarMeasure V).IsAddHaarMeasure := by
  rw [euclideanHaarMeasure_def]; infer_instance

/-- Canonical unit sphere surface measure on `Metric.sphere (0 : V) 1`. -/
noncomputable def unitSphereMeasure : Measure (Metric.sphere (0 : V) 1) :=
  (euclideanHaarMeasure V).toSphere

/-- Definitional formula for `unitSphereMeasure`. -/
theorem unitSphereMeasure_def : unitSphereMeasure V = (euclideanHaarMeasure V).toSphere := by rfl

/-- `unitSphereMeasure V` agrees with `(volume : Measure V).toSphere`. -/
theorem unitSphereMeasure_eq_toSphere_volume :
    unitSphereMeasure V = (volume : Measure V).toSphere := by
  rw [unitSphereMeasure_def, euclideanHaarMeasure_eq_volume]

/-- `unitSphereMeasure V` is a finite measure. -/
instance instIsFiniteMeasureUnitSphereMeasure : IsFiniteMeasure (unitSphereMeasure V) := by
  rw [unitSphereMeasure_def]; infer_instance

section IsometryInvariance

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Every linear isometry equivalence pushes `euclideanHaarMeasure` forward. -/
theorem map_euclideanHaarMeasure (e : V ≃ₗᵢ[ℝ] W) :
    (euclideanHaarMeasure V).map e = euclideanHaarMeasure W := by
  rw [euclideanHaarMeasure_eq_volume, euclideanHaarMeasure_eq_volume, e.measurePreserving.map_eq]

/-- Every linear isometry equivalence pushes `unitSphereMeasure` forward. -/
theorem map_unitSphereMeasure (e : V ≃ₗᵢ[ℝ] W) :
    (unitSphereMeasure V).map (Subtype.map e fun x hx ↦ by simpa using hx) =
      unitSphereMeasure W := by
  rw [unitSphereMeasure_def, unitSphereMeasure_def, LinearIsometryEquiv.map_toSphere,
    map_euclideanHaarMeasure]

/-- Integration over the unit sphere is invariant under linear isometry equivalences. -/
theorem integral_unitSphereMeasure_comp_linearIsometryEquiv (e : V ≃ₗᵢ[ℝ] W)
    (f : Metric.sphere (0 : W) 1 → ℝ) :
    ∫ θ : Metric.sphere (0 : V) 1, f ⟨e θ.1, by simp⟩ ∂(unitSphereMeasure V) =
      ∫ θ : Metric.sphere (0 : W) 1, f θ ∂(unitSphereMeasure W) := by
  let e_sph : Metric.sphere (0 : V) 1 ≃ᵐ Metric.sphere (0 : W) 1 :=
    ⟨⟨fun θ ↦ ⟨e θ.1, mem_sphere_zero_iff_norm.mpr
        (e.norm_map θ.1 ▸ mem_sphere_zero_iff_norm.mp θ.2)⟩,
      fun θ ↦ ⟨e.symm θ.1, mem_sphere_zero_iff_norm.mpr
        (e.symm.norm_map θ.1 ▸ mem_sphere_zero_iff_norm.mp θ.2)⟩,
      fun θ ↦ Subtype.ext (e.symm_apply_apply θ.1), fun θ ↦ Subtype.ext (e.apply_symm_apply θ.1)⟩,
      (e.continuous.comp continuous_subtype_val).measurable.subtype_mk,
      (e.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk⟩
  have hmp : MeasurePreserving e_sph (unitSphereMeasure V) (unitSphereMeasure W) :=
    ⟨e_sph.measurable, map_unitSphereMeasure V e⟩
  exact hmp.integral_comp' f

end IsometryInvariance

/-- The total surface measure of the unit sphere in a positive-dimensional space `V` equals
`ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ V - 1))`. -/
theorem unitSphereMeasure_univ (hd : 1 ≤ Module.finrank ℝ V) :
    unitSphereMeasure V Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (Module.finrank ℝ V - 1)) := by
  rw [unitSphereMeasure_eq_toSphere_volume, TauCeti.toSphere_volume_apply_univ,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_sub hd, Nat.cast_one,
    sub_add_cancel]

/-- The real-valued total surface volume of the unit sphere in a positive-dimensional space `V`
equals `TauCeti.roundSphereVolume (Module.finrank ℝ V - 1)`. -/
theorem unitSphereMeasure_univ_toReal (hd : 1 ≤ Module.finrank ℝ V) :
    (unitSphereMeasure V).real Set.univ = TauCeti.roundSphereVolume (Module.finrank ℝ V - 1) := by
  rw [Measure.real, unitSphereMeasure_univ V hd,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos _).le]

end CanonicalMeasures

section TangentSphereMeasure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Canonical surface measure on the unit tangent sphere `Metric.sphere (0 : TangentSpace I x) 1`
at a point `x` of a Riemannian manifold. -/
noncomputable def tangentSphereMeasure (x : M) [MeasurableSpace (TangentSpace I x)]
    [BorelSpace (TangentSpace I x)] : Measure (Metric.sphere (0 : TangentSpace I x) 1) :=
  unitSphereMeasure (TangentSpace I x)

/-- Definitional formula for `tangentSphereMeasure`. -/
theorem tangentSphereMeasure_def (x : M) [MeasurableSpace (TangentSpace I x)]
    [BorelSpace (TangentSpace I x)] :
    tangentSphereMeasure I x = unitSphereMeasure (TangentSpace I x) := by rfl

/-- The unit tangent sphere at `x` has total surface volume
`TauCeti.roundSphereVolume (Module.finrank ℝ E - 1)`. -/
theorem tangentSphereMeasure_univ_toReal (hd : 1 ≤ Module.finrank ℝ E) (x : M)
    [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)] :
    (tangentSphereMeasure I x).real Set.univ =
      TauCeti.roundSphereVolume (Module.finrank ℝ E - 1) := by
  have hd' : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rwa [TauCeti.finrank_tangentSpace (I := I) x]
  rw [tangentSphereMeasure_def, unitSphereMeasure_univ_toReal (TangentSpace I x) hd',
    TauCeti.finrank_tangentSpace (I := I) x]

end TangentSphereMeasure

/-! ### Sphere-Average Identity -/

section SphereAverage

/-- Reflection across the `i`-th coordinate hyperplane in `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def coordReflect {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.mk
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ if k = i then -x.ofLp k else x.ofLp k)
      map_add' := fun x y ↦ by ext k; by_cases hk : k = i <;> simp [hk, add_comm]
      map_smul' := fun c x ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      invFun := fun x ↦ WithLp.toLp 2 (fun k ↦ if k = i then -x.ofLp k else x.ofLp k)
      left_inv := fun x ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun x ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    (fun x ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt
        (Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk]))

/-- Coordinate permutation linear isometry equivalence swapping `i` and `j`. -/
private noncomputable def coordSwap {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.mk
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ x.ofLp (Equiv.swap i j k))
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp
      invFun := fun x ↦ WithLp.toLp 2 (fun k ↦ x.ofLp (Equiv.swap i j k))
      left_inv := fun _ ↦ by ext k; simp
      right_inv := fun _ ↦ by ext k; simp }
    (fun x ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Equiv.sum_comp (Equiv.swap i j) fun k ↦ ‖x.ofLp k‖ ^ 2))

/-- Mixed quadratic coordinate monomials integrate to `0` over the Euclidean unit sphere. -/
theorem integral_sphere_coord_mul_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        θ.1.ofLp i * θ.1.ofLp j ∂(volume.toSphere) = 0 := by
  have hinv := integral_unitSphereMeasure_comp_linearIsometryEquiv (EuclideanSpace ℝ (Fin d))
    (coordReflect i) fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      θ.1.ofLp i * θ.1.ofLp j
  rw [unitSphereMeasure_eq_toSphere_volume] at hinv
  have hneg : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (coordReflect i θ.1).ofLp i * (coordReflect i θ.1).ofLp j) =
      fun θ ↦ -(θ.1.ofLp i * θ.1.ofLp j) := by
    funext θ
    change (if i = i then -θ.1.ofLp i else θ.1.ofLp i) *
      (if j = i then -θ.1.ofLp j else θ.1.ofLp j) = -(θ.1.ofLp i * θ.1.ofLp j)
    simp [hij.symm]
  rw [hneg, integral_neg] at hinv; linarith

/-- Each squared coordinate integrates to `TauCeti.roundSphereVolume (d - 1) / d` over the
unit sphere in `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_sphere_coord_sq {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1.ofLp i ^ 2 ∂(volume.toSphere) =
      TauCeti.roundSphereVolume (d - 1) / (d : ℝ) := by
  have heq (j : Fin d) :
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1.ofLp j ^ 2 ∂(volume.toSphere) =
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          θ.1.ofLp i ^ 2 ∂(volume.toSphere) := by
    have hinv := integral_unitSphereMeasure_comp_linearIsometryEquiv (EuclideanSpace ℝ (Fin d))
      (coordSwap i j) fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ θ.1.ofLp i ^ 2
    rw [unitSphereMeasure_eq_toSphere_volume] at hinv
    have hsw : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (coordSwap i j θ.1).ofLp i ^ 2) = fun θ ↦ θ.1.ofLp j ^ 2 := by
      funext θ; change θ.1.ofLp (Equiv.swap i j i) ^ 2 = θ.1.ofLp j ^ 2; simp
    rwa [hsw] at hinv
  have hint (j : Fin d) :
      Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ θ.1.ofLp j ^ 2)
        (volume.toSphere) :=
    (((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum :
      (d : ℝ) * (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          θ.1.ofLp i ^ 2 ∂(volume.toSphere)) = TauCeti.roundSphereVolume (d - 1) := by
    calc (d : ℝ) * (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            θ.1.ofLp i ^ 2 ∂(volume.toSphere))
        = ∑ j : Fin d, ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            θ.1.ofLp j ^ 2 ∂(volume.toSphere) := by simp_rw [heq]; simp
      _ = ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∑ j : Fin d, θ.1.ofLp j ^ 2) ∂(volume.toSphere) :=
          (integral_finsetSum Finset.univ fun j _ ↦ hint j).symm
      _ = ∫ _θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ) ∂(volume.toSphere) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
          dsimp only
          have hnorm : ‖θ.1‖ = 1 := by simp
          have hsq : ∑ j : Fin d, θ.1.ofLp j ^ 2 = ‖θ.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact Finset.sum_congr rfl fun j _ ↦ (Real.norm_eq_abs _ ▸ sq_abs _).symm
          rw [hsq, hnorm, one_pow]
      _ = TauCeti.roundSphereVolume (d - 1) := by
          have hd' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
            simpa [finrank_euclideanSpace_fin] using hd
          rw [integral_const, smul_eq_mul, mul_one, ← unitSphereMeasure_eq_toSphere_volume,
            unitSphereMeasure_univ_toReal (EuclideanSpace ℝ (Fin d)) hd',
            finrank_euclideanSpace_fin]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (by omega))).mpr (by linarith)

/-- Equivalence between order embeddings `Fin 1 ↪o ι` and `ι`. -/
private def finOneOrderEmbEquiv (ι : Type*) [LinearOrder ι] : (Fin 1 ↪o ι) ≃ ι where
  toFun e := e 0
  invFun i := OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b hab ↦ by omega
  left_inv e := by ext k; fin_cases k; rfl
  right_inv _ := rfl

/-- Linear map obtained by evaluating a continuous alternating `1`-form on singleton tuples. -/
private def oneFormToLinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) : V →L[ℝ] ℝ :=
  α.toContinuousLinearMap ![0] 0

private theorem oneFormToLinear_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) : oneFormToLinear α v = α ![v] := by
  simp only [oneFormToLinear, ContinuousAlternatingMap.toContinuousLinearMap_apply]
  congr 1; funext k; fin_cases k; rfl

section InnerProductSphereAverage

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For `1`-forms, `TauCeti.alternatingFormInner V 1 α β` expands as the orthonormal-basis sum
`∑ i, α ![b i] * β ![b i]`. -/
theorem alternatingFormInner_one_eq_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ V) (α β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 1 α β = ∑ i : ι, α ![b i] * β ![b i] := by
  rw [TauCeti.alternatingFormInner_eq_sum b α β]
  let e : Set.powersetCard ι 1 ≃ ι :=
    (Set.powersetCard.ofFinEmbEquiv (n := 1) (I := ι)).symm.trans (finOneOrderEmbEquiv ι)
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  have hfun : (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) = ![b (e s)] := by
    funext k; fin_cases k; rfl
  rw [hfun]

/-- For `1`-forms, `TauCeti.alternatingFormInner V 1 α β` equals the Riesz-dual inner product of
their associated continuous linear functionals. -/
theorem alternatingFormInner_one_eq_inner_toDual (α β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 1 α β =
      ⟪(InnerProductSpace.toDual ℝ V).symm (α.toContinuousLinearMap ![0] 0),
        (InnerProductSpace.toDual ℝ V).symm (β.toContinuousLinearMap ![0] 0)⟫ := by
  let b := stdOrthonormalBasis ℝ V
  rw [alternatingFormInner_one_eq_sum b α β, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm _ (b i), InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply, ← oneFormToLinear, ← oneFormToLinear,
    oneFormToLinear_apply, oneFormToLinear_apply]

variable [MeasurableSpace V] [BorelSpace V]

/-- Sphere-average identity for continuous linear functionals on a finite-dimensional real inner
product space `V` with `1 ≤ Module.finrank ℝ V`. -/
theorem sphereAverage_continuousLinearMap (hd : 1 ≤ Module.finrank ℝ V) (f g : V →L[ℝ] ℝ) :
    ∫ θ : Metric.sphere (0 : V) 1, f θ.1 * g θ.1 ∂(unitSphereMeasure V) =
      (TauCeti.roundSphereVolume (Module.finrank ℝ V - 1) / (Module.finrank ℝ V : ℝ)) *
        ⟪(InnerProductSpace.toDual ℝ V).symm f, (InnerProductSpace.toDual ℝ V).symm g⟫ := by
  let d := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  have hpull :
      ∫ θ : Metric.sphere (0 : V) 1, f θ.1 * g θ.1 ∂(unitSphereMeasure V) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          f (b.repr.symm u.1) * g (b.repr.symm u.1) ∂(volume.toSphere) := by
    rw [← unitSphereMeasure_eq_toSphere_volume]
    exact (integral_unitSphereMeasure_comp_linearIsometryEquiv
      (EuclideanSpace ℝ (Fin d)) b.repr.symm (fun θ ↦ f θ.1 * g θ.1)).symm
  rw [hpull]
  have hexpand (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      f (b.repr.symm u.1) * g (b.repr.symm u.1) =
        ∑ i : Fin d, ∑ j : Fin d, (f (b i) * g (b j)) * (u.1.ofLp i * u.1.ofLp j) := by
    have hrepr : b.repr.symm u.1 = ∑ i : Fin d, u.1.ofLp i • b i := by
      conv_lhs => rw [← b.sum_repr' (b.repr.symm u.1)]
      simp_rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
    rw [hrepr, map_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand]
  have hint_ij (i j : Fin d) :
      Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (f (b i) * g (b j)) * (u.1.ofLp i * u.1.ofLp j)) (volume.toSphere) :=
    (continuous_const.mul (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).mul
      ((EuclideanSpace.proj j).continuous.comp
        continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hinner (i : Fin d) :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∑ j : Fin d, (f (b i) * g (b j)) * (u.1.ofLp i * u.1.ofLp j)) ∂(volume.toSphere) =
        (TauCeti.roundSphereVolume (d - 1) / (d : ℝ)) * (f (b i) * g (b i)) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    have hterm (j : Fin d) :
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (f (b i) * g (b j)) * (u.1.ofLp i * u.1.ofLp j) ∂(volume.toSphere) =
          if i = j then (TauCeti.roundSphereVolume (d - 1) / (d : ℝ)) * (f (b i) * g (b i))
          else 0 := by
      rw [integral_const_mul]
      split_ifs with hij
      · subst hij; have hsq := integral_sphere_coord_sq hd i
        simp_rw [sq] at hsq; rw [hsq, mul_comm]
      · rw [integral_sphere_coord_mul_eq_zero hij, mul_zero]
    simp_rw [hterm]; simp
  simp_rw [hinner, ← Finset.mul_sum]; congr 1
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm _ (b i), InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]

/-- **Sphere-average identity** for continuous alternating `1`-forms on a finite-dimensional real
inner product space `V` with `1 ≤ Module.finrank ℝ V`. -/
theorem sphereAverage_alternatingFormInner (hd : 1 ≤ Module.finrank ℝ V)
    (α β : V [⋀^Fin 1]→L[ℝ] ℝ) :
    ∫ θ : Metric.sphere (0 : V) 1, α ![θ.1] * β ![θ.1] ∂(unitSphereMeasure V) =
      (TauCeti.roundSphereVolume (Module.finrank ℝ V - 1) / (Module.finrank ℝ V : ℝ)) *
        TauCeti.alternatingFormInner V 1 α β := by
  have hlin := sphereAverage_continuousLinearMap hd (oneFormToLinear α) (oneFormToLinear β)
  simp_rw [oneFormToLinear_apply] at hlin
  rw [hlin, alternatingFormInner_one_eq_inner_toDual]; rfl

end InnerProductSphereAverage

/-- **Sphere-average identity on a Riemannian tangent space**: integrating `α(θ) β(θ)` over the
unit tangent sphere `S_x M` recovers `(ω_{d-1} / d) ⟨α, β⟩_g`. -/
theorem sphereAverage_tangentSpace {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hd : 1 ≤ Module.finrank ℝ E) (x : M)
    [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)]
    (α β : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    ∫ θ : Metric.sphere (0 : TangentSpace I x) 1, α ![θ.1] * β ![θ.1] ∂(tangentSphereMeasure I x) =
      (TauCeti.roundSphereVolume (Module.finrank ℝ E - 1) / (Module.finrank ℝ E : ℝ)) *
        TauCeti.alternatingFormInner (TangentSpace I x) 1 α β := by
  have hd' : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rwa [TauCeti.finrank_tangentSpace (I := I) x]
  rw [tangentSphereMeasure_def, sphereAverage_alternatingFormInner hd' α β,
    TauCeti.finrank_tangentSpace (I := I) x]

end SphereAverage

/-! ### Kernel Moments and the Vietoris--Rips Kernel -/

section KernelMoments

variable {d : ℕ} {κ : ℝ → ℝ}

/-- Surface volume `ω_{d-1}` of the Euclidean unit sphere in dimension `d`. -/
noncomputable def sphereVol (d : ℕ) : ℝ := TauCeti.roundSphereVolume (d - 1)

/-- Definitional formula for `sphereVol`. -/
theorem sphereVol_def (d : ℕ) : sphereVol d = TauCeti.roundSphereVolume (d - 1) := by rfl

/-- The Euclidean unit sphere volume `sphereVol d` is strictly positive. -/
theorem sphereVol_pos (d : ℕ) : 0 < sphereVol d := TauCeti.roundSphereVolume_pos (d - 1)

/-- General `k`-th radial kernel moment `ω_{d-1} ∫_0^∞ κ(ρ) ρ^{d - 1 + k} dρ`. -/
noncomputable def kernelMoment (d k : ℕ) (κ : ℝ → ℝ) : ℝ :=
  sphereVol d * ∫ ρ in Set.Ioi (0 : ℝ), κ ρ * ρ ^ (d - 1 + k)

/-- Definitional formula for `kernelMoment`. -/
theorem kernelMoment_def (d k : ℕ) (κ : ℝ → ℝ) :
    kernelMoment d k κ = sphereVol d * ∫ ρ in Set.Ioi (0 : ℝ), κ ρ * ρ ^ (d - 1 + k) := by rfl

/-- Zeroth kernel moment `m_0 = ω_{d-1} ∫_0^∞ κ(ρ) ρ^{d - 1} dρ`. -/
noncomputable def kernelMomentZero (d : ℕ) (κ : ℝ → ℝ) : ℝ :=
  sphereVol d * ∫ ρ in Set.Ioi (0 : ℝ), κ ρ * ρ ^ (d - 1)

/-- Definitional formula for `kernelMomentZero`. -/
theorem kernelMomentZero_def (d : ℕ) (κ : ℝ → ℝ) :
    kernelMomentZero d κ = sphereVol d * ∫ ρ in Set.Ioi (0 : ℝ), κ ρ * ρ ^ (d - 1) := by rfl

/-- Second kernel moment `m_2 = ω_{d-1} ∫_0^∞ κ(ρ) ρ^{d + 1} dρ`. -/
noncomputable def kernelMomentTwo (d : ℕ) (κ : ℝ → ℝ) : ℝ :=
  sphereVol d * ∫ ρ in Set.Ioi (0 : ℝ), κ ρ * ρ ^ (d + 1)

/-- Definitional formula for `kernelMomentTwo`. -/
theorem kernelMomentTwo_def (d : ℕ) (κ : ℝ → ℝ) :
    kernelMomentTwo d κ = sphereVol d * ∫ ρ in Set.Ioi (0 : ℝ), κ ρ * ρ ^ (d + 1) := by rfl

/-- `kernelMomentZero d κ` coincides with `kernelMoment d 0 κ`. -/
theorem kernelMomentZero_eq_kernelMoment (d : ℕ) (κ : ℝ → ℝ) :
    kernelMomentZero d κ = kernelMoment d 0 κ := by simp [kernelMomentZero_def, kernelMoment_def]

/-- For `1 ≤ d`, `kernelMomentTwo d κ` coincides with `kernelMoment d 2 κ`. -/
theorem kernelMomentTwo_eq_kernelMoment (hd : 1 ≤ d) (κ : ℝ → ℝ) :
    kernelMomentTwo d κ = kernelMoment d 2 κ := by
  have hexp : d - 1 + 2 = d + 1 := by omega
  simp [kernelMomentTwo_def, kernelMoment_def, hexp]

/-- A measurable, non-negative, bounded kernel profile on `[0, ∞)` supported in `[0, 1)`. -/
def IsKernelProfile (κ : ℝ → ℝ) : Prop :=
  Measurable κ ∧ (∀ ρ, 0 ≤ ρ → 0 ≤ κ ρ) ∧ (∃ B, ∀ ρ, 0 ≤ ρ → κ ρ ≤ B) ∧
    (∀ ρ, 1 ≤ ρ → κ ρ = 0)

/-- Characterization of `IsKernelProfile`. -/
@[simp]
theorem isKernelProfile_iff (κ : ℝ → ℝ) :
    IsKernelProfile κ ↔
      Measurable κ ∧ (∀ ρ, 0 ≤ ρ → 0 ≤ κ ρ) ∧ (∃ B, ∀ ρ, 0 ≤ ρ → κ ρ ≤ B) ∧
        (∀ ρ, 1 ≤ ρ → κ ρ = 0) := by rfl

/-- A kernel profile is measurable. -/
theorem IsKernelProfile.measurable (hκ : IsKernelProfile κ) : Measurable κ :=
  ((isKernelProfile_iff κ).mp hκ).1

/-- A kernel profile is non-negative on `[0, ∞)`. -/
theorem IsKernelProfile.nonneg (hκ : IsKernelProfile κ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ κ ρ :=
  ((isKernelProfile_iff κ).mp hκ).2.1 ρ hρ

/-- A kernel profile is bounded above on `[0, ∞)`. -/
theorem IsKernelProfile.exists_bound (hκ : IsKernelProfile κ) : ∃ B, ∀ ρ, 0 ≤ ρ → κ ρ ≤ B :=
  ((isKernelProfile_iff κ).mp hκ).2.2.1

/-- A kernel profile vanishes on `[1, ∞)`. -/
theorem IsKernelProfile.eq_zero_of_one_le (hκ : IsKernelProfile κ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    κ ρ = 0 := ((isKernelProfile_iff κ).mp hκ).2.2.2 ρ hρ

/-- For a kernel profile `κ`, the radial integrand `ρ ↦ κ ρ * ρ ^ m` is integrable on `(0, 1)`. -/
theorem IsKernelProfile.integrableOn_Ioo_mul_pow (hκ : IsKernelProfile κ) (m : ℕ) :
    IntegrableOn (fun ρ : ℝ ↦ κ ρ * ρ ^ m) (Set.Ioo 0 1) volume := by
  rcases hκ.exists_bound with ⟨B, hB⟩
  refine Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne
    ((hκ.measurable.mul (measurable_id.pow_const m)).aestronglyMeasurable) (M := max B 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
  have hκ_nn : 0 ≤ κ ρ := hκ.nonneg hρ.1.le
  rw [Real.norm_of_nonneg (mul_nonneg hκ_nn (pow_nonneg hρ.1.le _))]
  calc κ ρ * ρ ^ m ≤ κ ρ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.1.le hρ.2.le) hκ_nn
    _ ≤ max B 0 := by rw [mul_one]; exact (hB ρ hρ.1.le).trans (le_max_left _ _)

/-- For a kernel profile `κ`, the radial integrand `ρ ↦ κ ρ * ρ ^ m` is integrable on `(0, ∞)`. -/
theorem IsKernelProfile.integrableOn_Ioi_mul_pow (hκ : IsKernelProfile κ) (m : ℕ) :
    IntegrableOn (fun ρ : ℝ ↦ κ ρ * ρ ^ m) (Set.Ioi 0) volume := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioo 0 1 ∪ Set.Ici 1 := fun ρ hρ ↦
    if h1 : ρ < 1 then Or.inl ⟨hρ, h1⟩ else Or.inr (le_of_not_gt h1)
  have htail : IntegrableOn (fun ρ : ℝ ↦ κ ρ * ρ ^ m) (Set.Ici 1) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ici (1 : ℝ))).congr_fun
      (fun ρ hρ ↦ by simp [hκ.eq_zero_of_one_le hρ]) measurableSet_Ici
  exact ((hκ.integrableOn_Ioo_mul_pow m).union htail).mono_set hsub

/-- The radial integral over `(0, ∞)` of a kernel profile reduces to `(0, 1)`. -/
theorem kernelMoment_eq_integral_Ioo {k : ℕ} (hκ : IsKernelProfile κ) :
    kernelMoment d k κ = sphereVol d * ∫ ρ in Set.Ioo (0 : ℝ) 1, κ ρ * ρ ^ (d - 1 + k) := by
  rw [kernelMoment_def]; congr 1
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
    (fun _ hx ↦ hx.1) (Filter.Eventually.of_forall fun ρ hρ ↦ ?_)
  simp [hκ.eq_zero_of_one_le (le_of_not_gt fun hlt ↦ hρ.2 ⟨hρ.1, hlt⟩)]

/-- For a kernel profile `κ`, `kernelMoment d k κ` equals the interval integral over `[0, 1]`. -/
theorem kernelMoment_eq_intervalIntegral {k : ℕ} (hκ : IsKernelProfile κ) :
    kernelMoment d k κ = sphereVol d * ∫ ρ in (0 : ℝ)..1, κ ρ * ρ ^ (d - 1 + k) := by
  rw [kernelMoment_eq_integral_Ioo hκ, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- Every radial moment of a kernel profile is non-negative. -/
theorem kernelMoment_nonneg {k : ℕ} (hκ : IsKernelProfile κ) : 0 ≤ kernelMoment d k κ := by
  rw [kernelMoment_eq_integral_Ioo hκ]
  exact mul_nonneg (sphereVol_pos d).le <| setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
    mul_nonneg (hκ.nonneg hρ.1.le) (pow_nonneg hρ.1.le _)

/-- The radial moments of a kernel profile are antitone in the exponent `k`. -/
theorem kernelMoment_le_of_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hκ : IsKernelProfile κ) :
    kernelMoment d k₂ κ ≤ kernelMoment d k₁ κ := by
  rw [kernelMoment_eq_integral_Ioo hκ, kernelMoment_eq_integral_Ioo hκ]
  refine mul_le_mul_of_nonneg_left ?_ (sphereVol_pos d).le
  exact setIntegral_mono_on (hκ.integrableOn_Ioo_mul_pow _) (hκ.integrableOn_Ioo_mul_pow _)
    measurableSet_Ioo fun ρ hρ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.1.le hρ.2.le (by omega))
        (hκ.nonneg hρ.1.le)

/-- For any kernel profile `κ` and `1 ≤ d`, `m_2 ≤ m_0`. -/
theorem kernelMomentTwo_le_kernelMomentZero (hd : 1 ≤ d) (hκ : IsKernelProfile κ) :
    kernelMomentTwo d κ ≤ kernelMomentZero d κ := by
  rw [kernelMomentTwo_eq_kernelMoment hd, kernelMomentZero_eq_kernelMoment]
  exact kernelMoment_le_of_le (Nat.zero_le 2) hκ

/-- Positivity of `m_2` implies positivity of `m_0` for any kernel profile `κ` and `1 ≤ d`. -/
theorem kernelMomentZero_pos_of_two_pos (hd : 1 ≤ d) (hκ : IsKernelProfile κ)
    (h2 : 0 < kernelMomentTwo d κ) : 0 < kernelMomentZero d κ :=
  h2.trans_le (kernelMomentTwo_le_kernelMomentZero hd hκ)

/-- Unweighted Vietoris--Rips indicator kernel `κ_VR(ρ) = 1_{ρ < 1}`. -/
noncomputable def vrKernel (ρ : ℝ) : ℝ := if ρ < 1 then 1 else 0

/-- Definitional formula for `vrKernel`. -/
theorem vrKernel_def : vrKernel = fun ρ ↦ if ρ < 1 then 1 else 0 := by rfl

/-- Evaluation formula for `vrKernel`. -/
@[simp]
theorem vrKernel_apply (ρ : ℝ) : vrKernel ρ = if ρ < 1 then 1 else 0 := by rfl

/-- `vrKernel` satisfies `IsKernelProfile`. -/
theorem isKernelProfile_vrKernel : IsKernelProfile vrKernel := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const, ?_, ⟨1, ?_⟩, ?_⟩
  · intro ρ _; rw [vrKernel_apply]; split_ifs <;> norm_num
  · intro ρ _; rw [vrKernel_apply]; split_ifs <;> norm_num
  · intro ρ hρ; rw [vrKernel_apply]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hρ)

/-- General `k`-th moment of the Vietoris--Rips kernel: `ω_{d-1} / (d + k)`. -/
theorem kernelMoment_vrKernel (hd : 1 ≤ d) (k : ℕ) :
    kernelMoment d k vrKernel = sphereVol d / ((d : ℝ) + (k : ℝ)) := by
  rw [kernelMoment_eq_integral_Ioo isKernelProfile_vrKernel]
  have hcongr : ∫ ρ in Set.Ioo (0 : ℝ) 1, vrKernel ρ * ρ ^ (d - 1 + k) =
      ∫ ρ in Set.Ioo (0 : ℝ) 1, ρ ^ (d - 1 + k) :=
    setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
      rw [vrKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hρ.2 h), one_mul]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  have hcast : ((d - 1 + k : ℕ) : ℝ) + 1 = (d : ℝ) + (k : ℝ) := by
    have hnat : d - 1 + k + 1 = d + k := by omega
    exact_mod_cast hnat
  rw [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hcast, mul_one_div]

/-- Zeroth moment of the Vietoris--Rips kernel: `m_0 = ω_{d-1} / d`. -/
theorem kernelMomentZero_vrKernel (hd : 1 ≤ d) :
    kernelMomentZero d vrKernel = sphereVol d / (d : ℝ) := by
  simpa [kernelMomentZero_eq_kernelMoment] using kernelMoment_vrKernel hd 0

/-- Second moment of the Vietoris--Rips kernel: `m_2 = ω_{d-1} / (d + 2)`. -/
theorem kernelMomentTwo_vrKernel (hd : 1 ≤ d) :
    kernelMomentTwo d vrKernel = sphereVol d / ((d : ℝ) + 2) := by
  simpa [kernelMomentTwo_eq_kernelMoment hd] using kernelMoment_vrKernel hd 2

/-- The second moment of the Vietoris--Rips kernel is strictly positive for `1 ≤ d`. -/
theorem kernelMomentTwo_vrKernel_pos (hd : 1 ≤ d) : 0 < kernelMomentTwo d vrKernel := by
  rw [kernelMomentTwo_vrKernel hd]; exact div_pos (sphereVol_pos d) (by positivity)

/-- Normalization constant identity for the Vietoris--Rips kernel:
`2 d m_0^2 / (m_2 h^2) = 2 ω_{d-1} (d + 2) / (d h^2)`. -/
theorem vrKernel_normalization_const (hd : 1 ≤ d) {h : ℝ} (hh : h ≠ 0) :
    2 * (d : ℝ) * (kernelMomentZero d vrKernel) ^ 2 / (kernelMomentTwo d vrKernel * h ^ 2) =
      2 * sphereVol d * ((d : ℝ) + 2) / ((d : ℝ) * h ^ 2) := by
  rw [kernelMomentZero_vrKernel hd, kernelMomentTwo_vrKernel hd]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
  have hω_ne : sphereVol d ≠ 0 := (sphereVol_pos d).ne'
  field_simp

end KernelMoments

/-! ### Euclidean Radial and Odd Ball Integral Lemmas -/

section RadialBallIntegrals

variable {d : ℕ} {h : ℝ} {κ : ℝ → ℝ}

/-- Radial kernel multiplied by an odd function integrates to `0` over the ball `B_h(0)`. -/
theorem setIntegral_ball_radial_odd_eq_zero (h : ℝ) (κ : ℝ → ℝ)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : ∀ ξ, P (-ξ) = -P ξ) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h, (h ^ d)⁻¹ * κ (‖ξ‖ / h) * P ξ = 0 := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (h ^ d)⁻¹ * κ (‖ξ‖ / h) * P ξ
  change ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h, f ξ = 0
  have hball : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ -ξ) ⁻¹' Metric.ball 0 h = Metric.ball 0 h := by
    ext ξ; simp [Metric.mem_ball]
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)))
      (volume.restrict (Metric.ball 0 h)) (volume.restrict (Metric.ball 0 h)) := by
    refine ⟨(MeasurableEquiv.neg _).measurable, ?_⟩
    have hmap := (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).map_eq
    have hcomm := (Measure.restrict_map measurable_neg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h) Metric.isOpen_ball.measurableSet).symm
    rw [hmap, hball] at hcomm; exact hcomm
  have hcomp := hmp.integral_comp' f
  have hneg : (fun ξ ↦ f (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)) ξ)) = fun ξ ↦ -f ξ := by
    funext ξ; simp [f, hP ξ]
  rw [hneg, integral_neg] at hcomp; linarith

private theorem integrableOn_Ioo_radial_pow (hh : 0 < h) (hκ : IsKernelProfile κ) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (d - 1) * ((h ^ d)⁻¹ * κ (s / h) * s ^ k))
      (Set.Ioo 0 h) volume := by
  rcases hκ.exists_bound with ⟨B, hB⟩
  refine Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne
    ((measurable_id.pow_const (d - 1)).mul ((measurable_const.mul
      (hκ.measurable.comp (measurable_id.div_const h))).mul
      (measurable_id.pow_const k))).aestronglyMeasurable
    (M := h ^ (d - 1) * ((h ^ d)⁻¹ * max B 0 * h ^ k)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_nn : 0 ≤ s := hs.1.le
  have hκ_nn : 0 ≤ κ (s / h) := hκ.nonneg (div_nonneg hs_nn hh.le)
  have hinv_nn : 0 ≤ (h ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hh.le _)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs_nn _)
    (mul_nonneg (mul_nonneg hinv_nn hκ_nn) (pow_nonneg hs_nn _)))]
  have hκ_le : κ (s / h) ≤ max B 0 :=
    (hB (s / h) (div_nonneg hs_nn hh.le)).trans (le_max_left _ _)
  gcongr; exacts [hs.2.le, hs.2.le]

private theorem setIntegral_Ioo_radial_pow (hd : 1 ≤ d) (hh : 0 < h) (κ : ℝ → ℝ) (k : ℕ) :
    ∫ s in Set.Ioo (0 : ℝ) h, s ^ (d - 1) * ((h ^ d)⁻¹ * κ (s / h) * s ^ k) =
      h ^ k * ∫ ρ in Set.Ioo (0 : ℝ) 1, κ ρ * ρ ^ (d - 1 + k) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hh_ne : h ≠ 0 := hh.ne'
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun s : ℝ ↦ s ^ (d - 1) * ((h ^ d)⁻¹ * κ (s / h) * s ^ k))
    (a := (0 : ℝ)) (b := 1) hh_ne
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hpow_eq (ρ : ℝ) : (h * ρ) ^ (d - 1) * ((h ^ d)⁻¹ * κ (h * ρ / h) * (h * ρ) ^ k) =
      (h ^ k * h⁻¹) * (κ ρ * ρ ^ (d - 1 + k)) := by
    have hhd : h ^ d = h ^ (d - 1) * h := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [mul_div_cancel_left₀ ρ hh_ne, mul_pow, mul_pow, hhd, mul_inv, pow_add]
    have hpow_ne : h ^ (d - 1) ≠ 0 := pow_ne_zero _ hh_ne
    field_simp
  simp_rw [hpow_eq, intervalIntegral.integral_const_mul] at hsub
  calc ∫ s in (0 : ℝ)..h, s ^ (d - 1) * ((h ^ d)⁻¹ * κ (s / h) * s ^ k)
      = h * (h⁻¹ * ∫ s in (0 : ℝ)..h, s ^ (d - 1) * ((h ^ d)⁻¹ * κ (s / h) * s ^ k)) := by
          rw [mul_inv_cancel_left₀ hh_ne]
    _ = h * (h ^ k * h⁻¹ * ∫ ρ in (0 : ℝ)..1, κ ρ * ρ ^ (d - 1 + k)) := by rw [← hsub]
    _ = h ^ k * ∫ ρ in (0 : ℝ)..1, κ ρ * ρ ^ (d - 1 + k) := by field_simp

/-- The radial kernel integrand `(h ^ d)⁻¹ * κ (‖ξ‖ / h) * ‖ξ‖ ^ k` is integrable on `B_h(0)`. -/
theorem integrableOn_ball_radial_pow (hd : 1 ≤ d) (hh : 0 < h) (hκ : IsKernelProfile κ) (k : ℕ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (h ^ d)⁻¹ * κ (‖ξ‖ / h) * ‖ξ‖ ^ k)
      (Metric.ball 0 h) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (E := EuclideanSpace ℝ (Fin d))
    (μ := volume) (f := fun r : ℝ ↦ (h ^ d)⁻¹ * κ (r / h) * r ^ k) (c := 0) (r := h)
  simp only [sub_zero, finrank_euclideanSpace_fin, smul_eq_mul] at hiff
  exact hiff.mpr (integrableOn_Ioo_radial_pow hh hκ k)

private theorem setIntegral_ball_radial_homogeneous (hd : 1 ≤ d) (hh : 0 < h) {k : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ (s : ℝ), 0 ≤ s → ∀ ξ, g (s • ξ) = s ^ k * g ξ)
    (hint : IntegrableOn (fun ξ ↦ (h ^ d)⁻¹ * κ (‖ξ‖ / h) * g ξ) (Metric.ball 0 h) volume) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h, (h ^ d)⁻¹ * κ (‖ξ‖ / h) * g ξ =
      h ^ k * (∫ ρ in Set.Ioo (0 : ℝ) 1, κ ρ * ρ ^ (d - 1 + k)) *
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g θ.1 ∂(volume.toSphere) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin]
  have hinner :
      ∫ s in Set.Ioo (0 : ℝ) h, s ^ (d - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (h ^ d)⁻¹ * κ (‖s • θ.1‖ / h) * g (s • θ.1) ∂(volume.toSphere) =
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g θ.1 ∂(volume.toSphere)) *
          ∫ s in Set.Ioo (0 : ℝ) h, s ^ (d - 1) * ((h ^ d)⁻¹ * κ (s / h) * s ^ k) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hcongr : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (h ^ d)⁻¹ * κ (‖s • θ.1‖ / h) * g (s • θ.1)) =
        fun θ ↦ ((h ^ d)⁻¹ * κ (s / h) * s ^ k) * g θ.1 := by
      funext θ; have hθ : ‖θ.1‖ = 1 := by simp
      rw [norm_smul, Real.norm_of_nonneg hs.1.le, hθ, mul_one, hg s hs.1.le]; ring
    rw [hcongr, integral_const_mul, smul_eq_mul]; ring
  rw [hinner, setIntegral_Ioo_radial_pow hd hh κ k]; ring

/-- **Radial power ball integral**: for any kernel profile `κ`, `1 ≤ d`, `0 < h`, and `k : ℕ`,
`∫ ξ in B_h(0), h^{-d} κ(‖ξ‖ / h) ‖ξ‖^k dξ = h^k * kernelMoment d k κ`. -/
theorem setIntegral_ball_radial_pow (hd : 1 ≤ d) (hh : 0 < h) (hκ : IsKernelProfile κ) (k : ℕ) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h, (h ^ d)⁻¹ * κ (‖ξ‖ / h) * ‖ξ‖ ^ k =
      h ^ k * kernelMoment d k κ := by
  have hg : ∀ (s : ℝ), 0 ≤ s → ∀ ξ : EuclideanSpace ℝ (Fin d), ‖s • ξ‖ ^ k = s ^ k * ‖ξ‖ ^ k :=
    fun s hs ξ ↦ by rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
  rw [setIntegral_ball_radial_homogeneous hd hh hg (integrableOn_ball_radial_pow hd hh hκ k)]
  have hd' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have h1 : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ‖θ.1‖ ^ k) = fun _ ↦ 1 := by
    funext θ; have hθ : ‖θ.1‖ = 1 := by simp
    rw [hθ, one_pow]
  rw [h1, integral_const, smul_eq_mul, mul_one, ← unitSphereMeasure_eq_toSphere_volume,
    unitSphereMeasure_univ_toReal (EuclideanSpace ℝ (Fin d)) hd', finrank_euclideanSpace_fin,
    ← sphereVol_def, kernelMoment_eq_integral_Ioo hκ]; ring

/-- Zeroth radial ball integral: `∫ ξ in B_h(0), h^{-d} κ(‖ξ‖ / h) dξ = m_0`. -/
theorem setIntegral_ball_radial_zero (hd : 1 ≤ d) (hh : 0 < h) (hκ : IsKernelProfile κ) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h, (h ^ d)⁻¹ * κ (‖ξ‖ / h) =
      kernelMomentZero d κ := by
  simpa [kernelMomentZero_eq_kernelMoment] using setIntegral_ball_radial_pow hd hh hκ 0

/-- The quadratic 1-form kernel integrand `(h ^ d)⁻¹ * κ (‖ξ‖ / h) * (α ![ξ] * β ![ξ])` is
integrable on `B_h(0)`. -/
theorem integrableOn_ball_radial_quad (hd : 1 ≤ d) (hh : 0 < h) (hκ : IsKernelProfile κ)
    (α β : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (h ^ d)⁻¹ * κ (‖ξ‖ / h) * (α ![ξ] * β ![ξ])) (Metric.ball 0 h) volume := by
  refine ((integrableOn_ball_radial_pow hd hh hκ 2).const_mul (‖α‖ * ‖β‖)).mono' ?_ ?_
  · have hcont (γ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) :
        Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ γ ![ξ]) := by
      have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ γ ![ξ]) = oneFormToLinear γ := by
        funext ξ; exact (oneFormToLinear_apply γ ξ).symm
      rw [heq]; exact (oneFormToLinear γ).continuous
    exact ((measurable_const.mul (hκ.measurable.comp (continuous_norm.measurable.div_const h))).mul
      ((hcont α).measurable.mul (hcont β).measurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with ξ _
    have hκ_nn : 0 ≤ κ (‖ξ‖ / h) := hκ.nonneg (div_nonneg (norm_nonneg ξ) hh.le)
    have hinv_nn : 0 ≤ (h ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hh.le _)
    have hα_le : ‖α ![ξ]‖ ≤ ‖α‖ * ‖ξ‖ := by simpa using α.le_opNorm ![ξ]
    have hβ_le : ‖β ![ξ]‖ ≤ ‖β‖ * ‖ξ‖ := by simpa using β.le_opNorm ![ξ]
    calc ‖(h ^ d)⁻¹ * κ (‖ξ‖ / h) * (α ![ξ] * β ![ξ])‖
        = ((h ^ d)⁻¹ * κ (‖ξ‖ / h)) * (‖α ![ξ]‖ * ‖β ![ξ]‖) := by
            rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hinv_nn,
              Real.norm_of_nonneg hκ_nn]
      _ ≤ ((h ^ d)⁻¹ * κ (‖ξ‖ / h)) * ((‖α‖ * ‖ξ‖) * (‖β‖ * ‖ξ‖)) := by gcongr
      _ = (‖α‖ * ‖β‖) * ((h ^ d)⁻¹ * κ (‖ξ‖ / h) * ‖ξ‖ ^ 2) := by ring

/-- **Quadratic radial ball integral**: for any kernel profile `κ`, `1 ≤ d`, `0 < h`, and
`1`-covectors `α, β` on `EuclideanSpace ℝ (Fin d)`,
`∫ ξ in B_h(0), h^{-d} κ(‖ξ‖ / h) α(ξ) β(ξ) dξ = h^2 (m_2 / d) ⟨α, β⟩`. -/
theorem setIntegral_ball_radial_quad (hd : 1 ≤ d) (hh : 0 < h) (hκ : IsKernelProfile κ)
    (α β : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) h,
        (h ^ d)⁻¹ * κ (‖ξ‖ / h) * (α ![ξ] * β ![ξ]) =
      h ^ 2 * (kernelMomentTwo d κ / (d : ℝ)) *
        TauCeti.alternatingFormInner (EuclideanSpace ℝ (Fin d)) 1 α β := by
  have hg : ∀ (s : ℝ), 0 ≤ s → ∀ ξ : EuclideanSpace ℝ (Fin d),
      α ![s • ξ] * β ![s • ξ] = s ^ 2 * (α ![ξ] * β ![ξ]) := fun s _ ξ ↦ by
    rw [← oneFormToLinear_apply, ← oneFormToLinear_apply, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, oneFormToLinear_apply, oneFormToLinear_apply]; ring
  rw [setIntegral_ball_radial_homogeneous hd hh hg (integrableOn_ball_radial_quad hd hh hκ α β)]
  have hd' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  rw [← unitSphereMeasure_eq_toSphere_volume, sphereAverage_alternatingFormInner hd' α β,
    finrank_euclideanSpace_fin, ← sphereVol_def, kernelMomentTwo_eq_kernelMoment hd,
    kernelMoment_eq_integral_Ioo hκ]; ring

end RadialBallIntegrals

end Papers.arxiv_2607_08230
