module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ng Ze-An (Ze-An Ng), "A universal support theorem for 1-Wasserstein optimal transport",
arXiv:2606.15249 (2026-06-16), https://arxiv.org/abs/2606.15249. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import PaperLib.MeasureTheory.Geometric.CylinderProduct
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Support

/-!
# Sharpness of the `n + 1` Hausdorff Dimension Bound for 1-Wasserstein Optimal Plans

For every `n ≥ 1` (written `n = m + 1` with `m : ℕ`), the restricted Lebesgue probability measures
`sharpSourceMeasure m := volume.restrict [0, 1]^{m+1}` and
`sharpTargetMeasure m := volume.restrict ([0, 1]^m × [-1, 0])` on `EuclideanSpace ℝ (Fin (m + 1))`
are absolutely continuous with respect to Lebesgue measure and have finite first moment.
Disintegrating both measures along the projection onto the first `m` coordinates yields
1-dimensional Hausdorff fiber measures `sharpSourceFiber m x` and `sharpTargetFiber m x`, and
their fiberwise independent product `sharpOptimalPlan m` is an optimal 1-Wasserstein coupling
certified by the 1-Lipschitz Kantorovich potential `sharpPotential m x := x (Fin.last m)`. Its
topological support is explicitly bi-Lipschitz equivalent to the `(m + 2)`-dimensional unit cube
and therefore has Hausdorff dimension `m + 2` (= `n + 1`), showing that the `n + 1` upper bound
cannot be improved in general, even for compactly supported measures with bounded Lebesgue
densities.

## Main declarations

* `MeasureTheory.unitCube`, `MeasureTheory.openUnitCube`, `MeasureTheory.shiftedUnitCube`:
  the closed unit cube `[0, 1]^n`, open unit cube `(0, 1)^n`, and shifted cube `[0, 1]^m × [-1, 0]`.
* `MeasureTheory.sharpSourceMeasure`, `MeasureTheory.sharpTargetMeasure`:
  the Lebesgue probability measures restricted to `[0, 1]^{m+1}` and `[0, 1]^m × [-1, 0]`, with
  `MeasureTheory.hasFiniteMoment_sharpSourceMeasure`,
  `MeasureTheory.hasFiniteMoment_sharpTargetMeasure`,
  `MeasureTheory.sharpSourceWasserstein`, and `MeasureTheory.sharpTargetWasserstein`.
* `MeasureTheory.sharpSourceFiber`, `MeasureTheory.sharpTargetFiber`:
  the 1-dimensional fiber measures on `{x} × [0, 1]` and `{x} × [-1, 0]`, proved equal both to
  pushforwards along `t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t)` and to restrictions of `μH[1]` and
  `μHE[1]`, together with the Fubini disintegration identities
  `MeasureTheory.sharpSourceMeasure_apply_eq_lintegral` and
  `MeasureTheory.sharpTargetMeasure_apply_eq_lintegral`.
* `MeasureTheory.sharpOptimalPlan`, `MeasureTheory.sharpOptimalPlan_apply_eq_lintegral`,
  `MeasureTheory.isCoupling_sharpOptimalPlan`:
  the fiberwise independent product coupling and its disintegration identity.
* `MeasureTheory.sharpPotential`, `MeasureTheory.lipschitzWith_one_sharpPotential`,
  `MeasureTheory.isDualCertificate_sharpOptimalPlan`,
  `MeasureTheory.isOptimalCoupling_sharpOptimalPlan`,
  `MeasureTheory.wassersteinEDist_sharpSource_sharpTarget`:
  the 1-Lipschitz Kantorovich potential `x ↦ x (Fin.last m)` certifying optimality of
  `sharpOptimalPlan m` and exact 1-Wasserstein distance `1`.
* `MeasureTheory.support_sharpOptimalPlan`, `MeasureTheory.sharpSupportToCube`,
  `MeasureTheory.cubeToSharpSupport`, `MeasureTheory.sharpSupportEquivUnitCube`,
  `MeasureTheory.biLipschitzOnWith_sharpSupportToCube`,
  `MeasureTheory.biLipschitzWith_sharpSupportEquivUnitCube`,
  `MeasureTheory.dimH_support_sharpOptimalPlan`,
  `MeasureTheory.dimH_support_sharpOptimalPlan_pred`,
  `MeasureTheory.exists_isOptimalCoupling_dimH_support_eq`:
  exact description of the support, its explicit bi-Lipschitz equivalence with `unitCube (m + 2)`,
  and the resulting Hausdorff dimension `m + 2` (`n + 1` for `n ≥ 1`).

## Source correspondence

Formalizes Section 4 ("Sharpness of Theorem 1", lines 253–276) of
`main.tex`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_15249

/-! ### Unit Cubes and Shifted Unit Cubes -/

section Cubes

/-- The closed unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

@[simp]
theorem mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The open unit cube `(0, 1)^n` in `EuclideanSpace ℝ (Fin n)`. -/
def openUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional unfolding of `openUnitCube`. -/
theorem openUnitCube_def (n : ℕ) :
    openUnitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} :=
  rfl

@[simp]
theorem mem_openUnitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openUnitCube n ↔ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- The shifted unit cube `[0, 1]^m × [-1, 0]` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
def shiftedUnitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | (∀ i : Fin m, x i.castSucc ∈ Set.Icc (0 : ℝ) 1) ∧
    x (Fin.last m) ∈ Set.Icc (-1 : ℝ) 0}

/-- Definitional unfolding of `shiftedUnitCube`. -/
theorem shiftedUnitCube_def (m : ℕ) :
    shiftedUnitCube m = {x : EuclideanSpace ℝ (Fin (m + 1)) |
      (∀ i : Fin m, x i.castSucc ∈ Set.Icc (0 : ℝ) 1) ∧
        x (Fin.last m) ∈ Set.Icc (-1 : ℝ) 0} :=
  rfl

@[simp]
theorem mem_shiftedUnitCube_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ shiftedUnitCube m ↔
      (∀ i : Fin m, x i.castSucc ∈ Set.Icc (0 : ℝ) 1) ∧
        x (Fin.last m) ∈ Set.Icc (-1 : ℝ) 0 :=
  Iff.rfl

/-- The open unit cube `(0, 1)^n` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_openUnitCube (n : ℕ) : IsOpen (openUnitCube n) := by
  have h : openUnitCube n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- The open unit cube is contained in the closed unit cube. -/
theorem openUnitCube_subset_unitCube (n : ℕ) : openUnitCube n ⊆ unitCube n :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

/-- The closure of the open unit cube `(0, 1)^n` is the closed unit cube `[0, 1]^n`. -/
theorem closure_openUnitCube (n : ℕ) : closure (openUnitCube n) = unitCube n := by
  let e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toHomeomorph
  have he_open : e '' Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) = openUnitCube n := by
    ext x
    exact ⟨fun ⟨f, hf, hfx⟩ ↦ by subst hfx; simpa [e] using hf,
      fun hx ↦ ⟨x.ofLp, by simpa using hx, by simp [e]⟩⟩
  have he_closed : e '' Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) = unitCube n := by
    ext x
    exact ⟨fun ⟨f, hf, hfx⟩ ↦ by subst hfx; simpa [e, Pi.le_def, forall_and] using hf,
      fun hx ↦ ⟨x.ofLp, by simpa [Pi.le_def, forall_and] using hx, by simp [e]⟩⟩
  rw [← he_open, ← e.image_closure, closure_pi_set]
  simp only [closure_Ioo (zero_ne_one' ℝ)]
  exact he_closed

/-- The closed unit cube `[0, 1]^n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_unitCube (n : ℕ) : IsClosed (unitCube n) := by
  rw [← closure_openUnitCube n]
  exact isClosed_closure

/-- The closed unit cube `[0, 1]^n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  let e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toHomeomorph
  have he : e '' Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) = unitCube n := by
    ext x
    exact ⟨fun ⟨f, hf, hfx⟩ ↦ by subst hfx; simpa [e, Pi.le_def, forall_and] using hf,
      fun hx ↦ ⟨x.ofLp, by simpa [Pi.le_def, forall_and] using hx, by simp [e]⟩⟩
  rw [← he]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

/-- The closed unit cube `[0, 1]^n` is measurable. -/
theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  (isClosed_unitCube n).measurableSet

/-- The open unit cube `(0, 1)^n` is measurable. -/
theorem measurableSet_openUnitCube (n : ℕ) : MeasurableSet (openUnitCube n) :=
  (isOpen_openUnitCube n).measurableSet

/-- The shifted unit cube `[0, 1]^m × [-1, 0]` is compact in `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem isCompact_shiftedUnitCube (m : ℕ) : IsCompact (shiftedUnitCube m) := by
  let e : (Fin (m + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.toHomeomorph
  let s : Fin (m + 1) → Set ℝ :=
    Fin.lastCases (Set.Icc (-1 : ℝ) 0) (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have he : e '' Set.univ.pi s = shiftedUnitCube m := by
    ext x
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · simpa [e, s, PiLp.coe_symm_continuousLinearEquiv] using hf i.castSucc trivial
      · simpa [e, s, PiLp.coe_symm_continuousLinearEquiv] using hf (Fin.last m) trivial
    · rintro ⟨hinit, hlast⟩
      refine ⟨x.ofLp, fun i _ ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simpa [s] using hlast
        · simpa [s] using hinit i
      · simp [e]
  rw [← he]
  refine (isCompact_univ_pi fun i ↦ ?_).image e.continuous
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · simpa [s] using isCompact_Icc
  · simpa [s] using isCompact_Icc

/-- The shifted unit cube `[0, 1]^m × [-1, 0]` is closed. -/
theorem isClosed_shiftedUnitCube (m : ℕ) : IsClosed (shiftedUnitCube m) :=
  (isCompact_shiftedUnitCube m).isClosed

/-- The shifted unit cube `[0, 1]^m × [-1, 0]` is measurable. -/
theorem measurableSet_shiftedUnitCube (m : ℕ) : MeasurableSet (shiftedUnitCube m) :=
  (isClosed_shiftedUnitCube m).measurableSet

/-- The Lebesgue volume of the closed unit cube `[0, 1]^n` is `1`. -/
theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' unitCube n =
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext f
    simp [Pi.le_def, forall_and]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (measurableSet_unitCube n).nullMeasurableSet, hpre, volume_pi_pi]
  simp

/-- The Lebesgue volume of the open unit cube `(0, 1)^n` is `1`. -/
theorem volume_openUnitCube (n : ℕ) : volume (openUnitCube n) = 1 := by
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' openUnitCube n =
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := by
    ext f
    simp
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (measurableSet_openUnitCube n).nullMeasurableSet, hpre, volume_pi_pi]
  simp

/-- The Lebesgue volume of the shifted unit cube `[0, 1]^m × [-1, 0]` is `1`. -/
theorem volume_shiftedUnitCube (m : ℕ) : volume (shiftedUnitCube m) = 1 := by
  let s : Fin (m + 1) → Set ℝ :=
    Fin.lastCases (Set.Icc (-1 : ℝ) 0) (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hpre : (@WithLp.toLp 2 (Fin (m + 1) → ℝ)) ⁻¹' shiftedUnitCube m = Set.univ.pi s := by
    ext f
    simp only [mem_preimage, mem_shiftedUnitCube_iff, mem_univ_pi]
    constructor
    · rintro ⟨hinit, hlast⟩ i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simpa [s] using hlast
      · simpa [s] using hinit i
    · intro hf
      exact ⟨fun i ↦ by simpa [s] using hf i.castSucc, by simpa [s] using hf (Fin.last m)⟩
  rw [← (PiLp.volume_preserving_toLp (Fin (m + 1))).measure_preimage
      (measurableSet_shiftedUnitCube m).nullMeasurableSet, hpre, volume_pi_pi]
  rw [Fin.prod_univ_castSucc]
  simp [s]

private lemma openUnitCube_ae_eq_unitCube (n : ℕ) :
    (openUnitCube n : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] unitCube n := by
  have hdiff : volume (unitCube n \ openUnitCube n) = 0 := by
    rw [measure_sdiff (openUnitCube_subset_unitCube n)
        (measurableSet_openUnitCube n).nullMeasurableSet
        (by rw [volume_openUnitCube]; exact ENNReal.one_ne_top),
      volume_unitCube, volume_openUnitCube, tsub_self]
  exact Filter.eventuallyEqSet_iff.2 <|
    Filter.eventually_of_mem (compl_mem_ae_iff.2 hdiff) fun x hx ↦
      ⟨fun hxo ↦ openUnitCube_subset_unitCube n hxo, fun hxc ↦ by
        by_contra hxo
        exact hx ⟨hxc, hxo⟩⟩

end Cubes

/-! ### Snoc Measurable Equivalence and Isometries -/

section SnocHelpers

private lemma measurePreserving_snocPair (m : ℕ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
        EuclideanSpace ℝ (Fin (m + 1)))) (volume.prod volume) volume := by
  have heq : (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
          EuclideanSpace ℝ (Fin (m + 1)))) =
      (euclideanSnocEquiv m) ∘ (@WithLp.toLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) := by
    ext p i
    rfl
  rw [heq, ← Measure.volume_eq_prod]
  exact (euclideanSnocEquiv m).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin m)) ℝ)

private lemma snocPair_preimage_unitCube (m : ℕ) :
    (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
          EuclideanSpace ℝ (Fin (m + 1)))) ⁻¹' unitCube (m + 1) =
      unitCube m ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨x, t⟩
  simp only [mem_preimage, mem_unitCube_iff, mem_prod, Fin.forall_fin_succ']
  simp

private lemma snocPair_preimage_shiftedUnitCube (m : ℕ) :
    (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
          EuclideanSpace ℝ (Fin (m + 1)))) ⁻¹' shiftedUnitCube m =
      unitCube m ×ˢ Set.Icc (-1 : ℝ) 0 := by
  ext ⟨x, t⟩
  simp [mem_shiftedUnitCube_iff, mem_unitCube_iff]

private lemma isometry_snoc_right {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Isometry (fun t : ℝ ↦
      (WithLp.toLp 2 (Fin.snoc x.ofLp t : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin (m + 1)))) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist]
  congr 1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma closedEmbedding_snoc_right {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Topology.IsClosedEmbedding (fun t : ℝ ↦
      (WithLp.toLp 2 (Fin.snoc x.ofLp t : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin (m + 1)))) :=
  (isometry_snoc_right x).isClosedEmbedding

private lemma image_snoc_eq_setOf {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (T : Set ℝ) :
    (fun t : ℝ ↦
        (WithLp.toLp 2 (Fin.snoc x.ofLp t : Fin (m + 1) → ℝ) :
          EuclideanSpace ℝ (Fin (m + 1)))) '' T =
      {y : EuclideanSpace ℝ (Fin (m + 1)) |
        ∃ t ∈ T, y = WithLp.toLp 2 (Fin.snoc x.ofLp t)} := by
  ext y
  simp [eq_comm]

end SnocHelpers

/-! ### Source and Target Probability Measures -/

section Marginals

/-- The source measure `μ := volume.restrict [0, 1]^{m+1}` on `EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def sharpSourceMeasure (m : ℕ) : Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  volume.restrict (unitCube (m + 1))

/-- The target measure `ν := volume.restrict ([0, 1]^m × [-1, 0])` on
`EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def sharpTargetMeasure (m : ℕ) : Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  volume.restrict (shiftedUnitCube m)

/-- Definitional unfolding of `sharpSourceMeasure`. -/
theorem sharpSourceMeasure_def (m : ℕ) :
    sharpSourceMeasure m = volume.restrict (unitCube (m + 1)) :=
  rfl

/-- Definitional unfolding of `sharpTargetMeasure`. -/
theorem sharpTargetMeasure_def (m : ℕ) :
    sharpTargetMeasure m = volume.restrict (shiftedUnitCube m) :=
  rfl

/-- `sharpSourceMeasure m` is a probability measure. -/
instance isProbabilityMeasure_sharpSourceMeasure (m : ℕ) :
    IsProbabilityMeasure (sharpSourceMeasure m) := by
  refine ⟨?_⟩
  rw [sharpSourceMeasure_def, Measure.restrict_apply_univ, volume_unitCube]

/-- `sharpTargetMeasure m` is a probability measure. -/
instance isProbabilityMeasure_sharpTargetMeasure (m : ℕ) :
    IsProbabilityMeasure (sharpTargetMeasure m) := by
  refine ⟨?_⟩
  rw [sharpTargetMeasure_def, Measure.restrict_apply_univ, volume_shiftedUnitCube]

/-- `sharpSourceMeasure m` is absolutely continuous with respect to Lebesgue measure. -/
theorem sharpSourceMeasure_absolutelyContinuous (m : ℕ) :
    sharpSourceMeasure m ≪ volume :=
  Measure.absolutelyContinuous_restrict

/-- `sharpTargetMeasure m` is absolutely continuous with respect to Lebesgue measure. -/
theorem sharpTargetMeasure_absolutelyContinuous (m : ℕ) :
    sharpTargetMeasure m ≪ volume :=
  Measure.absolutelyContinuous_restrict

/-- `sharpSourceMeasure m` has finite first moment. -/
theorem hasFiniteMoment_sharpSourceMeasure (m : ℕ) :
    TauCeti.HasFiniteMoment 1 (sharpSourceMeasure m) :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0
    (isCompact_unitCube (m + 1)).isBounded
    (by rw [sharpSourceMeasure_def]; exact ae_restrict_mem (measurableSet_unitCube (m + 1)))

/-- `sharpTargetMeasure m` has finite first moment. -/
theorem hasFiniteMoment_sharpTargetMeasure (m : ℕ) :
    TauCeti.HasFiniteMoment 1 (sharpTargetMeasure m) :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0
    (isCompact_shiftedUnitCube m).isBounded
    (by rw [sharpTargetMeasure_def]; exact ae_restrict_mem (measurableSet_shiftedUnitCube m))

/-- `sharpSourceMeasure m` packaged as an element of the 1-Wasserstein space. -/
noncomputable def sharpSourceWasserstein (m : ℕ) :
    TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin (m + 1))) :=
  TauCeti.WassersteinSpace.mk ⟨sharpSourceMeasure m, inferInstance⟩
    (hasFiniteMoment_sharpSourceMeasure m)

/-- `sharpTargetMeasure m` packaged as an element of the 1-Wasserstein space. -/
noncomputable def sharpTargetWasserstein (m : ℕ) :
    TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin (m + 1))) :=
  TauCeti.WassersteinSpace.mk ⟨sharpTargetMeasure m, inferInstance⟩
    (hasFiniteMoment_sharpTargetMeasure m)

@[simp]
theorem coe_sharpSourceWasserstein (m : ℕ) :
    ((sharpSourceWasserstein m : ProbabilityMeasure (EuclideanSpace ℝ (Fin (m + 1)))) :
      Measure (EuclideanSpace ℝ (Fin (m + 1)))) = sharpSourceMeasure m :=
  (congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_mk _ _)).trans (ProbabilityMeasure.coe_mk _ _)

@[simp]
theorem coe_sharpTargetWasserstein (m : ℕ) :
    ((sharpTargetWasserstein m : ProbabilityMeasure (EuclideanSpace ℝ (Fin (m + 1)))) :
      Measure (EuclideanSpace ℝ (Fin (m + 1)))) = sharpTargetMeasure m :=
  (congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_mk _ _)).trans (ProbabilityMeasure.coe_mk _ _)

end Marginals

/-! ### Fiber Measures and Fubini Disintegration -/

section Fibers

/-- The source fiber measure over `x : EuclideanSpace ℝ (Fin m)`, defined as the pushforward of
Lebesgue measure restricted to `[0, 1]` along `t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t)`. -/
noncomputable def sharpSourceFiber (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t))

/-- The target fiber measure over `x : EuclideanSpace ℝ (Fin m)`, defined as the pushforward of
Lebesgue measure restricted to `[-1, 0]` along `t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t)`. -/
noncomputable def sharpTargetFiber (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  (volume.restrict (Set.Icc (-1 : ℝ) 0)).map (fun t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t))

/-- Pushforward characterization of `sharpSourceFiber`. -/
theorem sharpSourceFiber_eq_map (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    sharpSourceFiber m x =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t)) :=
  rfl

/-- Pushforward characterization of `sharpTargetFiber`. -/
theorem sharpTargetFiber_eq_map (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    sharpTargetFiber m x =
      (volume.restrict (Set.Icc (-1 : ℝ) 0)).map (fun t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t)) :=
  rfl

private lemma map_restrict_snoc_eq_hausdorff {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    {T : Set ℝ} (hT : MeasurableSet T) :
    (volume.restrict T).map (fun t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t)) =
      μH[1].restrict {y : EuclideanSpace ℝ (Fin (m + 1)) |
        ∃ t ∈ T, y = WithLp.toLp 2 (Fin.snoc x.ofLp t)} := by
  let f : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun t ↦ WithLp.toLp 2 (Fin.snoc x.ofLp t)
  have hf_iso : Isometry f := isometry_snoc_right x
  have hf_emb : MeasurableEmbedding f := (closedEmbedding_snoc_right x).measurableEmbedding
  have himg : f '' T = {y | ∃ t ∈ T, y = f t} := image_snoc_eq_setOf x T
  rw [← himg, ← inter_eq_right.mpr (image_subset_range f T), inter_comm,
    ← Measure.restrict_restrict (hf_emb.measurableSet_image.2 hT),
    ← hf_iso.map_hausdorffMeasure (Or.inl zero_le_one), hausdorffMeasure_real]
  ext s hs
  rw [Measure.map_apply hf_emb.measurable hs, Measure.restrict_apply (hf_emb.measurable hs),
    Measure.restrict_apply hs,
    Measure.map_apply hf_emb.measurable (hs.inter (hf_emb.measurableSet_image.2 hT)),
    preimage_inter, hf_iso.injective.preimage_image]

/-- Each source fiber `sharpSourceFiber m x` equals the 1-dimensional Hausdorff measure restricted
to the vertical segment `{x} × [0, 1]`. -/
theorem sharpSourceFiber_eq_hausdorff (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    sharpSourceFiber m x = μH[1].restrict {y : EuclideanSpace ℝ (Fin (m + 1)) |
      ∃ t ∈ Set.Icc (0 : ℝ) 1, y = WithLp.toLp 2 (Fin.snoc x.ofLp t)} :=
  map_restrict_snoc_eq_hausdorff x measurableSet_Icc

/-- Each target fiber `sharpTargetFiber m x` equals the 1-dimensional Hausdorff measure restricted
to the vertical segment `{x} × [-1, 0]`. -/
theorem sharpTargetFiber_eq_hausdorff (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    sharpTargetFiber m x = μH[1].restrict {y : EuclideanSpace ℝ (Fin (m + 1)) |
      ∃ t ∈ Set.Icc (-1 : ℝ) 0, y = WithLp.toLp 2 (Fin.snoc x.ofLp t)} :=
  map_restrict_snoc_eq_hausdorff x measurableSet_Icc

/-- Each source fiber `sharpSourceFiber m x` equals the 1-dimensional normalized Euclidean
Hausdorff measure `μHE[1]` restricted to `{x} × [0, 1]`. -/
theorem sharpSourceFiber_eq_euclideanHausdorff (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    sharpSourceFiber m x = μHE[1].restrict {y : EuclideanSpace ℝ (Fin (m + 1)) |
      ∃ t ∈ Set.Icc (0 : ℝ) 1, y = WithLp.toLp 2 (Fin.snoc x.ofLp t)} := by
  rw [Measure.euclideanHausdorffMeasure_one, sharpSourceFiber_eq_hausdorff]

/-- Each target fiber `sharpTargetFiber m x` equals the 1-dimensional normalized Euclidean
Hausdorff measure `μHE[1]` restricted to `{x} × [-1, 0]`. -/
theorem sharpTargetFiber_eq_euclideanHausdorff (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    sharpTargetFiber m x = μHE[1].restrict {y : EuclideanSpace ℝ (Fin (m + 1)) |
      ∃ t ∈ Set.Icc (-1 : ℝ) 0, y = WithLp.toLp 2 (Fin.snoc x.ofLp t)} := by
  rw [Measure.euclideanHausdorffMeasure_one, sharpTargetFiber_eq_hausdorff]

/-- Each source fiber measure is a probability measure. -/
instance isProbabilityMeasure_sharpSourceFiber (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (sharpSourceFiber m x) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [sharpSourceFiber_eq_map]
  infer_instance

/-- Each target fiber measure is a probability measure. -/
instance isProbabilityMeasure_sharpTargetFiber (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (sharpTargetFiber m x) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (-1 : ℝ) 0)) := ⟨by simp⟩
  rw [sharpTargetFiber_eq_map]
  infer_instance

private lemma sharpSourceMeasure_eq_map_prod (m : ℕ) :
    sharpSourceMeasure m =
      ((volume.restrict (unitCube m)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)) := by
  have hmp := measurePreserving_snocPair m
  rw [sharpSourceMeasure_def, Measure.prod_restrict, ← snocPair_preimage_unitCube m]
  ext s hs
  rw [Measure.map_apply hmp.measurable hs, Measure.restrict_apply hs,
    Measure.restrict_apply (hs.preimage hmp.measurable), ← preimage_inter,
    ← hmp.measure_preimage (hs.inter (measurableSet_unitCube (m + 1))).nullMeasurableSet]

private lemma sharpTargetMeasure_eq_map_prod (m : ℕ) :
    sharpTargetMeasure m =
      ((volume.restrict (unitCube m)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0))).map
        (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)) := by
  have hmp := measurePreserving_snocPair m
  rw [sharpTargetMeasure_def, Measure.prod_restrict, ← snocPair_preimage_shiftedUnitCube m]
  ext s hs
  rw [Measure.map_apply hmp.measurable hs, Measure.restrict_apply hs,
    Measure.restrict_apply (hs.preimage hmp.measurable), ← preimage_inter,
    ← hmp.measure_preimage (hs.inter (measurableSet_shiftedUnitCube m)).nullMeasurableSet]

/-- Fubini disintegration of `sharpSourceMeasure m` along the projection onto the first `m`
coordinates. -/
theorem sharpSourceMeasure_apply_eq_lintegral (m : ℕ)
    {s : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hs : MeasurableSet s) :
    sharpSourceMeasure m s = ∫⁻ x in unitCube m, sharpSourceFiber m x s ∂volume := by
  rw [sharpSourceMeasure_eq_map_prod,
    Measure.map_apply (measurePreserving_snocPair m).measurable hs,
    Measure.prod_apply (hs.preimage (measurePreserving_snocPair m).measurable)]
  refine lintegral_congr fun x ↦ ?_
  rw [sharpSourceFiber_eq_map, Measure.map_apply (isometry_snoc_right x).continuous.measurable hs]
  rfl

/-- Fubini disintegration of `sharpTargetMeasure m` along the projection onto the first `m`
coordinates. -/
theorem sharpTargetMeasure_apply_eq_lintegral (m : ℕ)
    {s : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hs : MeasurableSet s) :
    sharpTargetMeasure m s = ∫⁻ x in unitCube m, sharpTargetFiber m x s ∂volume := by
  rw [sharpTargetMeasure_eq_map_prod,
    Measure.map_apply (measurePreserving_snocPair m).measurable hs,
    Measure.prod_apply (hs.preimage (measurePreserving_snocPair m).measurable)]
  refine lintegral_congr fun x ↦ ?_
  rw [sharpTargetFiber_eq_map, Measure.map_apply (isometry_snoc_right x).continuous.measurable hs]
  rfl

end Fibers

/-! ### Optimal Plan, Coupling, Support, and Optimality Certificate -/

section OptimalPlan

private def sharpPlanMap (m : ℕ) :
    EuclideanSpace ℝ (Fin m) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) :=
  fun p ↦ (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2.1), WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2.2))

private lemma continuous_sharpPlanMap (m : ℕ) : Continuous (sharpPlanMap m) := by
  have htoLp : Continuous (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
      (euclideanSnocEquiv m) ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin m)) ℝ).symm q)) :=
    (euclideanSnocEquiv m).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).symm.continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ) ↦
      (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2.1 : Fin (m + 1) → ℝ) :
        EuclideanSpace ℝ (Fin (m + 1)))) :=
    htoLp.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ) ↦
      (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2.2 : Fin (m + 1) → ℝ) :
        EuclideanSpace ℝ (Fin (m + 1)))) :=
    htoLp.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact hc1.prodMk hc2

/-- The relatively independent fiberwise coupling plan between `sharpSourceMeasure m` and
`sharpTargetMeasure m`. -/
noncomputable def sharpOptimalPlan (m : ℕ) :
    Measure (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
  ((volume.restrict (unitCube m)).prod
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0)))).map
      (fun p ↦ (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2.1),
        WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2.2)))

/-- Definitional pushforward characterization of `sharpOptimalPlan`. -/
theorem sharpOptimalPlan_def (m : ℕ) :
    sharpOptimalPlan m = ((volume.restrict (unitCube m)).prod
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0)))).map
        (fun p ↦ (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2.1),
          WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2.2))) :=
  rfl

/-- Disintegration formula for `sharpOptimalPlan`: on every measurable set `s`, its measure is the
integral over `x ∈ [0, 1]^m` of the fiber product
`(sharpSourceFiber m x).prod (sharpTargetFiber m x)`. -/
theorem sharpOptimalPlan_apply_eq_lintegral (m : ℕ)
    {s : Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)))}
    (hs : MeasurableSet s) :
    sharpOptimalPlan m s =
      ∫⁻ x in unitCube m, ((sharpSourceFiber m x).prod (sharpTargetFiber m x)) s ∂volume := by
  have hm : Measurable (sharpPlanMap m) := (continuous_sharpPlanMap m).measurable
  rw [sharpOptimalPlan_def]
  change (((volume.restrict (unitCube m)).prod
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0)))).map
        (sharpPlanMap m)) s = _
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm)]
  refine lintegral_congr fun x ↦ ?_
  rw [sharpSourceFiber_eq_map, sharpTargetFiber_eq_map,
    Measure.map_prod_map _ _ (isometry_snoc_right x).continuous.measurable
      (isometry_snoc_right x).continuous.measurable,
    Measure.map_apply ((isometry_snoc_right x).continuous.measurable.prodMap
      (isometry_snoc_right x).continuous.measurable) hs]
  rfl

/-- `sharpOptimalPlan m` is a probability measure. -/
instance isProbabilityMeasure_sharpOptimalPlan (m : ℕ) :
    IsProbabilityMeasure (sharpOptimalPlan m) := by
  have : IsProbabilityMeasure (volume.restrict (unitCube m)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (-1 : ℝ) 0)) := ⟨by simp⟩
  rw [sharpOptimalPlan_def]
  infer_instance

/-- `sharpOptimalPlan m` is a coupling of `sharpSourceMeasure m` and `sharpTargetMeasure m`. -/
theorem isCoupling_sharpOptimalPlan (m : ℕ) :
    TauCeti.IsCoupling (sharpOptimalPlan m) (sharpSourceMeasure m) (sharpTargetMeasure m) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (-1 : ℝ) 0)) := ⟨by simp⟩
  have hm_plan : Measurable (sharpPlanMap m) := (continuous_sharpPlanMap m).measurable
  have hm_snoc : Measurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
        EuclideanSpace ℝ (Fin (m + 1)))) := (measurePreserving_snocPair m).measurable
  constructor
  · rw [Measure.fst, sharpOptimalPlan_def]
    change ((((volume.restrict (unitCube m)).prod
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0)))).map
        (sharpPlanMap m)).map Prod.fst) = sharpSourceMeasure m
    rw [Measure.map_map measurable_fst hm_plan]
    have hcomp : Prod.fst ∘ sharpPlanMap m =
        (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
          (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
            EuclideanSpace ℝ (Fin (m + 1)))) ∘
          Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hm_snoc (measurable_id.prodMap measurable_fst),
      ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      ← Measure.fst, Measure.fst_prod, sharpSourceMeasure_eq_map_prod]
  · rw [Measure.snd, sharpOptimalPlan_def]
    change ((((volume.restrict (unitCube m)).prod
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0)))).map
        (sharpPlanMap m)).map Prod.snd) = sharpTargetMeasure m
    rw [Measure.map_map measurable_snd hm_plan]
    have hcomp : Prod.snd ∘ sharpPlanMap m =
        (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
          (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
            EuclideanSpace ℝ (Fin (m + 1)))) ∘
          Prod.map id Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hm_snoc (measurable_id.prodMap measurable_snd),
      ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      ← Measure.snd, Measure.snd_prod, sharpTargetMeasure_eq_map_prod]

/-- The exact topological support of `sharpOptimalPlan m`:
`{(snoc x t, snoc x s) | x ∈ [0, 1]^m, t ∈ [0, 1], s ∈ [-1, 0]}`. -/
theorem support_sharpOptimalPlan (m : ℕ) :
    (sharpOptimalPlan m).support =
      {p | ∃ x ∈ unitCube m, ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (-1 : ℝ) 0,
        p = (WithLp.toLp 2 (Fin.snoc x.ofLp t), WithLp.toLp 2 (Fin.snoc x.ofLp s))} := by
  let U : Set (EuclideanSpace ℝ (Fin m) × (ℝ × ℝ)) :=
    openUnitCube m ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0)
  let K : Set (EuclideanSpace ℝ (Fin m) × (ℝ × ℝ)) :=
    unitCube m ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 0)
  have hU_open : IsOpen U := (isOpen_openUnitCube m).prod (isOpen_Ioo.prod isOpen_Ioo)
  have hU_closure : closure U = K := by
    simp only [U, K, closure_prod_eq, closure_openUnitCube, closure_Ioo (zero_ne_one' ℝ),
      closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
  have hK_compact : IsCompact K :=
    (isCompact_unitCube m).prod (isCompact_Icc.prod isCompact_Icc)
  have hμ_eq : ((volume.restrict (unitCube m)).prod
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0)))) =
      volume.restrict U := by
    rw [Measure.restrict_congr_set (openUnitCube_ae_eq_unitCube m).symm,
      Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm,
      Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (-1 : ℝ)) (b := 0)).symm,
      Measure.prod_restrict, Measure.prod_restrict, Measure.volume_eq_prod, Measure.volume_eq_prod]
  have hsupp_U : (volume.restrict U).support = K := by
    rw [Measure.support_restrict_of_isOpen volume hU_open, hU_closure]
  have hae_supp : (volume.restrict U).support ∈ ae (volume.restrict U) :=
    Measure.support_mem_ae
  have himg_closed : IsClosed (sharpPlanMap m '' K) :=
    (hK_compact.image (continuous_sharpPlanMap m)).isClosed
  have hplan : sharpOptimalPlan m =
      ((volume.restrict (unitCube m)).prod
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0)))).map
        (sharpPlanMap m) := rfl
  rw [hplan, hμ_eq, Measure.support_map_eq_closure_image (volume.restrict U) hae_supp
      (continuous_sharpPlanMap m), hsupp_U, himg_closed.closure_eq]
  ext p
  simp only [mem_image, K, mem_prod, Prod.exists, mem_ofPred_eq, sharpPlanMap]
  constructor
  · rintro ⟨x, t, s, ⟨hx, ht, hs⟩, rfl⟩
    exact ⟨x, hx, t, ht, s, hs, rfl⟩
  · rintro ⟨x, hx, t, ht, s, hs, rfl⟩
    exact ⟨x, t, s, ⟨hx, ht, hs⟩, rfl⟩

/-- The Kantorovich potential `x ↦ x (Fin.last m)` on `EuclideanSpace ℝ (Fin (m + 1))`. -/
def sharpPotential (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  x (Fin.last m)

/-- Definitional unfolding of `sharpPotential`. -/
theorem sharpPotential_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    sharpPotential m x = x (Fin.last m) :=
  rfl

@[simp]
theorem sharpPotential_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    sharpPotential m x = x (Fin.last m) :=
  rfl

/-- `sharpPotential m` is `1`-Lipschitz. -/
theorem lipschitzWith_one_sharpPotential (m : ℕ) : LipschitzWith 1 (sharpPotential m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [sharpPotential_apply, NNReal.coe_one, one_mul, dist_eq_norm, PiLp.sub_apply] using
    PiLp.norm_apply_le (x - y) (Fin.last m)

/-- On `(sharpOptimalPlan m).support`, the potential difference
`sharpPotential m z.1 - sharpPotential m z.2` equals `dist z.1 z.2` (and is nonnegative). -/
theorem sharpPotential_sub_eq_dist_of_mem_support {m : ℕ}
    {z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ (sharpOptimalPlan m).support) :
    sharpPotential m z.1 - sharpPotential m z.2 = dist z.1 z.2 := by
  rw [support_sharpOptimalPlan] at hz
  rcases hz with ⟨x, _, t, ht, s, hs, rfl⟩
  have hst : 0 ≤ t - s := by linarith [ht.1, hs.2]
  simp only [sharpPotential_apply, Fin.snoc_last]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [Real.dist_eq, Real.sqrt_sq hst]

/-- `sharpOptimalPlan m`-almost everywhere,
`sharpPotential m z.1 - sharpPotential m z.2 = dist z.1 z.2`. -/
theorem ae_sharpPotential_sub_eq_dist (m : ℕ) :
    ∀ᵐ z ∂(sharpOptimalPlan m), sharpPotential m z.1 - sharpPotential m z.2 = dist z.1 z.2 :=
  Filter.Eventually.mono Measure.support_mem_ae fun _ hz ↦
    sharpPotential_sub_eq_dist_of_mem_support hz

/-- The pair `(sharpPotential m, -sharpPotential m)` forms a Kantorovich duality certificate for
`sharpOptimalPlan m` against the 1-Wasserstein cost `edist`. -/
theorem isDualCertificate_sharpOptimalPlan (m : ℕ) :
    TauCeti.IsDualCertificate (fun z ↦ edist z.1 z.2) (sharpOptimalPlan m)
      (sharpSourceMeasure m) (sharpTargetMeasure m)
      (sharpPotential m) (fun y ↦ -sharpPotential m y) where
  toIsCoupling := isCoupling_sharpOptimalPlan m
  dualFeasible := by
    rw [TauCeti.dualFeasible_iff_ofReal_add_le]
    intro x y
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := (lipschitzWith_one_sharpPotential m).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hle
    exact (le_abs_self _).trans hle
  integrable_left := (hasFiniteMoment_sharpSourceMeasure m).integrable_of_lipschitzWith
    (lipschitzWith_one_sharpPotential m)
  integrable_right := ((hasFiniteMoment_sharpTargetMeasure m).integrable_of_lipschitzWith
    (lipschitzWith_one_sharpPotential m)).neg
  ae_mem_dualContactSet := by
    filter_upwards [ae_sharpPotential_sub_eq_dist m] with z hz
    refine TauCeti.mem_dualContactSet_of_toReal_eq (edist_ne_top z.1 z.2) ?_
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    linarith

/-- `sharpOptimalPlan m` is an optimal coupling between `sharpSourceMeasure m` and
`sharpTargetMeasure m` for the 1-Wasserstein distance cost `edist`. -/
theorem isOptimalCoupling_sharpOptimalPlan (m : ℕ) :
    TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) (sharpOptimalPlan m)
      (sharpSourceMeasure m) (sharpTargetMeasure m) :=
  (isDualCertificate_sharpOptimalPlan m).isOptimalCoupling

/-- The exact 1-Wasserstein distance between `sharpSourceMeasure m` and `sharpTargetMeasure m` is
`1`. -/
theorem wassersteinEDist_sharpSource_sharpTarget (m : ℕ) :
    TauCeti.wassersteinEDist 1 (sharpSourceMeasure m) (sharpTargetMeasure m) = 1 := by
  have hcert := isDualCertificate_sharpOptimalPlan m
  have hint01 : ∫ t in Set.Icc (0 : ℝ) 1, t ∂volume = 1 / 2 := by
    have hmp : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
      have h1 : (fun t : ℝ ↦ 1 - t) = (fun t : ℝ ↦ 1 + t) ∘ Neg.neg := by
        ext t
        dsimp only [Function.comp_apply]
        ring
      rw [h1]
      exact (measurePreserving_add_left volume 1).comp (Measure.measurePreserving_neg volume)
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro ht <;> constructor <;> linarith
    have hmp_res : MeasurePreserving (MeasurableEquiv.subLeft (1 : ℝ))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have h := hmp.restrict_preimage_emb (MeasurableEquiv.subLeft 1).measurableEmbedding
        (Set.Icc (0 : ℝ) 1)
      rwa [hpre] at h
    have hsymm : ∫ t in Set.Icc (0 : ℝ) 1, t ∂volume =
        ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) ∂volume := by
      change ∫ t in Set.Icc (0 : ℝ) 1, id t ∂volume = _
      rw [← hmp_res.integral_comp' (g := id)]
      rfl
    have hint_id : IntegrableOn (fun t : ℝ ↦ t) (Set.Icc (0 : ℝ) 1) volume :=
      continuousOn_id.integrableOn_Icc
    have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
      continuousOn_const.integrableOn_Icc
    rw [integral_sub hint_const hint_id] at hsymm
    have hvol : ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂volume = 1 := by
      simp
    linarith
  have hint_neg : ∫ s in Set.Icc (-1 : ℝ) 0, (-s) ∂volume = 1 / 2 := by
    have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 := by
      ext s
      simp only [mem_preimage, MeasurableEquiv.neg_apply, mem_Icc]
      constructor <;> intro hs <;> constructor <;> linarith
    have hmp_res : MeasurePreserving (MeasurableEquiv.neg ℝ)
        (volume.restrict (Set.Icc (-1 : ℝ) 0)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      rw [← hpre]
      exact hmp.restrict_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding (Set.Icc 0 1)
    change ∫ t in Set.Icc (0 : ℝ) 1, id t ∂volume = 1 / 2 at hint01
    rw [← hmp_res.integral_comp' (g := id)] at hint01
    simpa using hint01
  have hleft : ∫ x, sharpPotential m x ∂sharpSourceMeasure m = 1 / 2 := by
    have hm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
          EuclideanSpace ℝ (Fin (m + 1))))
        ((volume.restrict (unitCube m)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      (measurePreserving_snocPair m).measurable.aemeasurable
    rw [sharpSourceMeasure_eq_map_prod,
      integral_map hm (lipschitzWith_one_sharpPotential m).continuous.aestronglyMeasurable]
    have hcomp : (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        sharpPotential m (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ))) =
        fun p ↦ (1 : ℝ) * id p.2 := by
      ext p
      simp
    rw [hcomp, MeasureTheory.integral_prod_mul (μ := volume.restrict (unitCube m))
        (ν := volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ (1 : ℝ)) id]
    simp [Measure.real_def, volume_unitCube, hint01]
  have hright : ∫ y, (-sharpPotential m y) ∂sharpTargetMeasure m = 1 / 2 := by
    have hm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ) :
          EuclideanSpace ℝ (Fin (m + 1))))
        ((volume.restrict (unitCube m)).prod (volume.restrict (Set.Icc (-1 : ℝ) 0))) :=
      (measurePreserving_snocPair m).measurable.aemeasurable
    rw [sharpTargetMeasure_eq_map_prod,
      integral_map hm (f := fun y ↦ -sharpPotential m y)
        (lipschitzWith_one_sharpPotential m).continuous.neg.aestronglyMeasurable]
    have hcomp : (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        -sharpPotential m (WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2 : Fin (m + 1) → ℝ))) =
        fun p ↦ (1 : ℝ) * (-p.2) := by
      ext p
      simp
    rw [hcomp, MeasureTheory.integral_prod_mul (μ := volume.restrict (unitCube m))
        (ν := volume.restrict (Set.Icc (-1 : ℝ) 0)) (fun _ ↦ (1 : ℝ)) (fun s ↦ -s)]
    simp [Measure.real_def, volume_unitCube, hint_neg]
  have hval : TauCeti.kantorovichDualValue (sharpSourceMeasure m) (sharpTargetMeasure m)
      (sharpPotential m) (fun y ↦ -sharpPotential m y) = 1 := by
    rw [TauCeti.kantorovichDualValue_def, hleft, hright]
    norm_num
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist, hcert.transportCost_eq, hval,
    ENNReal.ofReal_one]

end OptimalPlan

/-! ### Bi-Lipschitz Equivalence and Hausdorff Dimension -/

section Dimension

/-- The explicit map `(x, t, x, s) ↦ (x, t, -s)` from
`EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))` to
`EuclideanSpace ℝ (Fin (m + 2))`. -/
def sharpSupportToCube (m : ℕ)
    (p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  WithLp.toLp 2 (Fin.snoc p.1.ofLp (-p.2 (Fin.last m)))

/-- The inverse map `(x, t, u) ↦ ((x, t), (x, -u))` from `EuclideanSpace ℝ (Fin (m + 2))` to
`EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))`. -/
def cubeToSharpSupport (m : ℕ) (w : EuclideanSpace ℝ (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.toLp 2 (Fin.init w.ofLp),
    WithLp.toLp 2 (Fin.snoc (Fin.init (Fin.init w.ofLp)) (-w (Fin.last (m + 1)))))

@[simp]
theorem sharpSupportToCube_apply (m : ℕ)
    (p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    sharpSupportToCube m p = WithLp.toLp 2 (Fin.snoc p.1.ofLp (-p.2 (Fin.last m))) :=
  rfl

@[simp]
theorem cubeToSharpSupport_apply (m : ℕ) (w : EuclideanSpace ℝ (Fin (m + 2))) :
    cubeToSharpSupport m w = (WithLp.toLp 2 (Fin.init w.ofLp),
      WithLp.toLp 2 (Fin.snoc (Fin.init (Fin.init w.ofLp)) (-w (Fin.last (m + 1))))) :=
  rfl

/-- `sharpSupportToCube m` maps `(sharpOptimalPlan m).support` into `unitCube (m + 2)`. -/
theorem sharpSupportToCube_mem_unitCube {m : ℕ}
    {p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ (sharpOptimalPlan m).support) :
    sharpSupportToCube m p ∈ unitCube (m + 2) := by
  rw [support_sharpOptimalPlan] at hp
  rcases hp with ⟨x, hx, t, ht, s, hs, rfl⟩
  rw [mem_unitCube_iff]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [sharpSupportToCube_apply, Fin.snoc_last, mem_Icc]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [sharpSupportToCube_apply] using ht
    · simpa [sharpSupportToCube_apply] using hx k

/-- `cubeToSharpSupport m` maps `unitCube (m + 2)` into `(sharpOptimalPlan m).support`. -/
theorem cubeToSharpSupport_mem_support {m : ℕ} {w : EuclideanSpace ℝ (Fin (m + 2))}
    (hw : w ∈ unitCube (m + 2)) :
    cubeToSharpSupport m w ∈ (sharpOptimalPlan m).support := by
  rw [mem_unitCube_iff] at hw
  rw [support_sharpOptimalPlan]
  refine ⟨WithLp.toLp 2 (Fin.init (Fin.init w.ofLp)), ?_,
    w (Fin.last m).castSucc, ?_, -w (Fin.last (m + 1)), ?_, ?_⟩
  · intro i
    simpa [Fin.init_def] using hw i.castSucc.castSucc
  · simpa using hw (Fin.last m).castSucc
  · have hlast := hw (Fin.last (m + 1))
    simp only [mem_Icc] at hlast ⊢
    exact ⟨by linarith, by linarith⟩
  · ext i
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.init_def]
      · simp [Fin.init_def]
    · simp

/-- `cubeToSharpSupport m` is a right inverse of `sharpSupportToCube m` everywhere. -/
theorem sharpSupportToCube_cubeToSharpSupport (m : ℕ) (w : EuclideanSpace ℝ (Fin (m + 2))) :
    sharpSupportToCube m (cubeToSharpSupport m w) = w := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Fin.init_def]

/-- `cubeToSharpSupport m` is a left inverse of `sharpSupportToCube m` on
`(sharpOptimalPlan m).support`. -/
theorem cubeToSharpSupport_sharpSupportToCube {m : ℕ}
    {p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ (sharpOptimalPlan m).support) :
    cubeToSharpSupport m (sharpSupportToCube m p) = p := by
  rw [support_sharpOptimalPlan] at hp
  rcases hp with ⟨x, _, t, _, s, _, rfl⟩
  ext i
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init_def]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init_def]

/-- `sharpSupportToCube m` maps `(sharpOptimalPlan m).support` onto `unitCube (m + 2)`. -/
theorem sharpSupportToCube_image_support (m : ℕ) :
    sharpSupportToCube m '' (sharpOptimalPlan m).support = unitCube (m + 2) := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact sharpSupportToCube_mem_unitCube hp
  · intro hw
    exact ⟨cubeToSharpSupport m w, cubeToSharpSupport_mem_support hw,
      sharpSupportToCube_cubeToSharpSupport m w⟩

/-- `cubeToSharpSupport m` maps `unitCube (m + 2)` onto `(sharpOptimalPlan m).support`. -/
theorem cubeToSharpSupport_image_unitCube (m : ℕ) :
    cubeToSharpSupport m '' unitCube (m + 2) = (sharpOptimalPlan m).support := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact cubeToSharpSupport_mem_support hw
  · intro hp
    exact ⟨sharpSupportToCube m p, sharpSupportToCube_mem_unitCube hp,
      cubeToSharpSupport_sharpSupportToCube hp⟩

/-- `sharpSupportToCube m` is globally `2`-Lipschitz. -/
theorem lipschitzWith_two_sharpSupportToCube (m : ℕ) :
    LipschitzWith 2 (sharpSupportToCube m) := by
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  have hlast : dist (p₁.2 (Fin.last m)) (p₂.2 (Fin.last m)) ≤ dist p₁.2 p₂.2 := by
    simpa only [dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (p₁.2 - p₂.2) (Fin.last m)
  have h1 : dist p₁.1 p₂.1 ≤ dist p₁ p₂ := le_max_left _ _
  have h2 : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
  have hsq : dist (sharpSupportToCube m p₁) (sharpSupportToCube m p₂) ^ 2 ≤
      ((2 : ℝ) * dist p₁ p₂) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_castSucc]
    have hsum1 : (∑ i : Fin (m + 1),
        dist ((sharpSupportToCube m p₁).ofLp i.castSucc)
          ((sharpSupportToCube m p₂).ofLp i.castSucc) ^ 2) = dist p₁.1 p₂.1 ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp
    have hsum2 : dist ((sharpSupportToCube m p₁).ofLp (Fin.last (m + 1)))
        ((sharpSupportToCube m p₂).ofLp (Fin.last (m + 1))) ^ 2 =
        dist (p₁.2 (Fin.last m)) (p₂.2 (Fin.last m)) ^ 2 := by
      simp [Real.dist_eq]
    rw [hsum1, hsum2]
    nlinarith [sq_le_sq' (by linarith [dist_nonneg (x := p₁.1) (y := p₂.1)]) h1,
      sq_le_sq' (by linarith [dist_nonneg (x := p₁.2 (Fin.last m)) (y := p₂.2 (Fin.last m))])
        (hlast.trans h2), sq_nonneg (dist p₁ p₂)]
  rw [NNReal.coe_ofNat]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- `cubeToSharpSupport m` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_cubeToSharpSupport (m : ℕ) :
    LipschitzWith 1 (cubeToSharpSupport m) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  refine max_le ?_ ?_
  · have hsq : dist (cubeToSharpSupport m w₁).1 (cubeToSharpSupport m w₂).1 ^ 2 ≤
        dist w₁ w₂ ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp [Fin.init_def]
    nlinarith [dist_nonneg (x := (cubeToSharpSupport m w₁).1) (y := (cubeToSharpSupport m w₂).1),
      dist_nonneg (x := w₁) (y := w₂)]
  · have hsq : dist (cubeToSharpSupport m w₁).2 (cubeToSharpSupport m w₂).2 ^ 2 ≤
        dist w₁ w₂ ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [cubeToSharpSupport_apply, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.init_def, Real.dist_eq, neg_sub_neg, abs_sub_comm]
      linarith [sq_nonneg |w₁.ofLp (Fin.last m).castSucc - w₂.ofLp (Fin.last m).castSucc|]
    nlinarith [dist_nonneg (x := (cubeToSharpSupport m w₁).2) (y := (cubeToSharpSupport m w₂).2),
      dist_nonneg (x := w₁) (y := w₂)]

/-- `sharpSupportToCube m` is `(1, 2)`-bi-Lipschitz on `(sharpOptimalPlan m).support`. -/
theorem biLipschitzOnWith_sharpSupportToCube (m : ℕ) :
    BiLipschitzOnWith 1 2 (sharpSupportToCube m) (sharpOptimalPlan m).support := by
  refine ⟨AntilipschitzOnWith.of_le_mul_dist fun p₁ hp₁ p₂ hp₂ ↦ ?_,
    (lipschitzWith_two_sharpSupportToCube m).lipschitzOnWith⟩
  have h1 := cubeToSharpSupport_sharpSupportToCube hp₁
  have h2 := cubeToSharpSupport_sharpSupportToCube hp₂
  have hlip := (lipschitzWith_one_cubeToSharpSupport m).dist_le_mul
    (sharpSupportToCube m p₁) (sharpSupportToCube m p₂)
  simpa only [h1, h2, NNReal.coe_one, one_mul] using hlip

/-- The explicit equivalence between `(sharpOptimalPlan m).support` and `unitCube (m + 2)` given by
`(x, t, x, s) ↦ (x, t, -s)`. -/
def sharpSupportEquivUnitCube (m : ℕ) :
    (sharpOptimalPlan m).support ≃ unitCube (m + 2) where
  toFun p := ⟨sharpSupportToCube m p.1, sharpSupportToCube_mem_unitCube p.2⟩
  invFun w := ⟨cubeToSharpSupport m w.1, cubeToSharpSupport_mem_support w.2⟩
  left_inv p := Subtype.ext (cubeToSharpSupport_sharpSupportToCube p.2)
  right_inv w := Subtype.ext (sharpSupportToCube_cubeToSharpSupport m w.1)

@[simp]
theorem sharpSupportEquivUnitCube_apply (m : ℕ) (p : (sharpOptimalPlan m).support) :
    (sharpSupportEquivUnitCube m p : EuclideanSpace ℝ (Fin (m + 2))) =
      sharpSupportToCube m p.1 :=
  rfl

@[simp]
theorem sharpSupportEquivUnitCube_symm_apply (m : ℕ) (w : unitCube (m + 2)) :
    ((sharpSupportEquivUnitCube m).symm w :
      EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) =
      cubeToSharpSupport m w.1 :=
  rfl

/-- `sharpSupportEquivUnitCube m` is a `(1, 2)`-bi-Lipschitz equivalence between
`(sharpOptimalPlan m).support` and `unitCube (m + 2)`. -/
theorem biLipschitzWith_sharpSupportEquivUnitCube (m : ℕ) :
    BiLipschitzWith 1 2 (sharpSupportEquivUnitCube m) := by
  rw [← biLipschitzOnWith_univ]
  refine biLipschitzOnWith_iff_dist.mpr fun p₁ _ p₂ _ ↦ ?_
  have h := biLipschitzOnWith_iff_dist.mp (biLipschitzOnWith_sharpSupportToCube m)
    p₁.1 p₁.2 p₂.1 p₂.2
  simpa only [Subtype.dist_eq, sharpSupportEquivUnitCube_apply] using h

/-- The inverse equivalence `(sharpSupportEquivUnitCube m).symm` is `(2, 1)`-bi-Lipschitz. -/
theorem biLipschitzWith_sharpSupportEquivUnitCube_symm (m : ℕ) :
    BiLipschitzWith 2 1 (sharpSupportEquivUnitCube m).symm :=
  (sharpSupportEquivUnitCube m).biLipschitzWith_symm
    (biLipschitzWith_sharpSupportEquivUnitCube m)

/-- The Hausdorff dimension of the closed unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`
is `n`. -/
theorem dimH_unitCube (n : ℕ) : dimH (unitCube n) = (n : ℝ≥0∞) := by
  have hne : (interior (unitCube n)).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ)), ?_⟩
    refine interior_maximal (openUnitCube_subset_unitCube n) (isOpen_openUnitCube n) ?_
    simp only [mem_openUnitCube_iff, mem_Ioo]
    intro _
    norm_num
  simpa only [finrank_euclideanSpace_fin] using Real.dimH_of_nonempty_interior hne

/-- The support of `sharpOptimalPlan m` in
`EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))` has Hausdorff dimension
`m + 2`. -/
theorem dimH_support_sharpOptimalPlan (m : ℕ) :
    dimH (sharpOptimalPlan m).support = ((m + 2 : ℕ) : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · calc
      dimH (sharpOptimalPlan m).support
          = dimH (cubeToSharpSupport m '' unitCube (m + 2)) := by
            rw [cubeToSharpSupport_image_unitCube]
      _ ≤ dimH (unitCube (m + 2)) :=
            (lipschitzWith_one_cubeToSharpSupport m).dimH_image_le (unitCube (m + 2))
      _ = ((m + 2 : ℕ) : ℝ≥0∞) := dimH_unitCube (m + 2)
  · calc
      ((m + 2 : ℕ) : ℝ≥0∞)
          = dimH (unitCube (m + 2)) := (dimH_unitCube (m + 2)).symm
      _ = dimH (sharpSupportToCube m '' (sharpOptimalPlan m).support) := by
            rw [sharpSupportToCube_image_support]
      _ ≤ dimH (sharpOptimalPlan m).support :=
            (lipschitzWith_two_sharpSupportToCube m).dimH_image_le (sharpOptimalPlan m).support

/-- For every `n ≥ 1`, the support of `sharpOptimalPlan (n - 1)` has Hausdorff dimension `n + 1`. -/
theorem dimH_support_sharpOptimalPlan_pred {n : ℕ} (hn : 1 ≤ n) :
    dimH (sharpOptimalPlan (n - 1)).support = (n : ℝ≥0∞) + 1 := by
  have hm : n - 1 + 2 = n + 1 := by omega
  rw [dimH_support_sharpOptimalPlan (n - 1), hm, Nat.cast_add, Nat.cast_one]

/-- **Sharpness of the `n + 1` Hausdorff dimension upper bound.** For every `n ≥ 1`, there exist
compactly supported probability measures `μ, ν` on `EuclideanSpace ℝ (Fin n)` that are absolutely
continuous with respect to Lebesgue measure and have finite first moment, together with an optimal
1-Wasserstein coupling `π` whose support has Hausdorff dimension `n + 1`. -/
theorem exists_isOptimalCoupling_dimH_support_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
      (π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≪ volume ∧ ν ≪ volume ∧
      TauCeti.HasFiniteMoment 1 μ ∧ TauCeti.HasFiniteMoment 1 ν ∧
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π μ ν ∧
      dimH π.support = (n : ℝ≥0∞) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨sharpSourceMeasure m, sharpTargetMeasure m, sharpOptimalPlan m,
    isProbabilityMeasure_sharpSourceMeasure m, isProbabilityMeasure_sharpTargetMeasure m,
    sharpSourceMeasure_absolutelyContinuous m, sharpTargetMeasure_absolutelyContinuous m,
    hasFiniteMoment_sharpSourceMeasure m, hasFiniteMoment_sharpTargetMeasure m,
    isOptimalCoupling_sharpOptimalPlan m, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using
    dimH_support_sharpOptimalPlan m

end Dimension

end Papers.arxiv_2606_15249
