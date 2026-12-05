module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ben Taher, K. Schmüdgen, E. H.
   Zerouali, "The Quaternionic Moment Problem", arXiv:2608.00188,
   https://arxiv.org/abs/2608.00188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.AdaptedChoquet
public import PaperLib.Probability.Moments.RichterTchakaloff
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2608_00188.QuatPrelims

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Adapted Spaces and Quaternionic Moment Functionals

Formalization of Section 3 (`\label{secadapted}`, lines 379–634, omitting `\label{defn3.3}` in
`Papers.arxiv-2608.00188.QuatPrelims`) of `TheQuaternionicMP.tex`, together with the ambient-`ℍ`
restriction descent machinery needed for polynomial spaces on closed sets `K ⊆ ℍ`.

## Main declarations

- `Papers.arxiv_2608_00188.instMeasurableSpaceQuaternion`,
  `Papers.arxiv_2608_00188.instBorelSpaceQuaternion`: scoped Borel measurable space on `ℍ`.
- `Papers.arxiv_2608_00188.restrictQuatMap`, `Papers.arxiv_2608_00188.restrictRealMap`,
  `Papers.arxiv_2608_00188.restrictQuatSubmodule`: restriction maps and subspaces on `K ⊆ ℍ`.
- `Papers.arxiv_2608_00188.posHerCone`, `Papers.arxiv_2608_00188.quatPosConeOn`:
  nonnegative hermitian cones `E(K)_+` on `C(K, ℍ)` and `C(ℍ, ℍ)` (`L472–475`).
- `Papers.arxiv_2608_00188.IsQuatMomentFunctional`,
  `Papers.arxiv_2608_00188.IsQuatKMomentFun`: quaternionic `K`-moment functionals.
- `Papers.arxiv_2608_00188.isQuatMomentFunctional_of_herPart`,
  `Papers.arxiv_2608_00188.isQuatMomentFunctional_of_herRestriction`: extension from
  `E_{\mathrm{her}}` to `E`.
- `Papers.arxiv_2608_00188.exists_regular_finiteAtomic_quatMomentFunctional`,
  `Papers.arxiv_2608_00188.exists_regular_finiteAtomic_quatKMomentFun`: quaternionic
  Richter–Tchakaloff theorems.
- `Papers.arxiv_2608_00188.isQuatMomentFunctional_tfae`,
  `Papers.arxiv_2608_00188.exists_quatAmbientMoment_tfae_of_adapted`: quaternionic Choquet
  theorem and ambient-`ℍ` restriction descent.

## Source correspondence

Formalizes Section 3 (`\label{secadapted}`, lines 379–634, omitting `\label{defn3.3}` in
`QuatPrelims.lean`) of `TheQuaternionicMP.tex` (`arXiv:2608.00188`),
reusing `MeasureTheory.IsAdaptedSubspace`, `MeasureTheory.isAdaptedMomentFunctional_tfae`, and
`Quadrature.exists_regular_finiteAtomic_eq_integral`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Quaternion

namespace Papers.arxiv_2608_00188

/-! ### Borel structure on `ℍ`, restriction homomorphisms, and cones `E(K)_+` -/

section RestrictionAndCones

/-- Scoped Borel measurable space structure on `ℍ := Quaternion ℝ`. -/
scoped instance instMeasurableSpaceQuaternion : MeasurableSpace ℍ := borel ℍ

/-- Scoped Borel-space compatibility on `ℍ := Quaternion ℝ`. -/
scoped instance instBorelSpaceQuaternion : BorelSpace ℍ := ⟨rfl⟩

/-- Restriction `ℝ`-algebra homomorphism `C(ℍ, ℍ) →ₐ[ℝ] C(K, ℍ)` onto a subset `K : Set ℍ`. -/
def restrictQuatMap (K : Set ℍ) : C(ℍ, ℍ) →ₐ[ℝ] C(K, ℍ) where
  toFun f := f.restrict K
  map_one' := ContinuousMap.ext fun _ ↦ rfl
  map_mul' _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_zero' := ContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl
  commutes' _ := ContinuousMap.ext fun _ ↦ rfl

lemma restrictQuatMap_def (K : Set ℍ) (f : C(ℍ, ℍ)) :
    restrictQuatMap K f = f.restrict K := by rfl

@[simp, grind =]
theorem restrictQuatMap_apply (K : Set ℍ) (f : C(ℍ, ℍ)) (x : K) :
    restrictQuatMap K f x = f x.1 := by rfl

@[simp]
theorem star_restrictQuatMap (K : Set ℍ) (f : C(ℍ, ℍ)) :
    star (restrictQuatMap K f) = restrictQuatMap K (star f) :=
  ContinuousMap.ext fun _ ↦ rfl

/-- Restriction `ℝ`-algebra homomorphism `C(ℍ, ℝ) →ₐ[ℝ] C(K, ℝ)` onto a subset `K : Set ℍ`. -/
def restrictRealMap (K : Set ℍ) : C(ℍ, ℝ) →ₐ[ℝ] C(K, ℝ) where
  toFun f := f.restrict K
  map_one' := ContinuousMap.ext fun _ ↦ rfl
  map_mul' _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_zero' := ContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl
  commutes' _ := ContinuousMap.ext fun _ ↦ rfl

lemma restrictRealMap_def (K : Set ℍ) (f : C(ℍ, ℝ)) :
    restrictRealMap K f = f.restrict K := by rfl

@[simp, grind =]
theorem restrictRealMap_apply (K : Set ℍ) (f : C(ℍ, ℝ)) (x : K) :
    restrictRealMap K f x = f x.1 := by rfl

theorem restrictQuatMap_toQuatCMap (K : Set ℍ) (g : C(ℍ, ℝ)) :
    restrictQuatMap K (toQuatCMap g) = toQuatCMap (restrictRealMap K g) :=
  ContinuousMap.ext fun _ ↦ by simp

/-- Restriction `E\lceil_K` of a subspace `E ⊆ C(ℍ, ℍ)` to `C(K, ℍ)`. -/
def restrictQuatSubmodule (K : Set ℍ) (E : Submodule ℝ C(ℍ, ℍ)) : Submodule ℝ C(K, ℍ) :=
  E.map (restrictQuatMap K).toLinearMap

lemma restrictQuatSubmodule_def (K : Set ℍ) (E : Submodule ℝ C(ℍ, ℍ)) :
    restrictQuatSubmodule K E = E.map (restrictQuatMap K).toLinearMap := by rfl

@[simp, grind =]
theorem mem_restrictQuatSubmodule_iff {K : Set ℍ} {E : Submodule ℝ C(ℍ, ℍ)} {f : C(K, ℍ)} :
    f ∈ restrictQuatSubmodule K E ↔ ∃ g ∈ E, restrictQuatMap K g = f :=
  Submodule.mem_map

theorem IsStarInvariant.restrict {K : Set ℍ} {E : Submodule ℝ C(ℍ, ℍ)}
    (hE : IsStarInvariant E) : IsStarInvariant (restrictQuatSubmodule K E) := by
  rw [isStarInvariant_iff]
  rintro _ ⟨f, hf, rfl⟩
  change star (restrictQuatMap K f) ∈ restrictQuatSubmodule K E
  rw [star_restrictQuatMap]
  exact mem_restrictQuatSubmodule_iff.mpr ⟨star f, hE.star_mem hf, rfl⟩

theorem IsTwoSidedHSubspace.restrict {K : Set ℍ} {E : Submodule ℝ C(ℍ, ℍ)}
    (hE : IsTwoSidedHSubspace E) : IsTwoSidedHSubspace (restrictQuatSubmodule K E) := by
  rw [isTwoSidedHSubspace_iff]
  rintro a b _ ⟨f, hf, rfl⟩
  refine mem_restrictQuatSubmodule_iff.mpr
    ⟨ContinuousMap.const ℍ a * f * ContinuousMap.const ℍ b,
      hE.const_mul_mul_const_mem a b hf, ContinuousMap.ext fun _ ↦ rfl⟩

theorem hermitianPart_restrictQuatSubmodule {K : Set ℍ} {E : Submodule ℝ C(ℍ, ℍ)}
    (hE : IsStarInvariant E) :
    hermitianPart (restrictQuatSubmodule K E) =
      (hermitianPart E).map (restrictRealMap K).toLinearMap := by
  ext h
  rw [mem_hermitianPart_iff, mem_restrictQuatSubmodule_iff, Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, hfk⟩
    refine ⟨reCoordCMap f, reCoordCMap_mem_hermitianPart hE hf, ContinuousMap.ext fun x ↦ ?_⟩
    have hx := DFunLike.congr_fun hfk x
    simp only [restrictQuatMap_apply, toQuatCMap_apply] at hx
    simp [hx]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨toQuatCMap g, toQuatCMap_mem_of_mem_hermitianPart hg,
      restrictQuatMap_toQuatCMap K g⟩

/-- The nonnegative cone `E(K)_+` inside `C(K, ℝ)` for `E ⊆ C(K, ℍ)` (`L472–475`). -/
def posHerCone (K : Set ℍ) (E : Submodule ℝ C(K, ℍ)) : PointedCone ℝ C(K, ℝ) where
  carrier := { g ∈ hermitianPart E | ∀ x : K, 0 ≤ g x }
  add_mem' := by
    rintro g₁ g₂ ⟨hg₁, hnn₁⟩ ⟨hg₂, hnn₂⟩
    exact ⟨(hermitianPart E).add_mem hg₁ hg₂, fun x ↦ add_nonneg (hnn₁ x) (hnn₂ x)⟩
  zero_mem' := ⟨(hermitianPart E).zero_mem, fun _ ↦ le_rfl⟩
  smul_mem' c _ hg :=
    ⟨(hermitianPart E).smul_mem (c : ℝ) hg.1, fun x ↦ mul_nonneg c.2 (hg.2 x)⟩

theorem posHerCone_def (K : Set ℍ) (E : Submodule ℝ C(K, ℍ)) :
    (posHerCone K E : Set C(K, ℝ)) = { g ∈ hermitianPart E | ∀ x : K, 0 ≤ g x } := by
  ext g
  rfl

@[simp, grind =]
theorem mem_posHerCone_iff {K : Set ℍ} {E : Submodule ℝ C(K, ℍ)} {g : C(K, ℝ)} :
    g ∈ posHerCone K E ↔ g ∈ hermitianPart E ∧ ∀ x : K, 0 ≤ g x :=
  Iff.rfl

theorem mem_adaptedPosCone_hermitianPart_iff {K : Set ℍ} {E : Submodule ℝ C(K, ℍ)}
    {g : hermitianPart E} :
    g ∈ adaptedPosCone (hermitianPart E) ↔ g.1 ∈ posHerCone K E :=
  ⟨fun hg ↦ ⟨g.2, fun x ↦ (mem_adaptedPosCone_iff.mp hg) x⟩,
    fun hg ↦ mem_adaptedPosCone_iff.mpr (mem_posHerCone_iff.mp hg).2⟩

/-- The nonnegative cone `E(K)_+` inside `C(ℍ, ℝ)` for `E ⊆ C(ℍ, ℍ)` (`L472–475`). -/
def quatPosConeOn (K : Set ℍ) (E : Submodule ℝ C(ℍ, ℍ)) : PointedCone ℝ C(ℍ, ℝ) where
  carrier := { g ∈ hermitianPart E | ∀ q ∈ K, 0 ≤ g q }
  add_mem' := by
    rintro g₁ g₂ ⟨hg₁, hnn₁⟩ ⟨hg₂, hnn₂⟩
    exact ⟨(hermitianPart E).add_mem hg₁ hg₂, fun q hq ↦ add_nonneg (hnn₁ q hq) (hnn₂ q hq)⟩
  zero_mem' := ⟨(hermitianPart E).zero_mem, fun _ _ ↦ le_rfl⟩
  smul_mem' c _ hg :=
    ⟨(hermitianPart E).smul_mem (c : ℝ) hg.1, fun q hq ↦ mul_nonneg c.2 (hg.2 q hq)⟩

theorem quatPosConeOn_def (K : Set ℍ) (E : Submodule ℝ C(ℍ, ℍ)) :
    (quatPosConeOn K E : Set C(ℍ, ℝ)) = { g ∈ hermitianPart E | ∀ q ∈ K, 0 ≤ g q } := by
  ext g
  rfl

@[simp, grind =]
theorem mem_quatPosConeOn_iff {K : Set ℍ} {E : Submodule ℝ C(ℍ, ℍ)} {g : C(ℍ, ℝ)} :
    g ∈ quatPosConeOn K E ↔ g ∈ hermitianPart E ∧ ∀ q ∈ K, 0 ≤ g q :=
  Iff.rfl

end RestrictionAndCones

/-! ### Quaternionic Bochner integration and regular measures on closed `K ⊆ ℍ` -/

section MeasureBridge

private def coeQuatCLM : ℝ →L[ℝ] ℍ :=
  { toLinearMap := Algebra.linearMap ℝ ℍ
    cont := Quaternion.continuous_coe }

private def reQuatCLM : ℍ →L[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_re

private lemma integrable_coe_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} : Integrable (fun x ↦ (g x : ℍ)) μ ↔ Integrable g μ :=
  ⟨fun hg ↦ reQuatCLM.integrable_comp hg, fun hg ↦ coeQuatCLM.integrable_comp hg⟩

private lemma integral_coe_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : Integrable g μ) :
    ∫ x, (g x : ℍ) ∂μ = ((∫ x, g x ∂μ : ℝ) : ℍ) :=
  coeQuatCLM.integral_comp_comm hg

private lemma integrable_toQuatCMap_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {g : C(X, ℝ)} :
    Integrable (toQuatCMap g) μ ↔ Integrable g μ := by
  have hfun : (toQuatCMap g : X → ℍ) = fun x ↦ (g x : ℍ) := funext fun x ↦ toQuatCMap_apply g x
  rw [hfun, integrable_coe_iff]

private lemma integral_toQuatCMap_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {g : C(X, ℝ)} (hg : Integrable g μ) :
    ∫ x, (toQuatCMap g) x ∂μ = ((∫ x, g x ∂μ : ℝ) : ℍ) := by
  simp_rw [toQuatCMap_apply]
  exact integral_coe_eq hg

private lemma integral_sum_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (x : Fin n → X) {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j)
    {f : X → E} (hf_sm : StronglyMeasurable f) :
    ∫ t, f t ∂(∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)) = ∑ j, c j • f (x j) := by
  let μj : Fin n → Measure X := fun j ↦ ENNReal.ofReal (c j) • Measure.dirac (x j)
  have hint : ∀ s : Finset (Fin n), Integrable f (∑ j ∈ s, μj j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure ih
  have hsum : ∀ s : Finset (Fin n),
      ∫ t, f t ∂(∑ j ∈ s, μj j) = ∑ j ∈ s, c j • f (x j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_int : Integrable f (μj a) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure ha_int (hint s), ih]
      congr 1
      dsimp [μj]
      rw [integral_smul_measure, integral_dirac' f (x a) hf_sm, ENNReal.toReal_ofReal (hc a)]
  exact hsum Finset.univ

/-- Equivalence between `μ.support ⊆ K` and `μ Kᶜ = 0` for a regular measure and a closed set. -/
theorem regular_support_subset_iff_compl_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {K : Set X} (hK : IsClosed K) {μ : Measure X} [μ.Regular] :
    μ.support ⊆ K ↔ μ Kᶜ = 0 := by
  constructor
  · intro hsupp
    exact measure_mono_null (Set.compl_subset_compl.mpr hsupp)
      Measure.measure_compl_support_of_regular
  · intro hcompl
    exact Measure.support_subset_of_isClosed hK (mem_ae_iff.mpr hcompl)

/-- Pushing forward a regular Borel measure on a closed `K ⊆ ℍ` yields a regular measure on
`ℍ`. -/
theorem regular_map_subtypeVal {K : Set ℍ} (hK : IsClosed K) {μ : Measure K}
    (hμ : μ.Regular) : (μ.map Subtype.val).Regular := by
  have : IsFiniteMeasureOnCompacts (μ.map Subtype.val) := by
    refine ⟨fun C hC ↦ ?_⟩
    rw [Measure.map_apply continuous_subtype_val.measurable hC.measurableSet]
    exact (hK.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μ.map Subtype.val)

/-- Pushing forward a Borel measure on a closed `K ⊆ ℍ` produces a measure supported in `K`. -/
theorem support_map_subtypeVal_subset {K : Set ℍ} (hK : IsClosed K) {μ : Measure K}
    (hμ : μ.Regular) : (μ.map Subtype.val).support ⊆ K := by
  have : (μ.map Subtype.val).Regular := regular_map_subtypeVal hK hμ
  rw [regular_support_subset_iff_compl_eq_zero hK,
    Measure.map_apply continuous_subtype_val.measurable hK.isOpen_compl.measurableSet]
  have hpre : (Subtype.val ⁻¹' Kᶜ : Set K) = ∅ := by
    ext x
    simp
  simp [hpre]

/-- Pulling back a regular Borel measure on `ℍ` to a closed `K ⊆ ℍ` via `comap Subtype.val`
produces a regular Borel measure on `K`. -/
theorem regular_comap_subtypeVal {K : Set ℍ} (hK : IsClosed K) {μ : Measure ℍ}
    (hμ : μ.Regular) : (μ.comap (Subtype.val : K → ℍ)).Regular := by
  have : SigmaCompactSpace K := hK.sigmaCompactSpace
  have hemb : MeasurableEmbedding (Subtype.val : K → ℍ) :=
    hK.isClosedEmbedding_subtypeVal.measurableEmbedding
  have : IsLocallyFiniteMeasure (μ.comap (Subtype.val : K → ℍ)) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, hUc, hxU⟩ := exists_compact_mem_nhds x.1
    refine ⟨Subtype.val ⁻¹' U, continuousAt_subtype_val.preimage_mem_nhds hxU, ?_⟩
    calc (μ.comap (Subtype.val : K → ℍ)) (Subtype.val ⁻¹' U)
        ≤ μ U := by
          rw [Measure.comap_apply _ hemb.injective hemb.measurableSet_image' _
            (hUc.measurableSet.preimage continuous_subtype_val.measurable)]
          exact measure_mono (Set.image_preimage_subset _ _)
      _ < ⊤ := hUc.measure_lt_top
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure
    (μ.comap (Subtype.val : K → ℍ))

/-- A regular measure on `ℍ` supported in closed `K` equals the pushforward of its pullback to
`K`. -/
theorem map_comap_subtypeVal_eq {K : Set ℍ} (hK : IsClosed K) {μ : Measure ℍ}
    (hμ : μ.Regular) (hsupp : μ.support ⊆ K) :
    (μ.comap (Subtype.val : K → ℍ)).map Subtype.val = μ := by
  have hemb : MeasurableEmbedding (Subtype.val : K → ℍ) :=
    hK.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hcompl : μ Kᶜ = 0 := (regular_support_subset_iff_compl_eq_zero hK).mp hsupp
  rw [hemb.map_comap, Subtype.range_val, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)]

private lemma integrable_map_subtypeVal_iff {K : Set ℍ} {μ : Measure K}
    {E : Type*} [NormedAddCommGroup E] (f : C(ℍ, E)) :
    Integrable (f.restrict K) μ ↔ Integrable f (μ.map Subtype.val) :=
  (integrable_map_measure f.continuous.aestronglyMeasurable
    continuous_subtype_val.aemeasurable).symm

private lemma integral_map_subtypeVal {K : Set ℍ} {μ : Measure K}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : C(ℍ, E)) :
    ∫ q : ℍ, f q ∂(μ.map Subtype.val) = ∫ x : K, f x.1 ∂μ :=
  integral_map continuous_subtype_val.aemeasurable f.continuous.aestronglyMeasurable

end MeasureBridge

/-! ### Quaternionic `K`-moment functionals & `\label{extensionherHH}` -/

section QuatMomentAndExtension

/-- A quaternionic `K`-moment functional on a subspace `E ⊆ C(K, ℍ)`:
`L : E →ₗ[ℝ] ℍ` is represented by a regular Borel measure `μ` on `K`. -/
def IsQuatMomentFunctional (K : Set ℍ) (E : Submodule ℝ C(K, ℍ)) (L : E →ₗ[ℝ] ℍ)
    (μ : Measure K) : Prop :=
  μ.Regular ∧ ∀ f : E, Integrable f.1 μ ∧ L f = ∫ x : K, f.1 x ∂μ

theorem isQuatMomentFunctional_def (K : Set ℍ) (E : Submodule ℝ C(K, ℍ)) (L : E →ₗ[ℝ] ℍ)
    (μ : Measure K) :
    IsQuatMomentFunctional K E L μ ↔
      μ.Regular ∧ ∀ f : E, Integrable f.1 μ ∧ L f = ∫ x : K, f.1 x ∂μ :=
  Iff.rfl

@[simp, grind =]
theorem isQuatMomentFunctional_iff {K : Set ℍ} {E : Submodule ℝ C(K, ℍ)} {L : E →ₗ[ℝ] ℍ}
    {μ : Measure K} :
    IsQuatMomentFunctional K E L μ ↔
      μ.Regular ∧ ∀ f : E, Integrable f.1 μ ∧ L f = ∫ x : K, f.1 x ∂μ :=
  Iff.rfl

/-- Ambient-`ℍ` quaternionic `K`-moment functional on `E ⊆ C(ℍ, ℍ)`: `L` is represented by a
regular Borel measure `μ` on `ℍ` with `μ.support ⊆ K`. -/
def IsQuatKMomentFun (K : Set ℍ) (E : Submodule ℝ C(ℍ, ℍ)) (L : E →ₗ[ℝ] ℍ)
    (μ : Measure ℍ) : Prop :=
  μ.Regular ∧ μ.support ⊆ K ∧ ∀ f : E, Integrable f.1 μ ∧ L f = ∫ q : ℍ, f.1 q ∂μ

theorem isQuatKMomentFun_def (K : Set ℍ) (E : Submodule ℝ C(ℍ, ℍ)) (L : E →ₗ[ℝ] ℍ)
    (μ : Measure ℍ) :
    IsQuatKMomentFun K E L μ ↔
      μ.Regular ∧ μ.support ⊆ K ∧ ∀ f : E, Integrable f.1 μ ∧ L f = ∫ q : ℍ, f.1 q ∂μ :=
  Iff.rfl

@[simp, grind =]
theorem isQuatKMomentFun_iff {K : Set ℍ} {E : Submodule ℝ C(ℍ, ℍ)} {L : E →ₗ[ℝ] ℍ}
    {μ : Measure ℍ} :
    IsQuatKMomentFun K E L μ ↔
      μ.Regular ∧ μ.support ⊆ K ∧ ∀ f : E, Integrable f.1 μ ∧ L f = ∫ q : ℍ, f.1 q ∂μ :=
  Iff.rfl

private lemma integrable_and_integral_eq_of_herPart {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (E : Submodule ℝ C(X, ℍ))
    (hE_star : IsStarInvariant E) (hE_two : IsTwoSidedHSubspace E)
    (L : E →ₗ[ℝ] ℍ) (hL : IsHLinearOnSubspace hE_two L) (μ : Measure X)
    (h_her : ∀ g : hermitianPart E, Integrable g.1 μ ∧
      L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ =
        ∫ x : X, (g.1 x : ℍ) ∂μ) :
    ∀ f : E, Integrable f.1 μ ∧ L f = ∫ x : X, f.1 x ∂μ := by
  intro f
  obtain ⟨h0, h1, h2, h3⟩ := herPart_mem_hermitianPart hE_star hE_two f.2
  set f0 : hermitianPart E := ⟨herPartZero f.1, h0⟩
  set f1 : hermitianPart E := ⟨herPartOne f.1, h1⟩
  set f2 : hermitianPart E := ⟨herPartTwo f.1, h2⟩
  set f3 : hermitianPart E := ⟨herPartThree f.1, h3⟩
  have hint0 : Integrable (fun x : X ↦ (f0.1 x : ℍ)) μ := integrable_coe_iff.mpr (h_her f0).1
  have hint1 : Integrable (fun x : X ↦ qI * (f1.1 x : ℍ)) μ :=
    (integrable_coe_iff.mpr (h_her f1).1).const_mul qI
  have hint2 : Integrable (fun x : X ↦ qJ * (f2.1 x : ℍ)) μ :=
    (integrable_coe_iff.mpr (h_her f2).1).const_mul qJ
  have hint3 : Integrable (fun x : X ↦ qK * (f3.1 x : ℍ)) μ :=
    (integrable_coe_iff.mpr (h_her f3).1).const_mul qK
  have hint01 : Integrable (fun x : X ↦ (f0.1 x : ℍ) + qI * (f1.1 x : ℍ)) μ :=
    hint0.add hint1
  have hint012 : Integrable (fun x : X ↦
      (f0.1 x : ℍ) + qI * (f1.1 x : ℍ) + qJ * (f2.1 x : ℍ)) μ :=
    hint01.add hint2
  have hdecomp : ∀ x : X,
      f.1 x = (f0.1 x : ℍ) + qI * (f1.1 x : ℍ) + qJ * (f2.1 x : ℍ) + qK * (f3.1 x : ℍ) :=
    fun x ↦ by simpa [f0, f1, f2, f3] using DFunLike.congr_fun (eq_sum_herParts f.1) x
  have hint_f : Integrable f.1 μ :=
    (hint012.add hint3).congr (Eventually.of_forall fun x ↦ (hdecomp x).symm)
  refine ⟨hint_f, ?_⟩
  let g0 : E := ⟨toQuatCMap f0.1, toQuatCMap_mem_of_mem_hermitianPart f0.2⟩
  let g1 : E := ⟨toQuatCMap f1.1, toQuatCMap_mem_of_mem_hermitianPart f1.2⟩
  let g2 : E := ⟨toQuatCMap f2.1, toQuatCMap_mem_of_mem_hermitianPart f2.2⟩
  let g3 : E := ⟨toQuatCMap f3.1, toQuatCMap_mem_of_mem_hermitianPart f3.2⟩
  have hf_eq : f = g0 +
      ⟨ContinuousMap.const X qI * g1.1, hE_two.const_mul_mem qI g1.2⟩ +
      ⟨ContinuousMap.const X qJ * g2.1, hE_two.const_mul_mem qJ g2.2⟩ +
      ⟨ContinuousMap.const X qK * g3.1, hE_two.const_mul_mem qK g3.2⟩ :=
    Subtype.ext (eq_sum_herParts f.1)
  have hL_eq : L f = L g0 + qI * L g1 + qJ * L g2 + qK * L g3 := by
    conv_lhs => rw [hf_eq, map_add, map_add, map_add]
    rw [hL.map_const_mul qI g1, hL.map_const_mul qJ g2, hL.map_const_mul qK g3]
  have hsum_int :
      ∫ x : X, (f0.1 x : ℍ) ∂μ + qI * ∫ x : X, (f1.1 x : ℍ) ∂μ +
          qJ * ∫ x : X, (f2.1 x : ℍ) ∂μ + qK * ∫ x : X, (f3.1 x : ℍ) ∂μ =
        ∫ x : X, f.1 x ∂μ := by
    rw [← integral_const_mul_of_integrable (integrable_coe_iff.mpr (h_her f1).1),
      ← integral_const_mul_of_integrable (integrable_coe_iff.mpr (h_her f2).1),
      ← integral_const_mul_of_integrable (integrable_coe_iff.mpr (h_her f3).1),
      ← integral_add hint0 hint1,
      ← integral_add hint01 hint2,
      ← integral_add hint012 hint3]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (hdecomp x).symm)
  rw [hL_eq, (h_her f0).2, (h_her f1).2, (h_her f2).2, (h_her f3).2, hsum_int]

/-- Proposition `\label{extensionherHH}`: if a regular Borel measure `μ` on closed `K ⊆ ℍ`
represents a `∗`-invariant, two-sided `ℍ`-linear functional `L` on `E_{\mathrm{her}}`, then `μ`
represents `L` on all of `E`. -/
theorem isQuatMomentFunctional_of_herPart {K : Set ℍ} (E : Submodule ℝ C(K, ℍ))
    (hE_star : IsStarInvariant E) (hE_two : IsTwoSidedHSubspace E)
    (L : E →ₗ[ℝ] ℍ) (hL : IsHLinearOnSubspace hE_two L)
    (μ : Measure K) (hμ : μ.Regular)
    (h_her : ∀ g : hermitianPart E, Integrable g.1 μ ∧
      L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ =
        ∫ x : K, (g.1 x : ℍ) ∂μ) :
    IsQuatMomentFunctional K E L μ :=
  ⟨hμ, integrable_and_integral_eq_of_herPart E hE_star hE_two L hL μ h_her⟩

/-- Real-restriction variant of `isQuatMomentFunctional_of_herPart`, bridging directly to
`MeasureTheory.IsAdaptedMomentFunctional`. -/
theorem isQuatMomentFunctional_of_herRestriction {K : Set ℍ} (E : Submodule ℝ C(K, ℍ))
    (hE_star : IsStarInvariant E) (hE_two : IsTwoSidedHSubspace E)
    (L : E →ₗ[ℝ] ℍ) (hL : IsHLinearOnSubspace hE_two L)
    (hreal : ∀ g : hermitianPart E,
      IsRealQuat (L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩))
    (μ : Measure K) (hμ : IsAdaptedMomentFunctional (hermitianPart E) (herRestriction L) μ) :
    IsQuatMomentFunctional K E L μ := by
  rw [isAdaptedMomentFunctional_iff] at hμ
  refine isQuatMomentFunctional_of_herPart E hE_star hE_two L hL μ hμ.1 fun g ↦ ?_
  obtain ⟨hg_int, hg_eq⟩ := hμ.2 g
  refine ⟨hg_int, ?_⟩
  have hcoe : L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ =
      ((herRestriction L g : ℝ) : ℍ) := by
    rw [herRestriction_apply]
    exact isRealQuat_iff_eq_coe.mp (hreal g)
  rw [hcoe, hg_eq, integral_coe_eq hg_int]

/-- Equivalence between a `K`-moment functional representation on `E₀\lceil_K` by `μK : Measure K`
and an ambient `K`-moment representation on `E₀` by `μK.map Subtype.val : Measure ℍ`. -/
theorem isQuatKMomentFun_map_subtypeVal_iff {K : Set ℍ} (hK : IsClosed K)
    (E₀ : Submodule ℝ C(ℍ, ℍ)) (L₀ : E₀ →ₗ[ℝ] ℍ)
    (L_K : restrictQuatSubmodule K E₀ →ₗ[ℝ] ℍ)
    (hcomp : ∀ f : E₀,
      L_K ⟨restrictQuatMap K f.1, mem_restrictQuatSubmodule_iff.mpr ⟨f.1, f.2, rfl⟩⟩ = L₀ f)
    (μK : Measure K) :
    IsQuatMomentFunctional K (restrictQuatSubmodule K E₀) L_K μK ↔
      IsQuatKMomentFun K E₀ L₀ (μK.map Subtype.val) := by
  constructor
  · intro hμK
    rw [isQuatMomentFunctional_iff] at hμK
    refine ⟨regular_map_subtypeVal hK hμK.1, support_map_subtypeVal_subset hK hμK.1, fun f ↦ ?_⟩
    obtain ⟨hπ_int, hπ_eq⟩ :=
      hμK.2 ⟨restrictQuatMap K f.1, mem_restrictQuatSubmodule_iff.mpr ⟨f.1, f.2, rfl⟩⟩
    refine ⟨(integrable_map_subtypeVal_iff f.1).mp hπ_int, ?_⟩
    rw [← hcomp f, hπ_eq]
    exact (integral_map_subtypeVal f.1).symm
  · intro hμH
    rw [isQuatKMomentFun_iff] at hμH
    have : SigmaCompactSpace K := hK.sigmaCompactSpace
    have : (μK.map Subtype.val).Regular := hμH.1
    have : IsLocallyFiniteMeasure μK := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨U, hUc, hxU⟩ := exists_compact_mem_nhds x.1
      refine ⟨Subtype.val ⁻¹' U, continuousAt_subtype_val.preimage_mem_nhds hxU, ?_⟩
      rw [← Measure.map_apply continuous_subtype_val.measurable hUc.measurableSet]
      exact hUc.measure_lt_top
    have hreg : μK.Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μK
    refine ⟨hreg, fun ⟨fK, hfK⟩ ↦ ?_⟩
    obtain ⟨f, hf, hfeq⟩ := mem_restrictQuatSubmodule_iff.mp hfK
    obtain ⟨hf_int, hf_eq⟩ := hμH.2.2 ⟨f, hf⟩
    have hfK_int : Integrable fK μK := by
      rw [← hfeq]
      exact (integrable_map_subtypeVal_iff f).mpr hf_int
    refine ⟨hfK_int, ?_⟩
    have hsub : (⟨fK, hfK⟩ : restrictQuatSubmodule K E₀) =
        ⟨restrictQuatMap K f, mem_restrictQuatSubmodule_iff.mpr ⟨f, hf, rfl⟩⟩ :=
      Subtype.ext hfeq.symm
    rw [hsub, hcomp ⟨f, hf⟩, hf_eq, integral_map_subtypeVal f]
    simp only [restrictQuatMap_apply]

end QuatMomentAndExtension

/-! ### Quaternionic Richter–Tchakaloff theorem -/

section QuatRichterTchakaloff

private def hermitianToSubspace {X : Type*} [TopologicalSpace X] (E : Submodule ℝ C(X, ℍ)) :
    hermitianPart E →ₗ[ℝ] E where
  toFun g := ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ by simp)

private lemma hermitianToSubspace_injective {X : Type*} [TopologicalSpace X]
    (E : Submodule ℝ C(X, ℍ)) : Function.Injective (hermitianToSubspace E) := by
  intro g₁ g₂ h
  apply Subtype.ext
  exact toQuatCMap_injective (congrArg Subtype.val h)

/-- **Quaternionic Richter–Tchakaloff Theorem** (`\label{richter}`, lines 557–583): if `E ⊆ C(K, ℍ)`
is finite-dimensional over `ℝ`, `∗`-invariant, and two-sided `ℍ`-linear, then every `K`-moment
functional `L` on `E` admits a finite atomic representing measure `ν = ∑ j, c j • δ_{x j}` on `K`
with `c j > 0` and `n ≤ Module.finrank ℝ (hermitianPart E)`. -/
theorem exists_regular_finiteAtomic_quatMomentFunctional {K : Set ℍ}
    (E : Submodule ℝ C(K, ℍ)) [FiniteDimensional ℝ E]
    (hE_star : IsStarInvariant E) (hE_two : IsTwoSidedHSubspace E)
    (L : E →ₗ[ℝ] ℍ) (hL : IsHLinearOnSubspace hE_two L)
    (μ : Measure K) (hμ : IsQuatMomentFunctional K E L μ) :
    ∃ (n : ℕ) (x : Fin n → K) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ (hermitianPart E) ∧ (∀ j, 0 < c j) ∧
        let ν : Measure K := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
        IsQuatMomentFunctional K E L ν ∧ IsFiniteMeasure ν ∧
          ∀ f : E, L f = ∑ j, c j • f.1 (x j) := by
  have : FiniteDimensional ℝ (hermitianPart E) :=
    FiniteDimensional.of_injective (hermitianToSubspace E) (hermitianToSubspace_injective E)
  rw [isQuatMomentFunctional_iff] at hμ
  have hher_int : ∀ g : hermitianPart E, Integrable g.1 μ := fun g ↦
    integrable_toQuatCMap_iff.mp (hμ.2 ⟨toQuatCMap g.1,
      toQuatCMap_mem_of_mem_hermitianPart g.2⟩).1
  obtain ⟨n, x, c, hn, hc, hreg, hfin, hrep⟩ :=
    Quadrature.exists_regular_finiteAtomic_eq_integral μ (hermitianPart E) hher_int
  let ν : Measure K := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
  have hν_quat : IsQuatMomentFunctional K E L ν := by
    refine isQuatMomentFunctional_of_herPart E hE_star hE_two L hL ν hreg fun g ↦ ?_
    obtain ⟨hg_ν_int, hg_eq, _⟩ := hrep g
    refine ⟨hg_ν_int, ?_⟩
    have hL_g := (hμ.2 ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩).2
    rw [hL_g, integral_toQuatCMap_eq (hher_int g), hg_eq, ← integral_coe_eq hg_ν_int]
  refine ⟨n, x, c, hn, hc, hν_quat, hfin, fun f ↦ ?_⟩
  rw [(hν_quat.2 f).2]
  exact integral_sum_dirac x (fun j ↦ (hc j).le) f.1.continuous.stronglyMeasurable

/-- Ambient-`ℍ` form of the Quaternionic Richter–Tchakaloff Theorem: every
finite-dimensional ambient `K`-moment functional `L₀ : E₀ →ₗ[ℝ] ℍ` is represented by a finite
atomic regular measure `ν = ∑ j, c j • δ_{x j}` on `ℍ` with `x j ∈ K`, `c j > 0`, and
`n ≤ Module.finrank ℝ (hermitianPart E₀)`. -/
theorem exists_regular_finiteAtomic_quatKMomentFun {K : Set ℍ} (hK : IsClosed K)
    (E₀ : Submodule ℝ C(ℍ, ℍ)) [FiniteDimensional ℝ E₀]
    (hE₀_star : IsStarInvariant E₀) (hE₀_two : IsTwoSidedHSubspace E₀)
    (L₀ : E₀ →ₗ[ℝ] ℍ) (hL₀ : IsHLinearOnSubspace hE₀_two L₀)
    (μ : Measure ℍ) (hμ : IsQuatKMomentFun K E₀ L₀ μ) :
    ∃ (n : ℕ) (x : Fin n → ℍ) (c : Fin n → ℝ),
      n ≤ Module.finrank ℝ (hermitianPart E₀) ∧ (∀ j, x j ∈ K) ∧ (∀ j, 0 < c j) ∧
        let ν : Measure ℍ := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
        IsQuatKMomentFun K E₀ L₀ ν ∧ IsFiniteMeasure ν ∧
          ∀ f : E₀, L₀ f = ∑ j, c j • f.1 (x j) := by
  have : FiniteDimensional ℝ (hermitianPart E₀) :=
    FiniteDimensional.of_injective (hermitianToSubspace E₀) (hermitianToSubspace_injective E₀)
  rw [isQuatKMomentFun_iff] at hμ
  have : μ.Regular := hμ.1
  have hher_int : ∀ g : hermitianPart E₀, Integrable g.1 μ := fun g ↦
    integrable_toQuatCMap_iff.mp (hμ.2.2 ⟨toQuatCMap g.1,
      toQuatCMap_mem_of_mem_hermitianPart g.2⟩).1
  have hsupp : μ Kᶜ = 0 := (regular_support_subset_iff_compl_eq_zero hK).mp hμ.2.1
  obtain ⟨n, x, c, hn, hxK, hc, hreg, hfin, hsuppν, hrep⟩ :=
    Quadrature.exists_regular_finiteAtomic_eq_integral_of_support μ (hermitianPart E₀)
      hsupp hher_int
  let ν : Measure ℍ := ∑ j, ENNReal.ofReal (c j) • Measure.dirac (x j)
  have : ν.Regular := hreg
  have hν_supp : ν.support ⊆ K := (regular_support_subset_iff_compl_eq_zero hK).mpr hsuppν
  have hint_all : ∀ f : E₀, Integrable f.1 ν ∧ L₀ f = ∫ q : ℍ, f.1 q ∂ν := by
    refine integrable_and_integral_eq_of_herPart E₀ hE₀_star hE₀_two L₀ hL₀ ν fun g ↦ ?_
    obtain ⟨hg_ν, hg_eq, _⟩ := hrep g
    refine ⟨hg_ν, ?_⟩
    have hLg := (hμ.2.2 ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩).2
    rw [hLg, integral_toQuatCMap_eq (hher_int g), hg_eq, ← integral_coe_eq hg_ν]
  refine ⟨n, x, c, hn, hxK, hc, ⟨hreg, hν_supp, hint_all⟩, hfin, fun f ↦ ?_⟩
  rw [(hint_all f).2]
  exact integral_sum_dirac x (fun j ↦ (hc j).le) f.1.continuous.stronglyMeasurable

end QuatRichterTchakaloff

/-! ### Quaternionic Choquet theorem and ambient-`ℍ` descent -/

section QuatChoquetTheorem

private def herLinearMap {X : Type*} [TopologicalSpace X] {E : Submodule ℝ C(X, ℍ)}
    (L : E →ₗ[ℝ] ℍ) : hermitianPart E →ₗ[ℝ] ℍ where
  toFun f := L ⟨toQuatCMap f.1, toQuatCMap_mem_of_mem_hermitianPart f.2⟩
  map_add' f₁ f₂ := by
    have heq : (⟨toQuatCMap (f₁ + f₂).1,
        toQuatCMap_mem_of_mem_hermitianPart (f₁ + f₂).2⟩ : E) =
        ⟨toQuatCMap f₁.1, toQuatCMap_mem_of_mem_hermitianPart f₁.2⟩ +
          ⟨toQuatCMap f₂.1, toQuatCMap_mem_of_mem_hermitianPart f₂.2⟩ :=
      Subtype.ext (ContinuousMap.ext fun _ ↦ by simp)
    rw [heq, map_add]
  map_smul' r f := by
    have heq : (⟨toQuatCMap (r • f).1,
        toQuatCMap_mem_of_mem_hermitianPart (r • f).2⟩ : E) =
        r • ⟨toQuatCMap f.1, toQuatCMap_mem_of_mem_hermitianPart f.2⟩ :=
      Subtype.ext (ContinuousMap.ext fun _ ↦ by simp)
    rw [heq, map_smul, RingHom.id_apply]

private lemma isNonnegRealQuat_of_weak {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℍ) (g h : V)
    (hweak : ∀ ε : ℝ, 0 < ε → IsNonnegRealQuat (L (g + ε • h))) :
    IsNonnegRealQuat (L g) := by
  have h1 := isNonnegRealQuat_iff.mp (hweak 1 one_pos)
  have h2 := isNonnegRealQuat_iff.mp (hweak 2 two_pos)
  have him1 : (L g).im + (1 : ℝ) • (L h).im = 0 := by
    simpa [map_add, map_smul, Quaternion.im_add, Quaternion.im_smul] using h1.1
  have him2 : (L g).im + (2 : ℝ) • (L h).im = 0 := by
    simpa [map_add, map_smul, Quaternion.im_add, Quaternion.im_smul] using h2.1
  have him_h : (L h).im = 0 := by
    have hdiff : (L h).im =
        ((L g).im + (2 : ℝ) • (L h).im) - ((L g).im + (1 : ℝ) • (L h).im) := by
      simp [two_smul]
    rw [him2, him1, sub_zero] at hdiff
    exact hdiff
  have him_g : (L g).im = 0 := by
    simpa [him_h] using him1
  refine isNonnegRealQuat_iff.mpr ⟨him_g, ?_⟩
  by_contra! hneg
  have hε : 0 < -(L g).re / (|(L h).re| + 1) := div_pos (neg_pos.mpr hneg) (by positivity)
  have hpos := (isNonnegRealQuat_iff.mp (hweak (-(L g).re / (|(L h).re| + 1)) hε)).2
  rw [map_add, map_smul, Quaternion.re_add, Quaternion.re_smul, smul_eq_mul] at hpos
  have hmul : (-(L g).re / (|(L h).re| + 1)) * (L h).re ≤
      (-(L g).re / (|(L h).re| + 1)) * |(L h).re| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
  have hlt : (-(L g).re / (|(L h).re| + 1)) * |(L h).re| < -(L g).re := by
    have hdiv_lt : |(L h).re| / (|(L h).re| + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    calc (-(L g).re / (|(L h).re| + 1)) * |(L h).re|
        = (-(L g).re) * (|(L h).re| / (|(L h).re| + 1)) := by ring
      _ < (-(L g).re) * 1 := mul_lt_mul_of_pos_left hdiv_lt (neg_pos.mpr hneg)
      _ = -(L g).re := mul_one _
  linarith

/-- **Quaternionic Choquet Theorem** (`\label{quatchoquet}`, lines 585–633): on a closed subset
`K ⊆ ℍ`, for a `∗`-invariant two-sided `ℍ`-linear subspace `E ⊆ C(K, ℍ)` with adapted hermitian
part `hermitianPart E` and an `ℍ`-linear functional `L : E →ₗ[ℝ] ℍ`, `E_+`-positivity, weak
`E_+`-positivity, and representability as a `K`-moment functional are equivalent. -/
theorem isQuatMomentFunctional_tfae {K : Set ℍ} (hK : IsClosed K) (E : Submodule ℝ C(K, ℍ))
    (hE_star : IsStarInvariant E) (hE_two : IsTwoSidedHSubspace E)
    (hE_ad : IsAdaptedSubspace (hermitianPart E))
    (L : E →ₗ[ℝ] ℍ) (hL : IsHLinearOnSubspace hE_two L) :
    List.TFAE [
      (∀ g ∈ adaptedPosCone (hermitianPart E),
        IsNonnegRealQuat (L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩)),
      (∀ g ∈ adaptedPosCone (hermitianPart E),
        ∃ h ∈ adaptedPosCone (hermitianPart E), ∀ ε : ℝ, 0 < ε →
          IsNonnegRealQuat (L ⟨toQuatCMap (g + ε • h).1,
            toQuatCMap_mem_of_mem_hermitianPart (g + ε • h).2⟩)),
      (∃ μ : Measure K, IsQuatMomentFunctional K E L μ)
    ] := by
  have : LocallyCompactSpace K := hK.locallyCompactSpace
  tfae_have 1 → 2 := fun hpos g hg ↦ by
    refine ⟨0, (adaptedPosCone (hermitianPart E)).zero_mem, fun ε _ ↦ ?_⟩
    simpa only [smul_zero, add_zero] using hpos g hg
  tfae_have 2 → 1 := fun hweak g hg ↦ by
    obtain ⟨h, _, hh⟩ := hweak g hg
    exact isNonnegRealQuat_of_weak (herLinearMap L) g h hh
  tfae_have 3 → 1 := by
    rintro ⟨μ, hμ⟩ g hg
    rw [mem_adaptedPosCone_iff] at hg
    obtain ⟨hg_int, hg_eq⟩ :=
      hμ.2 ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩
    have hg_intR : Integrable g.1 μ := integrable_toQuatCMap_iff.mp hg_int
    rw [hg_eq, integral_toQuatCMap_eq hg_intR, isNonnegRealQuat_coe_iff]
    exact integral_nonneg fun x ↦ hg x
  tfae_have 1 → 3 := by
    intro hpos
    have hreal : ∀ g : hermitianPart E,
        IsRealQuat (L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩) := by
      intro g
      obtain ⟨g₁, hg₁, g₂, hg₂, hsub⟩ := hE_ad.diff_posCone g.1 g.2
      have h1 : IsRealQuat (L ⟨toQuatCMap g₁.1, toQuatCMap_mem_of_mem_hermitianPart g₁.2⟩) :=
        (hpos g₁ hg₁).isRealQuat
      have h2 : IsRealQuat (L ⟨toQuatCMap g₂.1, toQuatCMap_mem_of_mem_hermitianPart g₂.2⟩) :=
        (hpos g₂ hg₂).isRealQuat
      have hg_eq : (⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ : E) =
          ⟨toQuatCMap g₁.1, toQuatCMap_mem_of_mem_hermitianPart g₁.2⟩ -
            ⟨toQuatCMap g₂.1, toQuatCMap_mem_of_mem_hermitianPart g₂.2⟩ :=
        Subtype.ext (ContinuousMap.ext fun x ↦ by
          have hx := congrArg (fun f : C(K, ℝ) ↦ f x) hsub
          simp [hx])
      rw [hg_eq, map_sub]
      exact h1.sub h2
    have hher_pos : ∀ g ∈ adaptedPosCone (hermitianPart E), 0 ≤ herRestriction L g := fun g hg ↦ by
      rw [herRestriction_apply]
      exact (hpos g hg).re_nonneg
    obtain ⟨μ, hμ⟩ :=
      (exists_isAdaptedMomentFunctional_iff (hermitianPart E) hE_ad (herRestriction L)).mpr
        hher_pos
    exact ⟨μ, isQuatMomentFunctional_of_herRestriction E hE_star hE_two L hL hreal μ hμ⟩
  tfae_finish

/-- Equivalence between `K`-moment functional representability and `E_+`-positivity. -/
theorem exists_isQuatMomentFunctional_iff {K : Set ℍ} (hK : IsClosed K) (E : Submodule ℝ C(K, ℍ))
    (hE_star : IsStarInvariant E) (hE_two : IsTwoSidedHSubspace E)
    (hE_ad : IsAdaptedSubspace (hermitianPart E))
    (L : E →ₗ[ℝ] ℍ) (hL : IsHLinearOnSubspace hE_two L) :
    (∃ μ : Measure K, IsQuatMomentFunctional K E L μ) ↔
      ∀ g ∈ adaptedPosCone (hermitianPart E),
        IsNonnegRealQuat (L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩) :=
  (isQuatMomentFunctional_tfae hK E hE_star hE_two hE_ad L hL).out 3 1

/-- Equivalence between `K`-moment functional representability and weak `E_+`-positivity. -/
theorem exists_isQuatMomentFunctional_iff_weak {K : Set ℍ} (hK : IsClosed K)
    (E : Submodule ℝ C(K, ℍ)) (hE_star : IsStarInvariant E) (hE_two : IsTwoSidedHSubspace E)
    (hE_ad : IsAdaptedSubspace (hermitianPart E))
    (L : E →ₗ[ℝ] ℍ) (hL : IsHLinearOnSubspace hE_two L) :
    (∃ μ : Measure K, IsQuatMomentFunctional K E L μ) ↔
      ∀ g ∈ adaptedPosCone (hermitianPart E),
        ∃ h ∈ adaptedPosCone (hermitianPart E), ∀ ε : ℝ, 0 < ε →
          IsNonnegRealQuat (L ⟨toQuatCMap (g + ε • h).1,
            toQuatCMap_mem_of_mem_hermitianPart (g + ε • h).2⟩) :=
  (isQuatMomentFunctional_tfae hK E hE_star hE_two hE_ad L hL).out 3 2

/-- **Ambient-`ℍ` Restriction Descent Theorem**: for a closed `K ⊆ ℍ` and a `∗`-invariant
two-sided `ℍ`-linear subspace `E₀ ⊆ C(ℍ, ℍ)` whose restriction `E₀\lceil_K` has adapted hermitian
part, `K`-positivity, weak `K`-positivity, and representability as a regular Borel measure on `ℍ`
supported in `K` (`IsQuatKMomentFun K E₀ L₀ μ`) are equivalent. -/
theorem exists_quatAmbientMoment_tfae_of_adapted {K : Set ℍ} (hK : IsClosed K)
    (E₀ : Submodule ℝ C(ℍ, ℍ)) (hE₀_star : IsStarInvariant E₀)
    (hE₀_two : IsTwoSidedHSubspace E₀)
    (hE₀_ad : IsAdaptedSubspace (hermitianPart (restrictQuatSubmodule K E₀)))
    (L₀ : E₀ →ₗ[ℝ] ℍ) (hL₀ : IsHLinearOnSubspace hE₀_two L₀) :
    List.TFAE [
      (∀ g : hermitianPart E₀, (∀ q ∈ K, 0 ≤ g.1 q) →
        IsNonnegRealQuat (L₀ ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩)),
      (∀ g : hermitianPart E₀, (∀ q ∈ K, 0 ≤ g.1 q) →
        ∃ h : hermitianPart E₀, (∀ q ∈ K, 0 ≤ h.1 q) ∧ ∀ ε : ℝ, 0 < ε →
          IsNonnegRealQuat (L₀ ⟨toQuatCMap (g + ε • h).1,
            toQuatCMap_mem_of_mem_hermitianPart (g + ε • h).2⟩)),
      (∃ μ : Measure ℍ, IsQuatKMomentFun K E₀ L₀ μ)
    ] := by
  tfae_have 1 → 2 := fun hpos g hg ↦ by
    refine ⟨0, fun _ _ ↦ le_rfl, fun ε _ ↦ ?_⟩
    simpa only [smul_zero, add_zero] using hpos g hg
  tfae_have 2 → 1 := fun hweak g hg ↦ by
    obtain ⟨h, _, hh⟩ := hweak g hg
    exact isNonnegRealQuat_of_weak (herLinearMap L₀) g h hh
  tfae_have 3 → 1 := by
    rintro ⟨μ, hreg, hsupp, hrep⟩ g hg
    have hcompl : μ Kᶜ = 0 := (regular_support_subset_iff_compl_eq_zero hK).mp hsupp
    have hae : ∀ᵐ q ∂μ, 0 ≤ g.1 q := by
      filter_upwards [mem_ae_iff.mpr hcompl] with q hq
      exact hg q hq
    obtain ⟨hg_int, hg_eq⟩ :=
      hrep ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩
    have hg_intR : Integrable g.1 μ := integrable_toQuatCMap_iff.mp hg_int
    rw [hg_eq, integral_toQuatCMap_eq hg_intR, isNonnegRealQuat_coe_iff]
    exact integral_nonneg_of_ae hae
  tfae_have 1 → 3 := by
    intro hpos
    have hvanish_her : ∀ g : hermitianPart E₀, (∀ q ∈ K, g.1 q = 0) →
        L₀ ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ = 0 := by
      intro g hg0
      have h1 : IsNonnegRealQuat
          (L₀ ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩) :=
        hpos g fun q hq ↦ (hg0 q hq).ge
      have h2 : IsNonnegRealQuat
          (L₀ ⟨toQuatCMap (-g).1, toQuatCMap_mem_of_mem_hermitianPart (-g).2⟩) :=
        hpos (-g) fun q hq ↦ by simp [hg0 q hq]
      have hneg : (⟨toQuatCMap (-g).1, toQuatCMap_mem_of_mem_hermitianPart (-g).2⟩ : E₀) =
          -⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ :=
        Subtype.ext (ContinuousMap.ext fun _ ↦ by simp)
      rw [hneg, map_neg] at h2
      exact h1.eq_zero_of_neg h2
    have hvanish : ∀ f : E₀, (∀ q ∈ K, f.1 q = 0) → L₀ f = 0 := by
      intro f hfK
      obtain ⟨h0, h1, h2, h3⟩ := herPart_mem_hermitianPart hE₀_star hE₀_two f.2
      set f0 : hermitianPart E₀ := ⟨herPartZero f.1, h0⟩
      set f1 : hermitianPart E₀ := ⟨herPartOne f.1, h1⟩
      set f2 : hermitianPart E₀ := ⟨herPartTwo f.1, h2⟩
      set f3 : hermitianPart E₀ := ⟨herPartThree f.1, h3⟩
      have hf0 : ∀ q ∈ K, f0.1 q = 0 := fun q hq ↦ by simp [f0, hfK q hq]
      have hf1 : ∀ q ∈ K, f1.1 q = 0 := fun q hq ↦ by simp [f1, hfK q hq]
      have hf2 : ∀ q ∈ K, f2.1 q = 0 := fun q hq ↦ by simp [f2, hfK q hq]
      have hf3 : ∀ q ∈ K, f3.1 q = 0 := fun q hq ↦ by simp [f3, hfK q hq]
      let g0 : E₀ := ⟨toQuatCMap f0.1, toQuatCMap_mem_of_mem_hermitianPart f0.2⟩
      let g1 : E₀ := ⟨toQuatCMap f1.1, toQuatCMap_mem_of_mem_hermitianPart f1.2⟩
      let g2 : E₀ := ⟨toQuatCMap f2.1, toQuatCMap_mem_of_mem_hermitianPart f2.2⟩
      let g3 : E₀ := ⟨toQuatCMap f3.1, toQuatCMap_mem_of_mem_hermitianPart f3.2⟩
      have hf_eq : f = g0 +
          ⟨ContinuousMap.const ℍ qI * g1.1, hE₀_two.const_mul_mem qI g1.2⟩ +
          ⟨ContinuousMap.const ℍ qJ * g2.1, hE₀_two.const_mul_mem qJ g2.2⟩ +
          ⟨ContinuousMap.const ℍ qK * g3.1, hE₀_two.const_mul_mem qK g3.2⟩ :=
        Subtype.ext (eq_sum_herParts f.1)
      have hL_eq : L₀ f = L₀ g0 + qI * L₀ g1 + qJ * L₀ g2 + qK * L₀ g3 := by
        conv_lhs => rw [hf_eq, map_add, map_add, map_add]
        rw [hL₀.map_const_mul qI g1, hL₀.map_const_mul qJ g2, hL₀.map_const_mul qK g3]
      rw [hL_eq, hvanish_her f0 hf0, hvanish_her f1 hf1, hvanish_her f2 hf2,
        hvanish_her f3 hf3]
      simp
    let π : E₀ →ₗ[ℝ] restrictQuatSubmodule K E₀ :=
      { toFun := fun f ↦ ⟨restrictQuatMap K f.1,
          mem_restrictQuatSubmodule_iff.mpr ⟨f.1, f.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
        map_smul' := fun _ _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl) }
    have hπ_surj : Function.Surjective π := by
      rintro ⟨_, ⟨f, hf, rfl⟩⟩
      exact ⟨⟨f, hf⟩, rfl⟩
    have hker : LinearMap.ker π ≤ LinearMap.ker L₀ := by
      intro f hf
      rw [LinearMap.mem_ker] at hf ⊢
      refine hvanish f fun q hq ↦ ?_
      have hfq := congrArg (fun u : restrictQuatSubmodule K E₀ ↦ u.1 ⟨q, hq⟩) hf
      simpa [π] using hfq
    let e := π.quotKerEquivOfSurjective hπ_surj
    let L_K : restrictQuatSubmodule K E₀ →ₗ[ℝ] ℍ :=
      ((LinearMap.ker π).liftQ L₀ hker).comp e.symm.toLinearMap
    have hL_K_eq : ∀ f : E₀, L_K (π f) = L₀ f := fun f ↦ by
      change (LinearMap.ker π).liftQ L₀ hker (e.symm (π f)) = L₀ f
      have he : e (Submodule.Quotient.mk f) = π f := rfl
      rw [← he, e.symm_apply_apply]
      rfl
    have hE_two_K : IsTwoSidedHSubspace (restrictQuatSubmodule K E₀) := hE₀_two.restrict
    have hE_star_K : IsStarInvariant (restrictQuatSubmodule K E₀) := hE₀_star.restrict
    have hL_K : IsHLinearOnSubspace hE_two_K L_K := by
      rw [isHLinearOnSubspace_iff]
      intro a b fK
      obtain ⟨f, hf_eq⟩ := hπ_surj fK
      rw [← hf_eq]
      let g : E₀ := ⟨ContinuousMap.const ℍ a * f.1 * ContinuousMap.const ℍ b,
        hE₀_two.const_mul_mul_const_mem a b f.2⟩
      have hπg : π g = ⟨ContinuousMap.const K a * (π f).1 * ContinuousMap.const K b,
          hE_two_K.const_mul_mul_const_mem a b (π f).2⟩ :=
        Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
      rw [← hπg, hL_K_eq g, hL_K_eq f]
      exact isHLinearOnSubspace_iff.mp hL₀ a b f
    have hL_K_pos : ∀ gK ∈ adaptedPosCone (hermitianPart (restrictQuatSubmodule K E₀)),
        IsNonnegRealQuat (L_K ⟨toQuatCMap gK.1, toQuatCMap_mem_of_mem_hermitianPart gK.2⟩) := by
      intro gK hgK
      rw [mem_adaptedPosCone_iff] at hgK
      have hgK_mem : gK.1 ∈ (hermitianPart E₀).map (restrictRealMap K).toLinearMap := by
        rw [← hermitianPart_restrictQuatSubmodule hE₀_star]
        exact gK.2
      rw [Submodule.mem_map] at hgK_mem
      obtain ⟨g, hg, hg_eq⟩ := hgK_mem
      have hg_nonneg : ∀ q ∈ K, 0 ≤ g q := fun q hq ↦ by
        have hval := DFunLike.congr_fun hg_eq ⟨q, hq⟩
        have hnonneg : 0 ≤ gK.1 ⟨q, hq⟩ := hgK ⟨q, hq⟩
        rw [← hval] at hnonneg
        exact hnonneg
      have hπg : π ⟨toQuatCMap g, toQuatCMap_mem_of_mem_hermitianPart hg⟩ =
          ⟨toQuatCMap gK.1, toQuatCMap_mem_of_mem_hermitianPart gK.2⟩ := by
        apply Subtype.ext
        apply ContinuousMap.ext
        intro x
        have hx := DFunLike.congr_fun hg_eq x
        simp only [AlgHom.toLinearMap_apply, restrictRealMap_apply] at hx
        change (restrictQuatMap K (toQuatCMap g)) x = (toQuatCMap gK.1) x
        simp only [restrictQuatMap_apply, toQuatCMap_apply]
        rw [hx]
      rw [← hπg, hL_K_eq]
      exact hpos ⟨g, hg⟩ hg_nonneg
    obtain ⟨μK, hμK⟩ :=
      (exists_isQuatMomentFunctional_iff hK (restrictQuatSubmodule K E₀)
        hE_star_K hE_two_K hE₀_ad L_K hL_K).mpr hL_K_pos
    refine ⟨μK.map Subtype.val, regular_map_subtypeVal hK hμK.1,
      support_map_subtypeVal_subset hK hμK.1, fun f ↦ ?_⟩
    obtain ⟨hπf_int, hπf_eq⟩ := hμK.2 (π f)
    have hf_int : Integrable f.1 (μK.map Subtype.val) :=
      (integrable_map_subtypeVal_iff f.1).mp hπf_int
    refine ⟨hf_int, ?_⟩
    rw [← hL_K_eq f, hπf_eq]
    exact (integral_map_subtypeVal f.1).symm
  tfae_finish

/-- Ambient-`ℍ` equivalence between `IsQuatKMomentFun` and `K`-positivity under adaptedness of the
restriction to `K`. -/
theorem exists_isQuatKMomentFun_iff_of_adapted {K : Set ℍ} (hK : IsClosed K)
    (E₀ : Submodule ℝ C(ℍ, ℍ)) (hE₀_star : IsStarInvariant E₀)
    (hE₀_two : IsTwoSidedHSubspace E₀)
    (hE₀_ad : IsAdaptedSubspace (hermitianPart (restrictQuatSubmodule K E₀)))
    (L₀ : E₀ →ₗ[ℝ] ℍ) (hL₀ : IsHLinearOnSubspace hE₀_two L₀) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun K E₀ L₀ μ) ↔
      ∀ g : hermitianPart E₀, (∀ q ∈ K, 0 ≤ g.1 q) →
        IsNonnegRealQuat (L₀ ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩) :=
  (exists_quatAmbientMoment_tfae_of_adapted hK E₀ hE₀_star hE₀_two hE₀_ad L₀ hL₀).out 3 1

/-- Ambient-`ℍ` equivalence between `IsQuatKMomentFun` and weak `K`-positivity under
adaptedness of the restriction to `K`. -/
theorem exists_isQuatKMomentFun_iff_weak_of_adapted {K : Set ℍ} (hK : IsClosed K)
    (E₀ : Submodule ℝ C(ℍ, ℍ)) (hE₀_star : IsStarInvariant E₀)
    (hE₀_two : IsTwoSidedHSubspace E₀)
    (hE₀_ad : IsAdaptedSubspace (hermitianPart (restrictQuatSubmodule K E₀)))
    (L₀ : E₀ →ₗ[ℝ] ℍ) (hL₀ : IsHLinearOnSubspace hE₀_two L₀) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun K E₀ L₀ μ) ↔
      ∀ g : hermitianPart E₀, (∀ q ∈ K, 0 ≤ g.1 q) →
        ∃ h : hermitianPart E₀, (∀ q ∈ K, 0 ≤ h.1 q) ∧ ∀ ε : ℝ, 0 < ε →
          IsNonnegRealQuat (L₀ ⟨toQuatCMap (g + ε • h).1,
            toQuatCMap_mem_of_mem_hermitianPart (g + ε • h).2⟩) :=
  (exists_quatAmbientMoment_tfae_of_adapted hK E₀ hE₀_star hE₀_two hE₀_ad L₀ hL₀).out 3 2

end QuatChoquetTheorem

end Papers.arxiv_2608_00188

end
