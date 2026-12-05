module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Papers.arxiv_2608_04853.SubgroupFourierInstances
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Concrete Subgroup Fourier Dualities for Compact Groups and Cardinal Interpolation

This module constructs the concrete `SubgroupFourierDuality` instances required for Sections 3 and
4.2 (with Section 4.3 specializing `compactSubgroupFourierDuality` in `TorusSubgroup.lean`) of
Daniel Winkle, *"Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact
Abelian Groups and Gaussian Conditioning"* (`arXiv:2608.04853v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Compact LCA groups and closed subgroups (`compactSubgroupFourierDuality`)**: for any
   second-countable compact Hausdorff additive topological abelian group `G` and closed subgroup
   `H ≤ G`, constructs `SubgroupFourierDuality G H` with normalized Haar probability measures
   `addHaarProb G` and `addHaarProb H`, counting measures `Measure.count` on the discrete
   Pontryagin duals and annihilator, unitary Plancherel isomorphisms, and countable fiberwise Weil
   summation.
2. **Cardinal interpolation on `ℝ` and `hℤ` (`cardinalSubgroupFourierDuality`)**: for `h > 0`,
   constructs `SubgroupFourierDuality ℝ (AddSubgroup.zmultiples h)` using Lebesgue measure on `ℝ`
   and dual `ℝ`, scaled counting measure `ENNReal.ofReal h • Measure.count` on `hℤ`, Lebesgue
   measure on `AddCircle (1 / h)`, counting measure on `(hℤ)⊥ ≃ ℤ`, and periodic interval
   disintegration for Weil's formula.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real

namespace Papers.arxiv_2608_04853

/-! ### 1. Sequence-Space and Measure-Scaling `L²` Isometries -/

section LpHelpers

private lemma eq_of_ae_count {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : α → β} (h : f =ᵐ[Measure.count] g) (i : α) : f i = g i := by
  by_contra hne
  have h0 : Measure.count {x | ¬f x = g x} = 0 := ae_iff.mp h
  have hle : Measure.count ({i} : Set α) ≤ Measure.count {x | ¬f x = g x} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [Measure.count_singleton i, h0] at hle
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

private def lpCountOfSeq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (u : lp (fun _ : α ↦ ℂ) 2) : Lp ℂ 2 (Measure.count : Measure α) :=
  have hsum : Summable (fun i : α ↦ ‖u i‖ ^ 2) := by
    simpa [Real.rpow_two] using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hint : Integrable (fun i : α ↦ ‖u i‖ ^ 2) Measure.count := by
    rw [integrable_count_iff]
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsum
  have hmem : MemLp (u : α → ℂ) 2 Measure.count :=
    (memLp_two_iff_integrable_sq_norm AEStronglyMeasurable.of_discrete).mpr hint
  hmem.toLp (u : α → ℂ)

private lemma coeFn_lpCountOfSeq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (u : lp (fun _ : α ↦ ℂ) 2) (i : α) :
    (lpCountOfSeq u : α → ℂ) i = u i := by
  dsimp only [lpCountOfSeq]
  exact eq_of_ae_count (MemLp.coeFn_toLp _) i

/-- Isometric isomorphism `Lp ℂ 2 (Measure.count : Measure α) ≃ₗᵢ[ℂ] lp (fun _ : α ↦ ℂ) 2` on a
countable measurable space with measurable singletons. -/
def lpCountEquiv (α : Type*) [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] :
    Lp ℂ 2 (Measure.count : Measure α) ≃ₗᵢ[ℂ] lp (fun _ : α ↦ ℂ) 2 where
  toLinearEquiv :=
    { toFun := fun f ↦
        ⟨(f : α → ℂ), (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).mpr (Lp.eLpNorm_lt_top f)⟩
      map_add' := fun f g ↦ by
        ext i
        exact eq_of_ae_count (Lp.coeFn_add f g) i
      map_smul' := fun c f ↦ by
        ext i
        exact eq_of_ae_count (Lp.coeFn_smul c f) i
      invFun := lpCountOfSeq
      left_inv := fun f ↦ by
        apply Lp.ext
        exact Filter.Eventually.of_forall fun i ↦ coeFn_lpCountOfSeq _ i
      right_inv := fun u ↦ by
        ext i
        exact coeFn_lpCountOfSeq u i }
  norm_map' := fun f ↦ by
    let u : lp (fun _ : α ↦ ℂ) 2 :=
      ⟨(f : α → ℂ), (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).mpr (Lp.eLpNorm_lt_top f)⟩
    have h1 : eLpNorm (u : α → ℂ) 2 Measure.count = ‖u‖ₑ := lp.eLpNorm_count u
    have h2 : (eLpNorm (u : α → ℂ) 2 Measure.count).toReal = ‖u‖ := by
      rw [h1, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
    rw [Lp.norm_def]
    exact h2.symm

@[simp]
theorem lpCountEquiv_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (f : Lp ℂ 2 (Measure.count : Measure α)) (i : α) :
    lpCountEquiv α f i = (f : α → ℂ) i := by
  rfl

@[simp]
theorem lpCountEquiv_symm_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (u : lp (fun _ : α ↦ ℂ) 2) (i : α) :
    ((lpCountEquiv α).symm u : α → ℂ) i = u i :=
  coeFn_lpCountOfSeq u i

private lemma memLp_of_smul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ≥0} (hc : 0 < c) {f : α → ℂ} (hf : MemLp f 2 ((c : ℝ≥0∞) • μ)) :
    MemLp f 2 μ := by
  have hle : μ ≤ ((c : ℝ≥0∞))⁻¹ • ((c : ℝ≥0∞) • μ) := by
    rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top,
      one_smul]
  exact hf.of_measure_le_smul (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc.ne')) hle

private lemma ae_of_ae_smul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ≥0} (hc : 0 < c) {f g : α → ℂ} (h : f =ᵐ[(c : ℝ≥0∞) • μ] g) :
    f =ᵐ[μ] g := by
  rw [Filter.EventuallyEq, ae_iff] at h ⊢
  have h0 : ((c : ℝ≥0∞) • μ) {x | ¬f x = g x} = 0 := h
  simp only [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.coe_eq_zero, hc.ne', false_or] at h0
  exact h0

private lemma ae_smul_measure_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ≥0) {f g : α → ℂ} (h : f =ᵐ[μ] g) :
    f =ᵐ[(c : ℝ≥0∞) • μ] g := by
  rw [Filter.EventuallyEq, ae_iff] at h ⊢
  simp [smul_apply, h]

private def lpSmulToFun {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0) (hc : 0 < c)
    (f : Lp ℂ 2 ((c : ℝ≥0∞) • μ)) : Lp ℂ 2 μ :=
  ((Real.sqrt (c : ℝ) : ℝ) : ℂ) • (memLp_of_smul_measure hc (Lp.memLp f)).toLp (f : α → ℂ)

private def lpSmulInvFun {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0)
    (g : Lp ℂ 2 μ) : Lp ℂ 2 ((c : ℝ≥0∞) • μ) :=
  ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ •
    ((Lp.memLp g).smul_measure (ENNReal.coe_ne_top (r := c))).toLp (g : α → ℂ)

private lemma coeFn_lpSmulToFun {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0)
    (hc : 0 < c) (f : Lp ℂ 2 ((c : ℝ≥0∞) • μ)) :
    (lpSmulToFun μ c hc f : α → ℂ) =ᵐ[μ]
      fun x ↦ ((Real.sqrt (c : ℝ) : ℝ) : ℂ) * (f : α → ℂ) x := by
  have hmem : MemLp (f : α → ℂ) 2 μ := memLp_of_smul_measure hc (Lp.memLp f)
  dsimp only [lpSmulToFun]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (c : ℝ) : ℝ) : ℂ) (hmem.toLp (f : α → ℂ)),
    hmem.coeFn_toLp] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

private lemma coeFn_lpSmulInvFun {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0)
    (g : Lp ℂ 2 μ) :
    (lpSmulInvFun μ c g : α → ℂ) =ᵐ[(c : ℝ≥0∞) • μ]
      fun x ↦ ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ * (g : α → ℂ) x := by
  have hmem : MemLp (g : α → ℂ) 2 ((c : ℝ≥0∞) • μ) :=
    (Lp.memLp g).smul_measure (ENNReal.coe_ne_top (r := c))
  dsimp only [lpSmulInvFun]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹) (hmem.toLp (g : α → ℂ)),
    hmem.coeFn_toLp] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- Scaling a measure by a positive constant `c` induces a `ℂ`-linear isometric isomorphism
`Lp ℂ 2 ((c : ℝ≥0∞) • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ` via multiplication by `√c`. -/
def lpSmulMeasureEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0) (hc : 0 < c) :
    Lp ℂ 2 ((c : ℝ≥0∞) • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearEquiv :=
    { toFun := lpSmulToFun μ c hc
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [coeFn_lpSmulToFun μ c hc (f + g),
          Lp.coeFn_add (lpSmulToFun μ c hc f) (lpSmulToFun μ c hc g),
          coeFn_lpSmulToFun μ c hc f, coeFn_lpSmulToFun μ c hc g,
          ae_of_ae_smul_measure hc (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun z f ↦ by
        apply Lp.ext
        filter_upwards [coeFn_lpSmulToFun μ c hc (z • f),
          Lp.coeFn_smul z (lpSmulToFun μ c hc f),
          coeFn_lpSmulToFun μ c hc f,
          ae_of_ae_smul_measure hc (Lp.coeFn_smul z f)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm]
      invFun := lpSmulInvFun μ c
      left_inv := fun f ↦ by
        apply Lp.ext
        have hsqC : ((Real.sqrt (c : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
        filter_upwards [coeFn_lpSmulInvFun μ c (lpSmulToFun μ c hc f),
          ae_smul_measure_of_ae c (coeFn_lpSmulToFun μ c hc f)] with x h1 h2
        rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hsqC, one_mul]
      right_inv := fun g ↦ by
        apply Lp.ext
        have hsqC : ((Real.sqrt (c : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
        filter_upwards [coeFn_lpSmulToFun μ c hc (lpSmulInvFun μ c g),
          ae_of_ae_smul_measure hc (coeFn_lpSmulInvFun μ c g)] with x h1 h2
        rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ hsqC, one_mul] }
  norm_map' := fun f ↦ by
    have hbase : eLpNorm ((memLp_of_smul_measure hc (Lp.memLp f)).toLp (f : α → ℂ) : α → ℂ) 2 μ =
        eLpNorm (f : α → ℂ) 2 μ :=
      eLpNorm_congr_ae (MemLp.coeFn_toLp _)
    change ‖lpSmulToFun μ c hc f‖ = ‖f‖
    dsimp only [lpSmulToFun]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Lp.norm_def, hbase, Lp.norm_def,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne')]
    simp only [smul_eq_mul, ENNReal.toReal_mul]
    rw [← ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_toReal, NNReal.coe_rpow,
      Real.sqrt_eq_rpow]
    norm_num

theorem coeFn_lpSmulMeasureEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0)
    (hc : 0 < c) (f : Lp ℂ 2 ((c : ℝ≥0∞) • μ)) :
    (lpSmulMeasureEquiv μ c hc f : α → ℂ) =ᵐ[μ]
      fun x ↦ ((Real.sqrt (c : ℝ) : ℝ) : ℂ) * (f : α → ℂ) x :=
  coeFn_lpSmulToFun μ c hc f

theorem coeFn_lpSmulMeasureEquiv_symm {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0)
    (hc : 0 < c) (g : Lp ℂ 2 μ) :
    ((lpSmulMeasureEquiv μ c hc).symm g : α → ℂ) =ᵐ[(c : ℝ≥0∞) • μ]
      fun x ↦ ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ * (g : α → ℂ) x :=
  coeFn_lpSmulInvFun μ c g

private lemma measurePreserving_count_of_equiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [MeasurableSpace β]
    (e : α ≃ β) :
    MeasurePreserving e Measure.count Measure.count where
  measurable := measurable_of_countable _
  map_eq := by
    ext s hs
    have hcard : (e ⁻¹' s).encard = s.encard := by
      calc (e ⁻¹' s).encard = (e '' (e ⁻¹' s)).encard := (e.injective.encard_image _).symm
        _ = s.encard := by rw [e.image_preimage]
    rw [Measure.map_apply (measurable_of_countable _) hs,
      Measure.count_apply (hs.preimage (measurable_of_countable _)),
      Measure.count_apply hs, hcard]

end LpHelpers

/-! ### 2. Compact Abelian Groups and Closed Subgroups (`compactSubgroupFourierDuality`) -/

section CompactSubgroupDuality

/-- Normalized additive Haar probability measure on a compact additive topological group. -/
@[expose]
def addHaarProb (A : Type*) [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A] : Measure A :=
  ((Measure.addHaar : Measure A) Set.univ)⁻¹ • Measure.addHaar

theorem addHaarProb_def (A : Type*) [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A] :
    addHaarProb A = ((Measure.addHaar : Measure A) Set.univ)⁻¹ • Measure.addHaar := by
  delta addHaarProb
  rfl

instance isProbabilityMeasure_addHaarProb (A : Type*) [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] :
    IsProbabilityMeasure (addHaarProb A) :=
  ⟨by simp [addHaarProb_def, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _)]⟩

instance isAddHaarMeasure_addHaarProb (A : Type*) [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] :
    (addHaarProb A).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul Measure.addHaar
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (NeZero.ne _))

instance regular_addHaarProb (A : Type*) [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] :
    (addHaarProb A).Regular :=
  Measure.Regular.smul (ENNReal.inv_ne_top.mpr (NeZero.ne _))

/-- Any additive Haar probability measure on a compact additive group equals `addHaarProb`. -/
theorem eq_addHaarProb_of_isProbabilityMeasure {A : Type*} [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    μ = addHaarProb A :=
  Measure.isAddLeftInvariant_eq_of_measure_univ_eq μ (addHaarProb A) (by simp)

/-- Rebind the primal and dual measures of a `FourierDualityPair` along measure equalities so that
`.μA` and `.μDual` reduce definitionally (`rfl`) to `μA'` and `μDual'`. -/
def rebindPlancherel {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [MeasurableSpace Dual] [BorelSpace Dual] {pair : A → Dual → Circle}
    (sys : FourierDualityPair A Dual pair)
    {μA' : Measure A} (hA : sys.μA = μA')
    {μDual' : Measure Dual} (hD : sys.μDual = μDual') :
    Lp ℂ 2 μA' ≃ₗᵢ[ℂ] Lp ℂ 2 μDual' := by
  subst hA; subst hD
  exact sys.plancherel

theorem rebindPlancherel_ae_eq_ft {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [MeasurableSpace Dual] [BorelSpace Dual] {pair : A → Dual → Circle}
    (sys : FourierDualityPair A Dual pair)
    {μA' : Measure A} (hA : sys.μA = μA')
    {μDual' : Measure Dual} (hD : sys.μDual = μDual')
    {f : A → ℂ} (hf1 : MemLp f 1 μA') (hf2 : MemLp f 2 μA') :
    (rebindPlancherel sys hA hD (hf2.toLp f) : Dual → ℂ) =ᵐ[μDual']
      fun ξ ↦ ∫ x, f x * star (pair x ξ : ℂ) ∂μA' := by
  subst hA; subst hD
  exact sys.plancherel_ae_eq_fourierTransform hf1 hf2

theorem rebindPlancherel_symm_ae_eq_inv {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [MeasurableSpace Dual] [BorelSpace Dual] {pair : A → Dual → Circle}
    (sys : FourierDualityPair A Dual pair)
    {μA' : Measure A} (hA : sys.μA = μA')
    {μDual' : Measure Dual} (hD : sys.μDual = μDual')
    {φ : Dual → ℂ} (hφ1 : MemLp φ 1 μDual') (hφ2 : MemLp φ 2 μDual') :
    ((rebindPlancherel sys hA hD).symm (hφ2.toLp φ) : A → ℂ) =ᵐ[μA']
      fun x ↦ ∫ ξ, φ ξ * (pair x ξ : ℂ) ∂μDual' := by
  subst hA; subst hD
  exact sys.plancherel_symm_ae_eq_inverseFourier hφ1 hφ2

theorem rebindFourierInversion {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [MeasurableSpace Dual] [BorelSpace Dual] {pair : A → Dual → Circle}
    (sys : FourierDualityPair A Dual pair)
    {μA' : Measure A} (hA : sys.μA = μA')
    {μDual' : Measure Dual} (hD : sys.μDual = μDual')
    {f : A → ℂ} (hfc : Continuous f) (hf1 : MemLp f 1 μA')
    (hfHat1 : MemLp (fun ξ ↦ ∫ x, f x * star (pair x ξ : ℂ) ∂μA') 1 μDual') (x : A) :
    f x = ∫ ξ, (∫ y, f y * star (pair y ξ : ℂ) ∂μA') * (pair x ξ : ℂ) ∂μDual' := by
  subst hA; subst hD
  exact sys.fourier_inversion hfc hf1 hfHat1 x

/-- Wrapper around `FourierDualityPair` with exposed `μA` and `μDual` fields so downstream modules
obtain definitional measure equalities (`rfl`). -/
@[expose]
def rebindFourierDualityPair {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [MeasurableSpace Dual] [BorelSpace Dual] {pair : A → Dual → Circle}
    (sys : FourierDualityPair A Dual pair)
    (μA' : Measure A) (hA : sys.μA = μA')
    (μDual' : Measure Dual) (hD : sys.μDual = μDual') :
    FourierDualityPair A Dual pair where
  pair_zero_left := sys.pair_zero_left
  pair_add_left := sys.pair_add_left
  pair_neg_left := sys.pair_neg_left
  pair_one_right := sys.pair_one_right
  pair_mul_right := sys.pair_mul_right
  pair_inv_right := sys.pair_inv_right
  continuous_pair := sys.continuous_pair
  μA := μA'
  instHaarA := hA ▸ sys.instHaarA
  instSigmaFiniteA := hA ▸ sys.instSigmaFiniteA
  μDual := μDual'
  instHaarDual := hD ▸ sys.instHaarDual
  instSigmaFiniteDual := hD ▸ sys.instSigmaFiniteDual
  instInvInvariantDual := hD ▸ sys.instInvInvariantDual
  instInnerRegularDual := hD ▸ sys.instInnerRegularDual
  plancherel := rebindPlancherel sys hA hD
  plancherel_ae_eq_fourierTransform := rebindPlancherel_ae_eq_ft sys hA hD
  plancherel_symm_ae_eq_inverseFourier := rebindPlancherel_symm_ae_eq_inv sys hA hD
  fourier_inversion := rebindFourierInversion sys hA hD

/-- A discrete σ-compact topological space is countable. -/
theorem countable_of_discrete_sigmaCompact (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [SigmaCompactSpace X] : Countable X := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hcov : (Set.univ : Set X) = ⋃ n, K n := K.iUnion_eq.symm
  have hcnt : Set.Countable (Set.univ : Set X) := by
    rw [hcov]
    exact Set.countable_iUnion fun n ↦ (K.isCompact n).finite_of_discrete.countable
  exact Set.countable_univ_iff.mp hcnt

/-- Schur orthogonality on a `FourierDualityPair` with probability primal measure: for any
character `ξ` that is nontrivial on `A` whenever `ξ ≠ 1`, its integral over `sys.μA` is `1` at `1`
and `0` elsewhere. -/
theorem FourierDualityPair.integral_pair_star_of_prob {A Dual : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [MeasurableSpace Dual] [BorelSpace Dual] {pair : A → Dual → Circle}
    (sys : FourierDualityPair A Dual pair) [IsProbabilityMeasure sys.μA]
    (hsep : ∀ ξ : Dual, ξ ≠ 1 → ∃ y : A, pair y ξ ≠ 1) (ξ : Dual) :
    ∫ x, star (pair x ξ : ℂ) ∂sys.μA = Set.indicator {(1 : Dual)} 1 ξ := by
  let _ := sys.instHaarA
  by_cases hξ : ξ = 1
  · subst hξ
    simp [sys.pair_one_right]
  · rw [Set.indicator_of_notMem hξ]
    obtain ⟨y, hy⟩ := hsep ξ hξ
    let I : ℂ := ∫ x, star (pair x ξ : ℂ) ∂sys.μA
    have hshift : I = star (pair y ξ : ℂ) * I := by
      dsimp only [I]
      conv_lhs => rw [← integral_add_left_eq_self (μ := sys.μA)
        (fun x ↦ star (pair x ξ : ℂ)) y]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [sys.pair_add_left, Circle.coe_mul, star_mul, mul_comm]
    have hne1 : star (pair y ξ : ℂ) ≠ 1 := by
      intro h1
      apply hy
      apply Circle.ext
      simpa using congrArg star h1
    have hzero : (1 - star (pair y ξ : ℂ)) * I = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- On any `FourierDualityPair` with probability primal measure and countable discrete dual whose
nontrivial elements act nontrivially on `A`, the Plancherel dual measure is `Measure.count`. -/
theorem FourierDualityPair.μDual_eq_count_of_isProbabilityMeasure {A Dual : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [DiscreteTopology Dual] [Countable Dual] [MeasurableSpace Dual] [BorelSpace Dual]
    {pair : A → Dual → Circle} (sys : FourierDualityPair A Dual pair)
    [IsProbabilityMeasure sys.μA] (hsep : ∀ ξ : Dual, ξ ≠ 1 → ∃ y : A, pair y ξ ≠ 1) :
    sys.μDual = Measure.count := by
  let _ := sys.instHaarDual
  let f : A → ℂ := fun _ ↦ 1
  have hf1 : MemLp f 1 sys.μA := memLp_const 1
  have hf2 : MemLp f 2 sys.μA := memLp_const 1
  have hft : (sys.plancherel (hf2.toLp f) : Dual → ℂ) =ᵐ[sys.μDual]
      Set.indicator {(1 : Dual)} 1 := by
    filter_upwards [sys.plancherel_ae_eq_fourierTransform hf1 hf2] with ξ hξ
    rw [hξ]
    simpa [f] using sys.integral_pair_star_of_prob hsep ξ
  have hnorm_f : eLpNorm f 2 sys.μA = 1 := by
    rw [eLpNorm_const' (1 : ℂ) two_ne_zero ENNReal.coe_ne_top]
    simp
  have hnorm_ind : eLpNorm (Set.indicator {(1 : Dual)} (1 : Dual → ℂ)) 2 sys.μDual = 1 := by
    have hiso : ‖sys.plancherel (hf2.toLp f)‖ = ‖hf2.toLp f‖ := sys.plancherel.norm_map _
    have hlhs : eLpNorm (Set.indicator {(1 : Dual)} (1 : Dual → ℂ)) 2 sys.μDual =
        eLpNorm (sys.plancherel (hf2.toLp f) : Dual → ℂ) 2 sys.μDual :=
      eLpNorm_congr_ae hft.symm
    have hfin : eLpNorm (Set.indicator {(1 : Dual)} (1 : Dual → ℂ)) 2 sys.μDual ≠ ⊤ :=
      hlhs ▸ Lp.eLpNorm_ne_top _
    rw [← ENNReal.toReal_eq_one_iff, hlhs, ← Lp.norm_def, hiso, Lp.norm_def,
      eLpNorm_congr_ae hf2.coeFn_toLp, hnorm_f, ENNReal.toReal_one]
  have hμ1 : sys.μDual {(1 : Dual)} = 1 := by
    have hind_m : AEStronglyMeasurable (Set.indicator {(1 : Dual)} (1 : Dual → ℂ)) sys.μDual :=
      (stronglyMeasurable_const.indicator (measurableSet_singleton 1)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top hind_m] at hnorm_ind
    have hind_eq : (fun ξ : Dual ↦
        ‖Set.indicator {(1 : Dual)} (1 : Dual → ℂ) ξ‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        Set.indicator {(1 : Dual)} 1 := by
      ext ξ; by_cases h : ξ = 1 <;> simp [h]
    rw [hind_eq, lintegral_indicator_one (measurableSet_singleton 1),
      ENNReal.toReal_ofNat] at hnorm_ind
    have hsq := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) hnorm_ind
    rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.one_rpow] at hsq
    exact hsq
  refine Measure.ext_of_singleton fun ξ ↦ ?_
  have hpre : ((fun η : Dual ↦ ξ * η) ⁻¹' {(ξ : Dual)}) = {(1 : Dual)} := by ext η; simp
  have hinv := measure_preimage_mul sys.μDual ξ {(ξ : Dual)}
  rw [hpre, hμ1] at hinv
  rw [← hinv, Measure.count_singleton]

/-- Base canonical `SubgroupFourierDuality` on a compact abelian group `G` and closed subgroup
`H ≤ G`, before rescaling `μDual` and `μPerp` to counting measure. -/
def compactBaseSys {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)] :
    SubgroupFourierDuality G H := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  exact canonicalSubgroupFourierDuality hH (addHaarProb G) (addHaarProb H)

theorem compactBase_μG {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)] :
    (compactBaseSys hH).systemG.μA = addHaarProb G := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  exact canonicalSubgroupFourierDuality_μG hH (addHaarProb G) (addHaarProb H)

theorem compactBase_μH {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [CompactSpace H]
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)] :
    (compactBaseSys hH).systemH.μA = addHaarProb H := by
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  exact canonicalSubgroupFourierDuality_μH hH (addHaarProb G) (addHaarProb H)

theorem compactBase_dual_eq_count {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)] :
    (compactBaseSys hH).systemG.μDual = Measure.count ∧
      (compactBaseSys hH).systemH.μDual = Measure.count ∧
      (compactBaseSys hH).μPerp = Measure.count := by
  classical
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative H)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable H
  have hAG : (compactBaseSys hH).systemG.μA = addHaarProb G := compactBase_μG hH
  have hAH : (compactBaseSys hH).systemH.μA = addHaarProb H := compactBase_μH hH
  have _ : IsProbabilityMeasure (compactBaseSys hH).systemG.μA := hAG ▸ inferInstance
  have _ : IsProbabilityMeasure (compactBaseSys hH).systemH.μA := hAH ▸ inferInstance
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : Countable (PontryaginDual (Multiplicative G)) := countable_of_discrete_sigmaCompact _
  have _ : DiscreteTopology (PontryaginDual (Multiplicative H)) := inferInstance
  have _ : Countable (PontryaginDual (Multiplicative H)) := countable_of_discrete_sigmaCompact _
  let eQuot := quotientAnnihilatorEquivSubgroupDual hH
  have _ : DiscreteTopology
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    discreteTopology_iff_forall_isOpen.mpr fun U ↦
      eQuot.toHomeomorph.isOpen_image.mp (isOpen_discrete _)
  have _ : Countable
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    eQuot.toEquiv.countable_iff.mpr inferInstance
  have _ : Countable (PontryaginDual.dualAnnihilator H.toSubgroup) := Subtype.countable
  have hμG_dual : (compactBaseSys hH).systemG.μDual = Measure.count :=
    (compactBaseSys hH).systemG.μDual_eq_count_of_isProbabilityMeasure fun ξ hξ ↦ by
      by_contra hall; push Not at hall
      exact hξ (PontryaginDual.ext fun y ↦ hall y.toAdd)
  have hμH_dual : (compactBaseSys hH).systemH.μDual = Measure.count :=
    (compactBaseSys hH).systemH.μDual_eq_count_of_isProbabilityMeasure fun ξH hξH ↦ by
      refine Quotient.inductionOn' ξH (fun ξ hne ↦ ?_) hξH
      by_contra hall; push Not at hall; apply hne
      exact (QuotientGroup.eq_one_iff _).mpr <|
        PontryaginDual.mem_dualAnnihilator_iff.mpr fun x hx ↦ by
          have h1 := hall ⟨x.toAdd, hx⟩
          rwa [quotCharEval_mk, Subtype.coe_mk, ofAdd_toAdd] at h1
  refine ⟨hμG_dual, hμH_dual, ?_⟩
  let _ := (compactBaseSys hH).instHaarPerp
  let Φ : PontryaginDual (Multiplicative G) → ℝ≥0∞ :=
    Set.indicator {(1 : PontryaginDual (Multiplicative G))} 1
  have hΦ_meas : AEMeasurable Φ (compactBaseSys hH).systemG.μDual :=
    (measurable_const.indicator (measurableSet_singleton 1)).aemeasurable
  have hw := ((compactBaseSys hH).weil_lintegral hΦ_meas).2.2
  rw [hμG_dual, hμH_dual] at hw
  have hlhs : ∫⁻ ξ, Φ ξ ∂(Measure.count : Measure (PontryaginDual (Multiplicative G))) = 1 := by
    dsimp only [Φ]
    rw [lintegral_indicator_one (measurableSet_singleton 1), Measure.count_singleton]
  have h1_mem : ((1 : PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup).out)⁻¹ ∈
      PontryaginDual.dualAnnihilator H.toSubgroup :=
    (QuotientGroup.eq_one_iff _).mp
      (by rw [QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_one])
  let η₁ : PontryaginDual.dualAnnihilator H.toSubgroup := ⟨_, h1_mem⟩
  have hfib : ∀ ξH : PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup,
      (∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (ξH.out * ξPerp.1) ∂(compactBaseSys hH).μPerp) =
        if ξH = 1 then (compactBaseSys hH).μPerp {η₁} else 0 := fun ξH ↦ by
    split_ifs with hξH
    · subst hξH
      have hind : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
          Φ ((1 : PontryaginDual (Multiplicative G) ⧸
            PontryaginDual.dualAnnihilator H.toSubgroup).out * ξPerp.1)) =
          Set.indicator {η₁} 1 := by
        ext ξPerp
        have hiff : (1 : PontryaginDual (Multiplicative G) ⧸
            PontryaginDual.dualAnnihilator H.toSubgroup).out * ξPerp.1 = 1 ↔ ξPerp = η₁ :=
          ⟨fun h ↦ Subtype.ext (eq_inv_of_mul_eq_one_right h),
            fun h ↦ by subst h; exact mul_inv_cancel _⟩
        by_cases h : ξPerp = η₁
        · dsimp only [Φ]
          rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
          rfl
        · dsimp only [Φ]
          rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
      rw [hind, lintegral_indicator_one (measurableSet_singleton η₁)]
    · have h0 : ∀ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          Φ (ξH.out * ξPerp.1) = 0 := fun ξPerp ↦ by
        have hne : ξH.out * ξPerp.1 ≠ 1 := fun h1 ↦ hξH <| by
          have hmk := congrArg
            (QuotientGroup.mk (s := PontryaginDual.dualAnnihilator H.toSubgroup)) h1
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr ξPerp.2, mul_one,
            QuotientGroup.out_eq'] at hmk
          exact hmk
        exact Set.indicator_of_notMem hne _
      simp only [h0, lintegral_const, zero_mul]
  rw [hlhs, lintegral_count] at hw
  simp_rw [hfib] at hw
  rw [tsum_ite_eq] at hw
  refine Measure.ext_of_singleton fun η ↦ ?_
  have hpre : ((fun ζ : PontryaginDual.dualAnnihilator H.toSubgroup ↦ (η * η₁⁻¹) * ζ) ⁻¹' {η}) =
      {η₁} := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg ((η * η₁⁻¹)⁻¹ * ·) h,
      fun h ↦ by subst h; simp [mul_assoc]⟩
  have hshift := measure_preimage_mul (compactBaseSys hH).μPerp (η * η₁⁻¹) {η}
  rw [hpre, ← hw] at hshift
  rw [← hshift, Measure.count_singleton]

theorem compactSubgroup_sigmaFinitePerp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {H : AddSubgroup G} :
    SigmaFinite (Measure.count : Measure (PontryaginDual.dualAnnihilator H.toSubgroup)) := by
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : DiscreteTopology (PontryaginDual.dualAnnihilator H.toSubgroup) := inferInstance
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  have _ : Countable (PontryaginDual (Multiplicative G)) := countable_of_discrete_sigmaCompact _
  have _ : Countable (PontryaginDual.dualAnnihilator H.toSubgroup) := Subtype.countable
  exact inferInstance

theorem compactSubgroup_weil_lintegral {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    {Φ : PontryaginDual (Multiplicative G) → ℝ≥0∞}
    (hΦ : AEMeasurable Φ Measure.count) :
    (∀ᵐ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup
        ∂Measure.count,
      AEMeasurable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        Φ (ξH.out * ξPerp.1)) Measure.count) ∧
    AEMeasurable
      (fun ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup ↦
        ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          Φ (ξH.out * ξPerp.1) ∂Measure.count) Measure.count ∧
    ∫⁻ ξ, Φ ξ ∂Measure.count =
      ∫⁻ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup,
        ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          Φ (ξH.out * ξPerp.1) ∂Measure.count ∂Measure.count := by
  obtain ⟨hG, hHq, hP⟩ := compactBase_dual_eq_count hH
  have hw := (compactBaseSys hH).weil_lintegral (hG.symm ▸ hΦ)
  rwa [hG, hHq, hP] at hw

/-- Concrete `SubgroupFourierDuality` on any second-countable compact Hausdorff additive abelian
group `G` and closed subgroup `H ≤ G`, with probability Haar measures `addHaarProb G` and
`addHaarProb H` and literal counting measures `Measure.count` (`rfl`!) on all duals
(`prelim.tex` §2.1, `results.tex` Theorem 3.2). -/
@[expose]
def compactSubgroupFourierDuality {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)] :
    SubgroupFourierDuality G H where
  isClosed_subgroup := hH
  systemG := rebindFourierDualityPair (compactBaseSys hH).systemG
    (addHaarProb G) (compactBase_μG hH) Measure.count (compactBase_dual_eq_count hH).1
  systemH := rebindFourierDualityPair (compactBaseSys hH).systemH
    (@addHaarProb H _ _ _ (isCompact_iff_compactSpace.mp hH.isCompact) _ _)
    (@compactBase_μH G _ _ _ _ _ _ _ _ H hH
      (isCompact_iff_compactSpace.mp hH.isCompact) _ _ _ _ _ _)
    Measure.count (compactBase_dual_eq_count hH).2.1
  μPerp := Measure.count
  instHaarPerp := (compactBase_dual_eq_count hH).2.2 ▸ (compactBaseSys hH).instHaarPerp
  instSigmaFinitePerp := compactSubgroup_sigmaFinitePerp
  instInvInvariantPerp :=
    (compactBase_dual_eq_count hH).2.2 ▸ (compactBaseSys hH).instInvInvariantPerp
  weil_lintegral := compactSubgroup_weil_lintegral hH

private lemma memLp_char {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ξ : PontryaginDual (Multiplicative G)) (p : ℝ≥0∞) :
    MemLp (fun x : G ↦ (ξ (Multiplicative.ofAdd x) : ℂ)) p (addHaarProb G) :=
  MemLp.of_bound
    ((continuous_subtype_val.comp (map_continuous ξ)).comp continuous_ofAdd).aestronglyMeasurable
    1 (.of_forall fun x ↦ by simp)

/-- Character `x ↦ (ξ (Multiplicative.ofAdd x) : ℂ)` as an element of `Lp ℂ 2 (addHaarProb G)` on a
compact additive abelian group `G`. -/
def charLp2 {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ξ : PontryaginDual (Multiplicative G)) : Lp ℂ 2 (addHaarProb G) :=
  (memLp_char ξ 2).toLp (fun x : G ↦ (ξ (Multiplicative.ofAdd x) : ℂ))

/-- Unconditional `L²(G)` Fourier series expansion `u = ∑_{ξ ∈ G^} u^(ξ) ξ` for any
`u : Lp ℂ 2 (addHaarProb G)` (`results.tex` Theorem 3.2). -/
theorem hasSum_plancherel_charLp2 {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    (u : Lp ℂ 2 (addHaarProb G)) :
    HasSum
      (fun ξ : PontryaginDual (Multiplicative G) ↦
        ((compactSubgroupFourierDuality hH).systemG.plancherel u :
          PontryaginDual (Multiplicative G) → ℂ) ξ • charLp2 ξ)
      u := by
  classical
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  have _ : Countable (PontryaginDual (Multiplicative G)) := countable_of_discrete_sigmaCompact _
  have _ : MeasurableSingletonClass (PontryaginDual (Multiplicative G)) := inferInstance
  let eSeq : Lp ℂ 2 (addHaarProb G) ≃ₗᵢ[ℂ]
      lp (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) 2 :=
    (compactSubgroupFourierDuality hH).systemG.plancherel.trans
      (lpCountEquiv (PontryaginDual (Multiplicative G)))
  have hchar : ∀ ξ : PontryaginDual (Multiplicative G),
      eSeq (charLp2 ξ) =
        lp.single (E := fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) 2 ξ (1 : ℂ) := fun ξ ↦ by
    ext η
    have hf1 : MemLp (fun x : G ↦ (ξ (Multiplicative.ofAdd x) : ℂ)) 1
        (compactSubgroupFourierDuality hH).systemG.μA := memLp_char ξ 1
    have hf2 : MemLp (fun x : G ↦ (ξ (Multiplicative.ofAdd x) : ℂ)) 2
        (compactSubgroupFourierDuality hH).systemG.μA := memLp_char ξ 2
    have hae :=
      (compactSubgroupFourierDuality hH).systemG.plancherel_ae_eq_fourierTransform hf1 hf2
    have hpt := eq_of_ae_count hae η
    have hcoe : (eSeq (charLp2 ξ) : PontryaginDual (Multiplicative G) → ℂ) η =
        ((compactSubgroupFourierDuality hH).systemG.plancherel (hf2.toLp _) :
          PontryaginDual (Multiplicative G) → ℂ) η := rfl
    rw [hcoe, hpt]
    have hint : (∫ x, (ξ (Multiplicative.ofAdd x) : ℂ) *
        star (η (Multiplicative.ofAdd x) : ℂ) ∂(compactSubgroupFourierDuality hH).systemG.μA) =
        ∫ x, star ((η * ξ⁻¹) (Multiplicative.ofAdd x) : ℂ)
          ∂(compactSubgroupFourierDuality hH).systemG.μA := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, Circle.coe_mul, star_mul,
        Circle.coe_inv_eq_conj, RCLike.star_def, Complex.conj_conj, mul_comm]
    have hsep : ∀ χ : PontryaginDual (Multiplicative G),
        χ ≠ 1 → ∃ y : G, χ (Multiplicative.ofAdd y) ≠ 1 := fun χ hχ ↦ by
      by_contra hall; push Not at hall
      exact hχ (PontryaginDual.ext fun y ↦ hall y.toAdd)
    have _ : IsProbabilityMeasure (compactSubgroupFourierDuality hH).systemG.μA :=
      isProbabilityMeasure_addHaarProb G
    rw [hint, (compactSubgroupFourierDuality hH).systemG.integral_pair_star_of_prob hsep (η * ξ⁻¹)]
    by_cases hη : η = ξ <;> simp [hη, mul_inv_eq_one]
  let coeff : lp (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) 2 := eSeq u
  have hsum_lp :
      HasSum (fun ξ : PontryaginDual (Multiplicative G) ↦
        coeff ξ • lp.single (E := fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) 2 ξ (1 : ℂ))
        coeff := by
    have h0 := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) coeff
    have hsingle : ∀ ξ : PontryaginDual (Multiplicative G),
        lp.single (E := fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) 2 ξ (coeff ξ) =
          coeff ξ •
            lp.single (E := fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) 2 ξ (1 : ℂ) :=
      fun ξ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
    simpa only [hsingle] using h0
  have hsum_G := hsum_lp.map eSeq.symm.toLinearMap.toAddMonoidHom eSeq.symm.continuous
  rw [show eSeq.symm.toLinearMap.toAddMonoidHom coeff = u from eSeq.symm_apply_apply u] at hsum_G
  exact hsum_G.congr_fun fun ξ ↦ by
    symm
    change eSeq.symm
      (coeff ξ • lp.single (E := fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) 2 ξ (1 : ℂ)) = _
    rw [map_smul, ← hchar ξ, eSeq.symm_apply_apply]
    rfl

end CompactSubgroupDuality

/-! ### 3. Cardinal Interpolation Duality on `ℝ` and `hℤ` (`cardinalSubgroupFourierDuality`) -/

section CardinalSubgroupDuality

/-- Borel measurable space on `PontryaginDual (Multiplicative ℝ)`. -/
local instance instMeasurableSpacePontryaginDualReal :
    MeasurableSpace (PontryaginDual (Multiplicative ℝ)) :=
  borel (PontryaginDual (Multiplicative ℝ))

/-- Borel space witness on `PontryaginDual (Multiplicative ℝ)`. -/
local instance instBorelSpacePontryaginDualReal :
    BorelSpace (PontryaginDual (Multiplicative ℝ)) :=
  ⟨rfl⟩

/-- Scaled counting measure `h • Measure.count` on the discrete subgroup `AddSubgroup.zmultiples h`
of `ℝ` (`examples.tex` §4.2: `h ∑_{m ∈ ℤ} δ_{hm}`). -/
@[expose]
def cardinalSubgroupMeasure (h : ℝ) : Measure (AddSubgroup.zmultiples h) :=
  ENNReal.ofReal h • Measure.count

@[simp]
theorem cardinalSubgroupMeasure_singleton (h : ℝ) (x : AddSubgroup.zmultiples h) :
    cardinalSubgroupMeasure h ({x} : Set (AddSubgroup.zmultiples h)) = ENNReal.ofReal h := by
  simp [cardinalSubgroupMeasure]

private lemma isAddHaarMeasure_count_zmultiples (h : ℝ) :
    (Measure.count : Measure (AddSubgroup.zmultiples h)).IsAddHaarMeasure := by
  have _ : Countable (AddSubgroup.zmultiples h) :=
    Set.countable_coe_iff.mpr (Set.countable_range fun m : ℤ ↦ m • h)
  have _ : IsFiniteMeasureOnCompacts (Measure.count : Measure (AddSubgroup.zmultiples h)) :=
    ⟨fun K hK ↦ Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  have _ : (Measure.count : Measure (AddSubgroup.zmultiples h)).IsOpenPosMeasure :=
    ⟨fun U _ ⟨x, hx⟩ h0 ↦ one_ne_zero <| nonpos_iff_eq_zero.mp <| by
      have hle := measure_mono (Set.singleton_subset_iff.mpr hx) (μ := Measure.count)
      rwa [Measure.count_singleton, h0] at hle⟩
  exact ⟨⟩

private lemma regular_count_zmultiples (h : ℝ) :
    (Measure.count : Measure (AddSubgroup.zmultiples h)).Regular := by
  have _ : Countable (AddSubgroup.zmultiples h) :=
    Set.countable_coe_iff.mpr (Set.countable_range fun m : ℤ ↦ m • h)
  have _ : SecondCountableTopology (AddSubgroup.zmultiples h) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Measure.regular_of_isAddLeftInvariant (K := {(0 : AddSubgroup.zmultiples h)})
    isCompact_singleton
    (by rw [(isOpen_discrete {(0 : AddSubgroup.zmultiples h)}).interior_eq]; exact ⟨0, rfl⟩)
    (by simp)

theorem isAddHaarMeasure_cardinalSubgroupMeasure {h : ℝ} (hh : 0 < h) :
    (cardinalSubgroupMeasure h).IsAddHaarMeasure := by
  have _ := isAddHaarMeasure_count_zmultiples h
  exact Measure.IsAddHaarMeasure.smul Measure.count
    (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top

theorem regular_cardinalSubgroupMeasure (h : ℝ) :
    (cardinalSubgroupMeasure h).Regular := by
  have _ := regular_count_zmultiples h
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

/-- Additive isomorphism `ℤ ≃+ AddSubgroup.zmultiples h` sending `m ↦ m • h = m * h` for `h > 0`. -/
def cardinalLatticeAddEquiv {h : ℝ} (hh : 0 < h) : ℤ ≃+ AddSubgroup.zmultiples h :=
  AddEquiv.ofBijective
    ({ toFun := fun m ↦ ⟨m • h, AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩⟩
       map_zero' := by ext; simp
       map_add' := fun m n ↦ by ext; simp [zsmul_eq_mul, add_mul] } :
      ℤ →+ AddSubgroup.zmultiples h)
    ⟨fun m n hmn ↦ by
        have hv : (m : ℝ) * h = (n : ℝ) * h := by
          simpa [zsmul_eq_mul] using congrArg Subtype.val hmn
        exact_mod_cast mul_right_cancel₀ hh.ne' hv,
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        exact ⟨m, rfl⟩⟩

@[simp]
theorem cardinalLatticeAddEquiv_apply_coe {h : ℝ} (hh : 0 < h) (m : ℤ) :
    (cardinalLatticeAddEquiv hh m : ℝ) = (m : ℝ) * h :=
  zsmul_eq_mul h m

/-- `cardinalLatticeAddEquiv hh` is measure-preserving from `ENNReal.ofReal h • Measure.count` on
`ℤ` to `cardinalSubgroupMeasure h`. -/
theorem measurePreserving_cardinalLatticeAddEquiv {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (cardinalLatticeAddEquiv hh)
      (ENNReal.ofReal h • (Measure.count : Measure ℤ)) (cardinalSubgroupMeasure h) := by
  dsimp only [cardinalSubgroupMeasure]
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, smul_apply, smul_apply,
    ← (measurePreserving_count_of_equiv (cardinalLatticeAddEquiv hh).toEquiv).map_eq,
    Measure.map_apply (measurable_of_countable _) hs]
  rfl

/-- Characterization of the dual annihilator `(hℤ)⊥ ≤ PontryaginDual (Multiplicative ℝ)` under
`PontryaginDual.realMulEquiv`: `ξ` annihilates `hℤ` iff `ξ ∈ (1/h)ℤ` (`examples.tex` line 64). -/
theorem mem_cardinalAnnihilator_iff {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ) ∈
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup ↔
      ∃ j : ℤ, ξ = (j : ℝ) / h := by
  rw [PontryaginDual.mem_dualAnnihilator_iff]
  constructor
  · intro hmem
    have hval := hmem (Multiplicative.ofAdd h) (AddSubgroup.mem_zmultiples h)
    rw [PontryaginDual.realMulEquiv_apply, toAdd_ofAdd, toAdd_ofAdd] at hval
    have h0 : ((ξ * h : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0))
        (by simpa [AddCircle.toCircle_zero] using hval)
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨j, hj⟩ := h0
    have hj' : (j : ℝ) = ξ * h := by simpa [zsmul_eq_mul] using hj
    exact ⟨j, eq_div_of_mul_eq hh.ne' hj'.symm⟩
  · rintro ⟨j, rfl⟩ x hx
    have hx_add : x.toAdd ∈ AddSubgroup.zmultiples h := hx
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_add
    have hx_eq : x.toAdd = (m : ℝ) * h := by simpa [zsmul_eq_mul] using hm.symm
    rw [PontryaginDual.realMulEquiv_apply, toAdd_ofAdd, hx_eq]
    have hprod : (j : ℝ) / h * ((m : ℝ) * h) = ((j * m : ℤ) : ℝ) := by
      push_cast; field_simp [hh.ne']
    rw [hprod]
    have hzero : (((j * m : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨j * m, by simp [zsmul_eq_mul]⟩
    rw [hzero, AddCircle.toCircle_zero]

/-- Topological group isomorphism `Multiplicative ℤ ≃ₜ* dualAnnihilator (hℤ)` sending `j` to the
character `x ↦ e^{2π i (j/h) x}` (`examples.tex` §4.2). -/
def cardinalAnnihilatorEquiv {h : ℝ} (hh : 0 < h) :
    Multiplicative ℤ ≃ₜ*
      PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup := by
  let emb : Multiplicative ℤ →*
      PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup :=
    { toFun := fun j ↦
        ⟨PontryaginDual.realMulEquiv (Multiplicative.ofAdd ((j.toAdd : ℝ) / h)),
          (mem_cardinalAnnihilator_iff hh _).mpr ⟨j.toAdd, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun a b ↦ by
        apply Subtype.ext
        change PontryaginDual.realMulEquiv (Multiplicative.ofAdd (((a * b).toAdd : ℝ) / h)) =
          PontryaginDual.realMulEquiv (Multiplicative.ofAdd ((a.toAdd : ℝ) / h)) *
            PontryaginDual.realMulEquiv (Multiplicative.ofAdd ((b.toAdd : ℝ) / h))
        rw [← map_mul, ← ofAdd_add, toAdd_mul, Int.cast_add, add_div] }
  have hinj : Function.Injective emb := fun a b hab ↦ by
    have h1 := PontryaginDual.realMulEquiv.injective (congrArg Subtype.val hab)
    have h2 : (a.toAdd : ℝ) / h = (b.toAdd : ℝ) / h := Multiplicative.ofAdd.injective h1
    have h3 : (a.toAdd : ℝ) = (b.toAdd : ℝ) := (div_left_inj₀ hh.ne').mp h2
    exact Multiplicative.toAdd.injective (Int.cast_injective h3)
  have hsurj : Function.Surjective emb := fun ⟨χ, hχ⟩ ↦ by
    let ξ : ℝ := (PontryaginDual.realMulEquiv.symm χ).toAdd
    have hχ_eq : PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ) = χ :=
      PontryaginDual.realMulEquiv.apply_symm_apply χ
    obtain ⟨j, hj⟩ := (mem_cardinalAnnihilator_iff hh ξ).mp (hχ_eq.symm ▸ hχ)
    refine ⟨Multiplicative.ofAdd j, Subtype.ext ?_⟩
    change PontryaginDual.realMulEquiv (Multiplicative.ofAdd ((j : ℝ) / h)) = χ
    rw [← hj, hχ_eq]
  let eqv := MulEquiv.ofBijective emb ⟨hinj, hsurj⟩
  have hdisc : DiscreteTopology
      (PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup) := by
    let φ : PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup →
        AddSubgroup.zmultiples (1 / h) := fun χ ↦
      ⟨(PontryaginDual.realMulEquiv.symm χ.1).toAdd, by
        have hχ_eq : PontryaginDual.realMulEquiv
            (Multiplicative.ofAdd (PontryaginDual.realMulEquiv.symm χ.1).toAdd) = χ.1 :=
          PontryaginDual.realMulEquiv.apply_symm_apply χ.1
        obtain ⟨j, hj⟩ := (mem_cardinalAnnihilator_iff hh _).mp (hχ_eq.symm ▸ χ.2)
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨j, by rw [hj, zsmul_eq_mul, mul_one_div]⟩⟩
    have hφ_cont : Continuous φ :=
      (continuous_toAdd.comp (PontryaginDual.realMulEquiv.symm.continuous.comp
        continuous_subtype_val)).subtype_mk _
    have hφ_inj : Function.Injective φ := fun a b hab ↦ Subtype.ext <|
      PontryaginDual.realMulEquiv.symm.injective <|
        Multiplicative.toAdd.injective (congrArg Subtype.val hab)
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    have himg : s = φ ⁻¹' (φ '' s) := (Set.preimage_image_eq s hφ_inj).symm
    rw [himg]
    exact (isOpen_discrete (φ '' s)).preimage hφ_cont
  exact
    { toMulEquiv := eqv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem cardinalAnnihilatorEquiv_apply_val {h : ℝ} (hh : 0 < h) (j : Multiplicative ℤ) :
    (cardinalAnnihilatorEquiv hh j).1 =
      PontryaginDual.realMulEquiv (Multiplicative.ofAdd ((j.toAdd : ℝ) / h)) := by
  delta cardinalAnnihilatorEquiv
  rfl

/-- Topological group isomorphism `Multiplicative (AddCircle (1 / h)) ≃ₜ*
(PontryaginDual (Multiplicative ℝ) ⧸ dualAnnihilator (hℤ))` (`examples.tex` line 64). -/
def cardinalQuotientEquiv {h : ℝ} (hh : 0 < h) :
    Multiplicative (AddCircle (1 / h)) ≃ₜ*
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup) := by
  let Perp := PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup
  let fwdAdd : AddCircle (1 / h) →+ Additive (PontryaginDual (Multiplicative ℝ) ⧸ Perp) :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 / h))
      { toFun := fun t ↦ Additive.ofMul
          (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t)))
        map_zero' := by simp
        map_add' := fun a b ↦ by
          change Additive.ofMul (QuotientGroup.mk
            (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (a + b)))) = _
          rw [ofAdd_add, map_mul, QuotientGroup.mk_mul, ofMul_mul] }
      fun t ht ↦ by
        change Additive.ofMul (QuotientGroup.mk
          (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) = 0
        rw [ofMul_eq_zero, QuotientGroup.eq_one_iff, mem_cardinalAnnihilator_iff hh]
        obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
        exact ⟨j, by rw [zsmul_eq_mul, mul_one_div]⟩
  let bwd : (PontryaginDual (Multiplicative ℝ) ⧸ Perp) →* Multiplicative (AddCircle (1 / h)) :=
    QuotientGroup.lift Perp
      { toFun := fun χ ↦ Multiplicative.ofAdd
          (((PontryaginDual.realMulEquiv.symm χ).toAdd : ℝ) : AddCircle (1 / h))
        map_one' := by simp
        map_mul' := fun χ₁ χ₂ ↦ by
          change Multiplicative.ofAdd
            (((PontryaginDual.realMulEquiv.symm (χ₁ * χ₂)).toAdd : ℝ) : AddCircle (1 / h)) = _
          rw [map_mul, toAdd_mul, QuotientAddGroup.mk_add, ofAdd_add] }
      fun χ hχ ↦ by
        change Multiplicative.ofAdd
          (((PontryaginDual.realMulEquiv.symm χ).toAdd : ℝ) : AddCircle (1 / h)) = 1
        rw [ofAdd_eq_one, AddCircle.coe_eq_zero_iff]
        have hχ_eq : PontryaginDual.realMulEquiv
            (Multiplicative.ofAdd (PontryaginDual.realMulEquiv.symm χ).toAdd) = χ :=
          PontryaginDual.realMulEquiv.apply_symm_apply χ
        obtain ⟨j, hj⟩ := (mem_cardinalAnnihilator_iff hh _).mp (hχ_eq.symm ▸ hχ)
        exact ⟨j, by rw [hj, zsmul_eq_mul, mul_one_div]⟩
  exact
    { toFun := fun q ↦ Additive.toMul (fwdAdd q.toAdd), invFun := bwd
      left_inv := fun q ↦ by
        rw [show q = Multiplicative.ofAdd q.toAdd from rfl]
        refine QuotientAddGroup.induction_on q.toAdd fun t ↦ ?_
        change bwd (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
          Multiplicative.ofAdd (QuotientAddGroup.mk t)
        simp [bwd]
      right_inv := fun q ↦ QuotientGroup.induction_on q fun χ ↦ by
        change QuotientGroup.mk (PontryaginDual.realMulEquiv
          (Multiplicative.ofAdd (PontryaginDual.realMulEquiv.symm χ).toAdd)) = QuotientGroup.mk χ
        rw [ofAdd_toAdd, PontryaginDual.realMulEquiv.apply_symm_apply]
      map_mul' := fun a b ↦ by rw [toAdd_mul, map_add, toMul_add]
      continuous_toFun := by
        rw [show (fun q : Multiplicative (AddCircle (1 / h)) ↦ Additive.toMul (fwdAdd q.toAdd)) =
          (fun r : AddCircle (1 / h) ↦ Additive.toMul (fwdAdd r)) ∘ Multiplicative.toAdd from rfl]
        refine Continuous.comp ?_ continuous_toAdd
        rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff]
        exact continuous_toMul.comp (continuous_ofMul.comp
          (QuotientGroup.continuous_mk.comp (PontryaginDual.realMulEquiv.continuous.comp
            continuous_ofAdd)))
      continuous_invFun :=
        (QuotientGroup.isQuotientMap_mk Perp).continuous_iff.mpr
          (continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp
            (continuous_toAdd.comp PontryaginDual.realMulEquiv.symm.continuous))) }

@[simp]
theorem cardinalQuotientEquiv_mk {h : ℝ} (hh : 0 < h) (t : ℝ) :
    cardinalQuotientEquiv hh (Multiplicative.ofAdd (t : AddCircle (1 / h))) =
      QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t)) := by
  delta cardinalQuotientEquiv
  rfl

/-- Base canonical `SubgroupFourierDuality` for `(ℝ, hℤ)` with `h > 0`, before transporting dual
and annihilator Haar measures to `volume` and `Measure.count`. -/
def cardinalBaseSys {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    SubgroupFourierDuality ℝ (AddSubgroup.zmultiples h) := by
  have _ : (cardinalSubgroupMeasure h).IsAddHaarMeasure :=
    isAddHaarMeasure_cardinalSubgroupMeasure hh
  have _ : (cardinalSubgroupMeasure h).Regular := regular_cardinalSubgroupMeasure h
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative ℝ)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable ℝ
  exact canonicalSubgroupFourierDuality (AddSubgroup.zmultiples h).isClosed_of_discreteTopology
    (volume : Measure ℝ) (cardinalSubgroupMeasure h)

theorem cardinalBase_μG {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    (cardinalBaseSys hh).systemG.μA = (volume : Measure ℝ) := by
  have _ : (cardinalSubgroupMeasure h).IsAddHaarMeasure :=
    isAddHaarMeasure_cardinalSubgroupMeasure hh
  have _ : (cardinalSubgroupMeasure h).Regular := regular_cardinalSubgroupMeasure h
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative ℝ)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable ℝ
  exact canonicalSubgroupFourierDuality_μG
    (AddSubgroup.zmultiples h).isClosed_of_discreteTopology
    (volume : Measure ℝ) (cardinalSubgroupMeasure h)

theorem cardinalBase_μH {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    (cardinalBaseSys hh).systemH.μA = cardinalSubgroupMeasure h := by
  have _ : (cardinalSubgroupMeasure h).IsAddHaarMeasure :=
    isAddHaarMeasure_cardinalSubgroupMeasure hh
  have _ : (cardinalSubgroupMeasure h).Regular := regular_cardinalSubgroupMeasure h
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative ℝ)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable ℝ
  exact canonicalSubgroupFourierDuality_μH
    (AddSubgroup.zmultiples h).isClosed_of_discreteTopology
    (volume : Measure ℝ) (cardinalSubgroupMeasure h)

/-- Concrete `SubgroupFourierDuality` for `(ℝ, hℤ)` with `h > 0`, equipped with `volume` on `ℝ` and
`cardinalSubgroupMeasure h = h • Measure.count` on `hℤ` (`examples.tex` §4.2). -/
@[expose]
def cardinalSubgroupFourierDuality {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    SubgroupFourierDuality ℝ (AddSubgroup.zmultiples h) where
  isClosed_subgroup := (AddSubgroup.zmultiples h).isClosed_of_discreteTopology
  systemG := rebindFourierDualityPair (cardinalBaseSys hh).systemG
    (volume : Measure ℝ) (cardinalBase_μG hh) (cardinalBaseSys hh).systemG.μDual rfl
  systemH := rebindFourierDualityPair (cardinalBaseSys hh).systemH
    (cardinalSubgroupMeasure h) (cardinalBase_μH hh) (cardinalBaseSys hh).systemH.μDual rfl
  μPerp := (cardinalBaseSys hh).μPerp
  instHaarPerp := (cardinalBaseSys hh).instHaarPerp
  instSigmaFinitePerp := (cardinalBaseSys hh).instSigmaFinitePerp
  instInvInvariantPerp := (cardinalBaseSys hh).instInvInvariantPerp
  weil_lintegral := (cardinalBaseSys hh).weil_lintegral

/-- `PontryaginDual.realMulEquiv ∘ Multiplicative.ofAdd` is measure-preserving from Lebesgue
measure `volume : Measure ℝ` onto `(cardinalSubgroupFourierDuality hh).systemG.μDual`. -/
theorem measurePreserving_realMulEquiv {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    MeasurePreserving (fun ξ : ℝ ↦ PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ))
      (volume : Measure ℝ) (cardinalSubgroupFourierDuality hh).systemG.μDual := by
  let sys := cardinalSubgroupFourierDuality hh
  let _ := sys.systemG.instHaarDual
  have _ : SecondCountableTopology (PontryaginDual (Multiplicative ℝ)) :=
    secondCountableTopology_pontryaginDual ℝ
  let φR : ℝ → PontryaginDual (Multiplicative ℝ) :=
    fun ξ ↦ PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ)
  have hφR_cont : Continuous φR := PontryaginDual.realMulEquiv.continuous.comp continuous_ofAdd
  let νMul : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  have hνMul_eq : νMul = ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) := Measure.map_id
  have _ : νMul.IsHaarMeasure := by
    rw [hνMul_eq]; exact TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  let ν : Measure (PontryaginDual (Multiplicative ℝ)) := νMul.map PontryaginDual.realMulEquiv
  have _ : ν.IsHaarMeasure := PontryaginDual.realMulEquiv.isHaarMeasure_map νMul
  have hν_map : (volume : Measure ℝ).map φR = ν := by
    dsimp only [ν, νMul, φR]
    rw [Measure.map_map (map_continuous PontryaginDual.realMulEquiv).measurable
      continuous_ofAdd.measurable]
    rfl
  refine ⟨hφR_cont.measurable, ?_⟩
  rw [hν_map]
  let c : ℝ≥0 := Measure.haarScalarFactor sys.systemG.μDual ν
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure sys.systemG.μDual ν
  have hμ_eq : sys.systemG.μDual = (c : ℝ≥0∞) • ν :=
    Measure.isMulLeftInvariant_eq_smul sys.systemG.μDual ν
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) 1
  have hf1 : MemLp f 1 (volume : Measure ℝ) :=
    memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet (1 : ℂ) (Or.inr (by simp))
  have hf2 : MemLp f 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ) (Or.inr (by simp))
  have hf_int : Integrable f (volume : Measure ℝ) := memLp_one_iff_integrable.mp hf1
  have hft_real : ∀ ξ : ℝ, sys.systemG.fourierTransform f (φR ξ) = 𝓕 f ξ := fun ξ ↦ by
    rw [sys.systemG.fourierTransform_def, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [φR]
    rw [PontryaginDual.realMulEquiv_apply, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul, mul_comm _ (f x)]
    congr 1
    have hcoe : (AddCircle.toCircle ((ξ * x : ℝ) : AddCircle (1 : ℝ)) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * (ξ * x)) := by
      rw [← fourier_one (T := (1 : ℝ)), fourier_coe_apply]
      push_cast; ring_nf
    rw [RCLike.star_def, hcoe, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hnorm_f : eLpNorm f 2 (volume : Measure ℝ) = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
      hf2.aestronglyMeasurable]
    have hind : (fun x : ℝ ↦ ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal) = Set.indicator (Set.Ioc (0 : ℝ) 1) 1 := by
      ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1 <;> simp [f, hx]
    rw [hind, lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
    norm_num
  have hnorm_ν : eLpNorm (sys.systemG.fourierTransform f) 2 ν = 1 := by
    let eHomeo : ℝ ≃ₜ PontryaginDual (Multiplicative ℝ) :=
      { toFun := φR, invFun := fun χ ↦ (PontryaginDual.realMulEquiv.symm χ).toAdd
        left_inv := fun ξ ↦ by
          change (PontryaginDual.realMulEquiv.symm
            (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ))).toAdd = ξ
          rw [PontryaginDual.realMulEquiv.symm_apply_apply]; rfl
        right_inv := fun χ ↦ by
          dsimp only [φR]; rw [ofAdd_toAdd, PontryaginDual.realMulEquiv.apply_symm_apply]
        continuous_toFun := hφR_cont
        continuous_invFun := continuous_toAdd.comp PontryaginDual.realMulEquiv.symm.continuous }
    rw [← hν_map]
    change eLpNorm (sys.systemG.fourierTransform f) 2
        ((volume : Measure ℝ).map eHomeo.toMeasurableEquiv) = 1
    rw [eHomeo.toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure,
      show (sys.systemG.fourierTransform f ∘ eHomeo.toMeasurableEquiv) = 𝓕 f from funext hft_real,
      hf_int.eLpNorm_fourier_two_eq hf2, hnorm_f]
  have hnorm_μ : eLpNorm (sys.systemG.fourierTransform f) 2 sys.systemG.μDual = 1 := by
    have hf1G : MemLp f 1 sys.systemG.μA := hf1
    have hf2G : MemLp f 2 sys.systemG.μA := hf2
    have hae : (sys.systemG.plancherel (hf2G.toLp f) : _ → ℂ) =ᵐ[sys.systemG.μDual]
        sys.systemG.fourierTransform f :=
      (sys.systemG.plancherel_ae_eq_fourierTransform hf1G hf2G).trans
        (.of_forall fun ξ ↦ (sys.systemG.fourierTransform_def f ξ).symm)
    have hnorm_fG : eLpNorm f 2 sys.systemG.μA = 1 := hnorm_f
    rw [← eLpNorm_congr_ae hae, ← ENNReal.toReal_eq_one_iff, ← Lp.norm_def,
      sys.systemG.plancherel.norm_map, Lp.norm_def,
      eLpNorm_congr_ae hf2G.coeFn_toLp, hnorm_fG, ENNReal.toReal_one]
  rw [hμ_eq, eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc_pos.ne'),
    hnorm_ν, smul_eq_mul, mul_one] at hnorm_μ
  have hexp : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by
    simp [one_div]
  rw [hexp] at hnorm_μ
  have hc1 : (c : ℝ≥0∞) = 1 := by
    have hsq := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) hnorm_μ
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.one_rpow] at hsq
  rw [hμ_eq, hc1, one_smul]

/-- Quotient map `t ↦ QuotientGroup.mk (realMulEquiv (ofAdd t))` is measure-preserving from
`(volume : Measure ℝ).restrict (Set.Ico 0 (1 / h))` onto
`(cardinalSubgroupFourierDuality hh).systemH.μDual`, and `cardinalAnnihilatorEquiv hh` pushes
`Measure.count` onto `(cardinalSubgroupFourierDuality hh).μPerp` (`examples.tex` §4.2). -/
theorem measurePreserving_cardinalQuotient_and_annihilator {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    MeasurePreserving
      (fun t : ℝ ↦ QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t)))
      ((volume : Measure ℝ).restrict (Set.Ico 0 (1 / h)))
      (cardinalSubgroupFourierDuality hh).systemH.μDual ∧
    (cardinalSubgroupFourierDuality hh).μPerp = Measure.count := by
  let sys := cardinalSubgroupFourierDuality hh
  let Perp := PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup
  let Quot := PontryaginDual (Multiplicative ℝ) ⧸ Perp
  have _ : Fact (0 < 1 / h) := ⟨one_div_pos.mpr hh⟩
  let eQ := cardinalQuotientEquiv hh
  have _ : CompactSpace (Multiplicative (AddCircle (1 / h))) :=
    ⟨by rw [← Multiplicative.ofAdd.surjective.range_eq, ← Set.image_univ]
        exact isCompact_univ.image continuous_ofAdd⟩
  have _ : CompactSpace Quot :=
    ⟨by rw [← eQ.surjective.range_eq, ← Set.image_univ]; exact isCompact_univ.image eQ.continuous⟩
  let _ := sys.systemH.instHaarDual
  let _ := sys.instHaarPerp
  have _ : IsFiniteMeasure sys.systemH.μDual := inferInstance
  let g : AddSubgroup.zmultiples h → ℂ := Set.indicator {0} 1
  have hg1 : MemLp g 1 sys.systemH.μA :=
    memLp_indicator_const 1 (measurableSet_singleton 0).nullMeasurableSet (1 : ℂ) (Or.inr <| by
      change cardinalSubgroupMeasure h {0} ≠ ⊤
      simp [cardinalSubgroupMeasure])
  have hg2 : MemLp g 2 sys.systemH.μA :=
    memLp_indicator_const 2 (measurableSet_singleton 0).nullMeasurableSet (1 : ℂ) (Or.inr <| by
      change cardinalSubgroupMeasure h {0} ≠ ⊤
      simp [cardinalSubgroupMeasure])
  have hft_g : ∀ ξH : Quot, sys.systemH.fourierTransform g ξH = (h : ℂ) := fun ξH ↦ by
    have hcongr : (fun x : AddSubgroup.zmultiples h ↦ g x * star (quotCharEval ξH x : ℂ)) =
        Set.indicator {0} (fun _ ↦ (1 : ℂ)) := by
      ext x; by_cases hx : x = 0 <;> simp [g, hx]
    rw [sys.systemH.fourierTransform_def, hcongr, integral_indicator (measurableSet_singleton 0),
      setIntegral_const]
    have hμ0 : sys.systemH.μA.real {0} = h := by
      change (cardinalSubgroupMeasure h {0}).toReal = h
      simp [cardinalSubgroupMeasure, hh.le]
    rw [hμ0, Complex.real_smul, mul_one]
  have hnorm_g_sq : ‖hg2.toLp g‖ ^ 2 = h := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg2.coeFn_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
        hg2.aestronglyMeasurable]
    have hind : (fun x : AddSubgroup.zmultiples h ↦ ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        Set.indicator {0} 1 := by
      ext x; by_cases hx : x = 0 <;> simp [g, hx]
    have hμ0 : sys.systemH.μA {0} = ENNReal.ofReal h := by
      change cardinalSubgroupMeasure h {0} = ENNReal.ofReal h
      simp [cardinalSubgroupMeasure]
    rw [hind, lintegral_indicator_one (measurableSet_singleton 0), hμ0, ENNReal.toReal_ofNat,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hh.le, ← Real.sqrt_eq_rpow, Real.sq_sqrt hh.le]
  have hmass_H : sys.systemH.μDual Set.univ = ENNReal.ofReal (1 / h) := by
    have hae : (sys.systemH.plancherel (hg2.toLp g) : Quot → ℂ) =ᵐ[sys.systemH.μDual]
        fun _ ↦ (h : ℂ) :=
      (sys.systemH.plancherel_ae_eq_fourierTransform hg1 hg2).trans
        (.of_forall fun ξH ↦ (sys.systemH.fourierTransform_def g ξH).symm.trans (hft_g ξH))
    have hiso : ‖sys.systemH.plancherel (hg2.toLp g)‖ ^ 2 = h := by
      rw [sys.systemH.plancherel.norm_map, hnorm_g_sq]
    rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_const' (h : ℂ) two_ne_zero
      ENNReal.coe_ne_top] at hiso
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_mul] at hiso
    have hnorm_h : ‖(h : ℂ)‖ₑ.toReal = h := by
      rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg hh.le]
    rw [hnorm_h, mul_pow, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt ENNReal.toReal_nonneg] at hiso
    have hreal : (sys.systemH.μDual Set.univ).toReal = 1 / h := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
      calc h ^ 2 * (sys.systemH.μDual Set.univ).toReal = h := hiso
        _ = h ^ 2 * (1 / h) := by field_simp [hh.ne']
    rw [← ENNReal.ofReal_toReal (measure_ne_top sys.systemH.μDual Set.univ), hreal]
  -- Step 2: Pushforward of `volume` on `AddCircle (1 / h)` equals `sys.systemH.μDual`.
  let μCircMul : Measure (Multiplicative (AddCircle (1 / h))) :=
    Measure.map Multiplicative.ofAdd (volume : Measure (AddCircle (1 / h)))
  have hμCirc_eq : μCircMul =
      ((volume : Measure (AddCircle (1 / h))) : Measure (Multiplicative (AddCircle (1 / h)))) :=
    Measure.map_id
  have _ : μCircMul.IsHaarMeasure := by
    rw [hμCirc_eq]
    exact TauCeti.instIsHaarMeasureMultiplicative (volume : Measure (AddCircle (1 / h)))
  let νQ : Measure Quot := μCircMul.map eQ
  have _ : νQ.IsHaarMeasure := eQ.isHaarMeasure_map μCircMul
  have hνQ_univ : νQ Set.univ = ENNReal.ofReal (1 / h) := by
    rw [Measure.map_apply (map_continuous eQ).measurable MeasurableSet.univ, Set.preimage_univ,
      hμCirc_eq]
    exact AddCircle.measure_univ (1 / h)
  have hH_eq_νQ : sys.systemH.μDual = νQ :=
    (Measure.isMulLeftInvariant_eq_of_measure_univ_eq νQ sys.systemH.μDual
      (hνQ_univ.trans hmass_H.symm)).symm
  have hmp_Ico : MeasurePreserving
      (fun t : ℝ ↦ QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t)))
      ((volume : Measure ℝ).restrict (Set.Ico 0 (1 / h))) sys.systemH.μDual := by
    have hmp_mk : MeasurePreserving ((↑) : ℝ → AddCircle (1 / h))
        ((volume : Measure ℝ).restrict (Set.Ico 0 (1 / h)))
        (volume : Measure (AddCircle (1 / h))) := by
      rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      simpa [zero_add] using AddCircle.measurePreserving_mk (1 / h) 0
    have hmp_ofAdd : MeasurePreserving Multiplicative.ofAdd
        (volume : Measure (AddCircle (1 / h))) μCircMul := ⟨measurable_id, rfl⟩
    have hmp_eQ : MeasurePreserving eQ μCircMul νQ := ⟨(map_continuous eQ).measurable, rfl⟩
    rw [hH_eq_νQ]
    exact (hmp_eQ.comp (hmp_ofAdd.comp hmp_mk))
  refine ⟨hmp_Ico, ?_⟩
  -- Step 3: `sys.μPerp = Measure.count` by testing `weil_lintegral` on `φR '' Ico 0 (1 / h)`.
  have _ : DiscreteTopology
      (PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup) :=
    (cardinalAnnihilatorEquiv hh).toHomeomorph.discreteTopology
  have hcnt_mulZ : Countable (Multiplicative ℤ) :=
    Multiplicative.ofAdd.countable_iff.mp (inferInstance : Countable ℤ)
  have _ : Countable
      (PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup) :=
    (cardinalAnnihilatorEquiv hh).toEquiv.countable_iff.mp hcnt_mulZ
  let φR : ℝ → PontryaginDual (Multiplicative ℝ) :=
    fun ξ ↦ PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ)
  have hmpG := measurePreserving_realMulEquiv hh
  let S : Set (PontryaginDual (Multiplicative ℝ)) :=
    {χ | (PontryaginDual.realMulEquiv.symm χ).toAdd ∈ Set.Ico 0 (1 / h)}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ico.preimage
      (continuous_toAdd.comp PontryaginDual.realMulEquiv.symm.continuous).measurable
  let Φ : PontryaginDual (Multiplicative ℝ) → ℝ≥0∞ := S.indicator 1
  have hΦ_m : Measurable Φ := measurable_const.indicator hS_meas
  have hw := (sys.weil_lintegral hΦ_m.aemeasurable).2.2
  have hlhs : ∫⁻ ξ, Φ ξ ∂sys.systemG.μDual = ENNReal.ofReal (1 / h) := by
    rw [← hmpG.map_eq, lintegral_map hΦ_m hmpG.measurable]
    have hpre : (fun ξ : ℝ ↦ Φ (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ))) =
        Set.indicator (Set.Ico 0 (1 / h)) 1 := by
      ext ξ
      have hiff : φR ξ ∈ S ↔ ξ ∈ Set.Ico 0 (1 / h) := by simp [S, φR]
      by_cases hξ : ξ ∈ Set.Ico 0 (1 / h)
      · dsimp only [Φ]
        rw [Set.indicator_of_mem (hiff.mpr hξ), Set.indicator_of_mem hξ]
        rfl
      · dsimp only [Φ]
        rw [Set.indicator_of_notMem (mt hiff.mp hξ), Set.indicator_of_notMem hξ]
    rw [hpre, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero]
  have hrhs : (∫⁻ ξH, ∫⁻ ξPerp : Perp, Φ (ξH.out * ξPerp.1) ∂sys.μPerp ∂sys.systemH.μDual) =
      ENNReal.ofReal (1 / h) * sys.μPerp {(1 : Perp)} := by
    have hfib_m : AEMeasurable
        (fun ξH : Quot ↦ ∫⁻ ξPerp : Perp, Φ (ξH.out * ξPerp.1) ∂sys.μPerp)
        ((volume : Measure ℝ).restrict (Set.Ico 0 (1 / h)) |>.map
          (fun t : ℝ ↦ QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t)))) :=
      hmp_Ico.map_eq.symm ▸ (sys.weil_lintegral hΦ_m.aemeasurable).2.1
    rw [← hmp_Ico.map_eq, lintegral_map' hfib_m hmp_Ico.measurable.aemeasurable]
    have hfib : ∀ t ∈ Set.Ico (0 : ℝ) (1 / h),
        (∫⁻ ξPerp : Perp,
          Φ ((QuotientGroup.mk (φR t) : Quot).out * ξPerp.1) ∂sys.μPerp) =
          sys.μPerp {(1 : Perp)} := fun t ht ↦ by
      rw [← sys.lintegral_annihilator_coset_eq Φ rfl]
      have hind : (fun ξPerp : Perp ↦ Φ (φR t * ξPerp.1)) = Set.indicator {(1 : Perp)} 1 := by
        ext ξPerp
        obtain ⟨j, hj⟩ := (mem_cardinalAnnihilator_iff hh
          (PontryaginDual.realMulEquiv.symm ξPerp.1).toAdd).mp
            ((PontryaginDual.realMulEquiv.apply_symm_apply ξPerp.1).symm ▸ ξPerp.2)
        have hξ_eq : ξPerp.1 = φR ((j : ℝ) / h) := by
          dsimp only [φR]
          rw [← hj, ofAdd_toAdd, PontryaginDual.realMulEquiv.apply_symm_apply]
        have hmul_eq : φR t * ξPerp.1 = φR (t + (j : ℝ) / h) := by
          rw [hξ_eq]; dsimp only [φR]; rw [ofAdd_add, map_mul]
        have hmem_iff : φR t * ξPerp.1 ∈ S ↔ ξPerp = 1 := by
          rw [hmul_eq]
          have hS_t : φR (t + (j : ℝ) / h) ∈ S ↔ t + (j : ℝ) / h ∈ Set.Ico 0 (1 / h) := by
            simp [S, φR]
          rw [hS_t]
          constructor
          · rintro ⟨hlo, hhi⟩
            have hj_gt : (-1 : ℝ) < j := by
              have h1 : -(1 / h) < (j : ℝ) / h := by linarith [ht.2]
              exact (div_lt_div_iff_of_pos_right hh).mp (by simpa [neg_div] using h1)
            have hj_lt : (j : ℝ) < 1 := by
              have h2 : (j : ℝ) / h < 1 / h := by linarith [ht.1]
              exact (div_lt_div_iff_of_pos_right hh).mp h2
            have hj0 : j = 0 := by
              have hle1 : (-1 : ℤ) < j := by exact_mod_cast hj_gt
              have hle2 : j < (1 : ℤ) := by exact_mod_cast hj_lt
              omega
            apply Subtype.ext
            rw [hξ_eq, hj0]
            simp [φR]
          · rintro rfl
            have hj0 : (j : ℝ) / h = 0 := by
              have h1 : φR ((j : ℝ) / h) = 1 := hξ_eq.symm
              have h2 := PontryaginDual.realMulEquiv.injective (h1.trans (map_one _).symm)
              exact Multiplicative.ofAdd.injective h2
            simpa [hj0] using ht
        by_cases h1 : ξPerp = 1
        · dsimp only [Φ]
          rw [Set.indicator_of_mem (hmem_iff.mpr h1), Set.indicator_of_mem h1]
          rfl
        · dsimp only [Φ]
          rw [Set.indicator_of_notMem (mt hmem_iff.mp h1), Set.indicator_of_notMem h1]
      rw [hind, lintegral_indicator_one (measurableSet_singleton 1)]
    rw [setLIntegral_congr_fun measurableSet_Ico hfib, setLIntegral_const, Real.volume_Ico,
      sub_zero, mul_comm]
  rw [hlhs, hrhs] at hw
  have h1_eq : sys.μPerp {(1 : Perp)} = 1 := by
    have hpos : ENNReal.ofReal (1 / h) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hh)).ne'
    have hfin : ENNReal.ofReal (1 / h) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.mul_right_inj hpos hfin).mp (by simpa [one_div, mul_comm] using hw.symm)
  refine Measure.ext_of_singleton fun η ↦ ?_
  have hpre : ((fun ζ : Perp ↦ η * ζ) ⁻¹' {η}) = {(1 : Perp)} := by ext ζ; simp
  have hshift := measure_preimage_mul sys.μPerp η {η}
  rw [hpre, h1_eq] at hshift
  rw [← hshift, Measure.count_singleton]

end CardinalSubgroupDuality

end Papers.arxiv_2608_04853
