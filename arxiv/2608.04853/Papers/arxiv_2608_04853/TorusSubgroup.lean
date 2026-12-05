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

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import Papers.arxiv_2608_04853.GaussianCompact
public import Papers.arxiv_2608_04853.PeriodicSeriesBounds

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioning on a Subgroup of the Two-Dimensional Torus (Section 4.3)

This module formalizes Section 4.3 (`examples.tex` lines 103–138) of Daniel Winkle,
*"Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact Abelian Groups and
Gaussian Conditioning"* (`arXiv:2608.04853v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- Closed subgroup `H_n = {(a, n a) | a ∈ ℝ / ℤ}` of `𝕋²`, topological group isomorphism with
  `ℝ / ℤ`, and interval-integral representation of `addHaarProb (torusSubgroup n)`.
- Explicit dual `ℤ²`, annihilator `H_n⊥ = {(m, r) | m + n r = 0}`, quotient `ℤ`, and Fourier
  restriction `ĝ_n(l) = ∑_{q ∈ ℤ} f̂(l - n q, q)`.
- Sobolev conditioning operator `M_n` (`τ > 2`), coset and `(t, s)` multiplier formulas, `L²(𝕋²)`
  Fourier series, contractions, conditional expectation, and single-mode closed-form series.
-/

public section

noncomputable section

open AddCircle ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise Real

namespace Papers.arxiv_2608_04853

private lemma eq_of_ae_count_torus {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : α → β} (h : f =ᵐ[Measure.count] g) (i : α) : f i = g i := by
  by_contra hne
  have h0 : Measure.count {x | ¬f x = g x} = 0 := ae_iff.mp h
  have hle : Measure.count ({i} : Set α) ≤ Measure.count {x | ¬f x = g x} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [Measure.count_singleton i, h0] at hle
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

private lemma integral_count_tsum_torus {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (f : X → E) :
    ∫ x, f x ∂(Measure.count : Measure X) = ∑' x, f x := by
  by_cases hf : Integrable f Measure.count
  · rw [integral_countable hf]
    exact tsum_congr fun x ↦ by simp [measureReal_def]
  · have hns : ¬ Summable f := by
      rwa [← summable_norm_iff, ← integrable_count_iff]
    rw [integral_undef hf, tsum_eq_zero_of_not_summable hns]

/-! ### 1. Two-Dimensional Torus `𝕋²` and Subgroup `H_n` (`examples.tex` lines 104–107) -/

/-- The two-dimensional unit additive torus `𝕋² = (ℝ / ℤ) × (ℝ / ℤ)`. -/
abbrev Torus2 : Type := UnitAddCircle × UnitAddCircle

/-- Borel measurable space on `PontryaginDual (Multiplicative Torus2)`. -/
local instance instMeasurableSpacePontryaginDualTorus2 :
    MeasurableSpace (PontryaginDual (Multiplicative Torus2)) := borel _

/-- Borel space witness on `PontryaginDual (Multiplicative Torus2)`. -/
local instance instBorelSpacePontryaginDualTorus2 :
    BorelSpace (PontryaginDual (Multiplicative Torus2)) := ⟨rfl⟩

local instance instCountablePontryaginDualTorus2 :
    Countable (PontryaginDual (Multiplicative Torus2)) :=
  have _ := sigmaCompactSpace_pontryaginDual_of_secondCountable Torus2
  countable_of_discrete_sigmaCompact _

section TorusAndSubgroup

/-- Additive homomorphism `a ↦ (a, n • a)` from `ℝ / ℤ` into `𝕋²`. -/
def torusSubgroupHom (n : ℕ) : UnitAddCircle →+ Torus2 where
  toFun a := (a, n • a)
  map_zero' := by simp
  map_add' a b := by ext <;> simp

@[simp] theorem torusSubgroupHom_apply (n : ℕ) (a : UnitAddCircle) :
    torusSubgroupHom n a = (a, n • a) := by delta torusSubgroupHom; rfl

/-- One-dimensional winding subgroup `H_n := {(a, n a) ∈ 𝕋² | a ∈ ℝ / ℤ}` (`examples.tex` line
104). -/
def torusSubgroup (n : ℕ) : AddSubgroup Torus2 := (torusSubgroupHom n).range

@[simp] theorem mem_torusSubgroup_iff (n : ℕ) (p : Torus2) :
    p ∈ torusSubgroup n ↔ p.2 = n • p.1 :=
  ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; rfl, fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩⟩

/-- Closedness of `torusSubgroup n` in `𝕋²`. -/
theorem isClosed_torusSubgroup (n : ℕ) : IsClosed (torusSubgroup n : Set Torus2) := by
  have hset : (torusSubgroup n : Set Torus2) = {p : Torus2 | p.2 = n • p.1} :=
    Set.ext (mem_torusSubgroup_iff n)
  rw [hset]
  exact isClosed_eq continuous_snd ((continuous_nsmul n).comp continuous_fst)

/-- Compactness of `torusSubgroup n`. -/
instance instCompactSpaceTorusSubgroup (n : ℕ) : CompactSpace (torusSubgroup n) :=
  isCompact_iff_compactSpace.mp (isClosed_torusSubgroup n).isCompact

/-- Borel measurable space on `PontryaginDual (Multiplicative (torusSubgroup n))`. -/
instance instMeasurableSpacePontryaginDualTorusSubgroup (n : ℕ) :
    MeasurableSpace (PontryaginDual (Multiplicative (torusSubgroup n))) := borel _

/-- Borel space witness on `PontryaginDual (Multiplicative (torusSubgroup n))`. -/
instance instBorelSpacePontryaginDualTorusSubgroup (n : ℕ) :
    BorelSpace (PontryaginDual (Multiplicative (torusSubgroup n))) := ⟨rfl⟩

/-- Borel measurable space on `Ĝ / H_n⊥` for `G = 𝕋²` and `H_n = torusSubgroup n`. -/
instance instMeasurableSpaceTorusQuot (n : ℕ) :
    MeasurableSpace (PontryaginDual (Multiplicative Torus2) ⧸
      PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) := borel _

/-- Borel space witness on `Ĝ / H_n⊥` for `G = 𝕋²` and `H_n = torusSubgroup n`. -/
instance instBorelSpaceTorusQuot (n : ℕ) :
    BorelSpace (PontryaginDual (Multiplicative Torus2) ⧸
      PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) := ⟨rfl⟩

instance instDiscreteTopologyTorusQuot (n : ℕ) :
    DiscreteTopology (PontryaginDual (Multiplicative Torus2) ⧸
      PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) :=
  let eQ := quotientAnnihilatorEquivSubgroupDual (isClosed_torusSubgroup n)
  discreteTopology_iff_forall_isOpen.mpr fun _ ↦ eQ.toHomeomorph.isOpen_image.mp (isOpen_discrete _)

instance instCountableTorusAnnihilator (n : ℕ) :
    Countable (PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) := Subtype.countable

instance instCountableTorusQuot (n : ℕ) :
    Countable (PontryaginDual (Multiplicative Torus2) ⧸
      PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) := by
  let eQ := quotientAnnihilatorEquivSubgroupDual (isClosed_torusSubgroup n)
  have _ := sigmaCompactSpace_pontryaginDual_of_secondCountable (torusSubgroup n)
  have _ : Countable (PontryaginDual (Multiplicative (torusSubgroup n))) :=
    countable_of_discrete_sigmaCompact _
  exact eQ.toEquiv.countable_iff.mpr inferInstance

/-- Additive group isomorphism `ℝ / ℤ ≃+ H_n` sending `a ↦ (a, n • a)`. -/
def torusSubgroupAddEquiv (n : ℕ) : UnitAddCircle ≃+ torusSubgroup n where
  toFun a := ⟨(a, n • a), ⟨a, rfl⟩⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((mem_torusSubgroup_iff n p.1).mp p.2).symm)
  map_add' _ _ := by ext1; ext <;> simp

@[simp] theorem torusSubgroupAddEquiv_apply_coe (n : ℕ) (a : UnitAddCircle) :
    (torusSubgroupAddEquiv n a : Torus2) = (a, n • a) := by delta torusSubgroupAddEquiv; rfl

@[simp] theorem torusSubgroupAddEquiv_symm_apply (n : ℕ) (p : torusSubgroup n) :
    (torusSubgroupAddEquiv n).symm p = p.1.1 := by delta torusSubgroupAddEquiv; rfl

/-- Homeomorphism `ℝ / ℤ ≃ₜ H_n` underlying `torusSubgroupAddEquiv n`. -/
def torusSubgroupHomeo (n : ℕ) : UnitAddCircle ≃ₜ torusSubgroup n where
  toEquiv := (torusSubgroupAddEquiv n).toEquiv
  continuous_toFun :=
    (continuous_id.prodMk (continuous_nsmul n)).subtype_mk fun a ↦ ⟨a, rfl⟩
  continuous_invFun := continuous_fst.comp continuous_subtype_val

/-- Agreement of `haarAddCircle` and `volume` on `UnitAddCircle`. -/
theorem haarAddCircle_unit_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- Agreement of `addHaarProb UnitAddCircle` with `volume`. -/
theorem addHaarProb_unitAddCircle :
    addHaarProb UnitAddCircle = (volume : Measure UnitAddCircle) := by
  have _ : (volume : Measure UnitAddCircle).IsAddLeftInvariant :=
    haarAddCircle_unit_eq_volume ▸ inferInstance
  exact (eq_addHaarProb_of_isProbabilityMeasure (volume : Measure UnitAddCircle)).symm

/-- Agreement of `addHaarProb Torus2` with the product Lebesgue probability measure on
`(ℝ / ℤ) × (ℝ / ℤ)`. -/
theorem addHaarProb_torus2 :
    addHaarProb Torus2 =
      (volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle) := by
  have _ : (volume : Measure UnitAddCircle).IsAddLeftInvariant :=
    haarAddCircle_unit_eq_volume ▸ inferInstance
  exact (eq_addHaarProb_of_isProbabilityMeasure
    ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))).symm

/-- `torusSubgroupAddEquiv n` is measure-preserving from `volume` on `ℝ / ℤ` to
`addHaarProb (torusSubgroup n)` (`examples.tex` line 105). -/
theorem measurePreserving_torusSubgroupAddEquiv (n : ℕ) :
    MeasurePreserving (torusSubgroupAddEquiv n) (volume : Measure UnitAddCircle)
      (addHaarProb (torusSubgroup n)) := by
  have _ : (volume : Measure UnitAddCircle).IsAddLeftInvariant :=
    haarAddCircle_unit_eq_volume ▸ inferInstance
  have hm : Measurable (torusSubgroupAddEquiv n) := (torusSubgroupHomeo n).continuous.measurable
  let μ' : Measure (torusSubgroup n) :=
    (volume : Measure UnitAddCircle).map (torusSubgroupAddEquiv n)
  have _ : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : μ'.IsAddLeftInvariant := by
    refine ⟨fun x ↦ ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_const_add x) hs, Measure.map_apply hm hs,
      Measure.map_apply hm (hs.preimage (measurable_const_add x))]
    let a : UnitAddCircle := (torusSubgroupAddEquiv n).symm x
    have hpre : (torusSubgroupAddEquiv n ⁻¹' ((x + ·) ⁻¹' s)) =
        (a + ·) ⁻¹' (torusSubgroupAddEquiv n ⁻¹' s) := by
      ext b
      simp only [Set.mem_preimage]
      have hx : torusSubgroupAddEquiv n a = x := (torusSubgroupAddEquiv n).apply_symm_apply x
      rw [← hx, ← map_add]
    rw [hpre, measure_preimage_add]
  exact ⟨hm, eq_addHaarProb_of_isProbabilityMeasure μ'⟩

/-- Normalized Haar integral on `H_n` expressed as the interval integral `∫_0^1 f(a, n a) da`
(`examples.tex` line 105). -/
theorem integral_torusSubgroup_eq_intervalIntegral (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : torusSubgroup n → E) :
    ∫ p, f p ∂addHaarProb (torusSubgroup n) =
      ∫ a : ℝ in (0 : ℝ)..1, f (torusSubgroupAddEquiv n (a : UnitAddCircle)) := by
  have hmp := measurePreserving_torusSubgroupAddEquiv n
  rw [← hmp.integral_comp (torusSubgroupHomeo n).measurableEmbedding f,
    ← UnitAddCircle.intervalIntegral_preimage 0
      (fun a : UnitAddCircle ↦ f (torusSubgroupAddEquiv n a)),
    zero_add]

end TorusAndSubgroup

/-! ### 2. Pontryagin Dual `ℤ²`, Annihilator `H_n⊥`, and Quotient `ℤ` (`examples.tex` lines
106–112) -/

section TorusDualIsomorphisms

/-- Two-dimensional Fourier character `(x, y) ↦ e^{2π i (m x + l y)}` on `𝕋²` as an element of
`PontryaginDual (Multiplicative Torus2)`. -/
def torus2Char (p : ℤ × ℤ) : PontryaginDual (Multiplicative Torus2) where
  toFun z :=
    TauCeti.fourierPontryaginDual p.1 (Multiplicative.ofAdd (Multiplicative.toAdd z).1) *
      TauCeti.fourierPontryaginDual p.2 (Multiplicative.ofAdd (Multiplicative.toAdd z).2)
  map_one' := by simp
  map_mul' z w := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    ((map_continuous (TauCeti.fourierPontryaginDual p.1)).comp
      (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).mul
      ((map_continuous (TauCeti.fourierPontryaginDual p.2)).comp
        (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd)))

@[simp]
theorem coe_torus2Char (p : ℤ × ℤ) (z : Torus2) :
    (torus2Char p (Multiplicative.ofAdd z) : ℂ) = fourier p.1 z.1 * fourier p.2 z.2 := by
  change (TauCeti.fourierPontryaginDual p.1 (Multiplicative.ofAdd z.1) *
      TauCeti.fourierPontryaginDual p.2 (Multiplicative.ofAdd z.2) : ℂ) = _
  simp

theorem coe_torus2Char_real (p : ℤ × ℤ) (x y : ℝ) :
    (torus2Char p (Multiplicative.ofAdd ((x : UnitAddCircle), (y : UnitAddCircle))) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℝ) * x + (p.2 : ℝ) * y)) := by
  rw [coe_torus2Char, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast; ring

@[simp]
theorem torus2Char_zero : torus2Char (0, 0) = 1 := by
  ext z
  simpa using coe_torus2Char (0, 0) z.toAdd

theorem torus2Char_add (p q : ℤ × ℤ) :
    torus2Char (p + q) = torus2Char p * torus2Char q := by
  ext z
  rw [PontryaginDual.mul_apply, Circle.coe_mul]
  change (torus2Char (p + q) (Multiplicative.ofAdd z.toAdd) : ℂ) =
    (torus2Char p (Multiplicative.ofAdd z.toAdd) : ℂ) *
      (torus2Char q (Multiplicative.ofAdd z.toAdd) : ℂ)
  rw [coe_torus2Char, coe_torus2Char, coe_torus2Char, Prod.fst_add, Prod.snd_add,
    fourier_add, fourier_add]
  ring

theorem torus2Char_neg (p : ℤ × ℤ) :
    torus2Char (-p) = (torus2Char p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← torus2Char_add, neg_add_cancel]
  exact torus2Char_zero

private def torus2CharFst (χ : PontryaginDual (Multiplicative Torus2)) :
    PontryaginDual (Multiplicative UnitAddCircle) where
  toFun a := χ (Multiplicative.ofAdd (Multiplicative.toAdd a, 0))
  map_one' := by rw [toAdd_one, Prod.mk_zero_zero, ofAdd_zero, map_one]
  map_mul' a b := by
    have h : (Multiplicative.toAdd a + Multiplicative.toAdd b, (0 : UnitAddCircle)) =
        (Multiplicative.toAdd a, 0) + (Multiplicative.toAdd b, 0) :=
      Prod.ext rfl (add_zero 0).symm
    rw [toAdd_mul, h, ofAdd_add, map_mul]
  continuous_toFun :=
    (map_continuous χ).comp (continuous_ofAdd.comp (continuous_toAdd.prodMk continuous_const))

private def torus2CharSnd (χ : PontryaginDual (Multiplicative Torus2)) :
    PontryaginDual (Multiplicative UnitAddCircle) where
  toFun b := χ (Multiplicative.ofAdd (0, Multiplicative.toAdd b))
  map_one' := by rw [toAdd_one, Prod.mk_zero_zero, ofAdd_zero, map_one]
  map_mul' a b := by
    have h : ((0 : UnitAddCircle), Multiplicative.toAdd a + Multiplicative.toAdd b) =
        (0, Multiplicative.toAdd a) + (0, Multiplicative.toAdd b) :=
      Prod.ext (add_zero 0).symm rfl
    rw [toAdd_mul, h, ofAdd_add, map_mul]
  continuous_toFun :=
    (map_continuous χ).comp (continuous_ofAdd.comp (continuous_const.prodMk continuous_toAdd))

/-- Topological group isomorphism `Multiplicative (ℤ × ℤ) ≃ₜ* PontryaginDual (Multiplicative 𝕋²)`
(`examples.tex` line 106). -/
def torus2DualEquiv :
    Multiplicative (ℤ × ℤ) ≃ₜ* PontryaginDual (Multiplicative Torus2) where
  toFun p := torus2Char (Multiplicative.toAdd p)
  invFun χ := Multiplicative.ofAdd
    (Multiplicative.toAdd (TauCeti.fourierPontryaginDualEquiv.symm (torus2CharFst χ)),
     Multiplicative.toAdd (TauCeti.fourierPontryaginDualEquiv.symm (torus2CharSnd χ)))
  left_inv p := by
    let m := (Multiplicative.toAdd p).1
    let l := (Multiplicative.toAdd p).2
    have hp : p = Multiplicative.ofAdd (m, l) := by simp [m, l]
    have h1 : torus2CharFst (torus2Char (m, l)) = TauCeti.fourierPontryaginDual m := by
      ext a
      change (torus2Char (m, l) (Multiplicative.ofAdd (a.toAdd, 0)) : ℂ) = _
      simp
    have h2 : torus2CharSnd (torus2Char (m, l)) = TauCeti.fourierPontryaginDual l := by
      ext b
      change (torus2Char (m, l) (Multiplicative.ofAdd (0, b.toAdd)) : ℂ) = _
      simp
    rw [hp]
    dsimp only
    rw [toAdd_ofAdd, h1, h2]
    have hm : TauCeti.fourierPontryaginDual (T := (1 : ℝ)) m =
        TauCeti.fourierPontryaginDualEquiv (Multiplicative.ofAdd m) :=
      (TauCeti.fourierPontryaginDualEquiv_apply (T := (1 : ℝ)) (Multiplicative.ofAdd m)).symm
    have hl : TauCeti.fourierPontryaginDual (T := (1 : ℝ)) l =
        TauCeti.fourierPontryaginDualEquiv (Multiplicative.ofAdd l) :=
      (TauCeti.fourierPontryaginDualEquiv_apply (T := (1 : ℝ)) (Multiplicative.ofAdd l)).symm
    rw [hm, hl, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd, toAdd_ofAdd]
  right_inv χ := by
    have h1 := TauCeti.fourierPontryaginDualEquiv_apply_symm_apply (torus2CharFst χ)
    have h2 := TauCeti.fourierPontryaginDualEquiv_apply_symm_apply (torus2CharSnd χ)
    ext z
    dsimp only
    rw [toAdd_ofAdd]
    have hrhs : torus2Char
        (Multiplicative.toAdd (TauCeti.fourierPontryaginDualEquiv.symm (torus2CharFst χ)),
         Multiplicative.toAdd (TauCeti.fourierPontryaginDualEquiv.symm (torus2CharSnd χ))) z =
        χ z := by
      change TauCeti.fourierPontryaginDual
          (Multiplicative.toAdd (TauCeti.fourierPontryaginDualEquiv.symm (torus2CharFst χ)))
          (Multiplicative.ofAdd (z.toAdd).1) *
        TauCeti.fourierPontryaginDual
          (Multiplicative.toAdd (TauCeti.fourierPontryaginDualEquiv.symm (torus2CharSnd χ)))
          (Multiplicative.ofAdd (z.toAdd).2) = χ z
      rw [h1, h2]
      change χ (Multiplicative.ofAdd ((z.toAdd).1, 0)) *
        χ (Multiplicative.ofAdd (0, (z.toAdd).2)) = χ z
      have hz : Multiplicative.ofAdd ((z.toAdd).1, (0 : UnitAddCircle)) *
          Multiplicative.ofAdd ((0 : UnitAddCircle), (z.toAdd).2) = z := by
        rw [← ofAdd_add]
        have hp : ((z.toAdd).1, (0 : UnitAddCircle)) + (0, (z.toAdd).2) = z.toAdd :=
          Prod.ext (add_zero _) (zero_add _)
        rw [hp, ofAdd_toAdd]
      rw [← map_mul, hz]
    rw [hrhs]
  map_mul' p q := by
    rw [toAdd_mul, torus2Char_add]
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp]
theorem torus2DualEquiv_apply (p : ℤ × ℤ) :
    torus2DualEquiv (Multiplicative.ofAdd p) = torus2Char p := by
  delta torus2DualEquiv
  rfl

@[simp]
theorem torus2Char_symm_toAdd (χ : PontryaginDual (Multiplicative Torus2)) :
    torus2Char (Multiplicative.toAdd (torus2DualEquiv.symm χ)) = χ :=
  torus2DualEquiv.apply_symm_apply χ

theorem torus2Char_injective : Function.Injective torus2Char := fun _ _ h ↦
  Multiplicative.ofAdd.injective (torus2DualEquiv.injective h)

/-- Evaluation of `fourier r (n • a)` on `UnitAddCircle`. -/
private lemma fourier_nsmul_unit (r : ℤ) (n : ℕ) (a : UnitAddCircle) :
    fourier r (n • a) = fourier ((n : ℤ) * r) a := by
  rw [fourier_apply, fourier_apply]
  congr 2
  rw [← natCast_zsmul, smul_smul, mul_comm]

/-- Explicit characterization of the annihilator `H_n⊥ = {(m, r) ∈ ℤ² | m + n r = 0}`
(`examples.tex` line 112). -/
theorem mem_torusAnnihilator_iff (n : ℕ) (p : ℤ × ℤ) :
    torus2Char p ∈ PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup ↔
      p.1 + (n : ℤ) * p.2 = 0 := by
  rw [PontryaginDual.mem_dualAnnihilator_iff]
  constructor
  · intro h
    have hchar : TauCeti.fourierPontryaginDual (T := (1 : ℝ)) (p.1 + (n : ℤ) * p.2) =
        TauCeti.fourierPontryaginDual (T := (1 : ℝ)) 0 := by
      ext x
      have hx := congrArg (fun c : Circle ↦ (c : ℂ))
        (h (Multiplicative.ofAdd (x.toAdd, n • x.toAdd)) ⟨x.toAdd, rfl⟩)
      rw [coe_torus2Char, fourier_nsmul_unit, ← fourier_add, Circle.coe_one] at hx
      rw [TauCeti.coe_fourierPontryaginDual, TauCeti.coe_fourierPontryaginDual, fourier_zero, hx]
    exact TauCeti.fourierPontryaginDual_injective one_ne_zero hchar
  · intro h0 z hz
    obtain ⟨a, ha⟩ := hz
    have hz_eq : z = Multiplicative.ofAdd (a, n • a) :=
      Multiplicative.toAdd.injective (by simpa using ha.symm)
    rw [hz_eq]
    apply Circle.ext
    rw [coe_torus2Char, fourier_nsmul_unit, ← fourier_add, h0, fourier_zero, Circle.coe_one]

/-- Topological group isomorphism `Multiplicative ℤ ≃ₜ* H_n⊥` sending `q ↦ (-n q, q)`
(`examples.tex` line 112). -/
def torusAnnihilatorEquiv (n : ℕ) :
    Multiplicative ℤ ≃ₜ* PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup where
  toFun q :=
    ⟨torus2Char (-(n : ℤ) * q.toAdd, q.toAdd),
      (mem_torusAnnihilator_iff n _).mpr (by ring)⟩
  invFun η := Multiplicative.ofAdd (Multiplicative.toAdd (torus2DualEquiv.symm η.1)).2
  left_inv q := by
    dsimp only
    have h1 : torus2Char (-(n : ℤ) * q.toAdd, q.toAdd) =
        torus2DualEquiv (Multiplicative.ofAdd (-(n : ℤ) * q.toAdd, q.toAdd)) := rfl
    rw [h1, ContinuousMulEquiv.symm_apply_apply, toAdd_ofAdd, ofAdd_toAdd]
  right_inv η := by
    ext1
    set p := Multiplicative.toAdd (torus2DualEquiv.symm η.1)
    have hp_char : torus2Char p = η.1 := torus2Char_symm_toAdd η.1
    have hp0 : p.1 + (n : ℤ) * p.2 = 0 :=
      (mem_torusAnnihilator_iff n p).mp (hp_char ▸ η.2)
    have hp1 : p.1 = -(n : ℤ) * p.2 := by linarith
    calc torus2Char (-(n : ℤ) * p.2, p.2)
        = torus2Char p := by rw [← hp1, Prod.mk.eta]
      _ = η.1 := hp_char
  map_mul' q₁ q₂ := by
    ext1
    change torus2Char (-(n : ℤ) * (q₁ * q₂).toAdd, (q₁ * q₂).toAdd) =
      torus2Char (-(n : ℤ) * q₁.toAdd, q₁.toAdd) *
        torus2Char (-(n : ℤ) * q₂.toAdd, q₂.toAdd)
    rw [← torus2Char_add, toAdd_mul]
    exact congrArg torus2Char (Prod.ext (by dsimp; ring) rfl)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := by
    have _ : DiscreteTopology (PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) :=
      inferInstance
    exact continuous_of_discreteTopology

@[simp]
theorem torusAnnihilatorEquiv_apply_val (n : ℕ) (q : ℤ) :
    (torusAnnihilatorEquiv n (Multiplicative.ofAdd q)).1 = torus2Char (-(n : ℤ) * q, q) := by
  delta torusAnnihilatorEquiv
  rfl

private def torusIndexHom (n : ℕ) :
    PontryaginDual (Multiplicative Torus2) →* Multiplicative ℤ where
  toFun χ :=
    let p := Multiplicative.toAdd (torus2DualEquiv.symm χ)
    Multiplicative.ofAdd (p.1 + (n : ℤ) * p.2)
  map_one' := by simp
  map_mul' χ₁ χ₂ := by
    simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]
    congr 1; ring

/-- Topological group isomorphism `Multiplicative ℤ ≃ₜ* (Ĝ / H_n⊥)` sending `l ↦ [(l, 0)]` with
inverse `[(m, r)] ↦ m + n r` (`examples.tex` lines 110–119). -/
def torusQuotientEquiv (n : ℕ) :
    Multiplicative ℤ ≃ₜ*
      (PontryaginDual (Multiplicative Torus2) ⧸
        PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) where
  toFun l := QuotientGroup.mk (torus2Char (l.toAdd, 0))
  invFun := QuotientGroup.lift (PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup)
    (torusIndexHom n) fun χ hχ ↦ by
      rw [MonoidHom.mem_ker]
      dsimp only [torusIndexHom, MonoidHom.coe_mk, OneHom.coe_mk]
      have h0 : (Multiplicative.toAdd (torus2DualEquiv.symm χ)).1 +
          (n : ℤ) * (Multiplicative.toAdd (torus2DualEquiv.symm χ)).2 = 0 :=
        (mem_torusAnnihilator_iff n _).mp ((torus2Char_symm_toAdd χ).symm ▸ hχ)
      rw [h0, ofAdd_zero]
  left_inv l := by
    change torusIndexHom n (torus2Char (l.toAdd, 0)) = l
    dsimp only [torusIndexHom, MonoidHom.coe_mk, OneHom.coe_mk]
    have h1 : torus2Char (l.toAdd, 0) = torus2DualEquiv (Multiplicative.ofAdd (l.toAdd, 0)) := rfl
    rw [h1, ContinuousMulEquiv.symm_apply_apply, toAdd_ofAdd, mul_zero, add_zero, ofAdd_toAdd]
  right_inv ξH := Quotient.inductionOn' ξH fun χ ↦ by
    set p := Multiplicative.toAdd (torus2DualEquiv.symm χ)
    have hp : torus2Char p = χ := torus2Char_symm_toAdd χ
    change QuotientGroup.mk (torus2Char (p.1 + (n : ℤ) * p.2, 0)) = QuotientGroup.mk χ
    rw [← hp]
    refine QuotientGroup.eq.mpr ?_
    rw [← torus2Char_neg, ← torus2Char_add]
    refine (mem_torusAnnihilator_iff n _).mpr ?_
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    ring
  map_mul' l₁ l₂ := by
    rw [← QuotientGroup.mk_mul, ← torus2Char_add, toAdd_mul]
    exact congrArg (fun p ↦ QuotientGroup.mk (torus2Char p)) (Prod.ext rfl (add_zero 0).symm)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp] theorem torusQuotientEquiv_apply (n : ℕ) (l : ℤ) :
    torusQuotientEquiv n (Multiplicative.ofAdd l) = QuotientGroup.mk (torus2Char (l, 0)) := by
  delta torusQuotientEquiv; rfl

theorem mk_torus2Char_eq (n : ℕ) (t s : ℤ) :
    (QuotientGroup.mk (torus2Char (t, s)) : PontryaginDual (Multiplicative Torus2) ⧸
        PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) =
      torusQuotientEquiv n (Multiplicative.ofAdd (t + (n : ℤ) * s)) := by
  rw [torusQuotientEquiv_apply]
  refine QuotientGroup.eq.mpr ?_
  rw [← torus2Char_neg, ← torus2Char_add]
  refine (mem_torusAnnihilator_iff n _).mpr ?_
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring

theorem mk_torus2Char_coset (n : ℕ) (l q : ℤ) :
    (QuotientGroup.mk (torus2Char (l - (n : ℤ) * q, q)) : PontryaginDual (Multiplicative Torus2) ⧸
        PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup) =
      torusQuotientEquiv n (Multiplicative.ofAdd l) := by
  rw [mk_torus2Char_eq]; congr 2; ring

end TorusDualIsomorphisms

/-! ### 3. Torus & Subgroup Fourier Coefficients and Restriction Formula (`examples.tex` lines
106–111) -/

section TorusFourierRestriction

/-- Two-dimensional Fourier coefficient `f̂(m, l) = ∫_{𝕋²} f(x, y) e^{-2π i (m x + l y)} dx dy`
(`examples.tex` line 106). -/
def torus2FourierCoeff (f : Torus2 → ℂ) (p : ℤ × ℤ) : ℂ :=
  ∫ z : Torus2, f z * star (torus2Char p (Multiplicative.ofAdd z) : ℂ) ∂addHaarProb Torus2

/-- Iterated `[0, 1] × [0, 1]` interval-integral representation of `torus2FourierCoeff`
(`examples.tex` line 106). -/
theorem torus2FourierCoeff_eq_intervalIntegral {f : Torus2 → ℂ}
    (hf : Integrable f (addHaarProb Torus2)) (m l : ℤ) :
    torus2FourierCoeff f (m, l) =
      ∫ x : ℝ in (0 : ℝ)..1, ∫ y : ℝ in (0 : ℝ)..1,
        f ((x : UnitAddCircle), (y : UnitAddCircle)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) * x + (l : ℝ) * y)) := by
  dsimp only [torus2FourierCoeff]
  have hint : Integrable (fun z : Torus2 ↦
      f z * star (torus2Char (m, l) (Multiplicative.ofAdd z) : ℂ))
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) := by
    rw [← addHaarProb_torus2]
    exact hf.norm.mono'
      (hf.aestronglyMeasurable.mul
        ((continuous_star.comp (continuous_subtype_val.comp
          (map_continuous (torus2Char (m, l))))).comp continuous_ofAdd).aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, norm_star, Circle.norm_coe, mul_one])
  rw [addHaarProb_torus2, integral_prod _ hint,
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  refine intervalIntegral.integral_congr_ae (.of_forall fun x _ ↦ ?_)
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  refine intervalIntegral.integral_congr_ae (.of_forall fun y _ ↦ ?_)
  rw [coe_torus2Char_real, RCLike.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_ofNat, map_add, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Subgroup Fourier coefficient `ĝ_n(l) = ∫_0^1 g(a, n a) e^{-2π i l a} da` (`examples.tex`
lines 106–107). -/
def torusSubgroupFourierCoeff (n : ℕ) (g : torusSubgroup n → ℂ) (l : ℤ) : ℂ :=
  fourierCoeff (fun a : UnitAddCircle ↦ g (torusSubgroupAddEquiv n a)) l

/-- Interval-integral formula `ĝ_n(l) = ∫_0^1 g(a, n a) e^{-2π i l a} da` (`examples.tex` line
107). -/
theorem torusSubgroupFourierCoeff_eq_intervalIntegral (n : ℕ) (g : torusSubgroup n → ℂ) (l : ℤ) :
    torusSubgroupFourierCoeff n g l =
      ∫ a : ℝ in (0 : ℝ)..1,
        g (torusSubgroupAddEquiv n (a : UnitAddCircle)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((l : ℝ) * a)) := by
  rw [torusSubgroupFourierCoeff, fourierCoeff_eq_intervalIntegral _ l 0, zero_add, div_one,
    one_smul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun a _ ↦ ?_)
  rw [fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast; ring

/-- Agreement of `torusSubgroupFourierCoeff` with `systemH.fourierTransform` along
`torusQuotientEquiv n`. -/
theorem torusSubgroupFourierCoeff_eq_systemH_fourierTransform (n : ℕ)
    (g : torusSubgroup n → ℂ) (l : ℤ) :
    torusSubgroupFourierCoeff n g l =
      (compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemH.fourierTransform g
        (torusQuotientEquiv n (Multiplicative.ofAdd l)) := by
  rw [torusSubgroupFourierCoeff, fourierCoeff, haarAddCircle_unit_eq_volume,
    (compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemH.fourierTransform_def]
  change ∫ a : UnitAddCircle, fourier (-l) a • g (torusSubgroupAddEquiv n a) ∂volume =
    ∫ z : torusSubgroup n,
      g z * star (quotCharEval (torusQuotientEquiv n (Multiplicative.ofAdd l)) z : ℂ)
        ∂addHaarProb (torusSubgroup n)
  have hmp := measurePreserving_torusSubgroupAddEquiv n
  rw [← hmp.integral_comp (torusSubgroupHomeo n).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  rw [torusQuotientEquiv_apply, quotCharEval_mk, torusSubgroupAddEquiv_apply_coe,
    coe_torus2Char, fourier_zero, mul_one, RCLike.star_def, ← fourier_neg, smul_eq_mul, mul_comm]

/-- Agreement of `systemH.plancherelReal g` on `L²(H_n; ℝ)` with `torusSubgroupFourierCoeff`. -/
theorem plancherelReal_torusSubgroup_eq_fourierCoeff (n : ℕ)
    (g : Lp ℝ 2 (addHaarProb (torusSubgroup n))) (l : ℤ) :
    ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemH.plancherelReal g :
        _ → ℂ) (torusQuotientEquiv n (Multiplicative.ofAdd l)) =
      torusSubgroupFourierCoeff n (fun z ↦ ((g : torusSubgroup n → ℝ) z : ℂ)) l := by
  let sys := compactSubgroupFourierDuality (isClosed_torusSubgroup n)
  have _ : IsProbabilityMeasure sys.systemH.μA :=
    isProbabilityMeasure_addHaarProb (torusSubgroup n)
  let gSys : Lp ℝ 2 sys.systemH.μA := g
  let gC : torusSubgroup n → ℂ := fun z ↦ ((gSys : torusSubgroup n → ℝ) z : ℂ)
  have hg2 : MemLp gC 2 sys.systemH.μA := Complex.ofRealCLM.comp_memLp' (Lp.memLp gSys)
  have hg1 : MemLp gC 1 sys.systemH.μA := hg2.mono_exponent one_le_two
  have hLp : sys.systemH.lpRealToComplex gSys = hg2.toLp gC := by
    apply Lp.ext
    filter_upwards [sys.systemH.lpRealToComplex_ae_eq gSys, hg2.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  have hae := sys.systemH.plancherel_ae_eq_fourierTransform hg1 hg2
  have hd := sys.systemH.plancherelReal_def gSys
  rw [← hLp, ← hd] at hae
  exact ((eq_of_ae_count_torus hae (torusQuotientEquiv n (Multiplicative.ofAdd l))).trans
    (sys.systemH.fourierTransform_def gC _).symm).trans
    (torusSubgroupFourierCoeff_eq_systemH_fourierTransform n gC l).symm

/-- Pointwise Fourier series inversion on `C(𝕋², ℂ)` under `Summable (torus2FourierCoeff f)`. -/
theorem pointwise_sum_torus2_fourier_of_summable {f : C(Torus2, ℂ)}
    (hsum : Summable (fun p : ℤ × ℤ ↦ ‖torus2FourierCoeff f p‖)) (z : Torus2) :
    f z = ∑' p : ℤ × ℤ, torus2FourierCoeff f p * (torus2Char p (Multiplicative.ofAdd z) : ℂ) := by
  let sys := compactSubgroupFourierDuality (isClosed_torusSubgroup 0)
  let e : (ℤ × ℤ) ≃ PontryaginDual (Multiplicative Torus2) :=
    Multiplicative.ofAdd.trans torus2DualEquiv.toEquiv
  have hf1 : MemLp (f : Torus2 → ℂ) 1 (addHaarProb Torus2) :=
    ContinuousMap.memLp (p := 1) (addHaarProb Torus2) ℂ f
  have hft_mem1 : MemLp
      (fun χ : PontryaginDual (Multiplicative Torus2) ↦
        ∫ w : Torus2, f w * star (χ (Multiplicative.ofAdd w) : ℂ) ∂addHaarProb Torus2) 1
      Measure.count := by
    rw [memLp_one_iff_integrable, integrable_count_iff, ← e.summable_iff]
    exact hsum.congr fun _ ↦ rfl
  have hinv := sys.systemG.fourier_inversion f.continuous hf1 hft_mem1 z
  rw [hinv]
  change (∫ χ : PontryaginDual (Multiplicative Torus2),
      (∫ w : Torus2, f w * star (χ (Multiplicative.ofAdd w) : ℂ) ∂addHaarProb Torus2) *
        (χ (Multiplicative.ofAdd z) : ℂ) ∂Measure.count) = _
  rw [integral_count_tsum_torus, ← e.tsum_eq]
  exact tsum_congr fun _ ↦ rfl

/-- Fourier coefficient restriction formula on `𝕋²` (`examples.tex` lines 108–111): for any
`f ∈ C(𝕋², ℂ)` with absolutely summable Fourier coefficients and `g := f|_{H_n}`,
`ĝ_n(l) = ∑_{q ∈ ℤ} f̂(l - n q, q)` for every `l ∈ ℤ`. -/
theorem torus_fourier_restriction (n : ℕ) {f : C(Torus2, ℂ)}
    (hsum : Summable (fun p : ℤ × ℤ ↦ ‖torus2FourierCoeff f p‖)) (l : ℤ) :
    torusSubgroupFourierCoeff n (fun z : torusSubgroup n ↦ f z.1) l =
      ∑' q : ℤ, torus2FourierCoeff f (l - (n : ℤ) * q, q) := by
  have hpt : ∀ a : UnitAddCircle,
      f (torusSubgroupAddEquiv n a) =
        ∑' p : ℤ × ℤ, torus2FourierCoeff f p * fourier (p.1 + (n : ℤ) * p.2) a := fun a ↦ by
    rw [pointwise_sum_torus2_fourier_of_summable hsum (torusSubgroupAddEquiv n a)]
    refine tsum_congr fun p ↦ ?_
    rw [torusSubgroupAddEquiv_apply_coe, coe_torus2Char, fourier_nsmul_unit, ← fourier_add]
  rw [torusSubgroupFourierCoeff, fourierCoeff]
  simp_rw [hpt, smul_eq_mul, ← tsum_mul_left]
  have hint_term : ∀ p : ℤ × ℤ,
      Integrable (fun a : UnitAddCircle ↦
        fourier (-l) a * (torus2FourierCoeff f p * fourier (p.1 + (n : ℤ) * p.2) a))
        haarAddCircle := fun p ↦
    memLp_one_iff_integrable.mp (ContinuousMap.memLp (p := 1) haarAddCircle ℂ
      ⟨_, (fourier (-l)).continuous.mul
        (continuous_const.mul (fourier (p.1 + (n : ℤ) * p.2)).continuous)⟩)
  have hsum_norm : Summable (fun p : ℤ × ℤ ↦
      ∫ a : UnitAddCircle,
        ‖fourier (-l) a * (torus2FourierCoeff f p * fourier (p.1 + (n : ℤ) * p.2) a)‖
          ∂haarAddCircle) := by
    refine hsum.congr fun p ↦ ?_
    have hnorm : ∀ a : UnitAddCircle,
        ‖fourier (-l) a * (torus2FourierCoeff f p * fourier (p.1 + (n : ℤ) * p.2) a)‖ =
          ‖torus2FourierCoeff f p‖ := fun a ↦ by
      rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, fourier_apply, Circle.norm_coe,
        one_mul, mul_one]
    simp_rw [hnorm]
    simp
  rw [← integral_tsum_of_summable_integral_norm hint_term hsum_norm]
  have horth : ∀ p : ℤ × ℤ,
      (∫ a : UnitAddCircle,
        fourier (-l) a * (torus2FourierCoeff f p * fourier (p.1 + (n : ℤ) * p.2) a)
          ∂haarAddCircle) =
        if p.1 + (n : ℤ) * p.2 = l then torus2FourierCoeff f p else 0 := fun p ↦ by
    have hpull : (fun a : UnitAddCircle ↦
        fourier (-l) a * (torus2FourierCoeff f p * fourier (p.1 + (n : ℤ) * p.2) a)) =
        fun a : UnitAddCircle ↦
          torus2FourierCoeff f p * (fourier (-l) a • fourier (p.1 + (n : ℤ) * p.2) a) :=
      funext fun a ↦ by rw [smul_eq_mul]; ring
    rw [hpull, integral_const_mul]
    change torus2FourierCoeff f p * fourierCoeff (fourier (p.1 + (n : ℤ) * p.2)) l = _
    rw [fourierCoeff_fourier, Pi.single_apply]
    by_cases h : l = p.1 + (n : ℤ) * p.2
    · subst h; simp
    · have h' : p.1 + (n : ℤ) * p.2 ≠ l := Ne.symm h
      simp [h, h']
  simp_rw [horth]
  let eshear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun kq ↦ (kq.1 - (n : ℤ) * kq.2, kq.2)
      invFun := fun mr ↦ (mr.1 + (n : ℤ) * mr.2, mr.2)
      left_inv := fun kq ↦ Prod.ext (by dsimp; ring) rfl
      right_inv := fun mr ↦ Prod.ext (by dsimp; ring) rfl }
  rw [← eshear.tsum_eq]
  have hsum_ite : Summable (fun kq : ℤ × ℤ ↦
      if (eshear kq).1 + (n : ℤ) * (eshear kq).2 = l then
        torus2FourierCoeff f (eshear kq)
      else 0) :=
    Summable.of_norm_bounded (hsum.comp_injective eshear.injective) fun kq ↦ by
      dsimp only [Function.comp_def]
      split_ifs <;> simp
  rw [hsum_ite.tsum_prod]
  have hsimp_row : ∀ k : ℤ,
      (∑' q : ℤ,
        if (eshear (k, q)).1 + (n : ℤ) * (eshear (k, q)).2 = l then
          torus2FourierCoeff f (eshear (k, q))
        else 0) =
        if k = l then ∑' q : ℤ, torus2FourierCoeff f (l - (n : ℤ) * q, q) else 0 := fun k ↦ by
    have hidx : ∀ q : ℤ, (eshear (k, q)).1 + (n : ℤ) * (eshear (k, q)).2 = k := fun q ↦ by
      change (k - (n : ℤ) * q) + (n : ℤ) * q = k; ring
    simp_rw [hidx]
    by_cases hk : k = l
    · subst hk; simp [eshear]
    · simp [hk]
  simp_rw [hsimp_row, tsum_ite_eq]

/-- Unconditional Fourier restriction formula for every function `f` in any stationary RKHS on
`𝕋²` (`examples.tex` line 108, via Lemma `lem:RKHSProperties` giving `f̂ ∈ ℓ¹(ℤ²)`). -/
theorem torus_fourier_restriction_rkhs (n : ℕ)
    {k : Torus2 → Torus2 → ℝ} {kHat : PontryaginDual (Multiplicative Torus2) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG
      k kHat)
    (f : StationaryRKHS hk) (l : ℤ) :
    torusSubgroupFourierCoeff n (fun z : torusSubgroup n ↦ (f z.1 : ℂ)) l =
      ∑' q : ℤ, torus2FourierCoeff (fun w : Torus2 ↦ (f w : ℂ)) (l - (n : ℤ) * q, q) := by
  let sys := compactSubgroupFourierDuality (isClosed_torusSubgroup n)
  have _ : IsProbabilityMeasure sys.systemG.μA := isProbabilityMeasure_addHaarProb Torus2
  let fC : C(Torus2, ℂ) := ⟨fun w ↦ (f w : ℂ), Complex.continuous_ofReal.comp f.continuous_coe⟩
  have hf1 : MemLp (fC : Torus2 → ℂ) 1 sys.systemG.μA :=
    ContinuousMap.memLp (p := 1) sys.systemG.μA ℂ fC
  have hf2 : MemLp (fC : Torus2 → ℂ) 2 sys.systemG.μA :=
    ContinuousMap.memLp (p := 2) sys.systemG.μA ℂ fC
  have hLp : sys.systemG.lpRealToComplex f.toLp = hf2.toLp fC := by
    apply Lp.ext
    filter_upwards [sys.systemG.lpRealToComplex_ae_eq f.toLp, f.toLp_ae_eq_coe, hf2.coeFn_toLp]
      with w h1 h2 h3
    rw [h1, h2, h3]; rfl
  have hplanch : ∀ p : ℤ × ℤ,
      torus2FourierCoeff fC p =
        ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherelReal f.toLp :
          _ → ℂ) (torus2Char p) := fun p ↦ by
    have hae := sys.systemG.plancherel_ae_eq_fourierTransform hf1 hf2
    have hd := sys.systemG.plancherelReal_def f.toLp
    rw [← hLp, ← hd] at hae
    exact (eq_of_ae_count_torus hae (torus2Char p)).symm
  have hsum : Summable (fun p : ℤ × ℤ ↦ ‖torus2FourierCoeff fC p‖) := by
    have hint : Integrable f.fHat Measure.count := f.integrable_fHat
    rw [integrable_count_iff] at hint
    let e : (ℤ × ℤ) ≃ PontryaginDual (Multiplicative Torus2) :=
      Multiplicative.ofAdd.trans torus2DualEquiv.toEquiv
    refine (hint.comp_injective e.injective).congr fun p ↦ ?_
    have he : e p = torus2Char p := rfl
    rw [Function.comp_apply, he, StationaryRKHS.fHat_def, SpectralRKHS.fHat_def,
      ← StationaryRKHS.toLp_def, ← hplanch p]
  exact torus_fourier_restriction n (f := fC) hsum l

end TorusFourierRestriction

/-! ### 4. Two-Dimensional Sobolev Kernel and Conditioning Operator `M_n` (`examples.tex` lines
112–126) -/

section TorusSobolevConditioning

/-- Spectral density `k̂(m, r) = (1 + (m² + r²))^{-τ}` on `PontryaginDual (Multiplicative Torus2)`
(`examples.tex` line 112). -/
def torusSobolevDensity (τ : ℝ) (χ : PontryaginDual (Multiplicative Torus2)) : ℝ :=
  sobolevSpectralDensity2D τ (Multiplicative.toAdd (torus2DualEquiv.symm χ))

@[simp]
theorem torusSobolevDensity_char (τ : ℝ) (p : ℤ × ℤ) :
    torusSobolevDensity τ (torus2Char p) = sobolevSpectralDensity2D τ p := by
  dsimp only [torusSobolevDensity]
  have h : torus2Char p = torus2DualEquiv (Multiplicative.ofAdd p) := rfl
  rw [h, ContinuousMulEquiv.symm_apply_apply, toAdd_ofAdd]

/-- Stationary Sobolev kernel `k_τ(x, y) = ∑_{(m, r) ∈ ℤ²} (1 + m² + r²)^{-τ} Re(e^{2π i ...})`
on `𝕋²` (`examples.tex` line 112). -/
def torusSobolevKernel (τ : ℝ) (x y : Torus2) : ℝ :=
  ∑' p : ℤ × ℤ, sobolevSpectralDensity2D τ p *
    (torus2Char p (Multiplicative.ofAdd (x - y)) : ℂ).re

/-- `torusSobolevKernel τ` is a stationary kernel on `𝕋²` with spectral density
`torusSobolevDensity τ` for any `τ > 1` (and in particular `τ > 2`, `examples.tex` line 112). -/
theorem isStationaryKernel_torusSobolev (n : ℕ) {τ : ℝ} (hτ : 1 < τ) :
    IsStationaryKernel (compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG
      (torusSobolevKernel τ) (torusSobolevDensity τ) := by
  let e : (ℤ × ℤ) ≃ PontryaginDual (Multiplicative Torus2) :=
    Multiplicative.ofAdd.trans torus2DualEquiv.toEquiv
  have hk1 : MemLp (torusSobolevDensity τ) 1 Measure.count := by
    rw [memLp_one_iff_integrable, integrable_count_iff, ← e.summable_iff]
    refine (summable_sobolevSpectralDensity2D hτ).congr fun p ↦ ?_
    dsimp only [Function.comp_def, e, Equiv.trans_apply]
    change sobolevSpectralDensity2D τ p = ‖torusSobolevDensity τ (torus2Char p)‖
    rw [torusSobolevDensity_char, Real.norm_of_nonneg (sobolevSpectralDensity2D_nonneg τ p)]
  have hktop : MemLp (torusSobolevDensity τ) ⊤ Measure.count := by
    refine memLp_top_of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun χ ↦ ?_)
    dsimp only [torusSobolevDensity]
    rw [Real.norm_of_nonneg (sobolevSpectralDensity2D_nonneg τ _)]
    exact sobolevSpectralDensity2D_le_one (by linarith) _
  refine IsStationaryKernel.ofSpectralIntegral hk1 hktop
    (.of_forall fun _ ↦ sobolevSpectralDensity2D_nonneg τ _) fun x y ↦ ?_
  change (torusSobolevKernel τ x y : ℂ) =
    ∫ χ, (torusSobolevDensity τ χ : ℂ) * (χ (Multiplicative.ofAdd (x - y)) : ℂ) ∂Measure.count
  rw [integral_count_tsum_torus, ← e.tsum_eq]
  have heval : ∀ p : ℤ × ℤ,
      (torusSobolevDensity τ (e p) : ℂ) * (e p (Multiplicative.ofAdd (x - y)) : ℂ) =
        (sobolevSpectralDensity2D τ p : ℂ) *
          (torus2Char p (Multiplicative.ofAdd (x - y)) : ℂ) := fun p ↦ by
    change (torusSobolevDensity τ (torus2Char p) : ℂ) *
        (torus2Char p (Multiplicative.ofAdd (x - y)) : ℂ) = _
    rw [torusSobolevDensity_char]
  simp_rw [heval]
  let term : ℤ × ℤ → ℂ := fun p ↦
    (sobolevSpectralDensity2D τ p : ℂ) * (torus2Char p (Multiplicative.ofAdd (x - y)) : ℂ)
  have hterm_sum : Summable term :=
    Summable.of_norm_bounded (summable_sobolevSpectralDensity2D hτ) fun p ↦ by
      dsimp only [term]
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (sobolevSpectralDensity2D_nonneg τ p)]
  have hconj : star (∑' p : ℤ × ℤ, term p) = ∑' p : ℤ × ℤ, term p := by
    have hconj_map : (starRingEnd ℂ) (∑' p : ℤ × ℤ, term p) =
        ∑' p : ℤ × ℤ, (starRingEnd ℂ) (term p) :=
      (hterm_sum.hasSum.map Complex.conjCLE.toLinearMap.toAddMonoidHom
        Complex.conjCLE.continuous).tsum_eq.symm
    rw [RCLike.star_def, hconj_map]
    conv_rhs => rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    dsimp only [term]
    have hdens : sobolevSpectralDensity2D τ (-p) = sobolevSpectralDensity2D τ p := by
      simp [sobolevSpectralDensity2D_apply]
    have hch : (torus2Char (-p) (Multiplicative.ofAdd (x - y)) : ℂ) =
        (starRingEnd ℂ) (torus2Char p (Multiplicative.ofAdd (x - y)) : ℂ) := by
      rw [torus2Char_neg, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj]
    rw [Equiv.neg_apply, map_mul, Complex.conj_ofReal, hdens, hch]
  have him0 : (∑' p : ℤ × ℤ, term p).im = 0 := by
    have h1 := congrArg Complex.im hconj
    rw [RCLike.star_def, Complex.conj_im] at h1
    linarith
  have hre_eq : (∑' p : ℤ × ℤ, term p) = (((∑' p : ℤ × ℤ, term p).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him0]
  change (torusSobolevKernel τ x y : ℂ) = ∑' p : ℤ × ℤ, term p
  rw [hre_eq, Complex.re_tsum hterm_sum]
  congr 1
  dsimp only [torusSobolevKernel, term]
  refine tsum_congr fun p ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Restricted spectral density formula along `torusQuotientEquiv n`:
`k̂_{H_n}(l) = ∑_{r ∈ ℤ} (1 + (l - n r)² + r²)^{-τ}`. -/
theorem torusSobolev_restrictedDensity (n : ℕ) (τ : ℝ) (l : ℤ) :
    restrictedSpectralDensity (compactSubgroupFourierDuality (isClosed_torusSubgroup n))
        (torusSobolevDensity τ) (torusQuotientEquiv n (Multiplicative.ofAdd l)) =
      ∑' r : ℤ, sobolevSpectralDensity2D τ (l - (n : ℤ) * r, r) := by
  rw [torusQuotientEquiv_apply, restrictedSpectralDensity_mk]
  change (∫ ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
      torusSobolevDensity τ (torus2Char (l, 0) * ξPerp.1) ∂Measure.count) = _
  rw [integral_count_tsum_torus]
  let ePerp : ℤ ≃ PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup :=
    Multiplicative.ofAdd.trans (torusAnnihilatorEquiv n).toEquiv
  rw [← ePerp.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  change torusSobolevDensity τ
      (torus2Char (l, 0) * (torusAnnihilatorEquiv n (Multiplicative.ofAdd r)).1) = _
  rw [torusAnnihilatorEquiv_apply_val, ← torus2Char_add]
  have hpair : ((l, (0 : ℤ)) + (-(n : ℤ) * r, r)) = (l - (n : ℤ) * r, r) := by
    ext <;> dsimp <;> ring
  rw [hpair, torusSobolevDensity_char]

/-- Strict positivity of `∑_{r ∈ ℤ} sobolevSpectralDensity2D τ (l - n r, r)` for `τ > 1`. -/
theorem torusSobolev_restrictedDensity_pos (n : ℕ) {τ : ℝ} (hτ : 1 < τ) (l : ℤ) :
    0 < ∑' r : ℤ, sobolevSpectralDensity2D τ (l - (n : ℤ) * r, r) := by
  have hsum : Summable (fun r : ℤ ↦ sobolevSpectralDensity2D τ (l - (n : ℤ) * r, r)) :=
    (summable_sobolevSpectralDensity2D hτ).comp_injective fun r₁ r₂ h ↦
      congrArg Prod.snd h
  have h0 : 0 < sobolevSpectralDensity2D τ (l - (n : ℤ) * 0, 0) := by
    rw [sobolevSpectralDensity2D_apply]
    positivity
  exact h0.trans_le (hsum.le_tsum 0 fun r _ ↦ sobolevSpectralDensity2D_nonneg τ _)

/-- Conditioning operator `M_n : L²(H_n) →L[ℝ] L²(𝕋²)` for the Sobolev spectral density
`(1 + (m² + r²))^{-τ}` (`τ > 2`, `examples.tex` lines 113–126). -/
def torusConditioningOp (n : ℕ) {τ : ℝ} (hτ : 2 < τ) :
    Lp ℝ 2 (addHaarProb (torusSubgroup n)) →L[ℝ] Lp ℝ 2 (addHaarProb Torus2) :=
  compactMinimalNormExtOp (isClosed_torusSubgroup n)
    (isStationaryKernel_torusSobolev n (by linarith))

/-- Coset Fourier multiplier formula for `torusConditioningOp` (`examples.tex` line 115):
`(M_n g)ˆ(l - n q, q) = ĝ_n(l) k̂(l - n q, q) / ∑_{r ∈ ℤ} k̂(l - n r, r)`. -/
theorem torusConditioningOp_fourier_coset (n : ℕ) {τ : ℝ} (hτ : 2 < τ)
    (g : Lp ℝ 2 (addHaarProb (torusSubgroup n))) (l q : ℤ) :
    ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherelReal
        (torusConditioningOp n hτ g) : _ → ℂ) (torus2Char (l - (n : ℤ) * q, q)) =
      torusSubgroupFourierCoeff n (fun z ↦ ((g : torusSubgroup n → ℝ) z : ℂ)) l *
        ((sobolevSpectralDensity2D τ (l - (n : ℤ) * q, q) : ℂ) /
          ((∑' r : ℤ, sobolevSpectralDensity2D τ (l - (n : ℤ) * r, r) : ℝ) : ℂ)) := by
  dsimp only [torusConditioningOp]
  rw [compactMinimalNormExtOp_plancherelReal, mk_torus2Char_coset, torusSobolevDensity_char,
    torusSobolev_restrictedDensity, plancherelReal_torusSubgroup_eq_fourierCoeff]

/-- Equivalent `(t, s) ∈ ℤ²` Fourier multiplier formula for `torusConditioningOp`
(`examples.tex` line 119):
`(M_n g)ˆ(t, s) = ĝ_n(t + n s) k̂(t, s) / ∑_{r ∈ ℤ} k̂(t + n s - n r, r)`. -/
theorem torusConditioningOp_fourier_pair (n : ℕ) {τ : ℝ} (hτ : 2 < τ)
    (g : Lp ℝ 2 (addHaarProb (torusSubgroup n))) (t s : ℤ) :
    ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherelReal
        (torusConditioningOp n hτ g) : _ → ℂ) (torus2Char (t, s)) =
      torusSubgroupFourierCoeff n (fun z ↦ ((g : torusSubgroup n → ℝ) z : ℂ))
          (t + (n : ℤ) * s) *
        ((sobolevSpectralDensity2D τ (t, s) : ℂ) /
          ((∑' r : ℤ,
            sobolevSpectralDensity2D τ (t + (n : ℤ) * s - (n : ℤ) * r, r) : ℝ) : ℂ)) := by
  have hpair : (t, s) = ((t + (n : ℤ) * s) - (n : ℤ) * s, s) := Prod.ext (by ring) rfl
  conv_lhs => rw [hpair]
  rw [torusConditioningOp_fourier_coset n hτ g (t + (n : ℤ) * s) s, ← hpair]

/-- Unconditional `L²(𝕋²)` Fourier series expansion of `torusConditioningOp n hτ g` indexed by
`(t, s) ∈ ℤ²` (`examples.tex` line 123). -/
theorem hasSum_torusConditioningOp (n : ℕ) {τ : ℝ} (hτ : 2 < τ)
    (g : Lp ℝ 2 (addHaarProb (torusSubgroup n))) :
    HasSum
      (fun p : ℤ × ℤ ↦
        (torusSubgroupFourierCoeff n (fun z ↦ ((g : torusSubgroup n → ℝ) z : ℂ))
            (p.1 + (n : ℤ) * p.2) *
          ((((1 + ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ (-τ) : ℝ) : ℂ) /
            ((∑' r : ℤ,
              (1 + (((p.1 + (n : ℤ) * p.2 - (n : ℤ) * r : ℤ) : ℝ) ^ 2 +
                (r : ℝ) ^ 2)) ^ (-τ) : ℝ) : ℂ))) •
          charLp2 (torus2Char p))
      ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.lpRealToComplex
        (torusConditioningOp n hτ g)) := by
  let e : (ℤ × ℤ) ≃ PontryaginDual (Multiplicative Torus2) :=
    Multiplicative.ofAdd.trans torus2DualEquiv.toEquiv
  have hbase := hasSum_compactMinimalNormExtOp (isClosed_torusSubgroup n)
    (isStationaryKernel_torusSobolev n (by linarith : 1 < τ)) g
  have hcomp := e.hasSum_iff.mpr hbase
  refine hcomp.congr_fun fun p ↦ ?_
  symm
  change (((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemH.plancherelReal g :
        _ → ℂ) (QuotientGroup.mk (torus2Char p)) *
      ((torusSobolevDensity τ (torus2Char p) : ℂ) /
        (restrictedSpectralDensity (compactSubgroupFourierDuality (isClosed_torusSubgroup n))
          (torusSobolevDensity τ) (QuotientGroup.mk (torus2Char p)) : ℂ))) •
      charLp2 (torus2Char p) = _
  rw [← compactMinimalNormExtOp_plancherelReal (isClosed_torusSubgroup n)
      (isStationaryKernel_torusSobolev n (by linarith : 1 < τ)) g (torus2Char p)]
  change (((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherelReal
      (torusConditioningOp n hτ g) : _ → ℂ) (torus2Char (p.1, p.2))) •
      charLp2 (torus2Char p) = _
  rw [torusConditioningOp_fourier_pair n hτ g p.1 p.2]
  simp_rw [sobolevSpectralDensity2D_apply]

/-- Contraction bounds `‖M_n‖_{L²(H_n) → L²(𝕋²)} ≤ 1` and `‖(M_n)_θ‖_{𝒩(H_n)_θ → 𝒩(𝕋²)_θ} ≤ 1`
for all `θ ∈ [0, 1]` (`examples.tex` line 125). -/
theorem torusConditioningOp_contraction_bounds (n : ℕ) {τ : ℝ} (hτ : 2 < τ) :
    ‖torusConditioningOp n hτ‖ ≤ 1 ∧
      ∀ {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1),
        ‖compactInterpMinimalNormExtOp (isClosed_torusSubgroup n)
          (isStationaryKernel_torusSobolev n (by linarith : 1 < τ)) hθ‖ ≤ 1 :=
  ⟨opNorm_compactMinimalNormExtOp_le_one (isClosed_torusSubgroup n)
      (isStationaryKernel_torusSobolev n (by linarith)),
   fun hθ ↦ opNorm_compactInterpMinimalNormExtOp_le_one (isClosed_torusSubgroup n)
      (isStationaryKernel_torusSobolev n (by linarith)) hθ⟩

/-- Borel measurable space on `L²(𝕋²; ℝ)`. -/
local instance instMeasurableSpaceLpTorus2 :
    MeasurableSpace (Lp ℝ 2 (addHaarProb Torus2)) := borel _

/-- Borel space witness on `L²(𝕋²; ℝ)`. -/
local instance instBorelSpaceLpTorus2 :
    BorelSpace (Lp ℝ 2 (addHaarProb Torus2)) := ⟨rfl⟩

/-- Borel measurable space on `L²(H_n; ℝ)`. -/
instance instMeasurableSpaceLpTorusSubgroup (n : ℕ) :
    MeasurableSpace (Lp ℝ 2 (addHaarProb (torusSubgroup n))) := borel _

/-- Borel space witness on `L²(H_n; ℝ)`. -/
instance instBorelSpaceLpTorusSubgroup (n : ℕ) :
    BorelSpace (Lp ℝ 2 (addHaarProb (torusSubgroup n))) := ⟨rfl⟩

/-- Gaussian conditional expectation identity `𝔼(X | Y) = M_n Y` on `(𝕋², H_n)` for any
stationary Gaussian process `proc` whose spectral density is `torusSobolevDensity τ` (`τ > 2`,
`examples.tex` lines 112–114). -/
theorem condExp_torusSobolevProcess (n : ℕ) {τ : ℝ} (hτ : 2 < τ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (proc : StationaryGaussianCompactProcess Torus2 (torusSubgroup n) (isClosed_torusSubgroup n) Ω
      P)
    (hkHat : proc.kHatX = torusSobolevDensity τ) :
    P[proc.X | MeasurableSpace.comap proc.Y inferInstance] =ᵐ[P]
      fun ω ↦ torusConditioningOp n hτ (proc.Y ω) := by
  have hcond := condExp_eq_compactMinimalNormExtOp proc
  have hop_eq : compactMinimalNormExtOp (isClosed_torusSubgroup n) proc.stationary_covKernel =
      torusConditioningOp n hτ := by
    apply ContinuousLinearMap.ext; intro g
    apply (compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherelReal
      |>.injective
    refine Lp.ext (.of_forall fun χ ↦ ?_)
    rw [compactMinimalNormExtOp_plancherelReal,
      show torusConditioningOp n hτ = compactMinimalNormExtOp (isClosed_torusSubgroup n)
        (isStationaryKernel_torusSobolev n (by linarith : 1 < τ)) from rfl,
      compactMinimalNormExtOp_plancherelReal, hkHat]
  simpa only [hop_eq] using hcond

end TorusSobolevConditioning

/-! ### 5. Single-Mode Closed-Form Example (`l₀ ∈ ℤ`, `examples.tex` lines 127–137) -/

section SingleModeExample

private def torusCondMult (n : ℕ) (τ : ℝ) (ξ : PontryaginDual (Multiplicative Torus2)) : ℂ :=
  (torusSobolevDensity τ ξ : ℂ) /
    (restrictedSpectralDensity (compactSubgroupFourierDuality (isClosed_torusSubgroup n))
      (torusSobolevDensity τ) (QuotientGroup.mk ξ) : ℂ)

private lemma torusCondMult_def (n : ℕ) (τ : ℝ) (ξ : PontryaginDual (Multiplicative Torus2)) :
    torusCondMult n τ ξ = (torusSobolevDensity τ ξ : ℂ) /
      (restrictedSpectralDensity (compactSubgroupFourierDuality (isClosed_torusSubgroup n))
        (torusSobolevDensity τ) (QuotientGroup.mk ξ) : ℂ) := rfl

private lemma memLp_torusComplexFourier (n : ℕ) {τ : ℝ} (hτ : 2 < τ)
    (uHat : Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2) ⧸
      PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup))) :
    MemLp (fun ξ : PontryaginDual (Multiplicative Torus2) ↦
        (uHat : _ → ℂ) (QuotientGroup.mk ξ) * torusCondMult n τ ξ)
      2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2))) ∧
    ∫ ξ, ‖(uHat : _ → ℂ) (QuotientGroup.mk ξ) * torusCondMult n τ ξ‖ ^ 2
        ∂(Measure.count : Measure (PontryaginDual (Multiplicative Torus2))) ≤ ‖uHat‖ ^ 2 := by
  have hk := isStationaryKernel_torusSobolev n (by linarith : 1 < τ)
  let φ : PontryaginDual (Multiplicative Torus2) → ℂ :=
    fun ξ ↦ (uHat : _ → ℂ) (QuotientGroup.mk ξ) * torusCondMult n τ ξ
  have hfib_sum : ∀ ξH : PontryaginDual (Multiplicative Torus2) ⧸
      PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
      Summable (fun ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup ↦
        ‖φ (ξH.out * ξPerp.1)‖ ^ 2) ∧
      (∑' ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
        ‖φ (ξH.out * ξPerp.1)‖ ^ 2) ≤ ‖(uHat : _ → ℂ) ξH‖ ^ 2 := fun ξH ↦ by
    have hterm : ∀ ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
        ‖φ (ξH.out * ξPerp.1)‖ ^ 2 = ‖(uHat : _ → ℂ) ξH‖ ^ 2 *
          (torusSobolevDensity τ (ξH.out * ξPerp.1) ^ 2 /
            restrictedSpectralDensity (compactSubgroupFourierDuality (isClosed_torusSubgroup n))
              (torusSobolevDensity τ) ξH ^ 2) := fun ξPerp ↦ by
      dsimp only [φ]
      rw [torusCondMult_def]
      have hmk : QuotientGroup.mk (ξH.out * ξPerp.1) = ξH := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr ξPerp.2, mul_one,
          QuotientGroup.out_eq']
      rw [hmk, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, div_pow, sq_abs, sq_abs]
    simp_rw [hterm]
    have hsum_k := summable_kHat_coset_of_compact (isClosed_torusSubgroup n) hk ξH.out
    have hnn_k : ∀ ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
        0 ≤ torusSobolevDensity τ (ξH.out * ξPerp.1) :=
      fun _ ↦ sobolevSpectralDensity2D_nonneg τ _
    have hle1 : ∀ ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
        torusSobolevDensity τ (ξH.out * ξPerp.1) ^ 2 ≤
          torusSobolevDensity τ (ξH.out * ξPerp.1) := fun ξPerp ↦ by
      have h1 : torusSobolevDensity τ (ξH.out * ξPerp.1) ≤ 1 :=
        sobolevSpectralDensity2D_le_one (by linarith) _
      nlinarith [hnn_k ξPerp]
    have hsum_sq : Summable (fun ξPerp : PontryaginDual.dualAnnihilator
        (torusSubgroup n).toSubgroup ↦ torusSobolevDensity τ (ξH.out * ξPerp.1) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle1 hsum_k
    refine ⟨(hsum_sq.div_const _).mul_left _, ?_⟩
    rw [tsum_mul_left, tsum_div_const]
    have hratio : (∑' ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
          torusSobolevDensity τ (ξH.out * ξPerp.1) ^ 2) /
          restrictedSpectralDensity (compactSubgroupFourierDuality (isClosed_torusSubgroup n))
            (torusSobolevDensity τ) ξH ^ 2 ≤ 1 := by
      rw [restrictedSpectralDensity_compact_eq_tsum (isClosed_torusSubgroup n) hk ξH]
      exact tsum_sq_div_sq_tsum_le_one hnn_k hsum_k
    exact mul_le_of_le_one_right (sq_nonneg _) hratio
  have huHat_sq_int : Integrable (fun ξH ↦ ‖(uHat : _ → ℂ) ξH‖ ^ 2) Measure.count :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable uHat)).mp (Lp.memLp uHat)
  have huHat_sum : Summable (fun ξH ↦ ‖(uHat : _ → ℂ) ξH‖ ^ 2) := by
    rw [integrable_count_iff] at huHat_sq_int
    exact huHat_sq_int.congr fun ξH ↦ Real.norm_of_nonneg (sq_nonneg _)
  have hweil := (compactSubgroup_weil_lintegral (isClosed_torusSubgroup n)
    (Φ := fun ξ ↦ ENNReal.ofReal (‖φ ξ‖ ^ 2))
    (measurable_of_countable _).aemeasurable).2.2
  have hlhs_lin : (∫⁻ ξ, ENNReal.ofReal (‖φ ξ‖ ^ 2) ∂Measure.count) ≤
      ENNReal.ofReal (‖uHat‖ ^ 2) := by
    rw [hweil]
    have hfib_le : ∀ ξH : PontryaginDual (Multiplicative Torus2) ⧸
        PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
        (∫⁻ ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
          ENNReal.ofReal (‖φ (ξH.out * ξPerp.1)‖ ^ 2) ∂Measure.count) ≤
          ENNReal.ofReal (‖(uHat : _ → ℂ) ξH‖ ^ 2) := fun ξH ↦ by
      rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hfib_sum ξH).1]
      exact ENNReal.ofReal_le_ofReal (hfib_sum ξH).2
    calc (∫⁻ ξH : PontryaginDual (Multiplicative Torus2) ⧸
            PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
          ∫⁻ ξPerp : PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup,
            ENNReal.ofReal (‖φ (ξH.out * ξPerp.1)‖ ^ 2) ∂Measure.count ∂Measure.count)
        ≤ ∫⁻ ξH, ENNReal.ofReal (‖(uHat : _ → ℂ) ξH‖ ^ 2) ∂Measure.count :=
          lintegral_mono hfib_le
      _ = ENNReal.ofReal (∑' ξH, ‖(uHat : _ → ℂ) ξH‖ ^ 2) := by
          rw [lintegral_count, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) huHat_sum]
      _ = ENNReal.ofReal (‖uHat‖ ^ 2) := by
          congr 1
          rw [← integral_count_tsum_torus, norm_sq_eq_re_inner (𝕜 := ℂ),
            MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
          exact integral_congr_ae (.of_forall fun _ ↦ norm_sq_eq_re_inner _)
  have hint_sq : Integrable (fun ξ ↦ ‖φ ξ‖ ^ 2) Measure.count :=
    ⟨(measurable_of_countable _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
        (hlhs_lin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).mpr
    hint_sq, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hint_sq.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlhs_lin).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

private def torusComplexFourierLM (n : ℕ) {τ : ℝ} (hτ : 2 < τ) :
    Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2) ⧸
      PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup)) →ₗ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2))) where
  toFun uHat := (memLp_torusComplexFourier n hτ uHat).1.toLp _
  map_add' u v := Lp.ext <| .of_forall fun ξ ↦ by
    rw [eq_of_ae_count_torus ((memLp_torusComplexFourier n hτ (u + v)).1.coeFn_toLp) ξ,
      eq_of_ae_count_torus (Lp.coeFn_add _ _) ξ, Pi.add_apply,
      eq_of_ae_count_torus ((memLp_torusComplexFourier n hτ u).1.coeFn_toLp) ξ,
      eq_of_ae_count_torus ((memLp_torusComplexFourier n hτ v).1.coeFn_toLp) ξ,
      eq_of_ae_count_torus (Lp.coeFn_add u v) (QuotientGroup.mk ξ), Pi.add_apply, add_mul]
  map_smul' c u := Lp.ext <| .of_forall fun ξ ↦ by
    rw [RingHom.id_apply,
      eq_of_ae_count_torus ((memLp_torusComplexFourier n hτ (c • u)).1.coeFn_toLp) ξ,
      eq_of_ae_count_torus (Lp.coeFn_smul c _) ξ, Pi.smul_apply,
      eq_of_ae_count_torus ((memLp_torusComplexFourier n hτ u).1.coeFn_toLp) ξ,
      eq_of_ae_count_torus (Lp.coeFn_smul c u) (QuotientGroup.mk ξ), Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_assoc]

private def torusComplexFourierCLM (n : ℕ) {τ : ℝ} (hτ : 2 < τ) :
    Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2) ⧸
      PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2))) :=
  LinearMap.mkContinuous (torusComplexFourierLM n hτ) 1 fun uHat ↦ by
    rw [one_mul]
    have hsq : ‖torusComplexFourierLM n hτ uHat‖ ^ 2 ≤ ‖uHat‖ ^ 2 := by
      have hnorm : ‖torusComplexFourierLM n hτ uHat‖ ^ 2 =
          ∫ ξ, ‖(torusComplexFourierLM n hτ uHat : _ → ℂ) ξ‖ ^ 2
            ∂(Measure.count : Measure (PontryaginDual (Multiplicative Torus2))) := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
          ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
        exact integral_congr_ae (.of_forall fun _ ↦ (norm_sq_eq_re_inner _).symm)
      have hcoe : (torusComplexFourierLM n hτ uHat : _ → ℂ) =ᵐ[Measure.count]
          fun ξ ↦ (uHat : _ → ℂ) (QuotientGroup.mk ξ) * torusCondMult n τ ξ :=
        (memLp_torusComplexFourier n hτ uHat).1.coeFn_toLp
      rw [hnorm, integral_congr_ae (hcoe.mono fun ξ hξ ↦ by rw [hξ])]
      exact (memLp_torusComplexFourier n hτ uHat).2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Contractive `ℂ`-linear conditioning operator `M_n^ℂ : L²(H_n; ℂ) →L[ℂ] L²(𝕋²; ℂ)` extending
`torusConditioningOp n hτ` (`examples.tex` lines 127–137). -/
def torusComplexConditioningOp (n : ℕ) {τ : ℝ} (hτ : 2 < τ) :
    Lp ℂ 2 (addHaarProb (torusSubgroup n)) →L[ℂ] Lp ℂ 2 (addHaarProb Torus2) :=
  let sys := compactSubgroupFourierDuality (isClosed_torusSubgroup n)
  let FG : Lp ℂ 2 (addHaarProb Torus2) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2))) :=
    sys.systemG.plancherel
  let FH : Lp ℂ 2 (addHaarProb (torusSubgroup n)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2) ⧸
        PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup)) :=
    sys.systemH.plancherel
  FG.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((torusComplexFourierCLM n hτ).comp FH.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Fourier multiplier formula for `torusComplexConditioningOp` on `L²(H_n; ℂ)`. -/
theorem torusComplexConditioningOp_plancherel (n : ℕ) {τ : ℝ} (hτ : 2 < τ)
    (u : Lp ℂ 2 (addHaarProb (torusSubgroup n)))
    (ξ : PontryaginDual (Multiplicative Torus2)) :
    ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel
        (torusComplexConditioningOp n hτ u) : _ → ℂ) ξ =
      ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemH.plancherel u : _ → ℂ)
          (QuotientGroup.mk ξ) *
        ((torusSobolevDensity τ ξ : ℂ) /
          (restrictedSpectralDensity (compactSubgroupFourierDuality (isClosed_torusSubgroup n))
            (torusSobolevDensity τ) (QuotientGroup.mk ξ) : ℂ)) := by
  let sys := compactSubgroupFourierDuality (isClosed_torusSubgroup n)
  let FG : Lp ℂ 2 (addHaarProb Torus2) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2))) :=
    sys.systemG.plancherel
  let FH : Lp ℂ 2 (addHaarProb (torusSubgroup n)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative Torus2) ⧸
        PontryaginDual.dualAnnihilator (torusSubgroup n).toSubgroup)) :=
    sys.systemH.plancherel
  have h1 : FG (torusComplexConditioningOp n hτ u) = torusComplexFourierLM n hτ (FH u) :=
    FG.apply_symm_apply _
  change (FG (torusComplexConditioningOp n hτ u) : _ → ℂ) ξ = _
  rw [h1, ← torusCondMult_def]
  exact eq_of_ae_count_torus ((memLp_torusComplexFourier n hτ (FH u)).1.coeFn_toLp) ξ

/-- Agreement of `torusComplexConditioningOp` with `torusConditioningOp` on real `L²(H_n)`
functions. -/
theorem torusComplexConditioningOp_lpRealToComplex (n : ℕ) {τ : ℝ} (hτ : 2 < τ)
    (g : Lp ℝ 2 (addHaarProb (torusSubgroup n))) :
    torusComplexConditioningOp n hτ
        ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemH.lpRealToComplex g) =
      (compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.lpRealToComplex
        (torusConditioningOp n hτ g) := by
  let sys := compactSubgroupFourierDuality (isClosed_torusSubgroup n)
  let uH : Lp ℂ 2 (addHaarProb (torusSubgroup n)) := sys.systemH.lpRealToComplex g
  apply sys.systemG.plancherel.injective
  refine Lp.ext (.of_forall fun ξ ↦ ?_)
  have hpl := torusComplexConditioningOp_plancherel n hτ uH ξ
  have hdH : ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemH.plancherel uH :
        _ → ℂ) (QuotientGroup.mk ξ) =
      (sys.systemH.plancherelReal g : _ → ℂ) (QuotientGroup.mk ξ) :=
    congrArg (fun φ : Lp ℂ 2 _ ↦ (φ : _ → ℂ) (QuotientGroup.mk ξ))
      (sys.systemH.plancherelReal_def g).symm
  have hdG : ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel
        (sys.systemG.lpRealToComplex (torusConditioningOp n hτ g)) : _ → ℂ) ξ =
      (sys.systemG.plancherelReal (torusConditioningOp n hτ g) : _ → ℂ) ξ :=
    congrArg (fun φ : Lp ℂ 2 _ ↦ (φ : _ → ℂ) ξ)
      (sys.systemG.plancherelReal_def (torusConditioningOp n hτ g)).symm
  change ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel
      (torusComplexConditioningOp n hτ uH) : _ → ℂ) ξ =
    ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel
      (sys.systemG.lpRealToComplex (torusConditioningOp n hτ g)) : _ → ℂ) ξ
  rw [hpl, hdH, hdG]
  exact (compactMinimalNormExtOp_plancherelReal (isClosed_torusSubgroup n)
    (isStationaryKernel_torusSobolev n (by linarith : 1 < τ)) g ξ).symm

private lemma toLp_torus2Char_eq_charLp2 (n : ℕ) (p : ℤ × ℤ) :
    ContinuousMap.toLp 2 (addHaarProb Torus2) ℂ
        ⟨fun z ↦ fourier p.1 z.1 * fourier p.2 z.2,
          ((fourier p.1).continuous.comp continuous_fst).mul
            ((fourier p.2).continuous.comp continuous_snd)⟩ =
      charLp2 (torus2Char p) := by
  classical
  let sys := compactSubgroupFourierDuality (isClosed_torusSubgroup n)
  have _ : IsProbabilityMeasure sys.systemG.μA := isProbabilityMeasure_addHaarProb Torus2
  let fc : C(Torus2, ℂ) :=
    ⟨fun z ↦ fourier p.1 z.1 * fourier p.2 z.2,
      ((fourier p.1).continuous.comp continuous_fst).mul
        ((fourier p.2).continuous.comp continuous_snd)⟩
  let uSys : Lp ℂ 2 sys.systemG.μA := ContinuousMap.toLp 2 sys.systemG.μA ℂ fc
  have hf1 : MemLp (fc : Torus2 → ℂ) 1 sys.systemG.μA := ContinuousMap.memLp (p := 1) _ ℂ fc
  have hf2 : MemLp (fc : Torus2 → ℂ) 2 sys.systemG.μA := ContinuousMap.memLp (p := 2) _ ℂ fc
  have hu_eq : uSys = hf2.toLp fc := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := sys.systemG.μA) (𝕜 := ℂ) fc,
      hf2.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  have hpl : ∀ χ : PontryaginDual (Multiplicative Torus2),
      ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel uSys : _ → ℂ)
        χ = if χ = torus2Char p then 1 else 0 := fun χ ↦ by
    have hae := sys.systemG.plancherel_ae_eq_fourierTransform hf1 hf2
    rw [← hu_eq] at hae
    change (sys.systemG.plancherel uSys : _ → ℂ) χ = _
    rw [eq_of_ae_count_torus hae χ]
    have hint : (∫ z : Torus2, fc z * star (χ (Multiplicative.ofAdd z) : ℂ) ∂sys.systemG.μA) =
        ∫ z : Torus2, star ((χ * (torus2Char p)⁻¹) (Multiplicative.ofAdd z) : ℂ) ∂sys.systemG.μA :=
      by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        change fc z * star (χ (Multiplicative.ofAdd z) : ℂ) =
          star ((χ * (torus2Char p)⁻¹) (Multiplicative.ofAdd z) : ℂ)
        have hfc : fc z = fourier p.1 z.1 * fourier p.2 z.2 := rfl
        rw [hfc, ← coe_torus2Char, PontryaginDual.mul_apply, PontryaginDual.inv_apply,
          Circle.coe_mul, star_mul, Circle.coe_inv_eq_conj, RCLike.star_def, Complex.conj_conj,
          mul_comm]
    have hsep : ∀ η : PontryaginDual (Multiplicative Torus2),
        η ≠ 1 → ∃ z : Torus2, η (Multiplicative.ofAdd z) ≠ 1 := fun η hη ↦ by
      by_contra hall; push Not at hall
      exact hη (PontryaginDual.ext fun y ↦ hall y.toAdd)
    rw [hint, sys.systemG.integral_pair_star_of_prob hsep (χ * (torus2Char p)⁻¹)]
    by_cases hχ : χ = torus2Char p
    · subst hχ
      rw [mul_inv_cancel, Set.indicator_of_mem (Set.mem_singleton 1), Pi.one_apply, ite_eq_left rfl]
    · have hne : χ * (torus2Char p)⁻¹ ≠ 1 := fun h1 ↦ hχ (mul_inv_eq_one.mp h1)
      simp [hχ, hne]
  let u : Lp ℂ 2 (addHaarProb Torus2) := ContinuousMap.toLp 2 (addHaarProb Torus2) ℂ fc
  have hsum := hasSum_plancherel_charLp2 (isClosed_torusSubgroup n) u
  have hterm : (fun χ : PontryaginDual (Multiplicative Torus2) ↦
      ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel u : _ → ℂ)
        χ • charLp2 χ) =
      fun χ ↦ if χ = torus2Char p then charLp2 (torus2Char p) else 0 := funext fun χ ↦ by
    have hu_pl : ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel u :
          _ → ℂ) χ =
        ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel uSys :
          _ → ℂ) χ := rfl
    rw [hu_pl, hpl χ]
    by_cases hχ : χ = torus2Char p <;> simp [hχ]
  rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq (torus2Char p) (charLp2 (torus2Char p)))

/-- Single-mode function `f_{l₀}(a, b) = e^{2π i l₀ a}` on `𝕋²` (`examples.tex` line 127). -/
def torusSingleModeFun (l₀ : ℤ) : C(Torus2, ℂ) :=
  ⟨fun z ↦ fourier l₀ z.1, (fourier l₀).continuous.comp continuous_fst⟩

/-- Subgroup restriction `g_{n, l₀}(a, n a) = e^{2π i l₀ a}` on `H_n` (`examples.tex` line 127). -/
def torusSingleModeSubgroupFun (n : ℕ) (l₀ : ℤ) : C(torusSubgroup n, ℂ) :=
  ⟨fun z ↦ fourier l₀ z.1.1,
    (fourier l₀).continuous.comp (continuous_fst.comp continuous_subtype_val)⟩

/-- Closed-form continuous extension of the single-mode function `g_{n, l₀}` under the Sobolev
conditioning operator `M_n` (`examples.tex` line 136):
`(M_n g_n)(x, y) = ∑_{q ∈ ℤ} [(1 + (l₀ - n q)² + q²)^{-τ} / ∑_r (1 + (l₀ - n r)² + r²)^{-τ}]
e^{2π i ((l₀ - n q) x + q y)}`. -/
def torusSingleModeExtension (n : ℕ) {τ : ℝ} (hτ : 2 < τ) (l₀ : ℤ) : C(Torus2, ℂ) :=
  ⟨fun z ↦ ∑' q : ℤ,
      (((sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * q, q) /
          ∑' r : ℤ, sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * r, r) : ℝ) : ℂ) *
        (fourier (l₀ - (n : ℤ) * q) z.1 * fourier q z.2)),
    by
      have hden_pos := torusSobolev_restrictedDensity_pos n (by linarith : 1 < τ) l₀
      have hsum_num : Summable (fun q : ℤ ↦
          sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * q, q) /
            ∑' r : ℤ, sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * r, r)) :=
        ((summable_sobolevSpectralDensity2D (by linarith : 1 < τ)).comp_injective
          fun q₁ q₂ h ↦ congrArg Prod.snd h).div_const _
      refine continuous_tsum
        (fun q ↦ continuous_const.mul
          (((fourier (l₀ - (n : ℤ) * q)).continuous.comp continuous_fst).mul
            ((fourier q).continuous.comp continuous_snd)))
        hsum_num fun q z ↦ ?_
      have hw_nn : 0 ≤ sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * q, q) /
          ∑' r : ℤ, sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * r, r) :=
        div_nonneg (sobolevSpectralDensity2D_nonneg τ _) hden_pos.le
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, fourier_apply,
        Circle.norm_coe, fourier_apply, Circle.norm_coe, mul_one, mul_one]⟩

/-- Complete formalization of the single-mode example (`examples.tex` lines 127–137):
1. `ĝ_n(l) = 1` if `l = l₀` and `0` if `l ≠ l₀` (`examples.tex` lines 129–132).
2. `torusComplexConditioningOp n hτ (toLp g_{n, l₀})` agrees in `L²(𝕋²; ℂ)` both with the
   unconditional `L²` Fourier series over `q ∈ ℤ` and with the continuous function
   `torusSingleModeExtension n hτ l₀` (`examples.tex` line 136). -/
theorem torus_single_mode_closed_form (n : ℕ) {τ : ℝ} (hτ : 2 < τ) (l₀ : ℤ) :
    (∀ l : ℤ,
      torusSubgroupFourierCoeff n (torusSingleModeSubgroupFun n l₀) l =
        if l = l₀ then 1 else 0) ∧
    HasSum
      (fun q : ℤ ↦
        (((1 + (((l₀ - (n : ℤ) * q : ℤ) : ℝ) ^ 2 + (q : ℝ) ^ 2)) ^ (-τ) /
            ∑' r : ℤ,
              (1 + (((l₀ - (n : ℤ) * r : ℤ) : ℝ) ^ 2 + (r : ℝ) ^ 2)) ^ (-τ) : ℝ) : ℂ) •
          charLp2 (torus2Char (l₀ - (n : ℤ) * q, q)))
      (torusComplexConditioningOp n hτ
        (ContinuousMap.toLp 2 (addHaarProb (torusSubgroup n)) ℂ
          (torusSingleModeSubgroupFun n l₀))) ∧
    torusComplexConditioningOp n hτ
        (ContinuousMap.toLp 2 (addHaarProb (torusSubgroup n)) ℂ
          (torusSingleModeSubgroupFun n l₀)) =
      ContinuousMap.toLp 2 (addHaarProb Torus2) ℂ (torusSingleModeExtension n hτ l₀) := by
  have hg_coeff : ∀ l : ℤ,
      torusSubgroupFourierCoeff n (torusSingleModeSubgroupFun n l₀) l =
        if l = l₀ then 1 else 0 := fun l ↦ by
    dsimp only [torusSubgroupFourierCoeff, torusSingleModeSubgroupFun]
    change fourierCoeff (fourier l₀) l = if l = l₀ then 1 else 0
    rw [fourierCoeff_fourier, Pi.single_apply]
  let sys := compactSubgroupFourierDuality (isClosed_torusSubgroup n)
  have _ : IsProbabilityMeasure sys.systemH.μA :=
    isProbabilityMeasure_addHaarProb (torusSubgroup n)
  let gLp : Lp ℂ 2 (addHaarProb (torusSubgroup n)) :=
    ContinuousMap.toLp 2 (addHaarProb (torusSubgroup n)) ℂ (torusSingleModeSubgroupFun n l₀)
  have hg_planch : ∀ l : ℤ,
      ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemH.plancherel gLp : _ → ℂ)
        (torusQuotientEquiv n (Multiplicative.ofAdd l)) =
        if l = l₀ then 1 else 0 := fun l ↦ by
    let gSys : Lp ℂ 2 sys.systemH.μA := ContinuousMap.toLp 2 sys.systemH.μA ℂ
      (torusSingleModeSubgroupFun n l₀)
    have hg1 : MemLp (torusSingleModeSubgroupFun n l₀ : torusSubgroup n → ℂ) 1 sys.systemH.μA :=
      ContinuousMap.memLp (p := 1) sys.systemH.μA ℂ _
    have hg2 : MemLp (torusSingleModeSubgroupFun n l₀ : torusSubgroup n → ℂ) 2 sys.systemH.μA :=
      ContinuousMap.memLp (p := 2) sys.systemH.μA ℂ _
    have hLp : gSys = hg2.toLp (torusSingleModeSubgroupFun n l₀) := by
      apply Lp.ext
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := sys.systemH.μA) (𝕜 := ℂ)
        (torusSingleModeSubgroupFun n l₀), hg2.coeFn_toLp] with z h1 h2
      rw [h1, h2]
    have hae := sys.systemH.plancherel_ae_eq_fourierTransform hg1 hg2
    rw [← hLp] at hae
    change (sys.systemH.plancherel gSys : _ → ℂ) (torusQuotientEquiv n (Multiplicative.ofAdd l)) = _
    rw [eq_of_ae_count_torus hae (torusQuotientEquiv n (Multiplicative.ofAdd l)),
      ← sys.systemH.fourierTransform_def, ← torusSubgroupFourierCoeff_eq_systemH_fourierTransform,
      hg_coeff l]
  have hM_planch : ∀ l q : ℤ,
      ((compactSubgroupFourierDuality (isClosed_torusSubgroup n)).systemG.plancherel
          (torusComplexConditioningOp n hτ gLp) : _ → ℂ)
          (torus2Char (l - (n : ℤ) * q, q)) =
        if l = l₀ then
          ((sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * q, q) /
            ∑' r : ℤ, sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * r, r) : ℝ) : ℂ)
        else 0 := fun l q ↦ by
    rw [torusComplexConditioningOp_plancherel n hτ gLp, mk_torus2Char_coset, hg_planch l,
      torusSobolevDensity_char, torusSobolev_restrictedDensity]
    by_cases hl : l = l₀ <;> simp [hl, Complex.ofReal_div]
  let w : ℤ → ℝ := fun q ↦ sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * q, q) /
    ∑' r : ℤ, sobolevSpectralDensity2D τ (l₀ - (n : ℤ) * r, r)
  have hden_pos := torusSobolev_restrictedDensity_pos n (by linarith : 1 < τ) l₀
  have hw_sum : Summable w :=
    ((summable_sobolevSpectralDensity2D (by linarith : 1 < τ)).comp_injective
      fun q₁ q₂ h ↦ congrArg Prod.snd h).div_const _
  let baseChar : ℤ → C(Torus2, ℂ) := fun q ↦
    ⟨fun z ↦ fourier (l₀ - (n : ℤ) * q) z.1 * fourier q z.2,
      ((fourier (l₀ - (n : ℤ) * q)).continuous.comp continuous_fst).mul
        ((fourier q).continuous.comp continuous_snd)⟩
  let modeC : ℤ → C(Torus2, ℂ) := fun q ↦ ((w q : ℝ) : ℂ) • baseChar q
  have hmodeC_sum : Summable modeC :=
    Summable.of_norm_bounded hw_sum fun q ↦ by
      refine (ContinuousMap.norm_le _ (div_nonneg (sobolevSpectralDensity2D_nonneg τ _)
        hden_pos.le)).mpr fun z ↦ ?_
      dsimp only [modeC, baseChar]
      rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_mk, norm_mul, norm_mul,
        Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (sobolevSpectralDensity2D_nonneg τ _) hden_pos.le),
        fourier_apply, Circle.norm_coe, fourier_apply, Circle.norm_coe, mul_one, mul_one]
  have hmodeC_hasSum : HasSum modeC (torusSingleModeExtension n hτ l₀) := by
    refine hmodeC_sum.hasSum_iff.mpr ?_; ext z; rw [← ContinuousMap.tsum_apply hmodeC_sum]; rfl
  let T2 : C(Torus2, ℂ) →L[ℂ] Lp ℂ 2 (addHaarProb Torus2) :=
    ContinuousMap.toLp 2 (addHaarProb Torus2) ℂ
  have hT2_mode : ∀ q : ℤ,
      T2 (modeC q) = ((w q : ℝ) : ℂ) • charLp2 (torus2Char (l₀ - (n : ℤ) * q, q)) := fun q ↦ by
    dsimp only [modeC]; rw [T2.map_smul, toLp_torus2Char_eq_charLp2 n (l₀ - (n : ℤ) * q, q)]
  have hhasSum_ext :
      HasSum (fun q : ℤ ↦ ((w q : ℝ) : ℂ) • charLp2 (torus2Char (l₀ - (n : ℤ) * q, q)))
        (T2 (torusSingleModeExtension n hτ l₀)) :=
    (hmodeC_hasSum.map T2.toLinearMap.toAddMonoidHom T2.continuous).congr_fun fun q ↦
      (hT2_mode q).symm
  have hbase_M := hasSum_plancherel_charLp2 (isClosed_torusSubgroup n)
    (torusComplexConditioningOp n hτ gLp)
  let eShearDual : ℤ × ℤ ≃ PontryaginDual (Multiplicative Torus2) :=
    { toFun := fun lq ↦ torus2Char (lq.1 - (n : ℤ) * lq.2, lq.2)
      invFun := fun χ ↦
        let p := Multiplicative.toAdd (torus2DualEquiv.symm χ)
        (p.1 + (n : ℤ) * p.2, p.2)
      left_inv := fun lq ↦ by
        dsimp only
        have h1 : torus2Char (lq.1 - (n : ℤ) * lq.2, lq.2) =
            torus2DualEquiv (Multiplicative.ofAdd (lq.1 - (n : ℤ) * lq.2, lq.2)) := rfl
        rw [h1, ContinuousMulEquiv.symm_apply_apply, toAdd_ofAdd]
        exact Prod.ext (by dsimp; ring) rfl
      right_inv := fun χ ↦ by
        dsimp only
        set p := Multiplicative.toAdd (torus2DualEquiv.symm χ)
        have hp : (p.1 + (n : ℤ) * p.2 - (n : ℤ) * p.2, p.2) = p :=
          Prod.ext (by dsimp; ring) rfl
        rw [hp, torus2Char_symm_toAdd] }
  have hshear_hasSum : HasSum (fun lq : ℤ × ℤ ↦
      if lq.1 = l₀ then ((w lq.2 : ℝ) : ℂ) • charLp2 (torus2Char (l₀ - (n : ℤ) * lq.2, lq.2))
      else 0) (torusComplexConditioningOp n hτ gLp) :=
    (eShearDual.hasSum_iff.mpr hbase_M).congr_fun fun ⟨l, q⟩ ↦ by
      symm
      have he : eShearDual (l, q) = torus2Char (l - (n : ℤ) * q, q) := rfl
      rw [Function.comp_apply, he, hM_planch l q]
      by_cases hl : l = l₀ <;> simp [hl, w]
  have hinj_q : Function.Injective (fun q : ℤ ↦ ((l₀, q) : ℤ × ℤ)) :=
    fun q₁ q₂ h ↦ congrArg Prod.snd h
  have hhasSum_M :
      HasSum (fun q : ℤ ↦ ((w q : ℝ) : ℂ) • charLp2 (torus2Char (l₀ - (n : ℤ) * q, q)))
        (torusComplexConditioningOp n hτ gLp) := by
    refine ((hinj_q.hasSum_iff ?_).mpr hshear_hasSum).congr_fun fun q ↦ by simp
    rintro ⟨l, q⟩ hlq
    have hne : l ≠ l₀ := fun h ↦ hlq ⟨q, Prod.ext h.symm rfl⟩
    simp [hne]
  have heq_Lp : torusComplexConditioningOp n hτ gLp = T2 (torusSingleModeExtension n hτ l₀) :=
    hhasSum_M.unique hhasSum_ext
  refine ⟨hg_coeff, hhasSum_M.congr_fun fun q ↦ ?_, heq_Lp⟩
  dsimp only [w]
  simp_rw [sobolevSpectralDensity2D_apply]

end SingleModeExample

end Papers.arxiv_2608_04853
