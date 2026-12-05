module

public import Papers.arxiv_2604_14061.RationalMeasure

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Papers.arxiv_2604_14061.CycleRounding
import Papers.arxiv_2604_14061.TypeClassBounds

/-!
# Method-of-Types Lifting Limit for Information-Constrained Optimal Transport

This module formalizes Lemma 2 (`\label{lem1}`, eq. `\eqref{e_66}`) of Jingbo Liu, *Two-Sided
Bounds for Entropic Optimal Transport via a Rate-Distortion Integral* (`arXiv:2604.14061v1`,
`CC0 1.0`): for any two rational probability distributions `γ` and `μ` on a finite-dimensional real
inner product space `E` and any mutual-information budget `R ≥ 0`, the expected maximum normalized
inner product `liftingSampleExpectation γ μ R N` converges along `atTop ⊓ 𝓟
(commonMeasureIntMultiples γ μ)` to `infoConstrainedOT γ μ R` (`tendsto_liftingSampleExpectation`),
yielding the `liminf` identity `infoConstrainedOT_eq_liminf_liftingSampleExpectation`.

## Main declarations

* `Papers.«arxiv-2604.14061».tendsto_liftingSampleExpectation`
* `Papers.«arxiv-2604.14061».infoConstrainedOT_eq_liminf_liftingSampleExpectation`

## Source correspondence

* `ISIT2026.tex`:
  - Lemma 2 (`\label{lem1}`, lines 353–499, eq. `\eqref{e_66}`):
    `tendsto_liftingSampleExpectation`, `infoConstrainedOT_eq_liminf_liftingSampleExpectation`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2604_14061

section LiftingHelpers

private def innerSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S₁ S₂ : Finset E) (P : S₁ × S₂ → ℝ) : ℝ := ∑ ab : S₁ × S₂, P ab * ⟪ab.1.1, ab.2.1⟫

private lemma abs_innerSum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S₁ S₂ : Finset E} {P : S₁ × S₂ → ℝ} (hP : MeasureTheory.IsWeightVec P) :
    |innerSum S₁ S₂ P| ≤ ∑ ab : S₁ × S₂, |⟪ab.1.1, ab.2.1⟫| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ab _ ↦
    (abs_mul _ _).trans_le (by
      rw [abs_of_nonneg (hP.nonneg ab)]; exact mul_le_of_le_one_left (abs_nonneg _) (hP.le_one ab))

private def discreteCouplingSet {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : 𝒳 → ℝ) (q : 𝒴 → ℝ) : Set (𝒳 × 𝒴 → ℝ) :=
  {P | MeasureTheory.IsWeightVec P ∧ marginalFst P = p ∧ marginalSnd P = q}

private lemma prod_mem_discreteCouplingSet {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : 𝒳 → ℝ} {q : 𝒴 → ℝ} (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q) :
    (fun ab : 𝒳 × 𝒴 ↦ p ab.1 * q ab.2) ∈ discreteCouplingSet p q :=
  ⟨⟨fun ab ↦ mul_nonneg (hp.nonneg ab.1) (hq.nonneg ab.2), by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hq.sum_eq_one, mul_one, hp.sum_eq_one]⟩,
    funext fun a ↦ by rw [marginalFst_apply]; simp_rw [← Finset.mul_sum, hq.sum_eq_one, mul_one],
    funext fun b ↦ by rw [marginalSnd_apply]; simp_rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]⟩

private lemma isDiscreteCoupling_curry {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : 𝒳 → ℝ} {q : 𝒴 → ℝ} {P : 𝒳 × 𝒴 → ℝ} (hP : P ∈ discreteCouplingSet p q) :
    MeasureTheory.IsDiscreteCoupling p q (Function.curry P) :=
  ⟨fun a b ↦ hP.1.nonneg (a, b), fun a ↦ (marginalFst_apply P a).symm.trans (congrFun hP.2.1 a),
   fun b ↦ (marginalSnd_apply P b).symm.trans (congrFun hP.2.2 b)⟩

private lemma isDiscreteCoupling_iff_uncurry_mem {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : 𝒳 → ℝ} (hp : MeasureTheory.IsWeightVec p) {q : 𝒴 → ℝ} {W : 𝒳 → 𝒴 → ℝ} :
    MeasureTheory.IsDiscreteCoupling p q W ↔ Function.uncurry W ∈ discreteCouplingSet p q :=
  ⟨fun hW ↦ ⟨⟨fun ab ↦ hW.nonneg ab.1 ab.2, by
      rw [Fintype.sum_prod_type]; exact hW.sum_sum_eq_one hp⟩,
    funext fun a ↦ (marginalFst_apply _ a).trans (hW.sum_snd a),
    funext fun b ↦ (marginalSnd_apply _ b).trans (hW.sum_fst b)⟩, isDiscreteCoupling_curry⟩

private lemma convex_discreteCouplingSet {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : 𝒳 → ℝ) (q : 𝒴 → ℝ) : Convex ℝ (discreteCouplingSet p q) := fun _ h₁ _ h₂ a b ha hb hab ↦
  ⟨⟨fun ab ↦ add_nonneg (mul_nonneg ha (h₁.1.nonneg ab)) (mul_nonneg hb (h₂.1.nonneg ab)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁.1.sum_eq_one, h₂.1.sum_eq_one, mul_one, hab]⟩,
    funext fun x ↦ by
      simp_rw [marginalFst_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← marginalFst_apply, h₁.2.1, h₂.2.1]; linear_combination p x * hab,
    funext fun y ↦ by
      simp_rw [marginalSnd_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← marginalSnd_apply, h₁.2.2, h₂.2.2]; linear_combination q y * hab⟩

private lemma isCompact_discreteCouplingSet {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : 𝒳 → ℝ} (hp : MeasureTheory.IsWeightVec p) (q : 𝒴 → ℝ) :
    IsCompact (discreteCouplingSet p q) := by
  rw [show discreteCouplingSet p q =
      (fun W : 𝒳 → 𝒴 → ℝ ↦ Function.uncurry W) '' {W | MeasureTheory.IsDiscreteCoupling p q W} by
    ext P; simp only [Set.mem_image, Set.mem_ofPred_eq, isDiscreteCoupling_iff_uncurry_mem hp]
    exact ⟨fun hP ↦ ⟨Function.curry P, hP, rfl⟩, fun ⟨_, hW, h⟩ ↦ h ▸ hW⟩]
  exact (MeasureTheory.isCompact_setOf_isDiscreteCoupling p q).image
    (continuous_pi fun ab ↦ (continuous_apply ab.2).comp (continuous_apply ab.1))

private lemma finiteProbMeasure_id_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (x : α) :
    MeasureTheory.finiteProbMeasure id w {x} = ENNReal.ofReal (w x) := by
  classical
  rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  simp [Set.indicator_singleton, Pi.single_apply]

private lemma discreteMutualInfo_eq_zero_iff_prod {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {p : 𝒳 → ℝ} {q : 𝒴 → ℝ} (hp : MeasureTheory.IsWeightVec p)
    (hq : MeasureTheory.IsWeightVec q) {P : 𝒳 × 𝒴 → ℝ} (hP : P ∈ discreteCouplingSet p q) :
    discreteMutualInfo P = 0 ↔ P = fun ab ↦ p ab.1 * q ab.2 := by
  refine ⟨fun hmi0 ↦ ?_, fun h ↦ h ▸ ?_⟩
  · classical
    have _ : IsProbabilityMeasure (MeasureTheory.finiteProbMeasure id P) :=
      MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hP.1
    have hprod := InformationTheory.mutualInfo_eq_zero_iff.mp <|
      (mutualInfo_finiteProbMeasure_eq_ofReal hP.1).trans (by simp [hmi0])
    have hcoupl : TauCeti.IsCoupling (MeasureTheory.finiteProbMeasure id P)
        (MeasureTheory.finiteProbMeasure id p) (MeasureTheory.finiteProbMeasure id q) := by
      rw [show MeasureTheory.finiteProbMeasure id P =
          MeasureTheory.discreteCouplingMeasure (id : 𝒳 → 𝒳) (id : 𝒴 → 𝒴) (Function.curry P) by
        rw [MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure]; rfl]
      exact MeasureTheory.isCoupling_discreteCouplingMeasure id id (isDiscreteCoupling_curry hP)
    rw [hcoupl.fst_eq, hcoupl.snd_eq] at hprod
    ext ⟨a, b⟩
    have hsing := congrArg (fun ν : Measure (𝒳 × 𝒴) ↦ ν {(a, b)}) hprod
    rw [finiteProbMeasure_id_singleton P (a, b), ← Set.singleton_prod_singleton, Measure.prod_prod,
      finiteProbMeasure_id_singleton p a, finiteProbMeasure_id_singleton q b,
      ← ENNReal.ofReal_mul (hp.nonneg a)] at hsing
    have hreal := congrArg ENNReal.toReal hsing
    rwa [ENNReal.toReal_ofReal (hP.1.nonneg (a, b)),
      ENNReal.toReal_ofReal (mul_nonneg (hp.nonneg a) (hq.nonneg b))] at hreal
  · have hpq := prod_mem_discreteCouplingSet hp hq
    rw [discreteMutualInfo_eq_sum_log hpq.1]
    refine Finset.sum_eq_zero fun ab _ ↦ ?_
    by_cases h0 : p ab.1 * q ab.2 = 0 <;> [simp [h0];
      (simp only [h0, ↓reduceIte, hpq.2.1, hpq.2.2]; rw [div_self h0, Real.log_one, mul_zero])]

private lemma convexOn_discreteMutualInfo_fiber {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : 𝒳 → ℝ) (q : 𝒴 → ℝ) :
    ConvexOn ℝ (discreteCouplingSet p q) (discreteMutualInfo : (𝒳 × 𝒴 → ℝ) → ℝ) :=
  ⟨convex_discreteCouplingSet p q, fun P₁ h₁ P₂ h₂ a b ha hb hab ↦ by
    have hcomb := convex_discreteCouplingSet p q h₁ h₂ ha hb hab
    simp only [discreteMutualInfo_def, h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2, hcomb.2.1, hcomb.2.2,
      smul_eq_mul]
    have hsum : a * discreteEntropy P₁ + b * discreteEntropy P₂ ≤
        discreteEntropy (a • P₁ + b • P₂) := by
      rw [discreteEntropy_def, discreteEntropy_def, discreteEntropy_def, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ab _ ↦
        Real.concaveOn_negMulLog.2 (h₁.1.nonneg ab) (h₂.1.nonneg ab) ha hb hab
    linear_combination hsum - (discreteEntropy p + discreteEntropy q) * hab⟩

private lemma mutualInfo_finiteProbMeasure_subtype {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {S₁ S₂ : Finset E} (h₁ : Nonempty S₁) (h₂ : Nonempty S₂)
    {P : S₁ × S₂ → ℝ} (hP : MeasureTheory.IsWeightVec P) :
    InformationTheory.mutualInfo
      (MeasureTheory.finiteProbMeasure (Prod.map (Subtype.val : S₁ → E) (Subtype.val : S₂ → E)) P) =
      ENNReal.ofReal (discreteMutualInfo P) := by
  classical
  have hinv : ∀ (S : Finset E) (a₀ : S),
      Measurable (fun e : E ↦ if h : e ∈ S then (⟨e, h⟩ : S) else a₀) := fun S a₀ U _ ↦ by
    classical
    have hpre : (fun e : E ↦ if h : e ∈ S then (⟨e, h⟩ : S) else a₀) ⁻¹' U =
        (Subtype.val '' U) ∪ (if a₀ ∈ U then (S : Set E)ᶜ else ∅) := by
      ext e; constructor
      · intro he; by_cases hes : e ∈ S
        · exact Or.inl ⟨⟨e, hes⟩, by simpa [hes] using he, rfl⟩
        · have ha₀ : a₀ ∈ U := by simpa [hes] using he
          exact Or.inr (by simp [ha₀, hes])
      · rintro (⟨x, hxU, rfl⟩ | hc)
        · simpa [x.2] using hxU
        · split_ifs at hc with ha₀
          · have hes : e ∉ S := hc; simpa [hes] using ha₀
          · exact hc.elim
    rw [hpre]
    refine (S.finite_toSet.subset (by rintro _ ⟨x, _, rfl⟩; exact x.2)).measurableSet.union ?_
    split_ifs <;> [exact S.finite_toSet.measurableSet.compl; exact MeasurableSet.empty]
  let f₁ : E → S₁ := fun e ↦ if h : e ∈ S₁ then ⟨e, h⟩ else Classical.arbitrary S₁
  let f₂ : E → S₂ := fun e ↦ if h : e ∈ S₂ then ⟨e, h⟩ else Classical.arbitrary S₂
  let g : S₁ × S₂ → E × E := Prod.map Subtype.val Subtype.val
  have hg : Measurable g := measurable_subtype_coe.prodMap measurable_subtype_coe
  let ρ₀ : Measure (S₁ × S₂) := MeasureTheory.finiteProbMeasure id P
  have _ : IsProbabilityMeasure ρ₀ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hP
  have hmap : MeasureTheory.finiteProbMeasure g P = ρ₀.map g :=
    MeasureTheory.map_finiteProbMeasure id P hg ▸ rfl
  have _ : IsProbabilityMeasure (ρ₀.map g) :=
    hmap ▸ MeasureTheory.isProbabilityMeasure_finiteProbMeasure g hP
  have hback : (ρ₀.map g).map (Prod.map f₁ f₂) = ρ₀ := by
    rw [Measure.map_map ((hinv S₁ _).prodMap (hinv S₂ _)) hg,
      show Prod.map f₁ f₂ ∘ g = id by ext ⟨a, b⟩ <;> simp [g, f₁, f₂], Measure.map_id]
  have hle₂ : InformationTheory.mutualInfo ρ₀ ≤ InformationTheory.mutualInfo (ρ₀.map g) := by
    nth_rw 1 [← hback]
    exact InformationTheory.mutualInfo_map_prodMap_le (ρ₀.map g) (hinv S₁ _) (hinv S₂ _)
  rw [hmap, le_antisymm (InformationTheory.mutualInfo_map_prodMap_le ρ₀
    (measurable_subtype_coe : Measurable (Subtype.val : S₁ → E))
    (measurable_subtype_coe : Measurable (Subtype.val : S₂ → E))) hle₂,
    mutualInfo_finiteProbMeasure_eq_ofReal hP]

private lemma infoConstrainedOT_eq_exists_max {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {S₁ S₂ : Finset E} {p : S₁ → ℝ} {q : S₂ → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q) {R : ℝ} (hR : 0 ≤ R) :
    let γ : Measure E := MeasureTheory.finiteProbMeasure Subtype.val p
    let μ : Measure E := MeasureTheory.finiteProbMeasure Subtype.val q
    ∃ P_opt ∈ discreteCouplingSet p q, discreteMutualInfo P_opt ≤ R ∧
      infoConstrainedOT γ μ R = innerSum S₁ S₂ P_opt ∧
      ∀ P ∈ discreteCouplingSet p q, discreteMutualInfo P ≤ R →
        innerSum S₁ S₂ P ≤ innerSum S₁ S₂ P_opt := by
  intro γ μ
  have _ : IsProbabilityMeasure γ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ hp
  have _ : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ hq
  have hpq := prod_mem_discreteCouplingSet hp hq
  have hP_ind_mem : (fun ab : S₁ × S₂ ↦ p ab.1 * q ab.2) ∈
      {P ∈ discreteCouplingSet p q | discreteMutualInfo P ≤ R} :=
    ⟨hpq, by rw [(discreteMutualInfo_eq_zero_iff_prod hp hq hpq).mpr rfl]; exact hR⟩
  obtain ⟨P_opt, hP_opt_mem, hP_opt_max⟩ := ((isCompact_discreteCouplingSet hp q).inter_right
    (isClosed_le continuous_discreteMutualInfo continuous_const)).exists_isMaxOn
    ⟨_, hP_ind_mem⟩ (by unfold innerSum; fun_prop : Continuous (innerSum S₁ S₂)).continuousOn
  refine ⟨P_opt, hP_opt_mem.1, hP_opt_mem.2, le_antisymm ?_ ?_,
    fun P hP hMI ↦ hP_opt_max ⟨hP, hMI⟩⟩
  · rw [infoConstrainedOT_def]
    refine csSup_le (Set.Nonempty.image _ ⟨γ.prod μ, prod_mem_admissibleInfoCouplings γ μ R⟩) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    rw [mem_admissibleInfoCouplings_iff] at hρ
    obtain ⟨W, hW, hW_eq⟩ := MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq
      Subtype.val Subtype.val hp hq hρ.1
    have hP_mem := (isDiscreteCoupling_iff_uncurry_mem hp).mp hW
    have hρ_eq : ρ = MeasureTheory.finiteProbMeasure
        (Prod.map (Subtype.val : S₁ → E) (Subtype.val : S₂ → E)) (Function.uncurry W) := by
      rw [← hW_eq, MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure]; rfl
    have hmi := hρ.2
    rw [hρ_eq, mutualInfo_finiteProbMeasure_subtype hp.nonempty hq.nonempty hP_mem.1,
      ENNReal.ofReal_le_ofReal_iff hR] at hmi
    change ∫ z : E × E, ⟪z.1, z.2⟫ ∂ρ ≤ innerSum S₁ S₂ P_opt
    rw [hρ_eq, MeasureTheory.integral_finiteProbMeasure _ hP_mem.1.nonneg]
    exact hP_opt_max ⟨hP_mem, hmi⟩
  · let ρ_opt : Measure (E × E) := MeasureTheory.finiteProbMeasure
      (Prod.map (Subtype.val : S₁ → E) (Subtype.val : S₂ → E)) P_opt
    have hρ_coupl : TauCeti.IsCoupling ρ_opt γ μ := by
      rw [show ρ_opt = MeasureTheory.discreteCouplingMeasure
          (Subtype.val : S₁ → E) (Subtype.val : S₂ → E) (Function.curry P_opt) by
        rw [MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure]; rfl]
      exact MeasureTheory.isCoupling_discreteCouplingMeasure Subtype.val Subtype.val
        (isDiscreteCoupling_curry hP_opt_mem.1)
    rw [← show ∫ z : E × E, ⟪z.1, z.2⟫ ∂ρ_opt = innerSum S₁ S₂ P_opt by
      rw [MeasureTheory.integral_finiteProbMeasure _ hP_opt_mem.1.1.nonneg]; rfl]
    refine le_infoConstrainedOT_of_mem (mem_admissibleInfoCouplings_iff.mpr ⟨hρ_coupl, ?_⟩)
      (MeasureTheory.integrable_finiteProbMeasure _ _ _)
      (MeasureTheory.integrable_finiteProbMeasure _ _ _)
    rw [mutualInfo_finiteProbMeasure_subtype hp.nonempty hq.nonempty hP_opt_mem.1.1]
    exact ENNReal.ofReal_le_ofReal hP_opt_mem.2

end LiftingHelpers

section LiftingExpectationFormula

private lemma sum_comp_eq_sum_empCount {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (u : Fin N → α) (f : α → ℝ) :
    ∑ i : Fin N, f (u i) = ∑ a : α, (empCount u a : ℝ) * f a := by
  rw [← Finset.sum_fiberwise Finset.univ u (fun i ↦ f (u i))]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul, empCount_def]

private lemma innerSum_empWeight_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {N : ℕ} {S₁ S₂ : Finset E} (u : Fin N → S₁) (z : Fin N → S₂) :
    innerSum S₁ S₂ (empWeight (fun i ↦ (u i, z i))) =
      normalizedSeqInner (fun i ↦ (u i).1) (fun i ↦ (z i).1) := by
  rw [innerSum, normalizedSeqInner_def,
    sum_comp_eq_sum_empCount (fun i ↦ (u i, z i)) (fun ab : S₁ × S₂ ↦ ⟪ab.1.1, ab.2.1⟫),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [empWeight_def, div_eq_mul_inv]; ring

private lemma pi_uniformProbMeasure_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSingletonClass α] {s : Finset α} (hs : s.Nonempty) :
    (Measure.pi fun _ : ι ↦ MeasureTheory.uniformProbMeasure (Subtype.val : s → α)) =
      MeasureTheory.uniformProbMeasure (fun v : ι → s ↦ fun j : ι ↦ (v j).1) := by
  classical
  let _ : Nonempty s := hs.to_subtype
  have _ : IsProbabilityMeasure (MeasureTheory.uniformProbMeasure (Subtype.val : s → α)) :=
    MeasureTheory.isProbabilityMeasure_uniformProbMeasure _
  refine Measure.pi_eq fun A _ ↦ ?_
  rw [MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  have hcard : ENNReal.ofReal ((Fintype.card (ι → s) : ℝ)⁻¹) =
      ∏ _ : ι, ENNReal.ofReal ((Fintype.card s : ℝ)⁻¹) := by
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity),
      inv_pow, ← Nat.cast_pow, Fintype.card_fun]
  simp_rw [show ∀ j : ι, MeasureTheory.uniformProbMeasure (Subtype.val : s → α) (A j) =
      ∑ a : s, ENNReal.ofReal ((Fintype.card s : ℝ)⁻¹) * (A j).indicator 1 a.1 from fun j ↦ by
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass], Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : ∀ j, (v j).1 ∈ A j
  · rw [Set.indicator_of_mem (fun j _ ↦ hv j), Pi.one_apply, mul_one, hcard]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Set.indicator_of_mem (hv j), Pi.one_apply, mul_one]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hv
    have hnot : (fun j ↦ (v j).1) ∉ Set.univ.pi A := fun hm ↦ hj₀ (hm j₀ trivial)
    rw [Set.indicator_of_notMem hnot, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm

private lemma map_uniformProbMeasure_subtype {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ↪ β) (he : Measurable e) (s : Finset α) :
    (MeasureTheory.uniformProbMeasure (Subtype.val : s → α)).map e =
      MeasureTheory.uniformProbMeasure (Subtype.val : s.map e → β) := by
  classical
  rw [MeasureTheory.map_uniformProbMeasure _ he, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_def,
    MeasureTheory.finiteProbMeasure_def]
  let φ : s ≃ s.map e := Equiv.ofBijective (fun a ↦ ⟨e a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
     fun b ↦ by obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp b.2; exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  rw [Fintype.card_congr φ]
  exact φ.sum_comp fun k ↦ ENNReal.ofReal ((Fintype.card (s.map e) : ℝ)⁻¹) • Measure.dirac k.1

private lemma liftingSampleExpectation_eq_typeClass_avg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E] {γ μ : Measure E} {S₁ S₂ : Finset E}
    (hS₁ : γ (S₁ : Set E)ᶜ = 0) (hS₂ : μ (S₂ : Set E)ᶜ = 0) {N : ℕ}
    (hNγ : IsIntMultipleMeasure N γ) (hNμ : IsIntMultipleMeasure N μ) {R : ℝ} (hR : 0 ≤ R) :
    let p_γ : S₁ → ℝ := fun a ↦ γ.real {a.1}
    let p_μ : S₂ → ℝ := fun b ↦ μ.real {b.1}
    let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
    have _ : Nonempty (Fin L) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
    liftingSampleExpectation γ μ R N =
      ((seqTypeClass N p_γ).card : ℝ)⁻¹ * ∑ u : seqTypeClass N p_γ,
        (((seqTypeClass N p_μ).card ^ L : ℕ) : ℝ)⁻¹ * ∑ v : Fin L → seqTypeClass N p_μ,
          Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin L ↦ innerSum S₁ S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i)))) := by
  intro p_γ p_μ L _
  have hCγ : (seqTypeClass N p_γ).Nonempty :=
    (seqTypeClass_nonempty_iff hNγ.pos).mpr (hNγ.isIntMultiplePMF_of_compl_eq_zero hS₁).1
  have hCμ : (seqTypeClass N p_μ).Nonempty :=
    (seqTypeClass_nonempty_iff hNμ.pos).mpr (hNμ.isIntMultiplePMF_of_compl_eq_zero hS₂).1
  have _ : Nonempty (seqTypeClass N p_γ) := hCγ.to_subtype
  have _ : Nonempty (seqTypeClass N p_μ) := hCμ.to_subtype
  let ν_γ := MeasureTheory.uniformProbMeasure (Subtype.val : seqTypeClass N p_γ → (Fin N → S₁))
  let ν_μ := MeasureTheory.uniformProbMeasure (Subtype.val : seqTypeClass N p_μ → (Fin N → S₂))
  let π_μ : Measure (Fin L → (Fin N → S₂)) := Measure.pi fun _ ↦ ν_μ
  have _ : IsProbabilityMeasure ν_γ := MeasureTheory.isProbabilityMeasure_uniformProbMeasure _
  have _ : IsProbabilityMeasure ν_μ := MeasureTheory.isProbabilityMeasure_uniformProbMeasure _
  have _ : IsProbabilityMeasure π_μ := Measure.pi.instIsProbabilityMeasure _
  have _ : MeasurableSingletonClass ((Fin N → S₁) × (Fin L → (Fin N → S₂))) :=
    Prod.instMeasurableSingletonClass
  let ι_γ : (Fin N → S₁) ↪ (Fin N → E) :=
    ⟨fun u i ↦ (u i).1, fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩
  let ι_μ : (Fin N → S₂) ↪ (Fin N → E) :=
    ⟨fun z i ↦ (z i).1, fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩
  have hι_γ : Measurable ι_γ :=
    measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)
  have hι_μ : Measurable ι_μ :=
    measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)
  have hι_π : Measurable (fun v : Fin L → (Fin N → S₂) ↦ fun j : Fin L ↦ ι_μ (v j)) :=
    measurable_pi_iff.mpr fun j ↦ hι_μ.comp (measurable_pi_apply j)
  have hmap_γ : uniformTypeClassMeasure N γ = ν_γ.map ι_γ := by
    rw [uniformTypeClassMeasure_def, measureTypeClassFinset_eq_map_of_compl_eq_zero hNγ hS₁]
    exact (map_uniformProbMeasure_subtype ι_γ hι_γ _).symm
  have hmap_μ : uniformTypeClassMeasure N μ = ν_μ.map ι_μ := by
    rw [uniformTypeClassMeasure_def, measureTypeClassFinset_eq_map_of_compl_eq_zero hNμ hS₂]
    exact (map_uniformProbMeasure_subtype ι_μ hι_μ _).symm
  have hmeas_sup : Measurable fun p : (Fin N → E) × (Fin L → (Fin N → E)) ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner p.1 (p.2 j)) := by
    let F : Fin L → (Fin N → E) × (Fin L → (Fin N → E)) → ℝ :=
      fun j p ↦ normalizedSeqInner p.1 (p.2 j)
    have hc : Continuous (Finset.univ.sup' Finset.univ_nonempty F) :=
      Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦ by
        dsimp only [F]; simp_rw [normalizedSeqInner_def]; fun_prop
    rw [show (fun p : (Fin N → E) × (Fin L → (Fin N → E)) ↦ Finset.univ.sup'
          Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner p.1 (p.2 j))) =
        Finset.univ.sup' Finset.univ_nonempty F from
      funext fun p ↦ by rw [Finset.sup'_apply]]
    exact hc.measurable
  have hstart := liftingSampleExpectation_eq_of_nonneg γ μ hR N
  dsimp only at hstart
  rw [hstart, hmap_γ, hmap_μ, (Measure.pi_map_pi fun _ : Fin L ↦ hι_μ.aemeasurable).symm,
    Measure.map_prod_map ν_γ π_μ hι_γ hι_π,
    integral_map (hι_γ.prodMap hι_π).aemeasurable hmeas_sup.aestronglyMeasurable]
  dsimp only [Prod.map_fst, Prod.map_snd]
  have hcongr : (∫ p : (Fin N → S₁) × (Fin L → (Fin N → S₂)),
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin L ↦ normalizedSeqInner (ι_γ p.1) (ι_μ (p.2 j))) ∂(ν_γ.prod π_μ)) =
      ∫ p : (Fin N → S₁) × (Fin L → (Fin N → S₂)),
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin L ↦ innerSum S₁ S₂ (empWeight (fun i ↦ (p.1 i, p.2 j i))))
        ∂(ν_γ.prod π_μ) :=
    integral_congr_ae (ae_of_all _ fun ⟨u, v⟩ ↦ by
      dsimp only; congr 1; funext j; exact (innerSum_empWeight_eq u (v j)).symm)
  rw [hcongr, MeasureTheory.integral_prod _ Integrable.of_finite]
  simp only [ν_γ, π_μ, ν_μ, pi_uniformProbMeasure_eq hCμ, MeasureTheory.integral_uniformProbMeasure,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]

end LiftingExpectationFormula

section AsymptoticAndCombinatorialHelpers

private lemma tendsto_add_one_pow_mul_exp_neg_mul {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ k * Real.exp (-(N : ℝ) * δ)) atTop (nhds 0) := by
  have h0 : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1) * δ) ^ k * Real.exp (-(((N : ℝ) + 1) * δ)))
      atTop (nhds 0) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hδ)
  have hconst : δ ^ k * Real.exp (-δ) ≠ 0 := (mul_pos (pow_pos hδ k) (Real.exp_pos (-δ))).ne'
  rw [show (fun N : ℕ ↦ ((N : ℝ) + 1) ^ k * Real.exp (-(N : ℝ) * δ)) = fun N : ℕ ↦
      (δ ^ k * Real.exp (-δ))⁻¹ * ((((N : ℝ) + 1) * δ) ^ k * Real.exp (-(((N : ℝ) + 1) * δ))) by
    funext N; rw [mul_pow, show -(((N : ℝ) + 1) * δ) = -(N : ℝ) * δ + -δ by ring, Real.exp_add]
    field_simp [hconst]]
  simpa using h0.const_mul (δ ^ k * Real.exp (-δ))⁻¹

private lemma avg_seqTypeClass_coord {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hN : 0 < N)
    {p : α → ℝ} (hp : IsIntMultiplePMF N p) (f : α → ℝ) (i : Fin N) :
    ((seqTypeClass N p).card : ℝ)⁻¹ * ∑ z : seqTypeClass N p, f (z.1 i) = ∑ a : α, p a * f a := by
  let C : Finset (Fin N → α) := seqTypeClass N p
  have hC_pos : (0 : ℝ) < (C.card : ℝ) :=
    Nat.cast_pos.mpr ((seqTypeClass_nonempty_iff hN).mpr hp).card_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord : ∀ k : Fin N, ∑ z : C, f (z.1 i) = ∑ z : C, f (z.1 k) := fun k ↦ by
    let σ : Equiv.Perm (Fin N) := Equiv.swap i k
    let φ : C ≃ C := ⟨fun z ↦ ⟨z.1 ∘ σ, comp_perm_mem_seqTypeClass z.2 σ⟩,
      fun z ↦ ⟨z.1 ∘ σ.symm, comp_perm_mem_seqTypeClass z.2 σ.symm⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ by simp), fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)⟩
    exact (φ.sum_comp _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp [φ, σ])
  have havg : (N : ℝ) * ∑ z : C, f (z.1 i) = (C.card : ℝ) * ((N : ℝ) * ∑ a : α, p a * f a) := by
    rw [show (N : ℝ) * ∑ z : C, f (z.1 i) = ∑ z : C, ∑ k : Fin N, f (z.1 k) by
      rw [← Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ (hcoord k).symm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
    have hz_eq : ∀ z : C, ∑ k : Fin N, f (z.1 k) = (N : ℝ) * ∑ a : α, p a * f a := fun z ↦ by
      rw [sum_comp_eq_sum_empCount z.1 f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show (empCount z.1 a : ℝ) = (N : ℝ) * p a by
        rw [← (mem_seqTypeClass_iff.mp z.2) a, empWeight_def, mul_div_cancel₀ _ hN_pos.ne']]; ring
    rw [Finset.sum_congr rfl fun z _ ↦ hz_eq z, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  rw [mul_left_cancel₀ hN_pos.ne' (by linarith : (N : ℝ) * ∑ z : C, f (z.1 i) =
      (N : ℝ) * ((C.card : ℝ) * ∑ a : α, p a * f a)), inv_mul_cancel_left₀ hC_pos.ne']

private lemma card_exists_mem_le {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ} (hL : 0 < L)
    (t : Finset α) (hcard : 0 < Fintype.card α) :
    ((Finset.univ.filter fun v : Fin L → α ↦ ∃ j : Fin L, v j ∈ t).card : ℝ) /
        (Fintype.card α : ℝ) ^ L ≤
      (L : ℝ) * ((t.card : ℝ) / (Fintype.card α : ℝ)) := by
  classical
  have hsub : (Finset.univ.filter fun v : Fin L → α ↦ ∃ j : Fin L, v j ∈ t) ⊆
      Finset.univ.biUnion fun j : Fin L ↦ Finset.univ.filter fun v : Fin L → α ↦ v j ∈ t :=
    fun v hv ↦ let ⟨j, hj⟩ := (Finset.mem_filter.mp hv).2
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hnat : (Finset.univ.filter fun v : Fin L → α ↦ ∃ j : Fin L, v j ∈ t).card ≤
      L * (t.card * Fintype.card α ^ (L - 1)) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    rw [show (Finset.univ.filter fun v : Fin L → α ↦ v j ∈ t) =
        Fintype.piFinset fun k : Fin L ↦ if k = j then t else Finset.univ by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun hv k ↦ by split_ifs with h <;> [exact h ▸ hv; exact Finset.mem_univ _],
        fun hv ↦ by simpa using hv j⟩]
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hconst : ∀ k ∈ Finset.univ.erase j,
        (if k = j then t else (Finset.univ : Finset α)).card = Fintype.card α :=
      fun _ hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hc_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hcard
  have hp0 : 0 < (Fintype.card α : ℝ) ^ (L - 1) := pow_pos hc_pos _
  have hps : (Fintype.card α : ℝ) ^ L = (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ (L - 1) := by
    exact_mod_cast (show Fintype.card α ^ L = Fintype.card α * Fintype.card α ^ (L - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ'])
  have h1r : ((Finset.univ.filter fun v : Fin L → α ↦ ∃ j : Fin L, v j ∈ t).card : ℝ) ≤
      (L : ℝ) * (t.card : ℝ) * (Fintype.card α : ℝ) ^ (L - 1) := by
    have hcast : ((L * (t.card * Fintype.card α ^ (L - 1)) : ℕ) : ℝ) =
        (L : ℝ) * (t.card : ℝ) * (Fintype.card α : ℝ) ^ (L - 1) := by push_cast; ring
    exact hcast ▸ (by exact_mod_cast hnat)
  rw [hps]
  exact (div_le_div_of_nonneg_right h1r (mul_pos hc_pos hp0).le).trans_eq
    (by rw [mul_div_mul_right _ _ hp0.ne', mul_div_assoc])

private lemma finset_avg_le_split {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (B : Finset Ω) (t C : ℝ) (hno : ∀ ω ∉ B, f ω ≤ t) (hub : ∀ ω, f ω ≤ C) :
    (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω ≤
      t + (C + |t|) * ((B.card : ℝ) / (Fintype.card Ω : ℝ)) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ ω : Ω, f ω ≤ t + (C + |t|) * (if ω ∈ B then 1 else 0) := fun ω ↦ by
    by_cases hω : ω ∈ B <;> simp only [hω, ↓reduceIte, mul_one, mul_zero, add_zero]
    · linarith [hub ω, neg_abs_le t]
    · exact hno ω hω
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hpt ω)
    (inv_nonneg.mpr hpos.le)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_boole, Finset.filter_univ_mem, mul_add,
    inv_mul_cancel_left₀ hpos.ne']; ring

end AsymptoticAndCombinatorialHelpers

section UpperAndLowerBounds

private structure RationalPairSetup {E : Type*} [MeasurableSpace E] (γ μ : Measure E) where
  S₁ : Finset E
  S₂ : Finset E
  hS₁ : γ (S₁ : Set E)ᶜ = 0
  hS₂ : μ (S₂ : Set E)ᶜ = 0
  hp₁ : MeasureTheory.IsWeightVec (fun a : S₁ ↦ γ.real {a.1})
  hp₂ : MeasureTheory.IsWeightVec (fun b : S₂ ↦ μ.real {b.1})
  hγ_eq : γ = MeasureTheory.finiteProbMeasure Subtype.val (fun a : S₁ ↦ γ.real {a.1})
  hμ_eq : μ = MeasureTheory.finiteProbMeasure Subtype.val (fun b : S₂ ↦ μ.real {b.1})

private abbrev RationalPairSetup.p₁ {E : Type*} [MeasurableSpace E] {γ μ : Measure E}
    (D : RationalPairSetup γ μ) (a : D.S₁) : ℝ := γ.real {a.1}

private abbrev RationalPairSetup.p₂ {E : Type*} [MeasurableSpace E] {γ μ : Measure E}
    (D : RationalPairSetup γ μ) (b : D.S₂) : ℝ := μ.real {b.1}

private lemma empWeight_mem_discreteCouplingSet {E : Type*} {N : ℕ} (hN : 0 < N)
    {S₁ S₂ : Finset E} [DecidableEq E] {p_γ : S₁ → ℝ} {p_μ : S₂ → ℝ}
    (u : seqTypeClass N p_γ) (z : seqTypeClass N p_μ) :
    empWeight (fun i ↦ (u.1 i, z.1 i)) ∈ discreteCouplingSet p_γ p_μ :=
  ⟨isWeightVec_empWeight hN _,
   funext fun a ↦ (marginalFst_empWeight u.1 z.1 a).trans (mem_seqTypeClass_iff.mp u.2 a),
   funext fun b ↦ (marginalSnd_empWeight u.1 z.1 b).trans (mem_seqTypeClass_iff.mp z.2 b)⟩

private lemma lifting_row_avg_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [DecidableEq E]
    {γ μ : Measure E} (D : RationalPairSetup γ μ) {R : ℝ} (hR : 0 ≤ R) {N : ℕ}
    (hNI : N ∈ commonMeasureIntMultiples γ μ) {t : ℝ}
    (hrow : ∀ u : seqTypeClass N D.p₁,
      let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
      have _ : Nonempty (Fin L) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
      (((seqTypeClass N D.p₂).card ^ L : ℕ) : ℝ)⁻¹ * ∑ v : Fin L → seqTypeClass N D.p₂,
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i)))) ≤ t) :
    liftingSampleExpectation γ μ R N ≤ t := by
  classical
  obtain ⟨hNγ, hNμ⟩ := mem_commonMeasureIntMultiples_iff.mp hNI
  have hCγ : (seqTypeClass N D.p₁).Nonempty :=
    (seqTypeClass_nonempty_iff hNγ.pos).mpr (hNγ.isIntMultiplePMF_of_compl_eq_zero D.hS₁).1
  have hCγ_pos : (0 : ℝ) < (seqTypeClass N D.p₁).card := Nat.cast_pos.mpr hCγ.card_pos
  rw [liftingSampleExpectation_eq_typeClass_avg D.hS₁ D.hS₂ hNγ hNμ hR]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hrow u)
    (inv_nonneg.mpr hCγ_pos.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    inv_mul_cancel_left₀ hCγ_pos.ne']

private lemma eventually_lifting_le_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {γ μ : Measure E}
    (D : RationalPairSetup γ μ) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop ⊓ 𝓟 (commonMeasureIntMultiples γ μ),
      liftingSampleExpectation γ μ R N ≤ infoConstrainedOT γ μ R + ε := by
  classical
  obtain ⟨P_opt, _, _, hOT_eq, hP_opt_max⟩ := infoConstrainedOT_eq_exists_max D.hp₁ D.hp₂ hR
  rw [← D.hγ_eq, ← D.hμ_eq] at hOT_eq
  set w : ℝ := infoConstrainedOT γ μ R
  let C : ℝ := ∑ ab : D.S₁ × D.S₂, |⟪ab.1.1, ab.2.1⟫|
  let K_high : Set (D.S₁ × D.S₂ → ℝ) :=
    {P ∈ discreteCouplingSet D.p₁ D.p₂ | w + ε / 2 ≤ innerSum D.S₁ D.S₂ P}
  have hK_cpct : IsCompact K_high := (isCompact_discreteCouplingSet D.hp₁ D.p₂).inter_right
    (isClosed_le continuous_const (by unfold innerSum; fun_prop : Continuous (innerSum D.S₁ D.S₂)))
  by_cases hK : K_high.Nonempty
  · obtain ⟨P_min, hP_min_mem, hP_min_isMin⟩ :=
      hK_cpct.exists_isMinOn hK continuous_discreteMutualInfo.continuousOn
    set δ : ℝ := discreteMutualInfo P_min - R
    have hδ_pos : 0 < δ := sub_pos.mpr (by
      by_contra hle; linarith [hP_opt_max P_min hP_min_mem.1 (not_lt.mp hle), hP_min_mem.2, hOT_eq])
    let K_exp : ℕ := Fintype.card (D.S₁ × D.S₂) + Fintype.card D.S₂
    have h_tend := (tendsto_add_one_pow_mul_exp_neg_mul hδ_pos K_exp).const_mul (C + |w + ε / 2|)
    rw [mul_zero] at h_tend
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_tend.eventually (Iic_mem_nhds (half_pos hε)))
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop N₀] with N hNN₀ hNI
    obtain ⟨hNγ, hNμ⟩ := mem_commonMeasureIntMultiples_iff.mp hNI
    have hCμ : (seqTypeClass N D.p₂).Nonempty :=
      (seqTypeClass_nonempty_iff hNμ.pos).mpr (hNμ.isIntMultiplePMF_of_compl_eq_zero D.hS₂).1
    have _ : Nonempty (seqTypeClass N D.p₂) := hCμ.to_subtype
    let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
    have hL_pos : 0 < L := floor_exp_mul_pos hR
    have _ : Nonempty (Fin L) := ⟨⟨0, hL_pos⟩⟩
    have hCμ_pos : (0 : ℝ) < (seqTypeClass N D.p₂).card := Nat.cast_pos.mpr hCμ.card_pos
    have hCμL_pos : 0 < ((seqTypeClass N D.p₂).card : ℝ) ^ L := pow_pos hCμ_pos L
    refine lifting_row_avg_le D hR hNI fun u ↦ ?_
    let f : (Fin L → seqTypeClass N D.p₂) → ℝ := fun v ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i))))
    let Bad : Finset (Fin L → seqTypeClass N D.p₂) := Finset.univ.filter fun v ↦ w + ε / 2 ≤ f v
    have hsplit := finset_avg_le_split f Bad (w + ε / 2) C
      (fun v hv ↦ le_of_not_ge fun hge ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
      (fun v ↦ Finset.sup'_le _ _ fun j _ ↦
        (le_abs_self _).trans (abs_innerSum_le (isWeightVec_empWeight hNγ.pos _)))
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hsplit
    let BadTypes : Finset (D.S₁ × D.S₂ → ℝ) :=
      (empTypesFinset (α := D.S₁ × D.S₂) N).filter (· ∈ K_high)
    have hBad_sub : Bad ⊆ BadTypes.biUnion fun Q ↦ Finset.univ.filter
        fun v : Fin L → seqTypeClass N D.p₂ ↦ ∃ j : Fin L, (v j).1 ∈ condSeqTypeClass N Q u.1 := by
      intro v hv
      obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i))))
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr
        ⟨(mem_empTypesFinset_iff hNγ.pos).mpr (isIntMultiplePMF_empWeight hNγ.pos _),
          empWeight_mem_discreteCouplingSet hNγ.pos u (v j), hj_eq ▸ (Finset.mem_filter.mp hv).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, mem_condSeqTypeClass_iff.mpr fun _ ↦ rfl⟩⟩
    have hterm : ∀ Q ∈ BadTypes,
        ((Finset.univ.filter fun v : Fin L → seqTypeClass N D.p₂ ↦
          ∃ j : Fin L, (v j).1 ∈ condSeqTypeClass N Q u.1).card : ℝ) /
            ((seqTypeClass N D.p₂).card : ℝ) ^ L ≤
          ((N : ℝ) + 1) ^ (Fintype.card D.S₂) * Real.exp (-(N : ℝ) * δ) := fun Q hQ ↦ by
      let t_Q : Finset (seqTypeClass N D.p₂) :=
        Finset.univ.filter fun z ↦ z.1 ∈ condSeqTypeClass N Q u.1
      have ht_card : (t_Q.card : ℝ) ≤ (condSeqTypeClass N Q u.1).card := by
        exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
          (fun _ hz ↦ (Finset.mem_filter.mp hz).2) fun _ _ _ _ h ↦ Subtype.ext h
      have hdiv_le : ((Finset.univ.filter fun v : Fin L → seqTypeClass N D.p₂ ↦
            ∃ j : Fin L, v j ∈ t_Q).card : ℝ) / ((seqTypeClass N D.p₂).card : ℝ) ^ L ≤
          (L : ℝ) * (((condSeqTypeClass N Q u.1).card : ℝ) /
            ((seqTypeClass N D.p₂).card : ℝ)) := by
        have h1 := card_exists_mem_le hL_pos t_Q
          (Fintype.card_coe (seqTypeClass N D.p₂) ▸ hCμ.card_pos)
        simp only [Fintype.card_coe] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ht_card hCμ_pos.le) (Nat.cast_nonneg L))
      rw [show (Finset.univ.filter fun v : Fin L → seqTypeClass N D.p₂ ↦
          ∃ j : Fin L, (v j).1 ∈ condSeqTypeClass N Q u.1) =
          Finset.univ.filter fun v : Fin L → seqTypeClass N D.p₂ ↦ ∃ j : Fin L, v j ∈ t_Q by
        ext v; simp [t_Q]]
      have hQ_int := (mem_empTypesFinset_iff hNγ.pos).mp (Finset.mem_filter.mp hQ).1
      have hQ_K := (Finset.mem_filter.mp hQ).2
      have hcb := (card_condSeqTypeClass_div_card_seqTypeClass_bounds hQ_int
        (by rw [hQ_K.1.2.1]; exact u.2)).2.2
      rw [hQ_K.1.2.2] at hcb
      have hmin : discreteMutualInfo P_min ≤ discreteMutualInfo Q := hP_min_isMin hQ_K
      have hexp_le : Real.exp (-(N : ℝ) * discreteMutualInfo Q) ≤ Real.exp (-(N : ℝ) * (R + δ)) :=
        Real.exp_le_exp.mpr (by dsimp [δ]; nlinarith)
      refine hdiv_le.trans ((mul_le_mul (Nat.floor_le (Real.exp_nonneg _))
        (hcb.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
        (div_nonneg (Nat.cast_nonneg _) hCμ_pos.le) (Real.exp_nonneg _)).trans_eq ?_)
      rw [Real.rpow_natCast, mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hbi : (Bad.card : ℝ) ≤ ∑ Q ∈ BadTypes,
        ((Finset.univ.filter fun v : Fin L → seqTypeClass N D.p₂ ↦
          ∃ j : Fin L, (v j).1 ∈ condSeqTypeClass N Q u.1).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    have hBad_prob : (Bad.card : ℝ) / ((seqTypeClass N D.p₂).card ^ L : ℕ) ≤
        ((N : ℝ) + 1) ^ K_exp * Real.exp (-(N : ℝ) * δ) := by
      rw [Nat.cast_pow]
      refine (div_le_div_of_nonneg_right hbi hCμL_pos.le).trans ?_
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, show ((N : ℝ) + 1) ^ K_exp * Real.exp (-(N : ℝ) * δ) =
          ((N : ℝ) + 1) ^ (Fintype.card (D.S₁ × D.S₂)) *
            (((N : ℝ) + 1) ^ (Fintype.card D.S₂) * Real.exp (-(N : ℝ) * δ)) by
        rw [← mul_assoc, ← pow_add]]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (card_empTypesFinset_le_pow hNγ.pos)
    have hC_pos : 0 ≤ C + |w + ε / 2| :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
    linarith [(mul_le_mul_of_nonneg_left hBad_prob hC_pos).trans (hN₀ N hNN₀)]
  · rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 1] with N _ hNI
    refine lifting_row_avg_le D hR hNI (t := w + ε) fun u ↦ ?_
    obtain ⟨hNγ, hNμ⟩ := mem_commonMeasureIntMultiples_iff.mp hNI
    have hCμ : (seqTypeClass N D.p₂).Nonempty :=
      (seqTypeClass_nonempty_iff hNμ.pos).mpr (hNμ.isIntMultiplePMF_of_compl_eq_zero D.hS₂).1
    let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
    have _ : Nonempty (Fin L) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
    have hCμL_pos : (0 : ℝ) < ((seqTypeClass N D.p₂).card ^ L : ℕ) :=
      Nat.cast_pos.mpr (pow_pos hCμ.card_pos L)
    have hpt : ∀ (v : Fin L → seqTypeClass N D.p₂) (j : Fin L),
        innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i))) ≤ w + ε := fun v j ↦ by
      have hlt : innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i))) < w + ε / 2 :=
        lt_of_not_ge fun hge ↦ hK ⟨_, empWeight_mem_discreteCouplingSet hNγ.pos u (v j), hge⟩
      linarith
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦
      Finset.sup'_le _ _ fun j _ ↦ hpt v j) (inv_nonneg.mpr hCμL_pos.le)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, inv_mul_cancel_left₀ hCμL_pos.ne']

private lemma lifting_eq_zero_budget {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {γ μ : Measure E} (D : RationalPairSetup γ μ) {N : ℕ}
    (hNI : N ∈ commonMeasureIntMultiples γ μ) :
    liftingSampleExpectation γ μ 0 N = infoConstrainedOT γ μ 0 := by
  classical
  let P_ind : D.S₁ × D.S₂ → ℝ := fun ab ↦ D.p₁ ab.1 * D.p₂ ab.2
  obtain ⟨P_opt, hP_opt_mem, hP_opt_mi, hOT_eq, _⟩ :=
    infoConstrainedOT_eq_exists_max D.hp₁ D.hp₂ le_rfl
  rw [← D.hγ_eq, ← D.hμ_eq, (discreteMutualInfo_eq_zero_iff_prod D.hp₁ D.hp₂ hP_opt_mem).mp
    (le_antisymm hP_opt_mi (discreteMutualInfo_nonneg hP_opt_mem.1))] at hOT_eq
  obtain ⟨hNγ, hNμ⟩ := mem_commonMeasureIntMultiples_iff.mp hNI
  have hp_γ_N : IsIntMultiplePMF N D.p₁ := (hNγ.isIntMultiplePMF_of_compl_eq_zero D.hS₁).1
  have hp_μ_N : IsIntMultiplePMF N D.p₂ := (hNμ.isIntMultiplePMF_of_compl_eq_zero D.hS₂).1
  have hCγ_pos : (0 : ℝ) < (seqTypeClass N D.p₁).card :=
    Nat.cast_pos.mpr ((seqTypeClass_nonempty_iff hNγ.pos).mpr hp_γ_N).card_pos
  rw [liftingSampleExpectation_eq_typeClass_avg D.hS₁ D.hS₂ hNγ hNμ le_rfl, hOT_eq]
  let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * 0))
  have hL1 : L = 1 := by simp [L]
  let j₀ : Fin L := ⟨0, floor_exp_mul_pos le_rfl⟩
  have _ : Nonempty (Fin L) := ⟨j₀⟩
  have hsub : ∀ j : Fin L, j = j₀ := fun j ↦ Fin.ext (by have := j.isLt; omega)
  have hrow : ∀ u : seqTypeClass N D.p₁,
      (((seqTypeClass N D.p₂).card ^ L : ℕ) : ℝ)⁻¹ * ∑ v : Fin L → seqTypeClass N D.p₂,
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i)))) =
        innerSum D.S₁ D.S₂ P_ind := fun u ↦ by
    let φ : (Fin L → seqTypeClass N D.p₂) ≃ seqTypeClass N D.p₂ :=
      ⟨fun v ↦ v j₀, fun z _ ↦ z, fun v ↦ funext fun j ↦ by rw [hsub j], fun _ ↦ rfl⟩
    have hsup : ∀ v : Fin L → seqTypeClass N D.p₂, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i)))) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪(u.1 i).1, ((φ v).1 i).1⟫ := fun v ↦
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
          rw [hsub j, innerSum_empWeight_eq, normalizedSeqInner_def]; rfl)
        (by
          have h1 := Finset.le_sup'
            (fun j : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i))))
            (Finset.mem_univ j₀)
          rwa [innerSum_empWeight_eq, normalizedSeqInner_def] at h1)
    simp_rw [hsup]
    rw [φ.sum_comp (fun z : seqTypeClass N D.p₂ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪(u.1 i).1, (z.1 i).1⟫),
      hL1, pow_one, ← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum,
      Finset.sum_congr rfl fun i _ ↦
        avg_seqTypeClass_coord hNμ.pos hp_μ_N (fun b : D.S₂ ↦ ⟪(u.1 i).1, b.1⟫) i,
      Finset.sum_comm, Finset.mul_sum]
    calc ∑ b : D.S₂, (N : ℝ)⁻¹ * ∑ i : Fin N, D.p₂ b * ⟪(u.1 i).1, b.1⟫
        = ∑ b : D.S₂, D.p₂ b * ∑ a : D.S₁, D.p₁ a * ⟪a.1, b.1⟫ := Finset.sum_congr rfl fun b _ ↦ by
          rw [← Finset.mul_sum, ← mul_left_comm,
            sum_comp_eq_sum_empCount u.1 (fun a : D.S₁ ↦ ⟪a.1, b.1⟫), Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← mul_assoc, inv_mul_eq_div, ← empWeight_def, mem_seqTypeClass_iff.mp u.2 a]
      _ = innerSum D.S₁ D.S₂ P_ind := by
          rw [innerSum, Fintype.sum_prod_type_right]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [P_ind]; ring
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, inv_mul_cancel_left₀ hCγ_pos.ne']

private lemma eventually_sub_le_lifting_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {γ μ : Measure E} (D : RationalPairSetup γ μ) {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop ⊓ 𝓟 (commonMeasureIntMultiples γ μ),
      infoConstrainedOT γ μ R - ε ≤ liftingSampleExpectation γ μ R N := by
  classical
  let P_ind : D.S₁ × D.S₂ → ℝ := fun ab ↦ D.p₁ ab.1 * D.p₂ ab.2
  have hP_ind_mem : P_ind ∈ discreteCouplingSet D.p₁ D.p₂ :=
    prod_mem_discreteCouplingSet D.hp₁ D.hp₂
  obtain ⟨P_opt, hP_opt_mem, hP_opt_mi, hOT_eq, _⟩ :=
    infoConstrainedOT_eq_exists_max D.hp₁ D.hp₂ hR.le
  rw [← D.hγ_eq, ← D.hμ_eq] at hOT_eq
  set w : ℝ := infoConstrainedOT γ μ R
  let C : ℝ := ∑ ab : D.S₁ × D.S₂, |⟪ab.1.1, ab.2.1⟫|
  let θ : ℝ := min (1 / 2) ((ε / 3) / (|w - innerSum D.S₁ D.S₂ P_ind| + 1))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  let P_θ : D.S₁ × D.S₂ → ℝ := (1 - θ) • P_opt + θ • P_ind
  have hP_θ_mem : P_θ ∈ discreteCouplingSet D.p₁ D.p₂ :=
    convex_discreteCouplingSet D.p₁ D.p₂ hP_opt_mem hP_ind_mem (by linarith) hθ_pos.le (by ring)
  have hP_θ_inner : w - ε / 3 ≤ innerSum D.S₁ D.S₂ P_θ := by
    have hlin : innerSum D.S₁ D.S₂ P_θ = (1 - θ) * w + θ * innerSum D.S₁ D.S₂ P_ind := by
      simp only [innerSum, P_θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hOT_eq]
    have h3 : θ * (|w - innerSum D.S₁ D.S₂ P_ind| + 1) ≤ ε / 3 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (w - innerSum D.S₁ D.S₂ P_ind)) hθ_pos.le]
  set δ : ℝ := θ * R / 2
  have hδ_pos : 0 < δ := by positivity
  have hP_θ_mi : discreteMutualInfo P_θ ≤ R - 2 * δ := by
    have hconv := (convexOn_discreteMutualInfo_fiber D.p₁ D.p₂).2 hP_opt_mem hP_ind_mem
      (show 0 ≤ 1 - θ by linarith) hθ_pos.le (by ring)
    rw [smul_eq_mul, smul_eq_mul,
      (discreteMutualInfo_eq_zero_iff_prod D.hp₁ D.hp₂ hP_ind_mem).mpr rfl, mul_zero,
      add_zero] at hconv
    linarith [mul_le_mul_of_nonneg_left hP_opt_mi (show 0 ≤ 1 - θ by linarith),
      show 2 * δ = θ * R by dsimp only [δ]; ring]
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuous_iff.mp
    (continuous_discreteMutualInfo (𝒳 := D.S₁) (𝒴 := D.S₂)) P_θ δ hδ_pos
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuous_iff.mp
    (by unfold innerSum; fun_prop : Continuous (innerSum D.S₁ D.S₂)) P_θ (ε / 3) (by positivity)
  have hη_pos : 0 < min η₁ η₂ := lt_min hη₁_pos hη₂_pos
  let K' : ℕ := Fintype.card D.S₁ * Fintype.card D.S₂
  let g : ℕ → ℝ := fun N ↦ (1 / 2) * (((N : ℝ) + 1) ^ (-(K' : ℝ))) * Real.exp ((N : ℝ) * δ)
  have hg_top : Tendsto g atTop atTop := by
    rw [show g = fun N : ℕ ↦ (2 * (((N : ℝ) + 1) ^ K' * Real.exp (-(N : ℝ) * δ)))⁻¹ by
      funext N; dsimp only [g]; have hp : ((N : ℝ) + 1) ^ K' ≠ 0 := by positivity
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast,
        show -(N : ℝ) * δ = -((N : ℝ) * δ) by ring, Real.exp_neg]
      field_simp [hp, (Real.exp_pos ((N : ℝ) * δ)).ne']]
    exact Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((tendsto_add_one_pow_mul_exp_neg_mul hδ_pos K').const_mul 2),
        Eventually.of_forall fun N ↦ Set.mem_Ioi.mpr (by positivity)⟩)
  have hexp_zero : Tendsto (fun N : ℕ ↦ (C + |w - 2 * ε / 3|) * Real.exp (-g N)) atTop (nhds 0) :=
    by simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg_top)).const_mul
      (C + |w - 2 * ε / 3|))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hexp_zero.eventually (Iic_mem_nhds (by positivity : 0 < ε / 3)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (((tendsto_natCast_atTop_atTop.atTop_mul_const hR).comp tendsto_id).eventually
      (eventually_ge_atTop (Real.log 2)))
  obtain ⟨N₃, hN₃⟩ := exists_nat_one_div_lt hη_pos
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (max N₁ (max N₂ (N₃ + 1)))] with N hN hNI
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNN₂ : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNN₃ : N₃ + 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨hNγ, hNμ⟩ := mem_commonMeasureIntMultiples_iff.mp hNI
  have hp_γ_N : IsIntMultiplePMF N D.p₁ := (hNγ.isIntMultiplePMF_of_compl_eq_zero D.hS₁).1
  have hp_μ_N : IsIntMultiplePMF N D.p₂ := (hNμ.isIntMultiplePMF_of_compl_eq_zero D.hS₂).1
  have hCγ : (seqTypeClass N D.p₁).Nonempty := (seqTypeClass_nonempty_iff hNγ.pos).mpr hp_γ_N
  have hCμ : (seqTypeClass N D.p₂).Nonempty := (seqTypeClass_nonempty_iff hNμ.pos).mpr hp_μ_N
  have _ : Nonempty (seqTypeClass N D.p₂) := hCμ.to_subtype
  obtain ⟨Q_N, hQ_N_int, hQ_N_fst, hQ_N_snd, hQ_N_dist⟩ := exists_intMultiplePMF_approx_le
    hP_θ_mem.1 (hP_θ_mem.2.1.symm ▸ hp_γ_N) (hP_θ_mem.2.2.symm ▸ hp_μ_N)
  rw [hP_θ_mem.2.1] at hQ_N_fst; rw [hP_θ_mem.2.2] at hQ_N_snd
  have hQ_N_lt : dist Q_N P_θ < min η₁ η₂ := by
    have hle : 1 / (N : ℝ) ≤ 1 / ((N₃ : ℝ) + 1) := by gcongr; exact_mod_cast hNN₃
    rw [dist_pi_lt_iff hη_pos]; exact fun ab ↦ (hQ_N_dist ab).trans_lt (hle.trans_lt hN₃)
  have hQ_N_mi : discreteMutualInfo Q_N ≤ R - δ := by
    have hd := hη₁ Q_N (hQ_N_lt.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_sub_lt_iff] at hd; linarith
  have hQ_N_inner : w - 2 * ε / 3 ≤ innerSum D.S₁ D.S₂ Q_N := by
    have hd := hη₂ Q_N (hQ_N_lt.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_sub_lt_iff] at hd; linarith
  let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
  let j₀ : Fin L := ⟨0, floor_exp_mul_pos hR.le⟩
  have _ : Nonempty (Fin L) := ⟨j₀⟩
  rw [liftingSampleExpectation_eq_typeClass_avg D.hS₁ D.hS₂ hNγ hNμ hR.le]
  have hCγ_pos : (0 : ℝ) < (seqTypeClass N D.p₁).card := Nat.cast_pos.mpr hCγ.card_pos
  have hrow : ∀ u : seqTypeClass N D.p₁,
      w - ε ≤ (((seqTypeClass N D.p₂).card ^ L : ℕ) : ℝ)⁻¹ * ∑ v : Fin L → seqTypeClass N D.p₂,
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦
          innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i)))) := fun u ↦ by
    let T_hit : Finset (seqTypeClass N D.p₂) :=
      Finset.univ.filter fun z ↦ z.1 ∈ condSeqTypeClass N Q_N u.1
    let Miss : Finset (Fin L → seqTypeClass N D.p₂) := Fintype.piFinset fun _ : Fin L ↦ T_hitᶜ
    let f : (Fin L → seqTypeClass N D.p₂) → ℝ := fun v ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i))))
    have hsplit := finset_avg_le_split (fun v ↦ -f v) Miss (-(w - 2 * ε / 3)) C
      (fun v hv ↦ neg_le_neg (by
        simp only [Miss, Fintype.mem_piFinset, Finset.mem_compl, not_forall,
          Classical.not_not] at hv
        obtain ⟨j, hj⟩ := hv
        have hle := Finset.le_sup'
          (fun j' : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j').1 i))))
          (Finset.mem_univ j)
        exact hQ_N_inner.trans (by
          rwa [show empWeight (fun i ↦ (u.1 i, (v j).1 i)) = Q_N from
            funext (mem_condSeqTypeClass_iff.mp (Finset.mem_filter.mp hj).2)] at hle)))
      (fun v ↦ neg_le.mpr (by
        have hj0 := Finset.le_sup'
          (fun j : Fin L ↦ innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j).1 i))))
          (Finset.mem_univ j₀)
        linarith [neg_abs_le (innerSum D.S₁ D.S₂ (empWeight (fun i ↦ (u.1 i, (v j₀).1 i)))),
          abs_innerSum_le (isWeightVec_empWeight hNγ.pos (fun i ↦ (u.1 i, (v j₀).1 i)))]))
    simp only [Finset.sum_neg_distrib, mul_neg, abs_neg, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe] at hsplit
    have hT_card : T_hit.card = (condSeqTypeClass N Q_N u.1).card :=
      Finset.card_bij (fun z _ ↦ z.1) (fun _ hz ↦ (Finset.mem_filter.mp hz).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦
          ⟨⟨z, by rw [← hQ_N_snd]; exact mem_seqTypeClass_of_mem_condSeqTypeClass hz⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
    have hle_c : T_hit.card ≤ (seqTypeClass N D.p₂).card :=
      Fintype.card_coe (seqTypeClass N D.p₂) ▸ Finset.card_le_univ T_hit
    let p_hit : ℝ := (T_hit.card : ℝ) / ((seqTypeClass N D.p₂).card : ℝ)
    have hp_hit_le_one : p_hit ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hle_c) (Nat.cast_nonneg _)
    have hp_hit_lb : ((N : ℝ) + 1) ^ (-(K' : ℝ)) * Real.exp (-(N : ℝ) * (R - δ)) ≤ p_hit := by
      have hu_marg : u.1 ∈ seqTypeClass N (marginalFst Q_N) := by rw [hQ_N_fst]; exact u.2
      have hcb := (card_condSeqTypeClass_div_card_seqTypeClass_bounds hQ_N_int hu_marg).2.1
      rw [hQ_N_snd, ← hT_card] at hcb
      refine le_trans ?_ hcb
      rw [show (K' : ℝ) = (Fintype.card D.S₁ : ℝ) * (Fintype.card D.S₂ : ℝ) by
        simp [K', Nat.cast_mul]]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    have hMiss_le_exp : (Miss.card : ℝ) / (((seqTypeClass N D.p₂).card ^ L : ℕ) : ℝ) ≤
        Real.exp (-((L : ℝ) * p_hit)) := by
      have hm : Miss.card = ((seqTypeClass N D.p₂).card - T_hit.card) ^ L := by
        simp only [Miss, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.card_compl, Fintype.card_coe]
      rw [hm, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hle_c, ← div_pow, sub_div,
        div_self (Nat.cast_pos.mpr hCμ.card_pos).ne']
      have h1 : 1 - p_hit ≤ Real.exp (-p_hit) := by linarith [Real.add_one_le_exp (-p_hit)]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr hp_hit_le_one) h1 L).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hL_lb : (1 / 2 : ℝ) * Real.exp ((N : ℝ) * R) ≤ (L : ℝ) := by
      have hexp2 : 2 ≤ Real.exp ((N : ℝ) * R) :=
        (Real.exp_log (by norm_num)).symm.trans_le (Real.exp_le_exp.mpr (hN₂ N hNN₂))
      linarith [Nat.sub_one_lt_floor (Real.exp ((N : ℝ) * R))]
    have hLp_ge : g N ≤ (L : ℝ) * p_hit := by
      rw [show g N = ((1 / 2 : ℝ) * Real.exp ((N : ℝ) * R)) *
          (((N : ℝ) + 1) ^ (-(K' : ℝ)) * Real.exp (-(N : ℝ) * (R - δ))) by
        dsimp only [g]
        rw [show Real.exp ((N : ℝ) * δ) =
            Real.exp ((N : ℝ) * R) * Real.exp (-(N : ℝ) * (R - δ)) by
          rw [← Real.exp_add]; congr 1; ring]; ring]
      exact mul_le_mul hL_lb hp_hit_lb (by positivity) (by positivity)
    have hC_pos : 0 ≤ C + |w - 2 * ε / 3| :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
    have hmiss_bd := (mul_le_mul_of_nonneg_left
      (hMiss_le_exp.trans (Real.exp_le_exp.mpr (neg_le_neg hLp_ge))) hC_pos).trans (hN₁ N hNN₁)
    dsimp only [f] at hsplit
    linarith [neg_le_neg hsplit]
  refine (?_ : w - ε = ((seqTypeClass N D.p₁).card : ℝ)⁻¹ *
      ∑ _u : seqTypeClass N D.p₁, (w - ε)).trans_le
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hrow u) (inv_nonneg.mpr hCγ_pos.le))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    inv_mul_cancel_left₀ hCγ_pos.ne']

section MainResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Method-of-types lifting limit (Lemma 2, `lem1`, eq. `e_66`)**: for any two rational
probability distributions `γ` and `μ` on a finite-dimensional Borel real inner product space `E` and
any mutual-information budget `R ≥ 0`, the expected maximum normalized inner product
`liftingSampleExpectation γ μ R N` converges along `atTop ⊓ 𝓟 (commonMeasureIntMultiples γ μ)` to
`infoConstrainedOT γ μ R`. -/
theorem tendsto_liftingSampleExpectation
    {γ μ : Measure E} (hγ : IsRationalMeasure γ) (hμ : IsRationalMeasure μ)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (liftingSampleExpectation γ μ R)
      (atTop ⊓ 𝓟 (commonMeasureIntMultiples γ μ))
      (nhds (infoConstrainedOT γ μ R)) := by
  classical
  obtain ⟨_, hγ₁⟩ := isRationalMeasure_iff.mp hγ
  obtain ⟨_, hμ₂⟩ := isRationalMeasure_iff.mp hμ
  let S₁ : Finset E := hγ₁.finite_atoms.toFinset
  let S₂ : Finset E := hμ₂.finite_atoms.toFinset
  have hS₁ : γ (S₁ : Set E)ᶜ = 0 :=
    hγ₁.compl_eq_zero_of_atoms_subset fun z hz ↦ hγ₁.finite_atoms.mem_toFinset.mpr hz
  have hS₂ : μ (S₂ : Set E)ᶜ = 0 :=
    hμ₂.compl_eq_zero_of_atoms_subset fun z hz ↦ hμ₂.finite_atoms.mem_toFinset.mpr hz
  obtain ⟨hp₁_int, hγ_eq⟩ := hγ₁.isIntMultiplePMF_of_compl_eq_zero hS₁
  obtain ⟨hp₂_int, hμ_eq⟩ := hμ₂.isIntMultiplePMF_of_compl_eq_zero hS₂
  let D : RationalPairSetup γ μ :=
    ⟨S₁, S₂, hS₁, hS₂, hp₁_int.isWeightVec, hp₂_int.isWeightVec, hγ_eq, hμ_eq⟩
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_inf_principal]
    exact Eventually.of_forall fun _ hNI ↦ (lifting_eq_zero_budget D hNI).symm
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_lifting_le_add D hR_pos.le (half_pos hε),
      eventually_sub_le_lifting_pos D hR_pos (half_pos hε)] with _ h1 h2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Lemma 2 (`lem1`, eq. `e_66`)**: for any two rational probability distributions `γ` and `μ` on
a finite-dimensional Borel real inner product space `E` and any `R ≥ 0`,
`infoConstrainedOT γ μ R = Filter.liminf (liftingSampleExpectation γ μ R)
(atTop ⊓ 𝓟 (commonMeasureIntMultiples γ μ))`. -/
theorem infoConstrainedOT_eq_liminf_liftingSampleExpectation
    {γ μ : Measure E} (hγ : IsRationalMeasure γ) (hμ : IsRationalMeasure μ)
    {R : ℝ} (hR : 0 ≤ R) :
    infoConstrainedOT γ μ R =
      Filter.liminf (liftingSampleExpectation γ μ R)
        (atTop ⊓ 𝓟 (commonMeasureIntMultiples γ μ)) := by
  have _ := neBot_atTop_inf_commonMeasureIntMultiples hγ hμ
  exact (tendsto_liftingSampleExpectation hγ hμ hR).liminf_eq.symm

end MainResults

end UpperAndLowerBounds

end Papers.arxiv_2604_14061

end
