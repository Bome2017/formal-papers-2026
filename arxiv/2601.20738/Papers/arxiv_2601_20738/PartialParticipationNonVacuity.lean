module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.PartialParticipationRates

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Intended-Domain Joint Non-Vacuity Under Partial Participation for SA-PEF

Construction of a non-degenerate probability space, i.i.d. uniform without-replacement client
sampling process ($K = 2$, $m = 1$, $p = 1/2$), filtration, Top-$1$ contractive sparsifier
($\delta = 2 > 1$), nonzero stochastic gradient noise ($\sigma = 1$), and heterogeneous smooth
objectives on `EuclideanSpace ℝ (Fin 2)` ($\nu = 1$, `gradF 0 ≠ gradF 1`) witnessing joint
satisfiability of `stationary_point_bound_ppNorm_const_stepsize_le` from `arXiv:2601.20738v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_20738.exists_intended_domain_pp_const_stepsize_instance`: joint
  intended-domain non-vacuity witness for `stationary_point_bound_ppNorm_const_stepsize_le`.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* `\label{rem:pp}` (lines 352–363), Appendix A.3 (lines 1451–1589), and Appendix C (lines
  1595–1603).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide notes).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

section PPJointNonVacuity

private abbrev PPNvSpace : Type := Bool × (ℕ → UniformClientSubset 2 1)

private noncomputable def ppNvBase : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbPpNvBase : IsProbabilityMeasure ppNvBase :=
  ⟨by simp [ppNvBase, ENNReal.inv_two_add_inv_two]⟩

private noncomputable def ppNvSubsetUnif : Measure (UniformClientSubset 2 1) :=
  (2⁻¹ : ℝ≥0∞) • ∑ s : UniformClientSubset 2 1, Measure.dirac s

private lemma finset_sum_measure_apply_ppr {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, ih]

private lemma isProbPpNvSubsetUnif : IsProbabilityMeasure ppNvSubsetUnif := by
  refine ⟨?_⟩
  have hc : Fintype.card (UniformClientSubset 2 1) = 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  rw [ppNvSubsetUnif, smul_apply, finset_sum_measure_apply_ppr, smul_eq_mul]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma real_singleton_ppNvSubsetUnif (s : UniformClientSubset 2 1) :
    ppNvSubsetUnif.real {s} = (1 / 2 : ℝ) := by
  rw [measureReal_def, ppNvSubsetUnif, smul_apply, finset_sum_measure_apply_ppr, smul_eq_mul,
    Finset.sum_eq_single s
      (fun _ _ hne ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton s), hne.symm])
      (fun hno ↦ absurd (Finset.mem_univ s) hno),
    Measure.dirac_apply' _ (measurableSet_singleton s), Set.indicator_of_mem rfl, Pi.one_apply,
    mul_one, ENNReal.toReal_inv]; norm_num

private noncomputable def ppNvMeasure : Measure PPNvSpace :=
  ppNvBase.prod (Measure.infinitePi fun _ : ℕ ↦ ppNvSubsetUnif)

private lemma isProbPpNvMeasure : IsProbabilityMeasure ppNvMeasure :=
  have _ := isProbPpNvBase
  have _ : ∀ _ : ℕ, IsProbabilityMeasure ppNvSubsetUnif := fun _ ↦ isProbPpNvSubsetUnif
  Measure.prod.instIsProbabilityMeasure _ _

private noncomputable def ppNvRestrict (r : ℕ) (ω : PPNvSpace) :
    Bool × (↥(Finset.range r) → UniformClientSubset 2 1) := (ω.1, (Finset.range r).restrict ω.2)

@[instance_reducible] private noncomputable def ppNvSeqSpace (r : ℕ) :
    MeasurableSpace PPNvSpace := MeasurableSpace.comap (ppNvRestrict r) inferInstance

private lemma ppNvSeqSpace_le (r : ℕ) : ppNvSeqSpace r ≤ Prod.instMeasurableSpace :=
  (measurable_fst.prodMk ((Finset.measurable_restrict _).comp measurable_snd)).comap_le

private lemma ppNvSeqSpace_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ppNvSeqSpace r₁ ≤ ppNvSeqSpace r₂ := by
  let restr : Bool × (↥(Finset.range r₂) → UniformClientSubset 2 1) →
      Bool × (↥(Finset.range r₁) → UniformClientSubset 2 1) := fun p ↦ (p.1, Finset.restrict₂
    (π := fun _ ↦ UniformClientSubset 2 1) (Finset.range_mono h) p.2)
  have hm : Measurable restr := measurable_fst.prodMk
    ((Finset.measurable_restrict₂ (Finset.range_mono h)).comp measurable_snd)
  rw [ppNvSeqSpace, ppNvSeqSpace, show ppNvRestrict r₁ = restr ∘ ppNvRestrict r₂ by ext ω <;> rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

private noncomputable def ppNvFiltration :
    ℕ → Filtration ℕ (inferInstance : MeasurableSpace PPNvSpace)
  | 0 => { seq := fun | 0 => ⊥ | _ + 1 => ppNvSeqSpace 0
           mono' := fun i j hij ↦ by
             cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
           le' := fun i ↦ by
             cases i with | zero => exact bot_le | succ _ => exact ppNvSeqSpace_le 0 }
  | r + 1 => { seq := fun _ ↦ ppNvSeqSpace (r + 1), mono' := fun _ _ _ ↦ le_rfl,
               le' := fun _ ↦ ppNvSeqSpace_le (r + 1) }

private noncomputable def ppNvUnit0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma norm_ppNvUnit0_sq : ‖ppNvUnit0‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ppNvUnit0]

private noncomputable def ppNvNoise (r : ℕ) (k : Fin 2) (t : ℕ) (ω : PPNvSpace) :
    EuclideanSpace ℝ (Fin 2) :=
  if r = 0 ∧ k = 0 ∧ t = 0 then (if ω.1 then ppNvUnit0 else -ppNvUnit0) else 0

private lemma stronglyMeasurable_bool_euc2 {α : Type*} {m : MeasurableSpace α}
    {f : α → Bool} (hf : Measurable[m] f) (g : Bool → EuclideanSpace ℝ (Fin 2)) :
    StronglyMeasurable[m] (fun a ↦ g (f a)) := by
  have hdis : @StronglyMeasurable Bool (EuclideanSpace ℝ (Fin 2)) _ Bool.instMeasurableSpace g := by
    rw [show g = Set.indicator {true} (fun _ ↦ g true) + Set.indicator {false} (fun _ ↦ g false)
      by ext b; cases b <;> simp]
    exact ((stronglyMeasurable_const : StronglyMeasurable fun _ : Bool ↦ g true).indicator
      trivial).add
      ((stronglyMeasurable_const : StronglyMeasurable fun _ : Bool ↦ g false).indicator trivial)
  exact hdis.comp_measurable hf

private lemma isLocalStochasticNoise_ppNvNoise (r : ℕ) :
    IsLocalStochasticNoise (ppNvFiltration r) ppNvMeasure 1 (ppNvNoise r) := by
  have _ := isProbPpNvBase
  have _ : ∀ _ : ℕ, IsProbabilityMeasure ppNvSubsetUnif := fun _ ↦ isProbPpNvSubsetUnif
  have hprob := isProbPpNvMeasure
  cases r with
  | succ m =>
    rw [show ppNvNoise (m + 1) = 0 by ext k t ω; simp [ppNvNoise]]
    exact isLocalStochasticNoise_zero (ppNvFiltration (m + 1)) ppNvMeasure zero_le_one
  | zero =>
    have hnorm1 : ‖ppNvUnit0‖ = 1 := by nlinarith [norm_ppNvUnit0_sq, norm_nonneg ppNvUnit0]
    have hmemLp : ∀ k : Fin 2, ∀ t : ℕ, MemLp (ppNvNoise 0 k t) 2 ppNvMeasure := fun k t ↦ by
      rw [show ppNvNoise 0 k t = fun ω ↦
        if k = 0 ∧ t = 0 then (if ω.1 then ppNvUnit0 else -ppNvUnit0) else 0 by
        ext ω; simp [ppNvNoise]]
      exact MemLp.of_bound (stronglyMeasurable_bool_euc2
        (measurable_fst : Measurable fun ω : PPNvSpace ↦ ω.1) (fun b ↦ if k = 0 ∧ t = 0 then
          (if b then ppNvUnit0 else -ppNvUnit0) else 0)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ by
          by_cases h : k = 0 ∧ t = 0 <;> cases hω : ω.1 <;> simp [h, hnorm1])
    rw [isLocalStochasticNoise_iff]
    refine ⟨zero_le_one, fun k ↦ ?_, hmemLp, fun k t ↦ ?_, fun t k₁ k₂ hne ↦ ?_⟩
    · by_cases hk : k = 0
      · subst hk; rw [MeasureTheory.isMartingaleDifference_iff]
        refine ⟨fun n ↦ ?_, fun n ↦ (hmemLp 0 n).integrable one_le_two, fun n ↦ ?_⟩
        · cases n with
          | zero =>
            exact stronglyMeasurable_bool_euc2 (@Measurable.comp _ _ _ (ppNvSeqSpace 0)
              Prod.instMeasurableSpace Bool.instMeasurableSpace Prod.fst (ppNvRestrict 0)
              measurable_fst (@comap_measurable _ _ Prod.instMeasurableSpace (ppNvRestrict 0)))
              (fun b ↦ if b then ppNvUnit0 else -ppNvUnit0)
          | succ m =>
            rw [show ppNvNoise 0 0 (m + 1) = 0 by ext ω; simp [ppNvNoise]]
            exact stronglyMeasurable_const
        · cases n with
          | zero =>
            change ppNvMeasure[ppNvNoise 0 0 0 | ⊥] =ᵐ[ppNvMeasure] 0; rw [condExp_bot]
            exact Filter.Eventually.of_forall fun _ ↦ by
              rw [show ∫ ω, ppNvNoise 0 0 0 ω ∂ppNvMeasure = 0 by
                rw [show ppNvNoise 0 0 0 = fun ω : PPNvSpace ↦
                    (fun b ↦ if b then ppNvUnit0 else -ppNvUnit0) ω.1 from rfl,
                  ppNvMeasure, integral_fun_fst, probReal_univ, one_smul, ppNvBase,
                  integral_add_measure (Integrable.smul_measure Integrable.of_finite (by simp))
                    (Integrable.smul_measure Integrable.of_finite (by simp)),
                  integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
                simp [ENNReal.toReal_inv, smul_neg]]; rfl
          | succ m => rw [show ppNvNoise 0 0 (m + 1) = 0 by ext ω; simp [ppNvNoise], condExp_zero]
      · rw [show ppNvNoise 0 k = 0 by ext n ω; simp [ppNvNoise, hk]]
        exact MeasureTheory.isMartingaleDifference_zero (ppNvFiltration 0) ppNvMeasure
    · by_cases h : k = 0 ∧ t = 0
      · rcases h with ⟨rfl, rfl⟩
        rw [show (fun ω ↦ ‖ppNvNoise 0 0 0 ω‖ ^ 2) = fun _ ↦ (1 : ℝ) ^ 2 by
          ext ω; cases hω : ω.1 <;> simp [ppNvNoise, hω, norm_ppNvUnit0_sq],
          condExp_const ((ppNvFiltration 0).le 0) ((1 : ℝ) ^ 2)]
      · rw [show (fun ω ↦ ‖ppNvNoise 0 k t ω‖ ^ 2) = 0 by ext ω; simp [ppNvNoise, h],
          condExp_zero]; exact Filter.Eventually.of_forall fun _ ↦ by norm_num
    · have hz : ∀ ω, ⟪ppNvNoise 0 k₁ t ω, ppNvNoise 0 k₂ t ω⟫ = 0 := fun ω ↦ by
        by_cases hk₁ : k₁ = 0
        · simp [ppNvNoise, show k₂ ≠ 0 from hk₁ ▸ hne.symm]
        · simp [ppNvNoise, hk₁]
      simp [hz]

private lemma ppNvSeqSpace_factors {F : Type*} [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [T1Space F] {r : ℕ} {u : PPNvSpace → F}
    (hu : StronglyMeasurable[ppNvSeqSpace r] u)
    (x₀ : ℕ → UniformClientSubset 2 1) (ω : PPNvSpace) :
    u ω = u (ω.1, Function.updateFinset x₀ (Finset.range r) ((Finset.range r).restrict ω.2)) :=
  hu.factorsThrough (Prod.ext rfl
    (Function.restrict_updateFinset x₀ ((Finset.range r).restrict ω.2)).symm)

private lemma isUniformClientSample_ppNv (r : ℕ) :
    IsUniformClientSample 1 (ppNvSeqSpace r) (ppNvSeqSpace (r + 1)) ppNvMeasure
      (fun ω ↦ (ω.2 r).1) := by
  have _ := isProbPpNvBase; have _ := isProbPpNvSubsetUnif
  have hp2 : ∀ _ : ℕ, IsProbabilityMeasure ppNvSubsetUnif := fun _ ↦ isProbPpNvSubsetUnif
  have hmeasM : ∀ S : Finset (Fin 2),
      MeasurableSet[ppNvSeqSpace (r + 1)] {ω : PPNvSpace | (ω.2 r).1 = S} := fun S ↦
    ⟨Set.univ ×ˢ ((fun f : ↥(Finset.range (r + 1)) → UniformClientSubset 2 1 ↦
        f ⟨r, Finset.mem_range.mpr (Nat.lt_succ_self r)⟩) ⁻¹' {s | s.1 = S}),
      MeasurableSet.univ.prod ((measurable_pi_apply _)
        (DiscreteMeasurableSpace.forall_measurableSet _)), by ext ω; simp [ppNvRestrict]⟩
  rw [isUniformClientSample_iff]
  refine ⟨le_rfl, by decide, fun ω ↦ (Finset.mem_powersetCard.mp (ω.2 r).2).2, hmeasM, ?_⟩
  intro S hS Z hZm hZi
  let s₀ : UniformClientSubset 2 1 := ⟨S, hS⟩; let x₀ : ℕ → UniformClientSubset 2 1 := fun _ ↦ s₀
  let g0 : Bool × (↥(Finset.range r) → UniformClientSubset 2 1) → ℝ :=
    fun p ↦ Z (p.1, Function.updateFinset x₀ (Finset.range r) p.2)
  have hgZ : ∀ ω : PPNvSpace, Z ω = g0 (ppNvRestrict r ω) :=
    fun ω ↦ ppNvSeqSpace_factors hZm x₀ ω
  let πr := Measure.pi fun _ : ↥(Finset.range r) ↦ ppNvSubsetUnif
  have _ : IsProbabilityMeasure πr := inferInstance
  have _ : IsFiniteMeasure (ppNvBase.prod πr) := inferInstance
  have hg0_int : Integrable g0 (ppNvBase.prod πr) := Integrable.of_finite
  let μpi := Measure.infinitePi fun _ : ℕ ↦ ppNvSubsetUnif
  have _ : IsProbabilityMeasure μpi := inferInstance
  have hRHS : ∫ ω, Z ω ∂ppNvMeasure = ∫ p, g0 p ∂(ppNvBase.prod πr) := by
    have hZ_r : Z = fun ω ↦ g0 (ppNvRestrict r ω) := funext hgZ
    have hZi' : Integrable (fun ω ↦ g0 (ppNvRestrict r ω)) (ppNvBase.prod μpi) := by
      rw [← hZ_r, ← ppNvMeasure]; exact hZi
    rw [hZ_r, ppNvMeasure, integral_prod _ hZi', integral_prod _ hg0_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun b ↦
      @MeasureTheory.integral_restrict_infinitePi ℕ (fun _ ↦ UniformClientSubset 2 1) _
        (fun _ : ℕ ↦ ppNvSubsetUnif) hp2 ℝ _ _ (Finset.range r) (fun y ↦ g0 (b, y))
        Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable)
  have hLHS : ∫ ω, (if (ω.2 r).1 = S then Z ω else 0) ∂ppNvMeasure =
      (1 / 2 : ℝ) * ∫ p, g0 p ∂(ppNvBase.prod πr) := by
    have hZ_int_cond : Integrable (fun ω : PPNvSpace ↦ if (ω.2 r).1 = S then Z ω else 0)
        (ppNvBase.prod μpi) := by
      rw [← ppNvMeasure, show (fun ω : PPNvSpace ↦ if (ω.2 r).1 = S then Z ω else 0) =
        {ω : PPNvSpace | (ω.2 r).1 = S}.indicator Z by
          ext ω; by_cases h : (ω.2 r).1 = S <;> simp [Set.indicator, h]]
      exact hZi.indicator (ppNvSeqSpace_le (r + 1) _ (hmeasM S))
    rw [ppNvMeasure, integral_prod _ hZ_int_cond, integral_prod _ hg0_int, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_); dsimp only
    have hdisj : Disjoint (Finset.range r) {r} :=
      Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
    let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ UniformClientSubset 2 1) hdisj
    have hm_u := MeasureTheory.measurePreserving_piFinsetUnion hdisj (fun _ : ℕ ↦ ppNvSubsetUnif)
    let gu : (↥(Finset.range r ∪ {r}) → UniformClientSubset 2 1) → ℝ := fun q ↦
      if (q ⟨r, Finset.mem_union_right _ (Finset.mem_singleton_self r)⟩).1 = S then
        g0 (b, Finset.restrict₂ (π := fun _ ↦ UniformClientSubset 2 1) Finset.subset_union_left q)
      else 0
    have hsub_u : (fun y : ℕ → UniformClientSubset 2 1 ↦ if (y r).1 = S then Z (b, y) else 0) =
        fun y ↦ gu ((Finset.range r ∪ {r}).restrict y) := funext fun y ↦ by rw [hgZ (b, y)]; rfl
    rw [hsub_u, @MeasureTheory.integral_restrict_infinitePi ℕ (fun _ ↦ UniformClientSubset 2 1) _
      (fun _ : ℕ ↦ ppNvSubsetUnif) hp2 ℝ _ _ (Finset.range r ∪ {r}) gu
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable, ← hm_u.integral_comp']
    let πs := Measure.pi fun _ : ↥({r} : Finset ℕ) ↦ ppNvSubsetUnif
    have _ : IsProbabilityMeasure πs := inferInstance
    have heq : (fun q ↦ gu (e q)) = fun q : (↥(Finset.range r) → UniformClientSubset 2 1) ×
          (↥({r} : Finset ℕ) → UniformClientSubset 2 1) ↦
        g0 (b, q.1) * if (q.2 ⟨r, Finset.mem_singleton_self r⟩).1 = S then 1 else 0 := by
      ext ⟨y, z⟩; dsimp only [gu]
      have he_eq : e (y, z) =
          Equiv.piFinsetUnion (fun _ : ℕ ↦ UniformClientSubset 2 1) hdisj (y, z) := rfl
      rw [he_eq, Equiv.piFinsetUnion_right (fun _ : ℕ ↦ UniformClientSubset 2 1) hdisj
          (Finset.mem_singleton_self r) (Finset.mem_union_right _ (Finset.mem_singleton_self r)),
        show Finset.restrict₂ (π := fun _ ↦ UniformClientSubset 2 1) Finset.subset_union_left
          (Equiv.piFinsetUnion (fun _ : ℕ ↦ UniformClientSubset 2 1) hdisj (y, z)) = y from
          funext fun ⟨_, hi⟩ ↦ Equiv.piFinsetUnion_left
            (fun _ : ℕ ↦ UniformClientSubset 2 1) hdisj hi (Finset.subset_union_left hi)]
      split_ifs <;> ring
    have hsing_int : (∫ z : ↥({r} : Finset ℕ) → UniformClientSubset 2 1,
        if (z ⟨r, Finset.mem_singleton_self r⟩).1 = S then (1 : ℝ) else 0 ∂πs) =
        (1 / 2 : ℝ) := by
      have hmp := MeasureTheory.measurePreserving_piUnique
        (fun _ : ↥({r} : Finset ℕ) ↦ ppNvSubsetUnif)
      let gs : UniformClientSubset 2 1 → ℝ := fun s ↦ if s.1 = S then (1 : ℝ) else 0
      have hfn :
          (fun z : ↥({r} : Finset ℕ) → UniformClientSubset 2 1 ↦
            if (z ⟨r, Finset.mem_singleton_self r⟩).1 = S then (1 : ℝ) else 0) =
          fun z ↦ gs (MeasurableEquiv.piUnique
            (fun _ : ↥({r} : Finset ℕ) ↦ UniformClientSubset 2 1) z) := by
        ext z
        simp [gs, Subsingleton.elim ⟨r, Finset.mem_singleton_self r⟩
          (default : ↥({r} : Finset ℕ))]
      rw [hfn]
      change (∫ z : ↥({r} : Finset ℕ) → UniformClientSubset 2 1,
          gs (MeasurableEquiv.piUnique
            (fun _ : ↥({r} : Finset ℕ) ↦ UniformClientSubset 2 1) z)
          ∂Measure.pi fun _ ↦ ppNvSubsetUnif) = (1 / 2 : ℝ)
      rw [hmp.integral_comp', integral_fintype Integrable.of_finite]
      simp_rw [real_singleton_ppNvSubsetUnif, gs]
      rw [Finset.sum_eq_single s₀ (fun _ _ hs ↦ by
          simp [show _ ≠ S from fun h ↦ hs (Subtype.ext h)])
        (fun hno ↦ absurd (Finset.mem_univ s₀) hno)]
      simp [s₀]
    change ∫ q, (fun q ↦ gu (e q)) q ∂(πr.prod πs) = _
    rw [heq, integral_prod_mul (fun y ↦ g0 (b, y))
      (fun z : ↥({r} : Finset ℕ) → UniformClientSubset 2 1 ↦
        if (z ⟨r, Finset.mem_singleton_self r⟩).1 = S then (1 : ℝ) else 0),
      hsing_int, mul_comm]
  rw [hLHS, hRHS]; simp [Nat.choose]

/-- **Intended-domain joint non-vacuity of `stationary_point_bound_ppNorm_const_stepsize_le`**:
on `EuclideanSpace ℝ (Fin 2)` with strict partial participation $K = 2, m = 1$ ($p = 1/2$),
$T = 2$ local steps, $R = 2$ rounds, Top-$1$ sparsification ($\delta = 2 > 1$), interior
$\alpha_r = 1/100 \in (0, 1)$, genuinely heterogeneous objectives ($\nu = 1 > 0$,
`gradF 0 ≠ gradF 1`), nontrivial noise ($\sigma = 1 > 0$), and independent uniform client
draws, all hypotheses of `stationary_point_bound_ppNorm_const_stepsize_le` hold jointly. -/
theorem exists_intended_domain_pp_const_stepsize_instance :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (ℱ : ℕ → Filtration ℕ mΩ) (m_comp : ℕ → MeasurableSpace Ω)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (M : ℕ → Ω → Finset (Fin 2))
      (ξ : ℕ → Fin 2 → ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (C : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α : ℕ → ℝ) (L σ β ν δ η η₀ E_max ρ_max_pp : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)),
      0 < participationRate 2 1 ∧ participationRate 2 1 < 1 ∧ 1 < δ ∧ 0 < σ ∧ 0 < ν ∧
      0 < α 0 ∧ α 0 < 1 ∧ gradF 0 ≠ gradF 1 ∧ ∫ ω, ‖ξ 0 0 0 ω‖ ^ 2 ∂μ = σ ^ 2 ∧
      0 < L ∧ 0 < η ∧ η ≤ 1 ∧ 0 < η₀ ∧ η₀ * L * (2 : ℝ) ≤ 1 / 8 ∧
      18 * β ^ 2 * (η₀ * L * (2 : ℝ)) ^ 2 ≤ 1 / 8 ∧ η ≤ 1 / (256 * β ^ 2 * L * η₀ * (2 : ℝ)) ∧
      0 ≤ E_max ∧
      (∀ r ∈ Finset.range 2, participationRate 2 1 * descentResidCoeff L η (α r) η₀ 2 ≤ E_max) ∧
      ρ_max_pp < 1 ∧
      (∀ r ∈ Finset.range 2, ppRhoFactor (participationRate 2 1) δ (α r) (η₀ * L * (2 : ℝ)) ≤
        ρ_max_pp) ∧
      ppConstTheta L β δ η η₀ 1 E_max ρ_max_pp 2 ≤ 1 / 2 ∧
      BddBelow (Set.range (globalObj f)) ∧
      (∀ k : Fin 2, TauCeti.HasLipschitzGrad L (f k) (gradF k)) ∧
      (∀ r : ℕ, (ℱ r) 2 ≤ m_comp r) ∧ (∀ r : ℕ, m_comp r ≤ (ℱ (r + 1)) 0) ∧
      (∀ r : ℕ, @IsLocalStochasticNoise Ω (EuclideanSpace ℝ (Fin 2)) mΩ _ _ 2 (ℱ r) μ σ (ξ r)) ∧
      IsGradientDissimilar gradF β ν ∧
      (∀ r : ℕ, ∀ k : Fin 2,
        @IsRandomContractiveCompressor Ω (EuclideanSpace ℝ (Fin 2)) mΩ _ δ
          ((ℱ r) 2) (m_comp r) μ (C r k)) ∧
      (∀ r : ℕ, @IsUniformClientSample Ω mΩ 2 1 (m_comp r) ((ℱ (r + 1)) 0) μ (M r)) ∧
      (2 : ℝ)⁻¹ * (∑ r ∈ Finset.range 2,
        ∫ ω, ‖globalGrad gradF
          (ppNormSapefModel M gradF ξ C α (fun _ ↦ η₀) η 2 1 w₀ r ω)‖ ^ 2 ∂μ) ≤
        32 * (globalObj f w₀ - globalObjInf f) /
            (η * participationRate 2 1 * η₀ * (2 : ℝ) * (2 : ℝ)) +
        128 * L * η * η₀ * σ ^ 2 / (1 : ℝ) +
        32 * (6 + 96 * L * η * η₀ * (2 : ℝ)) * η₀ ^ 2 * L ^ 2 * (2 : ℝ) * σ ^ 2 +
        32 * (84 + 1344 * L * η * η₀ * (2 : ℝ)) * η₀ ^ 2 * L ^ 2 * (2 : ℝ) ^ 2 * ν ^ 2 +
        256 * L * η * η₀ * (2 : ℝ) * ν ^ 2 +
        (1 - 1 / δ) * (32 / η) * (E_max / (1 - ρ_max_pp)) *
          ((4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (2 : ℝ) ^ 2) * σ ^ 2 +
            (8 * η₀ * (2 : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (2 : ℝ) ^ 3) * ν ^ 2) := by
  let shiftVec : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![ppNvUnit0, -ppNvUnit0]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ ‖x - shiftVec k‖ ^ 2 / 2
  let gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k x ↦ x - shiftVec k
  let M : ℕ → PPNvSpace → Finset (Fin 2) := fun r ω ↦ (ω.2 r).1
  let C : ℕ → Fin 2 → PPNvSpace → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ x ↦ Optimization.topKApply (Fin 2) 1 x
  let α : ℕ → ℝ := fun _ ↦ 1 / 100
  have hf : ∀ k : Fin 2, TauCeti.HasLipschitzGrad 1 (f k) (gradF k) := fun k ↦
    ⟨zero_le_one, fun x ↦ by
      have hc := ((TauCeti.hasLipschitzGrad_half_norm_sq
        (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt (x - shiftVec k)).comp x
        ((hasFDerivAt_id x).sub_const _)
      rwa [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] at hc,
      fun x y ↦ by rw [sub_sub_sub_cancel_right, one_mul]⟩
  have hbdd : BddBelow (Set.range (globalObj f)) := ⟨0, by
    rintro _ ⟨w, rfl⟩; rw [globalObj_apply]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ by dsimp only [f]; positivity)⟩
  have hgradF_ne : gradF 0 ≠ gradF 1 := fun heq ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun heq 0)
    simp [gradF, shiftVec, ppNvUnit0] at hc; norm_num at hc
  have hHet : IsGradientDissimilar gradF 1 1 :=
    isGradientDissimilar_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ by
      have hglob : globalGrad gradF x = x := by
        rw [globalGrad_apply, Fin.sum_univ_two]; dsimp only [gradF, shiftVec]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_neg_eq_add]
        ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [hglob, Fin.sum_univ_two]; dsimp only [gradF, shiftVec]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_neg_eq_add]
      rw [norm_sub_sq_real, norm_add_sq_real, norm_ppNvUnit0_sq]; norm_num; linarith⟩
  have hdetC : IsDetContractiveCompressor 2 (Optimization.topKApply (Fin 2) 1) := by
    simpa using isDetContractiveCompressor_topKApply (d := 2) (k := 1) le_rfl (by decide)
  have hℱ_comp : ∀ r : ℕ, (ppNvFiltration r) 2 ≤ ppNvSeqSpace r :=
    fun r ↦ by cases r <;> exact le_rfl
  have hcomp_next : ∀ r : ℕ, ppNvSeqSpace r ≤ (ppNvFiltration (r + 1)) 0 :=
    fun r ↦ ppNvSeqSpace_mono (Nat.le_succ r)
  have hprob := isProbPpNvMeasure
  have hC : ∀ r : ℕ, ∀ k : Fin 2, IsRandomContractiveCompressor 2
      ((ppNvFiltration r) 2) (ppNvSeqSpace r) ppNvMeasure (C r k) := fun r _ ↦
    hdetC.isRandomContractiveCompressor_of_measurable (Optimization.measurable_topKApply (Fin 2) 1)
      (hℱ_comp r) (ppNvSeqSpace_le r) ppNvMeasure
  have hξ_var : ∫ ω, ‖ppNvNoise 0 0 0 ω‖ ^ 2 ∂ppNvMeasure = (1 : ℝ) ^ 2 := by
    rw [show (fun ω ↦ ‖ppNvNoise 0 0 0 ω‖ ^ 2) = fun _ ↦ (1 : ℝ) by
      ext ω; cases hω : ω.1 <;> simp [ppNvNoise, hω, norm_ppNvUnit0_sq],
      integral_const, probReal_univ]; norm_num
  have hE_le : ∀ r ∈ Finset.range 2,
      participationRate 2 1 * descentResidCoeff 1 (1 / 1000) (α r) (1 / 200) 2 ≤ 6 / 1000000 :=
    fun _ _ ↦ by rw [participationRate_apply, descentResidCoeff_def]; dsimp only [α]; norm_num
  have hρ_le : ∀ r ∈ Finset.range 2,
      ppRhoFactor (participationRate 2 1) 2 (α r) ((1 / 200 : ℝ) * 1 * (2 : ℝ)) ≤
        9901 / 10000 := fun _ _ ↦ by
    rw [ppRhoFactor_apply, participationRate_apply, rhoFactor_def]; dsimp only [α]; norm_num
  have hΘ : ppConstTheta 1 1 2 (1 / 1000) (1 / 200) 1 (6 / 1000000) (9901 / 10000) 2 ≤ 1 / 2 := by
    rw [ppConstTheta_apply]; norm_num
  have hbound := stationary_point_bound_ppNorm_const_stepsize_le (w₀ := 0)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_le (by norm_num) hρ_le hΘ
    hbdd hf hℱ_comp hcomp_next isLocalStochasticNoise_ppNvNoise hHet hC isUniformClientSample_ppNv
  simp only [Nat.cast_ofNat, Nat.cast_one] at hbound
  exact ⟨PPNvSpace, inferInstance, ppNvMeasure, isProbPpNvMeasure, ppNvFiltration, ppNvSeqSpace,
    f, gradF, M, ppNvNoise, C, α, 1, 1, 1, 1, 2, 1 / 1000, 1 / 200, 6 / 1000000, 9901 / 10000, 0,
    by rw [participationRate_apply]; norm_num, by rw [participationRate_apply]; norm_num,
    by norm_num, by norm_num, by norm_num, by dsimp only [α]; norm_num,
    by dsimp only [α]; norm_num, hgradF_ne, hξ_var, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hE_le, by norm_num, hρ_le,
    hΘ, hbdd, hf, hℱ_comp, hcomp_next, isLocalStochasticNoise_ppNvNoise, hHet, hC,
    isUniformClientSample_ppNv, hbound⟩

end PPJointNonVacuity

end Papers.arxiv_2601_20738
end
