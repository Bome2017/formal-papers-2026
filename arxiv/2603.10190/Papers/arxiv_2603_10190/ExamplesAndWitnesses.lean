module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Michele Caprio,
   "Hoeffding-Type Concentration Bounds for Exchangeable Random Variables", arXiv:2603.10190
   (v3), https://arxiv.org/abs/2603.10190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2603_10190.ExchangeableHoeffding

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.DeFinetti.CanonicalMixture
import TauCeti.Probability.DeFinetti.Correspondence
import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge

/-!
# Examples, Counter-Contrasts, and Non-Vacuity Witnesses

Lean 4 formalization (standard Lean axioms) of Remark 3.7, Section 3.1, and non-vacuity
benchmark witnesses from Gottschling and Caprio, *Hoeffding-Type Concentration Bounds for
Exchangeable Random Variables* (`arXiv:2603.10190v3`, `arxiv_draft-2.tex`).

## Main declarations

* Component laws: `diracUnitMeasure`, `bernoulliUnitMeasure`, `bernoulliUnitMeasureReal`,
  `continuous_bernoulliUnitMeasureReal`, `twoPointDegenerateMixture`, `twoPointBernoulliMixture`
  (with `_def` and `unitMean_*` lemmas).
* Remark 3.7: `rHalf`, `remark_constBernoulli_{exchangeable, marginal, sampleMean,
  prob_dev_eq_one, deFinettiMeasure, centres}`, `remark_iidBernoulli_contrast`.
* Section 3.1: `unif0307Unit`, `support_unif0307Unit`,
  `bernoulliUniformMixture`, `support_bernoulliUniformMixture`,
  `deFinettiComponentMeanSet_bernoulliUniformMixture`,
  `deFinettiSupport{Inf,Sup}Mean_bernoulliUniformMixture`, `exchangeable_bernoulliUniformMixture`,
  `deFinettiMeasure_bernoulliUniformMixture`, `not_iIndepFun_bernoulliUniformMixture`,
  `hierarchicalBernoulliUniformLaw`, `ae_tendsto_sampleMeanUnit_hierarchicalBernoulliUniformLaw`.
* Lemma 3.1 benchmark: `exchangeable_hoeffding_bernoulliMixture_benchmark`.

## Source correspondence

* Remark 3.7 (`arxiv_draft-2.tex` v3, L1035–1064): `remark_constBernoulli_*`,
  `remark_iidBernoulli_contrast`.
* Section 3.1 (`\label{sec:example}`, `arxiv_draft-2.tex` v3, L1115–1250): `unif0307Unit`,
  `bernoulliUniformMixture`, `*_bernoulliUniformMixture`, `hierarchicalBernoulliUniformLaw`,
  `ae_tendsto_sampleMeanUnit_hierarchicalBernoulliUniformLaw`.
* Lemma 3.1 benchmark (`\label{lem:exchhoeff}`, `arxiv_draft-2.tex` v3, L533–560):
  `exchangeable_hoeffding_bernoulliMixture_benchmark`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10190

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

private theorem deFinetti_coord_barycenter
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    let P := Measure.deFinettiBarycenter (ρ : Measure (ProbabilityMeasure unitInterval))
    let X : ℕ → (ℕ → unitInterval) → unitInterval := fun n x ↦ x n
    IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧
      TauCeti.Probability.Exchangeable P X ∧ TauCeti.Probability.deFinettiMeasure P X = ρ := by
  dsimp only
  let P := Measure.deFinettiBarycenter (ρ : Measure (ProbabilityMeasure unitInterval))
  let X : ℕ → (ℕ → unitInterval) → unitInterval := fun n x ↦ x n
  have hX : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hp : TauCeti.Probability.pathLaw P X = P := by
    rw [TauCeti.Probability.pathLaw_def]; exact Measure.map_id
  exact ⟨⟨by rw [Measure.deFinettiBarycenter_def, Measure.bind_apply MeasurableSet.univ
      TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable]; simp⟩,
    hX, (TauCeti.Probability.exchangeable_iff_exchangeableLaw_pathLaw
      (fun n ↦ (hX n).aemeasurable)).mpr (by rw [hp]; exact
        TauCeti.Probability.exchangeableLaw_deFinettiBarycenter),
    (TauCeti.Probability.eq_deFinettiMeasure_of_pathLaw_eq_bind_infinitePi hX (π := ρ)
      (by rw [hp]; exact Measure.deFinettiBarycenter_def _)).symm⟩

/-! ### 1. Point-mass and Bernoulli component measures on `unitInterval` -/

section ComponentMeasures

/-- Degenerate point-mass probability measure on `unitInterval` at `u : unitInterval`. -/
def diracUnitMeasure (u : unitInterval) : ProbabilityMeasure unitInterval :=
  ⟨Measure.dirac u, inferInstance⟩

/-- Definitional expansion of `diracUnitMeasure`. -/
theorem diracUnitMeasure_def (u : unitInterval) :
    (diracUnitMeasure u : Measure unitInterval) = Measure.dirac u := by rfl

/-- Bernoulli probability measure on `unitInterval` placing mass `1 - p` at `0` and `p` at `1`. -/
def bernoulliUnitMeasure (p : ℝ≥0) (hp : p ≤ 1) : ProbabilityMeasure unitInterval :=
  ⟨ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac (0 : unitInterval) +
      (p : ℝ≥0∞) • Measure.dirac (1 : unitInterval), ⟨by
    have hp0 : 0 ≤ (p : ℝ) := p.2
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hp1 hp0]; simp⟩⟩

/-- Definitional expansion of `bernoulliUnitMeasure`. -/
theorem bernoulliUnitMeasure_def (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliUnitMeasure p hp : Measure unitInterval) =
      ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac (0 : unitInterval) +
        (p : ℝ≥0∞) • Measure.dirac (1 : unitInterval) := by rfl

private theorem integral_bernoulliUnitMeasure (p : ℝ≥0) (hp : p ≤ 1) (f : unitInterval → ℝ) :
    ∫ x, f x ∂(bernoulliUnitMeasure p hp : Measure unitInterval) =
      (1 - (p : ℝ)) * f 0 + (p : ℝ) * f 1 := by
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp
  rw [bernoulliUnitMeasure_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp1]; simp

/-- The expectation `unitMean` of `bernoulliUnitMeasure p hp` equals `(p : ℝ)`. -/
theorem unitMean_bernoulliUnitMeasure (p : ℝ≥0) (hp : p ≤ 1) :
    unitMean (bernoulliUnitMeasure p hp) = (p : ℝ) := by
  rw [unitMean_def, integral_bernoulliUnitMeasure p hp _]; simp

/-- Bernoulli probability measure on `unitInterval` parameterized by `θ : unitInterval`. -/
def bernoulliUnitMeasureReal (θ : unitInterval) : ProbabilityMeasure unitInterval :=
  bernoulliUnitMeasure ⟨(θ : ℝ), θ.2.1⟩ θ.2.2

/-- Definitional expansion of `bernoulliUnitMeasureReal`. -/
theorem bernoulliUnitMeasureReal_def (θ : unitInterval) :
    bernoulliUnitMeasureReal θ = bernoulliUnitMeasure ⟨(θ : ℝ), θ.2.1⟩ θ.2.2 := by rfl

private theorem bernoulliUnitMeasureReal_toMeasure (θ : unitInterval) :
    (bernoulliUnitMeasureReal θ : Measure unitInterval) =
      ENNReal.ofReal (1 - (θ : ℝ)) • Measure.dirac (0 : unitInterval) +
        ENNReal.ofReal (θ : ℝ) • Measure.dirac (1 : unitInterval) := by
  refine (bernoulliUnitMeasure_def _ _).trans ?_; congr 2; exact ENNReal.ofReal_coe_nnreal.symm

/-- The expectation `unitMean` of `bernoulliUnitMeasureReal θ` equals `(θ : ℝ)`. -/
theorem unitMean_bernoulliUnitMeasureReal (θ : unitInterval) :
    unitMean (bernoulliUnitMeasureReal θ) = (θ : ℝ) := by
  rw [bernoulliUnitMeasureReal_def]; exact unitMean_bernoulliUnitMeasure _ _

/-- The parameterization `θ ↦ bernoulliUnitMeasureReal θ` is weakly continuous. -/
theorem continuous_bernoulliUnitMeasureReal : Continuous bernoulliUnitMeasureReal := by
  rw [continuous_iff_continuousAt]; intro θ₀
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have heq : (fun θ : unitInterval ↦
        ∫ x : unitInterval, f x ∂(bernoulliUnitMeasureReal θ : Measure unitInterval)) =
      fun θ : unitInterval ↦ (1 - (θ : ℝ)) * f 0 + (θ : ℝ) * f 1 :=
    funext fun θ ↦ integral_bernoulliUnitMeasure ⟨(θ : ℝ), θ.2.1⟩ θ.2.2 f
  rw [heq, congrFun heq θ₀]
  exact (by fun_prop :
    Continuous fun θ : unitInterval ↦ (1 - (θ : ℝ)) * f 0 + (θ : ℝ) * f 1).continuousAt

/-- Symmetric two-point mixing measure `(1/2) δ_{δ_0} + (1/2) δ_{δ_1}`. -/
def twoPointDegenerateMixture : ProbabilityMeasure (ProbabilityMeasure unitInterval) :=
  ⟨((2 : ℝ≥0∞)⁻¹) • Measure.dirac (diracUnitMeasure 0) +
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (diracUnitMeasure 1),
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- Definitional expansion of `twoPointDegenerateMixture`. -/
theorem twoPointDegenerateMixture_def :
    (twoPointDegenerateMixture : Measure (ProbabilityMeasure unitInterval)) =
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (diracUnitMeasure 0) +
        ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (diracUnitMeasure 1) := by rfl

/-- Symmetric two-component Bernoulli mixing measure
`(1/2) δ_{Bernoulli(1/4)} + (1/2) δ_{Bernoulli(3/4)}`. -/
def twoPointBernoulliMixture : ProbabilityMeasure (ProbabilityMeasure unitInterval) :=
  ⟨((2 : ℝ≥0∞)⁻¹) • Measure.dirac (bernoulliUnitMeasure ⟨1 / 4, by norm_num⟩
      (show (1 / 4 : ℝ) ≤ 1 by norm_num)) +
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (bernoulliUnitMeasure ⟨3 / 4, by norm_num⟩
      (show (3 / 4 : ℝ) ≤ 1 by norm_num)),
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- Definitional expansion of `twoPointBernoulliMixture`. -/
theorem twoPointBernoulliMixture_def :
    (twoPointBernoulliMixture : Measure (ProbabilityMeasure unitInterval)) =
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (bernoulliUnitMeasure ⟨1 / 4, by norm_num⟩
          (show (1 / 4 : ℝ) ≤ 1 by norm_num)) +
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (bernoulliUnitMeasure ⟨3 / 4, by norm_num⟩
          (show (3 / 4 : ℝ) ≤ 1 by norm_num)) := by rfl

end ComponentMeasures

/-! ### 2. Common marginal does not determine the concentration centre (Remark 3.7) -/

section RemarkCommonMarginal

/-- Symmetric Bernoulli(1/2) probability measure on `unitInterval`. -/
def rHalf : ProbabilityMeasure unitInterval :=
  bernoulliUnitMeasure ⟨1 / 2, by norm_num⟩ (show (1 / 2 : ℝ) ≤ 1 by norm_num)

private theorem rHalf_toMeasure_eq :
    (rHalf : Measure unitInterval) =
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (0 : unitInterval) +
        ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (1 : unitInterval) := by
  refine (bernoulliUnitMeasure_def _ _).trans ?_; congr 2
  · change ENNReal.ofReal (1 - (1 / 2 : ℝ)) = 2⁻¹
    rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹; norm_num

private theorem unitMean_rHalf : unitMean rHalf = 1 / 2 :=
  (unitMean_bernoulliUnitMeasure _ _).trans (by change (1 / 2 : ℝ) = 1 / 2; rfl)

private theorem pathLaw_constBernoulli :
    TauCeti.Probability.pathLaw (rHalf : Measure unitInterval) (fun _ θ ↦ θ) =
      Measure.deFinettiBarycenter
        (twoPointDegenerateMixture : Measure (ProbabilityMeasure unitInterval)) := by
  let c : unitInterval → (ℕ → unitInterval) := fun θ _ ↦ θ
  have hc : Measurable c := Measurable.of_eval fun _ ↦ measurable_id
  refine Measure.ext fun A hA ↦ ?_
  let F : ProbabilityMeasure unitInterval → ℝ≥0∞ :=
    fun q ↦ (Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval)) A
  have hF : Measurable F :=
    (Measure.measurable_coe hA).comp TauCeti.MeasureTheory.measurable_infinitePi_const
  rw [TauCeti.Probability.pathLaw_def, Measure.map_apply hc hA, rHalf_toMeasure_eq, add_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ (hc hA), Measure.dirac_apply' _ (hc hA),
    Measure.deFinettiBarycenter_def, twoPointDegenerateMixture_def,
    Measure.bind_apply hA TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' (f := F) (diracUnitMeasure 0) hF,
    lintegral_dirac' (f := F) (diracUnitMeasure 1) hF]
  simp only [F, diracUnitMeasure_def, Measure.infinitePi_dirac, Measure.dirac_apply' _ hA,
    smul_eq_mul, c]; rfl

/-- **Remark 3.7 (exchangeability of constant Bernoulli sequence).** -/
theorem remark_constBernoulli_exchangeable :
    TauCeti.Probability.Exchangeable (rHalf : Measure unitInterval) (fun _ θ ↦ θ) :=
  TauCeti.Probability.exchangeable_of_exchangeableLaw_pathLaw
    (fun _ ↦ measurable_id.aemeasurable)
    (by rw [pathLaw_constBernoulli]; exact TauCeti.Probability.exchangeableLaw_deFinettiBarycenter)

/-- **Remark 3.7 (common marginal distribution).** -/
theorem remark_constBernoulli_marginal (_m : ℕ) :
    (rHalf : Measure unitInterval).map (fun θ : unitInterval ↦ θ) =
      (rHalf : Measure unitInterval) := Measure.map_id

/-- **Remark 3.7 (empirical mean identity).** -/
theorem remark_constBernoulli_sampleMean {M : ℕ} (hM : 0 < M) (θ : unitInterval) :
    sampleMeanUnit (fun _ (θ' : unitInterval) ↦ θ') M θ = (θ : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  simp only [sampleMeanUnit_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hM_ne]

/-- **Remark 3.7 (non-concentration at the marginal mean `1 / 2`).** -/
theorem remark_constBernoulli_prob_dev_eq_one {M : ℕ} (hM : 0 < M) :
    (rHalf : Measure unitInterval).real
      {θ | |sampleMeanUnit (fun _ (θ' : unitInterval) ↦ θ') M θ - 1 / 2| ≥ 1 / 2} = 1 := by
  let S : Set unitInterval :=
    {θ | |sampleMeanUnit (fun _ (θ' : unitInterval) ↦ θ') M θ - 1 / 2| ≥ 1 / 2}
  have h0 : (0 : unitInterval) ∈ S := by
    rw [Set.mem_ofPred_eq, remark_constBernoulli_sampleMean hM]; norm_num
  have h1 : (1 : unitInterval) ∈ S := by
    rw [Set.mem_ofPred_eq, remark_constBernoulli_sampleMean hM]; norm_num
  have hmeas : (rHalf : Measure unitInterval) S = 1 := by
    rw [rHalf_toMeasure_eq, add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem h0,
      Measure.dirac_apply_of_mem h1]; simp [ENNReal.inv_two_add_inv_two]
  rw [measureReal_def, hmeas, ENNReal.toReal_one]

/-- **Remark 3.7 (de Finetti mixing measure of the constant sequence).** -/
theorem remark_constBernoulli_deFinettiMeasure :
    TauCeti.Probability.deFinettiMeasure (rHalf : Measure unitInterval) (fun _ θ ↦ θ) =
      twoPointDegenerateMixture :=
  (TauCeti.Probability.eq_deFinettiMeasure_of_pathLaw_eq_bind_infinitePi (fun _ ↦ measurable_id)
    (π := twoPointDegenerateMixture)
    (by rw [← Measure.deFinettiBarycenter_def]; exact pathLaw_constBernoulli)).symm

/-- **Remark 3.7 (component-mean set and support extrema for the constant sequence).** -/
theorem remark_constBernoulli_centres :
    deFinettiComponentMeanSet twoPointDegenerateMixture = {0, 1} ∧
      deFinettiSupportInfMean twoPointDegenerateMixture = 0 ∧
      deFinettiSupportSupMean twoPointDegenerateMixture = 1 := by
  have hsupp :
      Measure.support (twoPointDegenerateMixture : Measure (ProbabilityMeasure unitInterval)) =
        {diracUnitMeasure 0, diracUnitMeasure 1} := by
    rw [twoPointDegenerateMixture_def, Measure.support_add,
      Measure.support_smul_measure _ _ (by simp), Measure.support_smul_measure _ _ (by simp),
      support_dirac_probabilityMeasure, support_dirac_probabilityMeasure,
      Set.singleton_union, Set.pair_comm]
  have hM : deFinettiComponentMeanSet twoPointDegenerateMixture = {0, 1} := by
    rw [deFinettiComponentMeanSet_def, hsupp, Set.image_insert_eq, Set.image_singleton,
      show unitMean (diracUnitMeasure 0) = 0 from by
        rw [unitMean_def, diracUnitMeasure_def, integral_dirac]; simp,
      show unitMean (diracUnitMeasure 1) = 1 from by
        rw [unitMean_def, diracUnitMeasure_def, integral_dirac]; simp]
  exact ⟨hM,
    (by rw [deFinettiSupportInfMean_def, ← deFinettiComponentMeanSet_def, hM, csInf_pair]
        norm_num),
    (by rw [deFinettiSupportSupMean_def, ← deFinettiComponentMeanSet_def, hM, csSup_pair]
        norm_num)⟩

/-- **Remark 3.7 (i.i.d. Bernoulli(1/2) contrast).**
An i.i.d. `Bernoulli(1/2)` sequence has common marginal law `rHalf`, de Finetti mixing measure
`δ_{rHalf}`, `M_ρ = {1/2}`, and `μ̃₋ = μ̃₊ = 1/2`. -/
theorem remark_iidBernoulli_contrast :
    let P_iid : Measure (ℕ → unitInterval) :=
      Measure.infinitePi fun _ : ℕ ↦ (rHalf : Measure unitInterval)
    let X_iid : ℕ → (ℕ → unitInterval) → unitInterval := fun m x ↦ x m
    TauCeti.Probability.Exchangeable P_iid X_iid ∧
      (∀ m, ProbabilityTheory.IdentDistrib (X_iid m) (fun θ ↦ θ) P_iid
        (rHalf : Measure unitInterval)) ∧
      TauCeti.Probability.deFinettiMeasure P_iid X_iid = ⟨Measure.dirac rHalf, inferInstance⟩ ∧
      deFinettiComponentMeanSet (TauCeti.Probability.deFinettiMeasure P_iid X_iid) = {1 / 2} ∧
      deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P_iid X_iid) = 1 / 2 ∧
      deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P_iid X_iid) = 1 / 2 := by
  dsimp only
  let P_iid := Measure.infinitePi fun _ : ℕ ↦ (rHalf : Measure unitInterval)
  let X_iid : ℕ → (ℕ → unitInterval) → unitInterval := fun m x ↦ x m
  have hX : ∀ n, Measurable (X_iid n) := fun n ↦ measurable_pi_apply n
  have hind : ProbabilityTheory.iIndepFun X_iid P_iid := by
    simpa [P_iid, X_iid] using ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ (rHalf : Measure unitInterval))
      (X := fun _ (θ : unitInterval) ↦ θ) (fun _ ↦ measurable_id)
  have hmarg : ∀ n, P_iid.map (X_iid n) = (rHalf : Measure unitInterval) := fun n ↦
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ (rHalf : Measure unitInterval)) n).map_eq
  have hdef := deFinettiMeasure_eq_dirac_of_iid hX hind hmarg
  exact ⟨(TauCeti.Probability.MixedIIDWith.of_iIndepFun_map_eq hind
      (fun n ↦ (hX n).aemeasurable) hmarg).exchangeable,
    fun m ↦ ⟨(hX m).aemeasurable, measurable_id.aemeasurable, by rw [hmarg m, Measure.map_id']⟩,
    hdef,
    (by rw [deFinettiComponentMeanSet_def, hdef]; simp [support_dirac_probabilityMeasure,
      unitMean_rHalf]),
    (by rw [hdef, deFinettiSupportInfMean_dirac, unitMean_rHalf]),
    (by rw [hdef, deFinettiSupportSupMean_dirac, unitMean_rHalf])⟩

end RemarkCommonMarginal

/-! ### 3. Example: Exchangeable Bernoulli Mixture (Section 3.1) -/

section UniformBernoulliExample

private def unif0307Real : Measure ℝ :=
  ((5 / 2 : ℝ≥0∞)) • volume.restrict (Set.Icc (3 / 10 : ℝ) (7 / 10))

private theorem unif0307Real_univ : unif0307Real Set.univ = 1 := by
  rw [unif0307Real, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show (5 / 2 : ℝ≥0∞) = ENNReal.ofReal (5 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
    show (7 / 10 : ℝ) - 3 / 10 = 2 / 5 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

private instance : IsProbabilityMeasure unif0307Real := ⟨unif0307Real_univ⟩

/-- Uniform probability measure on `[0.3, 0.7]` embedded into `unitInterval`. -/
def unif0307Unit : ProbabilityMeasure unitInterval :=
  ⟨unif0307Real.map (Set.projIcc (0 : ℝ) 1 zero_le_one), ⟨by
    rw [Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ, Set.preimage_univ]
    exact unif0307Real_univ⟩⟩

/-- Definitional expansion of `unif0307Unit`. -/
theorem unif0307Unit_def :
    (unif0307Unit : Measure unitInterval) =
      (((5 / 2 : ℝ≥0∞)) • volume.restrict (Set.Icc (3 / 10 : ℝ) (7 / 10))).map
        (Set.projIcc (0 : ℝ) 1 zero_le_one) := by rfl

/-- The topological support of `unif0307Unit` is
`{θ : unitInterval | (θ : ℝ) ∈ Set.Icc (3 / 10) (7 / 10)}`. -/
theorem support_unif0307Unit :
    Measure.support (unif0307Unit : Measure unitInterval) =
      {θ : unitInterval | (θ : ℝ) ∈ Set.Icc (3 / 10 : ℝ) (7 / 10)} := by
  have hreal : Measure.support unif0307Real = Set.Icc (3 / 10 : ℝ) (7 / 10) := by
    rw [unif0307Real, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      Measure.support_smul_measure _ _ (by simp),
      Measure.support_restrict_of_isOpen volume isOpen_Ioo,
      closure_Ioo (by norm_num : (3 / 10 : ℝ) ≠ 7 / 10)]
  change Measure.support (unif0307Real.map (Set.projIcc (0 : ℝ) 1 zero_le_one)) = _
  rw [Measure.support_map_eq_closure_image unif0307Real (Measure.support_mem_ae (μ := unif0307Real))
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)), hreal,
    show Set.projIcc (0 : ℝ) 1 zero_le_one '' Set.Icc (3 / 10 : ℝ) (7 / 10) =
      {θ : unitInterval | (θ : ℝ) ∈ Set.Icc (3 / 10 : ℝ) (7 / 10)} from by
        ext θ; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
        refine ⟨?_, fun hθ ↦ ⟨(θ : ℝ), hθ, Set.projIcc_val zero_le_one θ⟩⟩
        rintro ⟨x, hx, rfl⟩
        simpa [Set.projIcc_of_mem zero_le_one
          (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)] using hx]
  exact (isClosed_Icc.preimage continuous_subtype_val).closure_eq

/-- Mixing measure `ρ = T_# Unif[0.3, 0.7]` for the Section 3.1 hierarchical Bernoulli model. -/
def bernoulliUniformMixture : ProbabilityMeasure (ProbabilityMeasure unitInterval) :=
  unif0307Unit.map bernoulliUnitMeasureReal

/-- Definitional expansion of `bernoulliUniformMixture`. -/
theorem bernoulliUniformMixture_def :
    bernoulliUniformMixture = unif0307Unit.map bernoulliUnitMeasureReal := by rfl

/-- **Section 3.1: support of the mixing measure.** -/
theorem support_bernoulliUniformMixture :
    Measure.support (bernoulliUniformMixture : Measure (ProbabilityMeasure unitInterval)) =
      bernoulliUnitMeasureReal '' {θ : unitInterval | (θ : ℝ) ∈ Set.Icc (3 / 10 : ℝ) (7 / 10)} := by
  rw [bernoulliUniformMixture_def, ProbabilityMeasure.toMeasure_map,
    Measure.support_map_eq_closure_image _ Measure.support_mem_ae
      continuous_bernoulliUnitMeasureReal, support_unif0307Unit]
  have hclosed : IsClosed {θ : unitInterval | (θ : ℝ) ∈ Set.Icc (3 / 10 : ℝ) (7 / 10)} :=
    isClosed_Icc.preimage continuous_subtype_val
  exact (hclosed.isCompact.image continuous_bernoulliUnitMeasureReal).isClosed.closure_eq

/-- **Section 3.1: component-mean set.** -/
theorem deFinettiComponentMeanSet_bernoulliUniformMixture :
    deFinettiComponentMeanSet bernoulliUniformMixture = Set.Icc (3 / 10 : ℝ) (7 / 10) := by
  rw [deFinettiComponentMeanSet_def, support_bernoulliUniformMixture, Set.image_image]
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, unitMean_bernoulliUnitMeasureReal,
    Set.mem_Icc]
  exact ⟨fun ⟨_, hθ, h⟩ ↦ h ▸ hθ, fun hx ↦ ⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, hx, rfl⟩⟩

/-- **Section 3.1: lower support mean `μ̃₋ = 0.3`.** -/
theorem deFinettiSupportInfMean_bernoulliUniformMixture :
    deFinettiSupportInfMean bernoulliUniformMixture = 3 / 10 := by
  rw [deFinettiSupportInfMean_def, ← deFinettiComponentMeanSet_def,
    deFinettiComponentMeanSet_bernoulliUniformMixture, csInf_Icc (by norm_num)]

/-- **Section 3.1: upper support mean `μ̃₊ = 0.7`.** -/
theorem deFinettiSupportSupMean_bernoulliUniformMixture :
    deFinettiSupportSupMean bernoulliUniformMixture = 7 / 10 := by
  rw [deFinettiSupportSupMean_def, ← deFinettiComponentMeanSet_def,
    deFinettiComponentMeanSet_bernoulliUniformMixture, csSup_Icc (by norm_num)]

/-- **Section 3.1: exchangeability of the uniform-Bernoulli process.** -/
theorem exchangeable_bernoulliUniformMixture :
    TauCeti.Probability.Exchangeable
      (Measure.deFinettiBarycenter
        (bernoulliUniformMixture : Measure (ProbabilityMeasure unitInterval)))
      (fun n (x : ℕ → unitInterval) ↦ x n) :=
  (deFinetti_coord_barycenter bernoulliUniformMixture).2.2.1

/-- **Section 3.1: identification of the de Finetti mixing measure.** -/
theorem deFinettiMeasure_bernoulliUniformMixture :
    TauCeti.Probability.deFinettiMeasure
      (Measure.deFinettiBarycenter
        (bernoulliUniformMixture : Measure (ProbabilityMeasure unitInterval)))
      (fun n (x : ℕ → unitInterval) ↦ x n) = bernoulliUniformMixture :=
  (deFinetti_coord_barycenter bernoulliUniformMixture).2.2.2

/-- **Section 3.1: failure of mutual independence.** -/
theorem not_iIndepFun_bernoulliUniformMixture :
    ¬ ProbabilityTheory.iIndepFun (fun n (x : ℕ → unitInterval) ↦ x n)
      (Measure.deFinettiBarycenter
        (bernoulliUniformMixture : Measure (ProbabilityMeasure unitInterval))) := by
  let P := Measure.deFinettiBarycenter
    (bernoulliUniformMixture : Measure (ProbabilityMeasure unitInterval))
  let X : ℕ → (ℕ → unitInterval) → unitInterval := fun n x ↦ x n
  intro hindep
  have hind_mul : P (X 0 ⁻¹' {(1 : unitInterval)} ∩ X 1 ⁻¹' {(1 : unitInterval)}) =
      P (X 0 ⁻¹' {(1 : unitInterval)}) * P (X 1 ⁻¹' {(1 : unitInterval)}) :=
    (hindep.indepFun (by norm_num : (0 : ℕ) ≠ 1)).measure_inter_preimage_eq_mul
      {(1 : unitInterval)} {(1 : unitInterval)} (measurableSet_singleton 1)
      (measurableSet_singleton 1)
  have hbern1 : ∀ θ : unitInterval, (bernoulliUnitMeasureReal θ : Measure unitInterval) {1} =
      ENNReal.ofReal (θ : ℝ) := fun θ ↦ by
    rw [bernoulliUnitMeasureReal_toMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 1),
      Measure.dirac_apply' _ (measurableSet_singleton 1)]; simp
  have hrect : ∀ (S : Fin 2 → Set unitInterval), (∀ m, MeasurableSet (S m)) →
      P {x : ℕ → unitInterval | ∀ m : Fin 2, x m.val ∈ S m} = ∫⁻ θ : unitInterval,
        ∏ m : Fin 2, (bernoulliUnitMeasureReal θ : Measure unitInterval) (S m)
          ∂(unif0307Unit : Measure unitInterval) := fun S hS ↦ by
    rw [deFinetti_cylinder_rect_eq (bernoulliUniformMixture : Measure _) S hS,
      bernoulliUniformMixture_def, ProbabilityMeasure.toMeasure_map]
    exact lintegral_map (Finset.measurable_prod Finset.univ fun m _ ↦
      (Measure.measurable_coe (hS m)).comp measurable_subtype_coe)
      continuous_bernoulliUnitMeasureReal.measurable
  have hint_pow : ∀ k : ℕ, Integrable (fun θ : unitInterval ↦ (θ : ℝ) ^ k)
      (unif0307Unit : Measure unitInterval) := fun k ↦
    Integrable.of_mem_Icc 0 1 ((continuous_subtype_val.pow k).measurable.aemeasurable)
      (Filter.Eventually.of_forall fun θ ↦ ⟨pow_nonneg θ.2.1 k, pow_le_one₀ θ.2.1 θ.2.2⟩)
  let μ : ℝ := ∫ θ : unitInterval, (θ : ℝ) ∂(unif0307Unit : Measure unitInterval)
  have hP01 : P (X 0 ⁻¹' {(1 : unitInterval)} ∩ X 1 ⁻¹' {(1 : unitInterval)}) =
      ENNReal.ofReal (∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(unif0307Unit : Measure unitInterval)) := by
    rw [show X 0 ⁻¹' {(1 : unitInterval)} ∩ X 1 ⁻¹' {1} =
        {x : ℕ → unitInterval | ∀ m : Fin 2, x m.val ∈ ({1} : Set unitInterval)} from by
          ext x; simp [X],
      hrect _ (fun _ ↦ measurableSet_singleton 1),
      show (fun θ : unitInterval ↦ ∏ _m : Fin 2,
          (bernoulliUnitMeasureReal θ : Measure unitInterval) {1}) =
        fun θ : unitInterval ↦ ENNReal.ofReal ((θ : ℝ) ^ 2) from
        funext fun θ ↦ by simp [hbern1 θ, sq, ENNReal.ofReal_mul θ.2.1],
      ofReal_integral_eq_lintegral_ofReal (hint_pow 2)
        (Filter.Eventually.of_forall fun (θ : unitInterval) ↦ sq_nonneg (θ : ℝ))]
  have hP_coord : ∀ k : ℕ, k < 2 → P (X k ⁻¹' {(1 : unitInterval)}) = ENNReal.ofReal μ :=
    fun k hk ↦ by
    have hset : X k ⁻¹' {(1 : unitInterval)} = {x : ℕ → unitInterval |
        ∀ m : Fin 2, x m.val ∈ if m.val = k then {(1 : unitInterval)} else Set.univ} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, X]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [Fin.forall_fin_two]
    have h1 := hint_pow 1; simp only [pow_one] at h1
    rw [hset, hrect _ (fun m ↦ by by_cases hm : m.val = k <;> simp [hm]),
      show (fun θ : unitInterval ↦ ∏ m : Fin 2, (bernoulliUnitMeasureReal θ : Measure
          unitInterval) (if m.val = k then {(1 : unitInterval)} else Set.univ)) =
        fun θ : unitInterval ↦ ENNReal.ofReal (θ : ℝ) from funext fun θ ↦ by
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [Fin.prod_univ_two, hbern1 θ],
      ofReal_integral_eq_lintegral_ofReal h1 (Filter.Eventually.of_forall fun θ ↦ θ.2.1)]
  have hμ_nn : 0 ≤ μ := integral_nonneg fun θ ↦ θ.2.1
  rw [hP01, hP_coord 0 (by norm_num), hP_coord 1 (by norm_num),
    ← ENNReal.ofReal_mul hμ_nn] at hind_mul
  have hvar0 : ∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(unif0307Unit : Measure unitInterval) = μ * μ := by
    have h1 := congrArg ENNReal.toReal hind_mul
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg hμ_nn hμ_nn)] at h1
  have h1 : Integrable (fun θ : unitInterval ↦ (θ : ℝ))
      (unif0307Unit : Measure unitInterval) := by simpa using hint_pow 1
  have hsub : Integrable (fun θ : unitInterval ↦ (θ : ℝ) ^ 2 - (2 * μ) * (θ : ℝ))
      (unif0307Unit : Measure unitInterval) := (hint_pow 2).sub (h1.const_mul (2 * μ))
  have hexp : (fun θ : unitInterval ↦ ((θ : ℝ) - μ) ^ 2) =
      fun θ : unitInterval ↦ ((θ : ℝ) ^ 2 - (2 * μ) * (θ : ℝ)) + μ ^ 2 := funext fun _ ↦ by ring
  have hvar_int :
      ∫ θ : unitInterval, ((θ : ℝ) - μ) ^ 2 ∂(unif0307Unit : Measure unitInterval) = 0 := by
    rw [hexp, integral_add hsub (integrable_const (μ ^ 2)),
      integral_sub (hint_pow 2) (h1.const_mul (2 * μ)), integral_const_mul, integral_const,
      probReal_univ, one_smul, hvar0]
    change μ * μ - 2 * μ * μ + μ ^ 2 = 0; ring
  have hU_zero : (unif0307Unit : Measure unitInterval) {θ : unitInterval | (θ : ℝ) ≠ μ} = 0 := by
    rw [← ae_iff]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hexp ▸ hsub.add (integrable_const (μ ^ 2)))).mp hvar_int] with θ hθ
    simpa [sub_eq_zero] using hθ
  have hpt : ∀ (a : ℝ), a ∈ Set.Icc (3 / 10 : ℝ) (7 / 10) → a = μ := fun a ha ↦ by
    let θ : unitInterval := ⟨a, by linarith [ha.1], by linarith [ha.2]⟩
    by_contra hne
    have hmem : θ ∈ Measure.support (unif0307Unit : Measure unitInterval) := by
      rw [support_unif0307Unit]; exact ha
    exact ((Measure.mem_support_iff_forall θ).mp hmem _
      ((isOpen_ne.preimage continuous_subtype_val).mem_nhds hne)).ne' hU_zero
  linarith [hpt (3 / 10) (by norm_num), hpt (7 / 10) (by norm_num)]

/-- Joint hierarchical law on `unitInterval × (ℕ → unitInterval)` for `Θ ~ Unif[0.3, 0.7]`
and `X₁, X₂, … | Θ ~ i.i.d. Bernoulli(Θ)`. -/
def hierarchicalBernoulliUniformLaw : ProbabilityMeasure (unitInterval × (ℕ → unitInterval)) :=
  ⟨(unif0307Unit : Measure unitInterval).bind fun θ ↦ (Measure.dirac θ).prod
      (Measure.infinitePi fun _ : ℕ ↦ (bernoulliUnitMeasureReal θ : Measure unitInterval)), ⟨by
    have hm := TauCeti.MeasureTheory.measurable_dirac_prod_infinitePi_const (ι' := ℕ)
      bernoulliUnitMeasureReal continuous_bernoulliUnitMeasureReal.measurable
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]; simp⟩⟩

/-- Definitional expansion of `hierarchicalBernoulliUniformLaw`. -/
theorem hierarchicalBernoulliUniformLaw_def :
    (hierarchicalBernoulliUniformLaw : Measure (unitInterval × (ℕ → unitInterval))) =
      (unif0307Unit : Measure unitInterval).bind fun θ ↦ (Measure.dirac θ).prod
        (Measure.infinitePi fun _ : ℕ ↦ (bernoulliUnitMeasureReal θ : Measure unitInterval)) := by
  rfl

/-- **Section 3.1: conditional strong law of large numbers.** -/
theorem ae_tendsto_sampleMeanUnit_hierarchicalBernoulliUniformLaw :
    ∀ᵐ p ∂(hierarchicalBernoulliUniformLaw : Measure (unitInterval × (ℕ → unitInterval))),
      Filter.Tendsto (fun M ↦ sampleMeanUnit (fun m (_, y) ↦ y m) M p) Filter.atTop
        (𝓝 (p.1 : ℝ)) := by
  let f : ℕ → unitInterval × (ℕ → unitInterval) → ℝ :=
    fun M p ↦ sampleMeanUnit (fun m (q : unitInterval × (ℕ → unitInterval)) ↦ q.2 m) M p
  let S : Set (unitInterval × (ℕ → unitInterval)) :=
    {p | Filter.Tendsto (fun M ↦ f M p) Filter.atTop (𝓝 (p.1 : ℝ))}
  have hS_meas : MeasurableSet S := measurableSet_tendsto_fun (fun M ↦ by
    dsimp only [f]; rw [sampleMeanUnit_def]
    exact (Finset.measurable_sum _ fun m _ ↦
      measurable_subtype_coe.comp ((measurable_pi_apply m).comp measurable_snd)).div_const (M : ℝ))
    (measurable_subtype_coe.comp measurable_fst)
  rw [ae_iff]
  change (hierarchicalBernoulliUniformLaw : Measure (unitInterval × (ℕ → unitInterval))) Sᶜ = 0
  have hm := TauCeti.MeasureTheory.measurable_dirac_prod_infinitePi_const (ι' := ℕ)
    bernoulliUnitMeasureReal continuous_bernoulliUnitMeasureReal.measurable
  rw [hierarchicalBernoulliUniformLaw_def, Measure.bind_apply hS_meas.compl hm.aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun θ ↦ ?_); dsimp only
  let κθ := Measure.infinitePi fun _ : ℕ ↦ (bernoulliUnitMeasureReal θ : Measure unitInterval)
  rw [show ((Measure.dirac θ).prod κθ) Sᶜ = κθ {y : ℕ → unitInterval | (θ, y) ∈ Sᶜ} from by
    rw [Measure.prod_apply hS_meas.compl,
      lintegral_dirac' θ (measurable_measure_prodMk_left hS_meas.compl)]; rfl]
  let Y : ℕ → (ℕ → unitInterval) → ℝ := fun m y ↦ (y m : ℝ)
  have hY : ∀ m, Measurable (Y m) := fun m ↦ measurable_subtype_coe.comp (measurable_pi_apply m)
  have hind : ProbabilityTheory.iIndepFun Y κθ := by
    simpa [κθ, Y] using ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ (bernoulliUnitMeasureReal θ : Measure unitInterval))
      (X := fun _ (u : unitInterval) ↦ (u : ℝ)) (fun _ ↦ measurable_subtype_coe)
  have heval : ∀ i : ℕ, κθ.map (fun y : ℕ → unitInterval ↦ y i) =
      (bernoulliUnitMeasureReal θ : Measure unitInterval) := fun i ↦
    (measurePreserving_eval_infinitePi
      (μ := fun _ : ℕ ↦ (bernoulliUnitMeasureReal θ : Measure unitInterval)) i).map_eq
  have hslln := ProbabilityTheory.strong_law_ae_real Y (Integrable.of_mem_Icc 0 1
    (hY 0).aemeasurable (Filter.Eventually.of_forall fun y ↦ (y 0).2))
    (fun _ _ hij ↦ hind.indepFun hij) (fun i ↦ ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by
      rw [show Y i = Subtype.val ∘ (fun y : ℕ → unitInterval ↦ y i) from rfl,
        show Y 0 = Subtype.val ∘ (fun y : ℕ → unitInterval ↦ y 0) from rfl,
        ← Measure.map_map measurable_subtype_coe (measurable_pi_apply i),
        ← Measure.map_map measurable_subtype_coe (measurable_pi_apply 0), heval i, heval 0]⟩)
  have hmean : ∫ y, Y 0 y ∂κθ = (θ : ℝ) := by
    change ∫ y, ((fun y : ℕ → unitInterval ↦ y 0) y : ℝ) ∂κθ = (θ : ℝ)
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
        measurable_subtype_coe.aestronglyMeasurable, heval 0, ← unitMean_def]
    exact unitMean_bernoulliUnitMeasureReal θ
  rw [hmean, ae_iff] at hslln
  rwa [show {y : ℕ → unitInterval | (θ, y) ∈ Sᶜ} = {y : ℕ → unitInterval | ¬ Filter.Tendsto
    (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y i y) / (n : ℝ)) Filter.atTop (𝓝 (θ : ℝ))} from by
    ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, f, sampleMeanUnit_apply, Y]]

end UniformBernoulliExample

/-! ### 4. Non-vacuity benchmark witness for Lemma 3.1 -/

section BenchmarkWitness

/-- **Intended-domain non-vacuity witness for Lemma 3.1.** -/
theorem exchangeable_hoeffding_bernoulliMixture_benchmark :
    let P := Measure.deFinettiBarycenter
      (twoPointBernoulliMixture : Measure (ProbabilityMeasure unitInterval))
    let X : ℕ → (ℕ → unitInterval) → unitInterval := fun n x ↦ x n
    ∃ (_ : IsProbabilityMeasure P), (∀ n, Measurable (X n)) ∧
      TauCeti.Probability.Exchangeable P X ∧
      deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) = 1 / 4 ∧
      deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) = 3 / 4 ∧
      P.real {ω | sampleMeanUnit X 4 ω -
          deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) ≥ 1 / 8} ≤
        Real.exp (-2 * 4 * (1 / 8 : ℝ) ^ 2) ∧
      P.real {ω | deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) -
          sampleMeanUnit X 4 ω ≥ 1 / 8} ≤
        Real.exp (-2 * 4 * (1 / 8 : ℝ) ^ 2) := by
  dsimp only
  let P := Measure.deFinettiBarycenter
    (twoPointBernoulliMixture : Measure (ProbabilityMeasure unitInterval))
  let X : ℕ → (ℕ → unitInterval) → unitInterval := fun n x ↦ x n
  obtain ⟨hP_prob, hX_meas, hexch, hdef⟩ := deFinetti_coord_barycenter twoPointBernoulliMixture
  let b1 := bernoulliUnitMeasure ⟨1 / 4, by norm_num⟩ (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  let b3 := bernoulliUnitMeasure ⟨3 / 4, by norm_num⟩ (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  have hsupp :
      Measure.support (twoPointBernoulliMixture : Measure (ProbabilityMeasure unitInterval)) =
        {b1, b3} := by
    rw [twoPointBernoulliMixture_def, Measure.support_add,
      Measure.support_smul_measure _ _ (by simp), Measure.support_smul_measure _ _ (by simp),
      support_dirac_probabilityMeasure, support_dirac_probabilityMeasure,
      Set.singleton_union, Set.pair_comm]
  have hm1 : unitMean b1 = 1 / 4 := unitMean_bernoulliUnitMeasure _ _
  have hm3 : unitMean b3 = 3 / 4 := unitMean_bernoulliUnitMeasure _ _
  have hinf_eq : deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) = 1 / 4 := by
    rw [hdef, deFinettiSupportInfMean_def, hsupp, Set.image_insert_eq, Set.image_singleton,
      hm1, hm3]
    exact (csInf_pair (a := (1 / 4 : ℝ)) (b := 3 / 4)).trans (min_eq_left (by norm_num))
  have hsup_eq : deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) = 3 / 4 := by
    rw [hdef, deFinettiSupportSupMean_def, hsupp, Set.image_insert_eq, Set.image_singleton,
      hm1, hm3]
    exact (csSup_pair (a := (1 / 4 : ℝ)) (b := 3 / 4)).trans (max_eq_right (by norm_num))
  refine ⟨hP_prob, hX_meas, hexch, hinf_eq, hsup_eq, ?_, ?_⟩
  · simpa using exchangeable_hoeffding_upper hX_meas hexch (M := 4) (by norm_num)
      (t := 1 / 8) (by norm_num)
  · simpa using exchangeable_hoeffding_lower hX_meas hexch (M := 4) (by norm_num)
      (t := 1 / 8) (by norm_num)

end BenchmarkWitness

end Papers.arxiv_2603_10190
