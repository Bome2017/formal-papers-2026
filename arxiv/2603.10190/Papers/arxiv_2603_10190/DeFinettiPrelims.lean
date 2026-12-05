module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Michele Caprio,
   "Hoeffding-Type Concentration Bounds for Exchangeable Random Variables", arXiv:2603.10190
   (v3), https://arxiv.org/abs/2603.10190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.UnitInterval
public import TauCeti.Probability.DeFinetti

import PaperLib.Probability.Exchangeability.FiniteExtendability
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# De Finetti Preliminaries and Hoeffding Bounds for Exchangeable Variables

Formalization in Lean 4 with standard Lean axioms of the foundational probability results from
Section 2 and the Section 3 exchangeability remark of Nina Maria Gottschling and Michele Caprio,
*Hoeffding-Type Concentration Bounds for Exchangeable Random Variables* (`arXiv:2603.10190v3`),
together with separation of finite and infinite exchangeability:

1. **Hoeffding's inequality for bounded i.i.d. random variables**
   (`Papers.arxiv_2603_10190.hoeffding_iid`, `Papers.arxiv_2603_10190.hoeffding_iid_upper`,
   `Papers.arxiv_2603_10190.hoeffding_iid_lower`,
   `Papers.arxiv_2603_10190.hoeffding_iid_nat`):
   for `M > 0` independent, identically distributed real random variables taking values almost
   surely in `[0, 1]`, both the upper tail `μ̄_M - μ ≥ t` and the lower tail `μ - μ̄_M ≥ t` (for
   `t ≥ 0`) have probability at most `Real.exp (-2 * M * t ^ 2)`.
2. **Cylinder permutation invariance and process exchangeability**
   (`Papers.arxiv_2603_10190.CylinderPermInvariant`,
   `Papers.arxiv_2603_10190.ExchangeableUnitInterval`,
   `Papers.arxiv_2603_10190.exchangeableLaw_iff_cylinderPermInvariant`,
   `Papers.arxiv_2603_10190.exchangeable_iff_cylinderPermInvariant_pathLaw`,
   `Papers.arxiv_2603_10190.exchangeable_iff_exchangeableUnitInterval`):
   equivalence between invariance of finite measurable cylinders under finite permutations and
   `TauCeti.Probability.ExchangeableLaw` (respectively `TauCeti.Probability.Exchangeable` on a
   finite measure space).
3. **de Finetti's representation theorem and the Dirac i.i.d. specialization**
   (`Papers.arxiv_2603_10190.deFinetti_marginal_eq_lintegral`,
   `Papers.arxiv_2603_10190.deFinetti_cylinder_iff`,
   `Papers.arxiv_2603_10190.deFinetti_cylinder_real_iff`,
   `Papers.arxiv_2603_10190.deFinetti_cylinder_rect_eq`,
   `Papers.arxiv_2603_10190.deFinetti_dirac_cylinder`,
   `Papers.arxiv_2603_10190.deFinetti_dirac_cylinder_real`,
   `Papers.arxiv_2603_10190.deFinettiMeasure_eq_dirac_of_iid`):
   equivalence between `ExchangeableLaw` on a standard Borel space and unique representation by a
   probability mixing law `ρ` on `ProbabilityMeasure α` on all measurable sets in `ℕ → α` and all
   `M`-dimensional marginals (in both `ℝ≥0∞` and real-valued forms), together with cylinder
   rectangle evaluation, recovery of the product measure from a Dirac mixing law, and
   identification of `TauCeti.Probability.deFinettiMeasure` in the i.i.d. case.
4. **Support of the mixing measure and infinite vs. finite exchangeability**
   (`Papers.arxiv_2603_10190.mem_support_iff_forall_isOpen`,
   `Papers.arxiv_2603_10190.exchangeable_imp_exchangeableAt`,
   `Papers.arxiv_2603_10190.exists_exchangeableAt_not_exchangeable`):
   characterization of `Measure.support` on `ProbabilityMeasure unitInterval` in the weak
   topology, the implication from infinite exchangeability to `M`-exchangeability, and the
   single-ball urn counterexample showing 2-exchangeability does not imply infinite
   exchangeability.

## Main declarations

* `Papers.arxiv_2603_10190.hoeffding_iid`, `Papers.arxiv_2603_10190.hoeffding_iid_upper`,
  `Papers.arxiv_2603_10190.hoeffding_iid_lower`,
  `Papers.arxiv_2603_10190.hoeffding_iid_nat`
* `Papers.arxiv_2603_10190.CylinderPermInvariant`,
  `Papers.arxiv_2603_10190.cylinderPermInvariant_def`
* `Papers.arxiv_2603_10190.ExchangeableUnitInterval`,
  `Papers.arxiv_2603_10190.exchangeableUnitInterval_def`
* `Papers.arxiv_2603_10190.exchangeableLaw_iff_cylinderPermInvariant`,
  `Papers.arxiv_2603_10190.exchangeable_iff_cylinderPermInvariant_pathLaw`,
  `Papers.arxiv_2603_10190.exchangeable_iff_exchangeableUnitInterval`
* `Papers.arxiv_2603_10190.deFinetti_marginal_eq_lintegral`,
  `Papers.arxiv_2603_10190.deFinetti_cylinder_iff`,
  `Papers.arxiv_2603_10190.deFinetti_cylinder_real_iff`,
  `Papers.arxiv_2603_10190.deFinetti_cylinder_rect_eq`
* `Papers.arxiv_2603_10190.deFinetti_dirac_cylinder`,
  `Papers.arxiv_2603_10190.deFinetti_dirac_cylinder_real`,
  `Papers.arxiv_2603_10190.deFinettiMeasure_eq_dirac_of_iid`
* `Papers.arxiv_2603_10190.mem_support_iff_forall_isOpen`,
  `Papers.arxiv_2603_10190.exchangeable_imp_exchangeableAt`,
  `Papers.arxiv_2603_10190.exists_exchangeableAt_not_exchangeable`

## Source correspondence

* Theorem 2.1 (`\label{thm:hoeff}`, `arxiv_draft-2.tex`, lines 429–445):
  `Papers.arxiv_2603_10190.hoeffding_iid`, `Papers.arxiv_2603_10190.hoeffding_iid_upper`,
  `Papers.arxiv_2603_10190.hoeffding_iid_lower`,
  `Papers.arxiv_2603_10190.hoeffding_iid_nat`
  (established for all `0 ≤ t`, generalizing the source assumption `0 < t`).
* Definition 2.2 (`\label{def:exch-def}`, `arxiv_draft-2.tex`, lines 452–463):
  `Papers.arxiv_2603_10190.CylinderPermInvariant`,
  `Papers.arxiv_2603_10190.ExchangeableUnitInterval`,
  `Papers.arxiv_2603_10190.exchangeableLaw_iff_cylinderPermInvariant`,
  `Papers.arxiv_2603_10190.exchangeable_iff_cylinderPermInvariant_pathLaw`,
  `Papers.arxiv_2603_10190.exchangeable_iff_exchangeableUnitInterval`.
* Theorem 2.3 and equation `\eqref{eq:independet}` (`\label{thm:definetti}`,
  `arxiv_draft-2.tex`, lines 475–503):
  `Papers.arxiv_2603_10190.deFinetti_marginal_eq_lintegral`,
  `Papers.arxiv_2603_10190.deFinetti_cylinder_iff`,
  `Papers.arxiv_2603_10190.deFinetti_cylinder_real_iff`,
  `Papers.arxiv_2603_10190.deFinetti_cylinder_rect_eq`,
  `Papers.arxiv_2603_10190.deFinetti_dirac_cylinder`,
  `Papers.arxiv_2603_10190.deFinetti_dirac_cylinder_real`,
  `Papers.arxiv_2603_10190.deFinettiMeasure_eq_dirac_of_iid`.
* Definition 2.4 (`\label{def:support-mixing}`, `arxiv_draft-2.tex`, lines 508–521):
  `Papers.arxiv_2603_10190.mem_support_iff_forall_isOpen`.
* Section 3 remark on infinite vs. finite exchangeability (`arxiv_draft-2.tex`, line 531):
  `Papers.arxiv_2603_10190.exchangeable_imp_exchangeableAt`,
  `Papers.arxiv_2603_10190.exists_exchangeableAt_not_exchangeable`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10190

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Hoeffding's inequality for bounded i.i.d. random variables -/

section HoeffdingIID

/-- **Hoeffding's inequality for finitely indexed bounded i.i.d. random variables.**
For `M > 0` independent, identically distributed real random variables `X : Fin M → Ω → ℝ` on a
probability space `(Ω, P)` taking values almost surely in `[0, 1]`, both the upper tail probability
that the sample mean exceeds the common expectation by at least `t ≥ 0` and the lower tail
probability that the common expectation exceeds the sample mean by at least `t ≥ 0` are at most
`Real.exp (-2 * M * t ^ 2)`. -/
theorem hoeffding_iid {M : ℕ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin M → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ m : Fin M, ProbabilityTheory.IdentDistrib (X m) (X ⟨0, hM⟩) P P)
    (hX_mem : ∀ m : Fin M, ∀ᵐ ω ∂P, X m ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ m : Fin M, X m ω) / (M : ℝ) - (∫ ω', X ⟨0, hM⟩ ω' ∂P) ≥ t} ≤
        Real.exp (-2 * (M : ℝ) * t ^ 2) ∧
      P.real {ω | (∫ ω', X ⟨0, hM⟩ ω' ∂P) - (∑ m : Fin M, X m ω) / (M : ℝ) ≥ t} ≤
        Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let μ : ℝ := ∫ ω', X ⟨0, hM⟩ ω' ∂P
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hsub : ∀ m : Fin M, HasSubgaussianMGF (fun ω ↦ X m ω - μ) c P := fun m ↦ by
    have hm := hasSubgaussianMGF_of_mem_Icc (hident m).aemeasurable_fst (hX_mem m)
    simpa only [μ, (hident m).integral_eq] using hm
  have hindep_cen : iIndepFun (fun m ω ↦ X m ω - μ) P :=
    hindep.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const μ
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep_cen (s := Finset.univ)
    (fun m _ ↦ hsub m)
  have hε : 0 ≤ (M : ℝ) * t := mul_nonneg (Nat.cast_nonneg M) ht
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hc : (c : ℝ) = (1 : ℝ) / 4 := by
    simp only [c, sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  have hsum_c : (↑(∑ _ : Fin M, c) : ℝ) = (M : ℝ) * (c : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp_eq :
      Real.exp (-((M : ℝ) * t) ^ 2 / (2 * (↑(∑ _ : Fin M, c) : ℝ))) =
        Real.exp (-2 * (M : ℝ) * t ^ 2) := by
    rw [hsum_c, hc]
    congr 1
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have htail := hsum.measure_ge_le hε
    have hset :
        {ω | (∑ m : Fin M, X m ω) / (M : ℝ) - μ ≥ t} =
          {ω | (M : ℝ) * t ≤ ∑ m : Fin M, (X m ω - μ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ge_iff_le, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [le_sub_iff_add_le, le_div_iff₀ hM_pos]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact htail.trans_eq hexp_eq
  · have htail := hsum.neg.measure_ge_le hε
    have hset :
        {ω | μ - (∑ m : Fin M, X m ω) / (M : ℝ) ≥ t} =
          {ω | (M : ℝ) * t ≤ -(∑ m : Fin M, (X m ω - μ))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ge_iff_le, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hM_pos]
      constructor <;> intro h <;> linarith
    rw [hset]
    simpa only [Pi.neg_apply] using htail.trans_eq hexp_eq

/-- **Upper-tail Hoeffding inequality for finitely indexed bounded i.i.d. random variables.** -/
theorem hoeffding_iid_upper {M : ℕ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin M → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ m : Fin M, ProbabilityTheory.IdentDistrib (X m) (X ⟨0, hM⟩) P P)
    (hX_mem : ∀ m : Fin M, ∀ᵐ ω ∂P, X m ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ m : Fin M, X m ω) / (M : ℝ) - (∫ ω', X ⟨0, hM⟩ ω' ∂P) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  (hoeffding_iid hM hindep hident hX_mem ht).1

/-- **Lower-tail Hoeffding inequality for finitely indexed bounded i.i.d. random variables.** -/
theorem hoeffding_iid_lower {M : ℕ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin M → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ m : Fin M, ProbabilityTheory.IdentDistrib (X m) (X ⟨0, hM⟩) P P)
    (hX_mem : ∀ m : Fin M, ∀ᵐ ω ∂P, X m ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∫ ω', X ⟨0, hM⟩ ω' ∂P) - (∑ m : Fin M, X m ω) / (M : ℝ) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  (hoeffding_iid hM hindep hident hX_mem ht).2

/-- **Hoeffding's inequality for `ℕ`-indexed bounded i.i.d. random variables.**
For `M > 0` and an independent process `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` whose first
`M` coordinates are identically distributed with `X 0` and take values almost surely in `[0, 1]`,
both the upper and lower tail probabilities of the first `M` terms deviating from
`∫ ω', X 0 ω' ∂P` by at least `t ≥ 0` are at most `Real.exp (-2 * M * t ^ 2)`. -/
theorem hoeffding_iid_nat {M : ℕ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ m < M, ProbabilityTheory.IdentDistrib (X m) (X 0) P P)
    (hX_mem : ∀ m < M, ∀ᵐ ω ∂P, X m ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ m ∈ Finset.range M, X m ω) / (M : ℝ) - (∫ ω', X 0 ω' ∂P) ≥ t} ≤
        Real.exp (-2 * (M : ℝ) * t ^ 2) ∧
      P.real {ω | (∫ ω', X 0 ω' ∂P) - (∑ m ∈ Finset.range M, X m ω) / (M : ℝ) ≥ t} ≤
        Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  have h := hoeffding_iid hM (hindep.precomp Fin.val_injective)
    (fun m ↦ hident m.val m.isLt) (fun m ↦ hX_mem m.val m.isLt) ht
  have hset1 :
      {ω | (∑ m ∈ Finset.range M, X m ω) / (M : ℝ) - (∫ ω', X 0 ω' ∂P) ≥ t} =
        {ω | (∑ m : Fin M, X m.val ω) / (M : ℝ) -
          (∫ ω', X (⟨0, hM⟩ : Fin M).val ω' ∂P) ≥ t} := by
    congr 1
    ext ω
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ X m ω) M]
  have hset2 :
      {ω | (∫ ω', X 0 ω' ∂P) - (∑ m ∈ Finset.range M, X m ω) / (M : ℝ) ≥ t} =
        {ω | (∫ ω', X (⟨0, hM⟩ : Fin M).val ω' ∂P) -
          (∑ m : Fin M, X m.val ω) / (M : ℝ) ≥ t} := by
    congr 1
    ext ω
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ X m ω) M]
  rw [hset1, hset2]
  exact h

end HoeffdingIID

/-! ### 2. Cylinder permutation invariance and exchangeability -/

section CylinderPermutationInvariance

/-- A path-space measure `p` on `ℕ → α` is cylinder permutation-invariant if for every `M : ℕ`,
every permutation `σ` of `Fin M`, and every measurable rectangle `m ↦ S m`, permuting the
cylinder factors preserves the `p`-measure of the finite cylinder
`{x | ∀ m : Fin M, x m.val ∈ S m}`. -/
def CylinderPermInvariant {α : Type*} [MeasurableSpace α] (p : Measure (ℕ → α)) : Prop :=
  ∀ (M : ℕ) (σ : Equiv.Perm (Fin M)) (S : Fin M → Set α),
    (∀ m, MeasurableSet (S m)) →
      p {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S m} =
        p {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S (σ m)}

/-- Definitional unfolding of `CylinderPermInvariant`. -/
theorem cylinderPermInvariant_def {α : Type*} [MeasurableSpace α] (p : Measure (ℕ → α)) :
    CylinderPermInvariant p ↔
      ∀ (M : ℕ) (σ : Equiv.Perm (Fin M)) (S : Fin M → Set α),
        (∀ m, MeasurableSet (S m)) →
          p {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S m} =
            p {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S (σ m)} :=
  Iff.rfl

/-- A `unitInterval`-valued process `X : ℕ → Ω → unitInterval` under `P` is exchangeable on
cylinders when its path law `TauCeti.Probability.pathLaw P X` satisfies `CylinderPermInvariant`. -/
def ExchangeableUnitInterval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → unitInterval) : Prop :=
  CylinderPermInvariant (TauCeti.Probability.pathLaw P X)

/-- Definitional unfolding of `ExchangeableUnitInterval`. -/
theorem exchangeableUnitInterval_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → unitInterval) :
    ExchangeableUnitInterval P X ↔ CylinderPermInvariant (TauCeti.Probability.pathLaw P X) :=
  Iff.rfl

private theorem cylinder_set_eq_preimage_prefixProj {α : Type*} (M : ℕ) (S : Fin M → Set α) :
    {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S m} =
      (TauCeti.Probability.prefixProj α M) ⁻¹' (Set.univ.pi S) := by
  ext x
  simp [TauCeti.Probability.prefixProj_apply]

private theorem cylinder_perm_set_eq_preimage {α : Type*} (M : ℕ) (σ : Equiv.Perm (Fin M))
    (S : Fin M → Set α) :
    {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S (σ m)} =
      (fun x : ℕ → α ↦ fun m : Fin M ↦ x (σ.symm m).val) ⁻¹' (Set.univ.pi S) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
  refine ⟨fun hx m ↦ ?_, fun hx m ↦ ?_⟩
  · simpa using hx (σ.symm m)
  · simpa using hx (σ m)

/-- A finite measure on path space `ℕ → α` is an exchangeable path law if and only if it is
cylinder permutation-invariant (`CylinderPermInvariant`). -/
theorem exchangeableLaw_iff_cylinderPermInvariant {α : Type*} [MeasurableSpace α]
    {p : Measure (ℕ → α)} [IsFiniteMeasure p] :
    TauCeti.Probability.ExchangeableLaw p ↔ CylinderPermInvariant p := by
  constructor
  · intro hp
    rw [cylinderPermInvariant_def]
    intro M σ S hS
    rw [cylinder_set_eq_preimage_prefixProj, cylinder_perm_set_eq_preimage]
    have hrect : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
    have hm1 : Measurable (TauCeti.Probability.prefixProj α M) :=
      TauCeti.Probability.measurable_prefixProj M
    have hm2 : Measurable (fun x : ℕ → α ↦ fun m : Fin M ↦ x (σ.symm m).val) :=
      Measurable.of_eval fun m ↦ measurable_pi_apply _
    rw [← Measure.map_apply hm1 hrect, ← Measure.map_apply hm2 hrect,
      hp.map_prefixProj_perm M σ.symm]
  · intro hcyl
    rw [TauCeti.Probability.exchangeableLaw_iff]
    intro π
    have hfin_map : IsFiniteMeasure (p.map (TauCeti.Probability.permReindex (α := α) π)) :=
      Measure.isFiniteMeasure_map _ _
    refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
    have hfin_n : IsFiniteMeasure (p.map (TauCeti.Probability.prefixProj α n)) :=
      Measure.isFiniteMeasure_map _ _
    refine ext_of_generate_finite
      (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦ {s : Set α | MeasurableSet s})
      generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨B, hB, rfl⟩
      have hBmeas : ∀ i : Fin n, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
      let M : ℕ := max n (Finset.univ.sup (fun i : Fin n ↦ π i.val) + 1)
      let j : Fin n → Fin M := Fin.castLE (le_max_left _ _)
      have hk_bound : ∀ i : Fin n, π i.val < M := fun i ↦ by
        have hsup : π i.val ≤ Finset.univ.sup (fun i : Fin n ↦ π i.val) :=
          Finset.le_sup (f := fun i : Fin n ↦ π i.val) (Finset.mem_univ i)
        have hle : Finset.univ.sup (fun i : Fin n ↦ π i.val) + 1 ≤ M := le_max_right _ _
        omega
      let k : Fin n → Fin M := fun i ↦ ⟨π i.val, hk_bound i⟩
      have hj : Function.Injective j := Fin.castLE_injective _
      have hk : Function.Injective k := fun a b hab ↦
        Fin.ext (π.injective (congrArg Fin.val hab))
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair j k hj hk
      let S : Fin M → Set α := fun m ↦ if hm : m.val < n then B ⟨m.val, hm⟩ else Set.univ
      have hS : ∀ m : Fin M, MeasurableSet (S m) := fun m ↦ by
        by_cases hm : m.val < n
        · simp [S, hm, hBmeas]
        · simp [S, hm]
      have hset1 :
          {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S m} =
            {x : ℕ → α | ∀ i : Fin n, x i.val ∈ B i} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun hx i ↦ ?_, fun hx m ↦ ?_⟩
        · have hi := hx (j i)
          simpa [S, j, i.isLt] using hi
        · by_cases hm : m.val < n
          · simpa [S, hm] using hx ⟨m.val, hm⟩
          · simp [S, hm]
      have hset2 :
          {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S (σ.symm m)} =
            {x : ℕ → α | ∀ i : Fin n, x (π i.val) ∈ B i} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun hx i ↦ ?_, fun hx m ↦ ?_⟩
        · have hi := hx (k i)
          have hinv : σ.symm (k i) = j i := (σ.symm_apply_eq).2 (hσ i).symm
          simpa [S, k, j, hinv, i.isLt] using hi
        · by_cases hm : (σ.symm m).val < n
          · let i : Fin n := ⟨(σ.symm m).val, hm⟩
            have hji : j i = σ.symm m := Fin.ext rfl
            have hmi : m = k i := by
              have h1 := congrArg σ hji
              simpa [hσ i] using h1.symm
            have hmval : m.val = π i.val := congrArg Fin.val hmi
            have hxi := hx i
            rw [← hmval] at hxi
            dsimp only [S]
            rw [dite_eq_left hm]
            exact hxi
          · dsimp only [S]
            rw [dite_eq_right hm]
            exact Set.mem_univ _
      have hcyl_eq := (cylinderPermInvariant_def p).mp hcyl M σ.symm S hS
      rw [hset1, hset2] at hcyl_eq
      have hrect : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hBmeas
      have hm_perm : Measurable (TauCeti.Probability.permReindex (α := α) π) :=
        TauCeti.Probability.measurable_reindex π
      have hm_proj : Measurable (TauCeti.Probability.prefixProj α n) :=
        TauCeti.Probability.measurable_prefixProj n
      rw [Measure.map_apply hm_proj hrect, Measure.map_apply hm_proj hrect,
        Measure.map_apply hm_perm (hm_proj hrect)]
      have hpre1 :
          TauCeti.Probability.prefixProj α n ⁻¹' Set.univ.pi B =
            {x : ℕ → α | ∀ i : Fin n, x i.val ∈ B i} :=
        (cylinder_set_eq_preimage_prefixProj n B).symm
      have hpre2 :
          TauCeti.Probability.permReindex (α := α) π ⁻¹'
              (TauCeti.Probability.prefixProj α n ⁻¹' Set.univ.pi B) =
            {x : ℕ → α | ∀ i : Fin n, x (π i.val) ∈ B i} := by
        ext x
        simp [TauCeti.Probability.permReindex_apply, TauCeti.Probability.prefixProj_apply]
      rw [hpre2, hpre1, hcyl_eq]
    · have hm_perm : Measurable (TauCeti.Probability.permReindex (α := α) π) :=
        TauCeti.Probability.measurable_reindex π
      have hm_proj : Measurable (TauCeti.Probability.prefixProj α n) :=
        TauCeti.Probability.measurable_prefixProj n
      rw [Measure.map_apply hm_proj MeasurableSet.univ,
        Measure.map_apply hm_proj MeasurableSet.univ, Set.preimage_univ,
        Measure.map_apply hm_perm MeasurableSet.univ, Set.preimage_univ]

/-- On a finite measure space `(Ω, P)`, a process `X : ℕ → Ω → α` with almost-everywhere
measurable coordinates is exchangeable if and only if its path law is cylinder
permutation-invariant. -/
theorem exchangeable_iff_cylinderPermInvariant_pathLaw {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P) :
    TauCeti.Probability.Exchangeable P X ↔
      CylinderPermInvariant (TauCeti.Probability.pathLaw P X) := by
  have : IsFiniteMeasure (TauCeti.Probability.pathLaw P X) := by
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  exact (TauCeti.Probability.exchangeable_iff_exchangeableLaw_pathLaw hX).trans
    exchangeableLaw_iff_cylinderPermInvariant

/-- On a finite measure space `(Ω, P)`, a `unitInterval`-valued process `X : ℕ → Ω → unitInterval`
with almost-everywhere measurable coordinates is exchangeable in the sense of
`TauCeti.Probability.Exchangeable` if and only if it satisfies `ExchangeableUnitInterval P X`. -/
theorem exchangeable_iff_exchangeableUnitInterval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → unitInterval}
    (hX : ∀ i, AEMeasurable (X i) P) :
    TauCeti.Probability.Exchangeable P X ↔ ExchangeableUnitInterval P X :=
  (exchangeable_iff_cylinderPermInvariant_pathLaw hX).trans
    (exchangeableUnitInterval_def P X).symm

end CylinderPermutationInvariance

/-! ### 3. de Finetti's representation theorem and the i.i.d. Dirac specialization -/

section DeFinettiCylinder

private theorem measurable_prod_measure_eval {α : Type*} [MeasurableSpace α]
    {M : ℕ} (S : Fin M → Set α) (hS : ∀ m, MeasurableSet (S m)) :
    Measurable fun q : ProbabilityMeasure α ↦ ∏ m : Fin M, (q : Measure α) (S m) :=
  Finset.measurable_prod Finset.univ fun m _ ↦
    (Measure.measurable_coe (hS m)).comp measurable_subtype_coe

private theorem toReal_lintegral_infinitePi_apply {α : Type*} [MeasurableSpace α]
    (ρ : ProbabilityMeasure (ProbabilityMeasure α))
    {A : Set (ℕ → α)} (hA : MeasurableSet A) :
    (∫⁻ q : ProbabilityMeasure α,
        (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)) A
          ∂(ρ : Measure (ProbabilityMeasure α))).toReal =
      ∫ q : ProbabilityMeasure α,
        (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)).real A
          ∂(ρ : Measure (ProbabilityMeasure α)) := by
  have hmeas : Measurable fun q : ProbabilityMeasure α ↦
      (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)) A :=
    (Measure.measurable_coe hA).comp TauCeti.MeasureTheory.measurable_infinitePi_const
  have hfin : ∀ᵐ q : ProbabilityMeasure α ∂(ρ : Measure (ProbabilityMeasure α)),
      (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)) A < ⊤ :=
    Filter.Eventually.of_forall fun q ↦ measure_lt_top _ A
  rw [← integral_toReal hmeas.aemeasurable hfin]
  rfl

private theorem lintegral_infinitePi_apply_ne_top {α : Type*} [MeasurableSpace α]
    (ρ : ProbabilityMeasure (ProbabilityMeasure α)) (A : Set (ℕ → α)) :
    (∫⁻ q : ProbabilityMeasure α,
        (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)) A
          ∂(ρ : Measure (ProbabilityMeasure α))) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc
    (∫⁻ q : ProbabilityMeasure α,
        (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)) A
          ∂(ρ : Measure (ProbabilityMeasure α)))
        ≤ ∫⁻ _ : ProbabilityMeasure α, (1 : ℝ≥0∞)
            ∂(ρ : Measure (ProbabilityMeasure α)) :=
          lintegral_mono fun _ ↦ prob_le_one
    _ = 1 := by simp

private theorem toReal_lintegral_pi_apply {α : Type*} [MeasurableSpace α]
    (ρ : ProbabilityMeasure (ProbabilityMeasure α))
    {M : ℕ} {A : Set (Fin M → α)} (hA : MeasurableSet A) :
    (∫⁻ q : ProbabilityMeasure α,
        (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A
          ∂(ρ : Measure (ProbabilityMeasure α))).toReal =
      ∫ q : ProbabilityMeasure α,
        (Measure.pi fun _ : Fin M ↦ (q : Measure α)).real A
          ∂(ρ : Measure (ProbabilityMeasure α)) := by
  have hmeas : Measurable fun q : ProbabilityMeasure α ↦
      (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A := by
    have heq :
        (fun q : ProbabilityMeasure α ↦ (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A) =
          fun q : ProbabilityMeasure α ↦
            (ProbabilityMeasure.pi fun _ : Fin M ↦ q).toMeasure A := by
      funext q
      rw [ProbabilityMeasure.toMeasure_pi]
    rw [heq]
    exact (Measure.measurable_coe hA).comp
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id)
  have hfin : ∀ᵐ q : ProbabilityMeasure α ∂(ρ : Measure (ProbabilityMeasure α)),
      (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A < ⊤ :=
    Filter.Eventually.of_forall fun q ↦ measure_lt_top _ A
  rw [← integral_toReal hmeas.aemeasurable hfin]
  rfl

private theorem lintegral_pi_apply_ne_top {α : Type*} [MeasurableSpace α]
    (ρ : ProbabilityMeasure (ProbabilityMeasure α)) {M : ℕ} (A : Set (Fin M → α)) :
    (∫⁻ q : ProbabilityMeasure α,
        (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A
          ∂(ρ : Measure (ProbabilityMeasure α))) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc
    (∫⁻ q : ProbabilityMeasure α,
        (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A
          ∂(ρ : Measure (ProbabilityMeasure α)))
        ≤ ∫⁻ _ : ProbabilityMeasure α, (1 : ℝ≥0∞)
            ∂(ρ : Measure (ProbabilityMeasure α)) :=
          lintegral_mono fun _ ↦ prob_le_one
    _ = 1 := by simp

/-- For any mixing measure `ρ` on `ProbabilityMeasure α`, the `M`-dimensional marginal of
`Measure.deFinettiBarycenter ρ` evaluates on every measurable set `A : Set (Fin M → α)` to the
`ρ`-integral of the `M`-fold product measure `(q : Measure α)^⊗M A`. -/
theorem deFinetti_marginal_eq_lintegral {α : Type*} [MeasurableSpace α]
    (ρ : Measure (ProbabilityMeasure α)) (M : ℕ) {A : Set (Fin M → α)} (hA : MeasurableSet A) :
    ((Measure.deFinettiBarycenter ρ).map (TauCeti.Probability.prefixProj α M)) A =
      ∫⁻ q : ProbabilityMeasure α, (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A ∂ρ := by
  have hproj : Measurable (TauCeti.Probability.prefixProj α M) :=
    TauCeti.Probability.measurable_prefixProj M
  have hpow : Measurable fun q : ProbabilityMeasure α ↦
      Measure.infinitePi fun _ : ℕ ↦ (q : Measure α) :=
    TauCeti.MeasureTheory.measurable_infinitePi_const
  have hmeas : AEMeasurable (fun q : ProbabilityMeasure α ↦
      (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)).map
        (TauCeti.Probability.prefixProj α M)) ρ :=
    ((Measure.measurable_map _ hproj).comp hpow).aemeasurable
  rw [Measure.deFinettiBarycenter_def,
    Measure.map_bind hpow.aemeasurable hproj.aemeasurable,
    Measure.bind_apply hA hmeas]
  refine lintegral_congr fun q ↦ ?_
  have hproj_eq :
      TauCeti.Probability.prefixProj α M = fun x : ℕ → α ↦ fun m : Fin M ↦ x m.val := rfl
  rw [hproj_eq, TauCeti.MeasureTheory.map_prefixProj_infinitePi_const q M]

/-- **de Finetti's representation theorem (`ℝ≥0∞`-valued, Theorem 2.3).**
On a standard Borel state space `α`, a probability measure `p` on path space `ℕ → α` is an
exchangeable path law if and only if there exists a unique probability mixing measure `ρ` on
`ProbabilityMeasure α` representing `p` on every measurable set `A : Set (ℕ → α)` as
`∫⁻ q, (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)) A ∂ρ`, and in particular representing
each `M`-dimensional marginal `p.map (prefixProj α M)` on every measurable set
`A : Set (Fin M → α)` as `∫⁻ q, (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A ∂ρ`. -/
theorem deFinetti_cylinder_iff {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    {p : Measure (ℕ → α)} [IsProbabilityMeasure p] :
    TauCeti.Probability.ExchangeableLaw p ↔
      ∃! ρ : ProbabilityMeasure (ProbabilityMeasure α),
        (∀ A : Set (ℕ → α), MeasurableSet A →
          p A = ∫⁻ q : ProbabilityMeasure α,
            (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)) A
              ∂(ρ : Measure (ProbabilityMeasure α))) ∧
        (∀ (M : ℕ) (A : Set (Fin M → α)), MeasurableSet A →
          (p.map (TauCeti.Probability.prefixProj α M)) A =
            ∫⁻ q : ProbabilityMeasure α,
              (Measure.pi fun _ : Fin M ↦ (q : Measure α)) A
                ∂(ρ : Measure (ProbabilityMeasure α))) := by
  constructor
  · intro hp
    obtain ⟨ρ, hρ, huniq⟩ := hp.existsUnique_mixingLaw
    refine ⟨ρ, ⟨fun A hA ↦ ?_, fun M A hA ↦ ?_⟩, fun ρ' ⟨hρ'₁, _⟩ ↦ huniq ρ' ?_⟩
    · rw [hρ, Measure.deFinettiBarycenter_apply _ hA]
    · rw [hρ]
      exact deFinetti_marginal_eq_lintegral _ M hA
    · refine Measure.ext fun A hA ↦ ?_
      rw [hρ'₁ A hA, Measure.deFinettiBarycenter_apply _ hA]
  · rintro ⟨ρ, ⟨hρ₁, _⟩, -⟩
    have hbar : p = Measure.deFinettiBarycenter (ρ : Measure (ProbabilityMeasure α)) := by
      refine Measure.ext fun A hA ↦ ?_
      rw [hρ₁ A hA, Measure.deFinettiBarycenter_apply _ hA]
    rw [hbar]
    exact TauCeti.Probability.exchangeableLaw_deFinettiBarycenter

/-- **de Finetti's representation theorem (real-valued, Theorem 2.3).**
On a standard Borel state space `α`, a probability measure `p` on path space `ℕ → α` is an
exchangeable path law if and only if there exists a unique probability mixing measure `ρ` on
`ProbabilityMeasure α` representing `p.real A` for every measurable set `A : Set (ℕ → α)` and
representing `(p.map (prefixProj α M)).real A` for every `M : ℕ` and measurable set
`A : Set (Fin M → α)`. -/
theorem deFinetti_cylinder_real_iff {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    {p : Measure (ℕ → α)} [IsProbabilityMeasure p] :
    TauCeti.Probability.ExchangeableLaw p ↔
      ∃! ρ : ProbabilityMeasure (ProbabilityMeasure α),
        (∀ A : Set (ℕ → α), MeasurableSet A →
          p.real A = ∫ q : ProbabilityMeasure α,
            (Measure.infinitePi fun _ : ℕ ↦ (q : Measure α)).real A
              ∂(ρ : Measure (ProbabilityMeasure α))) ∧
        (∀ (M : ℕ) (A : Set (Fin M → α)), MeasurableSet A →
          (p.map (TauCeti.Probability.prefixProj α M)).real A =
            ∫ q : ProbabilityMeasure α,
              (Measure.pi fun _ : Fin M ↦ (q : Measure α)).real A
                ∂(ρ : Measure (ProbabilityMeasure α))) := by
  refine deFinetti_cylinder_iff.trans ?_
  refine existsUnique_congr fun ρ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun A hA ↦ ?_
    rw [← toReal_lintegral_infinitePi_apply ρ hA, measureReal_def]
    constructor
    · intro h
      rw [h]
    · intro h
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top p A)
        (lintegral_infinitePi_apply_ne_top ρ A)).mp h
  · refine forall₃_congr fun M A hA ↦ ?_
    have : IsFiniteMeasure (p.map (TauCeti.Probability.prefixProj α M)) :=
      Measure.isFiniteMeasure_map _ _
    rw [← toReal_lintegral_pi_apply ρ hA, measureReal_def]
    constructor
    · intro h
      rw [h]
    · intro h
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ A)
        (lintegral_pi_apply_ne_top ρ A)).mp h

/-- **Cylinder-rectangle specialization of de Finetti's representation.**
Evaluating `Measure.deFinettiBarycenter ρ` on a finite measurable cylinder
`{x | ∀ m : Fin M, x m.val ∈ S m}` yields `∫⁻ q, ∏ m : Fin M, (q : Measure α) (S m) ∂ρ`. -/
theorem deFinetti_cylinder_rect_eq {α : Type*} [MeasurableSpace α]
    (ρ : Measure (ProbabilityMeasure α)) {M : ℕ} (S : Fin M → Set α)
    (hS : ∀ m, MeasurableSet (S m)) :
    (Measure.deFinettiBarycenter ρ) {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S m} =
      ∫⁻ q : ProbabilityMeasure α, ∏ m : Fin M, (q : Measure α) (S m) ∂ρ := by
  rw [cylinder_set_eq_preimage_prefixProj,
    ← Measure.map_apply (TauCeti.Probability.measurable_prefixProj M) (MeasurableSet.univ_pi hS),
    deFinetti_marginal_eq_lintegral ρ M (MeasurableSet.univ_pi hS)]
  refine lintegral_congr fun q ↦ ?_
  exact Measure.pi_pi _ _

/-- **Dirac mixing measure recovers product measure on cylinders (`ℝ≥0∞`-valued).**
The de Finetti barycenter of a point mass `Measure.dirac r` evaluates on every finite measurable
cylinder `{x | ∀ m : Fin M, x m.val ∈ S m}` to the product `∏ m, (r : Measure α) (S m)`. -/
theorem deFinetti_dirac_cylinder {α : Type*} [MeasurableSpace α]
    (r : ProbabilityMeasure α) {M : ℕ} (S : Fin M → Set α) (hS : ∀ m, MeasurableSet (S m)) :
    (Measure.deFinettiBarycenter (Measure.dirac r))
        {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S m} =
      ∏ m : Fin M, (r : Measure α) (S m) := by
  rw [deFinetti_cylinder_rect_eq (Measure.dirac r) S hS]
  exact lintegral_dirac' r (measurable_prod_measure_eval S hS)

/-- **Dirac mixing measure recovers product measure on cylinders (real-valued).**
The real probability of a finite measurable cylinder under
`Measure.deFinettiBarycenter (Measure.dirac r)` equals `∏ m, (r : Measure α).real (S m)`. -/
theorem deFinetti_dirac_cylinder_real {α : Type*} [MeasurableSpace α]
    (r : ProbabilityMeasure α) {M : ℕ} (S : Fin M → Set α) (hS : ∀ m, MeasurableSet (S m)) :
    (Measure.deFinettiBarycenter (Measure.dirac r)).real
        {x : ℕ → α | ∀ m : Fin M, x m.val ∈ S m} =
      ∏ m : Fin M, (r : Measure α).real (S m) := by
  rw [measureReal_def, deFinetti_dirac_cylinder r S hS, ENNReal.toReal_prod]
  rfl

/-- **De Finetti measure of an i.i.d. sequence is a Dirac mass.**
If `X : ℕ → Ω → α` is a measurable independent sequence on a probability space `(Ω, P)` valued in
a nonempty standard Borel space `α`, and every coordinate has marginal distribution `r`, then
`TauCeti.Probability.deFinettiMeasure P X` equals `⟨Measure.dirac r, inferInstance⟩`. -/
theorem deFinettiMeasure_eq_dirac_of_iid {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (hX_meas : ∀ n, Measurable (X n))
    (hindep : ProbabilityTheory.iIndepFun X P) {r : ProbabilityMeasure α}
    (hr : ∀ n, P.map (X n) = (r : Measure α)) :
    TauCeti.Probability.deFinettiMeasure P X = ⟨Measure.dirac r, inferInstance⟩ := by
  have hmix : TauCeti.Probability.MixedIIDWith P X fun _ ↦ r :=
    TauCeti.Probability.MixedIIDWith.of_iIndepFun_map_eq hindep
      (fun n ↦ (hX_meas n).aemeasurable) hr
  have hpath := TauCeti.Probability.pathLaw_eq_bind_infinitePi_of_mixedIIDWith hmix
  have hmap : P.map (fun _ : Ω ↦ r) = Measure.dirac r := by
    rw [Measure.map_const, measure_univ, one_smul]
  rw [hmap] at hpath
  exact (TauCeti.Probability.eq_deFinettiMeasure_of_pathLaw_eq_bind_infinitePi hX_meas
    (π := ⟨Measure.dirac r, inferInstance⟩) hpath).symm

end DeFinettiCylinder

/-! ### 4. Support of the mixing measure and infinite vs. finite exchangeability -/

section SupportAndExchangeability

open scoped PaperLib.ProbabilityTheory

/-- **Support of the mixing measure (Definition 2.4).**
A probability measure `q` on `unitInterval` lies in `Measure.support (ρ : Measure ...)` if and
only if every open neighborhood `U` of `q` (in the weak topology on
`ProbabilityMeasure unitInterval`) has strictly positive `ρ`-measure. -/
theorem mem_support_iff_forall_isOpen
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval))
    (q : ProbabilityMeasure unitInterval) :
    q ∈ Measure.support (ρ : Measure (ProbabilityMeasure unitInterval)) ↔
      ∀ U : Set (ProbabilityMeasure unitInterval), IsOpen U → q ∈ U →
        0 < (ρ : Measure (ProbabilityMeasure unitInterval)) U := by
  rw [Measure.support_eq_forall_isOpen]
  exact ⟨fun h U hU hqU ↦ h U hqU hU, fun h U hqU hU ↦ h U hU hqU⟩

/-- **Infinite exchangeability implies finite exchangeability (Section 3, line 531).**
If a sequence `X : ℕ → Ω → α` is infinitely exchangeable under `P`, then it is `M`-exchangeable
for every finite horizon `M : ℕ`. -/
theorem exchangeable_imp_exchangeableAt {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} (hX : TauCeti.Probability.Exchangeable P X) (M : ℕ) :
    TauCeti.Probability.ExchangeableAt P X M :=
  hX.exchangeableAt M

/-- **Finite 2-exchangeability does not imply infinite exchangeability (Section 3, line 531).**
There exists a probability space `(Ω, P)` and a measurable sequence `X : ℕ → Ω → ℝ` that is
2-exchangeable (`ExchangeableAt P X 2`) without being infinitely exchangeable (`Exchangeable P X`),
witnessed by the single-ball urn process from
`PaperLib.Probability.DeFinetti.FiniteExtendability`. -/
theorem exists_exchangeableAt_not_exchangeable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      (∀ k, Measurable (X k)) ∧
        TauCeti.Probability.ExchangeableAt P X 2 ∧
        ¬ TauCeti.Probability.Exchangeable P X :=
  ⟨Fin 2 → ℝ, inferInstance, PaperLib.ProbabilityTheory.singleBallUrnLaw 2, inferInstance,
    PaperLib.ProbabilityTheory.singleBallUrnProcess 2,
    PaperLib.ProbabilityTheory.measurable_singleBallUrnProcess 2,
    PaperLib.ProbabilityTheory.exchangeableAt_singleBallUrnProcess 2,
    PaperLib.ProbabilityTheory.not_exchangeable_singleBallUrnProcess⟩

end SupportAndExchangeability

end Papers.arxiv_2603_10190
