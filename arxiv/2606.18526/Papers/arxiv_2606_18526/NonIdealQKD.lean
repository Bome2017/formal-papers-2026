module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio F. G. Buono, "From Bits to
   Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD
   Interface of the MR-OTP", arXiv:2606.18526 (v1), https://arxiv.org/abs/2606.18526v1, DOI:
   https://doi.org/10.5281/zenodo.20723997. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2606_18526.Horner
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Security Degradation under Non-Ideal QKD Sources

Formalization of Section 10 (`arXiv:2606.18526v1`, Fabio F. G. Buono) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `probTvDist_map_le`, `probTvDist_prod_left`, `probTvDist_pi_fin_le_sum_dep`,
  `probTvDist_cond_le_div`: Data Processing Inequality, product stability, and conditioning bound.
* `extractedKeyLaw`, `prop_epsilon_extraction`, `prop_epsilon_extraction_of_lt`,
  `prop_epsilon_extraction_log_bound`: single-session TV degradation `≤ (2^k / P) * ε ≤ 2 * ε`.
* `prop_epsilon_multisession_repaired`, `erratum_epsilon_multisession_correlated`: multi-session
  TV degradation `≤ 2 * N * ε` under independent blocks and correlated-block counterexample.
* `erratum_epsilon_security_pointwise`, `thm_epsilon_security_joint_tv`,
  `thm_epsilon_security_weighted_posterior`, `thm_epsilon_security_expected_posterior_tv`,
  `thm_epsilon_security_ciphertext_given_msg`, `thm_epsilon_security_posterior_div_prob`,
  `thm_epsilon_security_from_qkd`, `rem_parameter_setting`: `ε`-secure MR-OTP and design bound.

## Source correspondence
* `sec:epsilon`, `prop:epsilon-extraction`: `prop_epsilon_extraction`,
  `prop_epsilon_extraction_log_bound`.
* `prop:epsilon-multisession`: `prop_epsilon_multisession_repaired`,
  `prop_epsilon_multisession_const_base`.
* `thm:epsilon-security`: `thm_epsilon_security_joint_tv`,
  `thm_epsilon_security_weighted_posterior`, `thm_epsilon_security_expected_posterior_tv`,
  `thm_epsilon_security_from_qkd`, `rem_parameter_setting`.

## Formalization Notes
* `prop:epsilon-multisession` (`MR-OTPHorner.tex:1877-1897`): joint conditioning across correlated
  session blocks can exceed `2 * N * ε` (`erratum_epsilon_multisession_correlated`); repaired for
  independent blocks in `prop_epsilon_multisession_repaired`.
* `thm:epsilon-security` (`MR-OTPHorner.tex:1901-1923`): pointwise Bayes posterior deviation can
  exceed `2 * N * ε` on non-uniform priors (`erratum_epsilon_security_pointwise`); repaired via
  joint, weighted, and expected posterior TV bounds.
-/

public section

namespace Papers.arxiv_2606_18526

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

/-! ### Private Measure Helpers -/

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

private lemma isProb_uniformOn_univ (α : Type*) [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (uniformOn (Set.univ : Set α)) :=
  ⟨uniformOn_self Set.finite_univ Set.univ_nonempty⟩

private lemma measureReal_le_one {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (s : Set E) : μ.real s ≤ 1 := by
  rw [← probReal_univ (μ := μ)]; exact measureReal_mono (Set.subset_univ s)

private lemma map_real_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs, measureReal_def]

private lemma cond_real_apply {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A S : Set E} (hA : MeasurableSet A) (hS : MeasurableSet S) :
    (μ[|A]).real S = μ.real (S ∩ A) / μ.real A := by
  have h1 : (μ[|A]) S = (μ[|A]) (S ∩ A) := by
    rw [cond_apply hA, cond_apply hA]; congr 2; ext x; simp [and_comm]
  rw [measureReal_def, h1, ← measureReal_def,
    cond_real_of_subset (hS.inter hA) Set.inter_subset_right]

private lemma cond_real_mul_self {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {A S : Set E} (hA : MeasurableSet A) (hS : MeasurableSet S) (hA0 : μ.real A ≠ 0) :
    μ.real A * (μ[|A]).real S = μ.real (S ∩ A) := by
  rw [cond_real_apply μ hA hS, mul_div_cancel₀ _ hA0]

private def weightedMeasure {α : Type*} [MeasurableSpace α] (w : α → ℝ) : Measure α :=
  Measure.sum fun a ↦ ENNReal.ofReal (w a) • Measure.dirac a

private lemma weightedMeasure_isProb {α : Type*} [Fintype α] [MeasurableSpace α]
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) :
    IsProbabilityMeasure (weightedMeasure w) := by
  refine ⟨?_⟩
  rw [weightedMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum, ENNReal.ofReal_one]

private lemma weightedMeasure_real_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (a : α) :
    (weightedMeasure w).real {a} = w a := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [measureReal_def, weightedMeasure, Measure.sum_apply _ (measurableSet_singleton a),
    tsum_fintype]
  have hterm (b : α) :
      (ENNReal.ofReal (w b) • Measure.dirac b) {a} =
        if b = a then ENNReal.ofReal (w a) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton a)]
    by_cases hba : b = a
    · subst hba; simp
    · have hmem : b ∉ ({a} : Set α) := fun h ↦ hba (Set.mem_singleton_iff.mp h)
      simp [hba, hmem]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ a,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ a) h), ENNReal.toReal_ofReal (hw a)]

/-! ### Section 10.1: Normalized Total Variation Distance Toolkit -/

/-- Data Processing Inequality for normalized total variation distance: pushing forward two
probability measures along any measurable map does not increase `probTvDist`. -/
theorem probTvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  have : IsProbabilityMeasure (μ.map f) := isProb_map hf
  have : IsProbabilityMeasure (ν.map f) := isProb_map hf
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB, map_real_apply μ hf hB, map_real_apply ν hf hB]
    exact abs_measureReal_sub_le_probTvDist μ ν (hf hB)
  · simp [hB, probTvDist_nonneg]

/-- Bijective invariance of `probTvDist` under a measurable equivalence. -/
theorem probTvDist_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    probTvDist (μ.map e) (ν.map e) = probTvDist μ ν := by
  have : IsProbabilityMeasure (μ.map e) := isProb_map e.measurable
  have : IsProbabilityMeasure (ν.map e) := isProb_map e.measurable
  refine le_antisymm (probTvDist_map_le μ ν e.measurable) ?_
  have hback := probTvDist_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at hback
  simpa using hback

/-- Taking the product with a common finite probability measure preserves `probTvDist`. -/
theorem probTvDist_prod_left {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : Measure α) (κ₁ κ₂ : Measure β)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂] :
    probTvDist (ν.prod κ₁) (ν.prod κ₂) = probTvDist κ₁ κ₂ := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [InformationTheory.probTvDist_eq_half_sum_abs, InformationTheory.probTvDist_eq_half_sum_abs]
  have hsum_ν : ∑ a : α, ν.real {a} = 1 := by
    rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ, probReal_univ]
  have hprod (κ : Measure β) [IsProbabilityMeasure κ] (a : α) (b : β) :
      (ν.prod κ).real {(a, b)} = ν.real {a} * κ.real {b} := by
    rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have hsplit : ∑ p : α × β, |(ν.prod κ₁).real {p} - (ν.prod κ₂).real {p}| =
      (∑ a : α, ν.real {a}) * ∑ b : β, |κ₁.real {b} - κ₂.real {b}| := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hprod κ₁ a b, hprod κ₂ a b, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
  rw [hsplit, hsum_ν, one_mul]

/-- Binary product subadditivity for `probTvDist` on finite measurable spaces. -/
theorem probTvDist_prod_le {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    probTvDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ probTvDist μ₁ ν₁ + probTvDist μ₂ ν₂ := by
  have hright : probTvDist (μ₁.prod ν₂) (ν₁.prod ν₂) = probTvDist μ₁ ν₁ := by
    have h1 := probTvDist_map_equiv (μ₁.prod ν₂) (ν₁.prod ν₂) (MeasurableEquiv.prodComm)
    change probTvDist ((μ₁.prod ν₂).map Prod.swap) ((ν₁.prod ν₂).map Prod.swap) = _ at h1
    rw [Measure.prod_swap, Measure.prod_swap] at h1
    rw [← h1, probTvDist_prod_left]
  calc
    probTvDist (μ₁.prod μ₂) (ν₁.prod ν₂)
      ≤ probTvDist (μ₁.prod μ₂) (μ₁.prod ν₂) + probTvDist (μ₁.prod ν₂) (ν₁.prod ν₂) :=
          probTvDist_triangle _ _ _
    _ = probTvDist μ₂ ν₂ + probTvDist μ₁ ν₁ := by
          rw [probTvDist_prod_left, hright]
    _ = probTvDist μ₁ ν₁ + probTvDist μ₂ ν₂ := add_comm _ _

/-- Dependent finite-product subadditivity for `probTvDist` over `Fin N`. -/
theorem probTvDist_pi_fin_le_sum_dep :
    ∀ {N : ℕ} {Ξ : Fin N → Type*} [∀ t, Finite (Ξ t)] [∀ t, MeasurableSpace (Ξ t)]
      [∀ t, DiscreteMeasurableSpace (Ξ t)] (μ ν : ∀ t : Fin N, Measure (Ξ t))
      [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)],
      probTvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ t : Fin N, probTvDist (μ t) (ν t)
  | 0, Ξ, _, _, _, μ, ν, _, _ => by
    have heq : Measure.pi μ = Measure.pi ν := by
      refine Measure.ext_of_singleton fun x ↦ ?_
      simp [Measure.pi_singleton]
    simp [heq]
  | n + 1, Ξ, _, _, _, μ, ν, _, _ => by
    let μ' : ∀ t : Fin n, Measure (Ξ t.succ) := fun t ↦ μ t.succ
    let ν' : ∀ t : Fin n, Measure (Ξ t.succ) := fun t ↦ ν t.succ
    let consFn : Ξ 0 × (∀ t : Fin n, Ξ t.succ) → (∀ t : Fin (n + 1), Ξ t) :=
      fun p ↦ Fin.cases p.1 p.2
    have hmap (ρ : ∀ t : Fin (n + 1), Measure (Ξ t)) [∀ t, IsProbabilityMeasure (ρ t)] :
        ((ρ 0).prod (Measure.pi fun t : Fin n ↦ ρ t.succ)).map consFn = Measure.pi ρ := by
      refine Measure.ext_of_singleton fun x ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
        Measure.pi_singleton, Fin.prod_univ_succ]
      have hpre : consFn ⁻¹' {x} = ({x 0} ×ˢ {fun t : Fin n ↦ x t.succ}) := by
        ext ⟨a, rest⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, consFn]
        constructor
        · intro h
          refine ⟨by simpa using congrFun h 0, funext fun t ↦ by simpa using congrFun h t.succ⟩
        · rintro ⟨rfl, rfl⟩
          funext t; cases t using Fin.cases <;> rfl
      rw [hpre, Measure.prod_prod, Measure.pi_singleton]
    calc
      probTvDist (Measure.pi μ) (Measure.pi ν)
        = probTvDist (((μ 0).prod (Measure.pi μ')).map consFn)
            (((ν 0).prod (Measure.pi ν')).map consFn) := by rw [hmap μ, hmap ν]
      _ ≤ probTvDist ((μ 0).prod (Measure.pi μ')) ((ν 0).prod (Measure.pi ν')) :=
            probTvDist_map_le _ _ Measurable.of_discrete
      _ ≤ probTvDist (μ 0) (ν 0) + probTvDist (Measure.pi μ') (Measure.pi ν') :=
            probTvDist_prod_le _ _ _ _
      _ ≤ probTvDist (μ 0) (ν 0) + ∑ t : Fin n, probTvDist (μ' t) (ν' t) := by
            gcongr; exact probTvDist_pi_fin_le_sum_dep μ' ν'
      _ = ∑ t : Fin (n + 1), probTvDist (μ t) (ν t) :=
            (Fin.sum_univ_succ fun t ↦ probTvDist (μ t) (ν t)).symm

/-- If `probTvDist μ ν < ν.real A` for a measurable set `A`, then `μ A ≠ 0`. -/
theorem measure_ne_zero_of_probTvDist_lt {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set E} (hA : MeasurableSet A) (hlt : probTvDist μ ν < ν.real A) :
    μ A ≠ 0 := by
  intro h0
  have hμ0 : μ.real A = 0 := by simp [measureReal_def, h0]
  have hle := abs_measureReal_sub_le_probTvDist μ ν hA
  rw [hμ0, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at hle
  linarith

/-- Exact conditioning inflation bound for normalized total variation distance: conditioning two
probability measures on a measurable event `A` of positive mass inflates `probTvDist` by at most
`1 / ν.real A`. -/
theorem probTvDist_cond_le_div {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set E} (hA : MeasurableSet A) (hμA : μ A ≠ 0) (hνA : ν A ≠ 0) :
    probTvDist (μ[|A]) (ν[|A]) ≤ probTvDist μ ν / ν.real A := by
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hμA
  have : IsProbabilityMeasure (ν[|A]) := cond_isProbabilityMeasure hνA
  have hμ_pos : 0 < μ.real A := ENNReal.toReal_pos hμA (measure_ne_top μ A)
  have hν_pos : 0 < ν.real A := ENNReal.toReal_pos hνA (measure_ne_top ν A)
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun S ↦ ?_
  by_cases hS : MeasurableSet S
  · rw [ciSup_pos hS, cond_real_apply μ hA hS, cond_real_apply ν hA hS]
    set T := S ∩ A
    have hT : MeasurableSet T := hS.inter hA
    have hTsub : T ⊆ A := Set.inter_subset_right
    have hμ_add : μ.real T + μ.real (A \ T) = μ.real A := by
      rw [← measureReal_union disjoint_sdiff_self_right (hA.diff hT),
        Set.union_sdiff_cancel hTsub]
    have hν_add : ν.real T + ν.real (A \ T) = ν.real A := by
      rw [← measureReal_union disjoint_sdiff_self_right (hA.diff hT),
        Set.union_sdiff_cancel hTsub]
    have hnum : μ.real T * ν.real A - ν.real T * μ.real A =
        (μ.real T - ν.real T) * μ.real (A \ T) +
          (ν.real (A \ T) - μ.real (A \ T)) * μ.real T := by
      rw [← hμ_add, ← hν_add]; ring
    have hd1 : |μ.real T - ν.real T| ≤ probTvDist μ ν :=
      abs_measureReal_sub_le_probTvDist μ ν hT
    have hd2 : |ν.real (A \ T) - μ.real (A \ T)| ≤ probTvDist μ ν := by
      rw [abs_sub_comm]; exact abs_measureReal_sub_le_probTvDist μ ν (hA.diff hT)
    have hnum_le : |μ.real T * ν.real A - ν.real T * μ.real A| ≤ probTvDist μ ν * μ.real A := by
      rw [hnum]
      calc
        |(μ.real T - ν.real T) * μ.real (A \ T) +
            (ν.real (A \ T) - μ.real (A \ T)) * μ.real T|
          ≤ |(μ.real T - ν.real T) * μ.real (A \ T)| +
              |(ν.real (A \ T) - μ.real (A \ T)) * μ.real T| := abs_add_le _ _
        _ = |μ.real T - ν.real T| * μ.real (A \ T) +
              |ν.real (A \ T) - μ.real (A \ T)| * μ.real T := by
              rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
                abs_of_nonneg measureReal_nonneg]
        _ ≤ probTvDist μ ν * μ.real (A \ T) + probTvDist μ ν * μ.real T := by gcongr
        _ = probTvDist μ ν * (μ.real T + μ.real (A \ T)) := by ring
        _ = probTvDist μ ν * μ.real A := by rw [hμ_add]
    have hdiff : μ.real T / μ.real A - ν.real T / ν.real A =
        (μ.real T * ν.real A - ν.real T * μ.real A) / (μ.real A * ν.real A) := by
      field_simp [hμ_pos.ne', hν_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hμ_pos hν_pos)]
    calc
      |μ.real T * ν.real A - ν.real T * μ.real A| / (μ.real A * ν.real A)
        ≤ (probTvDist μ ν * μ.real A) / (μ.real A * ν.real A) := by gcongr
      _ = probTvDist μ ν / ν.real A := by field_simp [hμ_pos.ne', hν_pos.ne']
  · simp [hS, div_nonneg (probTvDist_nonneg μ ν) hν_pos.le]

/-! ### Section 10.2: Security Degradation through Key Extraction -/

/-- Acceptance event `{v < radixProd b}` inside `Fin (2 ^ Nat.clog 2 (radixProd b))` for
Algorithm 1. -/
def qkdAcceptSet {L : ℕ} (b : Fin L → ℕ) : Set (Fin (2 ^ Nat.clog 2 (radixProd b))) :=
  {v | v.val < radixProd b}

/-- Definitional unfolding of `qkdAcceptSet`. -/
theorem qkdAcceptSet_def {L : ℕ} (b : Fin L → ℕ) :
    qkdAcceptSet b = {v : Fin (2 ^ Nat.clog 2 (radixProd b)) | v.val < radixProd b} := by rfl

/-- Membership characterization for `qkdAcceptSet`. -/
@[simp]
theorem mem_qkdAcceptSet_iff {L : ℕ} (b : Fin L → ℕ)
    (v : Fin (2 ^ Nat.clog 2 (radixProd b))) :
    v ∈ qkdAcceptSet b ↔ v.val < radixProd b := by rfl

/-- Key distribution output by Algorithm 1 given a single-block bit-source law `μ` on
`Fin (2 ^ ⌈log₂ P⌉)`: condition on `qkdAcceptSet b` and apply `invHorner`. -/
def extractedKeyLaw {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (μ : Measure (Fin (2 ^ Nat.clog 2 (radixProd b)))) : Measure (KeySpace b) :=
  (μ[|qkdAcceptSet b]).map (fun v ↦ invHorner b hb v.val)

/-- Definitional unfolding of `extractedKeyLaw`. -/
theorem extractedKeyLaw_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (μ : Measure (Fin (2 ^ Nat.clog 2 (radixProd b)))) :
    extractedKeyLaw b hb μ =
      (μ[|qkdAcceptSet b]).map (fun v ↦ invHorner b hb v.val) := by rfl

private lemma cond_uniformOn_univ {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {s : Set α} (hs : s.Nonempty) :
    (uniformOn (Set.univ : Set α))[|s] = uniformOn s := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have : Nonempty α := ⟨hs.some⟩
  let sf : Finset α := s.toFinset
  have hsf_coe : (sf : Set α) = s := Set.coe_toFinset s
  have htot_ne : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [cond_apply MeasurableSet.of_discrete, ← hsf_coe,
    Finset.uniformOn_coe_finset_apply_singleton]
  have huniv_s : uniformOn (Set.univ : Set α) (sf : Set α) =
      (sf.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ, Measure.count_apply_finset' MeasurableSet.of_discrete, div_eq_mul_inv]
  by_cases ha : a ∈ sf
  · have hinter : (sf : Set α) ∩ {a} = {a} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ha)
    have hsing : uniformOn (Set.univ : Set α) {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
      simpa using Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset α) a
    rw [hinter, huniv_s, hsing, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr htot_ne))
        (Or.inl (ENNReal.natCast_ne_top _)), inv_inv, mul_assoc,
      ENNReal.mul_inv_cancel htot_ne (ENNReal.natCast_ne_top _), mul_one]
    simp [ha]
  · have hinter : (sf : Set α) ∩ {a} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx rfl; exact ha hx
    rw [hinter, measure_empty, mul_zero]; simp [ha]

private lemma uniformOn_univ_real_qkdAcceptSet {L : ℕ} (b : Fin L → ℕ) :
    (uniformOn (Set.univ : Set (Fin (2 ^ Nat.clog 2 (radixProd b))))).real (qkdAcceptSet b) =
      (radixProd b : ℝ) / (2 ^ Nat.clog 2 (radixProd b) : ℝ) := by
  let sf : Finset (Fin (2 ^ Nat.clog 2 (radixProd b))) :=
    Finset.univ.filter fun v ↦ v.val < radixProd b
  have hcoe : (sf : Set (Fin (2 ^ Nat.clog 2 (radixProd b)))) = qkdAcceptSet b := by
    ext v; simp [sf, qkdAcceptSet_def]
  have hcard : sf.card = radixProd b := by
    have hle : radixProd b ≤ 2 ^ Nat.clog 2 (radixProd b) :=
      Nat.le_pow_clog Nat.one_lt_two (radixProd b)
    have himg : (Finset.univ : Finset (Fin (radixProd b))).map (Fin.castLEEmb hle) = sf := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, sf, Finset.mem_filter,
        Fin.castLEEmb_apply]
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [← hcoe, Finset.uniformOn_univ_real_finset, hcard, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

private lemma bijOn_invHorner_qkdAcceptSet {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    Set.BijOn (fun v : Fin (2 ^ Nat.clog 2 (radixProd b)) ↦ invHorner b hb v.val)
      (qkdAcceptSet b) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ h
    have hval := congrArg (hornerForward b) h
    rw [hornerForward_invHorner hb hv₁, hornerForward_invHorner hb hv₂] at hval
    exact Fin.ext hval
  · intro k _
    have hlt : hornerForward b k < 2 ^ Nat.clog 2 (radixProd b) :=
      lt_of_lt_of_le (hornerForward_lt_radixProd hb k) (Nat.le_pow_clog Nat.one_lt_two _)
    exact ⟨⟨hornerForward b k, hlt⟩, hornerForward_lt_radixProd hb k,
      invHorner_hornerForward hb k⟩

/-- Under an ideal uniform `k`-bit source, `extractedKeyLaw` produces the exact uniform
distribution on `KeySpace b`. -/
theorem extractedKeyLaw_uniform {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    extractedKeyLaw b hb (uniformOn Set.univ) = uniformOn (Set.univ : Set (KeySpace b)) := by
  have hne : (qkdAcceptSet b).Nonempty :=
    ⟨⟨0, lt_of_lt_of_le (radixProd_pos hb) (Nat.le_pow_clog Nat.one_lt_two _)⟩, radixProd_pos hb⟩
  rw [extractedKeyLaw_def, cond_uniformOn_univ hne]
  exact (bijOn_invHorner_qkdAcceptSet b hb).map_uniformOn

private lemma two_pow_clog_two_le_two_mul_self {P : ℕ} (hP : 0 < P) :
    2 ^ Nat.clog 2 P ≤ 2 * P := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP) with rfl | hP2
  · simp
  · have hk : 1 ≤ Nat.clog 2 P := Nat.clog_pos Nat.one_lt_two hP2
    have hlt : 2 ^ (Nat.clog 2 P - 1) < P := Nat.pow_pred_clog_lt_self 2 hP2
    calc
      2 ^ Nat.clog 2 P = 2 ^ ((Nat.clog 2 P - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = 2 * 2 ^ (Nat.clog 2 P - 1) := by rw [pow_succ']
      _ ≤ 2 * P := Nat.mul_le_mul_left 2 hlt.le

/-- **Proposition (Security degradation through key extraction)**: if a `k`-bit source `μ` on
`Fin (2 ^ k)` (`k = ⌈log₂ P⌉`, `P = radixProd b`) is `ε`-close in total variation to uniform and
accepts with positive probability, then the extracted key law has total variation distance at most
`(2 ^ k / P) * ε ≤ 2 * ε` from the uniform distribution on `KeySpace b`. -/
theorem prop_epsilon_extraction {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (μ : Measure (Fin (2 ^ Nat.clog 2 (radixProd b)))) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : probTvDist μ (uniformOn Set.univ) ≤ ε)
    (hacc : μ (qkdAcceptSet b) ≠ 0) :
    probTvDist (extractedKeyLaw b hb μ) (uniformOn (Set.univ : Set (KeySpace b))) ≤
        ((2 ^ Nat.clog 2 (radixProd b) : ℝ) / (radixProd b : ℝ)) * ε ∧
      ((2 ^ Nat.clog 2 (radixProd b) : ℝ) / (radixProd b : ℝ)) * ε ≤ 2 * ε := by
  let U : Measure (Fin (2 ^ Nat.clog 2 (radixProd b))) := uniformOn Set.univ
  have : IsProbabilityMeasure U := isProb_uniformOn_univ _
  have hP_pos : (0 : ℝ) < (radixProd b : ℝ) := by exact_mod_cast radixProd_pos hb
  have h2k_pos : (0 : ℝ) < (2 ^ Nat.clog 2 (radixProd b) : ℝ) := by positivity
  have hU_real : U.real (qkdAcceptSet b) =
      (radixProd b : ℝ) / (2 ^ Nat.clog 2 (radixProd b) : ℝ) :=
    uniformOn_univ_real_qkdAcceptSet b
  have hU_ne : U (qkdAcceptSet b) ≠ 0 := by
    intro h0
    have h0' : U.real (qkdAcceptSet b) = 0 := by simp [measureReal_def, h0]
    rw [hU_real] at h0'; exact (div_pos hP_pos h2k_pos).ne' h0'
  have : IsProbabilityMeasure (μ[|qkdAcceptSet b]) := cond_isProbabilityMeasure hacc
  have : IsProbabilityMeasure (U[|qkdAcceptSet b]) := cond_isProbabilityMeasure hU_ne
  have h1 : probTvDist (extractedKeyLaw b hb μ) (uniformOn (Set.univ : Set (KeySpace b))) ≤
      ((2 ^ Nat.clog 2 (radixProd b) : ℝ) / (radixProd b : ℝ)) * ε := by
    rw [← extractedKeyLaw_uniform b hb, extractedKeyLaw_def, extractedKeyLaw_def]
    calc
      probTvDist ((μ[|qkdAcceptSet b]).map fun v ↦ invHorner b hb v.val)
          ((U[|qkdAcceptSet b]).map fun v ↦ invHorner b hb v.val)
        ≤ probTvDist (μ[|qkdAcceptSet b]) (U[|qkdAcceptSet b]) :=
            probTvDist_map_le _ _ Measurable.of_discrete
      _ ≤ probTvDist μ U / U.real (qkdAcceptSet b) :=
            probTvDist_cond_le_div μ U MeasurableSet.of_discrete hacc hU_ne
      _ = ((2 ^ Nat.clog 2 (radixProd b) : ℝ) / (radixProd b : ℝ)) * probTvDist μ U := by
            rw [hU_real]; field_simp [hP_pos.ne', h2k_pos.ne']
      _ ≤ ((2 ^ Nat.clog 2 (radixProd b) : ℝ) / (radixProd b : ℝ)) * ε := by gcongr
  have hε0 : 0 ≤ ε := (probTvDist_nonneg μ U).trans hε
  have hratio : (2 ^ Nat.clog 2 (radixProd b) : ℝ) / (radixProd b : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hP_pos]
    exact_mod_cast two_pow_clog_two_le_two_mul_self (radixProd_pos hb)
  exact ⟨h1, mul_le_mul_of_nonneg_right hratio hε0⟩

/-- Variant of `prop_epsilon_extraction` where positive acceptance probability is derived
automatically from `ε < radixProd b / 2 ^ ⌈log₂ (radixProd b)⌉`. -/
theorem prop_epsilon_extraction_of_lt {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (μ : Measure (Fin (2 ^ Nat.clog 2 (radixProd b)))) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : probTvDist μ (uniformOn Set.univ) ≤ ε)
    (hε_lt : ε < (radixProd b : ℝ) / (2 ^ Nat.clog 2 (radixProd b) : ℝ)) :
    probTvDist (extractedKeyLaw b hb μ) (uniformOn (Set.univ : Set (KeySpace b))) ≤
        ((2 ^ Nat.clog 2 (radixProd b) : ℝ) / (radixProd b : ℝ)) * ε ∧
      ((2 ^ Nat.clog 2 (radixProd b) : ℝ) / (radixProd b : ℝ)) * ε ≤ 2 * ε := by
  let U : Measure (Fin (2 ^ Nat.clog 2 (radixProd b))) := uniformOn Set.univ
  have : IsProbabilityMeasure U := isProb_uniformOn_univ _
  have hacc : μ (qkdAcceptSet b) ≠ 0 := by
    refine measure_ne_zero_of_probTvDist_lt (ν := U) MeasurableSet.of_discrete ?_
    rw [uniformOn_univ_real_qkdAcceptSet]; exact lt_of_le_of_lt hε hε_lt
  exact prop_epsilon_extraction b hb μ hε hacc

/-- Logarithmic upper-bound refinement for single-session extraction degradation:
for `2 ≤ radixProd b`,
`probTvDist (extractedKeyLaw b hb μ) uniform ≤ 2 * ε * (⌈log₂ P⌉ / log₂ P)`. -/
theorem prop_epsilon_extraction_log_bound {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (hP : 2 ≤ radixProd b)
    (μ : Measure (Fin (2 ^ Nat.clog 2 (radixProd b)))) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : probTvDist μ (uniformOn Set.univ) ≤ ε)
    (hacc : μ (qkdAcceptSet b) ≠ 0) :
    probTvDist (extractedKeyLaw b hb μ) (uniformOn (Set.univ : Set (KeySpace b))) ≤
      2 * ε * ((Nat.ceil (Real.logb 2 (radixProd b : ℝ)) : ℝ) /
        Real.logb 2 (radixProd b : ℝ)) := by
  have hbase := prop_epsilon_extraction b hb μ hε hacc
  have hε0 : 0 ≤ ε := (probTvDist_nonneg μ (uniformOn Set.univ)).trans hε
  have hP1 : (1 : ℝ) < (radixProd b : ℝ) := by exact_mod_cast (by omega : 1 < radixProd b)
  have hlog_pos : 0 < Real.logb 2 (radixProd b : ℝ) := Real.logb_pos (by norm_num) hP1
  have hone_le : (1 : ℝ) ≤
      (Nat.ceil (Real.logb 2 (radixProd b : ℝ)) : ℝ) / Real.logb 2 (radixProd b : ℝ) :=
    (one_le_div hlog_pos).mpr (Nat.le_ceil _)
  calc
    probTvDist (extractedKeyLaw b hb μ) (uniformOn (Set.univ : Set (KeySpace b)))
      ≤ 2 * ε := hbase.1.trans hbase.2
    _ = 2 * ε * 1 := (mul_one _).symm
    _ ≤ 2 * ε * ((Nat.ceil (Real.logb 2 (radixProd b : ℝ)) : ℝ) /
          Real.logb 2 (radixProd b : ℝ)) := by gcongr

/-! ### Section 10.3: Multi-Session Degradation and Correlated-Block Erratum -/

/-- The product of uniform measures on `KeySpace (B t)` coincides with the uniform measure on
`∀ t : Fin N, KeySpace (B t)`. -/
theorem uniformOn_univ_pi_keySpace {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i) :
    Measure.pi (fun t : Fin N ↦ uniformOn (Set.univ : Set (KeySpace (B t)))) =
      uniformOn (Set.univ : Set (∀ t : Fin N, KeySpace (B t))) := by
  have : ∀ t : Fin N, Nonempty (KeySpace (B t)) := fun t ↦ nonempty_keySpace (hB t)
  have : ∀ t : Fin N, IsProbabilityMeasure (uniformOn (Set.univ : Set (KeySpace (B t)))) :=
    fun t ↦ isProb_uniformOn_univ _
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.pi_singleton]
  have hleft : ∏ t : Fin N, uniformOn (Set.univ : Set (KeySpace (B t))) {k t} =
      ∏ t : Fin N, (Fintype.card (KeySpace (B t)) : ℝ≥0∞)⁻¹ :=
    Finset.prod_congr rfl fun t _ ↦ by
      simpa using Finset.uniformOn_coe_finset_apply_singleton
        (Finset.univ : Finset (KeySpace (B t))) (k t)
  have hright : uniformOn (Set.univ : Set (∀ t : Fin N, KeySpace (B t))) {k} =
      (Fintype.card (∀ t : Fin N, KeySpace (B t)) : ℝ≥0∞)⁻¹ := by
    simpa using Finset.uniformOn_coe_finset_apply_singleton
      (Finset.univ : Finset (∀ t : Fin N, KeySpace (B t))) k
  rw [hleft, hright, Fintype.card_pi, Nat.cast_prod,
    ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _))]

/-- **Repaired Proposition (Security degradation over `N` independent sessions)**: when each
session `t` extracts its key from an independent `k_t`-bit block `μ t` that is `ε`-close to
uniform and accepts with positive probability, the joint extracted key law satisfies
`probTvDist ≤ ∑ t, (2 ^ k_t / P_t) * ε ≤ N * max_t (2 ^ k_t / P_t) * ε ≤ 2 * N * ε`. -/
theorem prop_epsilon_multisession_repaired {N : ℕ} (hN : 0 < N) {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (μ : ∀ t : Fin N, Measure (Fin (2 ^ Nat.clog 2 (radixProd (B t)))))
    [∀ t, IsProbabilityMeasure (μ t)]
    {ε : ℝ} (hε : ∀ t, probTvDist (μ t) (uniformOn Set.univ) ≤ ε)
    (hacc : ∀ t, μ t (qkdAcceptSet (B t)) ≠ 0) :
    let κ : Measure (∀ t : Fin N, KeySpace (B t)) :=
      Measure.pi fun t ↦ extractedKeyLaw (B t) (hB t) (μ t)
    let U : Measure (∀ t : Fin N, KeySpace (B t)) :=
      Measure.pi fun t ↦ uniformOn (Set.univ : Set (KeySpace (B t)))
    let M : ℝ := (Finset.univ : Finset (Fin N)).sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun t ↦ (2 ^ Nat.clog 2 (radixProd (B t)) : ℝ) / (radixProd (B t) : ℝ))
    probTvDist κ U ≤
        ∑ t : Fin N, ((2 ^ Nat.clog 2 (radixProd (B t)) : ℝ) / (radixProd (B t) : ℝ)) * ε ∧
      (∑ t : Fin N, ((2 ^ Nat.clog 2 (radixProd (B t)) : ℝ) / (radixProd (B t) : ℝ)) * ε) ≤
        (N : ℝ) * M * ε ∧
      (N : ℝ) * M * ε ≤ 2 * (N : ℝ) * ε := by
  intro κ U M
  have : ∀ t : Fin N, Nonempty (KeySpace (B t)) := fun t ↦ nonempty_keySpace (hB t)
  have : ∀ t : Fin N, IsProbabilityMeasure (uniformOn (Set.univ : Set (KeySpace (B t)))) :=
    fun t ↦ isProb_uniformOn_univ _
  have : ∀ t : Fin N, IsProbabilityMeasure (extractedKeyLaw (B t) (hB t) (μ t)) := fun t ↦ by
    have : IsProbabilityMeasure ((μ t)[|qkdAcceptSet (B t)]) := cond_isProbabilityMeasure (hacc t)
    rw [extractedKeyLaw_def]; exact isProb_map Measurable.of_discrete
  have h1 : probTvDist κ U ≤
      ∑ t : Fin N, ((2 ^ Nat.clog 2 (radixProd (B t)) : ℝ) / (radixProd (B t) : ℝ)) * ε := by
    calc
      probTvDist κ U
        ≤ ∑ t : Fin N, probTvDist (extractedKeyLaw (B t) (hB t) (μ t))
            (uniformOn (Set.univ : Set (KeySpace (B t)))) :=
            probTvDist_pi_fin_le_sum_dep _ _
      _ ≤ ∑ t : Fin N, ((2 ^ Nat.clog 2 (radixProd (B t)) : ℝ) / (radixProd (B t) : ℝ)) * ε :=
            Finset.sum_le_sum fun t _ ↦
              (prop_epsilon_extraction (B t) (hB t) (μ t) (hε t) (hacc t)).1
  have hε0 : 0 ≤ ε := (probTvDist_nonneg (μ ⟨0, hN⟩) (uniformOn Set.univ)).trans (hε ⟨0, hN⟩)
  have h2 : (∑ t : Fin N, ((2 ^ Nat.clog 2 (radixProd (B t)) : ℝ) / (radixProd (B t) : ℝ)) * ε) ≤
      (N : ℝ) * M * ε := by
    calc
      ∑ t : Fin N, ((2 ^ Nat.clog 2 (radixProd (B t)) : ℝ) / (radixProd (B t) : ℝ)) * ε
        ≤ ∑ _t : Fin N, M * ε := Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' (f := fun t : Fin N ↦
              (2 ^ Nat.clog 2 (radixProd (B t)) : ℝ) / (radixProd (B t) : ℝ))
              (Finset.mem_univ t)) hε0
      _ = (N : ℝ) * M * ε := by simp [mul_assoc]
  have hM_le : M ≤ 2 := Finset.sup'_le _ _ fun t _ ↦ by
    have hP_pos : (0 : ℝ) < (radixProd (B t) : ℝ) := by exact_mod_cast radixProd_pos (hB t)
    rw [div_le_iff₀ hP_pos]
    exact_mod_cast two_pow_clog_two_le_two_mul_self (radixProd_pos (hB t))
  have h3 : (N : ℝ) * M * ε ≤ 2 * (N : ℝ) * ε := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact mul_le_mul_of_nonneg_right (by nlinarith) hε0
  exact ⟨h1, h2, h3⟩

/-- Constant-base multi-session corollary applying `InformationTheory.probTvDist_pi_le_sum`
directly on the homogeneous key space `KeySpace b`. -/
theorem prop_epsilon_multisession_const_base (N : ℕ) {L : ℕ} (b : Fin L → ℕ)
    (hb : ∀ i, 0 < b i) (μ : Fin N → Measure (Fin (2 ^ Nat.clog 2 (radixProd b))))
    [∀ t, IsProbabilityMeasure (μ t)] {ε : ℝ}
    (hε : ∀ t, probTvDist (μ t) (uniformOn Set.univ) ≤ ε)
    (hacc : ∀ t, μ t (qkdAcceptSet b) ≠ 0) :
    probTvDist (Measure.pi fun t : Fin N ↦ extractedKeyLaw b hb (μ t))
        (Measure.pi fun _ : Fin N ↦ uniformOn (Set.univ : Set (KeySpace b))) ≤
      2 * (N : ℝ) * ε := by
  have : Nonempty (KeySpace b) := nonempty_keySpace hb
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (KeySpace b))) := isProb_uniformOn_univ _
  have : ∀ t : Fin N, IsProbabilityMeasure (extractedKeyLaw b hb (μ t)) := fun t ↦ by
    have : IsProbabilityMeasure ((μ t)[|qkdAcceptSet b]) := cond_isProbabilityMeasure (hacc t)
    rw [extractedKeyLaw_def]; exact isProb_map Measurable.of_discrete
  calc
    probTvDist (Measure.pi fun t : Fin N ↦ extractedKeyLaw b hb (μ t))
        (Measure.pi fun _ : Fin N ↦ uniformOn (Set.univ : Set (KeySpace b)))
      ≤ ∑ t : Fin N, probTvDist (extractedKeyLaw b hb (μ t))
          (uniformOn (Set.univ : Set (KeySpace b))) :=
          InformationTheory.probTvDist_pi_le_sum _ _
    _ ≤ ∑ _t : Fin N, 2 * ε := Finset.sum_le_sum fun t _ ↦
          let h := prop_epsilon_extraction b hb (μ t) (hε t) (hacc t); h.1.trans h.2
    _ = 2 * (N : ℝ) * ε := by simp; ring

/-- **Correlated-block counterexample (Erratum to multi-session degradation)**: without
independence across sessions, a joint `40`-bit source `μ` on `Fin 20 → Fin 4` (`N = 20`,
`P_t = 3`, `k_t = 2`) with `probTvDist μ U ≤ 1 / 1000` can have jointly conditioned total
variation distance exceeding `2 / 10 > 4 / 100 = 2 * N * ε`, both before and after inverse
Horner extraction. -/
theorem erratum_epsilon_multisession_correlated :
    let U : Measure (Fin 20 → Fin 4) := uniformOn Set.univ
    let A : Set (Fin 20 → Fin 4) := {v | ∀ t : Fin 20, (v t).val < 3}
    let b3 : Fin 1 → ℕ := ![3]
    let hb3 : ∀ i : Fin 1, 0 < b3 i := fun i ↦ by fin_cases i; decide
    let extractAll : (Fin 20 → Fin 4) → (Fin 20 → KeySpace b3) :=
      fun v t ↦ invHorner b3 hb3 (v t).val
    ∃ (μ : Measure (Fin 20 → Fin 4)),
      IsProbabilityMeasure μ ∧
      probTvDist μ U ≤ (1 : ℝ) / 1000 ∧
      μ A ≠ 0 ∧
      (2 : ℝ) / 10 < probTvDist (μ[|A]) (U[|A]) ∧
      2 * (20 : ℝ) * ((1 : ℝ) / 1000) < probTvDist (μ[|A]) (U[|A]) ∧
      2 * (20 : ℝ) * ((1 : ℝ) / 1000) <
        probTvDist ((μ[|A]).map extractAll)
          (Measure.pi fun _ : Fin 20 ↦ uniformOn (Set.univ : Set (KeySpace b3))) := by
  intro U A b3 hb3 extractAll
  have : IsProbabilityMeasure U := isProb_uniformOn_univ _
  let x₀ : Fin 20 → Fin 4 := fun _ ↦ 0
  let ε : ℝ := 1 / 1000
  let μ : Measure (Fin 20 → Fin 4) :=
    ENNReal.ofReal (1 - ε) • U + ENNReal.ofReal ε • Measure.dirac x₀
  have hε0 : (0 : ℝ) ≤ ε := by norm_num [ε]
  have h1mε0 : (0 : ℝ) ≤ 1 - ε := by norm_num [ε]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1mε0 hε0]; norm_num [ε]⟩
  have : IsProbabilityMeasure μ := hμ_prob
  have hμ_real (S : Set (Fin 20 → Fin 4)) :
      μ.real S = (1 - ε) * U.real S + ε * (Measure.dirac x₀).real S := by
    simp only [μ, measureReal_def, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal h1mε0, ENNReal.toReal_ofReal hε0]
  have htv_le : probTvDist μ U ≤ ε := by
    rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun S ↦ ?_
    by_cases hS : MeasurableSet S
    · rw [ciSup_pos hS, hμ_real S]
      have hdiff : (1 - ε) * U.real S + ε * (Measure.dirac x₀).real S - U.real S =
          ε * ((Measure.dirac x₀).real S - U.real S) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg hε0]
      have hU0 : 0 ≤ U.real S := measureReal_nonneg
      have hU1 : U.real S ≤ 1 := measureReal_le_one U S
      have hD0 : 0 ≤ (Measure.dirac x₀).real S := measureReal_nonneg
      have hD1 : (Measure.dirac x₀).real S ≤ 1 := measureReal_le_one (Measure.dirac x₀) S
      have habs : |(Measure.dirac x₀).real S - U.real S| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    · simp [hS, hε0]
  have hx₀A : x₀ ∈ A := fun _ ↦ by decide
  have hU_A : U.real A = ((3 : ℝ) / 4) ^ 20 := by
    let sf : Finset (Fin 20 → Fin 4) := Finset.univ.filter fun v ↦ ∀ t : Fin 20, (v t).val < 3
    have hcoe : (sf : Set (Fin 20 → Fin 4)) = A := by ext v; simp [sf, A]
    have hcard : sf.card = 3 ^ 20 := by
      let e : (Fin 20 → Fin 3) ↪ (Fin 20 → Fin 4) :=
        ⟨fun f t ↦ ⟨(f t).val, lt_trans (f t).isLt (by decide)⟩,
          fun _ _ h ↦ funext fun t ↦ Fin.ext (by simpa using congrArg Fin.val (congrFun h t))⟩
      have himg : (Finset.univ : Finset (Fin 20 → Fin 3)).map e = sf := by
        ext v
        simp only [Finset.mem_map, Finset.mem_univ, true_and, sf, Finset.mem_filter, e]
        exact ⟨fun ⟨f, hf⟩ t ↦ hf ▸ (f t).isLt, fun hv ↦ ⟨fun t ↦ ⟨(v t).val, hv t⟩, rfl⟩⟩
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    rw [← hcoe, Finset.uniformOn_univ_real_finset, hcard, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_pow]
  have hU_x₀ : U.real {x₀} = (1 : ℝ) / (4 : ℝ) ^ 20 := by
    have hs := Finset.uniformOn_univ_real_finset ({x₀} : Finset (Fin 20 → Fin 4))
    rw [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hs
    exact hs
  have hU_Ane : U A ≠ 0 := by
    intro h0; have : U.real A = 0 := by simp [measureReal_def, h0]
    rw [hU_A] at this; norm_num at this
  have hμ_A : μ.real A = (1 - ε) * ((3 : ℝ) / 4) ^ 20 + ε := by
    rw [hμ_real A, hU_A, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [hx₀A]
  have hμ_Ane : μ A ≠ 0 := by
    intro h0; have : μ.real A = 0 := by simp [measureReal_def, h0]
    rw [hμ_A] at this; have : (0 : ℝ) < (1 - ε) * ((3 : ℝ) / 4) ^ 20 + ε := by positivity
    linarith
  have hμ_x₀ : μ.real {x₀} = (1 - ε) * ((1 : ℝ) / (4 : ℝ) ^ 20) + ε := by
    rw [hμ_real {x₀}, hU_x₀, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hμ_Ane
  have : IsProbabilityMeasure (U[|A]) := cond_isProbabilityMeasure hU_Ane
  have hfrac_gt : (2 : ℝ) / 9 < (μ[|A]).real {x₀} := by
    rw [cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr hx₀A)]
    have hμA_pos : 0 < μ.real A := by rw [hμ_A]; positivity
    have hμA_lt : μ.real A < 45 / 10000 := by
      rw [hμ_A]; have : ((3 : ℝ) / 4) ^ 20 < 35 / 10000 := by norm_num
      norm_num [ε]
    have hμx₀_gt : (10 : ℝ) / 10000 < μ.real {x₀} := by
      rw [hμ_x₀]; have : (0 : ℝ) < (1 - ε) * ((1 : ℝ) / (4 : ℝ) ^ 20) := by positivity
      norm_num [ε]
    rw [lt_div_iff₀ hμA_pos]; linarith
  have hUx₀_val : (U[|A]).real {x₀} = 1 / (3 : ℝ) ^ 20 := by
    rw [cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr hx₀A),
      hU_x₀, hU_A, div_pow]; field_simp
  have hgt_two_tenths : (2 : ℝ) / 10 < probTvDist (μ[|A]) (U[|A]) := by
    have hle := abs_measureReal_sub_le_probTvDist (μ[|A]) (U[|A]) (measurableSet_singleton x₀)
    have hUx₀_lt : (U[|A]).real {x₀} < 1 / 1000 := by rw [hUx₀_val]; norm_num
    exact lt_of_lt_of_le (by linarith) ((le_abs_self _).trans hle)
  have hgt_extract : 2 * (20 : ℝ) * ((1 : ℝ) / 1000) <
      probTvDist ((μ[|A]).map extractAll)
        (Measure.pi fun _ : Fin 20 ↦ uniformOn (Set.univ : Set (KeySpace b3))) := by
    have : Nonempty (KeySpace b3) := nonempty_keySpace hb3
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (KeySpace b3))) :=
      isProb_uniformOn_univ _
    have : IsProbabilityMeasure ((μ[|A]).map extractAll) := isProb_map Measurable.of_discrete
    let k₀ : Fin 20 → KeySpace b3 := extractAll x₀
    have hle := abs_measureReal_sub_le_probTvDist ((μ[|A]).map extractAll)
      (Measure.pi fun _ : Fin 20 ↦ uniformOn (Set.univ : Set (KeySpace b3)))
      (measurableSet_singleton k₀)
    have hmap_ge : (μ[|A]).real {x₀} ≤ ((μ[|A]).map extractAll).real {k₀} := by
      rw [map_real_apply (μ[|A]) Measurable.of_discrete (measurableSet_singleton k₀)]
      exact measureReal_mono (Set.singleton_subset_iff.mpr rfl)
    have hpi_val : (Measure.pi fun _ : Fin 20 ↦ uniformOn (Set.univ : Set (KeySpace b3))).real
        {k₀} = 1 / (3 : ℝ) ^ 20 := by
      rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      have hfac (t : Fin 20) :
          (uniformOn (Set.univ : Set (KeySpace b3)) {k₀ t}).toReal = (1 : ℝ) / 3 := by
        have hs := Finset.uniformOn_univ_real_finset ({k₀ t} : Finset (KeySpace b3))
        have hcard : Fintype.card (KeySpace b3) = 3 := by
          rw [card_keySpace]; simp [b3, radixProd_def]
        simpa [measureReal_def, hcard] using hs
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
    have hpi_lt : (Measure.pi fun _ : Fin 20 ↦ uniformOn (Set.univ : Set (KeySpace b3))).real
        {k₀} < 1 / 1000 := by rw [hpi_val]; norm_num
    exact lt_of_lt_of_le (by linarith) ((le_abs_self _).trans hle)
  exact ⟨μ, hμ_prob, htv_le, hμ_Ane, hgt_two_tenths, by linarith, hgt_extract⟩

/-! ### Section 10.4: $\varepsilon$-Secure MR-OTP and Pointwise Counterexample -/

/-- Joint `N`-session message or key space `∀ t : Fin N, KeySpace (B t)`. -/
abbrev SessionKeys {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ) :=
  ∀ t : Fin N, KeySpace (B t)

/-- Ciphertext transcript `(C_0, ..., C_t)` observed up to and including session `t : Fin N`. -/
abbrev CipherHistory {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ) (t : Fin N) :=
  ∀ s : {s : Fin N // s ≤ t}, KeySpace (B s.1)

/-- Coordinatewise `N`-session MR-OTP encryption map. -/
def sessionEncrypt {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (m k : SessionKeys B) : SessionKeys B :=
  fun t ↦ mrOtpEncrypt (B t) (hB t) (m t) (k t)

/-- Definitional unfolding of `sessionEncrypt`. -/
theorem sessionEncrypt_def {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (m k : SessionKeys B) :
    sessionEncrypt B hB m k = fun t ↦ mrOtpEncrypt (B t) (hB t) (m t) (k t) := by rfl

/-- Evaluation of `sessionEncrypt` at session `t`. -/
@[simp]
theorem sessionEncrypt_apply {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (m k : SessionKeys B) (t : Fin N) :
    sessionEncrypt B hB m k t = mrOtpEncrypt (B t) (hB t) (m t) (k t) := by rfl

/-- Ciphertext history `(C_0, ..., C_t)` determined by a message-key pair `(m, k)`. -/
def sessionCipherHistory {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (t : Fin N) (p : SessionKeys B × SessionKeys B) :
    CipherHistory B t :=
  fun s ↦ mrOtpEncrypt (B s.1) (hB s.1) (p.1 s.1) (p.2 s.1)

/-- Definitional unfolding of `sessionCipherHistory`. -/
theorem sessionCipherHistory_def {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (t : Fin N) (p : SessionKeys B × SessionKeys B) :
    sessionCipherHistory B hB t p =
      fun s : {s : Fin N // s ≤ t} ↦ mrOtpEncrypt (B s.1) (hB s.1) (p.1 s.1) (p.2 s.1) := by rfl

/-- Evaluation of `sessionCipherHistory` at an earlier-or-current session `s ≤ t`. -/
@[simp]
theorem sessionCipherHistory_apply {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (t : Fin N) (p : SessionKeys B × SessionKeys B)
    (s : {s : Fin N // s ≤ t}) :
    sessionCipherHistory B hB t p s = mrOtpEncrypt (B s.1) (hB s.1) (p.1 s.1) (p.2 s.1) := by rfl

/-- Joint observation `(M_t, (C_0, ..., C_t))` of session `t`'s plaintext and ciphertext
history. -/
def sessionMsgAndHistory {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (t : Fin N) (p : SessionKeys B × SessionKeys B) :
    KeySpace (B t) × CipherHistory B t :=
  (p.1 t, sessionCipherHistory B hB t p)

/-- Definitional unfolding of `sessionMsgAndHistory`. -/
theorem sessionMsgAndHistory_def {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (t : Fin N) :
    sessionMsgAndHistory B hB t = fun p ↦ (p.1 t, sessionCipherHistory B hB t p) := by rfl

/-- Evaluation of `sessionMsgAndHistory`. -/
@[simp]
theorem sessionMsgAndHistory_apply {N : ℕ} {L : Fin N → ℕ} (B : ∀ t : Fin N, Fin (L t) → ℕ)
    (hB : ∀ t i, 0 < B t i) (t : Fin N) (p : SessionKeys B × SessionKeys B) :
    sessionMsgAndHistory B hB t p = (p.1 t, sessionCipherHistory B hB t p) := by rfl

private lemma map_restrict_uniformOn_sessionKeys {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i) (t : Fin N) :
    (uniformOn (Set.univ : Set (SessionKeys B))).map
        (fun c : SessionKeys B ↦ (fun s : {s : Fin N // s ≤ t} ↦ c s.1)) =
      uniformOn (Set.univ : Set (CipherHistory B t)) := by
  classical
  have : ∀ s : Fin N, Nonempty (KeySpace (B s)) := fun s ↦ nonempty_keySpace (hB s)
  have : Nonempty (SessionKeys B) := inferInstance
  have : Nonempty (CipherHistory B t) := inferInstance
  refine Measure.ext_of_singleton fun c ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton c), uniformOn_univ]
  have hsing_rhs : uniformOn (Set.univ : Set (CipherHistory B t)) {c} =
      (Fintype.card (CipherHistory B t) : ℝ≥0∞)⁻¹ := by
    simpa using Finset.uniformOn_coe_finset_apply_singleton
      (Finset.univ : Finset (CipherHistory B t)) c
  rw [hsing_rhs]
  let fiber : Finset (SessionKeys B) :=
    Finset.univ.filter fun k ↦ (fun s : {s : Fin N // s ≤ t} ↦ k s.1) = c
  have hpre : (fun k : SessionKeys B ↦ (fun s : {s : Fin N // s ≤ t} ↦ k s.1)) ⁻¹' {c} =
      (fiber : Set (SessionKeys B)) := by ext k; simp [fiber]
  rw [hpre, Measure.count_apply_finset' MeasurableSet.of_discrete]
  let e : (∀ s : {s : Fin N // ¬ s ≤ t}, KeySpace (B s.1)) ≃ {k : SessionKeys B // k ∈ fiber} :=
    { toFun := fun rest ↦ ⟨fun s ↦ if h : s ≤ t then c ⟨s, h⟩ else rest ⟨s, h⟩, by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        funext s; simp [s.2]⟩
      invFun := fun k s ↦ k.1 s.1
      left_inv := fun rest ↦ by funext s; simp [s.2]
      right_inv := fun k ↦ by
        apply Subtype.ext; funext s
        by_cases h : s ≤ t
        · simpa [h] using (congrFun (Finset.mem_filter.mp k.2).2 ⟨s, h⟩).symm
        · simp [h] }
  let splitEquiv : SessionKeys B ≃
      CipherHistory B t × (∀ s : {s : Fin N // ¬ s ≤ t}, KeySpace (B s.1)) :=
    { toFun := fun k ↦ (fun s ↦ k s.1, fun s ↦ k s.1)
      invFun := fun p s ↦ if h : s ≤ t then p.1 ⟨s, h⟩ else p.2 ⟨s, h⟩
      left_inv := fun k ↦ by funext s; dsimp only; split_ifs <;> rfl
      right_inv := fun p ↦ by ext s <;> simp [s.2] }
  have hcard_fiber : fiber.card =
      Fintype.card (∀ s : {s : Fin N // ¬ s ≤ t}, KeySpace (B s.1)) := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr e).symm
  have hcard_split : Fintype.card (SessionKeys B) =
      Fintype.card (CipherHistory B t) *
        Fintype.card (∀ s : {s : Fin N // ¬ s ≤ t}, KeySpace (B s.1)) := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
  rw [hcard_fiber, hcard_split, Nat.cast_mul]
  have h1 : (Fintype.card (CipherHistory B t) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have h2 : (Fintype.card (∀ s : {s : Fin N // ¬ s ≤ t}, KeySpace (B s.1)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h1) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, ENNReal.inv_mul_cancel h2 (ENNReal.natCast_ne_top _), mul_one]

/-- Under ideal uniform keys, `(M_t, (C_0, ..., C_t))` is the product of the marginal law of `M_t`
and the uniform distribution on `CipherHistory B t`. -/
theorem ideal_sessionMsgAndHistory_law {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (ν_M : Measure (SessionKeys B)) (t : Fin N) :
    ((ν_M.prod (uniformOn (Set.univ : Set (SessionKeys B)))).map
        (sessionMsgAndHistory B hB t)) =
      (ν_M.map fun m ↦ m t).prod (uniformOn (Set.univ : Set (CipherHistory B t))) := by
  have : ∀ s : Fin N, Nonempty (KeySpace (B s)) := fun s ↦ nonempty_keySpace (hB s)
  have : Nonempty (SessionKeys B) := inferInstance
  let U : Measure (SessionKeys B) := uniformOn Set.univ
  have : IsProbabilityMeasure U := isProb_uniformOn_univ _
  have hfull : (ν_M.prod U).map (fun p : SessionKeys B × SessionKeys B ↦
      (p.1, sessionEncrypt B hB p.1 p.2)) = ν_M.prod U := by
    refine Measure.ext_of_singleton fun ⟨m, c⟩ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (m, c))]
    let k0 : SessionKeys B := fun s ↦ mrOtpDecrypt (B s) (hB s) (c s) (m s)
    have hpre : (fun p : SessionKeys B × SessionKeys B ↦
        (p.1, sessionEncrypt B hB p.1 p.2)) ⁻¹' {(m, c)} = {(m, k0)} := by
      ext ⟨m', k'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h2⟩
        refine ⟨rfl, funext fun s ↦ ?_⟩
        have hs := congrArg (fun x ↦ mrOtpDecrypt (B s) (hB s) x (m' s)) (congrFun h2 s)
        rw [sessionEncrypt_apply, mrOtpEncrypt_comm, mrOtpDecrypt_encrypt] at hs
        exact hs
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, funext fun s ↦ by
          dsimp only [k0]; rw [sessionEncrypt_apply, mrOtpEncrypt_comm, mrOtpEncrypt_decrypt]⟩
    rw [hpre, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod]
    congr 1
    have hU_sing (x : SessionKeys B) : U {x} = (Fintype.card (SessionKeys B) : ℝ≥0∞)⁻¹ := by
      simpa [U] using Finset.uniformOn_coe_finset_apply_singleton
        (Finset.univ : Finset (SessionKeys B)) x
    rw [hU_sing k0, hU_sing c]
  let restrictC : SessionKeys B → CipherHistory B t := fun c s ↦ c s.1
  let proj : SessionKeys B × SessionKeys B → KeySpace (B t) × CipherHistory B t :=
    Prod.map (fun m ↦ m t) restrictC
  have hcomp : proj ∘ (fun p : SessionKeys B × SessionKeys B ↦
      (p.1, sessionEncrypt B hB p.1 p.2)) = sessionMsgAndHistory B hB t := by
    funext p
    simp [proj, restrictC, sessionCipherHistory_def, sessionEncrypt_apply]
  calc
    (ν_M.prod U).map (sessionMsgAndHistory B hB t)
      = ((ν_M.prod U).map (fun p ↦ (p.1, sessionEncrypt B hB p.1 p.2))).map proj := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, hcomp]
    _ = (ν_M.prod U).map proj := by rw [hfull]
    _ = (ν_M.map fun m ↦ m t).prod (U.map restrictC) :=
          (Measure.map_prod_map ν_M U Measurable.of_discrete Measurable.of_discrete).symm
    _ = (ν_M.map fun m ↦ m t).prod (uniformOn (Set.univ : Set (CipherHistory B t))) := by
          rw [map_restrict_uniformOn_sessionKeys B hB t]

/-- **Pointwise Bayes posterior counterexample (Erratum to literal `thm:epsilon-security`)**:
at `N = 1`, `B = ![3]` (`P = 3`, `k = 2`), `ε = 1 / 4`, with source law `(1/2, 1/4, 0, 1/4)` on
`Fin 4` and message prior `(1/20, 19/20, 0)`, observing ciphertext `c₀ = 0` has positive
probability `1 / 30` and shifts the posterior of `m₀ = 0` from `1 / 20` to `1`, giving deviation
`19 / 20 > 1 / 2 = 2 * N * ε`. -/
theorem erratum_epsilon_security_pointwise :
    let L : Fin 1 → ℕ := fun _ ↦ 1
    let B : ∀ t : Fin 1, Fin (L t) → ℕ := fun _ ↦ ![3]
    let hB : ∀ t i, 0 < B t i := fun _ i ↦ by fin_cases i; exact Nat.zero_lt_succ 2
    let t₀ : Fin 1 := 0
    let m₀ : KeySpace (B t₀) := fun i ↦ ⟨0, hB t₀ i⟩
    let c₀ : CipherHistory B t₀ := fun s i ↦ ⟨0, hB s.1 i⟩
    ∃ (μ : Measure (Fin (2 ^ Nat.clog 2 (radixProd (B t₀)))))
      (ν_M : Measure (SessionKeys B)),
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν_M ∧
      probTvDist μ (uniformOn Set.univ) = (1 : ℝ) / 4 ∧
      μ (qkdAcceptSet (B t₀)) ≠ 0 ∧
      let κ : Measure (SessionKeys B) :=
        Measure.pi fun t : Fin 1 ↦ extractedKeyLaw (B t) (hB t) μ
      let P := ν_M.prod κ
      P.real {p | sessionCipherHistory B hB t₀ p = c₀} = (1 : ℝ) / 30 ∧
      (P[|{p | sessionCipherHistory B hB t₀ p = c₀}]).real {p | p.1 t₀ = m₀} = 1 ∧
      P.real {p | p.1 t₀ = m₀} = (1 : ℝ) / 20 ∧
      |(P[|{p | sessionCipherHistory B hB t₀ p = c₀}]).real {p | p.1 t₀ = m₀} -
          P.real {p | p.1 t₀ = m₀}| = (19 : ℝ) / 20 ∧
      2 * (1 : ℝ) * ((1 : ℝ) / 4) <
        |(P[|{p | sessionCipherHistory B hB t₀ p = c₀}]).real {p | p.1 t₀ = m₀} -
          P.real {p | p.1 t₀ = m₀}| := by
  intro L B hB t₀ m₀ c₀
  have hP3 : radixProd (B t₀) = 3 := by simp [B, radixProd_def]
  have h2k4 : 2 ^ Nat.clog 2 (radixProd (B t₀)) = 4 := by rw [hP3]; decide
  let wμ : Fin (2 ^ Nat.clog 2 (radixProd (B t₀))) → ℝ := fun v ↦
    match v.val with | 0 => 1 / 2 | 1 => 1 / 4 | 3 => 1 / 4 | _ => 0
  have hwμ0 : ∀ v, 0 ≤ wμ v := fun v ↦ by
    dsimp [wμ]; split <;> norm_num
  have hwμ_sum : ∑ v : Fin (2 ^ Nat.clog 2 (radixProd (B t₀))), wμ v = 1 := by
    rw [Fintype.sum_equiv (finCongr h2k4) wμ
      (fun w : Fin 4 ↦ match w.val with | 0 => (1 : ℝ) / 2 | 1 => 1 / 4 | 3 => 1 / 4 | _ => 0)
      (fun _ ↦ rfl), Fin.sum_univ_four]
    norm_num
  let μ := weightedMeasure wμ
  have hμ_prob : IsProbabilityMeasure μ := weightedMeasure_isProb hwμ0 hwμ_sum
  have : IsProbabilityMeasure μ := hμ_prob
  have hμ_sing (v : Fin (2 ^ Nat.clog 2 (radixProd (B t₀)))) : μ.real {v} = wμ v :=
    weightedMeasure_real_singleton hwμ0 v
  have : IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (2 ^ Nat.clog 2 (radixProd (B t₀)))))) :=
    isProb_uniformOn_univ _
  have htv_μ : probTvDist μ (uniformOn Set.univ) = (1 : ℝ) / 4 := by
    rw [InformationTheory.probTvDist_eq_half_sum_abs]
    have hU (v : Fin (2 ^ Nat.clog 2 (radixProd (B t₀)))) :
        (uniformOn (Set.univ : Set (Fin (2 ^ Nat.clog 2 (radixProd (B t₀)))))).real {v} =
          (1 : ℝ) / 4 := by
      simpa [h2k4] using Finset.uniformOn_univ_real_finset ({v} : Finset _)
    have hsum : ∑ v : Fin (2 ^ Nat.clog 2 (radixProd (B t₀))),
        |μ.real {v} - (uniformOn Set.univ).real {v}| = (1 : ℝ) / 2 := by
      rw [Fintype.sum_equiv (finCongr h2k4)
        (fun v ↦ |μ.real {v} - (uniformOn Set.univ).real {v}|)
        (fun w : Fin 4 ↦ |(match w.val with
          | 0 => (1 : ℝ) / 2 | 1 => 1 / 4 | 3 => 1 / 4 | _ => 0) - 1 / 4|)
        (fun v ↦ by rw [hμ_sing v, hU v]; rfl), Fin.sum_univ_four]
      norm_num
    rw [hsum]; norm_num
  have hμA_real : μ.real (qkdAcceptSet (B t₀)) = (3 : ℝ) / 4 := by
    let sf : Finset (Fin (2 ^ Nat.clog 2 (radixProd (B t₀)))) :=
      Finset.univ.filter fun v ↦ v.val < 3
    have hcoe : (sf : Set _) = qkdAcceptSet (B t₀) := by ext v; simp [sf, hP3]
    rw [← hcoe, ← sum_measureReal_singleton sf]
    have hsum : ∑ v ∈ sf, μ.real {v} =
        ∑ v : Fin (2 ^ Nat.clog 2 (radixProd (B t₀))), if v.val < 3 then wμ v else 0 := by
      rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ ↦ hμ_sing v
    rw [hsum, Fintype.sum_equiv (finCongr h2k4)
      (fun v : Fin (2 ^ Nat.clog 2 (radixProd (B t₀))) ↦ if v.val < 3 then wμ v else 0)
      (fun w : Fin 4 ↦ if w.val < 3 then
        (match w.val with | 0 => (1 : ℝ) / 2 | 1 => 1 / 4 | 3 => 1 / 4 | _ => 0) else 0)
      (fun _ ↦ rfl), Fin.sum_univ_four]
    norm_num
  have hacc : μ (qkdAcceptSet (B t₀)) ≠ 0 := fun h0 ↦ by
    have : μ.real (qkdAcceptSet (B t₀)) = 0 := by simp [measureReal_def, h0]
    linarith
  have hB3 (t : Fin 1) (i : Fin (L t)) : B t i = 3 := by
    fin_cases t; fin_cases i; rfl
  let eKey : SessionKeys B ≃ Fin 3 :=
    { toFun := fun m ↦ ⟨(m t₀ 0).val, (m t₀ 0).isLt⟩
      invFun := fun a t i ↦ a.cast (hB3 t i).symm
      left_inv := fun m ↦ by funext t i; fin_cases t; fin_cases i; rfl
      right_inv := fun a ↦ by ext; rfl }
  let wM : SessionKeys B → ℝ := fun m ↦
    match (eKey m).val with | 0 => 1 / 20 | 1 => 19 / 20 | _ => 0
  have hwM0 : ∀ m, 0 ≤ wM m := fun m ↦ by dsimp [wM]; split <;> norm_num
  have hwM_sum : ∑ m : SessionKeys B, wM m = 1 := by
    rw [Fintype.sum_equiv eKey wM
      (fun a : Fin 3 ↦ match a.val with | 0 => (1 : ℝ) / 20 | 1 => 19 / 20 | _ => 0)
      (fun _ ↦ rfl), Fin.sum_univ_three]
    norm_num
  let ν_M := weightedMeasure wM
  have hν_prob : IsProbabilityMeasure ν_M := weightedMeasure_isProb hwM0 hwM_sum
  have : IsProbabilityMeasure ν_M := hν_prob
  have hν_sing (m : SessionKeys B) : ν_M.real {m} = wM m := weightedMeasure_real_singleton hwM0 m
  let κ : Measure (SessionKeys B) := Measure.pi fun t : Fin 1 ↦ extractedKeyLaw (B t) (hB t) μ
  have : IsProbabilityMeasure (extractedKeyLaw (B t₀) (hB t₀) μ) := by
    have : IsProbabilityMeasure (μ[|qkdAcceptSet (B t₀)]) := cond_isProbabilityMeasure hacc
    rw [extractedKeyLaw_def]; exact isProb_map Measurable.of_discrete
  have : ∀ t : Fin 1, IsProbabilityMeasure (extractedKeyLaw (B t) (hB t) μ) := fun t ↦ by
    fin_cases t; exact inferInstance
  let P := ν_M.prod κ
  have hκ_sing (k : SessionKeys B) :
      κ.real {k} = match (eKey k).val with | 0 => (2 : ℝ) / 3 | 1 => 1 / 3 | _ => 0 := by
    rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_one, ← measureReal_def,
      extractedKeyLaw_def, map_real_apply _ Measurable.of_discrete (measurableSet_singleton _),
      cond_real_apply μ MeasurableSet.of_discrete MeasurableSet.of_discrete, hμA_real]
    have hk3 : (k t₀ 0).val < 3 := (k t₀ 0).isLt
    let v_k : Fin (2 ^ Nat.clog 2 (radixProd (B t₀))) :=
      ⟨(k t₀ 0).val, h2k4.symm ▸ lt_trans hk3 (by decide)⟩
    have hpre : (fun v : Fin (2 ^ Nat.clog 2 (radixProd (B t₀))) ↦
        invHorner (B t₀) (hB t₀) v.val) ⁻¹' {k t₀} ∩ qkdAcceptSet (B t₀) = {v_k} := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_qkdAcceptSet_iff,
        hP3, Fin.ext_iff, v_k]
      have hw0 : posWeight (B t₀) 0 = 1 := posWeight_last (B t₀)
      constructor
      · rintro ⟨hinv, hv3⟩
        have h0 := congrArg (fun f : KeySpace (B t₀) ↦ (f 0).val) hinv
        simp only [invHorner_apply, hw0, Nat.div_one, B, Matrix.cons_val_zero] at h0
        simpa [Nat.mod_eq_of_lt hv3] using h0
      · intro hv
        refine ⟨funext fun i ↦ by
          fin_cases i; apply Fin.ext
          simp only [Fin.zero_eta, Fin.isValue, invHorner_apply, hw0, Nat.div_one, hv]
          exact Nat.mod_eq_of_lt hk3, hv ▸ hk3⟩
    rw [hpre, hμ_sing v_k]
    change wμ v_k / (3 / 4) = match (k t₀ 0).val with | 0 => 2 / 3 | 1 => 1 / 3 | _ => 0
    have hcases : (k t₀ 0).val = 0 ∨ (k t₀ 0).val = 1 ∨ (k t₀ 0).val = 2 := by omega
    rcases hcases with h | h | h <;> simp [wμ, v_k, h] <;> norm_num
  have hP_sing (m k : SessionKeys B) : P.real {(m, k)} = ν_M.real {m} * κ.real {k} := by
    rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      measureReal_def, measureReal_def]
  have hc_iff (m k : SessionKeys B) :
      sessionCipherHistory B hB t₀ (m, k) = c₀ ↔ ((eKey m).val + (eKey k).val) % 3 = 0 := by
    refine ⟨fun h ↦ by
      have hs := congrArg (fun f : CipherHistory B t₀ ↦ (f ⟨t₀, le_rfl⟩ 0).val) h
      simpa [c₀, B, eKey] using hs, fun h ↦ funext fun ⟨s, _⟩ ↦ funext fun i ↦ by
      have hs0 : s = t₀ := Subsingleton.elim s t₀; subst hs0; fin_cases i
      exact Fin.ext (by simpa [c₀, B, eKey] using h)⟩
  have hP_Ec : P.real {p | sessionCipherHistory B hB t₀ p = c₀} = (1 : ℝ) / 30 := by
    let sf : Finset (SessionKeys B × SessionKeys B) :=
      Finset.univ.filter fun p ↦ sessionCipherHistory B hB t₀ p = c₀
    have hcoe : (sf : Set _) = {p | sessionCipherHistory B hB t₀ p = c₀} := by ext p; simp [sf]
    rw [← hcoe, ← sum_measureReal_singleton sf, Finset.sum_filter]
    have hsum : ∑ p : SessionKeys B × SessionKeys B,
        (if sessionCipherHistory B hB t₀ p = c₀ then P.real {p} else 0) =
        ∑ q : Fin 3 × Fin 3, if (q.1.val + q.2.val) % 3 = 0 then
          (match q.1.val with | 0 => (1 : ℝ) / 20 | 1 => 19 / 20 | _ => 0) *
          (match q.2.val with | 0 => (2 : ℝ) / 3 | 1 => 1 / 3 | _ => 0) else 0 := by
      refine Fintype.sum_equiv (Equiv.prodCongr eKey eKey) _ _ fun ⟨m, k⟩ ↦ ?_
      simp only [Equiv.prodCongr_apply, Prod.map_apply, hc_iff m k, hP_sing, hν_sing, hκ_sing, wM]
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]; norm_num
  have hP_Em : P.real {p | p.1 t₀ = m₀} = (1 : ℝ) / 20 := by
    have hEm : {p : SessionKeys B × SessionKeys B | p.1 t₀ = m₀} =
        ({eKey.symm 0} : Set (SessionKeys B)) ×ˢ Set.univ := by
      ext ⟨m, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      exact ⟨fun hm ↦ eKey.injective (Fin.ext (by
          simpa [eKey, m₀] using congrArg (fun f : KeySpace (B t₀) ↦ (f 0).val) hm)),
        fun hm ↦ by subst hm; funext i; fin_cases i; rfl⟩
    rw [hEm, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
      hν_sing]
    simp [wM]
  have hP_inter : P.real ({p | p.1 t₀ = m₀} ∩ {p | sessionCipherHistory B hB t₀ p = c₀}) =
      (1 : ℝ) / 30 := by
    have hinter : {p : SessionKeys B × SessionKeys B | p.1 t₀ = m₀} ∩
        {p | sessionCipherHistory B hB t₀ p = c₀} = {(eKey.symm 0, eKey.symm 0)} := by
      ext ⟨m, k⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
        hc_iff m k]
      constructor
      · rintro ⟨hm, hc⟩
        have hm0 : eKey m = 0 := Fin.ext (by
          simpa [eKey, m₀] using congrArg (fun f : KeySpace (B t₀) ↦ (f 0).val) hm)
        have hk0 : eKey k = 0 := Fin.ext (by
          have hlt := (eKey k).isLt; rw [hm0] at hc; simp at hc; omega)
        exact ⟨eKey.injective (by simpa using hm0), eKey.injective (by simpa using hk0)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨funext fun i ↦ by fin_cases i; rfl, by simp⟩
    rw [hinter, hP_sing, hν_sing, hκ_sing]; simp [wM]; norm_num
  have hpost : (P[|{p | sessionCipherHistory B hB t₀ p = c₀}]).real {p | p.1 t₀ = m₀} = 1 := by
    rw [cond_real_apply P MeasurableSet.of_discrete MeasurableSet.of_discrete, hP_inter, hP_Ec]
    norm_num
  exact ⟨μ, ν_M, hμ_prob, hν_prob, htv_μ, hacc, hP_Ec, hpost, hP_Em,
    by rw [hpost, hP_Em]; norm_num, by rw [hpost, hP_Em]; norm_num⟩

/-- **Repaired Theorem (`thm:epsilon-security`, joint Renner distinguishing bound)**: if the joint
key distribution `κ` is `δ`-close to uniform on `SessionKeys B`, then the joint law of
`(M_t, (C_0, ..., C_t))` is `δ`-close to `Law(M_t) ⊗ Uniform(CipherHistory B t)`. -/
theorem thm_epsilon_security_joint_tv {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (ν_M κ : Measure (SessionKeys B)) [IsProbabilityMeasure ν_M] [IsProbabilityMeasure κ]
    {δ : ℝ} (hκ : probTvDist κ (uniformOn Set.univ) ≤ δ) (t : Fin N) :
    probTvDist ((ν_M.prod κ).map (sessionMsgAndHistory B hB t))
        ((ν_M.map fun m ↦ m t).prod (uniformOn (Set.univ : Set (CipherHistory B t)))) ≤ δ := by
  have : ∀ s : Fin N, Nonempty (KeySpace (B s)) := fun s ↦ nonempty_keySpace (hB s)
  have : Nonempty (SessionKeys B) := inferInstance
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (SessionKeys B))) :=
    isProb_uniformOn_univ _
  rw [← ideal_sessionMsgAndHistory_law B hB ν_M t]
  calc
    probTvDist ((ν_M.prod κ).map (sessionMsgAndHistory B hB t))
        ((ν_M.prod (uniformOn Set.univ)).map (sessionMsgAndHistory B hB t))
      ≤ probTvDist (ν_M.prod κ) (ν_M.prod (uniformOn Set.univ)) :=
          probTvDist_map_le _ _ Measurable.of_discrete
    _ = probTvDist κ (uniformOn Set.univ) := probTvDist_prod_left ν_M κ (uniformOn Set.univ)
    _ ≤ δ := hκ

/-- **Repaired Theorem (`thm:epsilon-security`, weighted posterior bound)**: weighting the
posterior deviation `|Pr[M_t = m | C_≤t = c] - Pr[M_t = m]|` by `Pr[C_≤t = c]` gives at most
`2 * δ * Pr[M_t = m] ≤ 2 * δ`. -/
theorem thm_epsilon_security_weighted_posterior {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (ν_M κ : Measure (SessionKeys B)) [IsProbabilityMeasure ν_M] [IsProbabilityMeasure κ]
    {δ : ℝ} (hκ : probTvDist κ (uniformOn Set.univ) ≤ δ) (t : Fin N)
    (m : KeySpace (B t)) (c : CipherHistory B t) :
    let P := ν_M.prod κ
    let Ec : Set (SessionKeys B × SessionKeys B) := {p | sessionCipherHistory B hB t p = c}
    let Em : Set (SessionKeys B × SessionKeys B) := {p | p.1 t = m}
    P.real Ec * |(P[|Ec]).real Em - P.real Em| ≤ 2 * δ * P.real Em ∧
      2 * δ * P.real Em ≤ 2 * δ := by
  intro P Ec Em
  have : ∀ s : Fin N, Nonempty (KeySpace (B s)) := fun s ↦ nonempty_keySpace (hB s)
  have : Nonempty (SessionKeys B) := inferInstance
  let U : Measure (SessionKeys B) := uniformOn Set.univ
  have : IsProbabilityMeasure U := isProb_uniformOn_univ _
  let P_id := ν_M.prod U
  have hδ0 : 0 ≤ δ := (probTvDist_nonneg κ U).trans hκ
  have h2 : 2 * δ * P.real Em ≤ 2 * δ := by
    have hle1 : P.real Em ≤ 1 := measureReal_le_one P Em
    nlinarith
  refine ⟨?_, h2⟩
  by_cases hEc0 : P.real Ec = 0
  · rw [hEc0, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) hδ0) measureReal_nonneg
  · have hEc_pos : 0 < P.real Ec := lt_of_le_of_ne measureReal_nonneg (Ne.symm hEc0)
    have hrew : P.real Ec * |(P[|Ec]).real Em - P.real Em| =
        |P.real (Em ∩ Ec) - P.real Ec * P.real Em| := by
      calc
        P.real Ec * |(P[|Ec]).real Em - P.real Em|
          = |P.real Ec| * |(P[|Ec]).real Em - P.real Em| := by rw [abs_of_pos hEc_pos]
        _ = |P.real Ec * ((P[|Ec]).real Em - P.real Em)| := (abs_mul _ _).symm
        _ = |P.real (Em ∩ Ec) - P.real Ec * P.real Em| := by
              rw [mul_sub, cond_real_mul_self P MeasurableSet.of_discrete
                MeasurableSet.of_discrete hEc0]
    rw [hrew]
    have hEm_eq (ρ : Measure (SessionKeys B)) [IsProbabilityMeasure ρ] :
        (ν_M.prod ρ).real Em = (ν_M.map fun x ↦ x t).real {m} := by
      have hset : Em = ({x : SessionKeys B | x t = m} : Set (SessionKeys B)) ×ˢ Set.univ := by
        ext ⟨x, y⟩; simp [Em]
      rw [hset, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
        map_real_apply ν_M Measurable.of_discrete (measurableSet_singleton m)]
      rfl
    have hPid_inter : P_id.real (Em ∩ Ec) = P.real Em * P_id.real Ec := by
      have h1 : P_id.real (Em ∩ Ec) =
          (P_id.map (sessionMsgAndHistory B hB t)).real {(m, c)} := by
        rw [map_real_apply P_id Measurable.of_discrete (measurableSet_singleton (m, c))]
        congr 1; ext p; simp [Em, Ec]
      have h2' : P_id.real Ec = (uniformOn (Set.univ : Set (CipherHistory B t))).real {c} := by
        have : IsProbabilityMeasure (ν_M.map fun x ↦ x t) := isProb_map Measurable.of_discrete
        have hmap : P_id.map (sessionCipherHistory B hB t) =
            uniformOn (Set.univ : Set (CipherHistory B t)) := by
          have hproj : Prod.snd ∘ sessionMsgAndHistory B hB t = sessionCipherHistory B hB t := rfl
          rw [← hproj, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
            ideal_sessionMsgAndHistory_law B hB ν_M t, Measure.map_snd_prod]
          simp
        rw [← hmap, map_real_apply P_id Measurable.of_discrete (measurableSet_singleton c)]; rfl
      rw [h1, ideal_sessionMsgAndHistory_law B hB ν_M t, ← Set.singleton_prod_singleton,
        measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, ← hEm_eq κ, ← h2']
    have hterm1 : |P.real (Em ∩ Ec) - P_id.real (Em ∩ Ec)| ≤ δ * P.real Em := by
      let mf : Finset (SessionKeys B) := Finset.univ.filter fun x ↦ x t = m
      have hsum_inter (ρ : Measure (SessionKeys B)) [IsProbabilityMeasure ρ] :
          (ν_M.prod ρ).real (Em ∩ Ec) =
            ∑ x ∈ mf, ν_M.real {x} * ρ.real {k | sessionCipherHistory B hB t (x, k) = c} := by
        have hset : Em ∩ Ec =
            ⋃ x ∈ mf, ({x} ×ˢ {k | sessionCipherHistory B hB t (x, k) = c}) := by
          ext ⟨x, k⟩; simp [Em, Ec, mf]
        rw [hset, measureReal_biUnion_finset]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def]
        · intro x _ y _ hxy
          simp only [Function.onFun, Set.disjoint_left]
          rintro ⟨z, _⟩ ⟨hzx, _⟩ ⟨hzy, _⟩
          exact hxy ((Set.mem_singleton_iff.mp hzx).symm.trans (Set.mem_singleton_iff.mp hzy))
        · intro _ _; exact MeasurableSet.of_discrete
      have hsum_mf : ∑ x ∈ mf, ν_M.real {x} = P.real Em := by
        rw [sum_measureReal_singleton mf, hEm_eq κ,
          map_real_apply ν_M Measurable.of_discrete (measurableSet_singleton m)]
        congr 1; ext x; simp [mf]
      rw [hsum_inter κ, hsum_inter U, ← Finset.sum_sub_distrib]
      calc
        |∑ x ∈ mf, (ν_M.real {x} * κ.real {k | sessionCipherHistory B hB t (x, k) = c} -
            ν_M.real {x} * U.real {k | sessionCipherHistory B hB t (x, k) = c})|
          ≤ ∑ x ∈ mf, |ν_M.real {x} * κ.real {k | sessionCipherHistory B hB t (x, k) = c} -
              ν_M.real {x} * U.real {k | sessionCipherHistory B hB t (x, k) = c}| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x ∈ mf, ν_M.real {x} *
              |κ.real {k | sessionCipherHistory B hB t (x, k) = c} -
                U.real {k | sessionCipherHistory B hB t (x, k) = c}| :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
        _ ≤ ∑ x ∈ mf, ν_M.real {x} * δ := Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left
                ((abs_measureReal_sub_le_probTvDist κ U MeasurableSet.of_discrete).trans hκ)
                measureReal_nonneg
        _ = δ * P.real Em := by rw [← Finset.sum_mul, hsum_mf, mul_comm]
    have hterm2 : |P_id.real Ec - P.real Ec| * P.real Em ≤ δ * P.real Em := by
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rw [abs_sub_comm]
      exact (abs_measureReal_sub_le_probTvDist P P_id MeasurableSet.of_discrete).trans
        ((probTvDist_prod_left ν_M κ U).le.trans hκ)
    have hsplit : P.real (Em ∩ Ec) - P.real Ec * P.real Em =
        (P.real (Em ∩ Ec) - P_id.real (Em ∩ Ec)) + (P_id.real Ec - P.real Ec) * P.real Em := by
      rw [hPid_inter]; ring
    rw [hsplit]
    calc
      |(P.real (Em ∩ Ec) - P_id.real (Em ∩ Ec)) + (P_id.real Ec - P.real Ec) * P.real Em|
        ≤ |P.real (Em ∩ Ec) - P_id.real (Em ∩ Ec)| + |(P_id.real Ec - P.real Ec) * P.real Em| :=
            abs_add_le _ _
      _ = |P.real (Em ∩ Ec) - P_id.real (Em ∩ Ec)| + |P_id.real Ec - P.real Ec| * P.real Em := by
            rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      _ ≤ δ * P.real Em + δ * P.real Em := add_le_add hterm1 hterm2
      _ = 2 * δ * P.real Em := by ring

/-- **Repaired Theorem (`thm:epsilon-security`, expected posterior TV distance)**: averaging the
posterior total variation distance of `M_t` given `C_≤t = c` over all ciphertext histories `c`
yields at most `2 * δ`. -/
theorem thm_epsilon_security_expected_posterior_tv {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (ν_M κ : Measure (SessionKeys B)) [IsProbabilityMeasure ν_M] [IsProbabilityMeasure κ]
    {δ : ℝ} (hκ : probTvDist κ (uniformOn Set.univ) ≤ δ) (t : Fin N) :
    let P := ν_M.prod κ
    ∑ c : CipherHistory B t,
      P.real {p | sessionCipherHistory B hB t p = c} *
        probTvDist ((P[|{p | sessionCipherHistory B hB t p = c}]).map fun p ↦ p.1 t)
          (P.map fun p ↦ p.1 t) ≤ 2 * δ := by
  intro P
  have : ∀ s : Fin N, Nonempty (KeySpace (B s)) := fun s ↦ nonempty_keySpace (hB s)
  have : Nonempty (SessionKeys B) := inferInstance
  let Q : Measure (KeySpace (B t) × CipherHistory B t) := P.map (sessionMsgAndHistory B hB t)
  let QM : Measure (KeySpace (B t)) := ν_M.map fun m ↦ m t
  let QC : Measure (CipherHistory B t) := P.map (sessionCipherHistory B hB t)
  let UC : Measure (CipherHistory B t) := uniformOn Set.univ
  have : IsProbabilityMeasure Q := isProb_map Measurable.of_discrete
  have : IsProbabilityMeasure QM := isProb_map Measurable.of_discrete
  have : IsProbabilityMeasure QC := isProb_map Measurable.of_discrete
  have : IsProbabilityMeasure UC := isProb_uniformOn_univ _
  have hPM : P.map (fun p ↦ p.1 t) = QM := by
    have hcomp : (fun p : SessionKeys B × SessionKeys B ↦ p.1 t) = (fun m ↦ m t) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_fst_prod]
    simp [QM]
  have hterm (c : CipherHistory B t) :
      P.real {p | sessionCipherHistory B hB t p = c} *
        probTvDist ((P[|{p | sessionCipherHistory B hB t p = c}]).map fun p ↦ p.1 t)
          (P.map fun p ↦ p.1 t) =
      (1 / 2 : ℝ) * ∑ m : KeySpace (B t), |Q.real {(m, c)} - (QM.prod QC).real {(m, c)}| := by
    let Ec : Set (SessionKeys B × SessionKeys B) := {p | sessionCipherHistory B hB t p = c}
    have hQCc : QC.real {c} = P.real Ec := by
      rw [map_real_apply P Measurable.of_discrete (measurableSet_singleton c)]; rfl
    have hprod_mc (m : KeySpace (B t)) :
        (QM.prod QC).real {(m, c)} = QM.real {m} * P.real Ec := by
      rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, hQCc]
    have hQ_mc (m : KeySpace (B t)) : Q.real {(m, c)} = P.real ({p | p.1 t = m} ∩ Ec) := by
      rw [map_real_apply P Measurable.of_discrete (measurableSet_singleton (m, c))]
      congr 1; ext p; simp [Ec]
    by_cases hEc0 : P.real Ec = 0
    · rw [hEc0, zero_mul]
      symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hprod_mc m, hEc0, mul_zero, sub_zero, hQ_mc m]
      have h0 : P.real ({p | p.1 t = m} ∩ Ec) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hEc0) measureReal_nonneg
      rw [h0, abs_zero]
    · have hEc_pos : 0 < P.real Ec := lt_of_le_of_ne measureReal_nonneg (Ne.symm hEc0)
      have hEc_ne : P Ec ≠ 0 := fun h0 ↦ hEc0 (by simp [measureReal_def, h0])
      have : IsProbabilityMeasure (P[|Ec]) := cond_isProbabilityMeasure hEc_ne
      have : IsProbabilityMeasure ((P[|Ec]).map fun p ↦ p.1 t) :=
        isProb_map Measurable.of_discrete
      rw [hPM, InformationTheory.probTvDist_eq_half_sum_abs, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_real_apply (P[|Ec]) Measurable.of_discrete (measurableSet_singleton m)]
      calc
        P.real Ec * |(P[|Ec]).real {p | p.1 t = m} - QM.real {m}|
          = |P.real Ec| * |(P[|Ec]).real {p | p.1 t = m} - QM.real {m}| := by
              rw [abs_of_pos hEc_pos]
        _ = |P.real Ec * ((P[|Ec]).real {p | p.1 t = m} - QM.real {m})| := (abs_mul _ _).symm
        _ = |Q.real {(m, c)} - (QM.prod QC).real {(m, c)}| := by
              rw [mul_sub, cond_real_mul_self P MeasurableSet.of_discrete
                MeasurableSet.of_discrete hEc0, hQ_mc m, hprod_mc m, mul_comm (P.real Ec)]
  have hsum_eq : (∑ c : CipherHistory B t,
      P.real {p | sessionCipherHistory B hB t p = c} *
        probTvDist ((P[|{p | sessionCipherHistory B hB t p = c}]).map fun p ↦ p.1 t)
          (P.map fun p ↦ p.1 t)) = probTvDist Q (QM.prod QC) := by
    simp_rw [hterm]
    rw [← Finset.mul_sum, InformationTheory.probTvDist_eq_half_sum_abs,
      Fintype.sum_prod_type_right]
  rw [hsum_eq]
  have hQ_UC : probTvDist Q (QM.prod UC) ≤ δ := thm_epsilon_security_joint_tv B hB ν_M κ hκ t
  have hUC_QC : probTvDist UC QC ≤ δ := by
    rw [probTvDist_comm]
    have hQC_eq : QC = Q.map Prod.snd := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
    have hUC_eq : UC = (QM.prod UC).map Prod.snd := by rw [Measure.map_snd_prod]; simp
    rw [hQC_eq, hUC_eq]
    exact (probTvDist_map_le Q (QM.prod UC) Measurable.of_discrete).trans hQ_UC
  calc
    probTvDist Q (QM.prod QC)
      ≤ probTvDist Q (QM.prod UC) + probTvDist (QM.prod UC) (QM.prod QC) :=
          probTvDist_triangle Q (QM.prod UC) (QM.prod QC)
    _ = probTvDist Q (QM.prod UC) + probTvDist UC QC := by rw [probTvDist_prod_left QM UC QC]
    _ ≤ δ + δ := add_le_add hQ_UC hUC_QC
    _ = 2 * δ := by ring

/-- **Repaired Theorem (`thm:epsilon-security`, fixed-message ciphertext uniformity)**: for any
fixed message tuple `m`, the ciphertext history `(C_0, ..., C_t)` is `δ`-close to uniform. -/
theorem thm_epsilon_security_ciphertext_given_fixed_msg {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (κ : Measure (SessionKeys B)) [IsProbabilityMeasure κ]
    {δ : ℝ} (hκ : probTvDist κ (uniformOn Set.univ) ≤ δ) (t : Fin N) (m : SessionKeys B) :
    probTvDist (κ.map fun k ↦ sessionCipherHistory B hB t (m, k))
      (uniformOn (Set.univ : Set (CipherHistory B t))) ≤ δ := by
  have : ∀ s : Fin N, Nonempty (KeySpace (B s)) := fun s ↦ nonempty_keySpace (hB s)
  have : Nonempty (SessionKeys B) := inferInstance
  let U : Measure (SessionKeys B) := uniformOn Set.univ
  have : IsProbabilityMeasure U := isProb_uniformOn_univ _
  have hU_map : U.map (fun k ↦ sessionCipherHistory B hB t (m, k)) =
      uniformOn (Set.univ : Set (CipherHistory B t)) := by
    let e : SessionKeys B ≃ SessionKeys B :=
      Equiv.piCongrRight fun s ↦ mrOtpEncryptEquivLeft (B s) (hB s) (m s)
    have hcomp : (fun c : SessionKeys B ↦ (fun s : {s : Fin N // s ≤ t} ↦ c s.1)) ∘ e =
        (fun k ↦ sessionCipherHistory B hB t (m, k)) := by funext k s; simp [e]
    rw [← hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Equiv.map_uniformOn_univ e, map_restrict_uniformOn_sessionKeys B hB t]
  rw [← hU_map]
  exact (probTvDist_map_le κ U Measurable.of_discrete).trans hκ

/-- **Repaired Theorem (`thm:epsilon-security`, ciphertext-given-message TV bound)**: conditioned
on any session-`t` message `M_t = m` of positive probability, the ciphertext history
`(C_0, ..., C_t)` is `δ`-close to uniform in total variation. -/
theorem thm_epsilon_security_ciphertext_given_msg {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (ν_M κ : Measure (SessionKeys B)) [IsProbabilityMeasure ν_M] [IsProbabilityMeasure κ]
    {δ : ℝ} (hκ : probTvDist κ (uniformOn Set.univ) ≤ δ) (t : Fin N) (m : KeySpace (B t))
    (hm : (ν_M.prod κ) {p | p.1 t = m} ≠ 0) :
    probTvDist (((ν_M.prod κ)[|{p | p.1 t = m}]).map (sessionCipherHistory B hB t))
      (uniformOn (Set.univ : Set (CipherHistory B t))) ≤ δ := by
  have : ∀ s : Fin N, Nonempty (KeySpace (B s)) := fun s ↦ nonempty_keySpace (hB s)
  have : Nonempty (SessionKeys B) := inferInstance
  let Am : Set (SessionKeys B) := {x | x t = m}
  have hset : {p : SessionKeys B × SessionKeys B | p.1 t = m} = Am ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp [Am]
  have hAm_ne : ν_M Am ≠ 0 := fun h0 ↦ hm (by rw [hset, Measure.prod_prod, h0, zero_mul])
  have : IsProbabilityMeasure (ν_M[|Am]) := cond_isProbabilityMeasure hAm_ne
  have hcond_prod : (ν_M.prod κ)[|{p | p.1 t = m}] = (ν_M[|Am]).prod κ := by
    refine Measure.ext_of_singleton fun ⟨x, k⟩ ↦ ?_
    have hinter : (Am ×ˢ Set.univ) ∩ ({x} ×ˢ {k}) = (Am ∩ {x}) ×ˢ {k} := by
      ext ⟨a, b⟩; simp [and_assoc]
    rw [hset, cond_apply MeasurableSet.of_discrete, ← Set.singleton_prod_singleton,
      hinter, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      cond_apply MeasurableSet.of_discrete, measure_univ, mul_one, mul_assoc]
  rw [hcond_prod]
  have hjoint := thm_epsilon_security_joint_tv B hB (ν_M[|Am]) κ hκ t
  have : IsProbabilityMeasure (((ν_M[|Am]).prod κ).map (sessionMsgAndHistory B hB t)) :=
    isProb_map Measurable.of_discrete
  have : IsProbabilityMeasure ((ν_M[|Am]).map fun x ↦ x t) := isProb_map Measurable.of_discrete
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (CipherHistory B t))) :=
    isProb_uniformOn_univ _
  have hlhs : ((ν_M[|Am]).prod κ).map (sessionCipherHistory B hB t) =
      (((ν_M[|Am]).prod κ).map (sessionMsgAndHistory B hB t)).map Prod.snd := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have hrhs : uniformOn (Set.univ : Set (CipherHistory B t)) =
      (((ν_M[|Am]).map fun x ↦ x t).prod
        (uniformOn (Set.univ : Set (CipherHistory B t)))).map Prod.snd := by
    rw [Measure.map_snd_prod]; simp
  rw [hlhs, hrhs]
  exact (probTvDist_map_le _ _ Measurable.of_discrete).trans hjoint

/-- **Repaired Theorem (`thm:epsilon-security`, posterior deviation scaled by ciphertext
probability)**: whenever `0 < Pr[C_≤t = c]`, the pointwise posterior shift is bounded by
`2 * δ * Pr[M_t = m] / Pr[C_≤t = c] ≤ 2 * δ / Pr[C_≤t = c]`. -/
theorem thm_epsilon_security_posterior_div_prob {N : ℕ} {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (ν_M κ : Measure (SessionKeys B)) [IsProbabilityMeasure ν_M] [IsProbabilityMeasure κ]
    {δ : ℝ} (hκ : probTvDist κ (uniformOn Set.univ) ≤ δ) (t : Fin N)
    (m : KeySpace (B t)) (c : CipherHistory B t)
    (hc : 0 < (ν_M.prod κ).real {p | sessionCipherHistory B hB t p = c}) :
    let P := ν_M.prod κ
    let Ec : Set (SessionKeys B × SessionKeys B) := {p | sessionCipherHistory B hB t p = c}
    let Em : Set (SessionKeys B × SessionKeys B) := {p | p.1 t = m}
    |(P[|Ec]).real Em - P.real Em| ≤ 2 * δ * P.real Em / P.real Ec ∧
      2 * δ * P.real Em / P.real Ec ≤ 2 * δ / P.real Ec := by
  intro P Ec Em
  have hw := thm_epsilon_security_weighted_posterior B hB ν_M κ hκ t m c
  exact ⟨(le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hw.1),
    div_le_div_of_nonneg_right hw.2 hc.le⟩

/-- **End-to-end `ε`-security from independent non-ideal QKD blocks**: combining
`prop_epsilon_multisession_repaired` with the repaired MR-OTP security bounds yields the joint,
weighted, and expected posterior guarantees with `δ = 2 * N * ε`. -/
theorem thm_epsilon_security_from_qkd {N : ℕ} (hN : 0 < N) {L : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (L t) → ℕ) (hB : ∀ t i, 0 < B t i)
    (μ : ∀ t : Fin N, Measure (Fin (2 ^ Nat.clog 2 (radixProd (B t)))))
    [∀ t, IsProbabilityMeasure (μ t)]
    {ε : ℝ} (hε : ∀ t, probTvDist (μ t) (uniformOn Set.univ) ≤ ε)
    (hacc : ∀ t, μ t (qkdAcceptSet (B t)) ≠ 0)
    (ν_M : Measure (SessionKeys B)) [IsProbabilityMeasure ν_M] (t : Fin N) :
    let κ : Measure (SessionKeys B) := Measure.pi fun s ↦ extractedKeyLaw (B s) (hB s) (μ s)
    let P := ν_M.prod κ
    probTvDist (P.map (sessionMsgAndHistory B hB t))
        ((ν_M.map fun m ↦ m t).prod (uniformOn (Set.univ : Set (CipherHistory B t)))) ≤
        2 * (N : ℝ) * ε ∧
      (∀ m c, P.real {p | sessionCipherHistory B hB t p = c} *
        |(P[|{p | sessionCipherHistory B hB t p = c}]).real {p | p.1 t = m} -
          P.real {p | p.1 t = m}| ≤ 4 * (N : ℝ) * ε) ∧
      (∑ c : CipherHistory B t, P.real {p | sessionCipherHistory B hB t p = c} *
        probTvDist ((P[|{p | sessionCipherHistory B hB t p = c}]).map fun p ↦ p.1 t)
          (P.map fun p ↦ p.1 t) ≤ 4 * (N : ℝ) * ε) := by
  intro κ P
  have : ∀ s : Fin N, IsProbabilityMeasure (extractedKeyLaw (B s) (hB s) (μ s)) := fun s ↦ by
    have : IsProbabilityMeasure ((μ s)[|qkdAcceptSet (B s)]) := cond_isProbabilityMeasure (hacc s)
    rw [extractedKeyLaw_def]; exact isProb_map Measurable.of_discrete
  have hmulti := prop_epsilon_multisession_repaired hN B hB μ hε hacc
  have hκ : probTvDist κ (uniformOn Set.univ) ≤ 2 * (N : ℝ) * ε := by
    rw [← uniformOn_univ_pi_keySpace B hB]
    exact hmulti.1.trans (hmulti.2.1.trans hmulti.2.2)
  refine ⟨thm_epsilon_security_joint_tv B hB ν_M κ hκ t, fun m c ↦ ?_, ?_⟩
  · have hw := thm_epsilon_security_weighted_posterior B hB ν_M κ hκ t m c
    exact (hw.1.trans hw.2).trans_eq (by ring)
  · exact (thm_epsilon_security_expected_posterior_tv B hB ν_M κ hκ t).trans_eq (by ring)

/-- **Remark (Parameter setting)**: for `N ≥ 1` sessions and target security `δ`, setting
`ε ≤ δ / (2 * N)` guarantees `2 * N * ε ≤ δ`; in particular, for `N = 1000` and `δ = 2 ^ (-64)`,
`ε = 2 ^ (-75)` satisfies `ε ≤ δ / (2 * 1000)` and `2 * 1000 * ε ≤ δ`. -/
theorem rem_parameter_setting :
    (∀ {N : ℕ} {δ ε : ℝ}, 1 ≤ N → ε ≤ δ / (2 * (N : ℝ)) → 2 * (N : ℝ) * ε ≤ δ) ∧
      ((2 : ℝ) ^ (-75 : ℤ) ≤ (2 : ℝ) ^ (-64 : ℤ) / (2 * (1000 : ℝ)) ∧
        2 * (1000 : ℝ) * (2 : ℝ) ^ (-75 : ℤ) ≤ (2 : ℝ) ^ (-64 : ℤ)) := by
  have hgen : ∀ {N : ℕ} {δ ε : ℝ}, 1 ≤ N → ε ≤ δ / (2 * (N : ℝ)) → 2 * (N : ℝ) * ε ≤ δ := by
    intro N δ ε hN hε
    have hpos : (0 : ℝ) < 2 * (N : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      positivity
    rwa [le_div_iff₀ hpos, mul_comm] at hε
  have hnum : (2 : ℝ) ^ (-75 : ℤ) ≤ (2 : ℝ) ^ (-64 : ℤ) / (2 * (1000 : ℝ)) := by norm_num
  exact ⟨hgen, hnum, hgen (by norm_num) hnum⟩

end

end Papers.arxiv_2606_18526
