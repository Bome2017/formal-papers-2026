module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_04600.Defs

import PaperLib.InformationTheory.DifferentialPrivacy.Replicability
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Coupled-Environment KL Bound and Fixed-Budget Private Lower Bound

This module develops, under standard Lean axioms, the coupled-environment construction,
group-privacy Kullback--Leibler transportation inequality, finite-horizon data-processing bound,
unique-best-arm density perturbation, and asymptotic fixed-budget error-exponent lower bound from
`arXiv:2610.04600v1`.

## Main declarations

- `Papers.arxiv_2610_04600.AugHistory`, `Papers.arxiv_2610_04600.armMaxCoupling`,
  `Papers.arxiv_2610_04600.coupledEnvProb`, `Papers.arxiv_2610_04600.auxEnvProb`,
  `Papers.arxiv_2610_04600.isProbDist_coupledEnvProb`,
  `Papers.arxiv_2610_04600.isProbDist_auxEnvProb`.
- `Papers.arxiv_2610_04600.expectedAllocation`,
  `Papers.arxiv_2610_04600.isProbDist_expectedAllocation`,
  `Papers.arxiv_2610_04600.auxEnvProb_pos_and_log_div_le_of_coupledEnvProb_pos`,
  `Papers.arxiv_2610_04600.sum_coupledEnvProb_stepCost_eq`,
  `Papers.arxiv_2610_04600.klDiv_interactionMeasure_ne_top`,
  `Papers.arxiv_2610_04600.toReal_klDiv_interactionMeasure_le`.
- `Papers.arxiv_2610_04600.interactionMeasure_real_pos_of_pos`,
  `Papers.arxiv_2610_04600.neg_log_errorProb_le`,
  `Papers.arxiv_2610_04600.exists_hasUniqueBestArm_mem_altSet_privDiv_le`,
  `Papers.arxiv_2610_04600.isCoboundedUnder_neg_div_log_errorProb`,
  `Papers.arxiv_2610_04600.isBoundedUnder_neg_div_log_errorProb`,
  `Papers.arxiv_2610_04600.lowerBound_of_tendsto_expectedAllocation`,
  `Papers.arxiv_2610_04600.lowerBound`.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Appendix/lower_bound_proof.tex`, lines 11–153: `AugHistory`,
  `armMaxCoupling`, `coupledEnvProb`, `auxEnvProb`, `sum_coupledEnvProb_eq_interactionProb`,
  `isProbDist_coupledEnvProb`, `sum_auxEnvProb_eq_interactionProb`, `isProbDist_auxEnvProb`.
- `Appendix/lower_bound_proof.tex`, lines 154–320:
  `expectedAllocation`, `isProbDist_expectedAllocation`,
  `auxEnvProb_pos_and_log_div_le_of_coupledEnvProb_pos`, `sum_coupledEnvProb_stepCost_eq`,
  `klDiv_interactionMeasure_ne_top`, `toReal_klDiv_interactionMeasure_le`.
- `Sections/lower_bound.tex`, lines 28–50,
  and `Appendix/lower_bound_proof.tex`, lines 322–415:
  `interactionMeasure_real_pos_of_pos`, `neg_log_errorProb_le`,
  `exists_hasUniqueBestArm_mem_altSet_privDiv_le`,
  `isCoboundedUnder_neg_div_log_errorProb`, `isBoundedUnder_neg_div_log_errorProb`,
  `lowerBound_of_tendsto_expectedAllocation`, `lowerBound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Coupled Environment and Auxiliary Joint Distribution -/

/-- Augmented interaction history `(tr, r', r'')` consisting of a bandit transcript and two paired
sequential reward vectors in `{0, 1}^T`. -/
abbrev AugHistory (K T : ℕ) := Transcript K T × (Fin T → Bool) × (Fin T → Bool)

/-- Arm-wise maximal total-variation coupling between `Ber(θ'_a)` and `Ber(θ''_a)`. -/
noncomputable def armMaxCoupling {K : ℕ} (θ' θ'' : Fin K → ℝ) (a : Fin K) : Bool × Bool → ℝ :=
  InformationTheory.maximalCoupling (bernoulliArmProb (θ' a)) (bernoulliArmProb (θ'' a))

lemma armMaxCoupling_def {K : ℕ} (θ' θ'' : Fin K → ℝ) (a : Fin K) :
    armMaxCoupling θ' θ'' a =
      InformationTheory.maximalCoupling (bernoulliArmProb (θ' a)) (bernoulliArmProb (θ'' a)) := rfl

private lemma finTvDist_bernoulliArmProb_eq (p q : ℝ) :
    finTvDist (bernoulliArmProb p) (bernoulliArmProb q) = |p - q| := by
  rw [finTvDist_apply, Fintype.sum_bool, bernoulliArmProb_true, bernoulliArmProb_true,
    bernoulliArmProb_false, bernoulliArmProb_false]
  have hsub : (1 - p) - (1 - q) = -(p - q) := by ring
  rw [hsub, abs_neg]
  linarith

/-- Pointwise nonnegativity of `armMaxCoupling θ' θ'' a` for `θ', θ'' ∈ [0, 1]^K`. -/
lemma armMaxCoupling_nonneg {K : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : ∀ a, θ' a ∈ Set.Icc (0 : ℝ) 1) (hθ'' : ∀ a, θ'' a ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin K) (p : Bool × Bool) : 0 ≤ armMaxCoupling θ' θ'' a p :=
  InformationTheory.maximalCoupling_nonneg
    (isProbDist_bernoulliArmProb (hθ' a)) (isProbDist_bernoulliArmProb (hθ'' a)) p

/-- First-marginal identity of `armMaxCoupling θ' θ'' a`. -/
lemma sum_armMaxCoupling_snd {K : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : ∀ a, θ' a ∈ Set.Icc (0 : ℝ) 1) (hθ'' : ∀ a, θ'' a ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin K) (b₁ : Bool) :
    ∑ b₂ : Bool, armMaxCoupling θ' θ'' a (b₁, b₂) = bernoulliArmProb (θ' a) b₁ :=
  InformationTheory.sum_maximalCoupling_snd
    (isProbDist_bernoulliArmProb (hθ' a)) (isProbDist_bernoulliArmProb (hθ'' a)) b₁

/-- Second-marginal identity of `armMaxCoupling θ' θ'' a`. -/
lemma sum_armMaxCoupling_fst {K : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : ∀ a, θ' a ∈ Set.Icc (0 : ℝ) 1) (hθ'' : ∀ a, θ'' a ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin K) (b₂ : Bool) :
    ∑ b₁ : Bool, armMaxCoupling θ' θ'' a (b₁, b₂) = bernoulliArmProb (θ'' a) b₂ :=
  InformationTheory.sum_maximalCoupling_fst
    (isProbDist_bernoulliArmProb (hθ' a)) (isProbDist_bernoulliArmProb (hθ'' a)) b₂

/-- Disagreement probability of `armMaxCoupling θ' θ'' a` equals `|θ'_a - θ''_a|`. -/
theorem sum_armMaxCoupling_ne {K : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : ∀ a, θ' a ∈ Set.Icc (0 : ℝ) 1) (hθ'' : ∀ a, θ'' a ∈ Set.Icc (0 : ℝ) 1) (a : Fin K) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, if b₁ ≠ b₂ then armMaxCoupling θ' θ'' a (b₁, b₂) else 0) =
      |θ' a - θ'' a| := by
  have hdis := InformationTheory.couplingDisagreementProb_maximalCoupling
    (isProbDist_bernoulliArmProb (hθ' a)) (isProbDist_bernoulliArmProb (hθ'' a))
  rw [← finTvDist_bernoulliArmProb_eq (θ' a) (θ'' a), ← hdis,
    InformationTheory.couplingDisagreementProb_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  by_cases h : b₁ = b₂ <;> simp [h, armMaxCoupling_def]

/-- Coupled-environment probability mass `p_{γ, π}` on `AugHistory K T`. -/
noncomputable def coupledEnvProb {K T : ℕ} (θ' θ'' : Fin K → ℝ) (π : Policy K T)
    (h : AugHistory K T) : ℝ :=
  (π.seqKernel h.2.1 h.1).toReal *
    ∏ t : Fin T, armMaxCoupling θ' θ'' (h.1.1 t) (h.2.1 t, h.2.2 t)

lemma coupledEnvProb_def {K T : ℕ} (θ' θ'' : Fin K → ℝ) (π : Policy K T) (h : AugHistory K T) :
    coupledEnvProb θ' θ'' π h =
      (π.seqKernel h.2.1 h.1).toReal *
        ∏ t : Fin T, armMaxCoupling θ' θ'' (h.1.1 t) (h.2.1 t, h.2.2 t) := rfl

/-- Auxiliary joint probability mass `q_{γ, π}` on `AugHistory K T` comparing `θ''` to `θ_star`. -/
noncomputable def auxEnvProb {K T : ℕ} (θ' θ'' θ_star : Fin K → ℝ) (π : Policy K T)
    (h : AugHistory K T) : ℝ :=
  (π.seqKernel h.2.2 h.1).toReal * (seqRewardProb θ_star h.1.1 h.2.2 /
    seqRewardProb θ'' h.1.1 h.2.2) *
    ∏ t : Fin T, armMaxCoupling θ' θ'' (h.1.1 t) (h.2.1 t, h.2.2 t)

lemma auxEnvProb_def {K T : ℕ} (θ' θ'' θ_star : Fin K → ℝ) (π : Policy K T) (h : AugHistory K T) :
    auxEnvProb θ' θ'' θ_star π h =
      (π.seqKernel h.2.2 h.1).toReal * (seqRewardProb θ_star h.1.1 h.2.2 /
        seqRewardProb θ'' h.1.1 h.2.2) *
        ∏ t : Fin T, armMaxCoupling θ' θ'' (h.1.1 t) (h.2.1 t, h.2.2 t) := rfl

/-- For `θ ∈ (0, 1)^K`, every sequential reward realization has strictly positive probability. -/
lemma seqRewardProb_pos {K T : ℕ} {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K)
    (A : Fin T → Fin K) (x : Fin T → Bool) : 0 < seqRewardProb θ A x := by
  rw [seqRewardProb_def]
  refine Finset.prod_pos fun s _ ↦ ?_
  obtain ⟨h0, h1⟩ := mem_paramSpace_iff.mp hθ (A s)
  cases x s <;> simp [h0, sub_pos.mpr h1]

private lemma sum_prod_armMaxCoupling_snd {K T : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : ∀ a, θ' a ∈ Set.Icc (0 : ℝ) 1) (hθ'' : ∀ a, θ'' a ∈ Set.Icc (0 : ℝ) 1)
    (A : Fin T → Fin K) (r' : Fin T → Bool) :
    (∑ r'' : Fin T → Bool, ∏ t : Fin T, armMaxCoupling θ' θ'' (A t) (r' t, r'' t)) =
      seqRewardProb θ' A r' := by
  rw [← Fintype.prod_sum (f := fun t b₂ ↦ armMaxCoupling θ' θ'' (A t) (r' t, b₂)),
    seqRewardProb_def]
  exact Finset.prod_congr rfl fun t _ ↦ sum_armMaxCoupling_snd hθ' hθ'' (A t) (r' t)

private lemma sum_prod_armMaxCoupling_fst {K T : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : ∀ a, θ' a ∈ Set.Icc (0 : ℝ) 1) (hθ'' : ∀ a, θ'' a ∈ Set.Icc (0 : ℝ) 1)
    (A : Fin T → Fin K) (r'' : Fin T → Bool) :
    (∑ r' : Fin T → Bool, ∏ t : Fin T, armMaxCoupling θ' θ'' (A t) (r' t, r'' t)) =
      seqRewardProb θ'' A r'' := by
  rw [← Fintype.prod_sum (f := fun t b₁ ↦ armMaxCoupling θ' θ'' (A t) (b₁, r'' t)),
    seqRewardProb_def]
  exact Finset.prod_congr rfl fun t _ ↦ sum_armMaxCoupling_fst hθ' hθ'' (A t) (r'' t)

/-- Marginalizing `(r', r'')` out of `coupledEnvProb θ' θ'' π` recovers `π.interactionProb θ'`. -/
theorem sum_coupledEnvProb_eq_interactionProb {K T : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : θ' ∈ paramSpace K) (hθ'' : θ'' ∈ paramSpace K) (π : Policy K T)
    (tr : Transcript K T) :
    (∑ r' : Fin T → Bool, ∑ r'' : Fin T → Bool, coupledEnvProb θ' θ'' π (tr, r', r'')) =
      π.interactionProb θ' tr := by
  simp_rw [coupledEnvProb_def, ← Finset.mul_sum,
    sum_prod_armMaxCoupling_snd (mem_Icc_of_mem_paramSpace hθ') (mem_Icc_of_mem_paramSpace hθ''),
    mul_comm, Policy.interactionProb_def]

/-- For `θ', θ'' ∈ (0, 1)^K`, `coupledEnvProb θ' θ'' π` is a probability distribution on
`AugHistory K T`. -/
theorem isProbDist_coupledEnvProb {K T : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : θ' ∈ paramSpace K) (hθ'' : θ'' ∈ paramSpace K) (π : Policy K T) :
    IsProbDist (coupledEnvProb θ' θ'' π) := by
  refine isProbDist_iff.mpr ⟨fun h ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.prod_nonneg fun t _ ↦ armMaxCoupling_nonneg (mem_Icc_of_mem_paramSpace hθ')
      (mem_Icc_of_mem_paramSpace hθ'') (h.1.1 t) (h.2.1 t, h.2.2 t)), ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ tr : Transcript K T,
      (∑ p : (Fin T → Bool) × (Fin T → Bool), coupledEnvProb θ' θ'' π (tr, p)) =
        π.interactionProb θ' tr := fun tr ↦ by
    rw [Fintype.sum_prod_type, sum_coupledEnvProb_eq_interactionProb hθ' hθ'' π tr]
  simp_rw [hrow]
  exact π.sum_interactionProb_eq_one θ'

/-- Marginalizing `(r', r'')` out of `auxEnvProb θ' θ'' θ_star π` recovers
`π.interactionProb θ_star`. -/
theorem sum_auxEnvProb_eq_interactionProb {K T : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : θ' ∈ paramSpace K) (hθ'' : θ'' ∈ paramSpace K) (θ_star : Fin K → ℝ)
    (π : Policy K T) (tr : Transcript K T) :
    (∑ r' : Fin T → Bool, ∑ r'' : Fin T → Bool, auxEnvProb θ' θ'' θ_star π (tr, r', r'')) =
      π.interactionProb θ_star tr := by
  rw [Finset.sum_comm]
  simp_rw [auxEnvProb_def, ← Finset.mul_sum,
    sum_prod_armMaxCoupling_fst (mem_Icc_of_mem_paramSpace hθ') (mem_Icc_of_mem_paramSpace hθ'')]
  rw [Policy.interactionProb_def]
  refine Finset.sum_congr rfl fun r'' _ ↦ ?_
  have hne : seqRewardProb θ'' tr.1 r'' ≠ 0 := (seqRewardProb_pos hθ'' tr.1 r'').ne'
  rw [mul_assoc, div_mul_cancel₀ _ hne, mul_comm]

/-- For `θ', θ'', θ_star ∈ (0, 1)^K`, `auxEnvProb θ' θ'' θ_star π` is a probability distribution
on `AugHistory K T`. -/
theorem isProbDist_auxEnvProb {K T : ℕ} {θ' θ'' θ_star : Fin K → ℝ}
    (hθ' : θ' ∈ paramSpace K) (hθ'' : θ'' ∈ paramSpace K) (hθ_star : θ_star ∈ paramSpace K)
    (π : Policy K T) : IsProbDist (auxEnvProb θ' θ'' θ_star π) := by
  refine isProbDist_iff.mpr ⟨fun h ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (seqRewardProb_pos hθ_star h.1.1 h.2.2).le
      (seqRewardProb_pos hθ'' h.1.1 h.2.2).le))
    (Finset.prod_nonneg fun t _ ↦ armMaxCoupling_nonneg (mem_Icc_of_mem_paramSpace hθ')
      (mem_Icc_of_mem_paramSpace hθ'') (h.1.1 t) (h.2.1 t, h.2.2 t)), ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ tr : Transcript K T,
      (∑ p : (Fin T → Bool) × (Fin T → Bool), auxEnvProb θ' θ'' θ_star π (tr, p)) =
        π.interactionProb θ_star tr := fun tr ↦ by
    rw [Fintype.sum_prod_type, sum_auxEnvProb_eq_interactionProb hθ' hθ'' θ_star π tr]
  simp_rw [hrow]
  exact π.sum_interactionProb_eq_one θ_star

/-! ### 2. KL Contraction and Group-Privacy Transportation Bound -/

/-- Expected empirical arm-pull allocation `𝔼_{θ, π}[N_{a, T} / T]` over horizon `T`. -/
noncomputable def expectedAllocation {K T : ℕ} (θ : Fin K → ℝ) (π : Policy K T) (a : Fin K) : ℝ :=
  ∑ tr : Transcript K T, π.interactionProb θ tr * ((armPullCount tr.1 a T : ℝ) / (T : ℝ))

lemma expectedAllocation_def {K T : ℕ} (θ : Fin K → ℝ) (π : Policy K T) (a : Fin K) :
    expectedAllocation θ π a =
      ∑ tr : Transcript K T, π.interactionProb θ tr * ((armPullCount tr.1 a T : ℝ) / (T : ℝ)) :=
  rfl

/-- For `T ≥ 1` and `θ ∈ (0, 1)^K`, `expectedAllocation θ π` lies in the probability simplex. -/
theorem isProbDist_expectedAllocation {K T : ℕ} (hT : 1 ≤ T) {θ : Fin K → ℝ}
    (hθ : θ ∈ paramSpace K) (π : Policy K T) : IsProbDist (expectedAllocation θ π) := by
  have hT_pos : (0 : ℝ) < T :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT))
  refine isProbDist_iff.mpr ⟨fun a ↦ Finset.sum_nonneg fun tr _ ↦ mul_nonneg
    ((π.isProbDist_interactionProb (mem_Icc_of_mem_paramSpace hθ)).nonneg tr)
    (div_nonneg (Nat.cast_nonneg _) hT_pos.le), ?_⟩
  simp_rw [expectedAllocation_def]
  rw [Finset.sum_comm]
  have hrow : ∀ tr : Transcript K T,
      (∑ a : Fin K, π.interactionProb θ tr * ((armPullCount tr.1 a T : ℝ) / (T : ℝ))) =
        π.interactionProb θ tr := fun tr ↦ by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, sum_armPullCount_full,
      div_self hT_pos.ne', mul_one]
  simp_rw [hrow]
  exact π.sum_interactionProb_eq_one θ

/-- On the support of `coupledEnvProb`, an `ε`-DP policy guarantees `0 < auxEnvProb` and bounds
the log-likelihood ratio via sequential group privacy. -/
theorem auxEnvProb_pos_and_log_div_le_of_coupledEnvProb_pos {K T : ℕ} {π : Policy K T} {ε : ℝ}
    (hDP : π.IsEpsDP ε) {θ' θ'' θ_star : Fin K → ℝ} (hθ' : θ' ∈ paramSpace K)
    (hθ'' : θ'' ∈ paramSpace K) (hθ_star : θ_star ∈ paramSpace K) {h : AugHistory K T}
    (hp : 0 < coupledEnvProb θ' θ'' π h) :
    0 < auxEnvProb θ' θ'' θ_star π h ∧
      Real.log (coupledEnvProb θ' θ'' π h / auxEnvProb θ' θ'' θ_star π h) ≤
        ε * (hammingDist h.2.1 h.2.2 : ℝ) + ∑ t : Fin T,
          Real.log (bernoulliArmProb (θ'' (h.1.1 t)) (h.2.2 t) /
            bernoulliArmProb (θ_star (h.1.1 t)) (h.2.2 t)) := by
  let c := ∏ t : Fin T, armMaxCoupling θ' θ'' (h.1.1 t) (h.2.1 t, h.2.2 t)
  have hc_nn : 0 ≤ c := Finset.prod_nonneg fun t _ ↦
    armMaxCoupling_nonneg (mem_Icc_of_mem_paramSpace hθ') (mem_Icc_of_mem_paramSpace hθ'')
      (h.1.1 t) (h.2.1 t, h.2.2 t)
  have hker₁_nn : 0 ≤ (π.seqKernel h.2.1 h.1).toReal := ENNReal.toReal_nonneg
  have hc_pos : 0 < c := by
    by_contra hc0
    have hc_eq : c = 0 := le_antisymm (not_lt.mp hc0) hc_nn
    simp [coupledEnvProb_def, c, hc_eq] at hp
  have hker₁_pos : 0 < (π.seqKernel h.2.1 h.1).toReal := by
    by_contra hk0
    have hk_eq : (π.seqKernel h.2.1 h.1).toReal = 0 := le_antisymm (not_lt.mp hk0) hker₁_nn
    simp [coupledEnvProb_def, hk_eq] at hp
  have hgp := hDP.seqKernel_toReal_le_exp_mul h.1.1 h.1.2 h.2.1 h.2.2
  rw [Prod.mk.eta] at hgp
  have hker₂_pos : 0 < (π.seqKernel h.2.2 h.1).toReal := by
    by_contra hk0
    have hk_eq : (π.seqKernel h.2.2 h.1).toReal = 0 :=
      le_antisymm (not_lt.mp hk0) ENNReal.toReal_nonneg
    linarith [hker₁_pos, show (π.seqKernel h.2.1 h.1).toReal ≤ 0 by simpa [hk_eq] using hgp]
  have hs_star := seqRewardProb_pos hθ_star h.1.1 h.2.2
  have hs_mid := seqRewardProb_pos hθ'' h.1.1 h.2.2
  have hq_pos : 0 < auxEnvProb θ' θ'' θ_star π h :=
    mul_pos (mul_pos hker₂_pos (div_pos hs_star hs_mid)) hc_pos
  refine ⟨hq_pos, ?_⟩
  have hratio : coupledEnvProb θ' θ'' π h / auxEnvProb θ' θ'' θ_star π h =
      ((π.seqKernel h.2.1 h.1).toReal / (π.seqKernel h.2.2 h.1).toReal) *
        (seqRewardProb θ'' h.1.1 h.2.2 / seqRewardProb θ_star h.1.1 h.2.2) := by
    change ((π.seqKernel h.2.1 h.1).toReal * c) /
      ((π.seqKernel h.2.2 h.1).toReal * (seqRewardProb θ_star h.1.1 h.2.2 /
        seqRewardProb θ'' h.1.1 h.2.2) * c) = _
    field_simp [hc_pos.ne', hker₂_pos.ne', hs_star.ne', hs_mid.ne']
  have hdiv_le : (π.seqKernel h.2.1 h.1).toReal / (π.seqKernel h.2.2 h.1).toReal ≤
      Real.exp (ε * (hammingDist h.2.1 h.2.2 : ℝ)) :=
    (div_le_iff₀ hker₂_pos).mpr hgp
  have hlog₁ : Real.log ((π.seqKernel h.2.1 h.1).toReal / (π.seqKernel h.2.2 h.1).toReal) ≤
      ε * (hammingDist h.2.1 h.2.2 : ℝ) :=
    (Real.log_le_log (div_pos hker₁_pos hker₂_pos) hdiv_le).trans_eq (Real.log_exp _)
  have hlog₂ : Real.log (seqRewardProb θ'' h.1.1 h.2.2 / seqRewardProb θ_star h.1.1 h.2.2) =
      ∑ t : Fin T, Real.log (bernoulliArmProb (θ'' (h.1.1 t)) (h.2.2 t) /
        bernoulliArmProb (θ_star (h.1.1 t)) (h.2.2 t)) := by
    rw [seqRewardProb_def, seqRewardProb_def, ← Finset.prod_div_distrib, Real.log_prod]
    intro t _
    have h1 : 0 < bernoulliArmProb (θ'' (h.1.1 t)) (h.2.2 t) := by
      obtain ⟨ha0, ha1⟩ := mem_paramSpace_iff.mp hθ'' (h.1.1 t)
      cases h.2.2 t <;> simp [ha0, sub_pos.mpr ha1]
    have h2 : 0 < bernoulliArmProb (θ_star (h.1.1 t)) (h.2.2 t) := by
      obtain ⟨ha0, ha1⟩ := mem_paramSpace_iff.mp hθ_star (h.1.1 t)
      cases h.2.2 t <;> simp [ha0, sub_pos.mpr ha1]
    exact (div_pos h1 h2).ne'
  rw [hratio, Real.log_mul (div_pos hker₁_pos hker₂_pos).ne' (div_pos hs_mid hs_star).ne', hlog₂]
  linarith

private def padSeqRewards {T t : ℕ} (y : Fin t → Bool) : Fin T → Bool :=
  fun s ↦ if hs : s.val < t then y ⟨s.val, hs⟩ else false

private lemma padSeqRewards_snoc_eq {T t : ℕ} (y : Fin t → Bool) (b : Bool) {s : Fin T}
    (hs : s.val + 1 < t + 1) :
    padSeqRewards (T := T) (Fin.snoc (α := fun _ ↦ Bool) y b) s = padSeqRewards (T := T) y s := by
  have hst : s.val < t := Nat.lt_of_succ_lt_succ hs
  have hst1 : s.val < t + 1 := Nat.lt_succ_of_lt hst
  simp only [padSeqRewards, hst1, hst, ↓reduceDIte]
  rw [show (⟨s.val, hst1⟩ : Fin (t + 1)) = (⟨s.val, hst⟩ : Fin t).castSucc from rfl,
    Fin.snoc_castSucc]

private def modifiedSeqProb {K T : ℕ} (θ' : Fin K → ℝ) (t₀ : Fin T) (w : Fin K → Bool → ℝ)
    (A : Fin T → Fin K) (x : Fin T → Bool) : ℝ :=
  (∏ s ∈ Finset.univ.erase t₀, bernoulliArmProb (θ' (A s)) (x s)) * w (A t₀) (x t₀)

private def prefixModifiedProb {K t : ℕ} (θ' : Fin K → ℝ) (i₀ : Fin t) (w : Fin K → Bool → ℝ)
    (aPre : Fin t → Fin K) (y : Fin t → Bool) : ℝ :=
  (∏ i ∈ Finset.univ.erase i₀, bernoulliArmProb (θ' (aPre i)) (y i)) * w (aPre i₀) (y i₀)

private lemma sum_snoc_bool {t : ℕ} (f : (Fin (t + 1) → Bool) → ℝ) :
    (∑ y' : Fin (t + 1) → Bool, f y') =
      ∑ y : Fin t → Bool, ∑ b : Bool, f (Fin.snoc (α := fun _ ↦ Bool) y b) := by
  let e : Bool × (Fin t → Bool) ≃ (Fin (t + 1) → Bool) := Fin.snocEquiv fun _ ↦ Bool
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private lemma sum_modifiedSeqProb_eq_of_sum_eq {K T : ℕ} (θ' : Fin K → ℝ) (π : Policy K T)
    (t₀ : Fin T) {w₁ w₂ : Fin K → Bool → ℝ} (hw : ∀ a, ∑ b : Bool, w₁ a b = ∑ b : Bool, w₂ a b) :
    (∑ tr : Transcript K T, ∑ x : Fin T → Bool,
        modifiedSeqProb θ' t₀ w₁ tr.1 x * (π.seqKernel x tr).toReal) =
      ∑ tr : Transcript K T, ∑ x : Fin T → Bool,
        modifiedSeqProb θ' t₀ w₂ tr.1 x * (π.seqKernel x tr).toReal := by
  have hred : ∀ (w : Fin K → Bool → ℝ) (d t : ℕ) (ht₀ : t₀.val + 1 ≤ t) (hd : t + d = T)
      (aPre : Fin t → Fin K),
      (∑ tr ∈ prefixTranscripts (Nat.le.intro hd) aPre, ∑ x : Fin T → Bool,
          modifiedSeqProb θ' t₀ w tr.1 x * (π.seqKernel x tr).toReal) =
        ∑ y : Fin t → Bool, prefixModifiedProb θ' ⟨t₀.val, ht₀⟩ w aPre y *
          (∑ tr ∈ prefixTranscripts (Nat.le.intro hd) aPre,
            (π.seqKernel (padSeqRewards y) tr).toReal) := by
    intro w d
    induction d with
    | zero =>
      intro t ht₀ hd aPre
      have hTt : T = t := by omega
      subst hTt
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hpad : padSeqRewards (T := T) y = y := by ext s; simp [padSeqRewards]
      rw [hpad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tr htr ↦ ?_
      have hA : tr.1 = aPre := funext fun i ↦ (Finset.mem_filter.mp htr).2 i
      have hi₀ : (⟨t₀.val, ht₀⟩ : Fin T) = t₀ := Fin.ext rfl
      rw [hA, prefixModifiedProb, hi₀]; rfl
    | succ d ih =>
      intro t ht₀ hd aPre
      have ht1 : t + 1 ≤ T := by omega
      have hd' : (t + 1) + d = T := by omega
      have ht₀' : t₀.val + 1 ≤ t + 1 := Nat.le_succ_of_le ht₀
      rw [show Nat.le.intro hd = Nat.le_of_succ_le ht1 from rfl,
        sum_prefixTranscripts_eq_sum_snoc ht1 aPre]
      have hstep : ∀ a : Fin K,
          (∑ tr ∈ prefixTranscripts ht1 (Fin.snoc (α := fun _ ↦ Fin K) aPre a),
            ∑ x : Fin T → Bool, modifiedSeqProb θ' t₀ w tr.1 x * (π.seqKernel x tr).toReal) =
          ∑ y : Fin t → Bool, prefixModifiedProb θ' ⟨t₀.val, ht₀⟩ w aPre y *
            (∑ tr ∈ prefixTranscripts ht1 (Fin.snoc (α := fun _ ↦ Fin K) aPre a),
              (π.seqKernel (padSeqRewards y) tr).toReal) := fun a ↦ by
        rw [show ht1 = Nat.le.intro hd' from rfl,
          ih (t + 1) ht₀' hd' (Fin.snoc (α := fun _ ↦ Fin K) aPre a), sum_snoc_bool]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hker : ∀ b : Bool,
            (∑ tr ∈ prefixTranscripts (Nat.le.intro hd') (Fin.snoc (α := fun _ ↦ Fin K) aPre a),
              (π.seqKernel (padSeqRewards (Fin.snoc (α := fun _ ↦ Bool) y b)) tr).toReal) =
            ∑ tr ∈ prefixTranscripts (Nat.le.intro hd') (Fin.snoc (α := fun _ ↦ Fin K) aPre a),
              (π.seqKernel (padSeqRewards y) tr).toReal := fun b ↦
          π.causal (t + 1) (Nat.le.intro hd') (Fin.snoc (α := fun _ ↦ Fin K) aPre a) _ _
            fun s hs ↦ padSeqRewards_snoc_eq y b hs
        have hprob : ∀ b : Bool,
            prefixModifiedProb θ' ⟨t₀.val, ht₀'⟩ w (Fin.snoc (α := fun _ ↦ Fin K) aPre a)
              (Fin.snoc (α := fun _ ↦ Bool) y b) =
            prefixModifiedProb θ' ⟨t₀.val, ht₀⟩ w aPre y * bernoulliArmProb (θ' a) b := fun b ↦ by
          let j₀ : Fin t := ⟨t₀.val, ht₀⟩
          have hj₀ : (⟨t₀.val, ht₀'⟩ : Fin (t + 1)) = j₀.castSucc := rfl
          rw [prefixModifiedProb, hj₀, Fin.snoc_castSucc, Fin.snoc_castSucc]
          have herase : Finset.univ.erase (j₀.castSucc) =
              insert (Fin.last t) ((Finset.univ.erase j₀).map Fin.castSuccEmb) := by
            ext k
            refine Fin.lastCases ?_ (fun i ↦ ?_) k
            · simp [(Fin.castSucc_ne_last j₀).symm]
            · simp [Fin.castSucc_ne_last]
          have hnotMem : Fin.last t ∉ (Finset.univ.erase j₀).map Fin.castSuccEmb := by simp
          rw [herase, Finset.prod_insert hnotMem, Finset.prod_map]
          simp only [Fin.castSuccEmb_apply, Fin.snoc_last, Fin.snoc_castSucc, prefixModifiedProb]
          ring
        simp_rw [hker, hprob]
        calc (∑ b : Bool, (prefixModifiedProb θ' ⟨t₀.val, ht₀⟩ w aPre y *
                bernoulliArmProb (θ' a) b) *
                ∑ tr ∈ prefixTranscripts (Nat.le.intro hd') (Fin.snoc (α := fun _ ↦ Fin K) aPre a),
                  (π.seqKernel (padSeqRewards y) tr).toReal)
            = prefixModifiedProb θ' ⟨t₀.val, ht₀⟩ w aPre y *
                (∑ tr ∈ prefixTranscripts (Nat.le.intro hd')
                  (Fin.snoc (α := fun _ ↦ Fin K) aPre a),
                  (π.seqKernel (padSeqRewards y) tr).toReal) *
                ∑ b : Bool, bernoulliArmProb (θ' a) b := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by rw [sum_bernoulliArmProb, mul_one]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum, ← sum_prefixTranscripts_eq_sum_snoc ht1 aPre]
  have hd0 : (t₀.val + 1) + (T - (t₀.val + 1)) = T := Nat.add_sub_of_le t₀.isLt
  let ht0 : t₀.val + 1 ≤ T := Nat.le.intro hd0
  let proj (tr : Transcript K T) : Fin (t₀.val + 1) → Fin K :=
    fun i ↦ tr.1 ⟨i.val, i.isLt.trans_le ht0⟩
  have hpart : ∀ f : Transcript K T → ℝ,
      ∑ tr : Transcript K T, f tr =
        ∑ aPre : Fin (t₀.val + 1) → Fin K, ∑ tr ∈ prefixTranscripts ht0 aPre, f tr := fun f ↦ by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (fun tr _ ↦ Finset.mem_univ (proj tr)) f).symm
    refine hfib.trans (Finset.sum_congr rfl fun aPre _ ↦ ?_)
    congr 1; ext tr
    have hmem : tr ∈ prefixTranscripts ht0 aPre ↔
        ∀ i : Fin (t₀.val + 1), tr.1 ⟨i.val, i.isLt.trans_le ht0⟩ = aPre i :=
      (Finset.mem_filter (s := Finset.univ)
        (p := fun tr : Transcript K T ↦
          ∀ i : Fin (t₀.val + 1), tr.1 ⟨i.val, i.isLt.trans_le ht0⟩ = aPre i)
        (a := tr)).trans (and_iff_right (Finset.mem_univ tr))
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ tr))).trans
      (funext_iff.trans hmem.symm)
  rw [hpart, hpart]
  refine Finset.sum_congr rfl fun aPre _ ↦ ?_
  rw [hred w₁ (T - (t₀.val + 1)) (t₀.val + 1) (Nat.lt_succ_self t₀.val) hd0 aPre,
    hred w₂ (T - (t₀.val + 1)) (t₀.val + 1) (Nat.lt_succ_self t₀.val) hd0 aPre,
    sum_snoc_bool, sum_snoc_bool]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hker : ∀ b : Bool,
      (∑ tr ∈ prefixTranscripts ht0 aPre,
        (π.seqKernel (padSeqRewards (Fin.snoc (α := fun _ ↦ Bool) y b)) tr).toReal) =
      ∑ tr ∈ prefixTranscripts ht0 aPre, (π.seqKernel (padSeqRewards y) tr).toReal := fun b ↦
    π.causal (t₀.val + 1) ht0 aPre _ _ fun s hs ↦ padSeqRewards_snoc_eq y b hs
  have hbase : ∀ (w : Fin K → Bool → ℝ) (b : Bool),
      prefixModifiedProb θ' (Fin.last t₀.val) w aPre (Fin.snoc (α := fun _ ↦ Bool) y b) =
        (∏ i : Fin t₀.val, bernoulliArmProb (θ' (aPre i.castSucc)) (y i)) *
          w (aPre (Fin.last t₀.val)) b := fun w b ↦ by
    rw [prefixModifiedProb, Fin.snoc_last]
    congr 1
    have herase : Finset.univ.erase (Fin.last t₀.val) = Finset.univ.map Fin.castSuccEmb := by
      ext k; refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.castSucc_ne_last]) k
    rw [herase, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hlast : (⟨t₀.val, Nat.lt_succ_self t₀.val⟩ : Fin (t₀.val + 1)) = Fin.last t₀.val := rfl
  simp_rw [hlast, hker, hbase]
  have hfactor : ∀ w : Fin K → Bool → ℝ,
      (∑ b : Bool, ((∏ i : Fin t₀.val, bernoulliArmProb (θ' (aPre i.castSucc)) (y i)) *
        w (aPre (Fin.last t₀.val)) b) *
        ∑ tr ∈ prefixTranscripts ht0 aPre, (π.seqKernel (padSeqRewards y) tr).toReal) =
      (∏ i : Fin t₀.val, bernoulliArmProb (θ' (aPre i.castSucc)) (y i)) *
        (∑ tr ∈ prefixTranscripts ht0 aPre, (π.seqKernel (padSeqRewards y) tr).toReal) *
        ∑ b : Bool, w (aPre (Fin.last t₀.val)) b := fun w ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor w₁, hfactor w₂, hw (aPre (Fin.last t₀.val))]

/-- Single-round expectation identity under `coupledEnvProb`: at each round `t`, the expected
coupled discrepancy and log-likelihood step equals the `θ'`-expected arm transportation cost. -/
theorem sum_coupledEnvProb_stepCost_eq {K T : ℕ} {θ' θ'' : Fin K → ℝ}
    (hθ' : θ' ∈ paramSpace K) (hθ'' : θ'' ∈ paramSpace K) (θ_star : Fin K → ℝ)
    (ε : ℝ) (π : Policy K T) (t : Fin T) :
    (∑ h : AugHistory K T, coupledEnvProb θ' θ'' π h *
        (ε * (if h.2.1 t ≠ h.2.2 t then 1 else 0) +
          Real.log (bernoulliArmProb (θ'' (h.1.1 t)) (h.2.2 t) /
            bernoulliArmProb (θ_star (h.1.1 t)) (h.2.2 t)))) =
      ∑ tr : Transcript K T, π.interactionProb θ' tr *
        (ε * |θ' (tr.1 t) - θ'' (tr.1 t)| +
          InformationTheory.binaryKLDiv (θ'' (tr.1 t)) (θ_star (tr.1 t))) := by
  let ψ (a : Fin K) (b₁ b₂ : Bool) : ℝ :=
    ε * (if b₁ ≠ b₂ then 1 else 0) +
      Real.log (bernoulliArmProb (θ'' a) b₂ / bernoulliArmProb (θ_star a) b₂)
  let w₁ (a : Fin K) (b₁ : Bool) : ℝ := ∑ b₂ : Bool, armMaxCoupling θ' θ'' a (b₁, b₂) * ψ a b₁ b₂
  let Ψ (a : Fin K) : ℝ :=
    ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)
  let w₂ (a : Fin K) (b₁ : Bool) : ℝ := bernoulliArmProb (θ' a) b₁ * Ψ a
  have hIcc' := mem_Icc_of_mem_paramSpace hθ'
  have hIcc'' := mem_Icc_of_mem_paramSpace hθ''
  have hw₁_sum : ∀ a : Fin K, ∑ b₁ : Bool, w₁ a b₁ = Ψ a := fun a ↦ by
    dsimp only [w₁, ψ, Ψ]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · have h1 : (∑ x : Bool, ∑ y : Bool,
          armMaxCoupling θ' θ'' a (x, y) * (ε * if x ≠ y then 1 else 0)) =
          ε * ∑ x : Bool, ∑ y : Bool, if x ≠ y then armMaxCoupling θ' θ'' a (x, y) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        split_ifs <;> ring
      rw [h1, sum_armMaxCoupling_ne hIcc' hIcc'']
    · rw [Finset.sum_comm]
      have h2 : ∀ b₂ : Bool,
          (∑ b₁ : Bool, armMaxCoupling θ' θ'' a (b₁, b₂) *
            Real.log (bernoulliArmProb (θ'' a) b₂ / bernoulliArmProb (θ_star a) b₂)) =
          bernoulliArmProb (θ'' a) b₂ *
            Real.log (bernoulliArmProb (θ'' a) b₂ / bernoulliArmProb (θ_star a) b₂) := fun b₂ ↦ by
        rw [← Finset.sum_mul, sum_armMaxCoupling_fst hIcc' hIcc'']
      simp_rw [h2]
      rw [Fintype.sum_bool, bernoulliArmProb_true, bernoulliArmProb_true, bernoulliArmProb_false,
        bernoulliArmProb_false, InformationTheory.binaryKLDiv_def]
  have hw_eq : ∀ a : Fin K, ∑ b₁ : Bool, w₁ a b₁ = ∑ b₁ : Bool, w₂ a b₁ := fun a ↦ by
    rw [hw₁_sum a]; dsimp only [w₂]; rw [← Finset.sum_mul, sum_bernoulliArmProb, one_mul]
  have hlhs : (∑ h : AugHistory K T, coupledEnvProb θ' θ'' π h * ψ (h.1.1 t) (h.2.1 t) (h.2.2 t)) =
      ∑ tr : Transcript K T, ∑ r' : Fin T → Bool,
        modifiedSeqProb θ' t w₁ tr.1 r' * (π.seqKernel r' tr).toReal := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun tr _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    have hinner : (∑ r'' : Fin T → Bool,
          (∏ s : Fin T, armMaxCoupling θ' θ'' (tr.1 s) (r' s, r'' s)) * ψ (tr.1 t) (r' t) (r'' t)) =
        modifiedSeqProb θ' t w₁ tr.1 r' := by
      let g (s : Fin T) (b₂ : Bool) : ℝ :=
        armMaxCoupling θ' θ'' (tr.1 s) (r' s, b₂) * if s = t then ψ (tr.1 t) (r' t) b₂ else 1
      have hprod : ∀ r'' : Fin T → Bool,
          (∏ s : Fin T, g s (r'' s)) =
            (∏ s : Fin T, armMaxCoupling θ' θ'' (tr.1 s) (r' s, r'' s)) *
              ψ (tr.1 t) (r' t) (r'' t) := fun r'' ↦ by
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ t),
          ← Finset.prod_erase_mul Finset.univ
            (fun s ↦ armMaxCoupling θ' θ'' (tr.1 s) (r' s, r'' s)) (Finset.mem_univ t)]
        have hrest : (∏ s ∈ Finset.univ.erase t, g s (r'' s)) =
            ∏ s ∈ Finset.univ.erase t, armMaxCoupling θ' θ'' (tr.1 s) (r' s, r'' s) :=
          Finset.prod_congr rfl fun s hs ↦ by simp [g, (Finset.mem_erase.mp hs).1]
        rw [hrest]; simp [g]; ring
      simp_rw [← hprod]
      rw [← Fintype.prod_sum (f := g), ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ t)]
      congr 1
      · refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hg_s : ∀ b₂ : Bool, g s b₂ = armMaxCoupling θ' θ'' (tr.1 s) (r' s, b₂) := fun b₂ ↦ by
          simp [g, (Finset.mem_erase.mp hs).1]
        simp_rw [hg_s]
        exact sum_armMaxCoupling_snd hIcc' hIcc'' (tr.1 s) (r' s)
      · dsimp only [g, w₁]; simp
    dsimp only
    calc (∑ r'' : Fin T → Bool, coupledEnvProb θ' θ'' π (tr, r', r'') * ψ (tr.1 t) (r' t) (r'' t))
        = (π.seqKernel r' tr).toReal *
            ∑ r'' : Fin T → Bool,
              (∏ s : Fin T, armMaxCoupling θ' θ'' (tr.1 s) (r' s, r'' s)) *
                ψ (tr.1 t) (r' t) (r'' t) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [coupledEnvProb_def]; ring
      _ = modifiedSeqProb θ' t w₁ tr.1 r' * (π.seqKernel r' tr).toReal := by
            rw [hinner, mul_comm]
  have hrhs : (∑ tr : Transcript K T, ∑ r' : Fin T → Bool,
        modifiedSeqProb θ' t w₂ tr.1 r' * (π.seqKernel r' tr).toReal) =
      ∑ tr : Transcript K T, π.interactionProb θ' tr * Ψ (tr.1 t) := by
    refine Finset.sum_congr rfl fun tr _ ↦ ?_
    have hm : ∀ r' : Fin T → Bool, modifiedSeqProb θ' t w₂ tr.1 r' * (π.seqKernel r' tr).toReal =
        (seqRewardProb θ' tr.1 r' * (π.seqKernel r' tr).toReal) * Ψ (tr.1 t) := fun r' ↦ by
      dsimp only [modifiedSeqProb, w₂]
      rw [← mul_assoc, Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ t), seqRewardProb_def]
      ring
    simp_rw [hm, ← Finset.sum_mul, ← Policy.interactionProb_def]
  exact hlhs.trans ((sum_modifiedSeqProb_eq_of_sum_eq θ' π t hw_eq).trans hrhs)

private lemma klDiv_eq_ofReal_sum_of_prob {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h0 : ∀ x : α, ν.real {x} = 0 → μ.real {x} = 0) :
    InformationTheory.klDiv μ ν =
      ENNReal.ofReal (∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hνx : ν {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    have hμr : μ.real {x} = 0 := h0 x (by simp [Measure.real, hνx])
    exact ((ENNReal.toReal_eq_zero_iff _).mp hμr).resolve_right (measure_ne_top μ _)
  rw [InformationTheory.klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hνr : ν.real {x} = 0
  · simp [h0 x hνr]
  · have hν_ne : ν {x} ≠ 0 := fun h ↦ hνr (by simp [Measure.real, h])
    rw [smul_eq_mul]
    congr 1
    rw [llr, Measure.rnDeriv_eq_measure_singleton_div hν_ne (measure_ne_top ν _),
      ENNReal.toReal_div]
    rfl

private lemma interactionProb_eq_zero_iff {K T : ℕ} {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K)
    (π : Policy K T) (tr : Transcript K T) :
    π.interactionProb θ tr = 0 ↔ ∀ x : Fin T → Bool, (π.seqKernel x tr).toReal = 0 := by
  rw [Policy.interactionProb_def,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (seqRewardProb_pos hθ tr.1 x).le ENNReal.toReal_nonneg]
  refine ⟨fun h x ↦ (mul_eq_zero.mp (h x (Finset.mem_univ x))).resolve_left
    (seqRewardProb_pos hθ tr.1 x).ne', fun h x _ ↦ by simp [h x]⟩

/-- For `θ', θ_star ∈ (0, 1)^K`, `klDiv (π.interactionMeasure θ') (π.interactionMeasure θ_star)`
is finite (`≠ ⊤`). -/
theorem klDiv_interactionMeasure_ne_top {K T : ℕ} {θ' θ_star : Fin K → ℝ}
    (hθ' : θ' ∈ paramSpace K) (hθ_star : θ_star ∈ paramSpace K) (π : Policy K T) :
    InformationTheory.klDiv (π.interactionMeasure θ') (π.interactionMeasure θ_star) ≠ ⊤ := by
  have : IsProbabilityMeasure (π.interactionMeasure θ') :=
    π.isProbabilityMeasure_interactionMeasure hθ'
  have : IsProbabilityMeasure (π.interactionMeasure θ_star) :=
    π.isProbabilityMeasure_interactionMeasure hθ_star
  rw [klDiv_eq_ofReal_sum_of_prob (π.interactionMeasure θ') (π.interactionMeasure θ_star)]
  · exact ENNReal.ofReal_ne_top
  · intro tr h0
    rw [π.interactionMeasure_of_mem_Icc (mem_Icc_of_mem_paramSpace hθ_star),
      Policy.interactionPMF_def, IsProbDist.measureReal_toMeasure_toPMF_singleton,
      interactionProb_eq_zero_iff hθ_star] at h0
    rw [π.interactionMeasure_of_mem_Icc (mem_Icc_of_mem_paramSpace hθ'),
      Policy.interactionPMF_def, IsProbDist.measureReal_toMeasure_toPMF_singleton,
      interactionProb_eq_zero_iff hθ']
    exact h0

private lemma sum_armCost_eq_sum_armPullCount {K T : ℕ} (A : Fin T → Fin K) (c : Fin K → ℝ) :
    (∑ t : Fin T, c (A t)) = ∑ a : Fin K, (armPullCount A a T : ℝ) * c a := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (fun t _ ↦ Finset.mem_univ (A t)) (fun t ↦ c (A t))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hconst : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ A t = a), c (A t)) =
      ∑ _t ∈ Finset.univ.filter (fun t : Fin T ↦ A t = a), c a :=
    Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
  have hcard : (Finset.univ.filter (fun t : Fin T ↦ A t = a)).card = armPullCount A a T := by
    rw [armPullCount_def]; congr 1; ext t; simp
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard]

private lemma toMeasure_augHistory_map_fst {K T : ℕ} {P : AugHistory K T → ℝ} (hP : IsProbDist P)
    {θ : Fin K → ℝ} (hθ : θ ∈ paramSpace K) (π : Policy K T)
    (hmarg : ∀ tr : Transcript K T,
      (∑ r' : Fin T → Bool, ∑ r'' : Fin T → Bool, P (tr, r', r'')) = π.interactionProb θ tr) :
    hP.toPMF.toMeasure.map Prod.fst = π.interactionMeasure θ := by
  have : IsProbabilityMeasure (π.interactionMeasure θ) :=
    π.isProbabilityMeasure_interactionMeasure hθ
  refine Measure.ext_of_singleton fun tr ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  congr 1
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton tr),
    hP.measureReal_toMeasure_toPMF_eq_sum,
    π.interactionMeasure_of_mem_Icc (mem_Icc_of_mem_paramSpace hθ), Policy.interactionPMF_def,
    IsProbDist.measureReal_toMeasure_toPMF_singleton, Fintype.sum_prod_type]
  have hite : ∀ tr' : Transcript K T,
      (∑ p : (Fin T → Bool) × (Fin T → Bool),
        (Prod.fst ⁻¹' ({tr} : Set (Transcript K T))).indicator P (tr', p)) =
      if tr' = tr then ∑ r' : Fin T → Bool, ∑ r'' : Fin T → Bool, P (tr', r', r'') else 0 :=
    fun tr' ↦ by
      by_cases hEq : tr' = tr
      · subst hEq
        simp only [↓reduceIte]
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun r'' _ ↦
          Set.indicator_of_mem rfl P
      · simp only [hEq, ↓reduceIte]
        exact Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem hEq P
  simp_rw [hite]
  rw [Finset.sum_ite_eq' Finset.univ tr]
  simp [hmarg tr]

/-- Group-privacy KL transportation bound: for `T ≥ 1`, `ε ≥ 0`, an `ε`-DP policy `π`, and
`θ', θ_star ∈ (0, 1)^K`, `(klDiv (π.interactionMeasure θ') (π.interactionMeasure θ_star)).toReal ≤
T * privDiv ε θ' θ_star (expectedAllocation θ' π)`. -/
theorem toReal_klDiv_interactionMeasure_le {K T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 ≤ ε)
    {π : Policy K T} (hDP : π.IsEpsDP ε) {θ' θ_star : Fin K → ℝ}
    (hθ' : θ' ∈ paramSpace K) (hθ_star : θ_star ∈ paramSpace K) :
    (InformationTheory.klDiv (π.interactionMeasure θ') (π.interactionMeasure θ_star)).toReal ≤
      (T : ℝ) * privDiv ε θ' θ_star (expectedAllocation θ' π) := by
  have hT_pos : (0 : ℝ) < T :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT))
  have hθ''_bound : ∀ θ'' ∈ paramSpace K,
      (InformationTheory.klDiv (π.interactionMeasure θ') (π.interactionMeasure θ_star)).toReal ≤
        (T : ℝ) * ∑ a : Fin K, expectedAllocation θ' π a *
          (ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)) := by
    intro θ'' hθ''
    let hP := isProbDist_coupledEnvProb hθ' hθ'' π
    let hQ := isProbDist_auxEnvProb hθ' hθ'' hθ_star π
    let P_aug : Measure (AugHistory K T) := hP.toPMF.toMeasure
    let Q_aug : Measure (AugHistory K T) := hQ.toPMF.toMeasure
    have hmap_P := toMeasure_augHistory_map_fst hP hθ' π
      (sum_coupledEnvProb_eq_interactionProb hθ' hθ'' π)
    have hmap_Q := toMeasure_augHistory_map_fst hQ hθ_star π
      (sum_auxEnvProb_eq_interactionProb hθ' hθ'' θ_star π)
    have hsupp : ∀ h : AugHistory K T, Q_aug.real {h} = 0 → P_aug.real {h} = 0 := fun h hq0 ↦ by
      rw [hQ.measureReal_toMeasure_toPMF_singleton] at hq0
      rw [hP.measureReal_toMeasure_toPMF_singleton]
      by_contra hp_ne
      have hp_pos : 0 < coupledEnvProb θ' θ'' π h :=
        lt_of_le_of_ne (hP.nonneg h) (Ne.symm hp_ne)
      exact (auxEnvProb_pos_and_log_div_le_of_coupledEnvProb_pos hDP hθ' hθ'' hθ_star hp_pos).1.ne'
        hq0
    have hdpi : InformationTheory.klDiv (π.interactionMeasure θ') (π.interactionMeasure θ_star) ≤
        InformationTheory.klDiv P_aug Q_aug := by
      rw [← hmap_P, ← hmap_Q]; exact InformationTheory.klDiv_map_le P_aug Q_aug measurable_fst
    rw [klDiv_eq_ofReal_sum_of_prob P_aug Q_aug hsupp] at hdpi
    have hpt : ∀ h : AugHistory K T,
        P_aug.real {h} * Real.log (P_aug.real {h} / Q_aug.real {h}) ≤
          coupledEnvProb θ' θ'' π h * (ε * (hammingDist h.2.1 h.2.2 : ℝ) + ∑ t : Fin T,
            Real.log (bernoulliArmProb (θ'' (h.1.1 t)) (h.2.2 t) /
              bernoulliArmProb (θ_star (h.1.1 t)) (h.2.2 t))) := fun h ↦ by
      rw [hP.measureReal_toMeasure_toPMF_singleton, hQ.measureReal_toMeasure_toPMF_singleton]
      rcases eq_or_lt_of_le (hP.nonneg h) with hp0 | hp_pos
      · simp [← hp0]
      · exact mul_le_mul_of_nonneg_left
          (auxEnvProb_pos_and_log_div_le_of_coupledEnvProb_pos hDP hθ' hθ'' hθ_star hp_pos).2
          hp_pos.le
    have hsum_le : (∑ h : AugHistory K T,
          P_aug.real {h} * Real.log (P_aug.real {h} / Q_aug.real {h})) ≤
        (T : ℝ) * ∑ a : Fin K, expectedAllocation θ' π a *
          (ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)) := by
      refine (Finset.sum_le_sum fun h _ ↦ hpt h).trans_eq ?_
      have hham_sum : ∀ r' r'' : Fin T → Bool,
          (hammingDist r' r'' : ℝ) = ∑ t : Fin T, if r' t ≠ r'' t then (1 : ℝ) else 0 := by
        intro r' r''
        rw [hammingDist, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : r' t ≠ r'' t <;> simp [ht]
      have hsplit : ∀ h : AugHistory K T,
          coupledEnvProb θ' θ'' π h * (ε * (hammingDist h.2.1 h.2.2 : ℝ) + ∑ t : Fin T,
              Real.log (bernoulliArmProb (θ'' (h.1.1 t)) (h.2.2 t) /
                bernoulliArmProb (θ_star (h.1.1 t)) (h.2.2 t))) =
            ∑ t : Fin T, coupledEnvProb θ' θ'' π h * (ε * (if h.2.1 t ≠ h.2.2 t then 1 else 0) +
              Real.log (bernoulliArmProb (θ'' (h.1.1 t)) (h.2.2 t) /
                bernoulliArmProb (θ_star (h.1.1 t)) (h.2.2 t))) := fun h ↦ by
        rw [hham_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      simp_rw [sum_coupledEnvProb_stepCost_eq hθ' hθ'' θ_star ε π]
      rw [Finset.sum_comm]
      let armCost (a : Fin K) : ℝ :=
        ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)
      have htr_sum : ∀ tr : Transcript K T,
          (∑ t : Fin T, π.interactionProb θ' tr * armCost (tr.1 t)) =
            ∑ a : Fin K, π.interactionProb θ' tr * ((armPullCount tr.1 a T : ℝ) * armCost a) :=
        fun tr ↦ by
          rw [← Finset.mul_sum, sum_armCost_eq_sum_armPullCount tr.1 armCost, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun tr _ ↦ htr_sum tr).trans ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [expectedAllocation_def, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun tr _ ↦ ?_
      calc π.interactionProb θ' tr * ((armPullCount tr.1 a T : ℝ) * armCost a)
          = (π.interactionProb θ' tr * ((armPullCount tr.1 a T : ℝ) / (T : ℝ) * (T : ℝ))) *
              armCost a := by rw [div_mul_cancel₀ _ hT_pos.ne', mul_assoc]
        _ = ((T : ℝ) * (π.interactionProb θ' tr * ((armPullCount tr.1 a T : ℝ) / (T : ℝ)))) *
              (ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)) := by
              dsimp only [armCost]; ring
    have hrhs_nn : 0 ≤ (T : ℝ) * ∑ a : Fin K, expectedAllocation θ' π a *
        (ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)) :=
      mul_nonneg hT_pos.le (Finset.sum_nonneg fun a _ ↦ mul_nonneg
        ((isProbDist_expectedAllocation hT hθ' π).nonneg a)
        (add_nonneg (mul_nonneg hε (abs_nonneg _))
          (InformationTheory.binaryKLDiv_nonneg (mem_Icc_of_mem_paramSpace hθ'' a)
            (mem_paramSpace_iff.mp hθ_star a))))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hdpi.trans (ENNReal.ofReal_le_ofReal hsum_le))).trans_eq (ENNReal.toReal_ofReal hrhs_nn)
  rw [privDiv_def, ← div_le_iff₀' hT_pos]
  refine le_csInf (Set.Nonempty.image _ ⟨θ_star, hθ_star⟩) ?_
  rintro _ ⟨θ'', hθ'', rfl⟩
  exact (div_le_iff₀' hT_pos).mpr (hθ''_bound θ'' hθ'')

/-! ### 3. Support Positivity, Finite-Horizon Bound, Density, and Lower Bound -/

/-- Support positivity across `(0, 1)^K`: any event with strictly positive probability under `θ'`
also has strictly positive probability under `θ_star`. -/
theorem interactionMeasure_real_pos_of_pos {K T : ℕ} {θ' θ_star : Fin K → ℝ}
    (hθ' : θ' ∈ paramSpace K) (hθ_star : θ_star ∈ paramSpace K) (π : Policy K T)
    {E : Set (Transcript K T)} (hE : 0 < (π.interactionMeasure θ').real E) :
    0 < (π.interactionMeasure θ_star).real E := by
  rw [π.interactionMeasure_of_mem_Icc (mem_Icc_of_mem_paramSpace hθ'), Policy.interactionPMF_def,
    IsProbDist.measureReal_toMeasure_toPMF_eq_sum] at hE
  rw [π.interactionMeasure_of_mem_Icc (mem_Icc_of_mem_paramSpace hθ_star),
    Policy.interactionPMF_def, IsProbDist.measureReal_toMeasure_toPMF_eq_sum]
  have hnot0 : ∃ tr : Transcript K T, 0 < E.indicator (π.interactionProb θ') tr := by
    by_contra! hle
    have heq : (∑ tr : Transcript K T, E.indicator (π.interactionProb θ') tr) = 0 :=
      Finset.sum_eq_zero fun tr _ ↦ le_antisymm (hle tr)
        (Set.indicator_nonneg (fun u _ ↦
          (π.isProbDist_interactionProb (mem_Icc_of_mem_paramSpace hθ')).nonneg u) tr)
    linarith
  obtain ⟨tr₀, htr₀⟩ := hnot0
  have hmem : tr₀ ∈ E := by by_contra hnm; simp [hnm] at htr₀
  rw [Set.indicator_of_mem hmem] at htr₀
  have hne_star : π.interactionProb θ_star tr₀ ≠ 0 := fun h0 ↦
    htr₀.ne' ((interactionProb_eq_zero_iff hθ' π tr₀).mpr
      ((interactionProb_eq_zero_iff hθ_star π tr₀).mp h0))
  have hpos_star : 0 < E.indicator (π.interactionProb θ_star) tr₀ := by
    rw [Set.indicator_of_mem hmem]
    exact lt_of_le_of_ne
      ((π.isProbDist_interactionProb (mem_Icc_of_mem_paramSpace hθ_star)).nonneg tr₀)
      (Ne.symm hne_star)
  exact lt_of_lt_of_le hpos_star (Finset.single_le_sum (fun tr _ ↦ Set.indicator_nonneg
    (fun u _ ↦ (π.isProbDist_interactionProb (mem_Icc_of_mem_paramSpace hθ_star)).nonneg u) tr)
    (Finset.mem_univ tr₀))

private lemma bestArm_ne_of_mem_altSet {K : ℕ} [NeZero K] {θ' θ_star : Fin K → ℝ}
    (h : θ' ∈ altSet θ_star) : bestArm θ' ≠ bestArm θ_star := by
  obtain ⟨-, b, hlt⟩ := mem_altSet_iff.mp h
  exact fun heq ↦ not_lt_of_ge (heq ▸ isOptimalArm_bestArm θ' b) hlt

/-- Finite-horizon lower-bound inequality on `-log (π.errorProb θ_star)` via event data processing
against an alternative `θ' ∈ altSet θ_star`. -/
theorem neg_log_errorProb_le {K T : ℕ} [NeZero K] (hT : 1 ≤ T) {ε : ℝ} (hε : 0 ≤ ε)
    {π : Policy K T} (hDP : π.IsEpsDP ε) {θ' θ_star : Fin K → ℝ}
    (hθ_star : θ_star ∈ paramSpace K) (hθ' : θ' ∈ altSet θ_star)
    (hq : 0 < (π.interactionMeasure θ').real {tr : Transcript K T | tr.2 = bestArm θ'})
    (hp : (π.interactionMeasure θ_star).real {tr : Transcript K T | tr.2 = bestArm θ'} < 1) :
    let E : Set (Transcript K T) := {tr | tr.2 = bestArm θ'}
    let q := (π.interactionMeasure θ').real E
    let p := (π.interactionMeasure θ_star).real E
    0 < p ∧ p ≤ π.errorProb θ_star ∧
      -Real.log (π.errorProb θ_star) ≤
        ((T : ℝ) * privDiv ε θ' θ_star (expectedAllocation θ' π) -
          (q * Real.log q + (1 - q) * Real.log (1 - q))) / q := by
  let E : Set (Transcript K T) := {tr | tr.2 = bestArm θ'}
  let q := (π.interactionMeasure θ').real E
  let p := (π.interactionMeasure θ_star).real E
  have hθ'_param : θ' ∈ paramSpace K := (mem_altSet_iff.mp hθ').1
  have : IsProbabilityMeasure (π.interactionMeasure θ') :=
    π.isProbabilityMeasure_interactionMeasure hθ'_param
  have : IsProbabilityMeasure (π.interactionMeasure θ_star) :=
    π.isProbabilityMeasure_interactionMeasure hθ_star
  have hp_pos : 0 < p := interactionMeasure_real_pos_of_pos hθ'_param hθ_star π hq
  have hne : bestArm θ' ≠ bestArm θ_star := bestArm_ne_of_mem_altSet hθ'
  have hp_le_err : p ≤ π.errorProb θ_star := by
    rw [Policy.errorProb_def]
    exact measureReal_mono fun tr htr ↦ by dsimp [E] at htr ⊢; rw [htr]; exact hne
  have hq_le_one : q ≤ 1 := measureReal_le_one
  have hbin_le : InformationTheory.binaryKLDiv q p ≤
      (T : ℝ) * privDiv ε θ' θ_star (expectedAllocation θ' π) :=
    (InformationTheory.binaryKLDiv_measureReal_le_toReal_klDiv E.toFinite.measurableSet
      ⟨hp_pos, hp⟩ (klDiv_interactionMeasure_ne_top hθ'_param hθ_star π)).trans
      (toReal_klDiv_interactionMeasure_le hT hε hDP hθ'_param hθ_star)
  have hterm₁ : q * Real.log (q / p) = q * Real.log q - q * Real.log p := by
    rw [Real.log_div hq.ne' hp_pos.ne']; ring
  have hterm₂ : (1 - q) * Real.log (1 - q) ≤ (1 - q) * Real.log ((1 - q) / (1 - p)) := by
    rcases eq_or_lt_of_le hq_le_one with hq1 | hq_lt
    · rw [hq1]; simp
    · have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
      have h1p : 0 < 1 - p := sub_pos.mpr hp
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log h1q (le_div_self h1q.le h1p (by linarith))) h1q.le
  have hbin_low : q * (-Real.log p) + (q * Real.log q + (1 - q) * Real.log (1 - q)) ≤
      InformationTheory.binaryKLDiv q p := by
    rw [InformationTheory.binaryKLDiv_def, hterm₁]; linarith
  have hneg_log_p : -Real.log p ≤
      ((T : ℝ) * privDiv ε θ' θ_star (expectedAllocation θ' π) -
        (q * Real.log q + (1 - q) * Real.log (1 - q))) / q := by
    rw [le_div_iff₀ hq]; linarith
  exact ⟨hp_pos, hp_le_err,
    (neg_le_neg (Real.log_le_log hp_pos hp_le_err)).trans hneg_log_p⟩

private lemma bddBelow_privDiv_set {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (θ₁ : Fin K → ℝ)
    {θ₂ : Fin K → ℝ} (hθ₂ : θ₂ ∈ paramSpace K) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) :
    BddBelow ((fun θ'' : Fin K → ℝ ↦
      ∑ a : Fin K, w a * (ε * |θ₁ a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ₂ a))) ''
      paramSpace K) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨θ'', hθ'', rfl⟩
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (add_nonneg (mul_nonneg hε (abs_nonneg _))
    (InformationTheory.binaryKLDiv_nonneg (mem_Icc_of_mem_paramSpace hθ'' a)
      (mem_paramSpace_iff.mp hθ₂ a)))

private lemma privDiv_nonneg_local {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (θ₁ : Fin K → ℝ)
    {θ₂ : Fin K → ℝ} (hθ₂ : θ₂ ∈ paramSpace K) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) :
    0 ≤ privDiv ε θ₁ θ₂ w := by
  refine le_csInf (Set.Nonempty.image _ ⟨θ₂, hθ₂⟩) ?_
  rintro _ ⟨θ'', hθ'', rfl⟩
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (add_nonneg (mul_nonneg hε (abs_nonneg _))
    (InformationTheory.binaryKLDiv_nonneg (mem_Icc_of_mem_paramSpace hθ'' a)
      (mem_paramSpace_iff.mp hθ₂ a)))

private lemma privDiv_le_eps_local {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {θ₁ θ₂ : Fin K → ℝ}
    (hθ₁ : θ₁ ∈ paramSpace K) (hθ₂ : θ₂ ∈ paramSpace K) {w : Fin K → ℝ} (hw : IsProbDist w) :
    privDiv ε θ₁ θ₂ w ≤ ε := by
  have hle : privDiv ε θ₁ θ₂ w ≤ ∑ a : Fin K, w a *
      (ε * |θ₁ a - θ₂ a| + InformationTheory.binaryKLDiv (θ₂ a) (θ₂ a)) :=
    csInf_le (bddBelow_privDiv_set hε θ₁ hθ₂ hw.nonneg) ⟨θ₂, hθ₂, rfl⟩
  refine hle.trans ?_
  calc (∑ a : Fin K, w a * (ε * |θ₁ a - θ₂ a| + InformationTheory.binaryKLDiv (θ₂ a) (θ₂ a)))
      ≤ ∑ a : Fin K, w a * ε := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.nonneg a)
        rw [InformationTheory.binaryKLDiv_self, add_zero]
        have h1 := mem_paramSpace_iff.mp hθ₁ a
        have h2 := mem_paramSpace_iff.mp hθ₂ a
        have habs : |θ₁ a - θ₂ a| ≤ 1 :=
          abs_sub_le_iff.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2],
            by linarith [h1.1, h1.2, h2.1, h2.2]⟩
        exact (mul_le_mul_of_nonneg_left habs hε).trans_eq (mul_one ε)
    _ = ε := by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- Density of unique-best-arm alternatives in `altSet θ_star`: nudging a maximizing arm strictly
inside `(0, 1)` produces `θ'_η ∈ altSet θ_star` with `HasUniqueBestArm θ'_η` and at most `ε η`
increase in `privDiv`. -/
theorem exists_hasUniqueBestArm_mem_altSet_privDiv_le {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε)
    {w : Fin K → ℝ} (hw : IsProbDist w) {θ_star θ' : Fin K → ℝ} (hθ_star : θ_star ∈ paramSpace K)
    (hθ' : θ' ∈ altSet θ_star) {η : ℝ} (hη : 0 < η) :
    ∃ θ'_η ∈ altSet θ_star, HasUniqueBestArm θ'_η ∧
      privDiv ε θ'_η θ_star w ≤ privDiv ε θ' θ_star w + ε * η := by
  classical
  obtain ⟨hθ'_param, c, hc_lt⟩ := mem_altSet_iff.mp hθ'
  obtain ⟨b, -, hb_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty θ'
  have hb_ge : ∀ a : Fin K, θ' a ≤ θ' b := fun a ↦ hb_max ▸ Finset.le_sup' θ' (Finset.mem_univ a)
  have hb_gt_star : θ' (bestArm θ_star) < θ' b := hc_lt.trans_le (hb_ge c)
  have hb_ne_star : b ≠ bestArm θ_star := fun heq ↦ lt_irrefl _ (heq ▸ hb_gt_star)
  have hb_Ioo := mem_paramSpace_iff.mp hθ'_param b
  let δ : ℝ := (1 / 2) * min η (1 - θ' b)
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min hη (sub_pos.mpr hb_Ioo.2))
  have hδ_le_η : δ ≤ η := by dsimp only [δ]; linarith [min_le_left η (1 - θ' b)]
  have hδ_lt_one : θ' b + δ < 1 := by
    dsimp only [δ]; linarith [min_le_right η (1 - θ' b), hb_Ioo.2]
  let θ'_η : Fin K → ℝ := Function.update θ' b (θ' b + δ)
  have hparam_η : θ'_η ∈ paramSpace K := by
    rw [mem_paramSpace_iff]
    intro a
    by_cases hab : a = b
    · subst hab
      simp only [θ'_η, Function.update_self, Set.mem_Ioo]
      exact ⟨by linarith [hb_Ioo.1], hδ_lt_one⟩
    · simp only [θ'_η, Function.update_of_ne hab]
      exact mem_paramSpace_iff.mp hθ'_param a
  have huniq_η : HasUniqueBestArm θ'_η := by
    refine ⟨b, fun a hab ↦ ?_⟩
    simp only [θ'_η, Function.update_self, Function.update_of_ne hab]
    linarith [hb_ge a]
  have halt_η : θ'_η ∈ altSet θ_star := by
    refine mem_altSet_iff.mpr ⟨hparam_η, b, ?_⟩
    simp only [θ'_η, Function.update_self, Function.update_of_ne hb_ne_star.symm]
    linarith
  refine ⟨θ'_η, halt_η, huniq_η, ?_⟩
  rw [← sub_le_iff_le_add]
  refine le_csInf (Set.Nonempty.image _ ⟨θ_star, hθ_star⟩) ?_
  rintro _ ⟨θ'', hθ'', rfl⟩
  have hle_η : privDiv ε θ'_η θ_star w ≤ ∑ a : Fin K, w a *
      (ε * |θ'_η a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)) :=
    csInf_le (bddBelow_privDiv_set hε θ'_η hθ_star hw.nonneg) ⟨θ'', hθ'', rfl⟩
  have hdiff : ∑ a : Fin K, w a *
        (ε * |θ'_η a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)) ≤
      (∑ a : Fin K, w a *
        (ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a))) + ε * η := by
    have hpt : ∀ a : Fin K, |θ'_η a - θ' a| ≤ η := fun a ↦ by
      by_cases hab : a = b
      · subst hab; simp [θ'_η, abs_of_pos hδ_pos, hδ_le_η]
      · simp [θ'_η, hab, hη.le]
    calc ∑ a : Fin K, w a *
          (ε * |θ'_η a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a))
        ≤ ∑ a : Fin K, (w a *
            (ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a)) +
            w a * (ε * η)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have htri : |θ'_η a - θ'' a| ≤ η + |θ' a - θ'' a| :=
            (abs_sub_le (θ'_η a) (θ' a) (θ'' a)).trans (by linarith [hpt a])
          have hmul := mul_le_mul_of_nonneg_left htri hε
          nlinarith [hw.nonneg a]
      _ = (∑ a : Fin K, w a *
            (ε * |θ' a - θ'' a| + InformationTheory.binaryKLDiv (θ'' a) (θ_star a))) + ε * η := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
  linarith

private noncomputable def bernEntropy (q : ℝ) : ℝ :=
  -(q * Real.log q + (1 - q) * Real.log (1 - q))

private lemma continuous_bernEntropy : Continuous bernEntropy :=
  (Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).neg

private lemma bernEntropy_one : bernEntropy 1 = 0 := by simp [bernEntropy]

private lemma bernEntropy_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ bernEntropy q := by
  have h1 : q * Real.log q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0 (Real.log_nonpos hq0 hq1)
  have h2 : (1 - q) * Real.log (1 - q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq1)
      (Real.log_nonpos (sub_nonneg.mpr hq1) (by linarith))
  dsimp only [bernEntropy]; linarith

private lemma tendsto_choose_bestArm_one {K : ℕ} [NeZero K] {π : (T : ℕ) → Policy K T}
    (hcons : IsConsistent π) {θ' : Fin K → ℝ} (hθ' : θ' ∈ paramSpace K)
    (huniq' : HasUniqueBestArm θ') :
    Tendsto (fun T : ℕ ↦ ((π T).interactionMeasure θ').real
      {tr : Transcript K T | tr.2 = bestArm θ'}) atTop (𝓝 1) := by
  have heq : (fun T : ℕ ↦ ((π T).interactionMeasure θ').real
      {tr : Transcript K T | tr.2 = bestArm θ'}) =
      fun T : ℕ ↦ 1 - (π T).errorProb θ' := by
    ext T
    have : IsProbabilityMeasure ((π T).interactionMeasure θ') :=
      (π T).isProbabilityMeasure_interactionMeasure hθ'
    let E : Set (Transcript K T) := {tr | tr.2 = bestArm θ'}
    have hcompl : Eᶜ = {tr : Transcript K T | tr.2 ≠ bestArm θ'} := rfl
    have hunion : ((π T).interactionMeasure θ').real E +
        ((π T).interactionMeasure θ').real Eᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right E.toFinite.measurableSet.compl,
        Set.union_compl_self, probReal_univ]
    rw [Policy.errorProb_def, ← hcompl]
    linarith
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hcons θ' hθ' huniq')

private lemma eventually_neg_div_log_errorProb_bounds {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε)
    {π : (T : ℕ) → Policy K T} (hcons : IsConsistent π) (hdp : ∀ T, (π T).IsEpsDP ε)
    {θ_star θ' : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star)
    (hθ'_alt : θ' ∈ altSet θ_star) (huniq' : HasUniqueBestArm θ') :
    ∀ᶠ T : ℕ in atTop,
      let q := ((π T).interactionMeasure θ').real {tr : Transcript K T | tr.2 = bestArm θ'}
      1 ≤ T ∧ 1 / 2 < q ∧ 0 ≤ -(1 / (T : ℝ)) * Real.log ((π T).errorProb θ_star) ∧
        -(1 / (T : ℝ)) * Real.log ((π T).errorProb θ_star) ≤
          (privDiv ε θ' θ_star (expectedAllocation θ' (π T)) +
            bernEntropy q / (T : ℝ)) / q := by
  have hθ'_param := (mem_altSet_iff.mp hθ'_alt).1
  have hq_lim := tendsto_choose_bestArm_one hcons hθ'_param huniq'
  have herr_lim := hcons θ_star hθ huniq
  filter_upwards [eventually_ge_atTop 1,
    hq_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    herr_lim.eventually (Iio_mem_nhds one_pos)] with T hT hq_gt herr
  have hq_pos : 0 < ((π T).interactionMeasure θ').real {tr : Transcript K T | tr.2 = bestArm θ'} :=
    by linarith
  have hp_lt : ((π T).interactionMeasure θ_star).real
      {tr : Transcript K T | tr.2 = bestArm θ'} < 1 := by
    have : IsProbabilityMeasure ((π T).interactionMeasure θ_star) :=
      (π T).isProbabilityMeasure_interactionMeasure hθ
    exact (measureReal_mono fun tr htr ↦ by
      dsimp at htr ⊢; rw [htr]; exact bestArm_ne_of_mem_altSet hθ'_alt).trans_lt herr
  obtain ⟨hp_pos, hp_le, hbound⟩ := neg_log_errorProb_le hT hε (hdp T) hθ hθ'_alt hq_pos hp_lt
  let q := ((π T).interactionMeasure θ').real {tr : Transcript K T | tr.2 = bestArm θ'}
  have hlog_np : Real.log ((π T).errorProb θ_star) ≤ 0 :=
    Real.log_nonpos (hp_pos.trans_le hp_le).le herr.le
  have hT_pos : (0 : ℝ) < T :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT))
  have hinv_nn : 0 ≤ (1 : ℝ) / (T : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hinv_nn
  have hrw : (1 / (T : ℝ)) * (((T : ℝ) * privDiv ε θ' θ_star (expectedAllocation θ' (π T)) -
      (q * Real.log q + (1 - q) * Real.log (1 - q))) / q) =
      (privDiv ε θ' θ_star (expectedAllocation θ' (π T)) + bernEntropy q / (T : ℝ)) / q := by
    dsimp only [bernEntropy]; field_simp [hT_pos.ne', hq_pos.ne']; ring
  exact ⟨hT, hq_gt, by nlinarith, by linarith⟩

/-- Under the consistency and `ε`-DP assumptions, the normalized negative log-error sequence
`T ↦ -(1 / T) * log ((π T).errorProb θ_star)` is eventually bounded below by `0`, hence cobounded
under `(· ≤ ·)` along `atTop`. -/
theorem isCoboundedUnder_neg_div_log_errorProb {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) {π : (T : ℕ) → Policy K T} (hcons : IsConsistent π)
    (hdp : ∀ T, (π T).IsEpsDP ε) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    (huniq : HasUniqueBestArm θ_star) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun T : ℕ ↦ -(1 / (T : ℝ)) * Real.log ((π T).errorProb θ_star)) := by
  obtain ⟨θ₀, hθ₀⟩ := altSet_nonempty hK θ_star
  obtain ⟨θ', hθ'_alt, huniq', -⟩ := exists_hasUniqueBestArm_mem_altSet_privDiv_le hε
    (isProbDist_pi_single (0 : Fin K)) hθ hθ₀ one_pos
  have hev := eventually_neg_div_log_errorProb_bounds hε hcons hdp hθ huniq hθ'_alt huniq'
  refine ⟨0, fun a ha ↦ ?_⟩
  obtain ⟨T, hT_bounds, haT⟩ := (hev.and (eventually_map.mp ha)).exists
  exact hT_bounds.2.2.1.trans haT

/-- Under the consistency and `ε`-DP assumptions, the normalized negative log-error sequence
`T ↦ -(1 / T) * log ((π T).errorProb θ_star)` is eventually bounded above along `atTop`. -/
theorem isBoundedUnder_neg_div_log_errorProb {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) {π : (T : ℕ) → Policy K T} (hcons : IsConsistent π)
    (hdp : ∀ T, (π T).IsEpsDP ε) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    (huniq : HasUniqueBestArm θ_star) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℕ ↦ -(1 / (T : ℝ)) * Real.log ((π T).errorProb θ_star)) := by
  obtain ⟨θ₀, hθ₀⟩ := altSet_nonempty hK θ_star
  obtain ⟨θ', hθ'_alt, huniq', -⟩ := exists_hasUniqueBestArm_mem_altSet_privDiv_le hε
    (isProbDist_pi_single (0 : Fin K)) hθ hθ₀ one_pos
  have hθ'_param := (mem_altSet_iff.mp hθ'_alt).1
  have hq_lim := tendsto_choose_bestArm_one hcons hθ'_param huniq'
  have hent_lim : Tendsto (fun T : ℕ ↦ bernEntropy
      (((π T).interactionMeasure θ').real {tr : Transcript K T | tr.2 = bestArm θ'}))
      atTop (𝓝 0) := by
    rw [← bernEntropy_one]
    exact (continuous_bernEntropy.tendsto 1).comp hq_lim
  refine ⟨2 * ε + 2, eventually_map.mpr ?_⟩
  filter_upwards [eventually_neg_div_log_errorProb_bounds hε hcons hdp hθ huniq hθ'_alt huniq',
    hent_lim.eventually (Iio_mem_nhds one_pos)] with T hT_bounds hent
  obtain ⟨hT, hq_gt, hu_nn, hle⟩ := hT_bounds
  let q := ((π T).interactionMeasure θ').real {tr : Transcript K T | tr.2 = bestArm θ'}
  have hq_gt' : 1 / 2 < q := hq_gt
  have hq_pos : 0 < q := by linarith
  have hq_le : q ≤ 1 := by
    have : IsProbabilityMeasure ((π T).interactionMeasure θ') :=
      (π T).isProbabilityMeasure_interactionMeasure hθ'_param
    exact measureReal_le_one
  have hpriv_le : privDiv ε θ' θ_star (expectedAllocation θ' (π T)) ≤ ε :=
    privDiv_le_eps_local hε hθ'_param hθ (isProbDist_expectedAllocation hT hθ'_param (π T))
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hent_div_le : bernEntropy q / (T : ℝ) ≤ 1 :=
    (div_le_self (bernEntropy_nonneg hq_pos.le hq_le) hT1).trans hent.le
  have hle' : (-(1 / (T : ℝ)) * Real.log ((π T).errorProb θ_star)) * q ≤
      privDiv ε θ' θ_star (expectedAllocation θ' (π T)) + bernEntropy q / (T : ℝ) :=
    (le_div_iff₀ hq_pos).mp hle
  linarith [mul_nonneg hu_nn (sub_nonneg.mpr hq_gt'.le)]

private lemma privDiv_eq_sum_bernoulliDiv_local {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (θ₁ : Fin K → ℝ)
    {θ₂ : Fin K → ℝ} (hθ₂ : θ₂ ∈ paramSpace K) {w : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) :
    privDiv ε θ₁ θ₂ w = ∑ a : Fin K, w a * bernoulliDiv ε (θ₁ a) (θ₂ a) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hsum_nn : 0 ≤ ∑ b : Fin K, w b := Finset.sum_nonneg fun b _ ↦ hw b
    have hden_pos : 0 < (∑ b : Fin K, w b) + 1 := by linarith
    have hex : ∀ a : Fin K, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
        ε * |θ₁ a - u| + InformationTheory.binaryKLDiv u (θ₂ a) <
          bernoulliDiv ε (θ₁ a) (θ₂ a) + δ / ((∑ b : Fin K, w b) + 1) := fun a ↦ by
      rw [bernoulliDiv_def]
      have hne : ((fun u : ℝ ↦ ε * |θ₁ a - u| + InformationTheory.binaryKLDiv u (θ₂ a)) ''
          Set.Ioo (0 : ℝ) 1).Nonempty := Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (div_pos hδ hden_pos))
      exact ⟨u, hu, hlt⟩
    choose u hu_mem hu_lt using hex
    have hle := csInf_le (bddBelow_privDiv_set hε θ₁ hθ₂ hw) ⟨u, mem_paramSpace_iff.mpr hu_mem, rfl⟩
    refine hle.trans ?_
    calc ∑ a : Fin K, w a * (ε * |θ₁ a - u a| + InformationTheory.binaryKLDiv (u a) (θ₂ a))
        ≤ ∑ a : Fin K, (w a * bernoulliDiv ε (θ₁ a) (θ₂ a) +
            w a * (δ / ((∑ b : Fin K, w b) + 1))) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          nlinarith [hw a, hu_lt a]
      _ = (∑ a : Fin K, w a * bernoulliDiv ε (θ₁ a) (θ₂ a)) +
          (∑ a : Fin K, w a) * (δ / ((∑ b : Fin K, w b) + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (∑ a : Fin K, w a * bernoulliDiv ε (θ₁ a) (θ₂ a)) + δ := by
          have hmul_le : (∑ a : Fin K, w a) * (δ / ((∑ b : Fin K, w b) + 1)) ≤ δ := by
            rw [← mul_div_assoc, div_le_iff₀ hden_pos]
            nlinarith
          linarith
  · refine le_csInf (Set.Nonempty.image _ ⟨θ₂, hθ₂⟩) ?_
    rintro _ ⟨θ'', hθ'', rfl⟩
    refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hw a)
    have hbdd : BddBelow ((fun u : ℝ ↦
        ε * |θ₁ a - u| + InformationTheory.binaryKLDiv u (θ₂ a)) '' Set.Ioo 0 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact add_nonneg (mul_nonneg hε (abs_nonneg _))
        (InformationTheory.binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu)
          (mem_paramSpace_iff.mp hθ₂ a))
    exact csInf_le hbdd ⟨θ'' a, mem_paramSpace_iff.mp hθ'' a, rfl⟩

/-- Fixed-budget private error-exponent lower bound under convergence of expected empirical
allocations `expectedAllocation θ (π T) → w_star` across `θ ∈ (0, 1)^K`. -/
theorem lowerBound_of_tendsto_expectedAllocation {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) {π : (T : ℕ) → Policy K T} (hcons : IsConsistent π)
    (hdp : ∀ T, (π T).IsEpsDP ε) {w_star : Fin K → ℝ} (hw : IsProbDist w_star)
    (halloc : ∀ θ ∈ paramSpace K, ∀ a : Fin K,
      Tendsto (fun T : ℕ ↦ expectedAllocation θ (π T) a) atTop (𝓝 (w_star a)))
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star) :
    limsup (fun T : ℕ ↦ -(1 / (T : ℝ)) * Real.log ((π T).errorProb θ_star)) atTop ≤
      optExponent ε θ_star := by
  let u (T : ℕ) : ℝ := -(1 / (T : ℝ)) * Real.log ((π T).errorProb θ_star)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_neg_div_log_errorProb hK hε hcons hdp hθ huniq
  have huniq_bound : ∀ θ' ∈ altSet θ_star, HasUniqueBestArm θ' →
      limsup u atTop ≤ privDiv ε θ' θ_star w_star := by
    intro θ' hθ'_alt huniq'
    have hθ'_param := (mem_altSet_iff.mp hθ'_alt).1
    let qFn (T : ℕ) : ℝ :=
      ((π T).interactionMeasure θ').real {tr : Transcript K T | tr.2 = bestArm θ'}
    have hq_lim : Tendsto qFn atTop (𝓝 1) :=
      tendsto_choose_bestArm_one hcons hθ'_param huniq'
    have hent_lim : Tendsto (fun T : ℕ ↦ bernEntropy (qFn T)) atTop (𝓝 0) := by
      rw [← bernEntropy_one]
      exact (continuous_bernEntropy.tendsto 1).comp hq_lim
    have hpriv_lim : Tendsto (fun T : ℕ ↦ privDiv ε θ' θ_star (expectedAllocation θ' (π T)))
        atTop (𝓝 (privDiv ε θ' θ_star w_star)) := by
      have hev_eq : ∀ᶠ T : ℕ in atTop,
          privDiv ε θ' θ_star (expectedAllocation θ' (π T)) =
            ∑ a : Fin K, expectedAllocation θ' (π T) a * bernoulliDiv ε (θ' a) (θ_star a) := by
        filter_upwards [eventually_ge_atTop 1] with T hT
        exact privDiv_eq_sum_bernoulliDiv_local hε θ' hθ
          (isProbDist_expectedAllocation hT hθ'_param (π T)).nonneg
      rw [tendsto_congr' hev_eq, privDiv_eq_sum_bernoulliDiv_local hε θ' hθ hw.nonneg]
      have hsum_lim : ∀ s : Finset (Fin K),
          Tendsto (fun T : ℕ ↦
            ∑ a ∈ s, expectedAllocation θ' (π T) a * bernoulliDiv ε (θ' a) (θ_star a))
            atTop (𝓝 (∑ a ∈ s, w_star a * bernoulliDiv ε (θ' a) (θ_star a))) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          simp_rw [Finset.sum_cons]
          exact ((halloc θ' hθ'_param a).mul_const _).add ih
      exact hsum_lim Finset.univ
    let v (T : ℕ) : ℝ :=
      (privDiv ε θ' θ_star (expectedAllocation θ' (π T)) + bernEntropy (qFn T) / (T : ℝ)) /
        qFn T
    have hv_lim : Tendsto v atTop (𝓝 (privDiv ε θ' θ_star w_star)) := by
      have hdivT : Tendsto (fun T : ℕ ↦ bernEntropy (qFn T) / (T : ℝ)) atTop (𝓝 0) := by
        simp_rw [div_eq_mul_inv]
        rw [show (0 : ℝ) = 0 * 0 by ring]
        exact hent_lim.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      dsimp only [v]
      rw [show privDiv ε θ' θ_star w_star = (privDiv ε θ' θ_star w_star + 0) / 1 by ring]
      exact Filter.Tendsto.div (hpriv_lim.add hdivT) hq_lim one_ne_zero
    have huv : ∀ᶠ T : ℕ in atTop, u T ≤ v T := by
      filter_upwards [eventually_neg_div_log_errorProb_bounds hε hcons hdp hθ huniq hθ'_alt huniq']
        with T hT_bounds
      exact hT_bounds.2.2.2
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    refine limsup_le_of_le hcobdd ?_
    filter_upwards [huv, hv_lim.eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ hδ))] with T h1 h2
    exact h1.trans h2.le
  have halt_bound : ∀ θ' ∈ altSet θ_star, limsup u atTop ≤ privDiv ε θ' θ_star w_star := by
    intro θ' hθ'_alt
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hη_pos : 0 < δ / (ε + 1) := div_pos hδ (by linarith)
    obtain ⟨θ'_η, halt_η, huniq_η, hpriv_η⟩ :=
      exists_hasUniqueBestArm_mem_altSet_privDiv_le hε hw hθ hθ'_alt hη_pos
    have h1 := huniq_bound θ'_η halt_η huniq_η
    have h2 : ε * (δ / (ε + 1)) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hinf_le : limsup u atTop ≤
      sInf ((fun θ' : Fin K → ℝ ↦ privDiv ε θ' θ_star w_star) '' altSet θ_star) := by
    refine le_csInf (Set.Nonempty.image _ (altSet_nonempty hK θ_star)) ?_
    rintro _ ⟨θ', hθ', rfl⟩
    exact halt_bound θ' hθ'
  have hbdd_sup : BddAbove
      ((fun w : Fin K → ℝ ↦ sInf ((fun θ' : Fin K → ℝ ↦ privDiv ε θ' θ_star w) '' altSet θ_star)) ''
        {w : Fin K → ℝ | IsProbDist w}) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨w, hw', rfl⟩
    obtain ⟨θ₀, hθ₀⟩ := altSet_nonempty hK θ_star
    have hbdd₀ : BddBelow ((fun θ' : Fin K → ℝ ↦ privDiv ε θ' θ_star w) '' altSet θ_star) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨θ', _, rfl⟩
      exact privDiv_nonneg_local hε θ' hθ hw'.nonneg
    exact (csInf_le hbdd₀ ⟨θ₀, hθ₀, rfl⟩).trans
      (privDiv_le_eps_local hε (mem_altSet_iff.mp hθ₀).1 hθ hw')
  exact hinf_le.trans (le_csSup hbdd_sup ⟨w_star, hw, rfl⟩)

/-- Fixed-budget differentially private best-arm identification lower bound: if `π` is consistent
and `ε`-DP and the empirical pull proportions `N_{a, T} / T` converge almost surely to `w_star a`
under `Measure.infinitePi (fun T ↦ (π T).interactionMeasure θ)` for every `θ ∈ (0, 1)^K`, then
`limsup_{T → ∞} -(1 / T) * log ((π T).errorProb θ_star) ≤ optExponent ε θ_star`. -/
theorem lowerBound {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    {π : (T : ℕ) → Policy K T} (hcons : IsConsistent π) (hdp : ∀ T, (π T).IsEpsDP ε)
    {w_star : Fin K → ℝ} (hw : IsProbDist w_star)
    (halloc : ∀ θ ∈ paramSpace K, ∀ a : Fin K,
      ∀ᵐ ω ∂MeasureTheory.Measure.infinitePi (fun T : ℕ ↦ (π T).interactionMeasure θ),
        Tendsto (fun T : ℕ ↦ (armPullCount (ω T).1 a T : ℝ) / (T : ℝ)) atTop (𝓝 (w_star a)))
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star) :
    limsup (fun T : ℕ ↦ -(1 / (T : ℝ)) * Real.log ((π T).errorProb θ_star)) atTop ≤
      optExponent ε θ_star := by
  refine lowerBound_of_tendsto_expectedAllocation hK hε hcons hdp hw (fun θ hθ_in a ↦ ?_) hθ huniq
  let μ : (T : ℕ) → Measure (Transcript K T) := fun T ↦ (π T).interactionMeasure θ
  have : ∀ T : ℕ, IsProbabilityMeasure (μ T) :=
    fun T ↦ (π T).isProbabilityMeasure_interactionMeasure hθ_in
  let P := Measure.infinitePi μ
  let F (T : ℕ) (ω : (T : ℕ) → Transcript K T) : ℝ :=
    (armPullCount (ω T).1 a T : ℝ) / (T : ℝ)
  have hF_meas : ∀ T : ℕ, Measurable (F T) := fun T ↦
    (measurable_of_finite (fun tr : Transcript K T ↦
      (armPullCount tr.1 a T : ℝ) / (T : ℝ))).comp (measurable_pi_apply T)
  have hF_bound : ∀ T : ℕ, ∀ ω, ‖F T ω‖ ≤ (1 : ℝ) := fun T ω ↦ by
    dsimp only [F]
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hT0 : T = 0
    · subst hT0; simp
    · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      rw [div_le_one hT_pos]
      exact_mod_cast (armPullCount_le (ω T).1 a T).trans (min_le_right T T)
  have hint_eq : ∀ T : ℕ, ∫ ω, F T ω ∂P = expectedAllocation θ (π T) a := fun T ↦ by
    let g (tr : Transcript K T) : ℝ := (armPullCount tr.1 a T : ℝ) / (T : ℝ)
    have hmap := Measure.infinitePi_map_eval μ T
    have hg_meas : Measurable g := measurable_of_finite g
    calc ∫ ω, g (ω T) ∂P
        = ∫ tr, g tr ∂(P.map (fun ω ↦ ω T)) :=
          (integral_map (measurable_pi_apply T).aemeasurable hg_meas.aestronglyMeasurable).symm
      _ = ∫ tr, g tr ∂(μ T) := by rw [hmap]
      _ = expectedAllocation θ (π T) a := by
          rw [integral_fintype Integrable.of_finite]
          dsimp only [μ, g, expectedAllocation]
          refine Finset.sum_congr rfl fun tr _ ↦ ?_
          rw [(π T).interactionMeasure_of_mem_Icc (mem_Icc_of_mem_paramSpace hθ_in),
            Policy.interactionPMF_def, IsProbDist.measureReal_toMeasure_toPMF_singleton,
            smul_eq_mul]
  have hdct := tendsto_integral_filter_of_norm_le_const (μ := P) (l := atTop)
    (Eventually.of_forall fun T ↦ (hF_meas T).aestronglyMeasurable)
    ⟨1, Eventually.of_forall fun T ↦ Eventually.of_forall (hF_bound T)⟩
    (halloc θ hθ_in a)
  simp only [integral_const, probReal_univ, one_smul] at hdct
  simpa only [hint_eq] using hdct

end Papers.arxiv_2610_04600
