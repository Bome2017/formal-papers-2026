module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Zhengyi Wang, Leila Zerrouki,
   Daniel Delahaye, "Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework
   to Counter Regulation Cascading in Pre-tactical Air Traffic Flow Management",
   arXiv:2604.19641v1, https://arxiv.org/abs/2604.19641v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Regularized Policy Optimization and PUCT Gradient Link for Regulation Zero 2

Formalizes the nested forward/reverse Kullback–Leibler regularized policy optimization framework
and the Predictor + Upper Confidence Trees (PUCT) selection gradient link from Hoang, Wang,
Zerrouki, and Delahaye, *Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework
to Counter Regulation Cascading in Pre-tactical Air Traffic Flow Management* (`arXiv:2604.19641v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_19641.pmfKLDiv`, `Papers.arxiv_2604_19641.pmfKLDiv_eq_klDiv`,
  `Papers.arxiv_2604_19641.pmfKLDiv_eq_zero_iff`, `Papers.arxiv_2604_19641.pmfKLDiv_ne_top_iff`,
  `Papers.arxiv_2604_19641.toReal_pmfKLDiv`: discrete `PMF` wrapper for
  `InformationTheory.klDiv` on the discrete measurable space `⊤` and finite-sum evaluation.
- `Papers.arxiv_2604_19641.factoredPolicy`, `Papers.arxiv_2604_19641.policyRegularizer`,
  `Papers.arxiv_2604_19641.expectedBackupValue`, `Papers.arxiv_2604_19641.regularizedObjEReal`,
  `Papers.arxiv_2604_19641.regularizedObjReal`: factored hotspot-proposal policies and mixed
  forward/reverse KL-regularized state backup objective.
- `Papers.arxiv_2604_19641.existsUnique_innerMultiplier`,
  `Papers.arxiv_2604_19641.innerMultiplier`, `Papers.arxiv_2604_19641.optProposalPMF`,
  `Papers.arxiv_2604_19641.innerOptValue`, `Papers.arxiv_2604_19641.optHotspotPMF`,
  `Papers.arxiv_2604_19641.outerOptValue`,
  `Papers.arxiv_2604_19641.proposition_regularized_policy_decomposition`: closed-form inner
  reverse-KL proposal policy, outer forward-KL Boltzmann hotspot policy, and full nested policy
  optimization characterization.
- `Papers.arxiv_2604_19641.puctScore`, `Papers.arxiv_2604_19641.empiricalProposalPMF`,
  `Papers.arxiv_2604_19641.puctCoordObjective`,
  `Papers.arxiv_2604_19641.hasDerivAt_puctCoordObjective`,
  `Papers.arxiv_2604_19641.deriv_puctCoordObjective_le_iff_puctScore_le`,
  `Papers.arxiv_2604_19641.isMax_deriv_iff_isMax_puctScore`: PUCT proposal selection rule,
  Laplace-smoothed visit policy, and exact coordinate-gradient equivalence.

## Source correspondence

- Section III-C4: `puctScore`.
- Appendix A.1: `factoredPolicy`, `policyRegularizer`,
  `expectedBackupValue`, `regularizedObjEReal`, `regularizedObjReal`.
- Appendix A.1, Proposition 1:
  `existsUnique_innerMultiplier`, `innerMultiplier`, `optProposalWeight`, `optProposalPMF`,
  `innerOptValue`, `innerOptValue_sub_reverse_kl_eq`, `inner_reverse_kl_le_innerOptValue`,
  `inner_reverse_kl_eq_innerOptValue_iff`, `iSup_inner_reverse_kl_eq`, `optHotspotWeight`,
  `optHotspotPMF`, `optHotspotPMF_eq_gibbsPMF`, `outerOptValue`, `outerOptValue_eq_softMax`,
  `outerOptValue_sub_forward_kl_eq`, `proposition_regularized_policy_decomposition`.
- Appendix A.1, PUCT gradient identity (Eq. 43): `empiricalProposalWeight`, `empiricalProposalPMF`,
  `puctMultiplier`, `perturbedVisitCount`, `puctCoordObjective`, `hasDerivAt_puctCoordObjective`,
  `deriv_puctCoordObjective_le_iff_puctScore_le`, `isMax_deriv_iff_isMax_puctScore`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_19641

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Discrete `PMF` Bridge to `InformationTheory.klDiv` -/

/-- Kullback–Leibler divergence $D_{\mathrm{KL}}(p \parallel q) \in [0, \infty]$ between discrete
probability mass functions `p` and `q` on the discrete measurable space `⊤`. -/
def pmfKLDiv {α : Type*} (p q : PMF α) : ℝ≥0∞ :=
  @InformationTheory.klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q)

/-- Definitional unfolding of `pmfKLDiv` in terms of `InformationTheory.klDiv` on `⊤`. -/
lemma pmfKLDiv_def {α : Type*} (p q : PMF α) :
    pmfKLDiv p q = @InformationTheory.klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q) :=
  (rfl)

/-- On any discrete measurable space, `pmfKLDiv p q` agrees with `InformationTheory.klDiv` of
`p.toMeasure` and `q.toMeasure`. -/
lemma pmfKLDiv_eq_klDiv {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] (p q : PMF α) :
    pmfKLDiv p q = InformationTheory.klDiv p.toMeasure q.toMeasure := by
  rename_i m hm
  have htop : m = ⊤ :=
    MeasurableSpace.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ hm.forall_measurableSet s⟩
  subst htop; rfl

/-- The Kullback–Leibler divergence from any `p : PMF α` to itself is zero. -/
@[simp, grind =]
lemma pmfKLDiv_self {α : Type*} (p : PMF α) : pmfKLDiv p p = 0 := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  rw [pmfKLDiv_eq_klDiv, InformationTheory.klDiv_self]

/-- Converse Gibbs' inequality for `PMF`: `pmfKLDiv p q = 0` if and only if `p = q`. -/
lemma pmfKLDiv_eq_zero_iff {α : Type*} {p q : PMF α} : pmfKLDiv p q = 0 ↔ p = q := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  rw [pmfKLDiv_eq_klDiv, InformationTheory.klDiv_eq_zero_iff, PMF.toMeasure_inj]

private lemma toMeasure_ac_iff {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p q : PMF α) : p.toMeasure ≪ q.toMeasure ↔ ∀ a, p a ≠ 0 → q a ≠ 0 := by
  refine ⟨fun hac a hpa hqa ↦ hpa ?_, fun h ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · have hq0 : q.toMeasure {a} = 0 := by
      rw [q.toMeasure_apply_singleton a (measurableSet_singleton a), hqa]
    exact (p.toMeasure_apply_singleton a (measurableSet_singleton a)).symm.trans (hac hq0)
  · rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases has : a ∈ s
    · have hqa : q a = 0 := by simpa [has] using hqs a
      have hpa : p a = 0 := by by_contra hne; exact h a hne hqa
      simp [has, hpa]
    · simp [has]

/-- On a finite type, `pmfKLDiv p q` is finite if and only if the support of `p` is contained in
the support of `q`. -/
lemma pmfKLDiv_ne_top_iff {α : Type*} [Finite α] (p q : PMF α) :
    pmfKLDiv p q ≠ ⊤ ↔ ∀ a, p a ≠ 0 → q a ≠ 0 := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  rw [pmfKLDiv_eq_klDiv, InformationTheory.klDiv_ne_top_iff, toMeasure_ac_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Integrable.of_finite⟩⟩

/-- Finite-sum formula for `(pmfKLDiv p q).toReal` whenever `p` is absolutely continuous with
respect to `q` on a finite type. -/
lemma toReal_pmfKLDiv {α : Type*} [Fintype α] {p q : PMF α} (hac : ∀ a, p a ≠ 0 → q a ≠ 0) :
    (pmfKLDiv p q).toReal = ∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  have hac' : p.toMeasure ≪ q.toMeasure := (toMeasure_ac_iff p q).mpr hac
  rw [pmfKLDiv_eq_klDiv, InformationTheory.toReal_klDiv_of_measure_eq hac' (by simp),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hp : p.toMeasure.real {a} = (p a).toReal := by
    simp [Measure.real, p.toMeasure_apply_singleton a (measurableSet_singleton a)]
  have hq : q.toMeasure.real {a} = (q a).toReal := by
    simp [Measure.real, q.toMeasure_apply_singleton a (measurableSet_singleton a)]
  by_cases hpa : p a = 0
  · simp [smul_eq_mul, hp, hpa]
  · have hq_meas : q.toMeasure {a} ≠ 0 := by
      rw [q.toMeasure_apply_singleton a (measurableSet_singleton a)]; exact hac a hpa
    rw [smul_eq_mul,
      Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure a hq_meas
        (measure_ne_top _ _), hp, hq]

/-! ### Factored Policies and Mixed Forward/Reverse KL-Regularized Objective -/

/-- Factored joint policy $\pi(h, r) = \pi_H(h)\,\pi_R(r \mid h)$ over hotspots `H` and conditional
regulation proposals `R`. -/
def factoredPolicy {H R : Type*} (πH : PMF H) (πR : H → PMF R) : PMF (H × R) :=
  πH.bind fun h ↦ (πR h).map (Prod.mk h)

/-- Definitional unfolding of `factoredPolicy`. -/
lemma factoredPolicy_def {H R : Type*} (πH : PMF H) (πR : H → PMF R) :
    factoredPolicy πH πR = πH.bind fun h ↦ (πR h).map (Prod.mk h) := (rfl)

/-- Pointwise mass of `factoredPolicy πH πR` at a hotspot-proposal pair `p = (h, r)`. -/
@[simp, grind =]
lemma factoredPolicy_apply {H R : Type*} (πH : PMF H) (πR : H → PMF R) (p : H × R) :
    factoredPolicy πH πR p = πH p.1 * πR p.1 p.2 := by
  classical
  rw [factoredPolicy_def, PMF.bind_apply, tsum_eq_single p.1]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single p.2]
    · simp
    · intro r hr; simp [Prod.ext_iff, Ne.symm hr]
  · intro h hh
    have hmap : ((πR h).map (Prod.mk h)) p = 0 := by
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun r ↦ by simp [Prod.ext_iff, Ne.symm hh]
    rw [hmap, mul_zero]

/-- Real-valued pointwise mass of `factoredPolicy πH πR` at `p = (h, r)`. -/
@[grind =]
lemma toReal_factoredPolicy_apply {H R : Type*} (πH : PMF H) (πR : H → PMF R) (p : H × R) :
    (factoredPolicy πH πR p).toReal = (πH p.1).toReal * (πR p.1 p.2).toReal := by
  rw [factoredPolicy_apply, ENNReal.toReal_mul]

/-- Mixed forward/reverse KL regularizer
$\Omega(\pi) = \tau_H D_{\mathrm{KL}}(\pi_H \parallel P_H) +
\sum_h \pi_H(h)\,\lambda_R(h)\,D_{\mathrm{KL}}(P_R(\cdot \mid h) \parallel \pi_R(\cdot \mid h))$
valued in `ℝ≥0∞`. -/
def policyRegularizer {H R : Type*} [Fintype H] (τH : ℝ) (lamR : H → ℝ) (PH : PMF H)
    (PR : H → PMF R) (πH : PMF H) (πR : H → PMF R) : ℝ≥0∞ :=
  ENNReal.ofReal τH * pmfKLDiv πH PH +
    ∑ h : H, πH h * ENNReal.ofReal (lamR h) * pmfKLDiv (PR h) (πR h)

/-- Definitional unfolding of `policyRegularizer`. -/
lemma policyRegularizer_def {H R : Type*} [Fintype H] (τH : ℝ) (lamR : H → ℝ) (PH : PMF H)
    (PR : H → PMF R) (πH : PMF H) (πR : H → PMF R) :
    policyRegularizer τH lamR PH PR πH πR =
      ENNReal.ofReal τH * pmfKLDiv πH PH +
        ∑ h : H, πH h * ENNReal.ofReal (lamR h) * pmfKLDiv (PR h) (πR h) := (rfl)

/-- Expected backup value $\mathbb{E}_{(h, r) \sim \pi}[q(h, r)]$ of a joint policy `π`. -/
def expectedBackupValue {H R : Type*} [Fintype H] [Fintype R] (q : H → R → ℝ)
    (π : PMF (H × R)) : ℝ :=
  ∑ h : H, ∑ r : R, (π (h, r)).toReal * q h r

/-- Definitional unfolding of `expectedBackupValue`. -/
lemma expectedBackupValue_def {H R : Type*} [Fintype H] [Fintype R] (q : H → R → ℝ)
    (π : PMF (H × R)) :
    expectedBackupValue q π = ∑ h : H, ∑ r : R, (π (h, r)).toReal * q h r := (rfl)

/-- Iterated expectation expansion of `expectedBackupValue` on `factoredPolicy πH πR`. -/
lemma expectedBackupValue_factoredPolicy {H R : Type*} [Fintype H] [Fintype R] (q : H → R → ℝ)
    (πH : PMF H) (πR : H → PMF R) :
    expectedBackupValue q (factoredPolicy πH πR) =
      ∑ h : H, (πH h).toReal * ∑ r : R, (πR h r).toReal * q h r := by
  simp only [expectedBackupValue, toReal_factoredPolicy_apply, Finset.mul_sum, mul_assoc]

/-- Extended-real KL-regularized policy objective
$\mathbb{E}_{(h, r) \sim \pi}[q(h, r)] - \Omega(\pi) \in \overline{\mathbb{R}}$ over all factored
policies `(πH, πR)`. -/
def regularizedObjEReal {H R : Type*} [Fintype H] [Fintype R] (q : H → R → ℝ) (τH : ℝ)
    (lamR : H → ℝ) (PH : PMF H) (PR : H → PMF R) (πH : PMF H) (πR : H → PMF R) : EReal :=
  (expectedBackupValue q (factoredPolicy πH πR) : EReal) -
    (policyRegularizer τH lamR PH PR πH πR).toEReal

/-- Definitional unfolding of `regularizedObjEReal`. -/
lemma regularizedObjEReal_def {H R : Type*} [Fintype H] [Fintype R] (q : H → R → ℝ) (τH : ℝ)
    (lamR : H → ℝ) (PH : PMF H) (PR : H → PMF R) (πH : PMF H) (πR : H → PMF R) :
    regularizedObjEReal q τH lamR PH PR πH πR =
      (expectedBackupValue q (factoredPolicy πH πR) : EReal) -
        (policyRegularizer τH lamR PH PR πH πR).toEReal := (rfl)

/-- Real-valued KL-regularized policy objective for policies with finite KL regularizer. -/
def regularizedObjReal {H R : Type*} [Fintype H] [Fintype R] (q : H → R → ℝ) (τH : ℝ)
    (lamR : H → ℝ) (PH : PMF H) (PR : H → PMF R) (πH : PMF H) (πR : H → PMF R) : ℝ :=
  expectedBackupValue q (factoredPolicy πH πR) - (policyRegularizer τH lamR PH PR πH πR).toReal

/-- Definitional unfolding of `regularizedObjReal`. -/
lemma regularizedObjReal_def {H R : Type*} [Fintype H] [Fintype R] (q : H → R → ℝ) (τH : ℝ)
    (lamR : H → ℝ) (PH : PMF H) (PR : H → PMF R) (πH : PMF H) (πR : H → PMF R) :
    regularizedObjReal q τH lamR PH PR πH πR =
      expectedBackupValue q (factoredPolicy πH πR) -
        (policyRegularizer τH lamR PH PR πH πR).toReal := (rfl)

private lemma coe_toReal_eq_toEReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ((x.toReal : ℝ) : EReal) = x.toEReal := by
  cases x with
  | top => exact absurd rfl hx
  | coe _ => rfl

/-- When `policyRegularizer τH lamR PH PR πH πR ≠ ⊤`, casting `regularizedObjReal` into `EReal`
agrees with `regularizedObjEReal`. -/
lemma coe_regularizedObjReal {H R : Type*} [Fintype H] [Fintype R] (q : H → R → ℝ) (τH : ℝ)
    (lamR : H → ℝ) (PH : PMF H) (PR : H → PMF R) (πH : PMF H) (πR : H → PMF R)
    (hfin : policyRegularizer τH lamR PH PR πH πR ≠ ⊤) :
    (regularizedObjReal q τH lamR PH PR πH πR : EReal) =
      regularizedObjEReal q τH lamR PH PR πH πR := by
  rw [regularizedObjReal_def, regularizedObjEReal_def, EReal.coe_sub, coe_toReal_eq_toEReal hfin]

/-! ### Inner Reverse-KL Proposal Optimization -/

section InnerOptimization

variable {R : Type*} [Fintype R] [Nonempty R]

private lemma sum_proposal_strictAnti (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) {α₁ α₂ : ℝ} (hα₁ : ∀ r, qH r < α₁) (hlt : α₁ < α₂) :
    (∑ r : R, lamH * (PR r).toReal / (α₂ - qH r)) <
      ∑ r : R, lamH * (PR r).toReal / (α₁ - qH r) :=
  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦
    div_lt_div_of_pos_left (mul_pos hlam (ENNReal.toReal_pos (hPR r) (PR.apply_ne_top r)))
      (sub_pos.mpr (hα₁ r)) (sub_lt_sub_right hlt (qH r))

/-- Existence and uniqueness of the normalizing Lagrange multiplier $\alpha > \max_r q_H(r)$
satisfying $\sum_{r \in R} \frac{\lambda_H P_R(r)}{\alpha - q_H(r)} = 1$. -/
theorem existsUnique_innerMultiplier (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) :
    ∃! α : ℝ, (∀ r, qH r < α) ∧ ∑ r : R, lamH * (PR r).toReal / (α - qH r) = 1 := by
  set M := Finset.univ.sup' Finset.univ_nonempty qH
  obtain ⟨r₀, _, hr₀M⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty qH
  have hpr₀_pos : 0 < (PR r₀).toReal := ENNReal.toReal_pos (hPR r₀) (PR.apply_ne_top r₀)
  have hpr₀_le : (PR r₀).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (PR.coe_le_one r₀)
  set a := M + lamH * (PR r₀).toReal / 2
  set b := M + lamH
  have hMa : M < a := by dsimp [a]; linarith [mul_pos hlam hpr₀_pos]
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  set f : ℝ → ℝ := fun α ↦ ∑ r : R, lamH * (PR r).toReal / (α - qH r)
  have hcont : ContinuousOn f (Set.Icc a b) := by
    classical
    dsimp [f]
    refine Finset.induction_on Finset.univ (by simpa using continuousOn_const) fun r s hrs ih ↦ ?_
    simp only [Finset.sum_insert hrs]
    refine ContinuousOn.add ?_ ih
    exact ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) fun α hα ↦
      sub_ne_zero.mpr (lt_of_le_of_lt (Finset.le_sup' qH (Finset.mem_univ r))
        (lt_of_lt_of_le hMa hα.1)).ne'
  have hfa : 1 ≤ f a := by
    have hnn : ∀ r ∈ (Finset.univ : Finset R), 0 ≤ lamH * (PR r).toReal / (a - qH r) :=
      fun r _ ↦ div_nonneg (mul_nonneg hlam.le ENNReal.toReal_nonneg)
        (sub_nonneg.mpr ((Finset.le_sup' qH (Finset.mem_univ r)).trans hMa.le))
    have hsingle := Finset.single_le_sum hnn (Finset.mem_univ r₀)
    have hsub : a - qH r₀ = lamH * (PR r₀).toReal / 2 := by dsimp [a]; linarith [hr₀M]
    have hne : lamH * (PR r₀).toReal ≠ 0 := (mul_pos hlam hpr₀_pos).ne'
    have htwo : lamH * (PR r₀).toReal / (a - qH r₀) = 2 := by rw [hsub]; field_simp
    linarith
  have hfb : f b ≤ 1 := by
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans_eq (PMF.sum_toReal_eq_one PR)
    have hden : lamH ≤ b - qH r := by dsimp [b]; linarith [Finset.le_sup' qH (Finset.mem_univ r)]
    exact (div_le_div_of_nonneg_left (mul_nonneg hlam.le ENNReal.toReal_nonneg) hlam
      hden).trans_eq (mul_div_cancel_left₀ _ hlam.ne')
  obtain ⟨α, hα_mem, hfα⟩ := intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  have hα_gt : ∀ r, qH r < α := fun r ↦
    lt_of_le_of_lt (Finset.le_sup' qH (Finset.mem_univ r)) (lt_of_lt_of_le hMa hα_mem.1)
  refine ⟨α, ⟨hα_gt, hfα⟩, fun α' ⟨hα'_gt, hfα'⟩ ↦ ?_⟩
  rcases lt_trichotomy α' α with hlt | rfl | hgt
  · linarith [sum_proposal_strictAnti qH hlam PR hPR hα'_gt hlt, hfα, hfα']
  · rfl
  · linarith [sum_proposal_strictAnti qH hlam PR hPR hα_gt hgt, hfα, hfα']

/-- Unique normalizing Lagrange multiplier $\alpha_H > \max_{r \in R} q_H(r)$ for the inner
reverse-KL proposal problem. -/
def innerMultiplier (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) : ℝ :=
  (existsUnique_innerMultiplier qH hlam PR hPR).choose

/-- Every action value `qH r` is strictly dominated by `innerMultiplier`. -/
lemma innerMultiplier_gt (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (r : R) : qH r < innerMultiplier qH hlam PR hPR :=
  (existsUnique_innerMultiplier qH hlam PR hPR).choose_spec.1.1 r

/-- Normalization identity $\sum_{r \in R} \frac{\lambda_H P_R(r)}{\alpha_H - q_H(r)} = 1$ for
`innerMultiplier`. -/
lemma sum_innerMultiplier_eq_one (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) :
    ∑ r : R, lamH * (PR r).toReal / (innerMultiplier qH hlam PR hPR - qH r) = 1 :=
  (existsUnique_innerMultiplier qH hlam PR hPR).choose_spec.1.2

/-- Uniqueness characterization of `innerMultiplier`. -/
lemma innerMultiplier_unique (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) {α : ℝ} (hgt : ∀ r, qH r < α)
    (hsum : ∑ r : R, lamH * (PR r).toReal / (α - qH r) = 1) :
    α = innerMultiplier qH hlam PR hPR :=
  (existsUnique_innerMultiplier qH hlam PR hPR).choose_spec.2 α ⟨hgt, hsum⟩

/-- Closed-form optimal reverse-KL proposal weight
$\bar{\pi}_R(r) = \frac{\lambda_H P_R(r)}{\alpha_H - q_H(r)}$. -/
def optProposalWeight (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (r : R) : ℝ :=
  lamH * (PR r).toReal / (innerMultiplier qH hlam PR hPR - qH r)

/-- Definitional unfolding of `optProposalWeight`. -/
lemma optProposalWeight_def (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (r : R) :
    optProposalWeight qH hlam PR hPR r =
      lamH * (PR r).toReal / (innerMultiplier qH hlam PR hPR - qH r) := (rfl)

/-- Strict positivity of every optimal reverse-KL proposal weight. -/
lemma optProposalWeight_pos (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (r : R) : 0 < optProposalWeight qH hlam PR hPR r :=
  div_pos (mul_pos hlam (ENNReal.toReal_pos (hPR r) (PR.apply_ne_top r)))
    (sub_pos.mpr (innerMultiplier_gt qH hlam PR hPR r))

/-- Nonnegativity of every optimal reverse-KL proposal weight. -/
lemma optProposalWeight_nonneg (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (r : R) : 0 ≤ optProposalWeight qH hlam PR hPR r :=
  (optProposalWeight_pos qH hlam PR hPR r).le

/-- The optimal reverse-KL proposal weights sum to `1`. -/
@[simp, grind =]
lemma sum_optProposalWeight (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) : ∑ r : R, optProposalWeight qH hlam PR hPR r = 1 :=
  sum_innerMultiplier_eq_one qH hlam PR hPR

/-- Optimal reverse-KL proposal probability mass function $\bar{\pi}_R$ on `R`. -/
def optProposalPMF (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) : PMF R :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (optProposalWeight qH hlam PR hPR r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ optProposalWeight_nonneg qH hlam PR hPR r,
      sum_optProposalWeight, ENNReal.ofReal_one])

/-- Definitional unfolding of `optProposalPMF`. -/
lemma optProposalPMF_def (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) :
    optProposalPMF qH hlam PR hPR =
      PMF.ofFintype (fun r ↦ ENNReal.ofReal (optProposalWeight qH hlam PR hPR r)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ optProposalWeight_nonneg qH hlam PR hPR r,
          sum_optProposalWeight, ENNReal.ofReal_one]) := (rfl)

/-- Pointwise evaluation of `optProposalPMF` in `ℝ≥0∞`. -/
lemma optProposalPMF_apply (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (r : R) :
    optProposalPMF qH hlam PR hPR r = ENNReal.ofReal (optProposalWeight qH hlam PR hPR r) := (rfl)

/-- Converting `optProposalPMF qH hlam PR hPR r` to `ℝ` recovers `optProposalWeight`. -/
@[simp, grind =]
lemma toReal_optProposalPMF_apply (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (r : R) :
    (optProposalPMF qH hlam PR hPR r).toReal = optProposalWeight qH hlam PR hPR r :=
  ENNReal.toReal_ofReal (optProposalWeight_nonneg qH hlam PR hPR r)

/-- Every proposal receives nonzero probability under `optProposalPMF`. -/
lemma optProposalPMF_ne_zero (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (r : R) : optProposalPMF qH hlam PR hPR r ≠ 0 := by
  rw [optProposalPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (optProposalWeight_pos qH hlam PR hPR r)).ne'

/-- Closed-form optimal value
$U_H = \alpha_H - \lambda_H - \lambda_H \sum_{r \in R} P_R(r)\log((\alpha_H - q_H(r))/\lambda_H)$
of the inner reverse-KL proposal optimization problem. -/
def innerOptValue (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) : ℝ :=
  innerMultiplier qH hlam PR hPR - lamH -
    lamH * ∑ r : R, (PR r).toReal * Real.log ((innerMultiplier qH hlam PR hPR - qH r) / lamH)

/-- Definitional unfolding of `innerOptValue`. -/
lemma innerOptValue_def (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) :
    innerOptValue qH hlam PR hPR =
      innerMultiplier qH hlam PR hPR - lamH -
        lamH * ∑ r : R, (PR r).toReal *
          Real.log ((innerMultiplier qH hlam PR hPR - qH r) / lamH) :=
  (rfl)

/-- Evaluating the inner reverse-KL objective at `optProposalPMF` yields `innerOptValue`. -/
theorem inner_reverse_kl_optProposalPMF (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) :
    (∑ r : R, (optProposalPMF qH hlam PR hPR r).toReal * qH r) -
        lamH * (pmfKLDiv PR (optProposalPMF qH hlam PR hPR)).toReal =
      innerOptValue qH hlam PR hPR := by
  let α := innerMultiplier qH hlam PR hPR
  have hexp : ∑ r : R, (optProposalPMF qH hlam PR hPR r).toReal * qH r = α - lamH := by
    have hpt : ∀ r : R, (optProposalPMF qH hlam PR hPR r).toReal * qH r =
        optProposalWeight qH hlam PR hPR r * α - lamH * (PR r).toReal := fun r ↦ by
      rw [toReal_optProposalPMF_apply, optProposalWeight_def]
      have hden : α - qH r ≠ 0 := (sub_pos.mpr (innerMultiplier_gt qH hlam PR hPR r)).ne'
      dsimp [α] at hden ⊢
      field_simp; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_optProposalWeight, PMF.sum_toReal_eq_one, one_mul, mul_one]
  have hkl : (pmfKLDiv PR (optProposalPMF qH hlam PR hPR)).toReal =
      ∑ r : R, (PR r).toReal * Real.log ((α - qH r) / lamH) := by
    rw [toReal_pmfKLDiv fun r _ ↦ optProposalPMF_ne_zero qH hlam PR hPR r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 2
    rw [toReal_optProposalPMF_apply, optProposalWeight_def]
    have hp : (PR r).toReal ≠ 0 := (ENNReal.toReal_pos (hPR r) (PR.apply_ne_top r)).ne'
    have hden : α - qH r ≠ 0 := (sub_pos.mpr (innerMultiplier_gt qH hlam PR hPR r)).ne'
    have hne : lamH ≠ 0 := hlam.ne'
    dsimp [α] at hden ⊢
    field_simp
  rw [hexp, hkl, innerOptValue_def]

/-- Exact Itakura–Saito / Bregman optimality gap between `innerOptValue` and the inner reverse-KL
objective at any full-support distribution `y : PMF R`. -/
theorem innerOptValue_sub_reverse_kl_eq (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) {y : PMF R} (hy : ∀ r, y r ≠ 0) :
    innerOptValue qH hlam PR hPR -
        ((∑ r : R, (y r).toReal * qH r) - lamH * (pmfKLDiv PR y).toReal) =
      lamH * ∑ r : R, (PR r).toReal *
        ((y r).toReal / (optProposalPMF qH hlam PR hPR r).toReal - 1 -
          Real.log ((y r).toReal / (optProposalPMF qH hlam PR hPR r).toReal)) := by
  let α := innerMultiplier qH hlam PR hPR
  let yStar := optProposalPMF qH hlam PR hPR
  have hlin : α - ∑ r : R, (y r).toReal * qH r =
      ∑ r : R, lamH * (PR r).toReal * ((y r).toReal / (yStar r).toReal) := by
    have hα : α = ∑ r : R, (y r).toReal * α := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hα, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp : (PR r).toReal ≠ 0 := (ENNReal.toReal_pos (hPR r) (PR.apply_ne_top r)).ne'
    have hden : α - qH r ≠ 0 := (sub_pos.mpr (innerMultiplier_gt qH hlam PR hPR r)).ne'
    have hne : lamH ≠ 0 := hlam.ne'
    rw [show (y r).toReal * α - (y r).toReal * qH r = (y r).toReal * (α - qH r) by ring]
    dsimp [yStar, α] at hden ⊢
    rw [toReal_optProposalPMF_apply, optProposalWeight_def]
    field_simp
  have hkl : (pmfKLDiv PR y).toReal - (∑ r : R, (PR r).toReal * Real.log ((α - qH r) / lamH)) =
      ∑ r : R, (PR r).toReal * (-Real.log ((y r).toReal / (yStar r).toReal)) := by
    rw [toReal_pmfKLDiv fun r _ ↦ hy r, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp : (PR r).toReal ≠ 0 := (ENNReal.toReal_pos (hPR r) (PR.apply_ne_top r)).ne'
    have hyr : (y r).toReal ≠ 0 := (ENNReal.toReal_pos (hy r) (y.apply_ne_top r)).ne'
    have hys : (yStar r).toReal ≠ 0 := by
      dsimp [yStar]; rw [toReal_optProposalPMF_apply]
      exact (optProposalWeight_pos qH hlam PR hPR r).ne'
    have hden : α - qH r ≠ 0 := (sub_pos.mpr (innerMultiplier_gt qH hlam PR hPR r)).ne'
    have hne : lamH ≠ 0 := hlam.ne'
    have hratio : (α - qH r) / lamH = (PR r).toReal / (yStar r).toReal := by
      dsimp [yStar, α] at hden ⊢
      rw [toReal_optProposalPMF_apply, optProposalWeight_def]; field_simp
    rw [hratio, Real.log_div hp hyr, Real.log_div hp hys, Real.log_div hyr hys]; ring
  have h1 : α - ∑ r : R, (y r).toReal * qH r - lamH =
      ∑ r : R, lamH * (PR r).toReal * ((y r).toReal / (yStar r).toReal - 1) := by
    have hlam1 : lamH = lamH * ∑ r : R, (PR r).toReal := by rw [PMF.sum_toReal_eq_one, mul_one]
    rw [hlin]
    nth_rw 2 [hlam1]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [show innerOptValue qH hlam PR hPR -
      ((∑ r : R, (y r).toReal * qH r) - lamH * (pmfKLDiv PR y).toReal) =
      (α - ∑ r : R, (y r).toReal * qH r - lamH) + lamH * ((pmfKLDiv PR y).toReal -
        ∑ r : R, (PR r).toReal * Real.log ((α - qH r) / lamH)) by
      dsimp [α]; rw [innerOptValue_def]; ring,
    h1, hkl, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma sub_one_sub_log_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hu)

private lemma sub_one_sub_log_eq_zero_iff {u : ℝ} (hu : 0 < u) :
    u - 1 - Real.log u = 0 ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hlog_ne : Real.log u ≠ 0 := fun hlog ↦
    hne (by rw [← Real.exp_log hu, hlog, Real.exp_zero])
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hu] at hlt; linarith

/-- Real-valued inner reverse-KL optimality inequality for full-support distributions `y`. -/
theorem inner_reverse_kl_real_le_innerOptValue (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH)
    (PR : PMF R) (hPR : ∀ r, PR r ≠ 0) {y : PMF R} (hy : ∀ r, y r ≠ 0) :
    (∑ r : R, (y r).toReal * qH r) - lamH * (pmfKLDiv PR y).toReal ≤
      innerOptValue qH hlam PR hPR := by
  refine sub_nonneg.mp ?_
  rw [innerOptValue_sub_reverse_kl_eq qH hlam PR hPR hy]
  refine mul_nonneg hlam.le (Finset.sum_nonneg fun r _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_)
  refine sub_one_sub_log_nonneg (div_pos (ENNReal.toReal_pos (hy r) (y.apply_ne_top r)) ?_)
  rw [toReal_optProposalPMF_apply]; exact optProposalWeight_pos qH hlam PR hPR r

/-- Real-valued equality characterization for the inner reverse-KL problem on full-support `y`. -/
theorem inner_reverse_kl_real_eq_innerOptValue_iff (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH)
    (PR : PMF R) (hPR : ∀ r, PR r ≠ 0) {y : PMF R} (hy : ∀ r, y r ≠ 0) :
    (∑ r : R, (y r).toReal * qH r) - lamH * (pmfKLDiv PR y).toReal = innerOptValue qH hlam PR hPR ↔
      y = optProposalPMF qH hlam PR hPR := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ inner_reverse_kl_optProposalPMF qH hlam PR hPR⟩
  have hgap : innerOptValue qH hlam PR hPR -
      ((∑ r : R, (y r).toReal * qH r) - lamH * (pmfKLDiv PR y).toReal) = 0 := by linarith
  rw [innerOptValue_sub_reverse_kl_eq qH hlam PR hPR hy, mul_eq_zero, or_iff_right hlam.ne'] at hgap
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
    sub_one_sub_log_nonneg (div_pos (ENNReal.toReal_pos (hy r) (y.apply_ne_top r))
      (by rw [toReal_optProposalPMF_apply]; exact optProposalWeight_pos qH hlam PR hPR r))).mp hgap
  ext r
  have hr := hall r (Finset.mem_univ r)
  rw [mul_eq_zero, or_iff_right (ENNReal.toReal_pos (hPR r) (PR.apply_ne_top r)).ne'] at hr
  have hy_pos : 0 < (y r).toReal := ENNReal.toReal_pos (hy r) (y.apply_ne_top r)
  have hopt_pos : 0 < (optProposalPMF qH hlam PR hPR r).toReal := by
    rw [toReal_optProposalPMF_apply]; exact optProposalWeight_pos qH hlam PR hPR r
  have hreal : (y r).toReal = (optProposalPMF qH hlam PR hPR r).toReal :=
    (div_eq_one_iff_eq hopt_pos.ne').mp ((sub_one_sub_log_eq_zero_iff (div_pos hy_pos hopt_pos)).mp
      hr)
  exact (ENNReal.toReal_eq_toReal_iff' (y.apply_ne_top r)
    ((optProposalPMF qH hlam PR hPR).apply_ne_top r)).mp hreal

/-- Extended-real inner reverse-KL optimality bound over **all** `y : PMF R` without support
restrictions. -/
theorem inner_reverse_kl_le_innerOptValue (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) (y : PMF R) :
    ((∑ r : R, (y r).toReal * qH r : ℝ) : EReal) - (ENNReal.ofReal lamH * pmfKLDiv PR y).toEReal ≤
      (innerOptValue qH hlam PR hPR : EReal) := by
  by_cases hy : ∀ r, y r ≠ 0
  · have hmul_fin : ENNReal.ofReal lamH * pmfKLDiv PR y ≠ ⊤ := ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ((pmfKLDiv_ne_top_iff PR y).mpr fun r _ ↦ hy r)
    rw [← coe_toReal_eq_toEReal hmul_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact inner_reverse_kl_real_le_innerOptValue qH hlam PR hPR hy
  · push Not at hy
    obtain ⟨r₀, hy₀⟩ := hy
    have hkl_top : pmfKLDiv PR y = ⊤ :=
      by_contra fun hne ↦ ((pmfKLDiv_ne_top_iff PR y).mp hne r₀ (hPR r₀)) hy₀
    rw [hkl_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne']
    exact bot_le

/-- Extended-real inner reverse-KL equality characterization over all `y : PMF R`: `innerOptValue`
is attained if and only if `y = optProposalPMF qH hlam PR hPR`. -/
theorem inner_reverse_kl_eq_innerOptValue_iff (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH)
    (PR : PMF R) (hPR : ∀ r, PR r ≠ 0) (y : PMF R) :
    ((∑ r : R, (y r).toReal * qH r : ℝ) : EReal) - (ENNReal.ofReal lamH * pmfKLDiv PR y).toEReal =
      (innerOptValue qH hlam PR hPR : EReal) ↔ y = optProposalPMF qH hlam PR hPR := by
  by_cases hy : ∀ r, y r ≠ 0
  · have hmul_fin : ENNReal.ofReal lamH * pmfKLDiv PR y ≠ ⊤ := ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ((pmfKLDiv_ne_top_iff PR y).mpr fun r _ ↦ hy r)
    rw [← coe_toReal_eq_toEReal hmul_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le,
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    exact inner_reverse_kl_real_eq_innerOptValue_iff qH hlam PR hPR hy
  · push Not at hy
    obtain ⟨r₀, hy₀⟩ := hy
    have hkl_top : pmfKLDiv PR y = ⊤ :=
      by_contra fun hne ↦ ((pmfKLDiv_ne_top_iff PR y).mp hne r₀ (hPR r₀)) hy₀
    rw [hkl_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne']
    exact ⟨fun h ↦ (EReal.bot_ne_coe _ h).elim,
      fun h ↦ absurd (h ▸ hy₀) (optProposalPMF_ne_zero qH hlam PR hPR r₀)⟩

/-- Supremum identity for the inner reverse-KL problem over `PMF R`. -/
theorem iSup_inner_reverse_kl_eq (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH) (PR : PMF R)
    (hPR : ∀ r, PR r ≠ 0) :
    (⨆ y : PMF R, (((∑ r : R, (y r).toReal * qH r : ℝ) : EReal) -
      (ENNReal.ofReal lamH * pmfKLDiv PR y).toEReal)) =
      (innerOptValue qH hlam PR hPR : EReal) :=
  le_antisymm (iSup_le fun y ↦ inner_reverse_kl_le_innerOptValue qH hlam PR hPR y)
    (le_iSup_of_le (optProposalPMF qH hlam PR hPR)
      ((inner_reverse_kl_eq_innerOptValue_iff qH hlam PR hPR _).mpr rfl).ge)

end InnerOptimization

/-! ### Outer Forward-KL Hotspot Optimization and Full Nested Policy Decomposition -/

section Outer

variable {H : Type*} [Fintype H]

/-- Prior-tilted Boltzmann hotspot weight
$\bar{\pi}_H(h) = \frac{P_H(h)\exp(U(h)/\tau_H)}{\sum_{h'} P_H(h')\exp(U(h')/\tau_H)}$. -/
def optHotspotWeight (τH : ℝ) (PH : PMF H) (U : H → ℝ) (h : H) : ℝ :=
  (PH h).toReal * Real.exp (U h / τH) / ∑ h' : H, (PH h').toReal * Real.exp (U h' / τH)

/-- Definitional unfolding of `optHotspotWeight`. -/
lemma optHotspotWeight_def (τH : ℝ) (PH : PMF H) (U : H → ℝ) (h : H) :
    optHotspotWeight τH PH U h =
      (PH h).toReal * Real.exp (U h / τH) / ∑ h' : H, (PH h').toReal * Real.exp (U h' / τH) :=
  (rfl)

/-- Strict positivity of `optHotspotWeight` when `PH` has full support on a nonempty finite `H`. -/
lemma optHotspotWeight_pos [Nonempty H] (τH : ℝ) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ)
    (h : H) : 0 < optHotspotWeight τH PH U h :=
  div_pos (mul_pos (ENNReal.toReal_pos (hPH h) (PH.apply_ne_top h)) (Real.exp_pos _))
    (Finset.sum_pos
      (fun h' _ ↦ mul_pos (ENNReal.toReal_pos (hPH h') (PH.apply_ne_top h')) (Real.exp_pos _))
      Finset.univ_nonempty)

/-- Nonnegativity of `optHotspotWeight`. -/
lemma optHotspotWeight_nonneg (τH : ℝ) (PH : PMF H) (U : H → ℝ) (h : H) :
    0 ≤ optHotspotWeight τH PH U h :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)

/-- Prior-tilted Boltzmann hotspot weights sum to `1`. -/
@[simp, grind =]
lemma sum_optHotspotWeight [Nonempty H] (τH : ℝ) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ) :
    ∑ h : H, optHotspotWeight τH PH U h = 1 := by
  have hZ : 0 < ∑ h' : H, (PH h').toReal * Real.exp (U h' / τH) := Finset.sum_pos
    (fun h' _ ↦ mul_pos (ENNReal.toReal_pos (hPH h') (PH.apply_ne_top h')) (Real.exp_pos _))
    Finset.univ_nonempty
  simp only [optHotspotWeight, ← Finset.sum_div, div_self hZ.ne']

/-- Optimal outer forward-KL hotspot probability mass function $\bar{\pi}_H$. -/
def optHotspotPMF [Nonempty H] (τH : ℝ) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ) : PMF H :=
  PMF.ofFintype (fun h ↦ ENNReal.ofReal (optHotspotWeight τH PH U h)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun h _ ↦ optHotspotWeight_nonneg τH PH U h,
      sum_optHotspotWeight τH PH hPH U, ENNReal.ofReal_one])

/-- Definitional unfolding of `optHotspotPMF`. -/
lemma optHotspotPMF_def [Nonempty H] (τH : ℝ) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ) :
    optHotspotPMF τH PH hPH U =
      PMF.ofFintype (fun h ↦ ENNReal.ofReal (optHotspotWeight τH PH U h)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun h _ ↦ optHotspotWeight_nonneg τH PH U h,
          sum_optHotspotWeight τH PH hPH U, ENNReal.ofReal_one]) := (rfl)

/-- Pointwise evaluation of `optHotspotPMF` in `ℝ≥0∞`. -/
lemma optHotspotPMF_apply [Nonempty H] (τH : ℝ) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ)
    (h : H) : optHotspotPMF τH PH hPH U h = ENNReal.ofReal (optHotspotWeight τH PH U h) := (rfl)

/-- Converting `optHotspotPMF τH PH hPH U h` to `ℝ` recovers `optHotspotWeight`. -/
@[simp, grind =]
lemma toReal_optHotspotPMF_apply [Nonempty H] (τH : ℝ) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0)
    (U : H → ℝ) (h : H) :
    (optHotspotPMF τH PH hPH U h).toReal = optHotspotWeight τH PH U h :=
  ENNReal.toReal_ofReal (optHotspotWeight_nonneg τH PH U h)

/-- Every hotspot has nonzero probability under `optHotspotPMF`. -/
lemma optHotspotPMF_ne_zero [Nonempty H] (τH : ℝ) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ)
    (h : H) : optHotspotPMF τH PH hPH U h ≠ 0 := by
  rw [optHotspotPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (optHotspotWeight_pos τH PH hPH U h)).ne'

/-- Bridge identifying `optHotspotPMF` with `ProbabilityTheory.gibbsPMF` applied to the log-prior
shifted potential $h \mapsto U(h) + \tau_H \log P_H(h)$. -/
theorem optHotspotPMF_eq_gibbsPMF [Nonempty H] {τH : ℝ} (hτ : 0 < τH) (PH : PMF H)
    (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ) :
    optHotspotPMF τH PH hPH U =
      ProbabilityTheory.gibbsPMF τH (fun h ↦ U h + τH * Real.log (PH h).toReal) := by
  have hexp : ∀ h : H, Real.exp ((U h + τH * Real.log (PH h).toReal) / τH) =
      (PH h).toReal * Real.exp (U h / τH) := fun h ↦ by
    have hp : 0 < (PH h).toReal := ENNReal.toReal_pos (hPH h) (PH.apply_ne_top h)
    rw [add_div, mul_div_cancel_left₀ _ hτ.ne', Real.exp_add, Real.exp_log hp, mul_comm]
  ext h
  rw [optHotspotPMF_apply, ProbabilityTheory.gibbsPMF_apply]
  congr 1
  simp only [optHotspotWeight_def, ProbabilityTheory.gibbsWeight_def, hexp]

/-- Closed-form outer forward-KL optimal value
$\tau_H \log \sum_{h \in H} P_H(h)\exp(U(h)/\tau_H)$. -/
def outerOptValue (τH : ℝ) (PH : PMF H) (U : H → ℝ) : ℝ :=
  τH * Real.log (∑ h : H, (PH h).toReal * Real.exp (U h / τH))

/-- Definitional unfolding of `outerOptValue`. -/
lemma outerOptValue_def (τH : ℝ) (PH : PMF H) (U : H → ℝ) :
    outerOptValue τH PH U = τH * Real.log (∑ h : H, (PH h).toReal * Real.exp (U h / τH)) := (rfl)

/-- Bridge identifying `outerOptValue` with `ProbabilityTheory.softMax` applied to the log-prior
shifted potential $h \mapsto U(h) + \tau_H \log P_H(h)$. -/
theorem outerOptValue_eq_softMax {τH : ℝ} (hτ : 0 < τH) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0)
    (U : H → ℝ) :
    outerOptValue τH PH U =
      ProbabilityTheory.softMax τH (fun h ↦ U h + τH * Real.log (PH h).toReal) := by
  rw [outerOptValue_def, ProbabilityTheory.softMax_def]
  congr 2
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hp : 0 < (PH h).toReal := ENNReal.toReal_pos (hPH h) (PH.apply_ne_top h)
  rw [add_div, mul_div_cancel_left₀ _ hτ.ne', Real.exp_add, Real.exp_log hp, mul_comm]

/-- Exact forward-KL duality gap between `outerOptValue` and the outer objective at any `x`. -/
theorem outerOptValue_sub_forward_kl_eq [Nonempty H] {τH : ℝ} (hτ : 0 < τH) (PH : PMF H)
    (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ) (x : PMF H) :
    outerOptValue τH PH U - ((∑ h : H, (x h).toReal * U h) - τH * (pmfKLDiv x PH).toReal) =
      τH * (pmfKLDiv x (optHotspotPMF τH PH hPH U)).toReal := by
  set Z := ∑ h' : H, (PH h').toReal * Real.exp (U h' / τH)
  have hZ : 0 < Z := Finset.sum_pos
    (fun h' _ ↦ mul_pos (ENNReal.toReal_pos (hPH h') (PH.apply_ne_top h')) (Real.exp_pos _))
    Finset.univ_nonempty
  rw [toReal_pmfKLDiv fun h _ ↦ hPH h,
    toReal_pmfKLDiv fun h _ ↦ optHotspotPMF_ne_zero τH PH hPH U h]
  have hterm : ∀ h : H,
      (x h).toReal * Real.log ((x h).toReal / (optHotspotPMF τH PH hPH U h).toReal) =
        (x h).toReal * Real.log ((x h).toReal / (PH h).toReal) -
          (x h).toReal * (U h / τH) + (x h).toReal * Real.log Z := fun h ↦ by
    rcases eq_or_ne (x h).toReal 0 with hxh | hxh
    · simp [hxh]
    · have hp : (PH h).toReal ≠ 0 := (ENNReal.toReal_pos (hPH h) (PH.apply_ne_top h)).ne'
      have hw : optHotspotWeight τH PH U h ≠ 0 := (optHotspotWeight_pos τH PH hPH U h).ne'
      rw [toReal_optHotspotPMF_apply, Real.log_div hxh hw, optHotspotWeight_def,
        Real.log_div (mul_ne_zero hp (Real.exp_pos _).ne') hZ.ne',
        Real.log_mul hp (Real.exp_pos _).ne', Real.log_exp, Real.log_div hxh hp]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsumZ : ∑ h : H, (x h).toReal * Real.log Z = Real.log Z := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsumU : τH * ∑ h : H, (x h).toReal * (U h / τH) = ∑ h : H, (x h).toReal * U h := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [← mul_assoc, mul_comm τH (x h).toReal, mul_assoc, mul_div_cancel₀ (U h) hτ.ne']
  rw [hsumZ, outerOptValue_def]; linarith [hsumU]

/-- Evaluating the outer forward-KL objective at `optHotspotPMF` yields `outerOptValue`. -/
theorem outer_forward_kl_optHotspotPMF [Nonempty H] {τH : ℝ} (hτ : 0 < τH) (PH : PMF H)
    (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ) :
    (∑ h : H, (optHotspotPMF τH PH hPH U h).toReal * U h) -
        τH * (pmfKLDiv (optHotspotPMF τH PH hPH U) PH).toReal = outerOptValue τH PH U := by
  have h := outerOptValue_sub_forward_kl_eq hτ PH hPH U (optHotspotPMF τH PH hPH U)
  rw [pmfKLDiv_self, ENNReal.toReal_zero, mul_zero] at h; linarith

/-- Variational inequality for the outer forward-KL hotspot problem. -/
theorem outer_forward_kl_le_outerOptValue [Nonempty H] {τH : ℝ} (hτ : 0 < τH) (PH : PMF H)
    (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ) (x : PMF H) :
    (∑ h : H, (x h).toReal * U h) - τH * (pmfKLDiv x PH).toReal ≤ outerOptValue τH PH U := by
  refine sub_nonneg.mp ?_
  rw [outerOptValue_sub_forward_kl_eq hτ PH hPH U x]
  exact mul_nonneg hτ.le ENNReal.toReal_nonneg

/-- Equality characterization for the outer forward-KL hotspot problem. -/
theorem outer_forward_kl_eq_outerOptValue_iff [Nonempty H] {τH : ℝ} (hτ : 0 < τH) (PH : PMF H)
    (hPH : ∀ h, PH h ≠ 0) (U : H → ℝ) (x : PMF H) :
    (∑ h : H, (x h).toReal * U h) - τH * (pmfKLDiv x PH).toReal = outerOptValue τH PH U ↔
      x = optHotspotPMF τH PH hPH U := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ outer_forward_kl_optHotspotPMF hτ PH hPH U⟩
  have hgap : outerOptValue τH PH U -
      ((∑ h : H, (x h).toReal * U h) - τH * (pmfKLDiv x PH).toReal) = 0 := by linarith
  rw [outerOptValue_sub_forward_kl_eq hτ PH hPH U x, mul_eq_zero, or_iff_right hτ.ne'] at hgap
  have hfin : pmfKLDiv x (optHotspotPMF τH PH hPH U) ≠ ⊤ :=
    (pmfKLDiv_ne_top_iff x _).mpr fun h _ ↦ optHotspotPMF_ne_zero τH PH hPH U h
  exact pmfKLDiv_eq_zero_iff.mp (((ENNReal.toReal_eq_zero_iff _).mp hgap).resolve_right hfin)

end Outer

section Nested

private lemma inner_kl_ne_top_of_regularizer_ne_top {H R : Type*} [Fintype H] {τH : ℝ}
    {lamR : H → ℝ} (hlam : ∀ h, 0 < lamR h) {PH : PMF H} {PR : H → PMF R} {πH : PMF H}
    {πR : H → PMF R} (hfin : policyRegularizer τH lamR PH PR πH πR ≠ ⊤) {h : H}
    (hπH : πH h ≠ 0) :
    pmfKLDiv (PR h) (πR h) ≠ ⊤ := fun hkl_top ↦ hfin <| by
  rw [policyRegularizer_def]
  have hprod_ne : πH h * ENNReal.ofReal (lamR h) ≠ 0 :=
    mul_ne_zero hπH (ENNReal.ofReal_pos.mpr (hlam h)).ne'
  have hsum_top : (∑ h' : H, πH h' * ENNReal.ofReal (lamR h') * pmfKLDiv (PR h') (πR h')) = ⊤ :=
    ENNReal.sum_eq_top.mpr ⟨h, Finset.mem_univ h, by rw [hkl_top, ENNReal.mul_top hprod_ne]⟩
  rw [hsum_top, add_top]

private lemma regularizedObjReal_decomp {H R : Type*} [Fintype H] [Fintype R] {τH : ℝ}
    (hτ : 0 < τH) {lamR : H → ℝ} (hlam : ∀ h, 0 < lamR h) (q : H → R → ℝ) {PH : PMF H}
    {PR : H → PMF R} {πH : PMF H} {πR : H → PMF R}
    (hfin : policyRegularizer τH lamR PH PR πH πR ≠ ⊤) :
    regularizedObjReal q τH lamR PH PR πH πR =
      (∑ h : H, (πH h).toReal *
        ((∑ r : R, (πR h r).toReal * q h r) - lamR h * (pmfKLDiv (PR h) (πR h)).toReal)) -
        τH * (pmfKLDiv πH PH).toReal := by
  rw [regularizedObjReal_def, expectedBackupValue_factoredPolicy, policyRegularizer_def]
  rw [policyRegularizer_def] at hfin
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp hfin
  have hterm : ∀ h ∈ (Finset.univ : Finset H),
      πH h * ENNReal.ofReal (lamR h) * pmfKLDiv (PR h) (πR h) ≠ ⊤ := fun h _ ht ↦
    h2 (ENNReal.sum_eq_top.mpr ⟨h, Finset.mem_univ h, ht⟩)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ.le,
    ENNReal.toReal_sum hterm]
  have hsum : ∑ h : H, (πH h * ENNReal.ofReal (lamR h) * pmfKLDiv (PR h) (πR h)).toReal =
      ∑ h : H, (πH h).toReal * (lamR h * (pmfKLDiv (PR h) (πR h)).toReal) :=
    Finset.sum_congr rfl fun h _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hlam h).le, mul_assoc]
  rw [hsum]
  simp only [mul_sub, Finset.sum_sub_distrib]; ring

variable {H R : Type*} [Fintype H] [Nonempty H] [Fintype R] [Nonempty R]

/-- Complete nested forward/reverse KL policy optimization decomposition: the optimal proposal
family $\bar{\pi}_R$ and Boltzmann hotspot policy $\bar{\pi}_H$ have finite regularizer, attain the
closed-form value `outerOptValue`, upper-bound every factored policy `(πH, πR)` in `EReal`, and are
the unique maximizer of `regularizedObjEReal`. -/
theorem proposition_regularized_policy_decomposition (q : H → R → ℝ) {τH : ℝ} (hτ : 0 < τH)
    {lamR : H → ℝ} (hlam : ∀ h, 0 < lamR h) (PH : PMF H) (hPH : ∀ h, PH h ≠ 0) (PR : H → PMF R)
    (hPR : ∀ h r, PR h r ≠ 0) :
    let U : H → ℝ := fun h ↦ innerOptValue (q h) (hlam h) (PR h) (hPR h)
    let πR_bar : H → PMF R := fun h ↦ optProposalPMF (q h) (hlam h) (PR h) (hPR h)
    let πH_bar : PMF H := optHotspotPMF τH PH hPH U
    policyRegularizer τH lamR PH PR πH_bar πR_bar ≠ ⊤ ∧
      regularizedObjReal q τH lamR PH PR πH_bar πR_bar = outerOptValue τH PH U ∧
      regularizedObjEReal q τH lamR PH PR πH_bar πR_bar = (outerOptValue τH PH U : EReal) ∧
      (∀ (πH : PMF H) (πR : H → PMF R),
        regularizedObjEReal q τH lamR PH PR πH πR ≤ (outerOptValue τH PH U : EReal)) ∧
      (∀ (πH : PMF H) (πR : H → PMF R),
        regularizedObjEReal q τH lamR PH PR πH πR = (outerOptValue τH PH U : EReal) ↔
          πH = πH_bar ∧ πR = πR_bar) ∧
      (⨆ (πH : PMF H) (πR : H → PMF R), regularizedObjEReal q τH lamR PH PR πH πR) =
        (outerOptValue τH PH U : EReal) := by
  intro U πR_bar πH_bar
  have hfin_bar : policyRegularizer τH lamR PH PR πH_bar πR_bar ≠ ⊤ := by
    rw [policyRegularizer_def]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((pmfKLDiv_ne_top_iff πH_bar PH).mpr fun h _ ↦ hPH h),
      ne_of_lt (ENNReal.sum_lt_top.mpr fun h _ ↦ lt_top_iff_ne_top.mpr ?_)⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (πH_bar.apply_ne_top h) ENNReal.ofReal_ne_top)
      ((pmfKLDiv_ne_top_iff (PR h) (πR_bar h)).mpr fun r _ ↦
        optProposalPMF_ne_zero (q h) (hlam h) (PR h) (hPR h) r)
  have hreal_bar : regularizedObjReal q τH lamR PH PR πH_bar πR_bar = outerOptValue τH PH U := by
    rw [regularizedObjReal_decomp hτ hlam q hfin_bar]
    have hinner : ∀ h : H,
        (∑ r : R, (πR_bar h r).toReal * q h r) - lamR h * (pmfKLDiv (PR h) (πR_bar h)).toReal =
          U h := fun h ↦ inner_reverse_kl_optProposalPMF (q h) (hlam h) (PR h) (hPR h)
    simp only [hinner]
    exact outer_forward_kl_optHotspotPMF hτ PH hPH U
  have hereal_bar :
      regularizedObjEReal q τH lamR PH PR πH_bar πR_bar = (outerOptValue τH PH U : EReal) := by
    rw [← coe_regularizedObjReal q τH lamR PH PR πH_bar πR_bar hfin_bar, hreal_bar]
  have hterm_le : ∀ {πH : PMF H} {πR : H → PMF R}
      (_ : policyRegularizer τH lamR PH PR πH πR ≠ ⊤) (h : H),
      (πH h).toReal *
        ((∑ r : R, (πR h r).toReal * q h r) - lamR h * (pmfKLDiv (PR h) (πR h)).toReal) ≤
        (πH h).toReal * U h := fun {πH πR} hfin h ↦ by
    by_cases hπH : πH h = 0
    · simp [hπH]
    · have hkl := inner_kl_ne_top_of_regularizer_ne_top hlam hfin hπH
      exact mul_le_mul_of_nonneg_left (inner_reverse_kl_real_le_innerOptValue (q h) (hlam h) (PR h)
        (hPR h) fun r ↦ (pmfKLDiv_ne_top_iff (PR h) (πR h)).mp hkl r (hPR h r))
        ENNReal.toReal_nonneg
  have hle : ∀ (πH : PMF H) (πR : H → PMF R),
      regularizedObjEReal q τH lamR PH PR πH πR ≤ (outerOptValue τH PH U : EReal) := fun πH πR ↦ by
    by_cases hfin : policyRegularizer τH lamR PH PR πH πR = ⊤
    · rw [regularizedObjEReal_def, hfin]; exact bot_le
    · rw [← coe_regularizedObjReal q τH lamR PH PR πH πR hfin, EReal.coe_le_coe_iff,
        regularizedObjReal_decomp hτ hlam q hfin]
      exact (sub_le_sub_right (Finset.sum_le_sum fun h _ ↦ hterm_le hfin h) _).trans
        (outer_forward_kl_le_outerOptValue hτ PH hPH U πH)
  have heq_iff : ∀ (πH : PMF H) (πR : H → PMF R),
      regularizedObjEReal q τH lamR PH PR πH πR = (outerOptValue τH PH U : EReal) ↔
        πH = πH_bar ∧ πR = πR_bar := fun πH πR ↦ ⟨fun heq ↦ by
    have hfin : policyRegularizer τH lamR PH PR πH πR ≠ ⊤ := fun ht ↦ by
      rw [regularizedObjEReal_def, ht] at heq; exact EReal.bot_ne_coe _ heq
    rw [← coe_regularizedObjReal q τH lamR PH PR πH πR hfin, EReal.coe_eq_coe_iff,
      regularizedObjReal_decomp hτ hlam q hfin] at heq
    have hsum_le := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hterm_le hfin h
    have hout_le := outer_forward_kl_le_outerOptValue hτ PH hPH U πH
    have hπH_eq : πH = πH_bar :=
      (outer_forward_kl_eq_outerOptValue_iff hτ PH hPH U πH).mp (by linarith)
    have hsum_eq : ∑ h : H, ((πH h).toReal * U h - (πH h).toReal *
        ((∑ r : R, (πR h r).toReal * q h r) - lamR h * (pmfKLDiv (PR h) (πR h)).toReal)) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun h _ ↦ sub_nonneg.mpr (hterm_le hfin h)).mp
      hsum_eq
    refine ⟨hπH_eq, funext fun h ↦ ?_⟩
    have hh := hall h (Finset.mem_univ h)
    have hπH_ne : πH h ≠ 0 := hπH_eq ▸ optHotspotPMF_ne_zero τH PH hPH U h
    have hπH_pos : 0 < (πH h).toReal := ENNReal.toReal_pos hπH_ne (πH.apply_ne_top h)
    have hval_eq : (∑ r : R, (πR h r).toReal * q h r) -
        lamR h * (pmfKLDiv (PR h) (πR h)).toReal = U h := by nlinarith
    have hkl := inner_kl_ne_top_of_regularizer_ne_top hlam hfin hπH_ne
    exact (inner_reverse_kl_real_eq_innerOptValue_iff (q h) (hlam h) (PR h) (hPR h)
      fun r ↦ (pmfKLDiv_ne_top_iff (PR h) (πR h)).mp hkl r (hPR h r)).mp hval_eq,
    by rintro ⟨rfl, rfl⟩; exact hereal_bar⟩
  refine ⟨hfin_bar, hreal_bar, hereal_bar, hle, heq_iff,
    le_antisymm (iSup₂_le fun πH πR ↦ hle πH πR) (le_iSup₂_of_le πH_bar πR_bar hereal_bar.ge)⟩

end Nested

/-! ### PUCT Proposal Selection, Smoothed Visit Policy, and Coordinate Gradient Link -/

section PUCTGradient

variable {A : Type*} [Fintype A]

/-- Predictor + Upper Confidence Trees (PUCT) selection score
$Q(a) + c_{\mathrm{PUCT}}\,P(a)\,\frac{\sqrt{\sum_b n(b)}}{1 + n(a)}$. -/
def puctScore (Q : A → ℝ) (P : PMF A) (n : A → ℕ) (cPUCT : ℝ) (a : A) : ℝ :=
  Q a + cPUCT * (P a).toReal * (Real.sqrt (∑ b : A, (n b : ℝ)) / (1 + (n a : ℝ)))

/-- Definitional unfolding of `puctScore`. -/
lemma puctScore_def (Q : A → ℝ) (P : PMF A) (n : A → ℕ) (cPUCT : ℝ) (a : A) :
    puctScore Q P n cPUCT a =
      Q a + cPUCT * (P a).toReal * (Real.sqrt (∑ b : A, (n b : ℝ)) / (1 + (n a : ℝ))) := (rfl)

/-- Laplace-smoothed empirical visit weight
$\hat{\pi}(a) = \frac{1 + n(a)}{|A| + \sum_{b \in A} n(b)}$. -/
def empiricalProposalWeight (n : A → ℕ) (a : A) : ℝ :=
  (1 + (n a : ℝ)) / ((Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ))

/-- Definitional unfolding of `empiricalProposalWeight`. -/
lemma empiricalProposalWeight_def (n : A → ℕ) (a : A) :
    empiricalProposalWeight n a =
      (1 + (n a : ℝ)) / ((Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ)) := (rfl)

/-- Strict positivity of `empiricalProposalWeight` on a nonempty finite action space. -/
lemma empiricalProposalWeight_pos [Nonempty A] (n : A → ℕ) (a : A) :
    0 < empiricalProposalWeight n a := by
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (0 : ℝ) ≤ ∑ b : A, (n b : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact div_pos (by positivity) (by linarith)

/-- Nonnegativity of `empiricalProposalWeight`. -/
lemma empiricalProposalWeight_nonneg (n : A → ℕ) (a : A) : 0 ≤ empiricalProposalWeight n a :=
  div_nonneg (by positivity)
    (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

/-- Laplace-smoothed empirical visit weights sum to `1` on a nonempty finite action space. -/
@[simp, grind =]
lemma sum_empiricalProposalWeight [Nonempty A] (n : A → ℕ) :
    ∑ a : A, empiricalProposalWeight n a = 1 := by
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (0 : ℝ) ≤ ∑ b : A, (n b : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hden : ((Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ)) ≠ 0 := by linarith
  have hnum : (∑ a : A, (1 + (n a : ℝ))) = (Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [empiricalProposalWeight, ← Finset.sum_div, hnum, div_self hden]

/-- Laplace-smoothed empirical visit probability mass function $\hat{\pi}$ on `A`. -/
def empiricalProposalPMF [Nonempty A] (n : A → ℕ) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (empiricalProposalWeight n a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ empiricalProposalWeight_nonneg n a,
      sum_empiricalProposalWeight, ENNReal.ofReal_one])

/-- Definitional unfolding of `empiricalProposalPMF`. -/
lemma empiricalProposalPMF_def [Nonempty A] (n : A → ℕ) :
    empiricalProposalPMF n =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (empiricalProposalWeight n a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ empiricalProposalWeight_nonneg n a,
          sum_empiricalProposalWeight, ENNReal.ofReal_one]) := (rfl)

/-- Pointwise evaluation of `empiricalProposalPMF` in `ℝ≥0∞`. -/
lemma empiricalProposalPMF_apply [Nonempty A] (n : A → ℕ) (a : A) :
    empiricalProposalPMF n a = ENNReal.ofReal (empiricalProposalWeight n a) := (rfl)

/-- Converting `empiricalProposalPMF n a` to `ℝ` recovers `empiricalProposalWeight n a`. -/
@[simp, grind =]
lemma toReal_empiricalProposalPMF_apply [Nonempty A] (n : A → ℕ) (a : A) :
    (empiricalProposalPMF n a).toReal = empiricalProposalWeight n a :=
  ENNReal.toReal_ofReal (empiricalProposalWeight_nonneg n a)

/-- Every action receives nonzero probability under `empiricalProposalPMF`. -/
lemma empiricalProposalPMF_ne_zero [Nonempty A] (n : A → ℕ) (a : A) :
    empiricalProposalPMF n a ≠ 0 := by
  rw [empiricalProposalPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (empiricalProposalWeight_pos n a)).ne'

/-- Visit-dependent reverse-KL regularization multiplier
$\lambda_N = \frac{c_{\mathrm{PUCT}}\sqrt{\sum_{b \in A} n(b)}}{|A| + \sum_{b \in A} n(b)}$. -/
def puctMultiplier (n : A → ℕ) (cPUCT : ℝ) : ℝ :=
  cPUCT * Real.sqrt (∑ b : A, (n b : ℝ)) / ((Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ))

/-- Definitional unfolding of `puctMultiplier`. -/
lemma puctMultiplier_def (n : A → ℕ) (cPUCT : ℝ) :
    puctMultiplier n cPUCT =
      cPUCT * Real.sqrt (∑ b : A, (n b : ℝ)) /
        ((Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ)) := (rfl)

/-- Real visit-count vector obtained by perturbing coordinate `a` of `n` to `t`. -/
def perturbedVisitCount {B : Type*} (n : B → ℕ) (a : B) (t : ℝ) : B → ℝ :=
  @Function.update B (fun _ ↦ ℝ) (Classical.decEq B) (fun c ↦ (n c : ℝ)) a t

/-- At the perturbed action `a`, `perturbedVisitCount n a t a = t`. -/
@[simp, grind =]
lemma perturbedVisitCount_self {B : Type*} (n : B → ℕ) (a : B) (t : ℝ) :
    perturbedVisitCount n a t a = t := by
  let _ : DecidableEq B := Classical.decEq B
  exact Function.update_self a t (fun c ↦ (n c : ℝ))

/-- At any other action `b ≠ a`, `perturbedVisitCount n a t b` equals `(n b : ℝ)`. -/
lemma perturbedVisitCount_of_ne {B : Type*} (n : B → ℕ) {a b : B} (h : b ≠ a) (t : ℝ) :
    perturbedVisitCount n a t b = (n b : ℝ) := by
  let _ : DecidableEq B := Classical.decEq B
  exact Function.update_of_ne h t (fun c ↦ (n c : ℝ))

/-- Smooth reverse-KL inner objective along a continuous real visit-count perturbation `t` at
action `a`, evaluating $q^\top \hat{\pi}(v_t) - \lambda_N \sum_b P(b)\log(P(b)/\hat{\pi}(v_t)(b))$
where $v_t$ updates $n(a)$ to `t`. -/
def puctCoordObjective (q : A → ℝ) (P : PMF A) (n : A → ℕ) (cPUCT : ℝ) (a : A) (t : ℝ) : ℝ :=
  let v := perturbedVisitCount n a t
  let S := (Fintype.card A : ℝ) + ∑ c : A, v c
  (∑ b : A, ((1 + v b) / S) * q b) -
    puctMultiplier n cPUCT * ∑ b : A, (P b).toReal * Real.log ((P b).toReal / ((1 + v b) / S))

/-- Definitional unfolding of `puctCoordObjective`. -/
lemma puctCoordObjective_def (q : A → ℝ) (P : PMF A) (n : A → ℕ) (cPUCT : ℝ) (a : A) (t : ℝ) :
    puctCoordObjective q P n cPUCT a t =
      let v := perturbedVisitCount n a t
      let S := (Fintype.card A : ℝ) + ∑ c : A, v c
      (∑ b : A, ((1 + v b) / S) * q b) -
        puctMultiplier n cPUCT *
          ∑ b : A, (P b).toReal * Real.log ((P b).toReal / ((1 + v b) / S)) := (rfl)

/-- Exact coordinate derivative of `puctCoordObjective` at $t = n(a)$: up to the positive
action-independent prefactor $(|A| + \sum_b n(b))^{-1}$ and action-independent shift
$\sum_b \hat{\pi}(b) q(b) + \lambda_N$, the partial derivative equals `puctScore`. -/
theorem hasDerivAt_puctCoordObjective [Nonempty A] (q : A → ℝ) (P : PMF A) (n : A → ℕ)
    (cPUCT : ℝ) (a : A) :
    HasDerivAt (puctCoordObjective q P n cPUCT a)
      (((Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ))⁻¹ *
        (puctScore q P n cPUCT a -
          ((∑ b : A, (empiricalProposalPMF n b).toReal * q b) + puctMultiplier n cPUCT)))
      (n a : ℝ) := by
  classical
  set D : ℝ := (Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ)
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nn : (0 : ℝ) ≤ ∑ b : A, (n b : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hD_pos : 0 < D := by dsimp [D]; linarith
  set S : ℝ → ℝ := fun t ↦ D - (n a : ℝ) + t
  set Nq : ℝ → ℝ := fun t ↦
    ((∑ b : A, (1 + (n b : ℝ)) * q b) - (1 + (n a : ℝ)) * q a) + (1 + t) * q a
  set Clog : ℝ := ∑ b : A, (P b).toReal * Real.log (P b).toReal -
    ∑ b ∈ Finset.univ.erase a, (P b).toReal * Real.log (1 + (n b : ℝ))
  set g : ℝ → ℝ := fun t ↦
    Nq t / S t - puctMultiplier n cPUCT * (Clog - (P a).toReal * Real.log (1 + t) + Real.log (S t))
  have heq_nhds : g =ᶠ[nhds (n a : ℝ)] puctCoordObjective q P n cPUCT a := by
    filter_upwards [Ioi_mem_nhds (by linarith [Nat.cast_nonneg (α := ℝ) (n a)] : (-1 : ℝ) < n a)]
      with t ht
    have ht' : -1 < t := ht
    rw [puctCoordObjective_def]
    dsimp only [g]
    let vt := perturbedVisitCount n a t
    have hSt : (Fintype.card A : ℝ) + ∑ c : A, vt c = S t := by
      have h1 := Finset.add_sum_erase Finset.univ vt (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ (fun c : A ↦ (n c : ℝ)) (Finset.mem_univ a)
      have her : ∑ c ∈ Finset.univ.erase a, vt c = ∑ c ∈ Finset.univ.erase a, (n c : ℝ) :=
        Finset.sum_congr rfl fun c hc ↦ perturbedVisitCount_of_ne n (Finset.ne_of_mem_erase hc) t
      have hva : vt a = t := perturbedVisitCount_self n a t
      dsimp [S, D]; linarith
    have hSt_pos : 0 < S t := by
      have hsum1 : (Fintype.card A : ℝ) + ∑ c : A, vt c = ∑ c : A, (1 + vt c) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← hSt, hsum1, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hva : vt a = t := perturbedVisitCount_self n a t
      have hnn : 0 ≤ ∑ c ∈ Finset.univ.erase a, (1 + vt c) := Finset.sum_nonneg fun c hc ↦ by
        dsimp [vt]; rw [perturbedVisitCount_of_ne n (Finset.ne_of_mem_erase hc) t]; positivity
      linarith
    have hNqt : (∑ b : A, ((1 + vt b) / S t) * q b) = Nq t / S t := by
      rw [show (∑ b : A, ((1 + vt b) / S t) * q b) = (∑ b : A, (1 + vt b) * q b) / S t by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      congr 1
      have h1 := Finset.add_sum_erase Finset.univ (fun b : A ↦ (1 + vt b) * q b) (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ (fun b : A ↦ (1 + (n b : ℝ)) * q b)
        (Finset.mem_univ a)
      have her : ∑ b ∈ Finset.univ.erase a, (1 + vt b) * q b =
          ∑ b ∈ Finset.univ.erase a, (1 + (n b : ℝ)) * q b := Finset.sum_congr rfl fun b hb ↦ by
        dsimp [vt]; rw [perturbedVisitCount_of_ne n (Finset.ne_of_mem_erase hb) t]
      have hva : vt a = t := perturbedVisitCount_self n a t
      rw [hva, her] at h1; dsimp [Nq]; linarith
    have hlogt : (∑ b : A, (P b).toReal * Real.log ((P b).toReal / ((1 + vt b) / S t))) =
        Clog - (P a).toReal * Real.log (1 + t) + Real.log (S t) := by
      have hterm : ∀ b : A,
          (P b).toReal * Real.log ((P b).toReal / ((1 + vt b) / S t)) =
            (P b).toReal * Real.log (P b).toReal - (P b).toReal * Real.log (1 + vt b) +
              (P b).toReal * Real.log (S t) := fun b ↦ by
        rcases eq_or_ne (P b).toReal 0 with hpb | hpb
        · simp [hpb]
        · have hvb_pos : 0 < 1 + vt b := by
            dsimp [vt]
            by_cases hba : b = a
            · subst hba; rw [perturbedVisitCount_self]; linarith
            · rw [perturbedVisitCount_of_ne n hba t]; positivity
          rw [Real.log_div hpb (div_pos hvb_pos hSt_pos).ne',
            Real.log_div hvb_pos.ne' hSt_pos.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsumS : ∑ b : A, (P b).toReal * Real.log (S t) = Real.log (S t) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hsumV : ∑ b : A, (P b).toReal * Real.log (1 + vt b) =
          (P a).toReal * Real.log (1 + t) +
            ∑ b ∈ Finset.univ.erase a, (P b).toReal * Real.log (1 + (n b : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        dsimp [vt]
        rw [perturbedVisitCount_self]
        congr 1
        exact Finset.sum_congr rfl fun b hb ↦ by
          rw [perturbedVisitCount_of_ne n (Finset.ne_of_mem_erase hb) t]
      rw [hsumS, hsumV]; dsimp [Clog]; ring
    rw [hSt, hNqt, hlogt]
  have hS_deriv : HasDerivAt S 1 (n a : ℝ) :=
    (hasDerivAt_id (n a : ℝ)).const_add (D - (n a : ℝ))
  have hS_at : S (n a : ℝ) = D := by dsimp [S]; ring
  have hNq_deriv : HasDerivAt Nq (q a) (n a : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) * q a) (1 * q a) (n a : ℝ) :=
      ((hasDerivAt_id (n a : ℝ)).const_add 1).mul_const (q a)
    rw [one_mul] at h1
    exact h1.const_add ((∑ b : A, (1 + (n b : ℝ)) * q b) - (1 + (n a : ℝ)) * q a)
  have hNq_at : Nq (n a : ℝ) = D * ∑ b : A, (empiricalProposalPMF n b).toReal * q b := by
    rw [show Nq (n a : ℝ) = ∑ b : A, (1 + (n b : ℝ)) * q b by dsimp [Nq]; ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [toReal_empiricalProposalPMF_apply, empiricalProposalWeight_def]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    dsimp [D] at hD_ne ⊢; field_simp
  have h1na_pos : (0 : ℝ) < 1 + (n a : ℝ) := by positivity
  have hg_deriv : HasDerivAt g
      ((q a * S (n a : ℝ) - Nq (n a : ℝ) * 1) / S (n a : ℝ) ^ 2 -
        puctMultiplier n cPUCT *
          ((0 - (P a).toReal * (1 / (1 + (n a : ℝ)))) + 1 / S (n a : ℝ)))
      (n a : ℝ) :=
    (hNq_deriv.div hS_deriv (hS_at ▸ hD_pos.ne')).sub <|
      (((hasDerivAt_const (n a : ℝ) Clog).sub
        ((((hasDerivAt_id (n a : ℝ)).const_add 1).log h1na_pos.ne').const_mul (P a).toReal)).add
          (hS_deriv.log (hS_at ▸ hD_pos.ne'))).const_mul (puctMultiplier n cPUCT)
  have hderiv_eq :
      (q a * S (n a : ℝ) - Nq (n a : ℝ) * 1) / S (n a : ℝ) ^ 2 -
        puctMultiplier n cPUCT *
          ((0 - (P a).toReal * (1 / (1 + (n a : ℝ)))) + 1 / S (n a : ℝ)) =
      D⁻¹ * (puctScore q P n cPUCT a -
        ((∑ b : A, (empiricalProposalPMF n b).toReal * q b) + puctMultiplier n cPUCT)) := by
    rw [hS_at, hNq_at]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have h1na_ne : (1 + (n a : ℝ)) ≠ 0 := h1na_pos.ne'
    have hpuct : puctScore q P n cPUCT a =
        q a + D * puctMultiplier n cPUCT * (P a).toReal / (1 + (n a : ℝ)) := by
      rw [puctScore_def, puctMultiplier_def]; dsimp [D] at hD_ne ⊢; field_simp
    rw [hpuct]; field_simp; ring
  rw [hderiv_eq] at hg_deriv
  exact hg_deriv.congr_of_eventuallyEq heq_nhds.symm

/-- Closed-form `deriv` evaluation of `puctCoordObjective` at $t = n(a)$. -/
theorem deriv_puctCoordObjective [Nonempty A] (q : A → ℝ) (P : PMF A) (n : A → ℕ) (cPUCT : ℝ)
    (a : A) :
    deriv (puctCoordObjective q P n cPUCT a) (n a : ℝ) =
      ((Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ))⁻¹ *
        (puctScore q P n cPUCT a -
          ((∑ b : A, (empiricalProposalPMF n b).toReal * q b) + puctMultiplier n cPUCT)) :=
  (hasDerivAt_puctCoordObjective q P n cPUCT a).deriv

/-- Order-preserving equivalence between coordinate partial derivatives of `puctCoordObjective`
and `puctScore` across candidate actions `a₁, a₂ : A`. -/
theorem deriv_puctCoordObjective_le_iff_puctScore_le [Nonempty A] (q : A → ℝ) (P : PMF A)
    (n : A → ℕ) (cPUCT : ℝ) (a₁ a₂ : A) :
    deriv (puctCoordObjective q P n cPUCT a₁) (n a₁ : ℝ) ≤
        deriv (puctCoordObjective q P n cPUCT a₂) (n a₂ : ℝ) ↔
      puctScore q P n cPUCT a₁ ≤ puctScore q P n cPUCT a₂ := by
  rw [deriv_puctCoordObjective, deriv_puctCoordObjective]
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (0 : ℝ) ≤ ∑ b : A, (n b : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hinv_pos : 0 < ((Fintype.card A : ℝ) + ∑ b : A, (n b : ℝ))⁻¹ := inv_pos.mpr (by linarith)
  rw [mul_le_mul_iff_right₀ hinv_pos, sub_le_sub_iff_right]

/-- Maximizer equivalence: an action `aStar : A` maximizes the partial derivative of the
reverse-KL regularized objective with respect to $n(a)$ over `A` if and only if `aStar` maximizes
`puctScore`. -/
theorem isMax_deriv_iff_isMax_puctScore [Nonempty A] (q : A → ℝ) (P : PMF A) (n : A → ℕ)
    (cPUCT : ℝ) (aStar : A) :
    (∀ a : A, deriv (puctCoordObjective q P n cPUCT a) (n a : ℝ) ≤
        deriv (puctCoordObjective q P n cPUCT aStar) (n aStar : ℝ)) ↔
      ∀ a : A, puctScore q P n cPUCT a ≤ puctScore q P n cPUCT aStar :=
  forall_congr' fun a ↦ deriv_puctCoordObjective_le_iff_puctScore_le q P n cPUCT a aStar

end PUCTGradient

end Papers.arxiv_2604_19641

end
end
