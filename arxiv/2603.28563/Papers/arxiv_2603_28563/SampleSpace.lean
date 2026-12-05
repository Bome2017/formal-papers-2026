module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2603_28563.ProblemFormulation
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Controlled-Sensing Sample Space, Product Laws, Filtrations, and Lorden Metrics

This module formalizes the infinite product sample space, time-shift operator, pre- and
post-change product probability measures, full and observation-generated filtrations, causal
control policies, and Lorden quickest change detection performance metrics from Section 2 of
*Learning Where to Look: UCB-Driven Controlled Sensing for Quickest Change Detection*
(`arXiv:2603.28563v1`).

## Main declarations

* `Papers.arxiv_2603_28563.SampleSpace`, `Papers.arxiv_2603_28563.obs`,
  `Papers.arxiv_2603_28563.shiftSample`, `Papers.arxiv_2603_28563.BanditQCDModel.preLaw`,
  `Papers.arxiv_2603_28563.BanditQCDModel.postLaw`, `Papers.arxiv_2603_28563.fullFiltration`,
  `Papers.arxiv_2603_28563.obsFiltrationAux`, `Papers.arxiv_2603_28563.ControlPolicy`:
  product sample space, time-shift operator, pre- and post-change product laws, full and
  observation-generated filtrations, causal control policies, independence, shift-invariance,
  and pre-change filtration agreement.
* `Papers.arxiv_2603_28563.BanditQCDModel.maxKL`,
  `Papers.arxiv_2603_28563.BanditQCDModel.armMean`,
  `Papers.arxiv_2603_28563.BanditQCDModel.armGap`,
  `Papers.arxiv_2603_28563.BanditQCDModel.mtfa`, `Papers.arxiv_2603_28563.delayRV`,
  `Papers.arxiv_2603_28563.BanditQCDModel.wadd`: optimal post-change KL rate, post-change arm
  means and suboptimality gaps, mean time to false alarm ($\mathrm{MTFA}$), detection delay
  random variable, and Lorden's worst-case average detection delay ($\mathrm{WADD}$).

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`, Section 2):

*  & : `SampleSpace`, `obs`,
  `BanditQCDModel.preLaw`, `BanditQCDModel.postLaw`, `fullFiltration`, `obsFiltrationAux`.
*  & : `ControlPolicy`, `BanditQCDModel.mtfa`, `delayRV`,
  `BanditQCDModel.wadd`, `BanditQCDModel.wadd_le_ofReal_of_condExp_le`,
  `BanditQCDModel.ofReal_le_wadd_of_setIntegral_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_28563

/-! ### Sample Space, Product Laws, Filtrations, and Control Policies -/

/-- Product sample space `(ℕ × Fin K) → α` of multichannel observations over time `ℕ` and
arms `Fin K`. -/
abbrev SampleSpace (α : Type*) (K : ℕ) := (ℕ × Fin K) → α

/-- Definitional equation for `SampleSpace`. -/
theorem SampleSpace_def (α : Type*) (K : ℕ) : SampleSpace α K = ((ℕ × Fin K) → α) := rfl

/-- Observation $X_{a,n}(\omega) = \omega(n, a)$ from channel `a` at time `n`. -/
def obs {α : Type*} {K : ℕ} (ω : SampleSpace α K) (a : Fin K) (n : ℕ) : α := ω (n, a)

/-- Definitional equation for `obs`. -/
theorem obs_def {α : Type*} {K : ℕ} (ω : SampleSpace α K) (a : Fin K) (n : ℕ) :
    obs ω a n = ω (n, a) := rfl

@[simp]
theorem obs_apply {α : Type*} {K : ℕ} (ω : SampleSpace α K) (a : Fin K) (n : ℕ) :
    obs ω a n = ω (n, a) := rfl

/-- Measurability of the coordinate projection `fun ω ↦ obs ω a n`. -/
@[fun_prop]
theorem measurable_obs {α : Type*} [MeasurableSpace α] {K : ℕ} (a : Fin K) (n : ℕ) :
    Measurable (fun ω : SampleSpace α K ↦ obs ω a n) := measurable_pi_apply (n, a)

/-- Time-shift operator $(\theta_\ell \omega)(t, a) = \omega(\ell + t, a)$ on `SampleSpace α K`. -/
def shiftSample {α : Type*} {K : ℕ} (ℓ : ℕ) (ω : SampleSpace α K) : SampleSpace α K :=
  fun p ↦ ω (ℓ + p.1, p.2)

/-- Definitional equation for `shiftSample`. -/
theorem shiftSample_def {α : Type*} {K : ℕ} (ℓ : ℕ) (ω : SampleSpace α K) :
    shiftSample ℓ ω = fun p ↦ ω (ℓ + p.1, p.2) := rfl

@[simp]
theorem shiftSample_apply {α : Type*} {K : ℕ} (ℓ : ℕ) (ω : SampleSpace α K) (p : ℕ × Fin K) :
    shiftSample ℓ ω p = ω (ℓ + p.1, p.2) := rfl

/-- Measurability of the time-shift operator `shiftSample ℓ`. -/
@[fun_prop]
theorem measurable_shiftSample {α : Type*} [MeasurableSpace α] {K : ℕ} (ℓ : ℕ) :
    Measurable (shiftSample (α := α) (K := K) ℓ) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (ℓ + p.1, p.2)

@[simp]
theorem shiftSample_add {α : Type*} {K : ℕ} (ℓ₁ ℓ₂ : ℕ) (ω : SampleSpace α K) :
    shiftSample ℓ₁ (shiftSample ℓ₂ ω) = shiftSample (ℓ₁ + ℓ₂) ω := by
  ext p; simp [Nat.add_left_comm, Nat.add_assoc]

@[simp]
theorem shiftSample_zero {α : Type*} {K : ℕ} (ω : SampleSpace α K) :
    shiftSample 0 ω = ω := by ext p; simp

/-- Full information filtration generated by all multichannel observations strictly prior to
time `n`. -/
def fullFiltration (α : Type*) [MeasurableSpace α] (K : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (SampleSpace α K)) where
  seq n := MeasurableSpace.comap
    (fun ω : SampleSpace α K ↦ fun p : {q : ℕ × Fin K // q.1 < n} ↦ ω p.1) inferInstance
  mono' m n hmn := by
    intro s ⟨t, ht, hst⟩
    refine ⟨(fun f : {q : ℕ × Fin K // q.1 < n} → α ↦ fun p : {q : ℕ × Fin K // q.1 < m} ↦
      f ⟨p.1, lt_of_lt_of_le p.2 hmn⟩) ⁻¹' t, ?_, ?_⟩
    · exact ht.preimage (Measurable.of_eval fun p ↦ measurable_pi_apply _)
    · ext ω; simp [← hst]
  le' n :=
    (Measurable.of_eval fun p : {q : ℕ × Fin K // q.1 < n} ↦ measurable_pi_apply p.1).comap_le

/-- Definitional equation for `fullFiltration`. -/
theorem fullFiltration_def (α : Type*) [MeasurableSpace α] (K : ℕ) (n : ℕ) :
    fullFiltration α K n = MeasurableSpace.comap
      (fun ω : SampleSpace α K ↦ fun p : {q : ℕ × Fin K // q.1 < n} ↦ ω p.1) inferInstance := rfl

/-- Characterizes `fullFiltration α K n` as the block $\sigma$-algebra of coordinates with
time index `< n`. -/
theorem fullFiltration_eq_blockSigma (α : Type*) [MeasurableSpace α] (K : ℕ) (n : ℕ) :
    fullFiltration α K n =
      TauCeti.Probability.blockSigma (fun (q : ℕ × Fin K) (ω : SampleSpace α K) ↦ ω q)
        {q : ℕ × Fin K | q.1 < n} :=
  (TauCeti.Probability.blockSigma_eq_comap_restrict
    (fun (q : ℕ × Fin K) (ω : SampleSpace α K) ↦ ω q) {q : ℕ × Fin K | q.1 < n}).symm

@[simp]
theorem fullFiltration_zero (α : Type*) [MeasurableSpace α] (K : ℕ) :
    fullFiltration α K 0 = ⊥ := by
  rw [fullFiltration_eq_blockSigma]
  have hempty : {q : ℕ × Fin K | q.1 < 0} = ∅ := by ext q; simp
  rw [hempty, TauCeti.Probability.blockSigma_empty]

/-- Observation-generated $\sigma$-algebra sequence $\mathcal{F}_n$ induced by an action sequence
`action : ℕ → SampleSpace α K → Fin K`. -/
@[instance_reducible]
def obsFiltrationAux {α : Type*} [MeasurableSpace α] {K : ℕ}
    (action : ℕ → SampleSpace α K → Fin K) : ℕ → MeasurableSpace (SampleSpace α K)
  | 0 => ⊥
  | n + 1 =>
      obsFiltrationAux action n ⊔
        MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, action n ω)) inferInstance

/-- Definitional equation for `obsFiltrationAux`. -/
theorem obsFiltrationAux_def {α : Type*} [MeasurableSpace α] {K : ℕ}
    (action : ℕ → SampleSpace α K → Fin K) (n : ℕ) :
    obsFiltrationAux action n =
      match n with
      | 0 => ⊥
      | k + 1 => obsFiltrationAux action k ⊔
          MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (k, action k ω)) inferInstance := by
  cases n <;> rfl

@[simp]
theorem obsFiltrationAux_zero {α : Type*} [MeasurableSpace α] {K : ℕ}
    (action : ℕ → SampleSpace α K → Fin K) : obsFiltrationAux action 0 = ⊥ := rfl

@[simp]
theorem obsFiltrationAux_succ {α : Type*} [MeasurableSpace α] {K : ℕ}
    (action : ℕ → SampleSpace α K → Fin K) (n : ℕ) :
    obsFiltrationAux action (n + 1) =
      obsFiltrationAux action n ⊔
        MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, action n ω)) inferInstance := rfl

/-- Monotonicity of `obsFiltrationAux action` in the time index. -/
theorem obsFiltrationAux_mono {α : Type*} [MeasurableSpace α] {K : ℕ}
    (action : ℕ → SampleSpace α K → Fin K) : Monotone (obsFiltrationAux action) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

/-- Every adapted observation $\sigma$-algebra `obsFiltrationAux action n` is contained in
`fullFiltration α K n`. -/
theorem obsFiltrationAux_le_fullFiltration {α : Type*} [MeasurableSpace α] {K : ℕ}
    {action : ℕ → SampleSpace α K → Fin K}
    (hadapt : ∀ n, Measurable[obsFiltrationAux action n] (action n)) (n : ℕ) :
    obsFiltrationAux action n ≤ fullFiltration α K n := by
  induction n with
  | zero => rw [obsFiltrationAux_zero, fullFiltration_zero]
  | succ n ih =>
    rw [obsFiltrationAux_succ]
    refine sup_le (ih.trans ((fullFiltration α K).mono (Nat.le_succ n))) ?_
    refine Measurable.comap_le fun s hs ↦ ?_
    have hact : Measurable[fullFiltration α K (n + 1)] (action n) :=
      (hadapt n).mono (ih.trans ((fullFiltration α K).mono (Nat.le_succ n))) le_rfl
    have heq : (fun ω : SampleSpace α K ↦ ω (n, action n ω)) ⁻¹' s =
        ⋃ a : Fin K, (action n ⁻¹' {a}) ∩ ((fun ω : SampleSpace α K ↦ ω (n, a)) ⁻¹' s) := by
      ext ω; simp
    rw [heq]
    refine MeasurableSet.iUnion fun a ↦ (hact (MeasurableSet.singleton a)).inter ?_
    have hcoord : Measurable[fullFiltration α K (n + 1)] (fun ω : SampleSpace α K ↦ ω (n, a)) := by
      rw [fullFiltration_eq_blockSigma]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun (q : ℕ × Fin K) (ω : SampleSpace α K) ↦ ω q) (S := {q : ℕ × Fin K | q.1 < n + 1})
        (i := (n, a)) (Set.mem_ofPred_eq.mpr (Nat.lt_succ_self n))
    exact hcoord hs

/-- Causal sequential control policy selecting an arm `action n : SampleSpace α K → Fin K`
measurable with respect to the $\sigma$-algebra generated by prior observed samples. -/
structure ControlPolicy (α : Type*) [MeasurableSpace α] (K : ℕ) where
  /-- Arm selection rule at each time step `n`. -/
  action : ℕ → SampleSpace α K → Fin K
  /-- Causality: `action n` is measurable with respect to observations prior to time `n`. -/
  adapted : ∀ n, Measurable[obsFiltrationAux action n] (action n)

section LawsAndFiltrations

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Pre-change product probability measure $\mathbb{P}_\infty$ on `SampleSpace α K`. -/
noncomputable def BanditQCDModel.preLaw (M : BanditQCDModel α K) : Measure (SampleSpace α K) :=
  Measure.infinitePi (fun p : ℕ × Fin K ↦ M.preMeasure p.2)

/-- Definitional equation for `BanditQCDModel.preLaw`. -/
theorem BanditQCDModel.preLaw_def (M : BanditQCDModel α K) :
    M.preLaw = Measure.infinitePi (fun p : ℕ × Fin K ↦ M.preMeasure p.2) := rfl

/-- `M.preLaw` is a probability measure on `SampleSpace α K`. -/
instance instIsProbabilityMeasurePreLaw (M : BanditQCDModel α K) :
    IsProbabilityMeasure M.preLaw := by rw [M.preLaw_def]; infer_instance

/-- Post-change product probability measure $\mathbb{P}_{\nu, \mathcal{A}}$ on `SampleSpace α K`
with change-point `ν` and affected arm subset `A_set`. -/
noncomputable def BanditQCDModel.postLaw (M : BanditQCDModel α K) (ν : ℕ)
    (A_set : Finset (Fin K)) : Measure (SampleSpace α K) :=
  Measure.infinitePi (fun p : ℕ × Fin K ↦
    if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2)

/-- Definitional equation for `BanditQCDModel.postLaw`. -/
theorem BanditQCDModel.postLaw_def (M : BanditQCDModel α K) (ν : ℕ) (A_set : Finset (Fin K)) :
    M.postLaw ν A_set = Measure.infinitePi (fun p : ℕ × Fin K ↦
      if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2) := rfl

/-- `M.postLaw ν A_set` is a probability measure on `SampleSpace α K`. -/
instance instIsProbabilityMeasurePostLaw (M : BanditQCDModel α K) (ν : ℕ)
    (A_set : Finset (Fin K)) : IsProbabilityMeasure (M.postLaw ν A_set) := by
  have hprob : ∀ p : ℕ × Fin K, IsProbabilityMeasure
      (if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2) :=
    fun p ↦ by split_ifs <;> infer_instance
  rw [M.postLaw_def]; infer_instance

@[simp]
theorem BanditQCDModel.postLaw_empty (M : BanditQCDModel α K) (ν : ℕ) :
    M.postLaw ν ∅ = M.preLaw := by simp [M.postLaw_def, M.preLaw_def]

/-- Marginal law of coordinate `(n, a)` under `M.preLaw`. -/
theorem BanditQCDModel.preLaw_map_eval (M : BanditQCDModel α K) (n : ℕ) (a : Fin K) :
    M.preLaw.map (fun ω ↦ ω (n, a)) = M.preMeasure a := by
  rw [M.preLaw_def]
  exact Measure.infinitePi_map_eval (fun p : ℕ × Fin K ↦ M.preMeasure p.2) (n, a)

/-- Marginal law of coordinate `(n, a)` under `M.postLaw ν A_set`. -/
theorem BanditQCDModel.postLaw_map_eval (M : BanditQCDModel α K) (ν : ℕ)
    (A_set : Finset (Fin K)) (n : ℕ) (a : Fin K) :
    (M.postLaw ν A_set).map (fun ω ↦ ω (n, a)) =
      if ν ≤ n ∧ a ∈ A_set then M.postMeasure a else M.preMeasure a := by
  have hprob : ∀ p : ℕ × Fin K, IsProbabilityMeasure
      (if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2) :=
    fun p ↦ by split_ifs <;> infer_instance
  rw [M.postLaw_def]
  exact Measure.infinitePi_map_eval
    (fun p : ℕ × Fin K ↦ if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2)
    (n, a)

/-- Observation filtration associated with a causal control policy `A : ControlPolicy α K`. -/
def ControlPolicy.filtration (A : ControlPolicy α K) :
    Filtration ℕ (inferInstance : MeasurableSpace (SampleSpace α K)) where
  seq := obsFiltrationAux A.action
  mono' _ _ hmn := obsFiltrationAux_mono A.action hmn
  le' n := (obsFiltrationAux_le_fullFiltration A.adapted n).trans ((fullFiltration α K).le n)

/-- Definitional equation for `ControlPolicy.filtration`. -/
theorem ControlPolicy.filtration_def (A : ControlPolicy α K) (n : ℕ) :
    A.filtration n = obsFiltrationAux A.action n := rfl

@[simp]
theorem ControlPolicy.filtration_apply (A : ControlPolicy α K) (n : ℕ) :
    A.filtration n = obsFiltrationAux A.action n := rfl

/-- The policy observation filtration is contained in the full observation filtration. -/
theorem ControlPolicy.filtration_le_fullFiltration (A : ControlPolicy α K) (n : ℕ) :
    A.filtration n ≤ fullFiltration α K n := obsFiltrationAux_le_fullFiltration A.adapted n

/-- Measurability of `A.action n` with respect to `A.filtration n`. -/
theorem ControlPolicy.measurable_action_filtration (A : ControlPolicy α K) (n : ℕ) :
    Measurable[A.filtration n] (A.action n) := A.adapted n

/-- Ambient measurability of `A.action n`. -/
@[fun_prop]
theorem ControlPolicy.measurable_action (A : ControlPolicy α K) (n : ℕ) :
    Measurable (A.action n) := (A.adapted n).mono (A.filtration.le n) le_rfl

/-- Measurability of the selected observation `ω ↦ ω (n, A.action n ω)` with respect to
`A.filtration (n + 1)`. -/
theorem ControlPolicy.measurable_obs_action (A : ControlPolicy α K) (n : ℕ) :
    Measurable[A.filtration (n + 1)] (fun ω : SampleSpace α K ↦ ω (n, A.action n ω)) :=
  Measurable.of_comap_le le_sup_right

/-! ### Independence, Shift-Invariance, and Pre-Change Agreement -/

private lemma indep_coord_fullFiltration_infinitePi (μ : ℕ × Fin K → Measure α)
    [∀ p, IsProbabilityMeasure (μ p)] (n : ℕ) (a : Fin K) :
    Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance)
      (fullFiltration α K n) (Measure.infinitePi μ) := by
  let Z : (ℕ × Fin K) → SampleSpace α K → α := fun p ω ↦ ω p
  have hdisj : Disjoint ({(n, a)} : Set (ℕ × Fin K)) {q : ℕ × Fin K | q.1 < n} := by
    rw [Set.disjoint_left]; intro q hq1 hq2
    simp only [Set.mem_singleton_iff] at hq1; subst hq1; exact Nat.lt_irrefl n hq2
  have hb := TauCeti.Probability.indep_blockSigma_of_disjoint
    (TauCeti.Probability.iIndepFun_eval_infinitePi μ) (fun p ↦ measurable_pi_apply p) hdisj
  have hleft : MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance ≤
      TauCeti.Probability.blockSigma Z {(n, a)} :=
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
      (S := {(n, a)}) (Set.mem_singleton (n, a))).comap_le
  rw [fullFiltration_eq_blockSigma]
  exact ProbabilityTheory.indep_of_indep_of_le_left hb hleft

private lemma indep_shiftSample_fullFiltration_infinitePi (μ : ℕ × Fin K → Measure α)
    [∀ p, IsProbabilityMeasure (μ p)] (n : ℕ) :
    Indep (MeasurableSpace.comap (shiftSample (α := α) (K := K) n) inferInstance)
      (fullFiltration α K n) (Measure.infinitePi μ) := by
  let Z : (ℕ × Fin K) → SampleSpace α K → α := fun p ω ↦ ω p
  have hdisj : Disjoint {q : ℕ × Fin K | n ≤ q.1} {q : ℕ × Fin K | q.1 < n} := by
    rw [Set.disjoint_left]; intro q hq1 hq2
    simp only [Set.mem_ofPred_eq] at hq1 hq2; exact not_le_of_gt hq2 hq1
  have hb := TauCeti.Probability.indep_blockSigma_of_disjoint
    (TauCeti.Probability.iIndepFun_eval_infinitePi μ) (fun p ↦ measurable_pi_apply p) hdisj
  have hshift_meas : Measurable[TauCeti.Probability.blockSigma Z {q : ℕ × Fin K | n ≤ q.1}]
      (shiftSample (α := α) (K := K) n) := by
    refine @Measurable.of_eval (SampleSpace α K) (ℕ × Fin K) (fun _ ↦ α)
      (TauCeti.Probability.blockSigma Z {q : ℕ × Fin K | n ≤ q.1}) _
      (shiftSample (α := α) (K := K) n) fun p ↦ ?_
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
      (S := {q : ℕ × Fin K | n ≤ q.1}) (i := (n + p.1, p.2)) (Nat.le_add_right n p.1)
  rw [fullFiltration_eq_blockSigma]
  exact ProbabilityTheory.indep_of_indep_of_le_left hb hshift_meas.comap_le

/-- Under `M.preLaw`, the coordinate `ω (n, a)` is independent of `fullFiltration α K n`. -/
theorem indep_coord_fullFiltration_preLaw (M : BanditQCDModel α K) (n : ℕ) (a : Fin K) :
    Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance)
      (fullFiltration α K n) M.preLaw := by
  rw [M.preLaw_def]; exact indep_coord_fullFiltration_infinitePi _ n a

/-- `IndepFun` formulation of `indep_coord_fullFiltration_preLaw`. -/
theorem indepFun_coord_fullFiltration_preLaw (M : BanditQCDModel α K) (n : ℕ) (a : Fin K) :
    IndepFun (fun ω : SampleSpace α K ↦ ω (n, a))
      (fun ω : SampleSpace α K ↦ fun p : {q : ℕ × Fin K // q.1 < n} ↦ ω p.1) M.preLaw := by
  rw [IndepFun_iff_Indep]; exact indep_coord_fullFiltration_preLaw M n a

/-- Under `M.postLaw ν A_set`, the coordinate `ω (n, a)` is independent of
`fullFiltration α K n`. -/
theorem indep_coord_fullFiltration_postLaw (M : BanditQCDModel α K) (ν : ℕ)
    (A_set : Finset (Fin K)) (n : ℕ) (a : Fin K) :
    Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance)
      (fullFiltration α K n) (M.postLaw ν A_set) := by
  have hprob : ∀ p : ℕ × Fin K, IsProbabilityMeasure
      (if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2) :=
    fun p ↦ by split_ifs <;> infer_instance
  rw [M.postLaw_def]; exact indep_coord_fullFiltration_infinitePi _ n a

/-- `IndepFun` formulation of `indep_coord_fullFiltration_postLaw`. -/
theorem indepFun_coord_fullFiltration_postLaw (M : BanditQCDModel α K) (ν : ℕ)
    (A_set : Finset (Fin K)) (n : ℕ) (a : Fin K) :
    IndepFun (fun ω : SampleSpace α K ↦ ω (n, a))
      (fun ω : SampleSpace α K ↦ fun p : {q : ℕ × Fin K // q.1 < n} ↦ ω p.1)
      (M.postLaw ν A_set) := by
  rw [IndepFun_iff_Indep]; exact indep_coord_fullFiltration_postLaw M ν A_set n a

/-- Under `M.postLaw ν A_set`, the shifted trajectory `shiftSample n` is independent of
`fullFiltration α K n`. -/
theorem indep_shiftSample_fullFiltration_postLaw (M : BanditQCDModel α K) (ν : ℕ)
    (A_set : Finset (Fin K)) (n : ℕ) :
    Indep (MeasurableSpace.comap (shiftSample (α := α) (K := K) n) inferInstance)
      (fullFiltration α K n) (M.postLaw ν A_set) := by
  have hprob : ∀ p : ℕ × Fin K, IsProbabilityMeasure
      (if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2) :=
    fun p ↦ by split_ifs <;> infer_instance
  rw [M.postLaw_def]; exact indep_shiftSample_fullFiltration_infinitePi _ n

/-- `IndepFun` formulation of `indep_shiftSample_fullFiltration_postLaw`. -/
theorem indepFun_shiftSample_fullFiltration_postLaw (M : BanditQCDModel α K) (ν : ℕ)
    (A_set : Finset (Fin K)) (n : ℕ) :
    IndepFun (shiftSample (α := α) (K := K) n)
      (fun ω : SampleSpace α K ↦ fun p : {q : ℕ × Fin K // q.1 < n} ↦ ω p.1)
      (M.postLaw ν A_set) := by
  rw [IndepFun_iff_Indep]; exact indep_shiftSample_fullFiltration_postLaw M ν A_set n

/-- Pushing forward `M.postLaw ν A_set` by `shiftSample ℓ` for `ν ≤ ℓ` yields
`M.postLaw 0 A_set`. -/
theorem map_shiftSample_postLaw (M : BanditQCDModel α K) {ν ℓ : ℕ} (hνℓ : ν ≤ ℓ)
    (A_set : Finset (Fin K)) :
    (M.postLaw ν A_set).map (shiftSample ℓ) = M.postLaw 0 A_set := by
  classical
  have hprob_post : ∀ p : ℕ × Fin K, IsProbabilityMeasure
      (if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2) :=
    fun p ↦ by split_ifs <;> infer_instance
  have hprob_zero : ∀ p : ℕ × Fin K, IsProbabilityMeasure
      (if 0 ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2) :=
    fun p ↦ by split_ifs <;> infer_instance
  rw [M.postLaw_def 0 A_set]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_shiftSample ℓ)
    (MeasurableSet.pi s.countable_toSet fun p _ ↦ ht p)]
  let emb : (ℕ × Fin K) ↪ (ℕ × Fin K) :=
    ⟨fun p ↦ (ℓ + p.1, p.2), fun p q hpq ↦ by
      cases p; cases q; simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (Nat.add_left_cancel hpq.1) hpq.2⟩
  let t' : (ℕ × Fin K) → Set α :=
    fun q ↦ if hq : ∃ p, emb p = q then t hq.choose else Set.univ
  have ht'_meas : ∀ q, MeasurableSet (t' q) := fun q ↦ by
    dsimp only [t']; split_ifs; · exact ht _
    · exact MeasurableSet.univ
  have hpre : shiftSample ℓ ⁻¹' (Set.pi (↑s) t) = Set.pi (↑(s.map emb)) t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, shiftSample_apply, Finset.mem_map]
    refine ⟨fun hω q ⟨p, hp, hpq⟩ ↦ ?_, fun hω p hp ↦ ?_⟩
    · have hex : ∃ p', emb p' = q := ⟨p, hpq⟩
      have hchoose : hex.choose = p := emb.injective (hex.choose_spec.trans hpq.symm)
      dsimp only [t']; rw [dite_eq_left hex, hchoose, ← hpq]; exact hω p hp
    · have hex : ∃ p', emb p' = emb p := ⟨p, rfl⟩
      have hchoose : hex.choose = p := emb.injective hex.choose_spec
      have hmem := hω (emb p) ⟨p, hp, rfl⟩
      dsimp only [t'] at hmem; rw [dite_eq_left hex, hchoose] at hmem; exact hmem
  rw [hpre, M.postLaw_def ν A_set, Measure.infinitePi_pi _ fun q _ ↦ ht'_meas q,
    Finset.prod_map]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hex : ∃ p', emb p' = emb p := ⟨p, rfl⟩
  have ht'_eq : t' (emb p) = t p := by
    dsimp only [t']; rw [dite_eq_left hex, emb.injective hex.choose_spec]
  have hemb_fst : (emb p).1 = ℓ + p.1 := rfl
  have hemb_snd : (emb p).2 = p.2 := rfl
  rw [ht'_eq, hemb_fst, hemb_snd]
  by_cases ha : p.2 ∈ A_set
  · simp [ha, le_trans hνℓ (Nat.le_add_right ℓ p.1)]
  · simp [ha]

/-- Pushing forward `M.preLaw` by `shiftSample ℓ` yields `M.preLaw`. -/
theorem map_shiftSample_preLaw (M : BanditQCDModel α K) (ℓ : ℕ) :
    M.preLaw.map (shiftSample ℓ) = M.preLaw := by
  simpa using map_shiftSample_postLaw M (Nat.zero_le ℓ) ∅

/-- For `n ≤ ν`, `M.preLaw` and `M.postLaw ν A_set` agree on `fullFiltration α K n`. -/
theorem preLaw_trim_fullFiltration_eq_postLaw (M : BanditQCDModel α K) {n ν : ℕ} (hnν : n ≤ ν)
    (A_set : Finset (Fin K)) :
    M.preLaw.trim ((fullFiltration α K).le n) =
      (M.postLaw ν A_set).trim ((fullFiltration α K).le n) := by
  let S : Set (ℕ × Fin K) := {q : ℕ × Fin K | q.1 < n}
  have hprob : ∀ p : ℕ × Fin K, IsProbabilityMeasure
      (if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2) :=
    fun p ↦ by split_ifs <;> infer_instance
  have hmap : M.preLaw.map S.domRestrict = (M.postLaw ν A_set).map S.domRestrict := by
    rw [M.preLaw_def, M.postLaw_def, Measure.infinitePi_map_restrict',
      Measure.infinitePi_map_restrict']
    congr 1 with p
    have hnot : ¬ (ν ≤ p.1.1 ∧ p.1.2 ∈ A_set) := fun h ↦ not_le_of_gt p.2 (hnν.trans h.1)
    rw [ite_eq_right hnot]
  refine @Measure.ext _ (fullFiltration α K n) _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq ((fullFiltration α K).le n) hs,
    trim_measurableSet_eq ((fullFiltration α K).le n) hs]
  obtain ⟨t, ht, hst⟩ := hs
  change S.domRestrict ⁻¹' t = s at hst
  rw [← hst, ← Measure.map_apply (Set.measurable_restrict S) ht, hmap,
    Measure.map_apply (Set.measurable_restrict S) ht]

/-- For `n ≤ ν`, `M.preLaw` and `M.postLaw ν A_set` agree on `A.filtration n`. -/
theorem preLaw_trim_filtration_eq_postLaw (M : BanditQCDModel α K) (A : ControlPolicy α K)
    {n ν : ℕ} (hnν : n ≤ ν) (A_set : Finset (Fin K)) :
    M.preLaw.trim (A.filtration.le n) = (M.postLaw ν A_set).trim (A.filtration.le n) := by
  refine @Measure.ext _ (A.filtration n) _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq (A.filtration.le n) hs,
    trim_measurableSet_eq (A.filtration.le n) hs]
  have hs_full : MeasurableSet[fullFiltration α K n] s := A.filtration_le_fullFiltration n s hs
  rw [← trim_measurableSet_eq ((fullFiltration α K).le n) hs_full,
    ← trim_measurableSet_eq ((fullFiltration α K).le n) hs_full]
  have htrim := preLaw_trim_fullFiltration_eq_postLaw M hnν A_set
  exact congrArg (fun μ : @Measure (SampleSpace α K) (fullFiltration α K n) ↦ μ s) htrim

end LawsAndFiltrations

/-! ### Bandit Arms, Suboptimality Gaps, MTFA, and WADD Metrics -/

section Delay

variable {α : Type*} {K : ℕ}

/-- Real-valued positive-part detection delay random variable `(T ω - ν)⁺` for change-point `ν`. -/
noncomputable def delayRV (T : SampleSpace α K → WithTop ℕ) (ν : ℕ) (ω : SampleSpace α K) : ℝ :=
  ((T ω - (ν : WithTop ℕ)).untopA : ℝ)

/-- Definitional equation for `delayRV`. -/
theorem delayRV_def (T : SampleSpace α K → WithTop ℕ) (ν : ℕ) (ω : SampleSpace α K) :
    delayRV T ν ω = ((T ω - (ν : WithTop ℕ)).untopA : ℝ) := rfl

@[simp]
theorem delayRV_apply (T : SampleSpace α K → WithTop ℕ) (ν : ℕ) (ω : SampleSpace α K) :
    delayRV T ν ω = ((T ω - (ν : WithTop ℕ)).untopA : ℝ) := rfl

/-- Nonnegativity of `delayRV T ν ω`. -/
theorem delayRV_nonneg (T : SampleSpace α K → WithTop ℕ) (ν : ℕ) (ω : SampleSpace α K) :
    0 ≤ delayRV T ν ω := Nat.cast_nonneg _

/-- Evaluation of `delayRV T ν ω` when `T ω = (k : WithTop ℕ)`. -/
theorem delayRV_of_coe {T : SampleSpace α K → WithTop ℕ} {ω : SampleSpace α K} {k : ℕ} (ν : ℕ)
    (h : T ω = (k : WithTop ℕ)) : delayRV T ν ω = ((k - ν : ℕ) : ℝ) := by
  rw [delayRV_apply, h]; rfl

/-- Upper bound on `delayRV T ν ω` when `T ω ≤ (k : WithTop ℕ)`. -/
theorem delayRV_le_of_le {T : SampleSpace α K → WithTop ℕ} {ω : SampleSpace α K} {k : ℕ} (ν : ℕ)
    (h : T ω ≤ (k : WithTop ℕ)) : delayRV T ν ω ≤ ((k - ν : ℕ) : ℝ) := by
  have hne : T ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) h
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨m, hm⟩
  rw [← hm] at h; rw [delayRV_of_coe ν hm.symm]
  exact Nat.cast_le.mpr (Nat.sub_le_sub_right (WithTop.coe_le_coe.mp h) ν)

end Delay

section Metrics

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Optimal post-change KL divergence
$I_{\mathcal{A}} = \max_{a \in \mathcal{A}} D(f_{a,1}\,\|\,f_{a,0})$
(or `0` when `A_set` is empty). -/
noncomputable def BanditQCDModel.maxKL (M : BanditQCDModel α K) (A_set : Finset (Fin K)) : ℝ :=
  if h : A_set.Nonempty then A_set.sup' h M.klDiv else 0

/-- Definitional equation for `BanditQCDModel.maxKL`. -/
theorem BanditQCDModel.maxKL_def (M : BanditQCDModel α K) (A_set : Finset (Fin K)) :
    M.maxKL A_set = if h : A_set.Nonempty then A_set.sup' h M.klDiv else 0 := rfl

/-- Unfolding of `M.maxKL A_set` when `A_set` is nonempty. -/
theorem BanditQCDModel.maxKL_of_nonempty (M : BanditQCDModel α K) {A_set : Finset (Fin K)}
    (h : A_set.Nonempty) : M.maxKL A_set = A_set.sup' h M.klDiv := dite_eq_left h

@[simp]
theorem BanditQCDModel.maxKL_empty (M : BanditQCDModel α K) : M.maxKL ∅ = 0 :=
  dite_eq_right Finset.not_nonempty_empty

/-- Strict positivity of `M.maxKL A_set` for nonempty `A_set` when every arm has positive KL. -/
theorem BanditQCDModel.maxKL_pos (M : BanditQCDModel α K) {A_set : Finset (Fin K)}
    (hA : A_set.Nonempty) (hkl : ∀ a, 0 < M.klDiv a) : 0 < M.maxKL A_set := by
  rw [M.maxKL_of_nonempty hA]; obtain ⟨a, ha⟩ := hA
  exact lt_of_lt_of_le (hkl a) (Finset.le_sup' M.klDiv ha)

/-- Upper bound `M.klDiv a ≤ M.maxKL A_set` for any affected arm `a ∈ A_set`. -/
theorem BanditQCDModel.le_maxKL (M : BanditQCDModel α K) {A_set : Finset (Fin K)} {a : Fin K}
    (ha : a ∈ A_set) : M.klDiv a ≤ M.maxKL A_set := by
  rw [M.maxKL_of_nonempty ⟨a, ha⟩]; exact Finset.le_sup' M.klDiv ha

/-- Existence of an affected arm achieving `M.maxKL A_set` when `A_set` is nonempty. -/
theorem BanditQCDModel.exists_eq_maxKL (M : BanditQCDModel α K) {A_set : Finset (Fin K)}
    (hA : A_set.Nonempty) : ∃ a ∈ A_set, M.klDiv a = M.maxKL A_set := by
  rw [M.maxKL_of_nonempty hA]
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' hA M.klDiv
  exact ⟨a, ha, hsup.symm⟩

/-- Post-change expected log-likelihood ratio reward $\mu_a$ of arm `a` under affected set `A_set`:
`M.klDiv a` if `a ∈ A_set` and `-M.revKlDiv a` otherwise. -/
noncomputable def BanditQCDModel.armMean (M : BanditQCDModel α K) (A_set : Finset (Fin K))
    (a : Fin K) : ℝ :=
  if a ∈ A_set then M.klDiv a else -M.revKlDiv a

/-- Definitional equation for `BanditQCDModel.armMean`. -/
theorem BanditQCDModel.armMean_def (M : BanditQCDModel α K) (A_set : Finset (Fin K)) (a : Fin K) :
    M.armMean A_set a = if a ∈ A_set then M.klDiv a else -M.revKlDiv a := rfl

@[simp]
theorem BanditQCDModel.armMean_of_mem (M : BanditQCDModel α K) {A_set : Finset (Fin K)} {a : Fin K}
    (ha : a ∈ A_set) : M.armMean A_set a = M.klDiv a := ite_eq_left ha

@[simp]
theorem BanditQCDModel.armMean_of_notMem (M : BanditQCDModel α K) {A_set : Finset (Fin K)}
    {a : Fin K} (ha : a ∉ A_set) : M.armMean A_set a = -M.revKlDiv a := ite_eq_right ha

/-- Suboptimality gap $\Delta_a = I_{\mathcal{A}} - \mu_a$ of arm `a` under affected set `A_set`. -/
noncomputable def BanditQCDModel.armGap (M : BanditQCDModel α K) (A_set : Finset (Fin K))
    (a : Fin K) : ℝ :=
  M.maxKL A_set - M.armMean A_set a

/-- Definitional equation for `BanditQCDModel.armGap`. -/
theorem BanditQCDModel.armGap_def (M : BanditQCDModel α K) (A_set : Finset (Fin K)) (a : Fin K) :
    M.armGap A_set a = M.maxKL A_set - M.armMean A_set a := rfl

@[simp]
theorem BanditQCDModel.armGap_apply (M : BanditQCDModel α K) (A_set : Finset (Fin K)) (a : Fin K) :
    M.armGap A_set a = M.maxKL A_set - M.armMean A_set a := rfl

/-- Every arm mean is bounded above by `M.maxKL A_set` when `A_set` is nonempty and KL divergences
are positive. -/
theorem BanditQCDModel.armMean_le_maxKL (M : BanditQCDModel α K) {A_set : Finset (Fin K)}
    (hA : A_set.Nonempty) (hkl : ∀ b, 0 < M.klDiv b) (hrev : ∀ b, 0 < M.revKlDiv b) (a : Fin K) :
    M.armMean A_set a ≤ M.maxKL A_set := by
  by_cases ha : a ∈ A_set
  · rw [M.armMean_of_mem ha]; exact M.le_maxKL ha
  · rw [M.armMean_of_notMem ha]
    exact (neg_lt_zero.mpr (hrev a)).le.trans (M.maxKL_pos hA hkl).le

/-- Nonnegativity of `M.armGap A_set a` when `A_set` is nonempty and KL divergences are positive. -/
theorem BanditQCDModel.armGap_nonneg (M : BanditQCDModel α K) {A_set : Finset (Fin K)}
    (hA : A_set.Nonempty) (hkl : ∀ b, 0 < M.klDiv b) (hrev : ∀ b, 0 < M.revKlDiv b) (a : Fin K) :
    0 ≤ M.armGap A_set a := sub_nonneg.mpr (M.armMean_le_maxKL hA hkl hrev a)

/-- Nonnegativity of `M.armGap A_set a` under `HasSubgaussianLLR M v`. -/
theorem HasSubgaussianLLR.armGap_nonneg {M : BanditQCDModel α K} {v : ℝ} (h : HasSubgaussianLLR M v)
    {A_set : Finset (Fin K)} (hA : A_set.Nonempty) (a : Fin K) :
    0 ≤ M.armGap A_set a := M.armGap_nonneg hA h.klDiv_pos h.revKlDiv_pos a

/-- Post-change expectation of `M.llr a (ω (n, a))` at any time `n ≥ ν`. -/
theorem BanditQCDModel.integral_llr_obs_postLaw (M : BanditQCDModel α K) {ν n : ℕ} (hνn : ν ≤ n)
    (A_set : Finset (Fin K)) (a : Fin K) :
    ∫ ω : SampleSpace α K, M.llr a (ω (n, a)) ∂(M.postLaw ν A_set) = M.armMean A_set a := by
  have heval : ∫ ω : SampleSpace α K, M.llr a (ω (n, a)) ∂(M.postLaw ν A_set) =
      ∫ x, M.llr a x ∂((M.postLaw ν A_set).map (fun ω ↦ ω (n, a))) :=
    (integral_map (measurable_pi_apply (n, a)).aemeasurable
      (M.measurable_llr a).aestronglyMeasurable).symm
  rw [heval, M.postLaw_map_eval ν A_set n a]
  by_cases ha : a ∈ A_set
  · rw [ite_eq_left ⟨hνn, ha⟩, M.armMean_of_mem ha, ← M.klDiv_eq_integral_postMeasure a]
  · rw [ite_eq_right (fun h ↦ ha h.2), M.armMean_of_notMem ha,
      M.revKlDiv_eq_integral_preMeasure a, integral_neg, neg_neg]

/-- Pre-change expectation of `M.llr a (ω (n, a))` under `M.preLaw`. -/
theorem BanditQCDModel.integral_llr_obs_preLaw (M : BanditQCDModel α K) (n : ℕ) (a : Fin K) :
    ∫ ω : SampleSpace α K, M.llr a (ω (n, a)) ∂M.preLaw = -M.revKlDiv a := by
  have heval : ∫ ω : SampleSpace α K, M.llr a (ω (n, a)) ∂M.preLaw =
      ∫ x, M.llr a x ∂(M.preLaw.map (fun ω ↦ ω (n, a))) :=
    (integral_map (measurable_pi_apply (n, a)).aemeasurable
      (M.measurable_llr a).aestronglyMeasurable).symm
  rw [heval, M.preLaw_map_eval n a, M.revKlDiv_eq_integral_preMeasure a, integral_neg, neg_neg]

/-- Sub-Gaussian MGF property for the centered post-change observation LLR
`ω ↦ M.llr a (ω (n, a)) - M.armMean A_set a` at any post-change step `n ≥ ν`. -/
theorem HasTwoSidedSubgaussianLLR.hasSubgaussianMGF_obs_postLaw {M : BanditQCDModel α K} {v : ℝ}
    (h : HasTwoSidedSubgaussianLLR M v) {ν n : ℕ} (hνn : ν ≤ n)
    (A_set : Finset (Fin K)) (a : Fin K) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun ω : SampleSpace α K ↦ M.llr a (ω (n, a)) - M.armMean A_set a)
      ⟨v, h.nonneg_v⟩ (M.postLaw ν A_set) := by
  by_cases ha : a ∈ A_set
  · have hmap : ProbabilityTheory.HasSubgaussianMGF (fun x ↦ M.llr a x - M.klDiv a)
        ⟨v, h.nonneg_v⟩ ((M.postLaw ν A_set).map (fun ω : SampleSpace α K ↦ ω (n, a))) := by
      rw [M.postLaw_map_eval ν A_set n a, ite_eq_left ⟨hνn, ha⟩]
      exact h.toHasSubgaussianLLR.hasSubgaussianMGF_postMeasure a
    simpa [Function.comp_def, M.armMean_of_mem ha] using
      hmap.of_map (Y := fun ω : SampleSpace α K ↦ ω (n, a))
        (measurable_pi_apply (n, a)).aemeasurable
  · have hmap : ProbabilityTheory.HasSubgaussianMGF (fun x ↦ M.llr a x - (-M.revKlDiv a))
        ⟨v, h.nonneg_v⟩ ((M.postLaw ν A_set).map (fun ω : SampleSpace α K ↦ ω (n, a))) := by
      rw [M.postLaw_map_eval ν A_set n a, ite_eq_right (fun h ↦ ha h.2)]
      exact h.hasSubgaussianMGF_preMeasure a
    simpa [Function.comp_def, M.armMean_of_notMem ha] using
      hmap.of_map (Y := fun ω : SampleSpace α K ↦ ω (n, a))
        (measurable_pi_apply (n, a)).aemeasurable

/-- Sub-Gaussian MGF property for the centered pre-change observation LLR
`ω ↦ M.llr a (ω (n, a)) - (-M.revKlDiv a)` under `M.preLaw`. -/
theorem HasTwoSidedSubgaussianLLR.hasSubgaussianMGF_obs_preLaw {M : BanditQCDModel α K} {v : ℝ}
    (h : HasTwoSidedSubgaussianLLR M v) (n : ℕ) (a : Fin K) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun ω : SampleSpace α K ↦ M.llr a (ω (n, a)) - (-M.revKlDiv a))
      ⟨v, h.nonneg_v⟩ M.preLaw := by
  have hmap : ProbabilityTheory.HasSubgaussianMGF (fun x ↦ M.llr a x - (-M.revKlDiv a))
      ⟨v, h.nonneg_v⟩ (M.preLaw.map (fun ω : SampleSpace α K ↦ ω (n, a))) := by
    rw [M.preLaw_map_eval n a]
    exact h.hasSubgaussianMGF_preMeasure a
  simpa [Function.comp_def] using
    hmap.of_map (Y := fun ω : SampleSpace α K ↦ ω (n, a))
      (measurable_pi_apply (n, a)).aemeasurable

/-- Mean time to false alarm $\mathrm{MTFA}(T) = \mathbb{E}_\infty[T]$ in `ℝ≥0∞`. -/
noncomputable def BanditQCDModel.mtfa (M : BanditQCDModel α K)
    (T : SampleSpace α K → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (T ω) ∂M.preLaw

/-- Definitional equation for `BanditQCDModel.mtfa`. -/
theorem BanditQCDModel.mtfa_def (M : BanditQCDModel α K) (T : SampleSpace α K → WithTop ℕ) :
    M.mtfa T = ∫⁻ ω, ENat.toENNReal (T ω) ∂M.preLaw := rfl

/-- Measurability of `delayRV T ν` whenever `T` is measurable. -/
theorem measurable_delayRV {T : SampleSpace α K → WithTop ℕ} (hT : Measurable T) (ν : ℕ) :
    Measurable (delayRV T ν) :=
  (measurable_of_countable (fun z : WithTop ℕ ↦ ((z - (ν : WithTop ℕ)).untopA : ℝ))).comp hT

/-- Strong measurability of `delayRV T ν` whenever `T` is measurable. -/
theorem stronglyMeasurable_delayRV {T : SampleSpace α K → WithTop ℕ} (hT : Measurable T) (ν : ℕ) :
    StronglyMeasurable (delayRV T ν) :=
  (measurable_delayRV hT ν).stronglyMeasurable

/-- Lorden's worst-case average detection delay ($\mathrm{WADD}$) in `ℝ≥0∞`. -/
noncomputable def BanditQCDModel.wadd (M : BanditQCDModel α K) (A_set : Finset (Fin K))
    (A : ControlPolicy α K) (T : SampleSpace α K → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ ν : ℕ,
    @dite ℝ≥0∞
      ((∀ᵐ ω ∂M.postLaw ν A_set, T ω ≠ ⊤) ∧ Integrable (delayRV T ν) (M.postLaw ν A_set))
      (Classical.propDecidable _)
      (fun _ ↦ essSup
        (fun ω ↦ ENNReal.ofReal ((M.postLaw ν A_set)[delayRV T ν | A.filtration ν] ω))
        (M.postLaw ν A_set))
      (fun _ ↦ ⊤)

/-- Definitional equation for `BanditQCDModel.wadd`. -/
theorem BanditQCDModel.wadd_def (M : BanditQCDModel α K) (A_set : Finset (Fin K))
    (A : ControlPolicy α K) (T : SampleSpace α K → WithTop ℕ) :
    M.wadd A_set A T =
      ⨆ ν : ℕ,
        @dite ℝ≥0∞
          ((∀ᵐ ω ∂M.postLaw ν A_set, T ω ≠ ⊤) ∧ Integrable (delayRV T ν) (M.postLaw ν A_set))
          (Classical.propDecidable _)
          (fun _ ↦ essSup
            (fun ω ↦ ENNReal.ofReal ((M.postLaw ν A_set)[delayRV T ν | A.filtration ν] ω))
            (M.postLaw ν A_set))
          (fun _ ↦ ⊤) := rfl

/-- When all conditional delay expectations are almost surely bounded above, `M.wadd A_set A T`
coincides with the `ENNReal.ofReal`-lifted real essential supremum formula. -/
theorem BanditQCDModel.wadd_eq_iSup_ofReal_essSup (M : BanditQCDModel α K)
    (A_set : Finset (Fin K)) (A : ControlPolicy α K) (T : SampleSpace α K → WithTop ℕ)
    (hbdd : ∀ ν : ℕ, IsBoundedUnder (· ≤ ·) (ae (M.postLaw ν A_set))
      ((M.postLaw ν A_set)[delayRV T ν | A.filtration ν])) :
    M.wadd A_set A T =
      ⨆ ν : ℕ,
        @dite ℝ≥0∞
          ((∀ᵐ ω ∂M.postLaw ν A_set, T ω ≠ ⊤) ∧ Integrable (delayRV T ν) (M.postLaw ν A_set))
          (Classical.propDecidable _)
          (fun _ ↦ ENNReal.ofReal
            (essSup ((M.postLaw ν A_set)[delayRV T ν | A.filtration ν]) (M.postLaw ν A_set)))
          (fun _ ↦ ⊤) := by
  rw [M.wadd_def]
  refine iSup_congr fun ν ↦ ?_
  by_cases hν :
      (∀ᵐ ω ∂M.postLaw ν A_set, T ω ≠ ⊤) ∧ Integrable (delayRV T ν) (M.postLaw ν A_set)
  · rw [dite_eq_left hν, dite_eq_left hν]
    have hnn : 0 ≤ᵐ[M.postLaw ν A_set] (M.postLaw ν A_set)[delayRV T ν | A.filtration ν] :=
      condExp_nonneg (ae_of_all _ (delayRV_nonneg T ν))
    have hcobdd : IsCoboundedUnder (· ≤ ·) (ae (M.postLaw ν A_set))
        ((M.postLaw ν A_set)[delayRV T ν | A.filtration ν]) := by
      refine ⟨0, fun a ha ↦ ?_⟩
      obtain ⟨ω, hω0, hωa⟩ := (hnn.and ha).exists
      exact hω0.trans hωa
    exact (ENNReal.ofReal_essSup hcobdd (hbdd ν)).symm
  · rw [dite_eq_right hν, dite_eq_right hν]

/-- Upper bound `M.wadd A_set A T ≤ ENNReal.ofReal C` from a uniform almost-sure upper bound `C`
on the conditional expected detection delay for every change-point `ν`. -/
theorem BanditQCDModel.wadd_le_ofReal_of_condExp_le (M : BanditQCDModel α K)
    (A_set : Finset (Fin K)) (A : ControlPolicy α K) (T : SampleSpace α K → WithTop ℕ)
    (hfin : ∀ ν : ℕ, ∀ᵐ ω ∂M.postLaw ν A_set, T ω ≠ ⊤)
    (hint : ∀ ν : ℕ, Integrable (delayRV T ν) (M.postLaw ν A_set)) (C : ℝ)
    (hbound : ∀ ν : ℕ,
      (M.postLaw ν A_set)[delayRV T ν | A.filtration ν] ≤ᵐ[M.postLaw ν A_set] fun _ ↦ C) :
    M.wadd A_set A T ≤ ENNReal.ofReal C := by
  rw [M.wadd_def]
  refine iSup_le fun ν ↦ ?_
  rw [dite_eq_left ⟨hfin ν, hint ν⟩]
  refine essSup_le_of_ae_le (ENNReal.ofReal C) ?_
  filter_upwards [hbound ν] with ω hω
  exact ENNReal.ofReal_le_ofReal hω

/-- Lower bound `ENNReal.ofReal c ≤ M.wadd A_set A T` from a set-integral lower bound on an
`A.filtration ν`-measurable event `E` of positive probability. -/
theorem BanditQCDModel.ofReal_le_wadd_of_setIntegral_ge (M : BanditQCDModel α K)
    (A_set : Finset (Fin K)) (A : ControlPolicy α K) (T : SampleSpace α K → WithTop ℕ)
    (ν : ℕ) {E : Set (SampleSpace α K)} (hE : MeasurableSet[A.filtration ν] E)
    (hE_pos : 0 < (M.postLaw ν A_set).real E) (c : ℝ)
    (hc : c * (M.postLaw ν A_set).real E ≤ ∫ ω in E, delayRV T ν ω ∂(M.postLaw ν A_set)) :
    ENNReal.ofReal c ≤ M.wadd A_set A T := by
  rw [M.wadd_def]
  refine le_iSup_of_le ν ?_
  by_cases hν :
      (∀ᵐ ω ∂M.postLaw ν A_set, T ω ≠ ⊤) ∧ Integrable (delayRV T ν) (M.postLaw ν A_set)
  · rw [dite_eq_left hν]
    let P := M.postLaw ν A_set
    let S := essSup (fun ω ↦ ENNReal.ofReal (P[delayRV T ν | A.filtration ν] ω)) P
    by_cases htop : S = ⊤
    · change ENNReal.ofReal c ≤ S; rw [htop]; exact le_top
    · have hae : ∀ᵐ ω ∂P, P[delayRV T ν | A.filtration ν] ω ≤ S.toReal := by
        filter_upwards [ENNReal.ae_le_essSup (μ := P)
          (fun ω ↦ ENNReal.ofReal (P[delayRV T ν | A.filtration ν] ω))] with ω hω
        have hω' : ENNReal.ofReal (P[delayRV T ν | A.filtration ν] ω) ≤ ENNReal.ofReal S.toReal :=
          hω.trans_eq (ENNReal.ofReal_toReal htop).symm
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hω'
      have hset_le : ∫ ω in E, P[delayRV T ν | A.filtration ν] ω ∂P ≤ S.toReal * P.real E := by
        have hmono := setIntegral_mono_ae_restrict integrable_condExp.integrableOn
          (integrableOn_const (measure_ne_top P E)) (ae_restrict_of_ae hae)
        simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
      rw [setIntegral_condExp (A.filtration.le ν) hν.2 hE] at hset_le
      have hc_le : c ≤ S.toReal := le_of_mul_le_mul_right (hc.trans hset_le) hE_pos
      exact (ENNReal.ofReal_le_ofReal hc_le).trans_eq (ENNReal.ofReal_toReal htop)
  · rw [dite_eq_right hν]
    exact le_top

end Metrics

end Papers.arxiv_2603_28563
