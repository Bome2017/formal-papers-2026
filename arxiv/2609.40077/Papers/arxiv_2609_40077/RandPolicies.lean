module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_40077.Policies

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Randomized Online Matching Policies, Unit-Cube Realization, and Oracle Supremum

This module formalizes measure-theoretic randomized nonanticipating online matching policies
`RandOnlinePolicy` over general probability spaces `(Ω, μ)`, Bochner expected matching cardinality
`randExpectedMatchingCard`, the uniform `[0, 1]` product realization `OnlinePolicy.toRandPolicy`
under `coinMeasure`, and the online oracle supremum `optOn` from Section 2 of Gałązka and Wdowicka,
*Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`).

## Main declarations

* `Papers.arxiv_2609_40077.RandOnlinePolicy`,
  `Papers.arxiv_2609_40077.RandOnlinePolicy.atOutcome`,
  `Papers.arxiv_2609_40077.DetOnlinePolicy.toRandPolicy`:
  general randomized nonanticipating policies and deterministic/outcome specializations.
* `Papers.arxiv_2609_40077.measurableSet_unmatchedVerts_eq`,
  `Papers.arxiv_2609_40077.measurable_matchCard_atOutcome`:
  measurability of online execution traces and matching sizes.
* `Papers.arxiv_2609_40077.randExpectedMatchingCard`,
  `Papers.arxiv_2609_40077.randExpectedMatchingCard_eq_integral_expectedMatchingCard`,
  `Papers.arxiv_2609_40077.randExpectedMatchingCard_le_optInitValue`:
  Bochner expected matching size and DP upper bound for all randomized policies.
* `Papers.arxiv_2609_40077.coinMeasure`, `Papers.arxiv_2609_40077.OnlinePolicy.toRandPolicy`,
  `Papers.arxiv_2609_40077.randExpectedMatchingCard_toRandPolicy`:
  independent `[0, 1]` coin-flip realization preserving expected matching cardinality.
* `Papers.arxiv_2609_40077.optOn`, `Papers.arxiv_2609_40077.optOn_eq_optInitValue`,
  `Papers.arxiv_2609_40077.expectedMatchingCard_le_optOn`,
  `Papers.arxiv_2609_40077.randExpectedMatchingCard_le_optOn`:
  online oracle benchmark over all nonanticipating randomized policies.

## Source correspondence

* `\label{sec:model}` (Section 2): `RandOnlinePolicy`, `randExpectedMatchingCard`, `optOn`,
  `optOn_eq_optInitValue`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Measure-theoretic randomized online policies and measurability -/

/-- A randomized nonanticipating online matching policy using internal randomness over a measurable
space `(Ω, μ)` independent of the tree-growth randomness. -/
structure RandOnlinePolicy (Ω : Type*) [MeasurableSpace Ω] where
  /-- Measurable seed-edge decision at time `2`. -/
  seedDec : Ω → Bool
  /-- Measurability of `seedDec`. -/
  measurable_seedDec : Measurable seedDec
  /-- Measurable step decision for parent `v : Fin t` at state `(h, U)`. -/
  acceptDec : ∀ (t : ℕ), TreeHistory t → Finset (Fin t) → Fin t → Ω → Bool
  /-- Measurability of `acceptDec t h U v`. -/
  measurable_acceptDec : ∀ t h U v, Measurable (acceptDec t h U v)

/-- Evaluate a randomized online policy at a fixed sample point `ω : Ω` as a deterministic
online policy. -/
def RandOnlinePolicy.atOutcome {Ω : Type*} [MeasurableSpace Ω]
    (π : RandOnlinePolicy Ω) (ω : Ω) : DetOnlinePolicy where
  seedDec := π.seedDec ω
  acceptDec t h U v := π.acceptDec t h U v ω

@[simp]
theorem RandOnlinePolicy.atOutcome_seedDec {Ω : Type*} [MeasurableSpace Ω]
    (π : RandOnlinePolicy Ω) (ω : Ω) :
    (π.atOutcome ω).seedDec = π.seedDec ω := by
  unfold RandOnlinePolicy.atOutcome; rfl

@[simp]
theorem RandOnlinePolicy.atOutcome_acceptDec {Ω : Type*} [MeasurableSpace Ω]
    (π : RandOnlinePolicy Ω) (ω : Ω) (t : ℕ) (h : TreeHistory t) (U : Finset (Fin t))
    (v : Fin t) :
    (π.atOutcome ω).acceptDec t h U v = π.acceptDec t h U v ω := by
  unfold RandOnlinePolicy.atOutcome; rfl

/-- Embed a deterministic online policy as a randomized policy on `PUnit`. -/
def DetOnlinePolicy.toRandPolicy (π : DetOnlinePolicy) : RandOnlinePolicy PUnit.{1} where
  seedDec _ := π.seedDec
  measurable_seedDec := measurable_const
  acceptDec t h U v _ := π.acceptDec t h U v
  measurable_acceptDec _ _ _ _ := measurable_const

@[simp]
theorem DetOnlinePolicy.toRandPolicy_atOutcome (π : DetOnlinePolicy) (ω : PUnit.{1}) :
    π.toRandPolicy.atOutcome ω = π := by
  unfold DetOnlinePolicy.toRandPolicy RandOnlinePolicy.atOutcome
  rfl

theorem measurableSet_unmatchedVerts_eq {Ω : Type*} [MeasurableSpace Ω]
    (π : RandOnlinePolicy Ω) :
    ∀ {t : ℕ} (h : TreeHistory t) (U : Finset (Fin t)),
      MeasurableSet {ω : Ω | unmatchedVerts (π.atOutcome ω) h = U}
  | 0, h, U => by
    have heq : {ω : Ω | unmatchedVerts (π.atOutcome ω) h = U} =
        if ∅ = U then Set.univ else ∅ := by
      ext ω; simp
    rw [heq]; split_ifs <;> simp
  | 1, h, U => by
    have heq : {ω : Ω | unmatchedVerts (π.atOutcome ω) h = U} =
        if Finset.univ = U then Set.univ else ∅ := by
      ext ω; simp
    rw [heq]; split_ifs <;> simp
  | 2, h, U => by
    obtain rfl : h = initHistory := treeHistory_two_eq_initHistory h
    have hT : MeasurableSet {ω : Ω | π.seedDec ω = true} :=
      π.measurable_seedDec (MeasurableSet.singleton true)
    have hF : MeasurableSet {ω : Ω | π.seedDec ω = false} :=
      π.measurable_seedDec (MeasurableSet.singleton false)
    have heq : {ω : Ω | unmatchedVerts (π.atOutcome ω) initHistory = U} =
        ({ω : Ω | π.seedDec ω = true} ∩ (if (∅ : Finset (Fin 2)) = U then Set.univ else ∅)) ∪
        ({ω : Ω | π.seedDec ω = false} ∩
          (if (Finset.univ : Finset (Fin 2)) = U then Set.univ else ∅)) := by
      ext ω
      rw [Set.mem_ofPred_eq, unmatchedVerts_init, RandOnlinePolicy.atOutcome_seedDec]
      cases hsd : π.seedDec ω <;> simp [hsd]
    rw [heq]
    refine MeasurableSet.union (hT.inter ?_) (hF.inter ?_) <;> split_ifs <;> simp
  | s + 3, (h, p), U' => by
    let hp : TreeHistory (s + 3) := (h, p)
    have hstep_eq : extendHistory h p = hp := by cases s <;> rfl
    change MeasurableSet {ω : Ω | unmatchedVerts (π.atOutcome ω) hp = U'}
    let F (U : Finset (Fin (s + 2))) (b : Bool) : Set Ω :=
      {ω : Ω | unmatchedVerts (π.atOutcome ω) h = U} ∩
      (if p ∈ U then π.acceptDec (s + 2) h U p ⁻¹' {b}
        else (if b = false then Set.univ else ∅)) ∩
      (if (if p ∈ U ∧ b = true then acceptUnmatched U p else rejectUnmatched U) = U'
        then Set.univ else ∅)
    have hmeasF : ∀ U b, MeasurableSet (F U b) := by
      intro U b
      refine MeasurableSet.inter (MeasurableSet.inter (measurableSet_unmatchedVerts_eq π h U) ?_) ?_
      · by_cases hpU : p ∈ U
        · simp only [hpU, ↓reduceIte]
          exact π.measurable_acceptDec (s + 2) h U p (MeasurableSet.singleton b)
        · simp only [hpU, ↓reduceIte]
          by_cases hb : b = false <;> simp [hb]
      · by_cases hcond :
            (if p ∈ U ∧ b = true then acceptUnmatched U p else rejectUnmatched U) = U' <;>
          simp [hcond]
    have heq : {ω : Ω | unmatchedVerts (π.atOutcome ω) hp = U'} =
        ⋃ (U : Finset (Fin (s + 2))) (b : Bool), F U b := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F]
      constructor
      · intro hu'
        refine ⟨unmatchedVerts (π.atOutcome ω) h,
          if p ∈ unmatchedVerts (π.atOutcome ω) h then
            π.acceptDec (s + 2) h (unmatchedVerts (π.atOutcome ω) h) p ω
          else false, ⟨⟨rfl, ?_⟩, ?_⟩⟩
        · by_cases hpU : p ∈ unmatchedVerts (π.atOutcome ω) h
          · simp [hpU]
          · simp [hpU]
        · have hstep : unmatchedVerts (π.atOutcome ω) (extendHistory h p) = U' := by
            simpa [hstep_eq] using hu'
          rw [unmatchedVerts_extendHistory _ (by omega : 2 ≤ s + 2) h p,
            RandOnlinePolicy.atOutcome_acceptDec] at hstep
          by_cases hpU : p ∈ unmatchedVerts (π.atOutcome ω) h
          · simp only [hpU, true_and, ↓reduceIte] at hstep ⊢
            simp only [hstep, ↓reduceIte, Set.mem_univ]
          · simp only [hpU, false_and, ↓reduceIte] at hstep ⊢
            simp only [hstep, ↓reduceIte, Set.mem_univ]
      · rintro ⟨U, b, ⟨⟨rfl, hb⟩, hres⟩⟩
        have hres' :
            (if p ∈ unmatchedVerts (π.atOutcome ω) h ∧ b = true then
              acceptUnmatched (unmatchedVerts (π.atOutcome ω) h) p
            else rejectUnmatched (unmatchedVerts (π.atOutcome ω) h)) = U' := by
          by_contra hnot; simp [hnot] at hres
        have hstep : unmatchedVerts (π.atOutcome ω) (extendHistory h p) =
            if p ∈ unmatchedVerts (π.atOutcome ω) h ∧ b = true then
              acceptUnmatched (unmatchedVerts (π.atOutcome ω) h) p
            else rejectUnmatched (unmatchedVerts (π.atOutcome ω) h) := by
          rw [unmatchedVerts_extendHistory _ (by omega : 2 ≤ s + 2) h p,
            RandOnlinePolicy.atOutcome_acceptDec]
          by_cases hpU : p ∈ unmatchedVerts (π.atOutcome ω) h
          · simp only [hpU, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hb
            simp [hpU, hb]
          · simp [hpU]
        rw [← hstep_eq]
        exact hstep.trans hres'
    rw [heq]
    exact MeasurableSet.iUnion (fun U ↦ MeasurableSet.iUnion (fun b ↦ hmeasF U b))

theorem measurable_matchCard_atOutcome {Ω : Type*} [MeasurableSpace Ω]
    (π : RandOnlinePolicy Ω) :
    ∀ {t : ℕ} (h : TreeHistory t), Measurable (fun ω : Ω ↦ (matchCard (π.atOutcome ω) h : ℝ))
  | 0, _ => by simp [measurable_const]
  | 1, _ => by simp [measurable_const]
  | 2, h => by
    obtain rfl : h = initHistory := treeHistory_two_eq_initHistory h
    have heq : (fun ω : Ω ↦ (matchCard (π.atOutcome ω) initHistory : ℝ)) =
        fun ω ↦ if π.seedDec ω = true then 1 else 0 := by
      ext ω
      rw [matchCard_init, RandOnlinePolicy.atOutcome_seedDec]
      cases hsd : π.seedDec ω <;> simp
    rw [heq]
    exact Measurable.ite (π.measurable_seedDec (MeasurableSet.singleton true))
      measurable_const measurable_const
  | s + 3, (h, p) => by
    let hp : TreeHistory (s + 3) := (h, p)
    have hstep_eq : extendHistory h p = hp := by cases s <;> rfl
    change Measurable (fun ω : Ω ↦ (matchCard (π.atOutcome ω) hp : ℝ))
    let g (ω : Ω) : ℝ :=
      ∑ U : Finset (Fin (s + 2)),
        if unmatchedVerts (π.atOutcome ω) h = U then
          if p ∈ U ∧ π.acceptDec (s + 2) h U p ω = true then (1 : ℝ) else 0
        else 0
    have hmg : Measurable g := by
      refine Finset.measurable_sum Finset.univ (fun U _ ↦ ?_)
      refine Measurable.ite (measurableSet_unmatchedVerts_eq π h U) ?_ measurable_const
      have hset : MeasurableSet {ω : Ω | p ∈ U ∧ π.acceptDec (s + 2) h U p ω = true} := by
        by_cases hpU : p ∈ U
        · simp only [hpU, true_and]
          exact π.measurable_acceptDec (s + 2) h U p (MeasurableSet.singleton true)
        · simp only [hpU, false_and]
          exact MeasurableSet.empty
      exact Measurable.ite hset measurable_const measurable_const
    have heq : (fun ω : Ω ↦ (matchCard (π.atOutcome ω) hp : ℝ)) =
        fun ω ↦ (matchCard (π.atOutcome ω) h : ℝ) + g ω := by
      ext ω
      have hst := matchCard_extendHistory (π.atOutcome ω) (by omega : 2 ≤ s + 2) h p
      rw [hstep_eq] at hst
      rw [hst, Nat.cast_add]
      congr 1
      dsimp [g]
      rw [Finset.sum_eq_single (unmatchedVerts (π.atOutcome ω) h)]
      · simp only [↓reduceIte, RandOnlinePolicy.atOutcome_acceptDec]
        split_ifs <;> simp
      · intro U _ hne; simp [hne.symm]
      · simp
    rw [heq]
    exact (measurable_matchCard_atOutcome π h).add hmg

/-! ### 2. Bochner expectation and DP upper bound for all randomized policies -/

/-- Expected matching cardinality `\mathbb{E}_{P, \mu} |M_n^\pi|` of a randomized nonanticipating
policy `π : RandOnlinePolicy Ω` with sample probability measure `μ : Measure Ω`. -/
noncomputable def randExpectedMatchingCard {Ω : Type*} [MeasurableSpace Ω]
    (P : GrowthLaw) (μ : MeasureTheory.Measure Ω) (π : RandOnlinePolicy Ω) (n : ℕ) : ℝ :=
  ∫ ω : Ω, (∑ h : TreeHistory n, P.histProb h * (matchCard (π.atOutcome ω) h : ℝ)) ∂μ

theorem randExpectedMatchingCard_def {Ω : Type*} [MeasurableSpace Ω]
    (P : GrowthLaw) (μ : MeasureTheory.Measure Ω) (π : RandOnlinePolicy Ω) (n : ℕ) :
    randExpectedMatchingCard P μ π n =
      ∫ ω : Ω, (∑ h : TreeHistory n, P.histProb h * (matchCard (π.atOutcome ω) h : ℝ)) ∂μ := by
  unfold randExpectedMatchingCard; rfl

theorem randExpectedMatchingCard_eq_integral_expectedMatchingCard
    {Ω : Type*} [MeasurableSpace Ω] (P : GrowthLaw) (μ : MeasureTheory.Measure Ω)
    (π : RandOnlinePolicy Ω) (n : ℕ) :
    randExpectedMatchingCard P μ π n =
      ∫ ω : Ω, expectedMatchingCard P (π.atOutcome ω).toOnlinePolicy n ∂μ := by
  rw [randExpectedMatchingCard_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have heq := expect_matchCard_eq_expectedMatchingCard P (π.atOutcome ω) n
  rw [expect_def] at heq
  exact heq

theorem randExpectedMatchingCard_dirac_det (P : GrowthLaw) (π : DetOnlinePolicy) (n : ℕ) :
    randExpectedMatchingCard P (MeasureTheory.Measure.dirac PUnit.unit) π.toRandPolicy n =
      expectedMatchingCard P π.toOnlinePolicy n := by
  rw [randExpectedMatchingCard_eq_integral_expectedMatchingCard P _ π.toRandPolicy n,
    MeasureTheory.integral_dirac, DetOnlinePolicy.toRandPolicy_atOutcome]

/-- Every randomized nonanticipating policy on any probability space `(Ω, μ)` achieves expected
matching cardinality at most `optInitValue P n`. -/
theorem randExpectedMatchingCard_le_optInitValue {Ω : Type*} [MeasurableSpace Ω]
    (P : GrowthLaw) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (π : RandOnlinePolicy Ω) (n : ℕ) :
    randExpectedMatchingCard P μ π n ≤ optInitValue P n := by
  let f : Ω → ℝ := fun ω ↦ ∑ h : TreeHistory n, P.histProb h * (matchCard (π.atOutcome ω) h : ℝ)
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ (fun h _ ↦
      measurable_const.mul (measurable_matchCard_atOutcome π h))
  have hf_le : ∀ ω, f ω ≤ optInitValue P n := by
    intro ω
    have heq := expect_matchCard_eq_expectedMatchingCard P (π.atOutcome ω) n
    rw [expect_def] at heq
    change f ω = expectedMatchingCard P (π.atOutcome ω).toOnlinePolicy n at heq
    rw [heq]
    exact expectedMatchingCard_le_optInitValue P (π.atOutcome ω).toOnlinePolicy n
  have hf_nonneg : ∀ ω, 0 ≤ f ω := by
    intro ω
    exact Finset.sum_nonneg (fun h _ ↦ mul_nonneg (histProb_nonneg P h) (Nat.cast_nonneg _))
  have hf_bound : ∀ ω, ‖f ω‖ ≤ optInitValue P n := by
    intro ω
    rw [Real.norm_of_nonneg (hf_nonneg ω)]
    exact hf_le ω
  have hf_int : MeasureTheory.Integrable f μ :=
    MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable (optInitValue P n)
      (Filter.Eventually.of_forall hf_bound)
  rw [randExpectedMatchingCard_def]
  calc
    ∫ ω : Ω, f ω ∂μ ≤ ∫ _ : Ω, optInitValue P n ∂μ :=
      MeasureTheory.integral_mono hf_int (MeasureTheory.integrable_const _) hf_le
    _ = optInitValue P n := by simp

/-! ### 3. Unit-cube realization and randomized online oracle supremum `optOn` -/

/-- Canonical uniform `[0, 1]` product coin-flip measure on `Fin (n + 1) → unitInterval`. -/
noncomputable def coinMeasure (n : ℕ) : MeasureTheory.Measure (Fin (n + 1) → unitInterval) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin (n + 1) ↦ (MeasureTheory.volume : MeasureTheory.Measure unitInterval))

theorem coinMeasure_def (n : ℕ) :
    coinMeasure n = MeasureTheory.Measure.pi
      (fun _ : Fin (n + 1) ↦ (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
  unfold coinMeasure; rfl

instance instIsProbabilityMeasureCoinMeasure (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (coinMeasure n) := by
  rw [coinMeasure_def]
  infer_instance

/-- Realize any behavioral `π : OnlinePolicy` as an explicit measure-theoretic randomized policy
using independent uniform `[0, 1]` coin flips at the seed (`0`) and at each arrival step
(`⟨t + 1, _⟩`). -/
noncomputable def OnlinePolicy.toRandPolicy (π : OnlinePolicy) (n : ℕ) :
    RandOnlinePolicy (Fin (n + 1) → unitInterval) where
  seedDec ω := decide ((ω 0 : ℝ) ≤ π.seedProb)
  measurable_seedDec := by
    have hm : Measurable (fun ω : Fin (n + 1) → unitInterval ↦ (ω 0 : ℝ)) :=
      continuous_subtype_val.measurable.comp (measurable_pi_apply 0)
    refine measurable_to_countable' (fun b ↦ ?_)
    cases b
    · simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_false_iff_not]
      exact (measurableSet_le hm measurable_const).compl
    · simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
      exact measurableSet_le hm measurable_const
  acceptDec t h U v ω :=
    if ht : t < n then
      decide ((ω ⟨t + 1, Nat.succ_lt_succ ht⟩ : ℝ) ≤ π.acceptProb t h U v)
    else false
  measurable_acceptDec t h U v := by
    by_cases ht : t < n
    · simp only [ht, ↓reduceDIte]
      have hm : Measurable (fun ω : Fin (n + 1) → unitInterval ↦
          (ω ⟨t + 1, Nat.succ_lt_succ ht⟩ : ℝ)) :=
        continuous_subtype_val.measurable.comp (measurable_pi_apply _)
      refine measurable_to_countable' (fun b ↦ ?_)
      cases b
      · simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_false_iff_not]
        exact (measurableSet_le hm measurable_const).compl
      · simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
        exact measurableSet_le hm measurable_const
    · simp only [ht, ↓reduceDIte]
      exact measurable_const

@[simp]
theorem OnlinePolicy.toRandPolicy_seedDec (π : OnlinePolicy) (n : ℕ)
    (ω : Fin (n + 1) → unitInterval) :
    (π.toRandPolicy n).seedDec ω = decide ((ω 0 : ℝ) ≤ π.seedProb) := by
  unfold OnlinePolicy.toRandPolicy; rfl

@[simp]
theorem OnlinePolicy.toRandPolicy_acceptDec (π : OnlinePolicy) (n t : ℕ) (h : TreeHistory t)
    (U : Finset (Fin t)) (v : Fin t) (ω : Fin (n + 1) → unitInterval) :
    (π.toRandPolicy n).acceptDec t h U v ω =
      if ht : t < n then
        decide ((ω ⟨t + 1, Nat.succ_lt_succ ht⟩ : ℝ) ≤ π.acceptProb t h U v)
      else false := by
  unfold OnlinePolicy.toRandPolicy; rfl

private lemma integral_unitInterval_ite_le {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ y : unitInterval, (if (y : ℝ) ≤ p then a else b) ∂MeasureTheory.volume =
      p * a + (1 - p) * b := by
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  let s : Set unitInterval := Set.Iic pI
  have hs : MeasurableSet s := measurableSet_Iic
  have hfn : (fun y : unitInterval ↦ if (y : ℝ) ≤ p then a else b) =
      s.piecewise (fun _ ↦ a) (fun _ ↦ b) := by
    ext y
    by_cases hy : (y : ℝ) ≤ p
    · have hmem : y ∈ s := hy
      simp [hy, Set.piecewise_eq_of_mem s _ _ hmem]
    · have hnot : y ∉ s := hy
      simp [hy, Set.piecewise_eq_of_notMem s _ _ hnot]
  rw [hfn, MeasureTheory.integral_piecewise hs (MeasureTheory.integrableOn_const)
    (MeasureTheory.integrableOn_const)]
  rw [MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hvol1 : (MeasureTheory.volume : MeasureTheory.Measure unitInterval).real s = p := by
    rw [MeasureTheory.measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal hp0]
  have hvol2 : (MeasureTheory.volume : MeasureTheory.Measure unitInterval).real sᶜ = 1 - p := by
    rw [MeasureTheory.measureReal_compl hs, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ, ENNReal.toReal_one, hvol1]
  rw [hvol1, hvol2]

private lemma policyContValue_toRandPolicy_congr (π : OnlinePolicy) (P : GrowthLaw) (n : ℕ) :
    ∀ {t : ℕ} (h : TreeHistory t) (U : Finset (Fin t))
      {ω₁ ω₂ : Fin (n + 1) → unitInterval},
      (∀ i : Fin (n + 1), t + 1 ≤ (i : ℕ) → ω₁ i = ω₂ i) →
      policyContValue P ((π.toRandPolicy n).atOutcome ω₁).toOnlinePolicy n t h U =
        policyContValue P ((π.toRandPolicy n).atOutcome ω₂).toOnlinePolicy n t h U
  | t, h, U, ω₁, ω₂, hagree => by
    by_cases htn : t < n
    · rw [policyContValue_of_lt P _ htn, policyContValue_of_lt P _ htn]
      refine Finset.sum_congr rfl (fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_)
      have hrej := policyContValue_toRandPolicy_congr π P n (extendHistory h v)
        (rejectUnmatched U) (fun i hi ↦ hagree i (by omega))
      split_ifs with hv
      · have hacc := policyContValue_toRandPolicy_congr π P n (extendHistory h v)
          (acceptUnmatched U v) (fun i hi ↦ hagree i (by omega))
        have hi0 : ω₁ ⟨t + 1, Nat.succ_lt_succ htn⟩ = ω₂ ⟨t + 1, Nat.succ_lt_succ htn⟩ :=
          hagree ⟨t + 1, Nat.succ_lt_succ htn⟩ le_rfl
        have hdec :
            ((π.toRandPolicy n).atOutcome ω₁).toOnlinePolicy.acceptProb t h U v =
              ((π.toRandPolicy n).atOutcome ω₂).toOnlinePolicy.acceptProb t h U v := by
          simp [htn, hi0]
        rw [hacc, hrej, hdec]
      · exact hrej
    · rw [policyContValue_of_le P _ (le_of_not_gt htn),
        policyContValue_of_le P _ (le_of_not_gt htn)]
termination_by t _ _ _ _ _ => n - t

private lemma measurable_policyContValue_toRandPolicy (π : OnlinePolicy) (P : GrowthLaw) (n : ℕ)
    (t : ℕ) (h : TreeHistory t) (U : Finset (Fin t)) :
    Measurable (fun ω : Fin (n + 1) → unitInterval ↦
      policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n t h U) := by
  by_cases htn : t < n
  · have heq : (fun ω : Fin (n + 1) → unitInterval ↦
        policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n t h U) =
      fun ω ↦ ∑ v : Fin t, P.parentProb t h v *
        (if v ∈ U then
          (if (ω ⟨t + 1, Nat.succ_lt_succ htn⟩ : ℝ) ≤ π.acceptProb t h U v then (1 : ℝ)
            else 0) * (1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
              (t + 1) (extendHistory h v) (acceptUnmatched U v)) +
          (1 - if (ω ⟨t + 1, Nat.succ_lt_succ htn⟩ : ℝ) ≤ π.acceptProb t h U v then (1 : ℝ)
            else 0) * policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
              (t + 1) (extendHistory h v) (rejectUnmatched U)
        else
          policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
            (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
      ext ω
      rw [policyContValue_of_lt P _ htn]
      refine Finset.sum_congr rfl (fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_)
      by_cases hv : v ∈ U
      · simp only [hv, ↓reduceIte, DetOnlinePolicy.toOnlinePolicy_acceptProb,
          RandOnlinePolicy.atOutcome_acceptDec, OnlinePolicy.toRandPolicy_acceptDec, htn,
          ↓reduceDIte]
        by_cases hdec : (ω ⟨t + 1, Nat.succ_lt_succ htn⟩ : ℝ) ≤ π.acceptProb t h U v <;>
          simp [hdec]
      · simp [hv]
    rw [heq]
    refine Finset.measurable_sum Finset.univ (fun v _ ↦ measurable_const.mul ?_)
    have hm_rej := measurable_policyContValue_toRandPolicy π P n (t + 1)
      (extendHistory h v) (rejectUnmatched U)
    by_cases hv : v ∈ U
    · simp only [hv, ↓reduceIte]
      have hm_acc := measurable_policyContValue_toRandPolicy π P n (t + 1)
        (extendHistory h v) (acceptUnmatched U v)
      have hcoord : Measurable (fun ω : Fin (n + 1) → unitInterval ↦
          (ω ⟨t + 1, Nat.succ_lt_succ htn⟩ : ℝ)) :=
        continuous_subtype_val.measurable.comp (measurable_pi_apply _)
      have hInd : Measurable (fun ω : Fin (n + 1) → unitInterval ↦
          if (ω ⟨t + 1, Nat.succ_lt_succ htn⟩ : ℝ) ≤ π.acceptProb t h U v then (1 : ℝ)
          else 0) :=
        Measurable.ite (measurableSet_le hcoord measurable_const) measurable_const measurable_const
      exact (hInd.mul (measurable_const.add hm_acc)).add
        ((measurable_const.sub hInd).mul hm_rej)
    · simp only [hv, ↓reduceIte]
      exact hm_rej
  · have heq : (fun ω : Fin (n + 1) → unitInterval ↦
        policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n t h U) =
        fun _ ↦ 0 := by
      ext ω; exact policyContValue_of_le P _ (le_of_not_gt htn) _ _
    rw [heq]
    exact measurable_const
termination_by n - t

private lemma integrable_policyContValue_toRandPolicy (π : OnlinePolicy) (P : GrowthLaw) (n : ℕ)
    {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) (U : Finset (Fin t)) :
    MeasureTheory.Integrable (fun ω : Fin (n + 1) → unitInterval ↦
        policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n t h U)
      (coinMeasure n) := by
  refine MeasureTheory.Integrable.of_bound
    (measurable_policyContValue_toRandPolicy π P n t h U).aestronglyMeasurable
    ((n - t : ℕ) : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlo := policyContValue_nonneg P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n ht2 h U
  have hhi := le_trans
    (policyContValue_le_optContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n ht2 h U)
    (optContValue_le_sub P n ht2 h U)
  rw [Real.norm_of_nonneg hlo]
  exact hhi

private lemma integral_policyContValue_toRandPolicy (π : OnlinePolicy) (P : GrowthLaw) (n : ℕ)
    {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) (U : Finset (Fin t)) :
    ∫ ω : Fin (n + 1) → unitInterval,
      policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n t h U
      ∂coinMeasure n =
    policyContValue P π n t h U := by
  by_cases htn : t < n
  · let i₀ : Fin (n + 1) := ⟨t + 1, Nat.succ_lt_succ htn⟩
    let f : (Fin (n + 1) → unitInterval) → ℝ := fun ω ↦
      policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n t h U
    have hf_int := integrable_policyContValue_toRandPolicy π P n ht2 h U
    have hf_upd := TauCeti.integral_integral_update_pi
      (fun _ : Fin (n + 1) ↦ (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
      i₀ (by simpa only [coinMeasure_def] using hf_int)
    change ∫ ω, f ω ∂coinMeasure n = _
    rw [coinMeasure_def, ← hf_upd]
    have hinner : ∀ ω : Fin (n + 1) → unitInterval,
        (∫ y : unitInterval, f (Function.update ω i₀ y) ∂MeasureTheory.volume) =
        ∑ v : Fin t, P.parentProb t h v *
          (if v ∈ U then
            π.acceptProb t h U v *
              (1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                (t + 1) (extendHistory h v) (acceptUnmatched U v)) +
            (1 - π.acceptProb t h U v) *
              policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                (t + 1) (extendHistory h v) (rejectUnmatched U)
          else
            policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
              (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
      intro ω
      have hstep : ∀ y : unitInterval,
          f (Function.update ω i₀ y) =
            ∑ v : Fin t, P.parentProb t h v *
              (if v ∈ U then
                if (y : ℝ) ≤ π.acceptProb t h U v then
                  1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                    (t + 1) (extendHistory h v) (acceptUnmatched U v)
                else
                  policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                    (t + 1) (extendHistory h v) (rejectUnmatched U)
              else
                policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                  (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
        intro y
        dsimp [f]
        rw [policyContValue_of_lt P _ htn]
        refine Finset.sum_congr rfl (fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_)
        have hrej_eq :
            policyContValue P
              ((π.toRandPolicy n).atOutcome (Function.update ω i₀ y)).toOnlinePolicy
              n (t + 1) (extendHistory h v) (rejectUnmatched U) =
            policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
              n (t + 1) (extendHistory h v) (rejectUnmatched U) :=
          policyContValue_toRandPolicy_congr π P n _ _
            (fun j hj ↦
              Function.update_of_ne (show j ≠ i₀ from fun hEq ↦ by subst hEq; simp [i₀] at hj)
                y ω)
        by_cases hv : v ∈ U
        · simp only [hv, ↓reduceIte]
          have hacc_eq :
              policyContValue P
                ((π.toRandPolicy n).atOutcome (Function.update ω i₀ y)).toOnlinePolicy
                n (t + 1) (extendHistory h v) (acceptUnmatched U v) =
              policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
                n (t + 1) (extendHistory h v) (acceptUnmatched U v) :=
            policyContValue_toRandPolicy_congr π P n _ _
              (fun j hj ↦
                Function.update_of_ne (show j ≠ i₀ from fun hEq ↦ by subst hEq; simp [i₀] at hj)
                  y ω)
          have hdec :
              ((π.toRandPolicy n).atOutcome (Function.update ω i₀ y)).toOnlinePolicy.acceptProb
                t h U v = if (y : ℝ) ≤ π.acceptProb t h U v then 1 else 0 := by
            simp [htn, i₀]
          rw [hacc_eq, hrej_eq, hdec]
          split_ifs <;> ring
        · simp only [hv, ↓reduceIte, hrej_eq]
      simp_rw [hstep]
      have hint_v : ∀ v ∈ (Finset.univ : Finset (Fin t)),
          MeasureTheory.Integrable (fun y : unitInterval ↦
            P.parentProb t h v *
              (if v ∈ U then
                if (y : ℝ) ≤ π.acceptProb t h U v then
                  1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                    (t + 1) (extendHistory h v) (acceptUnmatched U v)
                else
                  policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                    (t + 1) (extendHistory h v) (rejectUnmatched U)
              else
                policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                  (t + 1) (extendHistory h v) (rejectUnmatched U))) MeasureTheory.volume := by
        intro v _
        by_cases hv : v ∈ U
        · simp only [hv, ↓reduceIte]
          refine MeasureTheory.Integrable.const_mul ?_ _
          let s : Set unitInterval := {y : unitInterval | (y : ℝ) ≤ π.acceptProb t h U v}
          have hs : MeasurableSet s :=
            measurableSet_le continuous_subtype_val.measurable measurable_const
          let a : ℝ := 1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
            (t + 1) (extendHistory h v) (acceptUnmatched U v)
          let b : ℝ := policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
            (t + 1) (extendHistory h v) (rejectUnmatched U)
          have hm : Measurable (fun y : unitInterval ↦ if y ∈ s then a else b) :=
            Measurable.ite hs measurable_const measurable_const
          exact MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable
            (max |a| |b|)
            (Filter.Eventually.of_forall fun y ↦ by
              split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
        · simp only [hv, ↓reduceIte]
          exact MeasureTheory.integrable_const _
      rw [MeasureTheory.integral_finsetSum Finset.univ hint_v]
      refine Finset.sum_congr rfl (fun v _ ↦ ?_)
      rw [MeasureTheory.integral_const_mul]
      congr 1
      by_cases hv : v ∈ U
      · simp only [hv, ↓reduceIte]
        exact integral_unitInterval_ite_le (π.acceptProb_nonneg t h U v)
          (π.acceptProb_le_one t h U v)
      · simp only [hv, ↓reduceIte, MeasureTheory.integral_const,
          MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)]
    have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
    have hint_outer : ∀ v ∈ (Finset.univ : Finset (Fin t)),
        MeasureTheory.Integrable (fun ω : Fin (n + 1) → unitInterval ↦
          P.parentProb t h v *
            (if v ∈ U then
              π.acceptProb t h U v *
                (1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                  (t + 1) (extendHistory h v) (acceptUnmatched U v)) +
              (1 - π.acceptProb t h U v) *
                policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                  (t + 1) (extendHistory h v) (rejectUnmatched U)
            else
              policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
                (t + 1) (extendHistory h v) (rejectUnmatched U))) (coinMeasure n) := by
      intro v _
      have hrej_int := integrable_policyContValue_toRandPolicy π P n ht2'
        (extendHistory h v) (rejectUnmatched U)
      by_cases hv : v ∈ U
      · simp only [hv, ↓reduceIte]
        have hacc_int := integrable_policyContValue_toRandPolicy π P n ht2'
          (extendHistory h v) (acceptUnmatched U v)
        exact (((MeasureTheory.integrable_const _).add hacc_int).const_mul _).add
          (hrej_int.const_mul _) |>.const_mul _
      · simp only [hv, ↓reduceIte]
        exact hrej_int.const_mul _
    rw [← coinMeasure_def, MeasureTheory.integral_finsetSum Finset.univ hint_outer,
      policyContValue_of_lt P π htn]
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have ih_rej := integral_policyContValue_toRandPolicy π P n ht2'
      (extendHistory h v) (rejectUnmatched U)
    by_cases hv : v ∈ U
    · simp only [hv, ↓reduceIte]
      have hacc_int := integrable_policyContValue_toRandPolicy π P n ht2'
        (extendHistory h v) (acceptUnmatched U v)
      have hrej_int := integrable_policyContValue_toRandPolicy π P n ht2'
        (extendHistory h v) (rejectUnmatched U)
      have ih_acc := integral_policyContValue_toRandPolicy π P n ht2'
        (extendHistory h v) (acceptUnmatched U v)
      rw [MeasureTheory.integral_add]
      · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add (by exact MeasureTheory.integrable_const _)
            (by exact hacc_int),
          MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
          ENNReal.toReal_one, one_smul, ih_acc, ih_rej]
      · exact ((MeasureTheory.integrable_const _).add hacc_int).const_mul _
      · exact hrej_int.const_mul _
    · simp only [hv, ↓reduceIte]
      exact ih_rej
  · have heq : (fun ω : Fin (n + 1) → unitInterval ↦
        policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n t h U) =
        fun _ ↦ 0 := by
      ext ω; exact policyContValue_of_le P _ (le_of_not_gt htn) _ _
    rw [heq, MeasureTheory.integral_zero, policyContValue_of_le P π (le_of_not_gt htn)]
termination_by n - t

/-- Any behavioral `π : OnlinePolicy` is realized by `π.toRandPolicy n` under `coinMeasure n`
with identical expected matching cardinality. -/
theorem randExpectedMatchingCard_toRandPolicy (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ) :
    randExpectedMatchingCard P (coinMeasure n) (π.toRandPolicy n) n =
      expectedMatchingCard P π n := by
  rw [randExpectedMatchingCard_eq_integral_expectedMatchingCard P (coinMeasure n)
    (π.toRandPolicy n) n]
  by_cases hn : 2 ≤ n
  · let f : (Fin (n + 1) → unitInterval) → ℝ := fun ω ↦
      expectedMatchingCard P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy n
    have hcongr_empty : ∀ (ω : Fin (n + 1) → unitInterval) (y : unitInterval),
        policyContValue P ((π.toRandPolicy n).atOutcome (Function.update ω 0 y)).toOnlinePolicy
          n 2 initHistory ∅ =
        policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
          n 2 initHistory ∅ := by
      intro ω y
      refine policyContValue_toRandPolicy_congr π P n initHistory ∅ (fun j hj ↦ ?_)
      have hne : j ≠ (0 : Fin (n + 1)) := by
        intro hEq
        subst hEq
        simp at hj
      exact Function.update_of_ne hne y ω
    have hcongr_univ : ∀ (ω : Fin (n + 1) → unitInterval) (y : unitInterval),
        policyContValue P ((π.toRandPolicy n).atOutcome (Function.update ω 0 y)).toOnlinePolicy
          n 2 initHistory Finset.univ =
        policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
          n 2 initHistory Finset.univ := by
      intro ω y
      refine policyContValue_toRandPolicy_congr π P n initHistory Finset.univ (fun j hj ↦ ?_)
      have hne : j ≠ (0 : Fin (n + 1)) := by
        intro hEq
        subst hEq
        simp at hj
      exact Function.update_of_ne hne y ω
    have hf_meas : Measurable f := by
      have heq : f = fun ω ↦
          (if (ω 0 : ℝ) ≤ π.seedProb then (1 : ℝ) else 0) *
            (1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
              n 2 initHistory ∅) +
          (1 - if (ω 0 : ℝ) ≤ π.seedProb then (1 : ℝ) else 0) *
            policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
              n 2 initHistory Finset.univ := by
        ext ω
        dsimp [f]
        rw [expectedMatchingCard_def _ _ hn]
        simp only [DetOnlinePolicy.toOnlinePolicy_seedProb,
          RandOnlinePolicy.atOutcome_seedDec, OnlinePolicy.toRandPolicy_seedDec]
        by_cases hdec : (ω 0 : ℝ) ≤ π.seedProb <;> simp [hdec]
      rw [heq]
      have hm0 : Measurable (fun ω : Fin (n + 1) → unitInterval ↦ (ω 0 : ℝ)) :=
        continuous_subtype_val.measurable.comp (measurable_pi_apply 0)
      have hInd : Measurable (fun ω : Fin (n + 1) → unitInterval ↦
          if (ω 0 : ℝ) ≤ π.seedProb then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_le hm0 measurable_const) measurable_const measurable_const
      have hm_e := measurable_policyContValue_toRandPolicy π P n 2 initHistory ∅
      have hm_u := measurable_policyContValue_toRandPolicy π P n 2 initHistory Finset.univ
      exact (hInd.mul (measurable_const.add hm_e)).add ((measurable_const.sub hInd).mul hm_u)
    have hf_int : MeasureTheory.Integrable f (coinMeasure n) := by
      refine MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable
        (optInitValue P n) (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hlo : 0 ≤ f ω := by
        dsimp [f]
        rw [expectedMatchingCard_def _ _ hn]
        have h1 := policyContValue_nonneg P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
          n le_rfl initHistory ∅
        have h2 := policyContValue_nonneg P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
          n le_rfl initHistory Finset.univ
        exact add_nonneg
          (mul_nonneg (((π.toRandPolicy n).atOutcome ω).toOnlinePolicy.seedProb_nonneg)
            (by linarith))
          (mul_nonneg (sub_nonneg.mpr
            (((π.toRandPolicy n).atOutcome ω).toOnlinePolicy.seedProb_le_one)) h2)
      rw [Real.norm_of_nonneg hlo]
      exact expectedMatchingCard_le_optInitValue P _ n
    have hf_upd := TauCeti.integral_integral_update_pi
      (fun _ : Fin (n + 1) ↦ (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
      0 (by simpa only [coinMeasure_def] using hf_int)
    change ∫ ω, f ω ∂coinMeasure n = _
    rw [coinMeasure_def, ← hf_upd]
    have hinner : ∀ ω : Fin (n + 1) → unitInterval,
        (∫ y : unitInterval, f (Function.update ω 0 y) ∂MeasureTheory.volume) =
        π.seedProb *
            (1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
              n 2 initHistory ∅) +
          (1 - π.seedProb) *
            policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
              n 2 initHistory Finset.univ := by
      intro ω
      have hstep : ∀ y : unitInterval,
          f (Function.update ω 0 y) =
            if (y : ℝ) ≤ π.seedProb then
              1 + policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
                n 2 initHistory ∅
            else
              policyContValue P ((π.toRandPolicy n).atOutcome ω).toOnlinePolicy
                n 2 initHistory Finset.univ := by
        intro y
        dsimp [f]
        rw [expectedMatchingCard_def _ _ hn, hcongr_empty ω y, hcongr_univ ω y]
        have hseed :
            ((π.toRandPolicy n).atOutcome (Function.update ω 0 y)).toOnlinePolicy.seedProb =
            if (y : ℝ) ≤ π.seedProb then 1 else 0 := by
          simp
        rw [hseed]
        split_ifs <;> ring
      simp_rw [hstep]
      exact integral_unitInterval_ite_le π.seedProb_nonneg π.seedProb_le_one
    simp_rw [hinner]
    have hint_e := integrable_policyContValue_toRandPolicy π P n le_rfl initHistory ∅
    have hint_u := integrable_policyContValue_toRandPolicy π P n le_rfl initHistory Finset.univ
    have ih_e := integral_policyContValue_toRandPolicy π P n le_rfl initHistory ∅
    have ih_u := integral_policyContValue_toRandPolicy π P n le_rfl initHistory Finset.univ
    rw [← coinMeasure_def]
    rw [MeasureTheory.integral_add]
    · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (by exact MeasureTheory.integrable_const _) (by exact hint_e),
        MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
        ENNReal.toReal_one, one_smul, ih_e, ih_u, expectedMatchingCard_def P π hn]
    · exact ((MeasureTheory.integrable_const _).add hint_e).const_mul _
    · exact hint_u.const_mul _
  · have hnlt : n < 2 := lt_of_not_ge hn
    simp [expectedMatchingCard_of_lt _ _ hnlt]

/-- Online oracle benchmark `\mathrm{OPT}_{\mathrm{on}}(P)` at horizon `n`: the supremum of
`\mathbb{E}_{P, \mu} |M_n^\pi|` over all nonanticipating randomized online policies
`(Ω, μ, π)`. -/
noncomputable def optOn (P : GrowthLaw) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
    (_ : MeasureTheory.IsProbabilityMeasure μ) (π : RandOnlinePolicy Ω),
    r = randExpectedMatchingCard P μ π n}

theorem optOn_def (P : GrowthLaw) (n : ℕ) :
    optOn P n =
      sSup {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (π : RandOnlinePolicy Ω),
        r = randExpectedMatchingCard P μ π n} := by
  unfold optOn; rfl

/-- The randomized online oracle supremum `optOn P n` coincides with the dynamic-programming
optimum `optInitValue P n` for all horizons `n ≥ 2`. -/
theorem optOn_eq_optInitValue {n : ℕ} (_hn : 2 ≤ n) (P : GrowthLaw) :
    optOn P n = optInitValue P n := by
  rw [optOn_def]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨Fin (n + 1) → unitInterval, inferInstance, coinMeasure n, inferInstance,
      (oraclePolicy P n).toRandPolicy n, ?_⟩
    rw [randExpectedMatchingCard_toRandPolicy, expectedMatchingCard_oraclePolicy]
  · rintro _ ⟨Ω, _, μ, _, π, rfl⟩
    exact randExpectedMatchingCard_le_optInitValue P μ π n

@[simp]
theorem optOn_eq_optInitValue' (P : GrowthLaw) (n : ℕ) :
    optOn P n = optInitValue P n := by
  rw [optOn_def]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨Fin (n + 1) → unitInterval, inferInstance, coinMeasure n, inferInstance,
      (oraclePolicy P n).toRandPolicy n, ?_⟩
    rw [randExpectedMatchingCard_toRandPolicy, expectedMatchingCard_oraclePolicy]
  · rintro _ ⟨Ω, _, μ, _, π, rfl⟩
    exact randExpectedMatchingCard_le_optInitValue P μ π n

/-- Every behavioral policy achieves expected matching cardinality at most `optOn P n`. -/
theorem expectedMatchingCard_le_optOn (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ) :
    expectedMatchingCard P π n ≤ optOn P n := by
  rw [optOn_eq_optInitValue']; exact expectedMatchingCard_le_optInitValue P π n

/-- Every randomized policy on any probability space `(Ω, μ)` achieves expected matching
cardinality at most `optOn P n`. -/
theorem randExpectedMatchingCard_le_optOn {Ω : Type*} [MeasurableSpace Ω]
    (P : GrowthLaw) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (π : RandOnlinePolicy Ω) (n : ℕ) :
    randExpectedMatchingCard P μ π n ≤ optOn P n := by
  rw [optOn_eq_optInitValue']; exact randExpectedMatchingCard_le_optInitValue P μ π n

end Papers.arxiv_2609_40077

end
