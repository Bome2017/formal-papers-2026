module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Khan, Arthur Paul Pedersen, Maxwell
   B. Stinchcombe, "Almost-Uniform Bayesian Convergence to the Truth Is Not Characterized by
   Countable Additivity on Conditional Hitting Times", arXiv:2609.20683,
   https://arxiv.org/abs/2609.20683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Disjointed
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2609_20683.Basic

import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Convergence Modes, Approximation, and Conditional Hitting Times

Formalizes almost-uniform and almost-sure convergence of posteriors to the truth on Cantor space,
the clopen approximation property, and countable additivity on conditional hitting times (CHT)
together with their basic equivalences and elementary implications under standard Lean axioms.

## Main declarations

- `TendstoAlmostUniformly`, `tendstoAlmostUniformly_iff_tendstoUniformlyOn`,
  `convergenceSet`, `measurableSet_convergenceSet`, `ConvergesAlmostSurelyFor`,
  `convergesAlmostSurelyFor_iff_exists_null`, `ConvergesAlmostUniformlyFor`,
  `ConvergesAlmostSurely`, `ConvergesAlmostUniformly`,
  `convergesAlmostSurelyFor_of_convergesAlmostUniformlyFor`,
  `convergesAlmostSurely_of_convergesAlmostUniformly`: modes of convergence to the truth.
- `HasApproximation`, `hitEvent`, `firstHitTime`, `firstHitEvent`,
  `firstHitEvent_eq_firstHitTime_eq`, `partialHitUnion`, `totalHitUnion`, `HasCHT`,
  `hasCHT_iff_tendsto_partialHitUnion`, `hasCHT_iff_tsum`: approximation and CHT criteria.

## Source correspondence

Corresponds to Subsections 2.3–2.4 of `arXiv:2609.20683` (`main.tex`):
- : `TendstoAlmostUniformly`.
- : `ConvergesAlmostSurelyFor`, `ConvergesAlmostUniformlyFor`,
  `ConvergesAlmostSurely`, `ConvergesAlmostUniformly`.
- : `HasApproximation`.
- , , , ,
  : `hitEvent`, `firstHitTime`, `firstHitEvent`, `partialHitUnion`,
  `totalHitUnion`, `HasCHT`, `hasCHT_iff_tendsto_partialHitUnion`, `hasCHT_iff_tsum`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory (BoundedCharge)
open scoped ENNReal Function symmDiff

namespace Papers.arxiv_2609_20683

/-! ### 1. Modes of convergence to the truth -/

section Convergence

/-- Almost-uniform convergence of a sequence of real-valued functions `(f_n)` to `g` with respect
to a finitely additive probability charge `P`. -/
def TendstoAlmostUniformly (P : BoundedCharge (ℕ → Bool))
    (f : ℕ → (ℕ → Bool) → ℝ) (g : (ℕ → Bool) → ℝ) : Prop :=
  ∀ ε > 0, ∃ E : Set (ℕ → Bool), MeasurableSet E ∧ P E < ε ∧
    ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ω, ω ∉ E → |f n ω - g ω| < r

/-- Unfolding lemma for `TendstoAlmostUniformly`. -/
theorem tendstoAlmostUniformly_iff {P : BoundedCharge (ℕ → Bool)}
    {f : ℕ → (ℕ → Bool) → ℝ} {g : (ℕ → Bool) → ℝ} :
    TendstoAlmostUniformly P f g ↔
      ∀ ε > 0, ∃ E : Set (ℕ → Bool), MeasurableSet E ∧ P E < ε ∧
        ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ω, ω ∉ E → |f n ω - g ω| < r := Iff.rfl

/-- Equivalence between `TendstoAlmostUniformly` and uniform convergence `TendstoUniformlyOn` off
a measurable set of arbitrarily small `P`-probability. -/
theorem tendstoAlmostUniformly_iff_tendstoUniformlyOn {P : BoundedCharge (ℕ → Bool)}
    {f : ℕ → (ℕ → Bool) → ℝ} {g : (ℕ → Bool) → ℝ} :
    TendstoAlmostUniformly P f g ↔
      ∀ ε > 0, ∃ E : Set (ℕ → Bool), MeasurableSet E ∧ P E < ε ∧
        TendstoUniformlyOn f g atTop Eᶜ := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun E ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  refine forall₂_congr fun r _ ↦ ?_
  simp only [Filter.eventually_atTop, Real.dist_eq, abs_sub_comm, mem_compl_iff]

/-- The set of paths on which the posteriors `P_n(A)(ω)` converge to `1_A(ω)`. -/
def convergenceSet (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool |
    Tendsto (fun n ↦ posterior P A n ω) atTop (𝓝 (A.indicator (1 : (ℕ → Bool) → ℝ) ω))}

/-- Membership in `convergenceSet`. -/
@[simp]
theorem mem_convergenceSet_iff {P : BoundedCharge (ℕ → Bool)} {A : Set (ℕ → Bool)}
    {ω : ℕ → Bool} :
    ω ∈ convergenceSet P A ↔
      Tendsto (fun n ↦ posterior P A n ω) atTop (𝓝 (A.indicator (1 : (ℕ → Bool) → ℝ) ω)) :=
  Iff.rfl

/-- For every Borel set `A`, the posterior convergence set `convergenceSet P A` is Borel
measurable. -/
theorem measurableSet_convergenceSet (P : BoundedCharge (ℕ → Bool)) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet A) : MeasurableSet (convergenceSet P A) := by
  have hEq : convergenceSet P A =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
        {ω : ℕ → Bool | |posterior P A n ω - A.indicator (1 : (ℕ → Bool) → ℝ) ω| <
          ((m : ℝ) + 1)⁻¹} := by
    ext ω
    simp only [mem_convergenceSet_iff, Metric.tendsto_atTop, Real.dist_eq, mem_iInter, mem_iUnion,
      mem_ofPred_eq]
    constructor
    · intro h m
      have hm : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
      exact h _ hm
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa [one_div] using hm)⟩
  rw [hEq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hmeas : Measurable fun ω : ℕ → Bool ↦
      |posterior P A n ω - A.indicator (1 : (ℕ → Bool) → ℝ) ω| :=
    continuous_abs.measurable.comp
      ((measurable_posterior P A n).sub (measurable_const.indicator hA))
  exact hmeas measurableSet_Iio

/-- Almost-sure convergence of the posteriors of `P` to the truth for a given Borel event `A`. -/
def ConvergesAlmostSurelyFor (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) : Prop :=
  P (convergenceSet P A) = 1

/-- Unfolding lemma for `ConvergesAlmostSurelyFor`. -/
theorem convergesAlmostSurelyFor_iff {P : BoundedCharge (ℕ → Bool)} {A : Set (ℕ → Bool)} :
    ConvergesAlmostSurelyFor P A ↔ P (convergenceSet P A) = 1 := Iff.rfl

/-- For a probability charge `P` and Borel event `A`, `ConvergesAlmostSurelyFor P A` holds if and
only if there is a Borel `P`-null set off which the posteriors converge to `1_A`. -/
theorem convergesAlmostSurelyFor_iff_exists_null {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    ConvergesAlmostSurelyFor P A ↔
      ∃ N : Set (ℕ → Bool), MeasurableSet N ∧ P N = 0 ∧
        ∀ ω, ω ∉ N → Tendsto (fun n ↦ posterior P A n ω) atTop
          (𝓝 (A.indicator (1 : (ℕ → Bool) → ℝ) ω)) := by
  have hS := measurableSet_convergenceSet P hA
  constructor
  · intro h
    refine ⟨(convergenceSet P A)ᶜ, hS.compl, ?_, fun ω hω ↦ by simpa using hω⟩
    rw [apply_compl_of_isProbabilityCharge hP hS, h, sub_self]
  · rintro ⟨N, hN, hPN, hconv⟩
    have hsub : Nᶜ ⊆ convergenceSet P A := fun ω hω ↦ hconv ω hω
    have hge : 1 ≤ P (convergenceSet P A) := by
      calc (1 : ℝ) = P Nᶜ := by rw [apply_compl_of_isProbabilityCharge hP hN, hPN, sub_zero]
        _ ≤ P (convergenceSet P A) := mono_of_isProbabilityCharge hP hN.compl hS hsub
    have hle : P (convergenceSet P A) ≤ 1 := (apply_mem_Icc_of_isProbabilityCharge hP _).2
    exact le_antisymm hle hge

/-- Almost-uniform convergence of the posteriors of `P` to the truth for a given Borel event `A`. -/
def ConvergesAlmostUniformlyFor (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) : Prop :=
  TendstoAlmostUniformly P (posterior P A) (A.indicator (1 : (ℕ → Bool) → ℝ))

/-- Unfolding lemma for `ConvergesAlmostUniformlyFor`. -/
theorem convergesAlmostUniformlyFor_iff {P : BoundedCharge (ℕ → Bool)} {A : Set (ℕ → Bool)} :
    ConvergesAlmostUniformlyFor P A ↔
      TendstoAlmostUniformly P (posterior P A) (A.indicator (1 : (ℕ → Bool) → ℝ)) := Iff.rfl

/-- Almost-sure convergence of the posteriors of `P` to the truth for every Borel event. -/
def ConvergesAlmostSurely (P : BoundedCharge (ℕ → Bool)) : Prop :=
  ∀ A : Set (ℕ → Bool), MeasurableSet A → ConvergesAlmostSurelyFor P A

/-- Almost-uniform convergence of the posteriors of `P` to the truth for every Borel event. -/
def ConvergesAlmostUniformly (P : BoundedCharge (ℕ → Bool)) : Prop :=
  ∀ A : Set (ℕ → Bool), MeasurableSet A → ConvergesAlmostUniformlyFor P A

/-- Almost-uniform convergence implies almost-sure convergence under finite additivity alone. -/
theorem convergesAlmostSurelyFor_of_convergesAlmostUniformlyFor {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) {A : Set (ℕ → Bool)} (hA : MeasurableSet A)
    (hau : ConvergesAlmostUniformlyFor P A) : ConvergesAlmostSurelyFor P A := by
  have hS := measurableSet_convergenceSet P hA
  refine le_antisymm (apply_mem_Icc_of_isProbabilityCharge hP _).2 ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨E, hE, hPE, hunif⟩ := hau ε hε
  have hsub : Eᶜ ⊆ convergenceSet P A := by
    intro ω hω
    rw [mem_convergenceSet_iff, Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := hunif r hr
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn ω hω⟩
  have hle : P Eᶜ ≤ P (convergenceSet P A) := mono_of_isProbabilityCharge hP hE.compl hS hsub
  rw [apply_compl_of_isProbabilityCharge hP hE] at hle
  linarith

/-- Almost-uniform convergence to the truth for all Borel events implies almost-sure convergence
for all Borel events. -/
theorem convergesAlmostSurely_of_convergesAlmostUniformly {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) (hau : ConvergesAlmostUniformly P) :
    ConvergesAlmostSurely P :=
  fun A hA ↦ convergesAlmostSurelyFor_of_convergesAlmostUniformlyFor hP hA (hau A hA)

end Convergence

/-! ### 2. Approximation property and conditional hitting times (CHT) -/

section Criteria

/-- The approximation property: every Borel event can be approximated arbitrarily closely in
`P`-symmetric difference by a clopen event. -/
def HasApproximation (P : BoundedCharge (ℕ → Bool)) : Prop :=
  ∀ A : Set (ℕ → Bool), MeasurableSet A → ∀ ε > 0, ∃ C : Set (ℕ → Bool),
    IsClopen C ∧ P (A ∆ C) < ε

/-- Unfolding lemma for `HasApproximation`. -/
theorem hasApproximation_iff {P : BoundedCharge (ℕ → Bool)} :
    HasApproximation P ↔
      ∀ A : Set (ℕ → Bool), MeasurableSet A → ∀ ε > 0, ∃ C : Set (ℕ → Bool),
        IsClopen C ∧ P (A ∆ C) < ε := Iff.rfl

/-- The time-`n` threshold-crossing event `C_n(A, δ) = {ω | P_n(A)(ω) > δ}`. -/
def hitEvent (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) (n : ℕ) :
    Set (ℕ → Bool) :=
  {ω : ℕ → Bool | δ < posterior P A n ω}

/-- Membership in `hitEvent`. -/
@[simp]
theorem mem_hitEvent_iff {P : BoundedCharge (ℕ → Bool)} {A : Set (ℕ → Bool)} {δ : ℝ} {n : ℕ}
    {ω : ℕ → Bool} : ω ∈ hitEvent P A δ n ↔ δ < posterior P A n ω := Iff.rfl

/-- Each `hitEvent P A δ n` belongs to `cylinderMeasurableSpace Bool n`. -/
theorem measurableSet_hitEvent_cylinderMeasurableSpace (P : BoundedCharge (ℕ → Bool))
    (A : Set (ℕ → Bool)) (δ : ℝ) (n : ℕ) :
    MeasurableSet[cylinderMeasurableSpace Bool n] (hitEvent P A δ n) :=
  (measurable_posterior_cylinderMeasurableSpace P A n) measurableSet_Ioi

/-- Each `hitEvent P A δ n` is clopen. -/
theorem isClopen_hitEvent (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) (n : ℕ) :
    IsClopen (hitEvent P A δ n) :=
  isClopen_of_measurableSet_cylinderMeasurableSpace
    (measurableSet_hitEvent_cylinderMeasurableSpace P A δ n)

/-- Each `hitEvent P A δ n` is Borel measurable. -/
theorem measurableSet_hitEvent (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ)
    (n : ℕ) : MeasurableSet (hitEvent P A δ n) :=
  (isClopen_hitEvent P A δ n).isOpen.measurableSet

/-- The first-hitting time `τ_{A, δ}(ω) = inf {n ≥ 1 | ω ∈ C_n(A, δ)}` in `ℕ∞`. -/
noncomputable def firstHitTime (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ)
    (ω : ℕ → Bool) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n) (_ : ω ∈ hitEvent P A δ n), (n : ℕ∞)

/-- The `k`-th disjoint first-hitting event (corresponding to positive observation time `k + 1`):
`D_{k+1}(A, δ) = C_{k+1}(A, δ) \ ⋃_{j < k} C_{j+1}(A, δ)`. -/
def firstHitEvent (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) (k : ℕ) :
    Set (ℕ → Bool) :=
  disjointed (fun j : ℕ ↦ hitEvent P A δ (j + 1)) k

/-- Membership characterization for `firstHitEvent`. -/
theorem mem_firstHitEvent_iff {P : BoundedCharge (ℕ → Bool)} {A : Set (ℕ → Bool)} {δ : ℝ}
    {k : ℕ} {ω : ℕ → Bool} :
    ω ∈ firstHitEvent P A δ k ↔
      ω ∈ hitEvent P A δ (k + 1) ∧ ∀ j < k, ω ∉ hitEvent P A δ (j + 1) := by
  simp only [firstHitEvent, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff]

/-- `firstHitEvent P A δ k` coincides with `{ω | firstHitTime P A δ ω = k + 1}`. -/
theorem firstHitEvent_eq_firstHitTime_eq (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool))
    (δ : ℝ) (k : ℕ) :
    firstHitEvent P A δ k = {ω : ℕ → Bool | firstHitTime P A δ ω = ((k + 1 : ℕ) : ℕ∞)} := by
  ext ω
  simp only [mem_firstHitEvent_iff, mem_ofPred_eq, firstHitTime]
  constructor
  · rintro ⟨hk, hlt⟩
    refine le_antisymm ?_ ?_
    · exact iInf₂_le_of_le (k + 1) (Nat.succ_pos k) (iInf_le _ hk)
    · refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hmem ↦ ?_
      rw [Nat.cast_le]
      by_contra hlt'
      have hpred : n - 1 < k := by omega
      have hnEq : n - 1 + 1 = n := by omega
      exact hlt (n - 1) hpred (hnEq.symm ▸ hmem)
  · intro heq
    have hlt_all : ∀ j < k, ω ∉ hitEvent P A δ (j + 1) := by
      intro j hj hmem
      have hle : (⨅ (n : ℕ) (_ : 1 ≤ n) (_ : ω ∈ hitEvent P A δ n), (n : ℕ∞)) ≤
          ((j + 1 : ℕ) : ℕ∞) :=
        iInf₂_le_of_le (j + 1) (Nat.succ_pos j) (iInf_le _ hmem)
      rw [heq, Nat.cast_le] at hle
      omega
    refine ⟨?_, hlt_all⟩
    by_contra hnot
    have hge : ((k + 2 : ℕ) : ℕ∞) ≤
        ⨅ (n : ℕ) (_ : 1 ≤ n) (_ : ω ∈ hitEvent P A δ n), (n : ℕ∞) := by
      refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hmem ↦ ?_
      rw [Nat.cast_le]
      by_contra hlt'
      have hle : n ≤ k + 1 := by omega
      rcases hle.eq_or_lt with rfl | hlt''
      · exact hnot hmem
      · have hpred : n - 1 < k := by omega
        have hnEq : n - 1 + 1 = n := by omega
        exact hlt_all (n - 1) hpred (hnEq.symm ▸ hmem)
    rw [heq, Nat.cast_le] at hge
    omega

/-- The events `firstHitEvent P A δ k` are pairwise disjoint. -/
theorem pairwise_disjoint_firstHitEvent (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool))
    (δ : ℝ) : Pairwise (Disjoint on firstHitEvent P A δ) :=
  disjoint_disjointed _

/-- Each `firstHitEvent P A δ k` belongs to `cylinderMeasurableSpace Bool (k + 1)`. -/
theorem measurableSet_firstHitEvent_cylinderMeasurableSpace (P : BoundedCharge (ℕ → Bool))
    (A : Set (ℕ → Bool)) (δ : ℝ) (k : ℕ) :
    MeasurableSet[cylinderMeasurableSpace Bool (k + 1)] (firstHitEvent P A δ k) := by
  rw [firstHitEvent, disjointed_eq_inter_compl]
  refine (measurableSet_hitEvent_cylinderMeasurableSpace P A δ (k + 1)).inter ?_
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
  exact (cylinderMeasurableSpace_mono (Nat.succ_le_succ hj.le) _
    (measurableSet_hitEvent_cylinderMeasurableSpace P A δ (j + 1))).compl

/-- Each `firstHitEvent P A δ k` is clopen. -/
theorem isClopen_firstHitEvent (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ)
    (k : ℕ) : IsClopen (firstHitEvent P A δ k) :=
  isClopen_of_measurableSet_cylinderMeasurableSpace
    (measurableSet_firstHitEvent_cylinderMeasurableSpace P A δ k)

/-- Each `firstHitEvent P A δ k` is Borel measurable. -/
theorem measurableSet_firstHitEvent (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ)
    (k : ℕ) : MeasurableSet (firstHitEvent P A δ k) :=
  (isClopen_firstHitEvent P A δ k).isOpen.measurableSet

/-- The finite partial union `O_N(A, δ) = ⋃_{n = 1}^N C_n(A, δ)` of threshold-crossing events. -/
def partialHitUnion (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) (N : ℕ) :
    Set (ℕ → Bool) :=
  ⋃ k ∈ Finset.range N, hitEvent P A δ (k + 1)

/-- The full hitting union `O(A, δ) = ⋃_{n = 1}^∞ C_n(A, δ)`. -/
def totalHitUnion (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) : Set (ℕ → Bool) :=
  ⋃ k : ℕ, hitEvent P A δ (k + 1)

/-- Each partial hitting union `O_N(A, δ)` is clopen. -/
theorem isClopen_partialHitUnion (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ)
    (N : ℕ) : IsClopen (partialHitUnion P A δ N) :=
  (Finset.finite_toSet (Finset.range N)).isClopen_biUnion fun k _ ↦
    isClopen_hitEvent P A δ (k + 1)

/-- Each partial hitting union `O_N(A, δ)` is Borel measurable. -/
theorem measurableSet_partialHitUnion (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ)
    (N : ℕ) : MeasurableSet (partialHitUnion P A δ N) :=
  (isClopen_partialHitUnion P A δ N).isOpen.measurableSet

/-- The full hitting union `O(A, δ)` is open. -/
theorem isOpen_totalHitUnion (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) :
    IsOpen (totalHitUnion P A δ) :=
  isOpen_iUnion fun k ↦ (isClopen_hitEvent P A δ (k + 1)).isOpen

/-- The full hitting union `O(A, δ)` is Borel measurable. -/
theorem measurableSet_totalHitUnion (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) :
    MeasurableSet (totalHitUnion P A δ) :=
  (isOpen_totalHitUnion P A δ).measurableSet

/-- The partial hitting unions are monotone in `N`. -/
theorem monotone_partialHitUnion (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) :
    Monotone (partialHitUnion P A δ) := by
  intro m n hmn
  exact biUnion_subset_biUnion_left (Finset.range_mono hmn)

/-- The union of `partialHitUnion P A δ N` over all `N` equals `totalHitUnion P A δ`. -/
theorem iUnion_partialHitUnion (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) :
    (⋃ N : ℕ, partialHitUnion P A δ N) = totalHitUnion P A δ := by
  ext ω
  simp only [partialHitUnion, totalHitUnion, mem_iUnion, Finset.mem_range]
  exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩

/-- `partialHitUnion P A δ N` equals the disjoint union of the first `N` first-hitting events. -/
theorem partialHitUnion_eq_biUnion_firstHitEvent (P : BoundedCharge (ℕ → Bool))
    (A : Set (ℕ → Bool)) (δ : ℝ) (N : ℕ) :
    partialHitUnion P A δ N = ⋃ k ∈ Finset.range N, firstHitEvent P A δ k := by
  ext ω
  simp only [partialHitUnion, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨k, hkN, hmem⟩
    classical
    let hEx : ∃ j, ω ∈ hitEvent P A δ (j + 1) := ⟨k, hmem⟩
    refine ⟨Nat.find hEx, lt_of_le_of_lt (Nat.find_min' hEx hmem) hkN, ?_⟩
    rw [mem_firstHitEvent_iff]
    exact ⟨Nat.find_spec hEx, fun j hj ↦ Nat.find_min hEx hj⟩
  · rintro ⟨k, hkN, hmem⟩
    exact ⟨k, hkN, (mem_firstHitEvent_iff.1 hmem).1⟩

/-- The union of all `firstHitEvent P A δ k` equals `totalHitUnion P A δ`. -/
theorem iUnion_firstHitEvent (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ) :
    (⋃ k : ℕ, firstHitEvent P A δ k) = totalHitUnion P A δ :=
  iUnion_disjointed

/-- By finite additivity, `P (O_N(A, δ)) = ∑ k < N, P (D_{k+1}(A, δ))`. -/
theorem apply_partialHitUnion_eq_sum (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (δ : ℝ)
    (N : ℕ) :
    P (partialHitUnion P A δ N) = ∑ k ∈ Finset.range N, P (firstHitEvent P A δ k) := by
  rw [partialHitUnion_eq_biUnion_firstHitEvent]
  exact P.apply_biUnion_finset (Finset.range N) (fun k _ ↦ measurableSet_firstHitEvent P A δ k)
    ((pairwise_disjoint_firstHitEvent P A δ).set_pairwise _)

/-- Countable additivity on conditional hitting times (CHT): for every Borel event `A` and
threshold `δ ∈ (0, 1)`, the series `∑ k, P (D_{k+1}(A, δ))` sums to `P (⋃ k, D_{k+1}(A, δ))`. -/
def HasCHT (P : BoundedCharge (ℕ → Bool)) : Prop :=
  ∀ A : Set (ℕ → Bool), MeasurableSet A → ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
    HasSum (fun k : ℕ ↦ P (firstHitEvent P A δ k)) (P (⋃ k : ℕ, firstHitEvent P A δ k))

/-- Unfolding lemma for `HasCHT`. -/
theorem hasCHT_iff {P : BoundedCharge (ℕ → Bool)} :
    HasCHT P ↔
      ∀ A : Set (ℕ → Bool), MeasurableSet A → ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        HasSum (fun k : ℕ ↦ P (firstHitEvent P A δ k)) (P (⋃ k : ℕ, firstHitEvent P A δ k)) :=
  Iff.rfl

/-- For a probability charge, the series `k ↦ P (firstHitEvent P A δ k)` is always summable. -/
theorem summable_firstHitEvent {P : BoundedCharge (ℕ → Bool)} (hP : IsProbabilityCharge P)
    (A : Set (ℕ → Bool)) (δ : ℝ) :
    Summable (fun k : ℕ ↦ P (firstHitEvent P A δ k)) := by
  refine summable_of_sum_range_le (fun k ↦ P.nonneg_apply hP.1 _) (c := 1) fun N ↦ ?_
  rw [← apply_partialHitUnion_eq_sum]
  exact (apply_mem_Icc_of_isProbabilityCharge hP _).2

/-- For a probability charge, CHT is equivalent to continuity from below on the increasing
clopen hitting unions `O_N(A, δ) ↑ O(A, δ)`. -/
theorem hasCHT_iff_tendsto_partialHitUnion {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) :
    HasCHT P ↔
      ∀ A : Set (ℕ → Bool), MeasurableSet A → ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun N ↦ P (partialHitUnion P A δ N)) atTop (𝓝 (P (totalHitUnion P A δ))) := by
  refine forall₂_congr fun A _ ↦ forall₂_congr fun δ _ ↦ ?_
  rw [iUnion_firstHitEvent, hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ P.nonneg_apply hP.1 _)]
  simp_rw [apply_partialHitUnion_eq_sum]

/-- For a probability charge, CHT is equivalent to the `tsum` equality
`P (⋃ k, D_{k+1}(A, δ)) = ∑' k, P (D_{k+1}(A, δ))`. -/
theorem hasCHT_iff_tsum {P : BoundedCharge (ℕ → Bool)} (hP : IsProbabilityCharge P) :
    HasCHT P ↔
      ∀ A : Set (ℕ → Bool), MeasurableSet A → ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        P (⋃ k : ℕ, firstHitEvent P A δ k) = ∑' k : ℕ, P (firstHitEvent P A δ k) := by
  refine forall₂_congr fun A _ ↦ forall₂_congr fun δ _ ↦ ?_
  exact ⟨fun h ↦ h.tsum_eq.symm, fun h ↦ h ▸ (summable_firstHitEvent hP A δ).hasSum⟩

end Criteria

end Papers.arxiv_2609_20683
