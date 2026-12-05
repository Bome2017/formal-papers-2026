module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.Trichotomy
public import Papers.arxiv_2603_16304.Symmetry

/-!
# Sandpile Gambler's Ruin: Recurrence, Explicit Formulas, and Summation Identities

Formalizes Section 3.1 of Beck-Tiefenbach & Kaiser (`arXiv:2603.16304`),
proved under standard Lean axioms:

1. **Sandpile Gambler's Ruin probabilities (`sgrLeft`, `sgrRight`, `sgrBoth`)**: probabilities of
   losing one particle left (`N_L = 1, N_R = 0`), one particle right (`N_L = 0, N_R = 1`), or two
   particles (`N_L = 1, N_R = 1`) when stabilizing `𝟙_{C_n} + δ_k`, together with measurability,
   translation invariance to arbitrary finite intervals `[[a, b]]`, reflection symmetry
   `sgrRight n k = sgrLeft n (n - k + 1)`, and the partition of unity
   `sgrLeft n k + sgrRight n k + sgrBoth n k = 1`.
2. **Recurrence relation (`lemma_sgr_recurrence`)**: first-toppling and sub-segment factorization
   proving `sgrLeft n k = (1 / 3) * (sgrLeft n (k - 1) + sgrLeft n (k + 1) + sgrLeft (n - k) 1 *
   sgrLeft n (k - 1))`.
3. **Explicit closed-form solution (`prop_sgr`) and summation identities**: uniqueness of the
   diagonally dominant tridiagonal system (`sgr_recurrence_unique`), inductive verification of
   `prop_sgr_left`, `prop_sgr_right`, `prop_sgr_both`, and the identities
   `∑ i ∈ Icc 1 m, sgr* m i = m / 3`.

## Main declarations

* `sgrLeft`, `sgrRight`, `sgrBoth`: Sandpile Gambler's Ruin exit probabilities with boundary
  extensions.
* `measurableSet_sgrLeftEvent`, `measurableSet_sgrRightEvent`, `measurableSet_sgrBothEvent`:
  measurability of the three boundary exit events on any interval `[[a, b]]`.
* `stackMeasure_real_exits_eq_sgrLeft`, `stackMeasure_real_exits_eq_sgrRight`,
  `stackMeasure_real_exits_eq_sgrBoth`: translation reduction from `[[a, b]]` to `C_n`.
* `sgrRight_eq_sgrLeft_symm`, `sgrLeft_add_sgrRight_add_sgrBoth`, `sgrBoth_eq_one_sub`:
  reflection symmetry and partition of unity.
* `lemma_sgr_recurrence`: Sandpile Gambler's Ruin recurrence relation.
* `sgr_recurrence_unique`, `prop_sgr_left`, `prop_sgr_right`, `prop_sgr_both`, `prop_sgr`:
  uniqueness and exact closed-form expressions.
* `sum_sgrRight`, `sum_sgrLeft`, `sum_sgrBoth`: summation identities over `Finset.Icc 1 m`.

## Source correspondence

* `paper.tex`:
  * Section 3.1, Definition (Sandpile Gambler's Ruin Probabilities):
    `sgrLeft`, `sgrRight`, `sgrBoth`.
  * Section 3.1, Lemma 3.1: `lemma_sgr_recurrence`.
  * Section 3.1, Proposition 3.1: `prop_sgr`, `prop_sgr_left`,
    `prop_sgr_right`, `prop_sgr_both`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_16304

/-! ### 1. Sandpile Gambler's Ruin Probabilities, Measurability, Translation, and Symmetry -/

section ProbabilitiesAndSymmetry

/-- Probability that stabilizing `𝟙_{C_n} + δ_k` yields `𝟙_{C_n}` with one left exit and zero
right exits, extended to the boundaries by `sgrLeft n 0 = 1` and `sgrLeft n k = 0` for `k > n`. -/
noncomputable def sgrLeft (n k : ℕ) : ℝ :=
  if k = 0 then 1
  else if h : 1 ≤ k ∧ k ≤ n then
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω = fullConfig 1 (n : ℤ) ∧
        leftExits (by omega : (1 : ℤ) ≤ n) ω
          (stabilizeOdom 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1 ∧
        rightExits (by omega : (1 : ℤ) ≤ n) ω
          (stabilizeOdom 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 0}
  else 0

/-- Definitional expansion of `sgrLeft`. -/
theorem sgrLeft_def (n k : ℕ) :
    sgrLeft n k =
      if k = 0 then 1
      else if h : 1 ≤ k ∧ k ≤ n then
        (stackMeasure 1 (n : ℤ)).real
          {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω = fullConfig 1 (n : ℤ) ∧
            leftExits (by omega : (1 : ℤ) ≤ n) ω
              (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1 ∧
            rightExits (by omega : (1 : ℤ) ≤ n) ω
              (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 0}
      else 0 := by rfl

/-- Probability that stabilizing `𝟙_{C_n} + δ_k` yields `𝟙_{C_n}` with zero left exits and one
right exit, extended by `sgrRight n 0 = 0`, `sgrRight n (n + 1) = 1`, and `0` elsewhere. -/
noncomputable def sgrRight (n k : ℕ) : ℝ :=
  if k = 0 then 0
  else if h : 1 ≤ k ∧ k ≤ n then
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω = fullConfig 1 (n : ℤ) ∧
        leftExits (by omega : (1 : ℤ) ≤ n) ω
          (stabilizeOdom 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 0 ∧
        rightExits (by omega : (1 : ℤ) ≤ n) ω
          (stabilizeOdom 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1}
  else if k = n + 1 then 1
  else 0

/-- Definitional expansion of `sgrRight`. -/
theorem sgrRight_def (n k : ℕ) :
    sgrRight n k =
      if k = 0 then 0
      else if h : 1 ≤ k ∧ k ≤ n then
        (stackMeasure 1 (n : ℤ)).real
          {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω = fullConfig 1 (n : ℤ) ∧
            leftExits (by omega : (1 : ℤ) ≤ n) ω
              (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 0 ∧
            rightExits (by omega : (1 : ℤ) ≤ n) ω
              (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1}
      else if k = n + 1 then 1
      else 0 := by rfl

/-- Probability that stabilizing `𝟙_{C_n} + δ_k` loses two particles, one through each boundary,
extended to `0` outside `{1, ..., n}`. -/
noncomputable def sgrBoth (n k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then
    (stackMeasure 1 (n : ℤ)).real
      {ω | leftExits (by omega : (1 : ℤ) ≤ n) ω
          (stabilizeOdom 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1 ∧
        rightExits (by omega : (1 : ℤ) ≤ n) ω
          (stabilizeOdom 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1}
  else 0

/-- Definitional expansion of `sgrBoth`. -/
theorem sgrBoth_def (n k : ℕ) :
    sgrBoth n k =
      if h : 1 ≤ k ∧ k ≤ n then
        (stackMeasure 1 (n : ℤ)).real
          {ω | leftExits (by omega : (1 : ℤ) ≤ n) ω
              (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1 ∧
            rightExits (by omega : (1 : ℤ) ≤ n) ω
              (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1}
      else 0 := by rfl

@[simp] theorem sgrLeft_zero (n : ℕ) : sgrLeft n 0 = 1 := by
  rw [sgrLeft_def]; simp

/-- Outside the upper boundary (`k > n`), `sgrLeft n k = 0`. -/
theorem sgrLeft_of_gt {n k : ℕ} (hk : n < k) : sgrLeft n k = 0 := by
  rw [sgrLeft_def]; split_ifs <;> first | rfl | omega

@[simp] theorem sgrLeft_succ_self (n : ℕ) : sgrLeft n (n + 1) = 0 :=
  sgrLeft_of_gt (Nat.lt_succ_self n)

/-- Probability evaluation of `sgrLeft n k` for interior sites `1 ≤ k ≤ n`. -/
theorem sgrLeft_eq_of_mem {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrLeft n k =
      (stackMeasure 1 (n : ℤ)).real
        {ω | stabilizeConfig 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω = fullConfig 1 (n : ℤ) ∧
          leftExits (by omega : (1 : ℤ) ≤ n) ω
            (stabilizeOdom 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1 ∧
          rightExits (by omega : (1 : ℤ) ≤ n) ω
            (stabilizeOdom 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 0} := by
  rw [sgrLeft_def]; split_ifs <;> first | rfl | omega

@[simp] theorem sgrRight_zero (n : ℕ) : sgrRight n 0 = 0 := by
  rw [sgrRight_def]; simp

@[simp] theorem sgrRight_succ_self (n : ℕ) : sgrRight n (n + 1) = 1 := by
  rw [sgrRight_def]; simp

/-- Probability evaluation of `sgrRight n k` for interior sites `1 ≤ k ≤ n`. -/
theorem sgrRight_eq_of_mem {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrRight n k =
      (stackMeasure 1 (n : ℤ)).real
        {ω | stabilizeConfig 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω = fullConfig 1 (n : ℤ) ∧
          leftExits (by omega : (1 : ℤ) ≤ n) ω
            (stabilizeOdom 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 0 ∧
          rightExits (by omega : (1 : ℤ) ≤ n) ω
            (stabilizeOdom 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1} := by
  rw [sgrRight_def]; split_ifs <;> first | rfl | omega

@[simp] theorem sgrBoth_zero (n : ℕ) : sgrBoth n 0 = 0 := by
  rw [sgrBoth_def]; simp

@[simp] theorem sgrBoth_succ_self (n : ℕ) : sgrBoth n (n + 1) = 0 := by
  rw [sgrBoth_def]; split_ifs <;> first | rfl | omega

/-- Probability evaluation of `sgrBoth n k` for interior sites `1 ≤ k ≤ n`. -/
theorem sgrBoth_eq_of_mem {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrBoth n k =
      (stackMeasure 1 (n : ℤ)).real
        {ω | leftExits (by omega : (1 : ℤ) ≤ n) ω
            (stabilizeOdom 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1 ∧
          rightExits (by omega : (1 : ℤ) ≤ n) ω
            (stabilizeOdom 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω) = 1} := by
  rw [sgrBoth_def]; split_ifs <;> first | rfl | omega

private theorem measurable_compose_stabilizeOdom {a b : ℤ} (η₀ : Config a b)
    (f : StackSpace a b → Odom a b → ℕ) (hf : ∀ u : Odom a b, Measurable (fun ω ↦ f ω u)) :
    Measurable (fun ω : StackSpace a b ↦ f ω (stabilizeOdom a b η₀ ω)) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun m _ ↦ ?_
  have hpre :
      (fun ω : StackSpace a b ↦ f ω (stabilizeOdom a b η₀ ω)) ⁻¹' ({m} : Set ℕ) =
        ⋃ u : Odom a b,
          ((stabilizeOdom a b η₀) ⁻¹' ({u} : Set (Odom a b))) ∩
            ((fun ω : StackSpace a b ↦ f ω u) ⁻¹' ({m} : Set ℕ)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨stabilizeOdom a b η₀ ω, rfl, h⟩, fun ⟨u, hu, hm⟩ ↦ hu ▸ hm⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun u ↦
    ((measurable_stabilizeOdom a b η₀) (MeasurableSet.singleton u)).inter
      ((hf u) (MeasurableSet.singleton m))

/-- The left boundary exit count upon stabilization is measurable on `StackSpace a b`. -/
theorem measurable_leftExits_stabilizeOdom {a b : ℤ} (hab : a ≤ b) (η₀ : Config a b) :
    Measurable (fun ω : StackSpace a b ↦ leftExits hab ω (stabilizeOdom a b η₀ ω)) :=
  measurable_compose_stabilizeOdom η₀ (leftExits hab) fun u ↦ by
    simp_rw [leftExits_def]
    exact Finset.measurable_sum _ fun i _ ↦
      (measurable_of_countable (fun d : TopplingDir ↦ d.deltaL)).comp
        (measurable_pi_apply (leftSite hab, i))

/-- The right boundary exit count upon stabilization is measurable on `StackSpace a b`. -/
theorem measurable_rightExits_stabilizeOdom {a b : ℤ} (hab : a ≤ b) (η₀ : Config a b) :
    Measurable (fun ω : StackSpace a b ↦ rightExits hab ω (stabilizeOdom a b η₀ ω)) :=
  measurable_compose_stabilizeOdom η₀ (rightExits hab) fun u ↦ by
    simp_rw [rightExits_def]
    exact Finset.measurable_sum _ fun i _ ↦
      (measurable_of_countable (fun d : TopplingDir ↦ d.deltaR)).comp
        (measurable_pi_apply (rightSite hab, i))

/-- Measurability of the single left-exit gambler's ruin event on `[[a, b]]`. -/
theorem measurableSet_sgrLeftEvent {a b : ℤ} (hab : a ≤ b) (k : ℤ) :
    MeasurableSet
      {ω : StackSpace a b |
        stabilizeConfig a b (fullConfig a b + deltaConfig a b k) ω = fullConfig a b ∧
        leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k) ω) = 1 ∧
        rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k) ω) = 0} :=
  ((measurable_stabilizeConfig a b _) (MeasurableSet.singleton _)).inter
    (((measurable_leftExits_stabilizeOdom hab _) (MeasurableSet.singleton 1)).inter
      ((measurable_rightExits_stabilizeOdom hab _) (MeasurableSet.singleton 0)))

/-- Measurability of the single right-exit gambler's ruin event on `[[a, b]]`. -/
theorem measurableSet_sgrRightEvent {a b : ℤ} (hab : a ≤ b) (k : ℤ) :
    MeasurableSet
      {ω : StackSpace a b |
        stabilizeConfig a b (fullConfig a b + deltaConfig a b k) ω = fullConfig a b ∧
        leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k) ω) = 0 ∧
        rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k) ω) = 1} :=
  ((measurable_stabilizeConfig a b _) (MeasurableSet.singleton _)).inter
    (((measurable_leftExits_stabilizeOdom hab _) (MeasurableSet.singleton 0)).inter
      ((measurable_rightExits_stabilizeOdom hab _) (MeasurableSet.singleton 1)))

/-- Measurability of the two-exit gambler's ruin event on `[[a, b]]`. -/
theorem measurableSet_sgrBothEvent {a b : ℤ} (hab : a ≤ b) (k : ℤ) :
    MeasurableSet
      {ω : StackSpace a b |
        leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k) ω) = 1 ∧
        rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k) ω) = 1} :=
  ((measurable_leftExits_stabilizeOdom hab _) (MeasurableSet.singleton 1)).inter
    ((measurable_rightExits_stabilizeOdom hab _) (MeasurableSet.singleton 1))

/-- Express `sgrLeft n k` in terms of `subsegmentOutcome` on `[[1, n]]`. -/
theorem sgrLeft_eq_subsegmentOutcome {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrLeft n k =
      (stackMeasure 1 (n : ℤ)).real
        {ω | subsegmentOutcome (by omega : (1 : ℤ) ≤ n)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω =
          (fullConfig 1 (n : ℤ), 1, 0)} := by
  rw [sgrLeft_eq_of_mem hk1 hkn]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, subsegmentOutcome_def, Prod.mk.injEq]

/-- Express `sgrRight n k` in terms of `subsegmentOutcome` on `[[1, n]]`. -/
theorem sgrRight_eq_subsegmentOutcome {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrRight n k =
      (stackMeasure 1 (n : ℤ)).real
        {ω | subsegmentOutcome (by omega : (1 : ℤ) ≤ n)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)) ω =
          (fullConfig 1 (n : ℤ), 0, 1)} := by
  rw [sgrRight_eq_of_mem hk1 hkn]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, subsegmentOutcome_def, Prod.mk.injEq]

private theorem full_add_delta_comp_shiftSite_symm (a b i : ℤ) :
    (fullConfig 1 (b - a + 1) + deltaConfig 1 (b - a + 1) (i - a + 1)) ∘
        (shiftSite a b).symm =
      fullConfig a b + deltaConfig a b i := by
  funext v
  simp only [Function.comp_apply, Pi.add_apply, fullConfig_apply]
  have hdelta := deltaConfig_comp_shiftSite a b i ((shiftSite a b).symm v)
  rw [(shiftSite a b).apply_symm_apply v] at hdelta
  rw [hdelta]

private theorem comp_shiftSite_symm_eq_full_iff (a b : ℤ) (η : Config 1 (b - a + 1)) :
    η ∘ (shiftSite a b).symm = fullConfig a b ↔ η = fullConfig 1 (b - a + 1) := by
  constructor
  · intro h; funext k
    simpa [Function.comp_apply] using congrFun h (shiftSite a b k)
  · rintro rfl; funext v; simp [Function.comp_apply]

private theorem stackMeasure_real_shift_sgr {a b i : ℤ} (hab : a ≤ b)
    (P : Bool → ℕ → ℕ → Prop) :
    (stackMeasure a b).real
      {ω | P (decide (stabilizeConfig a b (fullConfig a b + deltaConfig a b i) ω = fullConfig a b))
        (leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b i) ω))
        (rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b i) ω))} =
    (stackMeasure 1 (b - a + 1)).real
      {ω | P (decide (stabilizeConfig 1 (b - a + 1)
          (fullConfig 1 (b - a + 1) + deltaConfig 1 (b - a + 1) (i - a + 1)) ω =
          fullConfig 1 (b - a + 1)))
        (leftExits (by omega : (1 : ℤ) ≤ b - a + 1) ω
          (stabilizeOdom 1 (b - a + 1)
            (fullConfig 1 (b - a + 1) + deltaConfig 1 (b - a + 1) (i - a + 1)) ω))
        (rightExits (by omega : (1 : ℤ) ≤ b - a + 1) ω
          (stabilizeOdom 1 (b - a + 1)
            (fullConfig 1 (b - a + 1) + deltaConfig 1 (b - a + 1) (i - a + 1)) ω))} := by
  classical
  have hm1 : (1 : ℤ) ≤ b - a + 1 := by omega
  set η₀ : Config a b := fullConfig a b + deltaConfig a b i
  set η₀' : Config 1 (b - a + 1) := fullConfig 1 (b - a + 1) + deltaConfig 1 (b - a + 1) (i - a + 1)
  have hmeas_E : MeasurableSet
      {ω : StackSpace a b |
        P (decide (stabilizeConfig a b η₀ ω = fullConfig a b))
          (leftExits hab ω (stabilizeOdom a b η₀ ω))
          (rightExits hab ω (stabilizeOdom a b η₀ ω))} := by
    let φ : StackSpace a b → Bool × ℕ × ℕ := fun ω ↦
      (decide (stabilizeConfig a b η₀ ω = fullConfig a b),
        leftExits hab ω (stabilizeOdom a b η₀ ω),
        rightExits hab ω (stabilizeOdom a b η₀ ω))
    have hφ : Measurable φ :=
      ((measurable_of_countable (fun η : Config a b ↦ decide (η = fullConfig a b))).comp
        (measurable_stabilizeConfig a b η₀)).prodMk
        ((measurable_leftExits_stabilizeOdom hab η₀).prodMk
          (measurable_rightExits_stabilizeOdom hab η₀))
    exact hφ (MeasurableSet.of_discrete : MeasurableSet {t : Bool × ℕ × ℕ | P t.1 t.2.1 t.2.2})
  have hpre_eq :
      (shiftStackToInterval a b) ⁻¹'
        {ω : StackSpace a b |
          P (decide (stabilizeConfig a b η₀ ω = fullConfig a b))
            (leftExits hab ω (stabilizeOdom a b η₀ ω))
            (rightExits hab ω (stabilizeOdom a b η₀ ω))} =ᵐ[stackMeasure 1 (b - a + 1)]
      {ω | P (decide (stabilizeConfig 1 (b - a + 1) η₀' ω = fullConfig 1 (b - a + 1)))
        (leftExits hm1 ω (stabilizeOdom 1 (b - a + 1) η₀' ω))
        (rightExits hm1 ω (stabilizeOdom 1 (b - a + 1) η₀' ω))} := by
    filter_upwards [ae_isStable_stabilizeConfig 1 (b - a + 1) hm1 η₀'] with ω hstab
    have hst := stabilizeState_comp_shiftSite a b ω η₀' hstab
    have hcfg : stabilizeConfig a b η₀ (shiftStackToInterval a b ω) =
        (stabilizeConfig 1 (b - a + 1) η₀' ω) ∘ (shiftSite a b).symm := by
      dsimp only [η₀]
      rw [← full_add_delta_comp_shiftSite_symm a b i, stabilizeConfig_def, hst]
    have hodom : stabilizeOdom a b η₀ (shiftStackToInterval a b ω) =
        (stabilizeOdom 1 (b - a + 1) η₀' ω) ∘ (shiftSite a b).symm := by
      dsimp only [η₀]
      rw [← full_add_delta_comp_shiftSite_symm a b i, stabilizeOdom_def, hst]
    have hex := exits_comp_shiftSite hab ω (stabilizeOdom 1 (b - a + 1) η₀' ω)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcfg, hodom,
      comp_shiftSite_symm_eq_full_iff, hex.1, hex.2]
  rw [measureReal_def, measureReal_def, ← map_shiftStackToInterval a b,
    Measure.map_apply (measurable_shiftStackToInterval a b) hmeas_E, measure_congr hpre_eq]

private theorem sgr_event_cast {m₁ m₂ i₁ i₂ : ℤ} (hm : m₁ = m₂) (hi : i₁ = i₂) (hm1 : 1 ≤ m₁)
    (P : Bool → ℕ → ℕ → Prop) :
    (stackMeasure 1 m₁).real
      {ω | P (decide (stabilizeConfig 1 m₁ (fullConfig 1 m₁ + deltaConfig 1 m₁ i₁) ω =
          fullConfig 1 m₁))
        (leftExits hm1 ω (stabilizeOdom 1 m₁ (fullConfig 1 m₁ + deltaConfig 1 m₁ i₁) ω))
        (rightExits hm1 ω (stabilizeOdom 1 m₁ (fullConfig 1 m₁ + deltaConfig 1 m₁ i₁) ω))} =
    (stackMeasure 1 m₂).real
      {ω | P (decide (stabilizeConfig 1 m₂ (fullConfig 1 m₂ + deltaConfig 1 m₂ i₂) ω =
          fullConfig 1 m₂))
        (leftExits (hm ▸ hm1) ω
          (stabilizeOdom 1 m₂ (fullConfig 1 m₂ + deltaConfig 1 m₂ i₂) ω))
        (rightExits (hm ▸ hm1) ω
          (stabilizeOdom 1 m₂ (fullConfig 1 m₂ + deltaConfig 1 m₂ i₂) ω))} := by
  subst hm; subst hi; rfl

/-- Translation invariance for the left-exit probability on an arbitrary interval `[[a, b]]`. -/
theorem stackMeasure_real_exits_eq_sgrLeft {a b i : ℤ} (hab : a ≤ b)
    (hai : a ≤ i) (hib : i ≤ b) :
    (stackMeasure a b).real
      {ω | stabilizeConfig a b (fullConfig a b + deltaConfig a b i) ω = fullConfig a b ∧
        leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b i) ω) = 1 ∧
        rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b i) ω) = 0} =
      sgrLeft (b - a + 1).toNat (i - a + 1).toNat := by
  have h1 := stackMeasure_real_shift_sgr (i := i) hab (fun f nL nR ↦ f = true ∧ nL = 1 ∧ nR = 0)
  have h2 := sgr_event_cast (m₁ := b - a + 1) (m₂ := ((b - a + 1).toNat : ℤ))
    (i₁ := i - a + 1) (i₂ := ((i - a + 1).toNat : ℤ)) (by omega) (by omega) (by omega)
    (fun f nL nR ↦ f = true ∧ nL = 1 ∧ nR = 0)
  simp only [decide_eq_true_eq] at h1 h2
  rw [h1, h2, sgrLeft_eq_of_mem (by omega) (by omega)]

/-- Translation invariance for `subsegmentOutcome = (fullConfig, 1, 0)` on `[[a, b]]`. -/
theorem stackMeasure_real_subsegmentOutcome_eq_sgrLeft {a b i : ℤ} (hab : a ≤ b)
    (hai : a ≤ i) (hib : i ≤ b) :
    (stackMeasure a b).real
      {ω | subsegmentOutcome hab (fullConfig a b + deltaConfig a b i) ω =
        (fullConfig a b, 1, 0)} =
      sgrLeft (b - a + 1).toNat (i - a + 1).toNat := by
  rw [← stackMeasure_real_exits_eq_sgrLeft hab hai hib]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, subsegmentOutcome_def, Prod.mk.injEq]

/-- Translation invariance for the right-exit probability on an arbitrary interval `[[a, b]]`. -/
theorem stackMeasure_real_exits_eq_sgrRight {a b i : ℤ} (hab : a ≤ b)
    (hai : a ≤ i) (hib : i ≤ b) :
    (stackMeasure a b).real
      {ω | stabilizeConfig a b (fullConfig a b + deltaConfig a b i) ω = fullConfig a b ∧
        leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b i) ω) = 0 ∧
        rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b i) ω) = 1} =
      sgrRight (b - a + 1).toNat (i - a + 1).toNat := by
  have h1 := stackMeasure_real_shift_sgr (i := i) hab (fun f nL nR ↦ f = true ∧ nL = 0 ∧ nR = 1)
  have h2 := sgr_event_cast (m₁ := b - a + 1) (m₂ := ((b - a + 1).toNat : ℤ))
    (i₁ := i - a + 1) (i₂ := ((i - a + 1).toNat : ℤ)) (by omega) (by omega) (by omega)
    (fun f nL nR ↦ f = true ∧ nL = 0 ∧ nR = 1)
  simp only [decide_eq_true_eq] at h1 h2
  rw [h1, h2, sgrRight_eq_of_mem (by omega) (by omega)]

/-- Translation invariance for `subsegmentOutcome = (fullConfig, 0, 1)` on `[[a, b]]`. -/
theorem stackMeasure_real_subsegmentOutcome_eq_sgrRight {a b i : ℤ} (hab : a ≤ b)
    (hai : a ≤ i) (hib : i ≤ b) :
    (stackMeasure a b).real
      {ω | subsegmentOutcome hab (fullConfig a b + deltaConfig a b i) ω =
        (fullConfig a b, 0, 1)} =
      sgrRight (b - a + 1).toNat (i - a + 1).toNat := by
  rw [← stackMeasure_real_exits_eq_sgrRight hab hai hib]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, subsegmentOutcome_def, Prod.mk.injEq]

/-- Translation invariance for the two-exit probability on an arbitrary interval `[[a, b]]`. -/
theorem stackMeasure_real_exits_eq_sgrBoth {a b i : ℤ} (hab : a ≤ b)
    (hai : a ≤ i) (hib : i ≤ b) :
    (stackMeasure a b).real
      {ω | leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b i) ω) = 1 ∧
        rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b i) ω) = 1} =
      sgrBoth (b - a + 1).toNat (i - a + 1).toNat := by
  have h1 := stackMeasure_real_shift_sgr (i := i) hab (fun _ nL nR ↦ nL = 1 ∧ nR = 1)
  have h2 := sgr_event_cast (m₁ := b - a + 1) (m₂ := ((b - a + 1).toNat : ℤ))
    (i₁ := i - a + 1) (i₂ := ((i - a + 1).toNat : ℤ)) (by omega) (by omega) (by omega)
    (fun _ nL nR ↦ nL = 1 ∧ nR = 1)
  rw [h1, h2, sgrBoth_eq_of_mem (by omega) (by omega)]

/-- Spatial reflection symmetry: `sgrRight n k = sgrLeft n (n - k + 1)` for `1 ≤ k ≤ n`. -/
theorem sgrRight_eq_sgrLeft_symm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrRight n k = sgrLeft n (n - k + 1) := by
  have hab : (1 : ℤ) ≤ n := by omega
  rw [sgrRight_eq_of_mem hk1 hkn, sgrLeft_eq_of_mem (by omega) (by omega)]
  set η_k : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)
  set η_r : Config 1 (n : ℤ) :=
    fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((n - k + 1 : ℕ) : ℤ)
  set E_R : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η_k ω = fullConfig 1 (n : ℤ) ∧
      leftExits hab ω (stabilizeOdom 1 (n : ℤ) η_k ω) = 0 ∧
      rightExits hab ω (stabilizeOdom 1 (n : ℤ) η_k ω) = 1}
  set E_L : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η_r ω = fullConfig 1 (n : ℤ) ∧
      leftExits hab ω (stabilizeOdom 1 (n : ℤ) η_r ω) = 1 ∧
      rightExits hab ω (stabilizeOdom 1 (n : ℤ) η_r ω) = 0}
  have hcomp_init : η_k ∘ reflectSite 1 (n : ℤ) = η_r := by
    funext w
    simp only [η_k, η_r, Function.comp_apply, Pi.add_apply, fullConfig_apply,
      deltaConfig_comp_reflectSite]
    have hidx : (1 : ℤ) + (n : ℤ) - (k : ℤ) = ((n - k + 1 : ℕ) : ℤ) := by omega
    rw [hidx]
  have hfull_iff : ∀ η : Config 1 (n : ℤ),
      η ∘ reflectSite 1 (n : ℤ) = fullConfig 1 (n : ℤ) ↔ η = fullConfig 1 (n : ℤ) := by
    intro η
    constructor
    · intro h; funext w
      simpa [Function.comp_apply, fullConfig_apply] using congrFun h (reflectSite 1 (n : ℤ) w)
    · rintro rfl; exact fullConfig_comp_reflectSite 1 (n : ℤ)
  have hpre_eq : (reflectStack 1 (n : ℤ)) ⁻¹' E_L =ᵐ[stackMeasure 1 (n : ℤ)] E_R := by
    filter_upwards [ae_isStable_stabilizeConfig 1 (n : ℤ) hab η_k] with ω hstab
    have hcfg : stabilizeConfig 1 (n : ℤ) η_r (reflectStack 1 (n : ℤ) ω) =
        (stabilizeConfig 1 (n : ℤ) η_k ω) ∘ reflectSite 1 (n : ℤ) := by
      rw [← hcomp_init]; exact stabilizeConfig_reflect 1 (n : ℤ) ω η_k hstab
    have hodom : stabilizeOdom 1 (n : ℤ) η_r (reflectStack 1 (n : ℤ) ω) =
        (stabilizeOdom 1 (n : ℤ) η_k ω) ∘ reflectSite 1 (n : ℤ) := by
      rw [← hcomp_init]; exact stabilizeOdom_reflect 1 (n : ℤ) ω η_k hstab
    have hex := exits_reflect hab ω (stabilizeOdom 1 (n : ℤ) η_k ω)
    simp only [Set.mem_preimage, E_L, E_R, Set.mem_ofPred_eq, hcfg, hodom, hfull_iff,
      hex.1, hex.2]
    tauto
  rw [measureReal_def, measureReal_def]
  conv_rhs =>
    rw [← map_reflectStack 1 (n : ℤ),
      Measure.map_apply (measurable_reflectStack 1 (n : ℤ))
        (measurableSet_sgrLeftEvent hab ((n - k + 1 : ℕ) : ℤ)),
      measure_congr hpre_eq]

/-- Partition of unity: `sgrLeft n k + sgrRight n k + sgrBoth n k = 1` for `1 ≤ k ≤ n`. -/
theorem sgrLeft_add_sgrRight_add_sgrBoth {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrLeft n k + sgrRight n k + sgrBoth n k = 1 := by
  have hab : (1 : ℤ) ≤ n := by omega
  rw [sgrLeft_eq_of_mem hk1 hkn, sgrRight_eq_of_mem hk1 hkn, sgrBoth_eq_of_mem hk1 hkn]
  set η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)
  set E_L : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) ∧
      leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1 ∧
      rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 0}
  set E_R : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) ∧
      leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 0 ∧
      rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1}
  set E_B : Set (StackSpace 1 (n : ℤ)) :=
    {ω | leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1 ∧
      rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1}
  have hdisj_LR : Disjoint E_L E_R := by
    rw [Set.disjoint_left]; rintro ω ⟨_, hL1, _⟩ ⟨_, hL2, _⟩; omega
  have hdisj_LRB : Disjoint (E_L ∪ E_R) E_B := by
    rw [Set.disjoint_left]; rintro ω (⟨_, _, hR1⟩ | ⟨_, hL2, _⟩) ⟨hL3, hR3⟩ <;> omega
  have hunion_ae : (E_L ∪ E_R ∪ E_B : Set _) =ᵐ[stackMeasure 1 (n : ℤ)] Set.univ := by
    let kSite : IntervalSite 1 (n : ℤ) := ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    filter_upwards [ae_isStable_stabilizeConfig 1 (n : ℤ) hab η₀] with ω hstab
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases stabilize_full_add_delta_trichotomy hab kSite ω hstab with
      ⟨hL, hR, hη⟩ | ⟨hL, hR, hη⟩ | ⟨hL, hR, _⟩
    · exact Or.inl (Or.inl ⟨hη, hL, hR⟩)
    · exact Or.inl (Or.inr ⟨hη, hL, hR⟩)
    · exact Or.inr ⟨hL, hR⟩
  rw [← measureReal_union hdisj_LR (measurableSet_sgrRightEvent hab (k : ℤ)),
    ← measureReal_union hdisj_LRB (measurableSet_sgrBothEvent hab (k : ℤ)),
    measureReal_def, measure_congr hunion_ae, measure_univ, ENNReal.toReal_one]

/-- Expression for `sgrBoth` from the partition of unity. -/
theorem sgrBoth_eq_one_sub {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrBoth n k = 1 - sgrLeft n k - sgrRight n k := by
  linarith [sgrLeft_add_sgrRight_add_sgrBoth hk1 hkn]

end ProbabilitiesAndSymmetry

/-! ### 2. Recurrence Relation (`lemma_sgr_recurrence`) -/

section Recurrence

private theorem leftExits_add {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u₁ u₂ : Odom a b) :
    leftExits hab ω (u₁ + u₂) =
      leftExits hab ω u₁ + leftExits hab (shiftStack u₁ ω) u₂ := by
  rw [leftExits_def, leftExits_def, leftExits_def, Pi.add_apply, Finset.sum_range_add]
  rfl

private theorem rightExits_add {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u₁ u₂ : Odom a b) :
    rightExits hab ω (u₁ + u₂) =
      rightExits hab ω u₁ + rightExits hab (shiftStack u₁ ω) u₂ := by
  rw [rightExits_def, rightExits_def, rightExits_def, Pi.add_apply, Finset.sum_range_add]
  rfl

/-- On a right sub-segment `[[a', b]] ⊆ [[a, b]]`, sub-segment right exits are bounded above by
global right exits whenever global stabilization terminates. -/
private theorem rightExits_subsegment_le {a a' b : ℤ} (ha : a ≤ a') (ha'b : a' ≤ b)
    (ω : StackSpace a b) (η₀ : Config a b)
    (hstab : IsStable (stabilizeConfig a b η₀ ω)) :
    rightExits ha'b (restrictStack ha le_rfl ω)
        (stabilizeOdom a' b (restrictConfig ha le_rfl η₀) (restrictStack ha le_rfl ω)) ≤
      rightExits (le_trans ha ha'b) ω (stabilizeOdom a b η₀ ω) := by
  have hab : a ≤ b := le_trans ha ha'b
  have hsub := isStable_subsegment_of_isStable ha le_rfl ha'b ω η₀ hstab
  have hst : IsStable (stabilizeState a b η₀ ω).1 := by rwa [← stabilizeConfig_def]
  have hst' : IsStable (stabilizeState a' b (restrictConfig ha le_rfl η₀)
      (restrictStack ha le_rfl ω)).1 := by rwa [← stabilizeConfig_def]
  obtain ⟨N, hN, hdet⟩ := exists_detRun_eq_stabilizeState_of_isStable hst
  obtain ⟨β, hlegβ, heqβ⟩ := exists_isLegalFrom_detRun a b ω η₀ N
  have hβ_run : runFrom a b ω (η₀, 0) β = stabilizeState a b η₀ ω := heqβ.symm.trans hdet
  obtain ⟨N', _, hdet'⟩ := exists_detRun_eq_stabilizeState_of_isStable hst'
  obtain ⟨α', hlegα', heqα'⟩ :=
    exists_isLegalFrom_detRun a' b (restrictStack ha le_rfl ω) (restrictConfig ha le_rfl η₀) N'
  have hα'_run : runFrom a' b (restrictStack ha le_rfl ω) (restrictConfig ha le_rfl η₀, 0) α' =
      stabilizeState a' b (restrictConfig ha le_rfl η₀) (restrictStack ha le_rfl ω) :=
    heqα'.symm.trans hdet'
  obtain ⟨hrun_emb, hleg_emb⟩ := runFrom_embedSite ha le_rfl ha'b ω η₀ α'
  have hcount :
      (α'.map (embedSite ha le_rfl)).count (rightSite hab) ≤ β.count (rightSite hab) :=
    wordOdom_le_of_isLegalFrom_of_isStabilizingFrom ω (η₀, 0) (hleg_emb hlegα') ⟨hlegβ, heqβ ▸ hN⟩ _
  have hsite : embedSite ha le_rfl (rightSite ha'b) = rightSite hab := by
    ext; simp [embedSite_coe]
  have hodom_sub :
      stabilizeOdom a' b (restrictConfig ha le_rfl η₀) (restrictStack ha le_rfl ω)
          (rightSite ha'b) =
        (α'.map (embedSite ha le_rfl)).count (rightSite hab) := by
    have h1 := congrFun (congrArg Prod.snd hrun_emb) (rightSite hab)
    simp only [runFrom_snd, Pi.zero_apply, zero_add] at h1
    rw [h1, hα'_run, ← hsite, embedOdom_embedSite, stabilizeOdom_def]
  have hodom_tot : stabilizeOdom a b η₀ ω (rightSite hab) = β.count (rightSite hab) := by
    have h1 := congrFun (congrArg Prod.snd hβ_run) (rightSite hab)
    simp only [runFrom_snd, Pi.zero_apply, zero_add] at h1
    rw [stabilizeOdom_def, ← h1]
  rw [rightExits_def, rightExits_def]
  have hfun : ∀ i,
      (restrictStack ha le_rfl ω (rightSite ha'b, i)).deltaR = (ω (rightSite hab, i)).deltaR :=
    fun i ↦ by rw [restrictStack_apply, hsite]
  simp_rw [hfun]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by rw [hodom_sub, hodom_tot]; exact hcount))

/-- First-toppling factorization of the `sgrLeft` event on any fixed initial direction `d`. -/
private theorem stackMeasure_real_first_topple_sgrLeft {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (d : TopplingDir) :
    let hab : (1 : ℤ) ≤ n := by omega
    let kSite : IntervalSite 1 (n : ℤ) := ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)
    let η₁ : Config 1 (n : ℤ) := η₀ + d.vec 1 (n : ℤ) kSite
    (stackMeasure 1 (n : ℤ)).real
      ({ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) ∧
        leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1 ∧
        rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 0} ∩ {ω | ω (kSite, 0) = d}) =
      (1 / 3 : ℝ) * (stackMeasure 1 (n : ℤ)).real
        {ω₁ | stabilizeConfig 1 (n : ℤ) η₁ ω₁ = fullConfig 1 (n : ℤ) ∧
          (if k = 1 then d.deltaL else 0) +
            leftExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η₁ ω₁) = 1 ∧
          (if k = n then d.deltaR else 0) +
            rightExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η₁ ω₁) = 0} := by
  dsimp only
  have hab : (1 : ℤ) ≤ n := by omega
  let kSite : IntervalSite 1 (n : ℤ) := ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  set η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)
  set η₁ : Config 1 (n : ℤ) := η₀ + d.vec 1 (n : ℤ) kSite
  have hk_unst : IsUnstableAt η₀ kSite := by
    rw [isUnstableAt_def]; simp [η₀, kSite]
  set G : Set (StackSpace 1 (n : ℤ)) :=
    {ω₁ | stabilizeConfig 1 (n : ℤ) η₁ ω₁ = fullConfig 1 (n : ℤ) ∧
      (if k = 1 then d.deltaL else 0) + leftExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η₁ ω₁) = 1 ∧
      (if k = n then d.deltaR else 0) + rightExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η₁ ω₁) = 0}
  have hG_meas : MeasurableSet G :=
    ((measurable_stabilizeConfig 1 (n : ℤ) η₁) (MeasurableSet.singleton _)).inter
      (((measurable_const.add (measurable_leftExits_stabilizeOdom hab η₁))
          (MeasurableSet.singleton 1)).inter
        ((measurable_const.add (measurable_rightExits_stabilizeOdom hab η₁))
          (MeasurableSet.singleton 0)))
  have hmp : MeasurePreserving (shiftStack (Pi.single kSite 1))
      (stackMeasure 1 (n : ℤ)) (stackMeasure 1 (n : ℤ)) :=
    ⟨measurable_shiftStack _, map_shiftStack 1 (n : ℤ) _⟩
  have hae_eq :
      ({ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) ∧
        leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1 ∧
        rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 0} ∩ {ω | ω (kSite, 0) = d}) =ᵐ[
          stackMeasure 1 (n : ℤ)]
      {ω | ω (kSite, 0) = d ∧ shiftStack (Pi.single kSite 1) ω ∈ G} := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig 1 (n : ℤ) hab η₁)] with ω hstab1
    by_cases hdir : ω (kSite, 0) = d
    · have hstab' : IsStable (stabilizeConfig 1 (n : ℤ)
          (η₀ + (ω (kSite, 0)).vec 1 (n : ℤ) kSite) (shiftStack (Pi.single kSite 1) ω)) := by
        rwa [hdir]
      have hfac := stabilizeState_eq_of_first_topple hab ω η₀ kSite hk_unst hstab'
      dsimp only at hfac
      rw [hdir] at hfac
      have hk1_iff : (kSite.1 = 1) ↔ (k = 1) := by dsimp [kSite]; omega
      have hkn_iff : (kSite.1 = (n : ℤ)) ↔ (k = n) := by dsimp [kSite]; omega
      simp only [G, η₁, Set.mem_inter_iff, Set.mem_ofPred_eq, hdir, and_true, true_and,
        hfac.1, hfac.2.2.1, hfac.2.2.2, hk1_iff, hkn_iff]
    · simp [hdir]
  rw [measureReal_def, measure_congr hae_eq, ← measureReal_def,
    stackMeasure_real_first_topple_inter 1 (n : ℤ) kSite d hG_meas]

/-- Sub-segment factorization for the `.both` branch of `lemma_sgr_recurrence` when `k < n`. -/
private theorem sgrLeft_both_branch_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let hab : (1 : ℤ) ≤ n := by omega
    let η_B : Config 1 (n : ℤ) :=
      fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (k : ℤ) +
        deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1)
    (stackMeasure 1 (n : ℤ)).real
      {ω₁ | stabilizeConfig 1 (n : ℤ) η_B ω₁ = fullConfig 1 (n : ℤ) ∧
        (if k = 1 then 1 else 0) + leftExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η_B ω₁) = 1 ∧
        rightExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η_B ω₁) = 0} =
      sgrLeft (n - k) 1 * sgrLeft n (k - 1) := by
  dsimp only
  have hab : (1 : ℤ) ≤ n := by omega
  have ha : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
  have ha'b : (k : ℤ) + 1 ≤ n := by omega
  set η_B : Config 1 (n : ℤ) :=
    fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (k : ℤ) +
      deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1)
  set η_target : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) - 1)
  have hres : restrictConfig ha (le_rfl : (n : ℤ) ≤ n) η_B =
      fullConfig ((k : ℤ) + 1) (n : ℤ) + deltaConfig ((k : ℤ) + 1) (n : ℤ) ((k : ℤ) + 1) := by
    funext v
    have hv := (Finset.mem_Icc.mp v.2).1
    have hne1 : v.1 ≠ (k : ℤ) := by omega
    have hne2 : v.1 ≠ (k : ℤ) - 1 := by omega
    simp only [η_B, restrictConfig_apply, Pi.add_apply, Pi.sub_apply, fullConfig_apply,
      deltaConfig_apply, embedSite_coe, hne1, hne2, ↓reduceIte, sub_zero, add_zero]
    rfl
  set G : Set (StackSpace 1 (n : ℤ)) :=
    {ω₁ | stabilizeConfig 1 (n : ℤ) η_B ω₁ = fullConfig 1 (n : ℤ) ∧
      (if k = 1 then 1 else 0) + leftExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η_B ω₁) = 1 ∧
      rightExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η_B ω₁) = 0}
  set F₂ : Set (StackSpace 1 (n : ℤ)) :=
    if k = 1 then Set.univ
    else
      {ω₂ | stabilizeConfig 1 (n : ℤ) η_target ω₂ = fullConfig 1 (n : ℤ) ∧
        leftExits hab ω₂ (stabilizeOdom 1 (n : ℤ) η_target ω₂) = 1 ∧
        rightExits hab ω₂ (stabilizeOdom 1 (n : ℤ) η_target ω₂) = 0}
  have hF₂_meas : MeasurableSet F₂ := by
    dsimp only [F₂]; split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_sgrLeftEvent hab ((k : ℤ) - 1)
  have hF₂_prob : (stackMeasure 1 (n : ℤ)).real F₂ = sgrLeft n (k - 1) := by
    dsimp only [F₂]; split_ifs with hk1_eq
    · subst hk1_eq; simp [measureReal_def]
    · have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [sgrLeft_eq_of_mem (by omega) (by omega)]
      simp only [η_target, ← hcast]
  set H : Set (StackSpace 1 (n : ℤ)) :=
    {ω₁ | subsegmentOutcome ha'b (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁) =
        (fullConfig ((k : ℤ) + 1) (n : ℤ), 1, 0) ∧
      shiftStack (embedOdom (a := 1) (b := (n : ℤ))
        (stabilizeOdom ((k : ℤ) + 1) (n : ℤ) (restrictConfig ha le_rfl η_B)
          (restrictStack ha le_rfl ω₁))) ω₁ ∈ F₂}
  have hH_prob : (stackMeasure 1 (n : ℤ)).real H = sgrLeft (n - k) 1 * sgrLeft n (k - 1) := by
    rw [measureReal_def,
      stackMeasure_subsegment_outcome_inter ha (le_rfl : (n : ℤ) ≤ n) ha'b η_B
        (fullConfig ((k : ℤ) + 1) (n : ℤ)) (isStable_fullConfig _ _) 1 0 hF₂_meas,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hF₂_prob, hres,
      stackMeasure_real_subsegmentOutcome_eq_sgrLeft ha'b le_rfl ha'b]
    have hlen : ((n : ℤ) - ((k : ℤ) + 1) + 1).toNat = n - k := by omega
    have hpos : (((k : ℤ) + 1) - ((k : ℤ) + 1) + 1).toNat = 1 := by omega
    rw [hlen, hpos]
  set Bad : Set (StackSpace 1 (n : ℤ)) :=
    {ω₂ | ¬ IsStable (stabilizeConfig 1 (n : ℤ) η_target ω₂)}
  have hbad_meas : MeasurableSet Bad :=
    (measurable_stabilizeConfig 1 (n : ℤ) η_target)
      (MeasurableSet.of_discrete : MeasurableSet {η : Config 1 (n : ℤ) | ¬ IsStable η})
  have hae_rem :
      ∀ᵐ ω₁ ∂(stackMeasure 1 (n : ℤ)),
        subsegmentOutcome ha'b (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁) =
          (fullConfig ((k : ℤ) + 1) (n : ℤ), 1, 0) →
        IsStable (stabilizeConfig 1 (n : ℤ) η_target
          (shiftStack (embedOdom (a := 1) (b := (n : ℤ))
            (stabilizeOdom ((k : ℤ) + 1) (n : ℤ) (restrictConfig ha le_rfl η_B)
              (restrictStack ha le_rfl ω₁))) ω₁)) := by
    rw [ae_iff]
    have hset :
        {ω₁ : StackSpace 1 (n : ℤ) |
          ¬ (subsegmentOutcome ha'b (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁) =
              (fullConfig ((k : ℤ) + 1) (n : ℤ), 1, 0) →
            IsStable (stabilizeConfig 1 (n : ℤ) η_target
              (shiftStack (embedOdom (a := 1) (b := (n : ℤ))
                (stabilizeOdom ((k : ℤ) + 1) (n : ℤ) (restrictConfig ha le_rfl η_B)
                  (restrictStack ha le_rfl ω₁))) ω₁)))} =
        {ω₁ | subsegmentOutcome ha'b (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁) =
            (fullConfig ((k : ℤ) + 1) (n : ℤ), 1, 0) ∧
          shiftStack (embedOdom (a := 1) (b := (n : ℤ))
            (stabilizeOdom ((k : ℤ) + 1) (n : ℤ) (restrictConfig ha le_rfl η_B)
              (restrictStack ha le_rfl ω₁))) ω₁ ∈ Bad} := by
      ext ω₁; simp [Bad]
    rw [hset, stackMeasure_subsegment_outcome_inter ha (le_rfl : (n : ℤ) ≤ n) ha'b η_B
      (fullConfig ((k : ℤ) + 1) (n : ℤ)) (isStable_fullConfig _ _) 1 0 hbad_meas]
    have hae := ae_isStable_stabilizeConfig 1 (n : ℤ) hab η_target
    rw [ae_iff] at hae
    change _ * stackMeasure 1 (n : ℤ) Bad = 0
    rw [show stackMeasure 1 (n : ℤ) Bad = 0 from hae, mul_zero]
  have hη₁_eq : ∀ (ω₁ : StackSpace 1 (n : ℤ)),
      subsegmentOutcome ha'b (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁) =
        (fullConfig ((k : ℤ) + 1) (n : ℤ), 1, 0) →
      subsegmentConfig ha (le_rfl : (n : ℤ) ≤ n) ha'b ω₁ η_B
        (stabilizeConfig ((k : ℤ) + 1) (n : ℤ) (restrictConfig ha le_rfl η_B)
          (restrictStack ha le_rfl ω₁))
        (stabilizeOdom ((k : ℤ) + 1) (n : ℤ) (restrictConfig ha le_rfl η_B)
          (restrictStack ha le_rfl ω₁)) = η_target := by
    intro ω₁ hout
    rw [subsegmentOutcome_def, Prod.mk.injEq, Prod.mk.injEq] at hout
    rcases hout with ⟨hcfg_sub, hL_sub, _⟩
    funext v
    have hv := Finset.mem_Icc.mp v.2
    rw [subsegmentConfig_apply]
    by_cases hge : (k : ℤ) + 1 ≤ v.1 ∧ v.1 ≤ n
    · have hne : v.1 ≠ (k : ℤ) - 1 := by omega
      simp [hge, hcfg_sub, η_target, hne]
    · simp only [hge, ↓reduceDIte]
      by_cases hvk : v.1 = (k : ℤ) + 1 - 1
      · simp only [hvk, ↓reduceIte, hL_sub, η_B, η_target, Pi.add_apply, Pi.sub_apply,
          fullConfig_apply, deltaConfig_apply]
        have h1 : (k : ℤ) + 1 - 1 = (k : ℤ) := by omega
        rw [h1]; split_ifs <;> omega
      · have hne_n : v.1 ≠ (n : ℤ) + 1 := by omega
        have hne_k : v.1 ≠ (k : ℤ) := by omega
        have hne_k1 : v.1 ≠ (k : ℤ) + 1 := by omega
        simp only [hvk, hne_n, ↓reduceIte, η_B, η_target, Pi.add_apply, Pi.sub_apply,
          fullConfig_apply, deltaConfig_apply, hne_k, hne_k1, sub_zero, add_zero]
  have hGH : G =ᵐ[stackMeasure 1 (n : ℤ)] H := by
    filter_upwards [ae_isStable_stabilizeConfig 1 (n : ℤ) hab η_B, hae_rem] with ω₁ hstab_B hrem_imp
    have hsub := isStable_subsegment_of_isStable ha le_rfl ha'b ω₁ η_B hstab_B
    set u_sub := stabilizeOdom ((k : ℤ) + 1) (n : ℤ)
      (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁)
    set u₁ : Odom 1 (n : ℤ) := embedOdom (a := 1) (b := (n : ℤ)) u_sub
    set ω₂ : StackSpace 1 (n : ℤ) := shiftStack u₁ ω₁
    have hbridge :
        subsegmentOutcome ha'b (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁) =
          (fullConfig ((k : ℤ) + 1) (n : ℤ), 1, 0) →
        (ω₁ ∈ G ↔ ω₂ ∈ F₂) := by
      intro hout
      have hη₁ := hη₁_eq ω₁ hout
      have hsub' : IsStable (stabilizeState ((k : ℤ) + 1) (n : ℤ)
          (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁)).1 := by
        rwa [← stabilizeConfig_def]
      have hrem' : IsStable (stabilizeState 1 (n : ℤ)
          (subsegmentConfig ha le_rfl ha'b ω₁ η_B
            (stabilizeConfig ((k : ℤ) + 1) (n : ℤ) (restrictConfig ha le_rfl η_B)
              (restrictStack ha le_rfl ω₁)) u_sub) ω₂).1 := by
        rw [hη₁, ← stabilizeConfig_def]; exact hrem_imp hout
      have hfac := stabilizeState_eq_of_subsegment ha le_rfl ha'b ω₁ η_B hsub' hrem'
      dsimp only at hfac
      rw [← stabilizeConfig_def, ← stabilizeOdom_def, hη₁] at hfac
      have hcfg_tot : stabilizeConfig 1 (n : ℤ) η_B ω₁ = stabilizeConfig 1 (n : ℤ) η_target ω₂ :=
        hfac.1
      have hodom_tot : stabilizeOdom 1 (n : ℤ) η_B ω₁ = u₁ + stabilizeOdom 1 (n : ℤ) η_target ω₂ :=
        hfac.2
      have hL_u₁ : leftExits hab ω₁ u₁ = 0 := by
        have hnot : ¬ ((k : ℤ) + 1 ≤ (leftSite hab).1 ∧ (leftSite hab).1 ≤ n) := by
          rw [leftSite_val]; omega
        rw [leftExits_def]; dsimp only [u₁]
        rw [embedOdom_of_not_mem u_sub hnot, Finset.range_zero, Finset.sum_empty]
      have hR_u₁ : rightExits hab ω₁ u₁ = 0 := by
        rw [subsegmentOutcome_def, Prod.mk.injEq, Prod.mk.injEq] at hout
        have hsite : embedSite ha (le_rfl : (n : ℤ) ≤ n) (rightSite ha'b) = rightSite hab := by
          ext; simp [embedSite_coe]
        rw [rightExits_def, ← hsite]; dsimp only [u₁]
        rw [embedOdom_embedSite]
        have hfun : ∀ i, (ω₁ (embedSite ha (le_rfl : (n : ℤ) ≤ n) (rightSite ha'b), i)).deltaR =
            (restrictStack ha le_rfl ω₁ (rightSite ha'b, i)).deltaR := fun _ ↦ rfl
        simp_rw [hfun, ← rightExits_def]
        exact hout.2.2
      have hL_tot : leftExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η_B ω₁) =
          leftExits hab ω₂ (stabilizeOdom 1 (n : ℤ) η_target ω₂) := by
        rw [hodom_tot, leftExits_add, hL_u₁, zero_add]
      have hR_tot : rightExits hab ω₁ (stabilizeOdom 1 (n : ℤ) η_B ω₁) =
          rightExits hab ω₂ (stabilizeOdom 1 (n : ℤ) η_target ω₂) := by
        rw [hodom_tot, rightExits_add, hR_u₁, zero_add]
      dsimp only [G, F₂]; split_ifs with hk1_eq
      · have hη_full : η_target = fullConfig 1 (n : ℤ) := by
          have hzero : deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) = 0 :=
            deltaConfig_eq_zero_of_notMem (by simp; omega)
          simp only [η_target, hzero, add_zero]
        have hst_full := stabilizeState_of_isStable (isStable_fullConfig 1 (n : ℤ)) ω₂
        have hcfg2 : stabilizeConfig 1 (n : ℤ) η_target ω₂ = fullConfig 1 (n : ℤ) := by
          rw [hη_full, stabilizeConfig_def, hst_full]
        have hodom2 : stabilizeOdom 1 (n : ℤ) η_target ω₂ = 0 := by
          rw [hη_full, stabilizeOdom_def, hst_full]
        simp only [Set.mem_ofPred_eq, Set.mem_univ, hcfg_tot, hcfg2, hL_tot, hR_tot,
          hodom2, leftExits_zero, rightExits_zero, add_zero, and_self]
      · simp only [Set.mem_ofPred_eq, hcfg_tot, hL_tot, hR_tot, zero_add]
    refine ⟨fun hG ↦ ?_, fun hH ↦ (hbridge hH.1).mpr hH.2⟩
    have hR_sub : rightExits ha'b (restrictStack ha le_rfl ω₁) u_sub = 0 :=
      Nat.eq_zero_of_le_zero ((rightExits_subsegment_le ha ha'b ω₁ η_B hstab_B).trans
        (le_of_eq hG.2.2))
    have hsub_tr : IsStable (stabilizeConfig ((k : ℤ) + 1) (n : ℤ)
        (fullConfig ((k : ℤ) + 1) (n : ℤ) + deltaConfig ((k : ℤ) + 1) (n : ℤ) ((k : ℤ) + 1))
        (restrictStack ha le_rfl ω₁)) := by
      rwa [← hres]
    have hout :
        subsegmentOutcome ha'b (restrictConfig ha le_rfl η_B) (restrictStack ha le_rfl ω₁) =
          (fullConfig ((k : ℤ) + 1) (n : ℤ), 1, 0) := by
      rcases stabilize_full_add_delta_trichotomy ha'b (leftSite ha'b)
          (restrictStack ha le_rfl ω₁) hsub_tr with
        ⟨hL', hR', hη'⟩ | ⟨_, hR', _⟩ | ⟨_, hR', _⟩
      · rw [subsegmentOutcome_def, hres]; exact Prod.ext hη' (Prod.ext hL' hR')
      · rw [leftSite_val, ← hres] at hR'
        change rightExits ha'b (restrictStack ha le_rfl ω₁) u_sub = 1 at hR'; omega
      · rw [leftSite_val, ← hres] at hR'
        change rightExits ha'b (restrictStack ha le_rfl ω₁) u_sub = 1 at hR'; omega
    exact ⟨hout, (hbridge hout).mp hG⟩
  rw [measureReal_def, measure_congr hGH, ← measureReal_def, hH_prob]

/-- **Sandpile Gambler's Ruin Recurrence**: for `1 ≤ k ≤ n`, `sgrLeft n k` satisfies the
three-way first-toppling recurrence relation with boundary values `sgrLeft n 0 = 1` and
`sgrLeft n (n + 1) = 0`. -/
theorem lemma_sgr_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrLeft n k =
      (1 / 3 : ℝ) * (sgrLeft n (k - 1) + sgrLeft n (k + 1) +
        sgrLeft (n - k) 1 * sgrLeft n (k - 1)) := by
  have hab : (1 : ℤ) ≤ n := by omega
  let kSite : IntervalSite 1 (n : ℤ) := ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  set η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (k : ℤ)
  set E : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) ∧
      leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1 ∧
      rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 0}
  have hE_meas : MeasurableSet E := measurableSet_sgrLeftEvent hab (k : ℤ)
  have hdir_meas : ∀ d : TopplingDir, MeasurableSet {ω : StackSpace 1 (n : ℤ) | ω (kSite, 0) = d} :=
    fun d ↦ (measurable_pi_apply (kSite, 0) (MeasurableSet.singleton d) :
      MeasurableSet ((fun ω : StackSpace 1 (n : ℤ) ↦ ω (kSite, 0)) ⁻¹' {d}))
  have hpart :
      E = (E ∩ {ω | ω (kSite, 0) = .left}) ∪ (E ∩ {ω | ω (kSite, 0) = .right}) ∪
        (E ∩ {ω | ω (kSite, 0) = .both}) := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases ω (kSite, 0) <;> tauto
  have hdisj_LR : Disjoint (E ∩ {ω | ω (kSite, 0) = .left}) (E ∩ {ω | ω (kSite, 0) = .right}) := by
    rw [Set.disjoint_left]; intro ω h1 h2; exact TopplingDir.noConfusion (h1.2.symm.trans h2.2)
  have hdisj_LRB :
      Disjoint ((E ∩ {ω | ω (kSite, 0) = .left}) ∪ (E ∩ {ω | ω (kSite, 0) = .right}))
        (E ∩ {ω | ω (kSite, 0) = .both}) := by
    rw [Set.disjoint_left]
    rintro ω (h1 | h2) h3
    · exact TopplingDir.noConfusion (h1.2.symm.trans h3.2)
    · exact TopplingDir.noConfusion (h2.2.symm.trans h3.2)
  have hsplit : (stackMeasure 1 (n : ℤ)).real E =
      (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (kSite, 0) = .left}) +
      (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (kSite, 0) = .right}) +
      (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (kSite, 0) = .both}) := by
    conv_lhs => rw [hpart]
    rw [measureReal_union hdisj_LRB (hE_meas.inter (hdir_meas .both)),
      measureReal_union hdisj_LR (hE_meas.inter (hdir_meas .right))]
  have hL_eq : (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (kSite, 0) = .left}) =
      (1 / 3 : ℝ) * sgrLeft n (k - 1) := by
    rw [stackMeasure_real_first_topple_sgrLeft hk1 hkn .left]
    have hη : η₀ + TopplingDir.left.vec 1 (n : ℤ) kSite =
        fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) := by
      funext w; simp only [η₀, TopplingDir.vec_left, Pi.add_apply, Pi.sub_apply, kSite]; ring
    rw [hη]; congr 1
    by_cases hk1_eq : k = 1
    · have hzero : deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) = 0 :=
        deltaConfig_eq_zero_of_notMem (by simp; omega)
      have huniv :
          {ω₁ : StackSpace 1 (n : ℤ) |
            stabilizeConfig 1 (n : ℤ) (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) - 1))
              ω₁ = fullConfig 1 (n : ℤ) ∧
            (if k = 1 then TopplingDir.left.deltaL else 0) +
              leftExits hab ω₁ (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) - 1)) ω₁) = 1 ∧
            (if k = n then TopplingDir.left.deltaR else 0) +
              rightExits hab ω₁ (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) - 1)) ω₁) = 0} =
          Set.univ := by
        ext ω₁
        have hst := stabilizeState_of_isStable (isStable_fullConfig 1 (n : ℤ)) ω₁
        have hcfg : stabilizeConfig 1 (n : ℤ) (fullConfig 1 (n : ℤ)) ω₁ = fullConfig 1 (n : ℤ) := by
          rw [stabilizeConfig_def, hst]
        have hodom : stabilizeOdom 1 (n : ℤ) (fullConfig 1 (n : ℤ)) ω₁ = 0 := by
          rw [stabilizeOdom_def, hst]
        rw [hzero, add_zero]
        simp [hcfg, hodom, hk1_eq]
      rw [huniv, hk1_eq, Nat.sub_self, sgrLeft_zero, measureReal_def, measure_univ,
        ENNReal.toReal_one]
    · have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [sgrLeft_eq_of_mem (by omega) (by omega)]
      simp only [hk1_eq, ↓reduceIte, TopplingDir.deltaR_left, ite_self, zero_add, hcast]
  have hR_eq : (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (kSite, 0) = .right}) =
      (1 / 3 : ℝ) * sgrLeft n (k + 1) := by
    rw [stackMeasure_real_first_topple_sgrLeft hk1 hkn .right]
    have hη : η₀ + TopplingDir.right.vec 1 (n : ℤ) kSite =
        fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1) := by
      funext w; simp only [η₀, TopplingDir.vec_right, Pi.add_apply, Pi.sub_apply, kSite]; ring
    rw [hη]; congr 1
    by_cases hkn_eq : k = n
    · have hemp :
          {ω₁ : StackSpace 1 (n : ℤ) |
            stabilizeConfig 1 (n : ℤ) (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1))
              ω₁ = fullConfig 1 (n : ℤ) ∧
            (if k = 1 then TopplingDir.right.deltaL else 0) +
              leftExits hab ω₁ (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1)) ω₁) = 1 ∧
            (if k = n then TopplingDir.right.deltaR else 0) +
              rightExits hab ω₁ (stabilizeOdom 1 (n : ℤ)
                (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1)) ω₁) = 0} = ∅ := by
        ext ω₁; simp [hkn_eq]
      rw [hemp, measureReal_empty, hkn_eq, sgrLeft_succ_self]
    · have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [sgrLeft_eq_of_mem (by omega) (by omega)]
      simp only [hkn_eq, ↓reduceIte, TopplingDir.deltaL_right, ite_self, zero_add, hcast]
  have hB_eq : (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (kSite, 0) = .both}) =
      (1 / 3 : ℝ) * (sgrLeft (n - k) 1 * sgrLeft n (k - 1)) := by
    rw [stackMeasure_real_first_topple_sgrLeft hk1 hkn .both]
    have hη : η₀ + TopplingDir.both.vec 1 (n : ℤ) kSite =
        fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (k : ℤ) +
          deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1) := by
      funext w
      simp only [η₀, TopplingDir.vec_both, Pi.add_apply, Pi.sub_apply, two_nsmul, kSite]; ring
    rw [hη]; congr 1
    by_cases hkn_eq : k = n
    · have hemp :
          {ω₁ : StackSpace 1 (n : ℤ) |
            stabilizeConfig 1 (n : ℤ) (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (k : ℤ) +
              deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1)) ω₁ =
              fullConfig 1 (n : ℤ) ∧
            (if k = 1 then TopplingDir.both.deltaL else 0) + leftExits hab ω₁
              (stabilizeOdom 1 (n : ℤ) (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (k : ℤ) +
                deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1)) ω₁) = 1 ∧
            (if k = n then TopplingDir.both.deltaR else 0) + rightExits hab ω₁
              (stabilizeOdom 1 (n : ℤ) (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (k : ℤ) +
                deltaConfig 1 (n : ℤ) ((k : ℤ) - 1) + deltaConfig 1 (n : ℤ) ((k : ℤ) + 1)) ω₁) =
              0} = ∅ := by
        ext ω₁; simp [hkn_eq]
      rw [hemp, measureReal_empty, hkn_eq, Nat.sub_self, sgrLeft_succ_self 0, zero_mul]
    · simp only [hkn_eq, ↓reduceIte, TopplingDir.deltaL_both, zero_add]
      exact sgrLeft_both_branch_lt hk1 (by omega)
  rw [sgrLeft_eq_of_mem hk1 hkn, hsplit, hL_eq, hR_eq, hB_eq]
  ring

end Recurrence

/-! ### 3. Explicit Solution (`prop_sgr`) and Summation Identities -/

section ExplicitSolution

/-- Uniqueness of solutions to the sub-stochastic tridiagonal Sandpile Gambler's Ruin recurrence
system with prescribed boundary values at `0` and `n + 1`. -/
theorem sgr_recurrence_unique {n : ℕ} (hn : 1 ≤ n) (c u v : ℕ → ℝ)
    (hc : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ c k ∧ c k < 1)
    (h0 : u 0 = v 0) (h1 : u (n + 1) = v (n + 1))
    (hu : ∀ k, 1 ≤ k → k ≤ n →
      u k = (1 / 3 : ℝ) * (u (k - 1) + u (k + 1) + c k * u (k - 1)))
    (hv : ∀ k, 1 ≤ k → k ≤ n →
      v k = (1 / 3 : ℝ) * (v (k - 1) + v (k + 1) + c k * v (k - 1))) :
    ∀ k ≤ n + 1, u k = v k := by
  let d : ℕ → ℝ := fun k ↦ |u k - v k|
  have hS_ne : (Finset.Icc 0 (n + 1)).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc 0 (n + 1)) d hS_ne
  have hk₀_zero : d k₀ = 0 := by
    by_contra hne
    have hpos : 0 < d k₀ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have hk₀_le : k₀ ≤ n + 1 := (Finset.mem_Icc.mp hk₀_mem).2
    have hk₀_ne0 : k₀ ≠ 0 := by intro h; subst h; simp [d, h0] at hpos
    have hk₀_ne1 : k₀ ≠ n + 1 := by intro h; subst h; simp [d, h1] at hpos
    have hk₀1 : 1 ≤ k₀ := by omega
    have hk₀n : k₀ ≤ n := by omega
    have hle_prev : d (k₀ - 1) ≤ d k₀ :=
      hk₀_max (k₀ - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hle_next : d (k₀ + 1) ≤ d k₀ :=
      hk₀_max (k₀ + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    obtain ⟨hc0, hc1⟩ := hc k₀ hk₀1 hk₀n
    have hdiff : u k₀ - v k₀ =
        (1 / 3 : ℝ) * ((1 + c k₀) * (u (k₀ - 1) - v (k₀ - 1)) + (u (k₀ + 1) - v (k₀ + 1))) := by
      rw [hu k₀ hk₀1 hk₀n, hv k₀ hk₀1 hk₀n]; ring
    have htri : d k₀ ≤ (1 / 3 : ℝ) * ((1 + c k₀) * d (k₀ - 1) + d (k₀ + 1)) := by
      dsimp only [d]
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      gcongr
      calc
        |(1 + c k₀) * (u (k₀ - 1) - v (k₀ - 1)) + (u (k₀ + 1) - v (k₀ + 1))|
            ≤ |(1 + c k₀) * (u (k₀ - 1) - v (k₀ - 1))| + |u (k₀ + 1) - v (k₀ + 1)| :=
              abs_add_le _ _
        _ = (1 + c k₀) * |u (k₀ - 1) - v (k₀ - 1)| + |u (k₀ + 1) - v (k₀ + 1)| := by
              rw [abs_mul, abs_of_nonneg (by linarith)]
    nlinarith
  intro k hk
  have hle : d k ≤ d k₀ := hk₀_max k (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hle.trans (le_of_eq hk₀_zero)) (abs_nonneg _)))

/-- Candidate closed-form function `g_n(k)` for `sgrLeft n k`. -/
private noncomputable def sgrFormula (n k : ℕ) : ℝ :=
  (((n + 1 - k : ℕ) : ℝ) * ((n + 2 - k : ℕ) : ℝ)) /
    (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))

private theorem sgrLeft_eq_sgrFormula :
    ∀ n : ℕ, 1 ≤ n → ∀ k ≤ n + 1, sgrLeft n k = sgrFormula n k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hcoeff : ∀ k, 1 ≤ k → k ≤ n →
        sgrLeft (n - k) 1 = ((n - k : ℕ) : ℝ) / (((n - k : ℕ) : ℝ) + 2) := by
      intro k hk1 hkn
      by_cases hkn_eq : k = n
      · subst hkn_eq; simp
      · rw [ih (n - k) (by omega) (by omega) 1 (by omega)]
        dsimp only [sgrFormula]
        set m : ℕ := n - k
        have h1 : m + 1 - 1 = m := by omega
        have h2 : m + 2 - 1 = m + 1 := by omega
        rw [h1, h2]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at hm1_ne hm2_ne ⊢
        field_simp
    refine sgr_recurrence_unique hn (fun k ↦ sgrLeft (n - k) 1) (sgrLeft n) (sgrFormula n)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk1 hkn
      rw [hcoeff k hk1 hkn]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    · rw [sgrLeft_zero]; dsimp only [sgrFormula]; simp only [Nat.sub_zero]
      exact (div_self (by positivity)).symm
    · rw [sgrLeft_succ_self]; dsimp only [sgrFormula]; simp
    · intro k hk1 hkn; exact lemma_sgr_recurrence hn hk1 hkn
    · intro k hk1 hkn
      rw [hcoeff k hk1 hkn]; dsimp only [sgrFormula]
      set m : ℕ := n - k
      have h1 : n + 1 - k = m + 1 := by omega
      have h2 : n + 2 - k = m + 2 := by omega
      have h3 : n + 1 - (k - 1) = m + 2 := by omega
      have h4 : n + 2 - (k - 1) = m + 3 := by omega
      have h5 : n + 1 - (k + 1) = m := by omega
      have h6 : n + 2 - (k + 1) = m + 1 := by omega
      rw [h1, h2, h3, h4, h5, h6]
      have hden1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hden2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      push_cast at hden1 hden2 ⊢
      field_simp; ring

/-- Closed-form expression for the single left-exit probability `sgrLeft n k`. -/
theorem prop_sgr_left {n k : ℕ} (hn : 1 ≤ n) (_hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrLeft n k =
      (((n - k + 1 : ℕ) : ℝ) * ((n - k + 2 : ℕ) : ℝ)) /
        (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
  rw [sgrLeft_eq_sgrFormula n hn k (by omega)]
  dsimp only [sgrFormula]
  have h1 : n + 1 - k = n - k + 1 := by omega
  have h2 : n + 2 - k = n - k + 2 := by omega
  rw [h1, h2]

/-- Closed-form expression for the single right-exit probability `sgrRight n k`. -/
theorem prop_sgr_right {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrRight n k =
      ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
  rw [sgrRight_eq_sgrLeft_symm hk1 hkn, prop_sgr_left hn (by omega) (by omega)]
  have h1 : n - (n - k + 1) + 1 = k := by omega
  have h2 : n - (n - k + 1) + 2 = k + 1 := by omega
  rw [h1, h2]

/-- Closed-form expression for the two-exit probability `sgrBoth n k`. -/
theorem prop_sgr_both {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrBoth n k =
      (2 * (k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
  rw [sgrBoth_eq_one_sub hk1 hkn, prop_sgr_left hn hk1 hkn, prop_sgr_right hn hk1 hkn]
  have hden : (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  push_cast at hden ⊢
  rw [hsub]; field_simp; ring

/-- **Explicit Solution of the Sandpile Gambler's Ruin**: closed-form formulas for `sgrLeft`,
`sgrRight`, and `sgrBoth` for all `1 ≤ k ≤ n`. -/
theorem prop_sgr {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sgrLeft n k =
      (((n - k + 1 : ℕ) : ℝ) * ((n - k + 2 : ℕ) : ℝ)) /
        (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ∧
    sgrRight n k =
      ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ∧
    sgrBoth n k =
      (2 * (k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) :=
  ⟨prop_sgr_left hn hk1 hkn, prop_sgr_right hn hk1 hkn, prop_sgr_both hn hk1 hkn⟩

private theorem sum_mul_succ_real (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i : ℝ) * ((i + 1 : ℕ) : ℝ) =
      ((m : ℝ) * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    push_cast; ring

/-- Summation identity for right-exit probabilities over `C_m`. -/
theorem sum_sgrRight (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, sgrRight m i = (m : ℝ) / 3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hcongr : ∑ i ∈ Finset.Icc 1 m, sgrRight m i =
        ∑ i ∈ Finset.Icc 1 m,
          ((i : ℝ) * ((i + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact prop_sgr_right hm (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    rw [hcongr, ← Finset.sum_div, sum_mul_succ_real]
    have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

/-- Summation identity for left-exit probabilities over `C_m`. -/
theorem sum_sgrLeft (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, sgrLeft m i = (m : ℝ) / 3 := by
  have heq : ∑ i ∈ Finset.Icc 1 m, sgrLeft m i = ∑ i ∈ Finset.Icc 1 m, sgrRight m i := by
    refine Finset.sum_bij (fun i _ ↦ m - i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := Finset.mem_Icc.mp hi₁; have h2 := Finset.mem_Icc.mp hi₂; omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact ⟨m - j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      rw [sgrRight_eq_sgrLeft_symm (by omega) (by omega)]
      have hidx : m - (m - i + 1) + 1 = i := by omega
      rw [hidx]
  rw [heq, sum_sgrRight]

/-- Summation identity for two-exit probabilities over `C_m`. -/
theorem sum_sgrBoth (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, sgrBoth m i = (m : ℝ) / 3 := by
  have hcongr : ∑ i ∈ Finset.Icc 1 m, sgrBoth m i =
      ∑ i ∈ Finset.Icc 1 m, (1 - sgrLeft m i - sgrRight m i) := by
    refine Finset.sum_congr rfl fun i hi ↦
      sgrBoth_eq_one_sub (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, mul_one, sum_sgrLeft, sum_sgrRight]
  have hcard : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
  rw [hcard]; ring

end ExplicitSolution

end Papers.arxiv_2603_16304
