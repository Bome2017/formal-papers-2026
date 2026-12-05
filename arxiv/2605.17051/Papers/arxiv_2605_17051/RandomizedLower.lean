module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Darya Melnyk, Maciej Pacut,
   Stefan Schmid, "Online Graph Embedding in Star Graphs", arXiv:2605.17051,
   https://arxiv.org/abs/2605.17051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.DataStructure.Online.Randomized
public import Papers.arxiv_2605_17051.RandomizedUpper
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized `11/9` Lower Bound and Section 4.1 Distribution Symmetry

This module formalizes Theorem 3 (`th:lb-rand`) and the Section 4.1 Pattern 1 / Pattern 2 Markov
input distribution of Julien Dallot, Darya Melnyk, Maciej Pacut, and Stefan Schmid,
*Online Graph Embedding in Star Graphs* (`arXiv:2605.17051`):

* Theorem 3 (`th:lb-rand`): No randomized online algorithm (either mixed `RandStrategy` or
  behavioural `BehavioralStrategy`) achieves a competitive ratio strictly smaller than `11/9`
  (zero additive constant, matching the paper's definition `E[ALG(σ)] ≤ c · OPT(σ)`) against the
  oblivious adversary on a star host graph with `n ≥ 4` (and hence `n ≥ 10`) physical hosts.
* The Section 4.1 Pattern 1 / Pattern 2 Markov input distribution (`section41Dist`), its
  permutation invariance (`section41Dist_map_equiv`), the `3 * (T + 1)` offline upper bound
  (`section41Dist_support_opt`), and the exact expected cost `(T + 1) * (4 - 4 / n)` of the static
  stay-put strategy (`section41_stayPut_expectedCost`), yielding the explicit `Fin 10`
  counterexample (`section41_stayPut_counterexample_ten`) to the Case-3 charging claim at fixed
  `n = 10` (`main.tex` L660–671). The asymptotic `(c, b)` lower bound on `section41Dist` as
  `n → ∞` is proved in `Section41Asymptotic.lean`.

## Main definitions

* `Papers.arxiv_2605_17051.stayPutStrategy`: static deterministic strategy that never migrates.
* `Papers.arxiv_2605_17051.Section41State`: state `(pivot, used)` of the Section 4.1 Markov
  chain.
* `Papers.arxiv_2605_17051.mapRequest`: action of a node bijection `X ≃ X` on `Request X`.
* `Papers.arxiv_2605_17051.section41Dist`: the Section 4.1 Pattern 1 / Pattern 2 distribution
  over `(T + 1)`-pair request sequences.

## Main results

* `Papers.arxiv_2605_17051.randomized_lower_bound`: Theorem 3 (`th:lb-rand`) for `RandStrategy`.
* `Papers.arxiv_2605_17051.randomized_lower_bound_behavioral`: Theorem 3 (`th:lb-rand`) for
  `BehavioralStrategy`.
* `Papers.arxiv_2605_17051.section41_stayPut_expectedCost`: exact expected cost of staying put
  under `section41Dist`.
* `Papers.arxiv_2605_17051.section41_stayPut_counterexample_ten`: explicit `Fin 10` witness for
  the Section 4.1 Case-3 charging discrepancy.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2605_17051

open Cslib.DataStructure.Online
open Cslib.Probability

/-! ### Part 1: Strict `11/9` lower bound for `n ≥ 4` (and `n ≥ 10`) -/

section StrictLowerBound

variable {X H : Type}

theorem centerStepCost_ge_of_start [DecidableEq X] (c₁ c₂ : X) (req : Request X) :
    (if c₁ ∈ req then 1 else 2) ≤ centerStepCost c₁ req c₂ := by
  by_cases h : c₁ ∈ req
  · rw [ite_eq_left h]
    exact one_le_centerStepCost c₁ req c₂
  · rw [ite_eq_right h]
    exact two_le_centerStepCost_of_not_mem h c₂

theorem stepCost_ge_of_start [Finite H] [DecidableEq H] [DecidableEq X] (r : H)
    (φ₁ φ₂ : X ≃ H) (req : Request X) :
    (if φ₁.symm r ∈ req then 1 else 2) ≤
      (starEmbeddingProblem (X := X) r).stepCost φ₁ req φ₂ :=
  le_trans (centerStepCost_ge_of_start (φ₁.symm r) (φ₂.symm r) req)
    (centerStepCost_le_stepCost r φ₁ φ₂ req)

/-- Three length-2 request sequences on four distinct guest nodes `x₀, a, b, c`:
`[{a, b}, {x₀, c}]`, `[{a, b}, {a, c}]`, `[{a, b}, {b, c}]`. -/
private def threeSeq {x₀ a b c : X} (hab : a ≠ b) (hx₀c : x₀ ≠ c) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 → List (Request X)
  | 0 => [Request.mkPair hab, Request.mkPair hx₀c]
  | 1 => [Request.mkPair hab, Request.mkPair hac]
  | 2 => [Request.mkPair hab, Request.mkPair hbc]

private theorem threeSeq_opt_le_three [DecidableEq H] (r : H) (φ₀ : X ≃ H)
    {a b c : X} (hab : a ≠ b) (hx₀c : φ₀.symm r ≠ c) (hac : a ≠ c) (hbc : b ≠ c) (j : Fin 3) :
    ∃ offStates,
      (starEmbeddingProblem (X := X) r).ValidSchedule φ₀ (threeSeq hab hx₀c hac hbc j) offStates ∧
      (starEmbeddingProblem (X := X) r).scheduleCost φ₀ (threeSeq hab hx₀c hac hbc j) offStates ≤
        3 := by
  classical
  fin_cases j
  · refine ⟨liftCenterSchedule r φ₀ [φ₀.symm r, φ₀.symm r],
      validSchedule_liftCenterSchedule r φ₀ _ [φ₀.symm r, φ₀.symm r] rfl, ?_⟩
    rw [scheduleCost_liftCenterSchedule r φ₀ _ [φ₀.symm r, φ₀.symm r] rfl]
    dsimp only [threeSeq]
    rw [centerScheduleCost_cons, centerScheduleCost_cons, centerScheduleCost_nil]
    have h1 : centerStepCost (φ₀.symm r) (Request.mkPair hab) (φ₀.symm r) ≤ 2 :=
      centerStepCost_same_le_two _ _
    have h2 : centerStepCost (φ₀.symm r) (Request.mkPair hx₀c) (φ₀.symm r) = 1 :=
      centerStepCost_same_mem (φ₀.symm r) (by simp)
    omega
  · refine ⟨liftCenterSchedule r φ₀ [a, a],
      validSchedule_liftCenterSchedule r φ₀ _ [a, a] rfl, ?_⟩
    rw [scheduleCost_liftCenterSchedule r φ₀ _ [a, a] rfl]
    dsimp only [threeSeq]
    rw [centerScheduleCost_cons, centerScheduleCost_cons, centerScheduleCost_nil]
    have h1 : centerStepCost (φ₀.symm r) (Request.mkPair hab) a ≤ 2 :=
      centerStepCost_le_two_of_mem _ (by simp)
    have h2 : centerStepCost a (Request.mkPair hac) a = 1 :=
      centerStepCost_same_mem a (by simp)
    omega
  · refine ⟨liftCenterSchedule r φ₀ [b, b],
      validSchedule_liftCenterSchedule r φ₀ _ [b, b] rfl, ?_⟩
    rw [scheduleCost_liftCenterSchedule r φ₀ _ [b, b] rfl]
    dsimp only [threeSeq]
    rw [centerScheduleCost_cons, centerScheduleCost_cons, centerScheduleCost_nil]
    have h1 : centerStepCost (φ₀.symm r) (Request.mkPair hab) b ≤ 2 :=
      centerStepCost_le_two_of_mem _ (by simp)
    have h2 : centerStepCost b (Request.mkPair hbc) b = 1 :=
      centerStepCost_same_mem b (by simp)
    omega

private theorem threeSeq_center_sum_ge [DecidableEq X] {x₀ a b c : X}
    (hx₀a : x₀ ≠ a) (hx₀b : x₀ ≠ b) (hx₀c : x₀ ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x₁ : X) :
    11 ≤ 3 * centerStepCost x₀ (Request.mkPair hab) x₁ +
      ((if x₁ ∈ Request.mkPair hx₀c then 1 else 2) +
        (if x₁ ∈ Request.mkPair hac then 1 else 2) +
        (if x₁ ∈ Request.mkPair hbc then 1 else 2)) := by
  have hx₀_not : x₀ ∉ Request.mkPair hab := by simp [hx₀a, hx₀b]
  by_cases h1 : x₁ = x₀
  · subst h1
    rw [centerStepCost_same_not_mem x₁ hx₀_not]
    simp [hx₀a, hx₀b, hx₀c]
  · by_cases h2 : x₁ = a
    · subst h2
      rw [centerStepCost_ne_mem (Ne.symm h1) (by simp)]
      simp [hx₀a.symm, hab, hac]
    · by_cases h3 : x₁ = b
      · subst h3
        rw [centerStepCost_ne_mem (Ne.symm h1) (by simp)]
        simp [hx₀b.symm, hab.symm, hbc]
      · have hnot : x₁ ∉ Request.mkPair hab := by simp [h2, h3]
        rw [centerStepCost_ne_not_mem (Ne.symm h1) hnot]
        split_ifs <;> omega

private theorem exists_four_distinct [Finite X] (hcard : 4 ≤ Nat.card X) (x₀ : X) :
    ∃ a b c : X,
      x₀ ≠ a ∧ x₀ ≠ b ∧ x₀ ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have hfc : 4 ≤ Fintype.card X := by simpa [Nat.card_eq_fintype_card] using hcard
  have h1 : (Finset.univ.erase x₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨a, ha⟩ := h1
  have hx₀a : x₀ ≠ a := (Finset.mem_erase.mp ha).1.symm
  have h2 : ((Finset.univ.erase x₀).erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨b, hb⟩ := h2
  have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hx₀b : x₀ ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1.symm
  have h3 : (((Finset.univ.erase x₀).erase a).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨c, hc⟩ := h3
  have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
  have hx₀c : x₀ ≠ c :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2).1.symm
  exact ⟨a, b, c, hx₀a, hx₀b, hx₀c, hab, hac, hbc⟩

private theorem threeSeq_det_sum_ge [Finite H] [DecidableEq H] (r : H) (φ₀ : X ≃ H)
    {a b c : X} (hx₀a : φ₀.symm r ≠ a) (hx₀b : φ₀.symm r ≠ b) (hx₀c : φ₀.symm r ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (A : DetStrategy (starEmbeddingProblem (X := X) r)) :
    11 ≤ ∑ j : Fin 3, A.cost φ₀ (threeSeq hab hx₀c hac hbc j) := by
  classical
  set m₀ := A.init φ₀
  have hproj₀ : A.project m₀ = φ₀ := (A.valid_init trivial).2
  set m₁ := A.step m₀ (Request.mkPair hab)
  set φ₁ := A.project m₁
  have hcost_j : ∀ (req₂ : Request X),
      centerStepCost (φ₀.symm r) (Request.mkPair hab) (φ₁.symm r) +
          (if φ₁.symm r ∈ req₂ then 1 else 2) ≤
        A.cost φ₀ [Request.mkPair hab, req₂] := by
    intro req₂
    rw [A.cost_eq_costFrom trivial, DetStrategy.costFrom_cons, DetStrategy.costFrom_cons,
      DetStrategy.costFrom_nil, add_zero, hproj₀]
    exact Nat.add_le_add (centerStepCost_le_stepCost r φ₀ φ₁ (Request.mkPair hab))
      (stepCost_ge_of_start r φ₁ (A.project (A.step m₁ req₂)) req₂)
  rw [Fin.sum_univ_three]
  have h0 := hcost_j (Request.mkPair hx₀c)
  have h1 := hcost_j (Request.mkPair hac)
  have h2 := hcost_j (Request.mkPair hbc)
  have hsum := threeSeq_center_sum_ge hx₀a hx₀b hx₀c hab hac hbc (φ₁.symm r)
  change 11 ≤ A.cost φ₀ [Request.mkPair hab, Request.mkPair hx₀c] +
    A.cost φ₀ [Request.mkPair hab, Request.mkPair hac] +
    A.cost φ₀ [Request.mkPair hab, Request.mkPair hbc]
  omega

/-- Randomized `11/9` lower bound (`RandStrategy`, zero additive constant) for every star graph
with at least `4` hosts, proved via Yao's principle (`RandStrategy.exists_le_mul_expectedCost`). -/
theorem randomized_lower_bound_of_four [Finite X] [Finite H] [DecidableEq H] (r : H)
    (hne : Nonempty (X ≃ H)) (hcard : 4 ≤ Nat.card H)
    (μ : RandStrategy (starEmbeddingProblem (X := X) r))
    {c : ℝ≥0∞} (hc : c < 11 / 9) :
    ¬ μ.IsCompetitive c 0 := by
  intro hcomp
  obtain ⟨φ₀⟩ := hne
  have hcardX : 4 ≤ Nat.card X := by rwa [Nat.card_congr φ₀]
  obtain ⟨a, b, c_node, hx₀a, hx₀b, hx₀c, hab, hac, hbc⟩ :=
    exists_four_distinct hcardX (φ₀.symm r)
  set ν : PMF (Fin 3) := PMF.uniformOfFintype (Fin 3)
  set reqs := threeSeq hab hx₀c hac hbc
  have hg_ne : (∑' j : Fin 3, ν j * (11 / 3 : ℝ≥0∞)) ≠ ∞ := by
    rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
    exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hyao : ∀ A : DetStrategy (starEmbeddingProblem (X := X) r),
      (∑' j : Fin 3, ν j * (11 / 3 : ℝ≥0∞)) ≤
        1 * ∑' j : Fin 3, ν j * (A.cost φ₀ (reqs j) : ℝ≥0∞) := by
    intro A
    rw [one_mul, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul, tsum_fintype]
    have hν : ∀ j : Fin 3, ν j = (3 : ℝ≥0∞)⁻¹ := by
      intro j
      simp [ν, PMF.uniformOfFintype_apply]
    simp_rw [hν, ← Finset.mul_sum]
    have hsum : (11 : ℝ≥0∞) ≤ ∑ j : Fin 3, (A.cost φ₀ (reqs j) : ℝ≥0∞) := by
      exact_mod_cast threeSeq_det_sum_ge r φ₀ hx₀a hx₀b hx₀c hab hac hbc A
    rw [div_eq_mul_inv, mul_comm (11 : ℝ≥0∞) (3 : ℝ≥0∞)⁻¹]
    exact mul_le_mul_of_nonneg_left hsum zero_le
  obtain ⟨j, -, hj⟩ :=
    RandStrategy.exists_le_mul_expectedCost ν φ₀ reqs (fun _ ↦ (11 / 3 : ℝ≥0∞)) 1 hg_ne hyao μ
  rw [one_mul] at hj
  obtain ⟨offStates, hv, hoff⟩ := threeSeq_opt_le_three r φ₀ hab hx₀c hac hbc j
  have hle : (11 / 3 : ℝ≥0∞) ≤ c * (3 : ℝ≥0∞) := by
    calc (11 / 3 : ℝ≥0∞) ≤ μ.expectedCost φ₀ (reqs j) := hj
      _ ≤ c * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ (reqs j) offStates : ℝ≥0∞) + 0 :=
        hcomp φ₀ trivial (reqs j) offStates hv
      _ ≤ c * (3 : ℝ≥0∞) := by
        rw [add_zero]
        gcongr
        exact_mod_cast hoff
  have hlt : c * (3 : ℝ≥0∞) < (11 / 3 : ℝ≥0∞) := by
    have hmul : c * (3 : ℝ≥0∞) < (11 / 9 : ℝ≥0∞) * (3 : ℝ≥0∞) :=
      ENNReal.mul_lt_mul_left (a := (3 : ℝ≥0∞)) (by norm_num) (by norm_num) hc
    have heq : (11 / 9 : ℝ≥0∞) * (3 : ℝ≥0∞) = (11 / 3 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_ofNat 11, ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_ofNat 3,
        ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      norm_num
    rwa [heq] at hmul
  exact (lt_of_le_of_lt hle hlt).false

/-- Theorem 3 (`th:lb-rand`) for `RandStrategy`: no mixed randomized online algorithm can achieve
a competitive ratio strictly better than `11/9` (zero additive constant) on a star graph with
`n ≥ 10` physical hosts. -/
theorem randomized_lower_bound [Finite X] [Finite H] [DecidableEq H] (r : H)
    (hne : Nonempty (X ≃ H)) (hcard : 10 ≤ Nat.card H)
    (μ : RandStrategy (starEmbeddingProblem (X := X) r))
    {c : ℝ≥0∞} (hc : c < 11 / 9) :
    ¬ μ.IsCompetitive c 0 :=
  randomized_lower_bound_of_four r hne (by omega) μ hc

/-- Randomized `11/9` lower bound (`BehavioralStrategy`, zero additive constant) for every star
graph with at least `4` hosts. -/
theorem randomized_lower_bound_behavioral_of_four [Finite X] [Finite H] [DecidableEq H] (r : H)
    (hne : Nonempty (X ≃ H)) (hcard : 4 ≤ Nat.card H)
    (B : BehavioralStrategy (starEmbeddingProblem (X := X) r))
    {c : ℝ≥0∞} (hc : c < 11 / 9) :
    ¬ B.IsCompetitive c 0 := by
  classical
  intro hcomp
  obtain ⟨φ₀⟩ := hne
  have hcardX : 4 ≤ Nat.card X := by rwa [Nat.card_congr φ₀]
  obtain ⟨a, b, c_node, hx₀a, hx₀b, hx₀c, hab, hac, hbc⟩ :=
    exists_four_distinct hcardX (φ₀.symm r)
  set req₁ := Request.mkPair hab
  set reqs := threeSeq hab hx₀c hac hbc
  set m₀ := B.init φ₀
  have hproj₀ : B.project m₀ = φ₀ := (B.valid_init trivial).2
  have hstep2_ge : ∀ (m₁ : B.Mem) (req₂ : Request X),
      ((if (B.project m₁).symm r ∈ req₂ then (1 : ℕ) else 2) : ℝ≥0∞) ≤
        B.stepExpectedCost m₁ req₂ := by
    intro m₁ req₂
    rw [BehavioralStrategy.stepExpectedCost]
    calc ((if (B.project m₁).symm r ∈ req₂ then (1 : ℕ) else 2) : ℝ≥0∞)
        = ∑' m₂, B.step m₁ req₂ m₂ *
            ((if (B.project m₁).symm r ∈ req₂ then (1 : ℕ) else 2) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, (B.step m₁ req₂).tsum_coe, one_mul]
      _ ≤ ∑' m₂, B.step m₁ req₂ m₂ *
            ((starEmbeddingProblem (X := X) r).stepCost (B.project m₁) req₂ (B.project m₂) :
              ℝ≥0∞) := by
          refine tsum_le_tsum fun m₂ ↦ ?_
          gcongr
          exact_mod_cast stepCost_ge_of_start r (B.project m₁) (B.project m₂) req₂
  have hexp_ge : ∀ (req₂ : Request X),
      (∑' m₁, B.step m₀ req₁ m₁ *
          ((centerStepCost (φ₀.symm r) req₁ ((B.project m₁).symm r) : ℝ≥0∞) +
            ((if (B.project m₁).symm r ∈ req₂ then (1 : ℕ) else 2) : ℝ≥0∞))) ≤
        B.expectedCost φ₀ [req₁, req₂] := by
    intro req₂
    rw [BehavioralStrategy.expectedCost, BehavioralStrategy.expectedCostFrom_cons, hproj₀]
    refine tsum_le_tsum fun m₁ ↦ ?_
    gcongr
    · exact_mod_cast centerStepCost_le_stepCost r φ₀ (B.project m₁) req₁
    · rw [BehavioralStrategy.expectedCostFrom_cons_eq_add]
      simpa using le_trans (hstep2_ge m₁ req₂) le_self_add
  have hsum_ge : (11 : ℝ≥0∞) ≤ ∑ j : Fin 3, B.expectedCost φ₀ (reqs j) := by
    rw [Fin.sum_univ_three]
    change (11 : ℝ≥0∞) ≤ B.expectedCost φ₀ [req₁, Request.mkPair hx₀c] +
      B.expectedCost φ₀ [req₁, Request.mkPair hac] + B.expectedCost φ₀ [req₁, Request.mkPair hbc]
    calc (11 : ℝ≥0∞)
        = ∑' m₁, B.step m₀ req₁ m₁ * (11 : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, (B.step m₀ req₁).tsum_coe, one_mul]
      _ ≤ ∑' m₁, B.step m₀ req₁ m₁ *
            (3 * (centerStepCost (φ₀.symm r) req₁ ((B.project m₁).symm r) : ℝ≥0∞) +
              (((if (B.project m₁).symm r ∈ Request.mkPair hx₀c then (1 : ℕ) else 2) : ℝ≥0∞) +
                ((if (B.project m₁).symm r ∈ Request.mkPair hac then (1 : ℕ) else 2) : ℝ≥0∞) +
                ((if (B.project m₁).symm r ∈ Request.mkPair hbc then (1 : ℕ) else 2) : ℝ≥0∞))) := by
          refine tsum_le_tsum fun m₁ ↦ ?_
          gcongr
          exact_mod_cast threeSeq_center_sum_ge hx₀a hx₀b hx₀c hab hac hbc ((B.project m₁).symm r)
      _ = (∑' m₁, B.step m₀ req₁ m₁ *
            ((centerStepCost (φ₀.symm r) req₁ ((B.project m₁).symm r) : ℝ≥0∞) +
              ((if (B.project m₁).symm r ∈ Request.mkPair hx₀c then (1 : ℕ) else 2) : ℝ≥0∞))) +
          (∑' m₁, B.step m₀ req₁ m₁ *
            ((centerStepCost (φ₀.symm r) req₁ ((B.project m₁).symm r) : ℝ≥0∞) +
              ((if (B.project m₁).symm r ∈ Request.mkPair hac then (1 : ℕ) else 2) : ℝ≥0∞))) +
          (∑' m₁, B.step m₀ req₁ m₁ *
            ((centerStepCost (φ₀.symm r) req₁ ((B.project m₁).symm r) : ℝ≥0∞) +
              ((if (B.project m₁).symm r ∈ Request.mkPair hbc then (1 : ℕ) else 2) : ℝ≥0∞))) := by
          rw [← tsum_add, ← tsum_add]
          refine tsum_congr fun m₁ ↦ ?_
          ring
      _ ≤ B.expectedCost φ₀ [req₁, Request.mkPair hx₀c] +
          B.expectedCost φ₀ [req₁, Request.mkPair hac] +
          B.expectedCost φ₀ [req₁, Request.mkPair hbc] :=
          add_le_add (add_le_add (hexp_ge _) (hexp_ge _)) (hexp_ge _)
  have hsum_le : ∑ j : Fin 3, B.expectedCost φ₀ (reqs j) ≤ 3 * (c * 3) := by
    calc ∑ j : Fin 3, B.expectedCost φ₀ (reqs j)
        ≤ ∑ _j : Fin 3, (c * (3 : ℝ≥0∞)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          obtain ⟨offStates, hv, hoff⟩ := threeSeq_opt_le_three r φ₀ hab hx₀c hac hbc j
          calc B.expectedCost φ₀ (reqs j)
              ≤ c * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ (reqs j) offStates :
                  ℝ≥0∞) + 0 := hcomp φ₀ trivial (reqs j) offStates hv
            _ ≤ c * (3 : ℝ≥0∞) := by
              rw [add_zero]; gcongr; exact_mod_cast hoff
      _ = 3 * (c * 3) := by simp
  have hle : (11 : ℝ≥0∞) ≤ c * 9 := by
    have h1 := le_trans hsum_ge hsum_le
    have h2 : (3 : ℝ≥0∞) * (c * 3) = c * 9 := by ring
    rwa [h2] at h1
  have hlt : c * 9 < (11 : ℝ≥0∞) := by
    have hmul : c * (9 : ℝ≥0∞) < (11 / 9 : ℝ≥0∞) * (9 : ℝ≥0∞) :=
      ENNReal.mul_lt_mul_left (a := (9 : ℝ≥0∞)) (by norm_num) (by norm_num) hc
    have heq : (11 / 9 : ℝ≥0∞) * (9 : ℝ≥0∞) = (11 : ℝ≥0∞) :=
      ENNReal.div_mul_cancel (by norm_num) (by norm_num)
    rwa [heq] at hmul
  exact (lt_of_le_of_lt hle hlt).false

/-- Theorem 3 (`th:lb-rand`) for `BehavioralStrategy`: no behavioural randomized online algorithm
can achieve a competitive ratio strictly better than `11/9` (zero additive constant) on a star
graph with `n ≥ 10` physical hosts. -/
theorem randomized_lower_bound_behavioral [Finite X] [Finite H] [DecidableEq H] (r : H)
    (hne : Nonempty (X ≃ H)) (hcard : 10 ≤ Nat.card H)
    (B : BehavioralStrategy (starEmbeddingProblem (X := X) r))
    {c : ℝ≥0∞} (hc : c < 11 / 9) :
    ¬ B.IsCompetitive c 0 :=
  randomized_lower_bound_behavioral_of_four r hne (by omega) B hc

end StrictLowerBound

/-! ### Part 2: Section 4.1 Pattern 1 / Pattern 2 Markov distribution -/

section Section41Distribution

variable {X H : Type}

/-- The static deterministic online strategy that keeps the initial embedding fixed and never
performs any migration. -/
noncomputable abbrev stayPutStrategy [DecidableEq H] (r : H) :
    DetStrategy (starEmbeddingProblem (X := X) r) where
  Mem := X ≃ H
  ValidMem _ := True
  project φ := φ
  init φ₀ := φ₀
  step φ _ := φ
  valid_init _ := ⟨trivial, rfl⟩
  valid_step _ _ := ⟨trivial, trivial⟩

/-- Deterministic cost of `stayPutStrategy` on a request sequence `reqs` from initial embedding
`φ₀`: `1` on requests containing `φ₀.symm r`, `2` otherwise. -/
theorem stayPutStrategy_cost [DecidableEq H] [DecidableEq X] (r : H) (φ₀ : X ≃ H)
    (reqs : List (Request X)) :
    (stayPutStrategy (X := X) r).cost φ₀ reqs =
      (reqs.map fun req ↦ if φ₀.symm r ∈ req then 1 else 2).sum := by
  rw [(stayPutStrategy (X := X) r).cost_eq_costFrom trivial]
  induction reqs with
  | nil => simp [DetStrategy.costFrom_nil (A := stayPutStrategy r)]
  | cons req rs ih =>
    rw [DetStrategy.costFrom_cons (A := stayPutStrategy r), List.map_cons, List.sum_cons]
    have hstep : (starEmbeddingProblem (X := X) r).stepCost φ₀ req φ₀ =
        if φ₀.symm r ∈ req then 1 else 2 := by
      change starSwapDist r φ₀ φ₀ + serveCost r φ₀ req = _
      rw [starSwapDist_self, zero_add, serveCost_eq_ite]
    change (starEmbeddingProblem (X := X) r).stepCost φ₀ req φ₀ +
      (stayPutStrategy (X := X) r).costFrom φ₀ rs = _
    rw [hstep, ih]

/-- Bernoulli coin distribution on `Bool` returning `true` with probability `p ≤ 1` and `false`
with probability `1 - p`. -/
noncomputable def coinPMF (p : ℝ≥0∞) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ cond b p (1 - p)) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_tsub_cancel_of_le hp])

theorem coinPMF_apply (p : ℝ≥0∞) (hp : p ≤ 1) (b : Bool) :
    coinPMF p hp b = cond b p (1 - p) :=
  PMF.ofFintype_apply _ b

/-- Internal state of the Section 4.1 Pattern 1 / Pattern 2 Markov chain: the pivot of the most
recent pair and the set of at most `4` guest nodes appearing in the most recent pair. -/
@[ext]
structure Section41State (X : Type) where
  /-- Pivot guest node of the most recent pair. -/
  pivot : X
  /-- Set of guest nodes appearing in the most recent pair. -/
  used : Finset X
  /-- The pivot appeared in the most recent pair. -/
  pivot_mem : pivot ∈ used
  /-- At most `4` nodes appeared in the most recent pair (`3` for Pattern 1, `4` for Pattern 2). -/
  card_used_le : used.card ≤ 4

/-- Uniform distribution over ordered triples `(u, v, w)` of pairwise distinct nodes in `U`. -/
noncomputable def uniformDistinctTriple [DecidableEq X] (U : Finset X) (hU : 3 ≤ U.card) :
    PMF (X × X × X) :=
  (PMF.uniformOfFinset U (Finset.card_pos.mp (by omega))).bind fun u ↦
    if hu : u ∈ U then
      (PMF.uniformOfFinset (U.erase u) (by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega)).bind fun v ↦
        if hv : v ∈ U.erase u then
          (PMF.uniformOfFinset ((U.erase u).erase v) (by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]
            omega)).map fun w ↦ (u, v, w)
        else PMF.pure (u, v, u)
    else PMF.pure (u, u, u)

theorem uniformDistinctTriple_apply [DecidableEq X] {U : Finset X} (hU : 3 ≤ U.card) (u v w : X) :
    uniformDistinctTriple U hU (u, v, w) =
      if u ∈ U ∧ v ∈ U ∧ w ∈ U ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w then
        ((U.card : ℝ≥0∞) * ((U.card - 1 : ℕ) : ℝ≥0∞) * ((U.card - 2 : ℕ) : ℝ≥0∞))⁻¹
      else 0 := by
  unfold uniformDistinctTriple
  rw [PMF.bind_apply]
  by_cases hu : u ∈ U
  · rw [tsum_eq_single u]
    · simp only [hu, ↓reduceDIte, PMF.uniformOfFinset_apply, ↓reduceIte]
      rw [PMF.bind_apply]
      by_cases hv : v ∈ U.erase u
      · rw [tsum_eq_single v]
        · simp only [hv, ↓reduceDIte, PMF.uniformOfFinset_apply, ↓reduceIte,
            Finset.card_erase_of_mem hu]
          rw [PMF.map_apply]
          by_cases hw : w ∈ (U.erase u).erase v
          · rw [tsum_eq_single w]
            · rw [ite_eq_left rfl, PMF.uniformOfFinset_apply, ite_eq_left hw,
                Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]
              obtain ⟨hne_vw, hw1⟩ := Finset.mem_erase.mp hw
              obtain ⟨hne_uw, hwU⟩ := Finset.mem_erase.mp hw1
              obtain ⟨hne_uv, hvU⟩ := Finset.mem_erase.mp hv
              simp only [hvU, hwU, true_and]
              rw [ite_eq_left ⟨hne_uv.symm, hne_uw.symm, hne_vw.symm⟩,
                show U.card - 1 - 1 = U.card - 2 by omega]
              have hne0 : (U.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hne1 : ((U.card - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hne01 : (U.card : ℝ≥0∞) * ((U.card - 1 : ℕ) : ℝ≥0∞) ≠ 0 :=
                mul_ne_zero hne0 hne1
              have htop0 : (U.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
              have htop01 : (U.card : ℝ≥0∞) * ((U.card - 1 : ℕ) : ℝ≥0∞) ≠ ∞ :=
                ENNReal.mul_ne_top htop0 (ENNReal.natCast_ne_top _)
              rw [ENNReal.mul_inv (Or.inl hne01) (Or.inl htop01),
                ENNReal.mul_inv (Or.inl hne0) (Or.inl htop0), mul_assoc]
            · intro w' hw'; simp [Ne.symm hw']
          · have hnot : ¬ (u ∈ U ∧ v ∈ U ∧ w ∈ U ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
              rintro ⟨-, -, hwU, -, huw, hvw⟩
              exact hw (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_erase.mpr ⟨huw.symm, hwU⟩⟩)
            simp only [hu, true_and] at hnot ⊢
            rw [ite_eq_right hnot]
            refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
            rw [tsum_eq_single w (fun w' hw' ↦ by simp [Ne.symm hw']), ite_eq_left rfl,
              PMF.uniformOfFinset_apply, ite_eq_right hw]
        · intro v' hv'
          by_cases hv'm : v' ∈ U.erase u
          · simp only [hv'm, ↓reduceDIte, PMF.map_apply]
            refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun w' ↦ ?_)
            have : (u, v, w) ≠ (u, v', w') := fun heq ↦ hv' (by cases heq; rfl)
            rw [ite_eq_right this]
          · rw [PMF.uniformOfFinset_apply, ite_eq_right hv'm, zero_mul]
      · have hnot : ¬ (u ∈ U ∧ v ∈ U ∧ w ∈ U ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
          rintro ⟨-, hvU, -, huv, -, -⟩
          exact hv (Finset.mem_erase.mpr ⟨huv.symm, hvU⟩)
        simp only [hu, true_and] at hnot ⊢
        rw [ite_eq_right hnot]
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun v' ↦ ?_)
        by_cases hv'm : v' ∈ U.erase u
        · have hne : v ≠ v' := fun heq ↦ hv (heq ▸ hv'm)
          simp only [hv'm, ↓reduceDIte, PMF.map_apply]
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun w' ↦ ?_)
          have : (u, v, w) ≠ (u, v', w') := fun heq ↦ hne (by cases heq; rfl)
          rw [ite_eq_right this]
        · rw [PMF.uniformOfFinset_apply, ite_eq_right hv'm, zero_mul]
    · intro u' hu'
      by_cases hu'm : u' ∈ U
      · simp only [hu'm, ↓reduceDIte, PMF.bind_apply]
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun v' ↦ ?_)
        by_cases hv'm : v' ∈ U.erase u'
        · simp only [hv'm, ↓reduceDIte, PMF.map_apply]
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun w' ↦ ?_)
          have : (u, v, w) ≠ (u', v', w') := fun heq ↦ hu' (by cases heq; rfl)
          rw [ite_eq_right this]
        · rw [PMF.uniformOfFinset_apply, ite_eq_right hv'm, zero_mul]
      · rw [PMF.uniformOfFinset_apply, ite_eq_right hu'm, zero_mul]
  · have hnot : ¬ (u ∈ U ∧ v ∈ U ∧ w ∈ U ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) := fun h ↦ hu h.1
    rw [ite_eq_right hnot]
    refine tsum_eq_zero_iff.mpr fun u' ↦ ?_
    by_cases hu'm : u' ∈ U
    · have hne : u ≠ u' := fun heq ↦ hu (heq ▸ hu'm)
      simp only [hu'm, ↓reduceDIte, PMF.bind_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun v' ↦ ?_)
      by_cases hv'm : v' ∈ U.erase u'
      · simp only [hv'm, ↓reduceDIte, PMF.map_apply]
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun w' ↦ ?_)
        have : (u, v, w) ≠ (u', v', w') := fun heq ↦ hne (by cases heq; rfl)
        rw [ite_eq_right this]
      · rw [PMF.uniformOfFinset_apply, ite_eq_right hv'm, zero_mul]
    · rw [PMF.uniformOfFinset_apply, ite_eq_right hu'm, zero_mul]

theorem mem_support_uniformDistinctTriple [DecidableEq X] {U : Finset X} (hU : 3 ≤ U.card)
    {t : X × X × X} (ht : t ∈ (uniformDistinctTriple U hU).support) :
    t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  rcases t with ⟨u, v, w⟩
  rw [PMF.mem_support_iff, uniformDistinctTriple_apply] at ht
  by_contra hnot
  exact ht (ite_eq_right hnot)

theorem uniformDistinctTriple_tsum [DecidableEq X] (U : Finset X) (hU : 3 ≤ U.card)
    (f : X × X × X → ℝ≥0∞) :
    (∑' t, uniformDistinctTriple U hU t * f t) =
      ∑' u, PMF.uniformOfFinset U (Finset.card_pos.mp (by omega)) u *
        if hu : u ∈ U then
          ∑' v, PMF.uniformOfFinset (U.erase u) (by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) v *
            if hv : v ∈ U.erase u then
              ∑' w, PMF.uniformOfFinset ((U.erase u).erase v) (by
                  rw [← Finset.card_pos, Finset.card_erase_of_mem hv,
                    Finset.card_erase_of_mem hu]; omega) w * f (u, v, w)
            else 0
        else 0 := by
  unfold uniformDistinctTriple
  rw [Cslib.Probability.PMF.tsum_bind_mul]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : u ∈ U
  · simp only [hu, ↓reduceDIte]
    congr 1
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : v ∈ U.erase u
    · simp only [hv, ↓reduceDIte]
      congr 1
      rw [Cslib.Probability.PMF.tsum_map_mul]
    · rw [PMF.uniformOfFinset_apply, ite_eq_right hv, zero_mul, zero_mul]
  · rw [PMF.uniformOfFinset_apply, ite_eq_right hu, zero_mul, zero_mul]

private theorem uniformDistinctTriple_map_equiv [DecidableEq X] (e : X ≃ X) (U : Finset X)
    (hU : 3 ≤ U.card) :
    (uniformDistinctTriple U hU).map (fun t ↦ (e t.1, e t.2.1, e t.2.2)) =
      uniformDistinctTriple (U.map e.toEmbedding) (by simpa using hU) := by
  ext ⟨u, v, w⟩
  rw [PMF.map_apply, uniformDistinctTriple_apply]
  rw [tsum_eq_single (e.symm u, e.symm v, e.symm w)]
  · have hiff :
        (e.symm u ∈ U ∧ e.symm v ∈ U ∧ e.symm w ∈ U ∧
            e.symm u ≠ e.symm v ∧ e.symm u ≠ e.symm w ∧ e.symm v ≠ e.symm w) ↔
          (u ∈ U.map e.toEmbedding ∧ v ∈ U.map e.toEmbedding ∧ w ∈ U.map e.toEmbedding ∧
            u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
      simp [e.symm.injective.eq_iff]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, uniformDistinctTriple_apply, Finset.card_map,
      hiff]
  · intro t ht
    have hne : (u, v, w) ≠ (e t.1, e t.2.1, e t.2.2) := by
      intro heq
      apply ht
      rcases t with ⟨a, b, c⟩
      cases heq
      simp
    rw [ite_eq_right hne]

/-- Action of a guest-node bijection `e : X ≃ X` on a request `req : Request X`. -/
def mapRequest (e : X ≃ X) (req : Request X) : Request X where
  edge := req.edge.map e
  not_isDiag := by
    obtain ⟨u, v, huv, he⟩ := req.exists_pair
    rw [he]
    simp [Sym2.mk_isDiag_iff, e.injective.ne huv]

theorem mem_mapRequest (e : X ≃ X) (req : Request X) (x : X) :
    x ∈ mapRequest e req ↔ e.symm x ∈ req := by
  change x ∈ req.edge.map e ↔ e.symm x ∈ req.edge
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨e.symm x, h, e.apply_symm_apply x⟩

theorem mapRequest_mkPair (e : X ≃ X) {u v : X} (huv : u ≠ v) :
    mapRequest e (Request.mkPair huv) = Request.mkPair (e.injective.ne huv) := by
  apply Request.ext
  ext z
  have h1 : z ∈ (mapRequest e (Request.mkPair huv)).edge ↔ e.symm z ∈ Request.mkPair huv :=
    mem_mapRequest e (Request.mkPair huv) z
  rw [h1, Request.mem_mkPair, Request.edge_mkPair, Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · left; simpa using congrArg e h
    · right; simpa using congrArg e h
  · rintro (rfl | rfl) <;> simp

private def mapState (e : X ≃ X) (st : Section41State X) : Section41State X where
  pivot := e st.pivot
  used := st.used.map e.toEmbedding
  pivot_mem := Finset.mem_map.mpr ⟨st.pivot, st.pivot_mem, rfl⟩
  card_used_le := by simpa using st.card_used_le

/-- Build a single Pattern 1 or Pattern 2 pair and next state from a pattern flag and a triple of
distinct nodes outside `st.used`. -/
def mkNextPair [DecidableEq X] (st : Section41State X) (pat : Bool) (u v w : X)
    (huv : u ≠ v) (huw : u ≠ w) (hpw : st.pivot ≠ w) :
    Request X × Request X × Section41State X :=
  if pat then
    (Request.mkPair huv, Request.mkPair huw,
      ⟨u, {u, v, w}, by simp, by
        calc ({u, v, w} : Finset X).card ≤ ({v, w} : Finset X).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ ≤ 4 := by omega⟩)
  else
    (Request.mkPair huv, Request.mkPair hpw,
      ⟨st.pivot, {st.pivot, u, v, w}, by simp, by
        calc ({st.pivot, u, v, w} : Finset X).card
            ≤ ({u, v, w} : Finset X).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({v, w} : Finset X).card + 1) + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ (2 + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
          _ = 4 := rfl⟩)

@[simp]
theorem mkNextPair_true_fst [DecidableEq X] (st : Section41State X) (u v w : X)
    (huv : u ≠ v) (huw : u ≠ w) (hpw : st.pivot ≠ w) :
    (mkNextPair st true u v w huv huw hpw).1 = Request.mkPair huv := by
  rfl

@[simp]
theorem mkNextPair_true_snd_fst [DecidableEq X] (st : Section41State X) (u v w : X)
    (huv : u ≠ v) (huw : u ≠ w) (hpw : st.pivot ≠ w) :
    (mkNextPair st true u v w huv huw hpw).2.1 = Request.mkPair huw := by
  rfl

@[simp]
theorem mkNextPair_false_fst [DecidableEq X] (st : Section41State X) (u v w : X)
    (huv : u ≠ v) (huw : u ≠ w) (hpw : st.pivot ≠ w) :
    (mkNextPair st false u v w huv huw hpw).1 = Request.mkPair huv := by
  rfl

@[simp]
theorem mkNextPair_false_snd_fst [DecidableEq X] (st : Section41State X) (u v w : X)
    (huv : u ≠ v) (huw : u ≠ w) (hpw : st.pivot ≠ w) :
    (mkNextPair st false u v w huv huw hpw).2.1 = Request.mkPair hpw := by
  rfl

theorem card_univ_sdiff_used_ge [Fintype X] [DecidableEq X]
    (hcard : 7 ≤ Fintype.card X) (st : Section41State X) :
    3 ≤ (Finset.univ \ st.used).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have := st.card_used_le
  omega

private noncomputable def fallbackRequest [Fintype X] [DecidableEq X]
    (hcard : 7 ≤ Fintype.card X) : Request X :=
  have hex : ∃ u v : X, u ≠ v := by
    have h1 : (Finset.univ : Finset X).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ]; omega
    obtain ⟨u, hu⟩ := h1
    have h2 : (Finset.univ.erase u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hu, Finset.card_univ]; omega
    obtain ⟨v, hv⟩ := h2
    exact ⟨u, v, (Finset.mem_erase.mp hv).1.symm⟩
  Request.mkPair hex.choose_spec.choose_spec

/-- One-step Markov kernel of Section 4.1 (`main.tex` L611–625) generating the next pair of
requests `(σ_i, σ_{i+1})` and updated state `(pivot, used)` from previous state `st`, with Pattern
1 probability `p` and Pattern 2 probability `1 - p`. -/
noncomputable def section41Step [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X)
    (p : ℝ≥0∞) (hp : p ≤ 1) (st : Section41State X) :
    PMF (Request X × Request X × Section41State X) :=
  (uniformDistinctTriple (Finset.univ \ st.used) (card_univ_sdiff_used_ge hcard st)).bind fun t ↦
    if ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ st.pivot ≠ t.2.2 then
      (coinPMF p hp).map fun pat ↦
        mkNextPair st pat t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2
    else
      PMF.pure (fallbackRequest hcard, fallbackRequest hcard, st)

theorem section41Step_tsum [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X)
    (p : ℝ≥0∞) (hp : p ≤ 1) (st : Section41State X)
    (f : Request X × Request X × Section41State X → ℝ≥0∞) :
    (∑' s, section41Step hcard p hp st s * f s) =
      ∑' t, uniformDistinctTriple (Finset.univ \ st.used) (card_univ_sdiff_used_ge hcard st) t *
        if ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ st.pivot ≠ t.2.2 then
          p * f (mkNextPair st true t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2) +
            (1 - p) * f (mkNextPair st false t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2)
        else 0 := by
  unfold section41Step
  rw [Cslib.Probability.PMF.tsum_bind_mul]
  refine tsum_congr fun t ↦ ?_
  by_cases hmem : t ∈ (uniformDistinctTriple (Finset.univ \ st.used)
      (card_univ_sdiff_used_ge hcard st)).support
  · obtain ⟨-, -, hw, huv, huw, -⟩ := mem_support_uniformDistinctTriple _ hmem
    have hpw : st.pivot ≠ t.2.2 := fun heq ↦ (Finset.mem_sdiff.mp hw).2 (heq ▸ st.pivot_mem)
    have ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ st.pivot ≠ t.2.2 := ⟨huv, huw, hpw⟩
    congr 1
    rw [dite_eq_left ht, dite_eq_left ht, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype,
      Fintype.sum_bool, coinPMF_apply, coinPMF_apply, Bool.cond_true, Bool.cond_false]
  · rw [(PMF.apply_eq_zero_iff _ t).mpr hmem, zero_mul, zero_mul]

/-- Initial pair (Pattern 1 on all of `X`) of the Section 4.1 Markov chain. -/
private noncomputable def section41Init [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X) :
    PMF (List (Request X) × Section41State X) :=
  (uniformDistinctTriple (Finset.univ : Finset X) (by rw [Finset.card_univ]; omega)).map fun t ↦
    if ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 then
      ([Request.mkPair ht.1, Request.mkPair ht.2],
        ⟨t.1, {t.1, t.2.1, t.2.2}, by simp, by
          calc ({t.1, t.2.1, t.2.2} : Finset X).card
              ≤ ({t.2.1, t.2.2} : Finset X).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ ≤ 4 := by omega⟩)
    else ([], ⟨t.1, {t.1}, by simp, by simp⟩)

/-- Joint distribution of `(reqs, finalState)` after `T + 1` pairs in the Section 4.1 Markov
chain (`main.tex` L611–625). -/
noncomputable def section41TraceDist [Fintype X] [DecidableEq X]
    (hcard : 7 ≤ Fintype.card X) (p : ℝ≥0∞) (hp : p ≤ 1) :
    ℕ → PMF (List (Request X) × Section41State X)
  | 0 => section41Init hcard
  | T + 1 =>
    (section41TraceDist hcard p hp T).bind fun z ↦
      (section41Step hcard p hp z.2).map fun step ↦
        (z.1 ++ [step.1, step.2.1], step.2.2)

theorem section41TraceDist_succ [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X)
    (p : ℝ≥0∞) (hp : p ≤ 1) (T : ℕ) :
    section41TraceDist hcard p hp (T + 1) =
      (section41TraceDist hcard p hp T).bind fun z ↦
        (section41Step hcard p hp z.2).map fun step ↦
          (z.1 ++ [step.1, step.2.1], step.2.2) := by
  rfl

/-- The Section 4.1 Pattern 1 / Pattern 2 distribution over `(T + 1)`-pair request sequences
(`2 * (T + 1)` requests), starting with Pattern 1 and subsequently choosing Pattern 1 with
probability `p` and Pattern 2 with probability `1 - p`. -/
noncomputable def section41Dist [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X)
    (p : ℝ≥0∞) (hp : p ≤ 1) (T : ℕ) : PMF (List (Request X)) :=
  (section41TraceDist hcard p hp T).map Prod.fst

theorem section41Dist_eq_map_fst [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X)
    (p : ℝ≥0∞) (hp : p ≤ 1) (T : ℕ) :
    section41Dist hcard p hp T = (section41TraceDist hcard p hp T).map Prod.fst := by
  rfl

private theorem section41Step_map_equiv [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X)
    (p : ℝ≥0∞) (hp : p ≤ 1) (e : X ≃ X) (st : Section41State X) :
    (section41Step hcard p hp st).map
        (fun s ↦ (mapRequest e s.1, mapRequest e s.2.1, mapState e s.2.2)) =
      section41Step hcard p hp (mapState e st) := by
  unfold section41Step
  have hU_map :
      (Finset.univ \ st.used).map e.toEmbedding = Finset.univ \ (mapState e st).used := by
    ext z
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and, mapState,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      exact hx (e.injective heq ▸ hy)
    · intro hz
      refine ⟨e.symm z, fun hmem ↦ hz ⟨e.symm z, hmem, e.apply_symm_apply z⟩,
        e.apply_symm_apply z⟩
  have htrip :
      uniformDistinctTriple (Finset.univ \ (mapState e st).used)
          (card_univ_sdiff_used_ge hcard (mapState e st)) =
        (uniformDistinctTriple (Finset.univ \ st.used) (card_univ_sdiff_used_ge hcard st)).map
          (fun t ↦ (e t.1, e t.2.1, e t.2.2)) := by
    rw [uniformDistinctTriple_map_equiv]
    congr 1
    exact hU_map.symm
  rw [htrip, PMF.map_bind, PMF.bind_map]
  ext z
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun t ↦ ?_
  by_cases ht : t ∈ (uniformDistinctTriple (Finset.univ \ st.used)
      (card_univ_sdiff_used_ge hcard st)).support
  · obtain ⟨-, -, hw, huv, huw, -⟩ := mem_support_uniformDistinctTriple _ ht
    have hpw : st.pivot ≠ t.2.2 := by
      intro heq
      exact (Finset.mem_sdiff.mp hw).2 (heq ▸ st.pivot_mem)
    have hcond1 : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ st.pivot ≠ t.2.2 := ⟨huv, huw, hpw⟩
    have hcond2 : e t.1 ≠ e t.2.1 ∧ e t.1 ≠ e t.2.2 ∧ (mapState e st).pivot ≠ e t.2.2 :=
      ⟨e.injective.ne huv, e.injective.ne huw, e.injective.ne hpw⟩
    dsimp only [Function.comp_apply]
    rw [dite_eq_left hcond1, dite_eq_left hcond2]
    congr 1
    rw [PMF.map_comp]
    apply congrFun (congrArg DFunLike.coe ?_) z
    congr 1
    funext pat
    cases pat <;>
    · simp only [Function.comp_apply, mkNextPair, Bool.false_eq_true, ↓reduceIte,
        mapRequest_mkPair, mapState]
      refine Prod.ext rfl (Prod.ext rfl (Section41State.ext rfl ?_))
      ext y
      simp
  · rw [(PMF.apply_eq_zero_iff _ t).mpr ht, zero_mul, zero_mul]

private theorem section41Init_map_equiv [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X)
    (e : X ≃ X) :
    (section41Init hcard).map (fun z ↦ (z.1.map (mapRequest e), mapState e z.2)) =
      section41Init hcard := by
  unfold section41Init
  have htrip :
      (uniformDistinctTriple (Finset.univ : Finset X) (by rw [Finset.card_univ]; omega)).map
        (fun t ↦ (e t.1, e t.2.1, e t.2.2)) =
      uniformDistinctTriple (Finset.univ : Finset X) (by rw [Finset.card_univ]; omega) := by
    rw [uniformDistinctTriple_map_equiv]
    congr 1
    ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, Equiv.toEmbedding_apply]
    exact ⟨e.symm z, e.apply_symm_apply z⟩
  nth_rw 2 [← htrip]
  rw [PMF.map_comp, PMF.map_comp]
  ext z
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun t ↦ ?_
  by_cases ht : t ∈ (uniformDistinctTriple (Finset.univ : Finset X)
      (by rw [Finset.card_univ]; omega)).support
  · obtain ⟨-, -, -, huv, huw, -⟩ := mem_support_uniformDistinctTriple _ ht
    have hc1 : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 := ⟨huv, huw⟩
    have hc2 : e t.1 ≠ e t.2.1 ∧ e t.1 ≠ e t.2.2 := ⟨e.injective.ne huv, e.injective.ne huw⟩
    have heq :
        ((fun z : List (Request X) × Section41State X ↦ (z.1.map (mapRequest e), mapState e z.2)) ∘
          fun t : X × X × X ↦
            if ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 then
              ([Request.mkPair ht.1, Request.mkPair ht.2],
                ⟨t.1, {t.1, t.2.1, t.2.2}, by simp, by
                  calc ({t.1, t.2.1, t.2.2} : Finset X).card
                      ≤ ({t.2.1, t.2.2} : Finset X).card + 1 := Finset.card_insert_le _ _
                    _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
                    _ ≤ 4 := by omega⟩)
            else ([], ⟨t.1, {t.1}, by simp, by simp⟩)) t =
        ((fun t : X × X × X ↦
            if ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 then
              ([Request.mkPair ht.1, Request.mkPair ht.2],
                ⟨t.1, {t.1, t.2.1, t.2.2}, by simp, by
                  calc ({t.1, t.2.1, t.2.2} : Finset X).card
                      ≤ ({t.2.1, t.2.2} : Finset X).card + 1 := Finset.card_insert_le _ _
                    _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
                    _ ≤ 4 := by omega⟩)
            else ([], ⟨t.1, {t.1}, by simp, by simp⟩)) ∘
          fun t ↦ (e t.1, e t.2.1, e t.2.2)) t := by
      dsimp only [Function.comp_apply]
      rw [dite_eq_left hc1, dite_eq_left hc2]
      simp only [List.map_cons, List.map_nil, mapRequest_mkPair, mapState]
      refine Prod.ext rfl (Section41State.ext rfl ?_)
      ext y
      simp
    rw [heq]
  · rw [(PMF.apply_eq_zero_iff _ t).mpr ht]
    simp

private theorem section41TraceDist_map_equiv [Fintype X] [DecidableEq X]
    (hcard : 7 ≤ Fintype.card X) (p : ℝ≥0∞) (hp : p ≤ 1) (e : X ≃ X) (T : ℕ) :
    (section41TraceDist hcard p hp T).map
        (fun z ↦ (z.1.map (mapRequest e), mapState e z.2)) =
      section41TraceDist hcard p hp T := by
  induction T with
  | zero => exact section41Init_map_equiv hcard e
  | succ T ih =>
    rw [section41TraceDist_succ, PMF.map_bind]
    nth_rw 2 [← ih]
    rw [PMF.bind_map]
    congr 1
    funext z
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, ← section41Step_map_equiv hcard p hp e z.2, PMF.map_comp]
    congr 1
    funext s
    simp [Function.comp_apply, List.map_append]

/-- Permutation invariance of the Section 4.1 request-sequence distribution `section41Dist`. -/
theorem section41Dist_map_equiv [Fintype X] [DecidableEq X] (hcard : 7 ≤ Fintype.card X)
    (p : ℝ≥0∞) (hp : p ≤ 1) (e : X ≃ X) (T : ℕ) :
    (section41Dist hcard p hp T).map (List.map (mapRequest e)) = section41Dist hcard p hp T := by
  unfold section41Dist
  rw [PMF.map_comp]
  have hcomp :
      (List.map (mapRequest e) ∘ Prod.fst) =
        Prod.fst ∘ (fun z : List (Request X) × Section41State X ↦
          (z.1.map (mapRequest e), mapState e z.2)) := rfl
  rw [hcomp, ← PMF.map_comp, section41TraceDist_map_equiv]

/-- Every trajectory in the support of `section41TraceDist` has length `2 * (T + 1)` and admits an
offline center schedule ending at `st.pivot` of cost at most `3 * (T + 1)`. -/
private theorem section41TraceDist_support_off [Fintype X] [DecidableEq X]
    (hcard : 7 ≤ Fintype.card X) (p : ℝ≥0∞) (hp : p ≤ 1) (x₀ : X) (T : ℕ)
    {z : List (Request X) × Section41State X} (hz : z ∈ (section41TraceDist hcard p hp T).support) :
    z.1.length = 2 * (T + 1) ∧
      ∃ cs : List X, cs.length = z.1.length ∧ cs.getLastD x₀ = z.2.pivot ∧
        centerScheduleCost x₀ z.1 cs ≤ 3 * (T + 1) := by
  induction T generalizing z with
  | zero =>
    unfold section41TraceDist section41Init at hz
    rw [PMF.mem_support_map_iff] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨-, -, -, huv, huw, -⟩ := mem_support_uniformDistinctTriple _ ht
    have hcond : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 := ⟨huv, huw⟩
    rw [dite_eq_left hcond]
    refine ⟨rfl, [t.1, t.1], rfl, rfl, ?_⟩
    rw [centerScheduleCost_cons, centerScheduleCost_cons, centerScheduleCost_nil]
    have h1 : centerStepCost x₀ (Request.mkPair huv) t.1 ≤ 2 :=
      centerStepCost_le_two_of_mem _ (by simp)
    have h2 : centerStepCost t.1 (Request.mkPair huw) t.1 = 1 :=
      centerStepCost_same_mem t.1 (by simp)
    omega
  | succ T ih =>
    rw [section41TraceDist_succ, PMF.mem_support_bind_iff] at hz
    obtain ⟨z₀, hz₀, hstep⟩ := hz
    obtain ⟨hlen₀, cs₀, hcs₀_len, hcs₀_last, hcs₀_cost⟩ := ih hz₀
    rw [PMF.mem_support_map_iff] at hstep
    obtain ⟨s, hs, rfl⟩ := hstep
    unfold section41Step at hs
    rw [PMF.mem_support_bind_iff] at hs
    obtain ⟨t, ht, hpat⟩ := hs
    obtain ⟨-, -, hw, huv, huw, -⟩ := mem_support_uniformDistinctTriple _ ht
    have hpw : z₀.2.pivot ≠ t.2.2 := fun heq ↦ (Finset.mem_sdiff.mp hw).2 (heq ▸ z₀.2.pivot_mem)
    have hcond : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ z₀.2.pivot ≠ t.2.2 := ⟨huv, huw, hpw⟩
    rw [dite_eq_left hcond] at hpat
    rw [PMF.mem_support_map_iff] at hpat
    obtain ⟨pat, -, rfl⟩ := hpat
    cases pat with
    | true =>
      simp only [mkNextPair, ↓reduceIte]
      refine ⟨by simp [hlen₀]; omega, cs₀ ++ [t.1, t.1], by simp [hcs₀_len], by simp, ?_⟩
      rw [centerScheduleCost_append x₀ hcs₀_len, hcs₀_last, centerScheduleCost_cons,
        centerScheduleCost_cons, centerScheduleCost_nil]
      have h1 : centerStepCost z₀.2.pivot (Request.mkPair huv) t.1 ≤ 2 :=
        centerStepCost_le_two_of_mem _ (by simp)
      have h2 : centerStepCost t.1 (Request.mkPair huw) t.1 = 1 :=
        centerStepCost_same_mem t.1 (by simp)
      omega
    | false =>
      simp only [mkNextPair, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp [hlen₀]; omega, cs₀ ++ [z₀.2.pivot, z₀.2.pivot],
        by simp [hcs₀_len], by simp, ?_⟩
      rw [centerScheduleCost_append x₀ hcs₀_len, hcs₀_last, centerScheduleCost_cons,
        centerScheduleCost_cons, centerScheduleCost_nil]
      have h1 : centerStepCost z₀.2.pivot (Request.mkPair huv) z₀.2.pivot ≤ 2 :=
        centerStepCost_same_le_two _ _
      have h2 : centerStepCost z₀.2.pivot (Request.mkPair hpw) z₀.2.pivot = 1 :=
        centerStepCost_same_mem z₀.2.pivot (by simp)
      omega

/-- Every request sequence in the support of `section41Dist` has length `2 * (T + 1)` and an
offline embedding schedule of cost at most `3 * (T + 1)`. -/
theorem section41Dist_support_opt [Fintype X] [DecidableEq X] [DecidableEq H]
    (r : H) (φ₀ : X ≃ H) (hcard : 7 ≤ Fintype.card X) (p : ℝ≥0∞) (hp : p ≤ 1) (T : ℕ)
    {reqs : List (Request X)} (hreqs : reqs ∈ (section41Dist hcard p hp T).support) :
    reqs.length = 2 * (T + 1) ∧
      ∃ offStates,
        (starEmbeddingProblem (X := X) r).ValidSchedule φ₀ reqs offStates ∧
        (starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates ≤ 3 * (T + 1) := by
  unfold section41Dist at hreqs
  rw [PMF.mem_support_map_iff] at hreqs
  obtain ⟨z, hz, rfl⟩ := hreqs
  obtain ⟨hlen, cs, hcs_len, -, hcs_cost⟩ :=
    section41TraceDist_support_off hcard p hp (φ₀.symm r) T hz
  refine ⟨hlen, liftCenterSchedule r φ₀ cs,
    validSchedule_liftCenterSchedule r φ₀ z.1 cs hcs_len, ?_⟩
  rw [scheduleCost_liftCenterSchedule r φ₀ z.1 cs hcs_len]
  exact hcs_cost

/-- Exact expected cost of `stayPutStrategy` under `section41Dist`: by `Perm`-invariance of the
Section 4.1 distribution, every request has center-hit probability `2 / n`, so staying put pays
exactly `(T + 1) * (4 - 4 / n)` on `T + 1` pairs (i.e. `4 - 4 / n` per pair). -/
theorem section41_stayPut_expectedCost [Fintype X] [DecidableEq X] [DecidableEq H]
    (r : H) (φ₀ : X ≃ H) (hcard : 7 ≤ Fintype.card X) (p : ℝ≥0∞) (hp : p ≤ 1) (T : ℕ) :
    (∑' reqs, section41Dist hcard p hp T reqs *
        ((stayPutStrategy (X := X) r).cost φ₀ reqs : ℝ≥0∞)).toReal =
      ((T + 1 : ℕ) : ℝ) * (4 - 4 / (Fintype.card X : ℝ)) := by
  set ν := section41Dist hcard p hp T
  set x₀ := φ₀.symm r
  set f : X → List (Request X) → ℕ :=
    fun x reqs ↦ (reqs.map fun req ↦ if x ∈ req then 1 else 2).sum
  have hcost_eq : ∀ reqs, (stayPutStrategy (X := X) r).cost φ₀ reqs = f x₀ reqs :=
    fun reqs ↦ stayPutStrategy_cost r φ₀ reqs
  have hperm : ∀ y : X,
      (∑' reqs, ν reqs * (f y reqs : ℝ≥0∞)) = ∑' reqs, ν reqs * (f x₀ reqs : ℝ≥0∞) := by
    intro y
    set e : X ≃ X := Equiv.swap x₀ y
    have hinv : ν.map (List.map (mapRequest e)) = ν :=
      section41Dist_map_equiv hcard p hp e T
    nth_rw 1 [← hinv]
    rw [Cslib.Probability.PMF.tsum_map_mul]
    refine tsum_congr fun reqs ↦ ?_
    have hf_eq : f y (reqs.map (mapRequest e)) = f x₀ reqs := by
      change ((reqs.map (mapRequest e)).map fun req ↦ if y ∈ req then 1 else 2).sum =
        (reqs.map fun req ↦ if x₀ ∈ req then 1 else 2).sum
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro req _
      simp only [Function.comp_apply, mem_mapRequest]
      have hsymm : e.symm y = x₀ := by simp [e]
      rw [hsymm]
    rw [hf_eq]
  have hsum_f : ∀ reqs : List (Request X),
      ∑ y : X, f y reqs = reqs.length * (2 * Fintype.card X - 2) := by
    intro reqs
    induction reqs with
    | nil => simp [f]
    | cons req rs ih =>
      simp only [f, List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      have h1 : ∑ y : X, (if y ∈ req then 1 else 2) = 2 * Fintype.card X - 2 := by
        have hadd :
            (∑ y : X, (if y ∈ req then 1 else 2)) + ∑ y : X, (if y ∈ req then 1 else 0) =
              2 * Fintype.card X := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ y : X, (if y ∈ req then 1 else 2) + (if y ∈ req then 1 else 0) = 2 := by
            intro y; split_ifs <;> omega
          simp [hterm, mul_comm]
        have hcnt : (∑ y : X, (if y ∈ req then 1 else 0)) = 2 := by
          have hmem : ∀ y : X, (y ∈ req) ↔ (y ∈ req.toFinset) :=
            fun y ↦ Request.mem_toFinset.symm
          simp_rw [hmem, Finset.sum_boole, Nat.cast_id]
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact req.card_toFinset
        omega
      rw [h1, ih]
      ring
  have hsum_tsum :
      (Fintype.card X : ℝ≥0∞) * (∑' reqs, ν reqs * (f x₀ reqs : ℝ≥0∞)) =
        ((2 * (T + 1) * (2 * Fintype.card X - 2) : ℕ) : ℝ≥0∞) := by
    have hswap : ∀ (S : Finset X) (g : X → List (Request X) → ℝ≥0∞),
        (∑ y ∈ S, ∑' reqs, g y reqs) = ∑' reqs, ∑ y ∈ S, g y reqs := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp only [Finset.sum_insert ha, ih, ← tsum_add]
    calc (Fintype.card X : ℝ≥0∞) * (∑' reqs, ν reqs * (f x₀ reqs : ℝ≥0∞))
        = ∑ y : X, ∑' reqs, ν reqs * (f y reqs : ℝ≥0∞) := by
          simp_rw [hperm]
          simp
      _ = ∑' reqs, ∑ y : X, ν reqs * (f y reqs : ℝ≥0∞) := hswap Finset.univ _
      _ = ∑' reqs, ν reqs * ((2 * (T + 1) * (2 * Fintype.card X - 2) : ℕ) : ℝ≥0∞) := by
          refine tsum_congr fun reqs ↦ ?_
          by_cases hmem : reqs ∈ ν.support
          · rw [← Finset.mul_sum]
            congr 1
            have hlen : reqs.length = 2 * (T + 1) := by
              unfold ν section41Dist at hmem
              rw [PMF.mem_support_map_iff] at hmem
              obtain ⟨z, hz, rfl⟩ := hmem
              exact (section41TraceDist_support_off hcard p hp x₀ T hz).1
            rw [← Nat.cast_sum, hsum_f reqs, hlen]
          · rw [(PMF.apply_eq_zero_iff ν reqs).mpr hmem]
            simp only [zero_mul, Finset.sum_const_zero]
      _ = ((2 * (T + 1) * (2 * Fintype.card X - 2) : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
  simp_rw [hcost_eq]
  have hn_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card X by omega)
  have hne_top : (∑' reqs, ν reqs * (f x₀ reqs : ℝ≥0∞)) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))] at hsum_tsum
    exact ENNReal.natCast_ne_top _ hsum_tsum.symm
  have hreal := congrArg ENNReal.toReal hsum_tsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
  have hsub_cast : ((2 * Fintype.card X - 2 : ℕ) : ℝ) = 2 * (Fintype.card X : ℝ) - 2 := by
    have h2 : 2 ≤ 2 * Fintype.card X := by omega
    rw [Nat.cast_sub h2]
    push_cast
    ring
  rw [Nat.cast_mul, Nat.cast_mul, hsub_cast] at hreal
  push_cast at hreal
  have hdiv : (∑' reqs, ν reqs * (f x₀ reqs : ℝ≥0∞)).toReal =
      (2 * ((T + 1 : ℕ) : ℝ) * (2 * (Fintype.card X : ℝ) - 2)) / (Fintype.card X : ℝ) := by
    rw [eq_div_iff hn_pos.ne']
    push_cast
    linarith
  rw [hdiv]
  field_simp [hn_pos.ne']
  ring

/-- Explicit `Fin 10` counterexample to the Case-3 charging claim (`main.tex` L660–671) that every
pair except the first incurs expected cost at least `11/3` for `n ≥ 10` under the Section 4.1
Markov distribution with `p = 2/3`: on `Fin 10`, `stayPutStrategy` has exact expected cost
`(18 / 5) * (T + 1) < (11 / 3) * (T + 1)` on `T + 1` pairs (i.e. `18 / 5 < 11 / 3` per pair),
while the offline schedule `OFF` costs at most `3 * (T + 1)` on every trajectory in the support. -/
theorem section41_stayPut_counterexample_ten (T : ℕ) :
    let r : Fin 10 := 0
    let φ₀ : Fin 10 ≃ Fin 10 := Equiv.refl (Fin 10)
    let p : ℝ≥0∞ := 2 / 3
    have hp : p ≤ 1 := by
      change (2 / 3 : ℝ≥0∞) ≤ 1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 3,
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hcard : 7 ≤ Fintype.card (Fin 10) := by simp
    let ν := section41Dist (X := Fin 10) hcard p hp T
    (∑' reqs, ν reqs * ((stayPutStrategy (X := Fin 10) r).cost φ₀ reqs : ℝ≥0∞)).toReal =
        (18 / 5 : ℝ) * ((T + 1 : ℕ) : ℝ) ∧
      (18 / 5 : ℝ) * ((T + 1 : ℕ) : ℝ) < (11 / 3 : ℝ) * ((T + 1 : ℕ) : ℝ) ∧
      (∀ reqs ∈ ν.support,
        ∃ offStates,
          (starEmbeddingProblem (X := Fin 10) r).ValidSchedule φ₀ reqs offStates ∧
          (starEmbeddingProblem (X := Fin 10) r).scheduleCost φ₀ reqs offStates ≤ 3 * (T + 1)) := by
  intro r φ₀ p hp hcard ν
  have hexp := section41_stayPut_expectedCost r φ₀ hcard p hp T
  have h10 : (Fintype.card (Fin 10) : ℝ) = 10 := by norm_num
  rw [h10] at hexp
  have heq : (∑' reqs, ν reqs * ((stayPutStrategy (X := Fin 10) r).cost φ₀ reqs : ℝ≥0∞)).toReal =
      (18 / 5 : ℝ) * ((T + 1 : ℕ) : ℝ) := by
    rw [hexp]; ring
  have hpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  refine ⟨heq, by nlinarith, fun reqs hreqs ↦ (section41Dist_support_opt r φ₀ hcard p hp T hreqs).2⟩

end Section41Distribution

end Papers.arxiv_2605_17051
