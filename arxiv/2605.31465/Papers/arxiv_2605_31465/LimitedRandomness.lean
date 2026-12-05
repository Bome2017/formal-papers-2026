module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_31465.DecisionReduction

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Nonparametric Kiefer–Weiss Problem: Limited-Randomness Policies and Recursion

This module formalizes the limited-randomness stopping-policy hierarchy
`\mathcal{I}_{c, k}^\infty`, its optimal cost `\rho_k(z, c)` (`\eqref{eq:rho_k_def}`),
Lemma 4.1 (`\label{lm:rho_k_properties}`), deterministic FSST optimality Lemma 4.2
(`\label{lm:rho_0}`) and explicit likelihood-ratio form (`\eqref{eq:rho0_explicit}`), the
randomization gain `r_k` (`\eqref{eq:r_def}`), attainment of its supremum, and the recursive
Bellman characterization Lemma 4.3 (`\label{lm:rho_k_recursive}`, `\eqref{eq:rho_k_recursive}`)
together with continuity of `\rho_k(z, \bullet)` for `k \ge 1`, from Fauss, Poor, and Zoubir
(`arXiv:2605.31465v1`, Sections 4.1 & 6, Appendices D–E), verified under standard Lean axioms.

## Main declarations

* `HasFiniteRandomizations`, `finiteRandStoppingPolicies`: class `\mathcal{I}_{c, k}^\infty`.
* `finiteRandStoppingCost`: `\rho_k(z, c)` (`\eqref{eq:rho_k_def}`) and Lemma 4.1 properties.
* `finiteRandStoppingCost_zero`, `stoppingCost_fixedSampleStoppingPolicy_eq_prob_add`:
  Lemma 4.2 deterministic FSST reduction and `\eqref{eq:rho0_explicit}`.
* `randGain`, `supRandGain`, `exists_randGain_eq_supRandGain`: `\eqref{eq:r_def}` & attainment.
* `finiteRandStoppingCost_succ_lt_one`, `finiteRandStoppingCost_succ_one_le`,
  `continuousOn_finiteRandStoppingCost_c`: Lemma 4.3 recursion and continuity in `c \ge 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Limited-Randomness Stopping Policies `\mathcal{I}_{c, k}^\infty` -/

section LimitedRandomnessPolicies

section
variable {X : Type*} [MeasurableSpace X]

/-- A stopping policy `ψ` uses at most `k` randomizations if along every trajectory `x`, at
most `k` reachable stages `t` (`0 < survivalProb ψ t x`) have `ψ.prob t (seqPrefix t x) ∈ (0, 1)`.
-/
def HasFiniteRandomizations (ψ : StoppingPolicy X) (k : ℕ) : Prop :=
  ∀ (x : ℕ → X) (N : ℕ), ((Finset.range N).filter (fun t ↦
    0 < survivalProb ψ t x ∧ ψ.prob t (seqPrefix t x) ∈ Set.Ioo (0 : ℝ) 1)).card ≤ k

/-- Definitional unfolding of `HasFiniteRandomizations`. -/
theorem hasFiniteRandomizations_def (ψ : StoppingPolicy X) (k : ℕ) :
    HasFiniteRandomizations ψ k ↔ ∀ (x : ℕ → X) (N : ℕ), ((Finset.range N).filter (fun t ↦
      0 < survivalProb ψ t x ∧ ψ.prob t (seqPrefix t x) ∈ Set.Ioo (0 : ℝ) 1)).card ≤ k :=
  Iff.rfl

@[simp, grind =]
theorem hasFiniteRandomizations_iff (ψ : StoppingPolicy X) (k : ℕ) :
    HasFiniteRandomizations ψ k ↔ ∀ (x : ℕ → X) (N : ℕ), ((Finset.range N).filter (fun t ↦
      0 < survivalProb ψ t x ∧ ψ.prob t (seqPrefix t x) ∈ Set.Ioo (0 : ℝ) 1)).card ≤ k :=
  Iff.rfl

/-- Monotonicity of `HasFiniteRandomizations` in the randomization budget `k`. -/
theorem hasFiniteRandomizations_mono {ψ : StoppingPolicy X} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hψ : HasFiniteRandomizations ψ k₁) : HasFiniteRandomizations ψ k₂ :=
  fun x N ↦ (hψ x N).trans hk

/-- Deterministic fixed-sample-size policies use `0` randomizations. -/
theorem hasFiniteRandomizations_fixedSampleStoppingPolicy (N : ℕ) :
    HasFiniteRandomizations (fixedSampleStoppingPolicy X N) 0 := fun x M ↦ by
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro t _ ⟨_, h0, h1⟩
  rw [fixedSampleStoppingPolicy_prob] at h0 h1; split_ifs at h0 h1 <;> linarith

/-- Truncating any stopping policy at horizon `K` leaves at most `K` randomizations. -/
theorem hasFiniteRandomizations_truncateStoppingPolicy (ψ : StoppingPolicy X) (K : ℕ) :
    HasFiniteRandomizations (truncateStoppingPolicy ψ K) K := fun x M ↦ by
  refine (Finset.card_le_card (t := Finset.range K) fun t ht ↦ Finset.mem_range.mpr ?_).trans
    (by simp)
  by_contra hK; have hp := (Finset.mem_filter.mp ht).2.2
  rw [truncateStoppingPolicy_prob,
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_of_not_lt hK) h] at hp
  exact lt_irrefl 1 hp.2

private lemma card_randStages_shift_le {ψ : StoppingPolicy X} (x₀ : X) (x : ℕ → X) (N : ℕ)
    (h1 : ψ.prob 0 Fin.elim0 < 1) :
    ((Finset.range N).filter (fun t ↦ 0 < survivalProb (shiftStoppingPolicy ψ x₀) t x ∧
      (shiftStoppingPolicy ψ x₀).prob t (seqPrefix t x) ∈ Set.Ioo (0 : ℝ) 1)).card +
      (if ψ.prob 0 Fin.elim0 = 0 then 0 else 1) ≤
    ((Finset.range (N + 1)).filter (fun t ↦ 0 < survivalProb ψ t (consSeq x₀ x) ∧
      ψ.prob t (seqPrefix t (consSeq x₀ x)) ∈ Set.Ioo (0 : ℝ) 1)).card := by
  let S := (Finset.range N).filter (fun t ↦ 0 < survivalProb (shiftStoppingPolicy ψ x₀) t x ∧
    (shiftStoppingPolicy ψ x₀).prob t (seqPrefix t x) ∈ Set.Ioo (0 : ℝ) 1)
  let T := (Finset.range (N + 1)).filter (fun t ↦ 0 < survivalProb ψ t (consSeq x₀ x) ∧
    ψ.prob t (seqPrefix t (consSeq x₀ x)) ∈ Set.Ioo (0 : ℝ) 1)
  have hsub : S.image Nat.succ ⊆ T := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rw [Finset.mem_filter] at ht; rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_lt_succ (Finset.mem_range.mp ht.1), ?_, ?_⟩
    · rw [survivalProb_succ_eq_mul_shift, seqPrefix_zero_eq, consSeq_zero, tailSeq_consSeq]
      exact mul_pos (sub_pos.mpr h1) ht.2.1
    · have hpr := ht.2.2; rw [shiftStoppingPolicy_prob, ← tailSeq_consSeq x₀ x] at hpr
      have hpre := seqPrefix_succ_eq_cons t (consSeq x₀ x)
      rw [consSeq_zero] at hpre; rwa [← hpre] at hpr
  by_cases h0 : ψ.prob 0 Fin.elim0 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, add_zero,
      ← Finset.card_image_of_injective S Nat.succ_injective]; exact Finset.card_le_card hsub
  · have h0T : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), by
      simp [lt_of_le_of_ne (ψ.prob_nonneg 0 Fin.elim0) (Ne.symm h0), h1]⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ← Finset.card_image_of_injective S
      Nat.succ_injective, ← Finset.card_insert_of_notMem (a := 0) (by simp)]
    exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0T, hsub⟩)

/-- If `ψ.prob 0 Fin.elim0 = 0`, shifting `ψ` by `x₀` preserves `HasFiniteRandomizations ψ k`. -/
theorem hasFiniteRandomizations_shiftStoppingPolicy_of_prob_zero {ψ : StoppingPolicy X} {k : ℕ}
    (h0 : ψ.prob 0 Fin.elim0 = 0) (hψ : HasFiniteRandomizations ψ k) (x₀ : X) :
    HasFiniteRandomizations (shiftStoppingPolicy ψ x₀) k := fun x N ↦ by
  have hle := card_randStages_shift_le x₀ x N (by rw [h0]; exact zero_lt_one)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, add_zero] at hle
  exact hle.trans (hψ (consSeq x₀ x) (N + 1))

/-- If `ψ.prob 0 Fin.elim0 ∈ (0, 1)`, shifting `ψ` by `x₀` uses at most `k` randomizations
whenever `ψ` uses at most `k + 1`. -/
theorem hasFiniteRandomizations_shiftStoppingPolicy_of_prob_mem_Ioo {ψ : StoppingPolicy X}
    {k : ℕ} (h0 : ψ.prob 0 Fin.elim0 ∈ Set.Ioo (0 : ℝ) 1)
    (hψ : HasFiniteRandomizations ψ (k + 1)) (x₀ : X) :
    HasFiniteRandomizations (shiftStoppingPolicy ψ x₀) k := fun x N ↦ by
  have hle := card_randStages_shift_le x₀ x N h0.2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0.1.ne'] at hle
  exact Nat.le_of_add_le_add_right (hle.trans (hψ (consSeq x₀ x) (N + 1)))

private lemma card_randStages_cons_erase_zero_le {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Φ : X → StoppingPolicy X)
    (hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u)))
    (x : ℕ → X) (N : ℕ) :
    (((Finset.range N).filter (fun t ↦ 0 < survivalProb (consStoppingPolicy η hη Φ hΦ) t x ∧
      (consStoppingPolicy η hη Φ hΦ).prob t (seqPrefix t x) ∈ Set.Ioo (0 : ℝ) 1)).erase 0).card ≤
    ((Finset.range N).filter (fun t ↦ 0 < survivalProb (Φ (x 0)) t (tailSeq x) ∧
      (Φ (x 0)).prob t (seqPrefix t (tailSeq x)) ∈ Set.Ioo (0 : ℝ) 1)).card := by
  refine (Finset.card_le_card (t := ((Finset.range N).filter (fun t ↦
    0 < survivalProb (Φ (x 0)) t (tailSeq x) ∧
      (Φ (x 0)).prob t (seqPrefix t (tailSeq x)) ∈ Set.Ioo (0 : ℝ) 1)).image Nat.succ)
    fun t ht ↦ ?_).trans Finset.card_image_le
  rcases Finset.mem_erase.mp ht with ⟨ht0, htS⟩; rw [Finset.mem_filter] at htS
  cases t with
  | zero => exact absurd rfl ht0
  | succ n =>
    refine Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp htS.1)), ?_, ?_⟩, rfl⟩
    · have hsurv := htS.2.1
      rw [survivalProb_succ_eq_mul_shift, seqPrefix_zero_eq, consStoppingPolicy_prob_zero,
        shiftStoppingPolicy_consStoppingPolicy] at hsurv
      exact (mul_pos_iff.mp hsurv).elim (fun h ↦ h.2)
        (fun h ↦ absurd h.1 (not_lt.mpr (sub_nonneg.mpr hη.2)))
    · have hpr := htS.2.2
      rwa [seqPrefix_succ_eq_cons, ← shiftStoppingPolicy_prob,
        shiftStoppingPolicy_consStoppingPolicy] at hpr

/-- Prepending immediate deterministic stopping `η = 1` gives `0` randomizations. -/
theorem hasFiniteRandomizations_consStoppingPolicy_one (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (Φ : X → StoppingPolicy X)
    (hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u))) :
    HasFiniteRandomizations (consStoppingPolicy 1 h1 Φ hΦ) 0 := fun x N ↦ by
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro (t | n) _ ⟨hsurv, hpr⟩
  · rw [seqPrefix_zero_eq, consStoppingPolicy_prob_zero] at hpr; exact lt_irrefl 1 hpr.2
  · rw [survivalProb_succ_eq_mul_shift, seqPrefix_zero_eq, consStoppingPolicy_prob_zero,
      sub_self, zero_mul] at hsurv; exact lt_irrefl 0 hsurv

/-- Prepending deterministic continuation `η = 0` to `k`-randomized policies preserves `k`. -/
theorem hasFiniteRandomizations_consStoppingPolicy_zero (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (Φ : X → StoppingPolicy X)
    (hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u)))
    {k : ℕ} (hk : ∀ x₀, HasFiniteRandomizations (Φ x₀) k) :
    HasFiniteRandomizations (consStoppingPolicy 0 h0 Φ hΦ) k := fun x N ↦ by
  have h0n : 0 ∉ (Finset.range N).filter (fun t ↦
      0 < survivalProb (consStoppingPolicy 0 h0 Φ hΦ) t x ∧
        (consStoppingPolicy 0 h0 Φ hΦ).prob t (seqPrefix t x) ∈ Set.Ioo (0 : ℝ) 1) := by
    simp [seqPrefix_zero_eq, consStoppingPolicy_prob_zero]
  rw [← Finset.erase_eq_self.mpr h0n]
  exact (card_randStages_cons_erase_zero_le h0 Φ hΦ x N).trans (hk (x 0) (tailSeq x) N)

/-- Prepending any `η ∈ [0, 1]` to `k`-randomized policies gives at most `k + 1`
randomizations. -/
theorem hasFiniteRandomizations_consStoppingPolicy {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Φ : X → StoppingPolicy X)
    (hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u)))
    {k : ℕ} (hk : ∀ x₀, HasFiniteRandomizations (Φ x₀) k) :
    HasFiniteRandomizations (consStoppingPolicy η hη Φ hΦ) (k + 1) := fun x N ↦ by
  let S := (Finset.range N).filter (fun t ↦
    0 < survivalProb (consStoppingPolicy η hη Φ hΦ) t x ∧
      (consStoppingPolicy η hη Φ hΦ).prob t (seqPrefix t x) ∈ Set.Ioo (0 : ℝ) 1)
  have hS : S.card ≤ (S.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ S
    · rw [Finset.card_erase_of_mem h0, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0⟩)]
    · rw [Finset.erase_eq_self.mpr h0]; exact Nat.le_succ _
  exact hS.trans (Nat.add_le_add_right ((card_randStages_cons_erase_zero_le hη Φ hΦ x N).trans
    (hk (x 0) (tailSeq x) N)) 1)

end

/-- Limited-randomness stopping-policy class `\mathcal{I}_{c, k}^\infty`. -/
def finiteRandStoppingPolicies (X : Type*) [MeasurableSpace X] (c : ℝ) (k : ℕ) :
    Set (StoppingPolicy X) :=
  {ψ ∈ feasibleStoppingPolicies X c | HasFiniteRandomizations ψ k}

/-- Definitional unfolding of `finiteRandStoppingPolicies`. -/
theorem finiteRandStoppingPolicies_def (X : Type*) [MeasurableSpace X] (c : ℝ) (k : ℕ) :
    finiteRandStoppingPolicies X c k =
      {ψ ∈ feasibleStoppingPolicies X c | HasFiniteRandomizations ψ k} := by rfl

section
variable {X : Type*} [MeasurableSpace X]

@[simp, grind =]
theorem mem_finiteRandStoppingPolicies_iff {c : ℝ} {k : ℕ} {ψ : StoppingPolicy X} :
    ψ ∈ finiteRandStoppingPolicies X c k ↔
      ψ ∈ feasibleStoppingPolicies X c ∧ HasFiniteRandomizations ψ k := Iff.rfl

/-- Every policy in `finiteRandStoppingPolicies X c k` lies in `feasibleStoppingPolicies X c`. -/
theorem finiteRandStoppingPolicies_subset_feasibleStoppingPolicies (c : ℝ) (k : ℕ) :
    finiteRandStoppingPolicies X c k ⊆ feasibleStoppingPolicies X c := fun _ hψ ↦ hψ.1

/-- Monotonicity of `finiteRandStoppingPolicies X c k` in sample budget `c`. -/
theorem finiteRandStoppingPolicies_mono_c {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (k : ℕ) :
    finiteRandStoppingPolicies X c₁ k ⊆ finiteRandStoppingPolicies X c₂ k :=
  fun _ hψ ↦ ⟨feasibleStoppingPolicies_mono hc hψ.1, hψ.2⟩

/-- Monotonicity of `finiteRandStoppingPolicies X c k` in randomization budget `k`. -/
theorem finiteRandStoppingPolicies_mono_k (c : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    finiteRandStoppingPolicies X c k₁ ⊆ finiteRandStoppingPolicies X c k₂ :=
  fun _ hψ ↦ ⟨hψ.1, hasFiniteRandomizations_mono hk hψ.2⟩

/-- Deterministic fixed-sample policy belongs to `finiteRandStoppingPolicies X c 0` whenever
`(N : ℝ) ≤ c`. -/
theorem fixedSampleStoppingPolicy_mem_finiteRandStoppingPolicies {N : ℕ} {c : ℝ}
    (hNc : (N : ℝ) ≤ c) : fixedSampleStoppingPolicy X N ∈ finiteRandStoppingPolicies X c 0 :=
  ⟨fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies hNc,
    hasFiniteRandomizations_fixedSampleStoppingPolicy N⟩

/-- Truncating a feasible policy at horizon `K` yields a policy in
`finiteRandStoppingPolicies X c K`. -/
theorem truncateStoppingPolicy_mem_finiteRandStoppingPolicies {ψ : StoppingPolicy X} {c : ℝ}
    (hψ : ψ ∈ feasibleStoppingPolicies X c) (K : ℕ) :
    truncateStoppingPolicy ψ K ∈ finiteRandStoppingPolicies X c K :=
  ⟨truncateStoppingPolicy_mem_feasibleStoppingPolicies hψ K,
    hasFiniteRandomizations_truncateStoppingPolicy ψ K⟩

private lemma fixedSample_zero_mem_finiteRandStoppingPolicies (c : ℝ) (k : ℕ) :
    fixedSampleStoppingPolicy X 0 ∈ finiteRandStoppingPolicies X c k :=
  finiteRandStoppingPolicies_mono_k c (Nat.zero_le k)
    ⟨by rw [mem_feasibleStoppingPolicies_iff]; intro x; simp,
      hasFiniteRandomizations_fixedSampleStoppingPolicy 0⟩

/-- For every `c : ℝ` and `k : ℕ`, `finiteRandStoppingPolicies X c k` is nonempty. -/
theorem nonempty_finiteRandStoppingPolicies (c : ℝ) (k : ℕ) :
    (finiteRandStoppingPolicies X c k).Nonempty :=
  ⟨fixedSampleStoppingPolicy X 0, fixedSample_zero_mem_finiteRandStoppingPolicies c k⟩

end

end LimitedRandomnessPolicies

/-! ### 2. Limited-Randomness Optimal Cost `\rho_k(z, c)` (Lemma 4.1) -/

section FiniteRandStoppingCost

variable {X : Type*} [MeasurableSpace X]

/-- Limited-randomness optimal cost `\rho_k(z, c)` defined in `\eqref{eq:rho_k_def}`. -/
noncomputable def finiteRandStoppingCost (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) : ℝ :=
  sInf ((fun ψ ↦ stoppingCost P₀ P₁ z ψ) '' finiteRandStoppingPolicies X c k)

/-- Definitional unfolding of `finiteRandStoppingCost`. -/
theorem finiteRandStoppingCost_def (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) :
    finiteRandStoppingCost P₀ P₁ z c k =
      sInf ((fun ψ ↦ stoppingCost P₀ P₁ z ψ) '' finiteRandStoppingPolicies X c k) := by rfl

private lemma bddBelow_finiteRandStoppingCost_image (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z)
    (c : ℝ) (k : ℕ) :
    BddBelow ((fun ψ ↦ stoppingCost P₀ P₁ z ψ) '' finiteRandStoppingPolicies X c k) :=
  ⟨0, fun _ ⟨ψ, _, hψ⟩ ↦ hψ ▸ stoppingCost_nonneg P₀ P₁ hz ψ⟩

/-- Nonnegativity `0 ≤ finiteRandStoppingCost P₀ P₁ z c k` for `0 ≤ z`. -/
theorem finiteRandStoppingCost_nonneg (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z) (c : ℝ)
    (k : ℕ) : 0 ≤ finiteRandStoppingCost P₀ P₁ z c k :=
  Real.sInf_nonneg fun _ ⟨ψ, _, hψ⟩ ↦ hψ ▸ stoppingCost_nonneg P₀ P₁ hz ψ

/-- `finiteRandStoppingCost` is bounded above by `stoppingCost` of any policy in
`finiteRandStoppingPolicies X c k`. -/
theorem finiteRandStoppingCost_le_stoppingCost (P₀ P₁ : Measure X) {z c : ℝ} (hz : 0 ≤ z)
    {k : ℕ} {ψ : StoppingPolicy X} (hψ : ψ ∈ finiteRandStoppingPolicies X c k) :
    finiteRandStoppingCost P₀ P₁ z c k ≤ stoppingCost P₀ P₁ z ψ :=
  csInf_le (bddBelow_finiteRandStoppingCost_image P₀ P₁ hz c k) ⟨ψ, hψ, rfl⟩

/-- Upper bound `finiteRandStoppingCost P₀ P₁ z c k ≤ 1` for `0 ≤ z`. -/
theorem finiteRandStoppingCost_le_one (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (c : ℝ) (k : ℕ) : finiteRandStoppingCost P₀ P₁ z c k ≤ 1 :=
  let ⟨_, hψ⟩ := nonempty_finiteRandStoppingPolicies (X := X) c k
  (finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz hψ).trans (stoppingCost_le_one P₀ P₁ hz _)

/-- Lemma 4.1(3): `finiteRandStoppingCost P₀ P₁ z c k ≤ kwCap z` for `0 ≤ z`. -/
theorem finiteRandStoppingCost_le_kwCap (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) (c : ℝ) (k : ℕ) : finiteRandStoppingCost P₀ P₁ z c k ≤ kwCap z :=
  (finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz
    (fixedSample_zero_mem_finiteRandStoppingPolicies c k)).trans_eq
    (stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ z
      (by rw [mem_feasibleStoppingPolicies_iff]; intro x; simp))

/-- For `c ≤ 0`, `finiteRandStoppingCost P₀ P₁ z c k = kwCap z`. -/
theorem finiteRandStoppingCost_of_nonpos_right (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    (z : ℝ) {c : ℝ} (hc : c ≤ 0) (k : ℕ) :
    finiteRandStoppingCost P₀ P₁ z c k = kwCap z := by
  have hsub : finiteRandStoppingPolicies X c k ⊆ feasibleStoppingPolicies X 0 :=
    fun _ hψ ↦ feasibleStoppingPolicies_mono hc hψ.1
  have h0 := fixedSample_zero_mem_finiteRandStoppingPolicies (X := X) c k
  rw [finiteRandStoppingCost_def]
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ((nonempty_finiteRandStoppingPolicies (X := X) c k).image _)
    (fun _ ⟨ψ, hψ, h⟩ ↦ h ▸ (stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero
      P₀ P₁ z (hsub hψ)).ge)
    fun w hw ↦ ⟨stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X 0), ⟨_, h0, rfl⟩,
      (stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ z (hsub h0)).symm ▸ hw⟩

/-- Boundary value `\rho_k(z, 0) = g(z)`. -/
theorem finiteRandStoppingCost_zero_right (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    (z : ℝ) (k : ℕ) : finiteRandStoppingCost P₀ P₁ z 0 k = kwCap z :=
  finiteRandStoppingCost_of_nonpos_right P₀ P₁ z le_rfl k

/-- Lemma 4.1(1a): `finiteRandStoppingCost P₀ P₁ · c k` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_finiteRandStoppingCost_z (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    (c : ℝ) (k : ℕ) : MonotoneOn (fun z ↦ finiteRandStoppingCost P₀ P₁ z c k) (Set.Ici 0) :=
  fun _ hz₁ _ hz₂ hle ↦ by
    dsimp only; nth_rw 2 [finiteRandStoppingCost_def]
    refine le_csInf ((nonempty_finiteRandStoppingPolicies (X := X) c k).image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz₁ hψ).trans
      (monotoneOn_stoppingCost P₀ P₁ ψ hz₁ hz₂ hle)

/-- Lemma 4.1(1b): `finiteRandStoppingCost P₀ P₁ · c k` is concave on `[0, ∞)`. -/
theorem concaveOn_finiteRandStoppingCost_z (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    (c : ℝ) (k : ℕ) : ConcaveOn ℝ (Set.Ici 0) (fun z ↦ finiteRandStoppingCost P₀ P₁ z c k) :=
  ⟨convex_Ici 0, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    dsimp only; simp only [smul_eq_mul]; nth_rw 3 [finiteRandStoppingCost_def]
    refine le_csInf ((nonempty_finiteRandStoppingPolicies (X := X) c k).image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have hconc := (concaveOn_stoppingCost P₀ P₁ ψ).2 hz₁ hz₂ ha hb hab
    simp only [smul_eq_mul] at hconc
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz₁ hψ) ha)
      (mul_le_mul_of_nonneg_left (finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz₂ hψ) hb)).trans
      hconc⟩

/-- Under `P₁ ≪ P₀`, `finiteRandStoppingCost P₀ P₁ · c k` is `1`-Lipschitz on `[0, ∞)`. -/
theorem abs_finiteRandStoppingCost_sub_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (c : ℝ) (k : ℕ) :
    |finiteRandStoppingCost P₀ P₁ z₁ c k - finiteRandStoppingCost P₀ P₁ z₂ c k| ≤ |z₁ - z₂| := by
  have hhalf : ∀ {w₁ w₂ : ℝ}, 0 ≤ w₁ → 0 ≤ w₂ →
      finiteRandStoppingCost P₀ P₁ w₁ c k - finiteRandStoppingCost P₀ P₁ w₂ c k ≤ |w₁ - w₂| := by
    intro w₁ w₂ hw₁ hw₂; rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    nth_rw 2 [finiteRandStoppingCost_def]
    refine le_csInf ((nonempty_finiteRandStoppingPolicies (X := X) c k).image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    linarith [finiteRandStoppingCost_le_stoppingCost P₀ P₁ hw₁ hψ,
      (le_abs_self _).trans (abs_stoppingCost_sub_stoppingCost_le hP hw₁ hw₂ ψ)]
  exact abs_le.mpr ⟨by linarith [hhalf hz₂ hz₁, abs_sub_comm z₂ z₁], hhalf hz₁ hz₂⟩

/-- Continuity of `z ↦ finiteRandStoppingCost P₀ P₁ z c k` on `[0, ∞)` when `P₁ ≪ P₀`. -/
theorem continuousOn_finiteRandStoppingCost_z {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (c : ℝ) (k : ℕ) :
    ContinuousOn (fun z ↦ finiteRandStoppingCost P₀ P₁ z c k) (Set.Ici 0) :=
  Metric.continuousOn_iff.mpr fun z hz ε hε ↦ ⟨ε, hε, fun _ hw hzw ↦ by
    rw [Real.dist_eq] at hzw ⊢
    exact (abs_finiteRandStoppingCost_sub_le hP hw hz c k).trans_lt hzw⟩

/-- Lemma 4.1(2a): `finiteRandStoppingCost P₀ P₁ z · k` is antitone in sample budget `c`. -/
theorem antitone_finiteRandStoppingCost_c (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    Antitone (fun c ↦ finiteRandStoppingCost P₀ P₁ z c k) := fun _ _ hc ↦ by
  dsimp only; rw [finiteRandStoppingCost_def, finiteRandStoppingCost_def]
  exact csInf_le_csInf (bddBelow_finiteRandStoppingCost_image P₀ P₁ hz _ k)
    ((nonempty_finiteRandStoppingPolicies (X := X) _ k).image _)
    (Set.image_mono (finiteRandStoppingPolicies_mono_c hc k))

/-- Lemma 4.1(2b): `finiteRandStoppingCost P₀ P₁ z c ·` is antitone in randomization budget `k`.
-/
theorem antitone_finiteRandStoppingCost_k (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    Antitone (fun k ↦ finiteRandStoppingCost P₀ P₁ z c k) := fun _ _ hk ↦ by
  dsimp only; rw [finiteRandStoppingCost_def, finiteRandStoppingCost_def]
  exact csInf_le_csInf (bddBelow_finiteRandStoppingCost_image P₀ P₁ hz c _)
    ((nonempty_finiteRandStoppingPolicies (X := X) c _).image _)
    (Set.image_mono (finiteRandStoppingPolicies_mono_k c hk))

/-- Every limited-randomness cost dominates the unconstrained minimal stopping cost. -/
theorem minimalStoppingCost_le_finiteRandStoppingCost (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z)
    (c : ℝ) (k : ℕ) : minimalStoppingCost P₀ P₁ z c ≤ finiteRandStoppingCost P₀ P₁ z c k := by
  rw [minimalStoppingCost_def, finiteRandStoppingCost_def]
  exact csInf_le_csInf ⟨0, fun _ ⟨ψ, _, h⟩ ↦ h ▸ stoppingCost_nonneg P₀ P₁ hz ψ⟩
    ((nonempty_finiteRandStoppingPolicies (X := X) c k).image _)
    (Set.image_mono (finiteRandStoppingPolicies_subset_feasibleStoppingPolicies c k))

end FiniteRandStoppingCost

/-! ### 3. Deterministic Case `k = 0`: Lemma 4.2 and Eq. (24) -/

section DeterministicCase

variable {X : Type*} [MeasurableSpace X]

private lemma nonempty_of_isProbabilityMeasure (P : Measure X) [IsProbabilityMeasure P] :
    Nonempty X := by
  by_contra hne; rw [not_nonempty_iff] at hne
  have hu := measure_univ (μ := P); rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at hu
  exact zero_ne_one hu

/-- Along any `ψ` with `HasFiniteRandomizations ψ 0`, every survival probability is `0` or `1`.
-/
theorem survivalProb_eq_zero_or_one_of_hasFiniteRandomizations_zero {ψ : StoppingPolicy X}
    (hψ : HasFiniteRandomizations ψ 0) (x : ℕ → X) (t : ℕ) :
    survivalProb ψ t x = 0 ∨ survivalProb ψ t x = 1 := by
  induction t with
  | zero => exact Or.inr (survivalProb_zero ψ x)
  | succ t ih =>
    rcases ih with ht0 | ht1
    · left; rw [survivalProb_succ, ht0, zero_mul]
    · have hcard := hψ x (t + 1)
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      have hmem := ψ.prob_mem_Icc t (seqPrefix t x)
      have h01 : ψ.prob t (seqPrefix t x) = 0 ∨ ψ.prob t (seqPrefix t x) = 1 := by
        by_contra hne; push Not at hne
        exact hcard (Finset.mem_range.mpr (Nat.lt_succ_self t)) ⟨by linarith,
          ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne.1), lt_of_le_of_ne hmem.2 hne.2⟩⟩
      rcases h01 with hp | hp <;> [right; left] <;> simp [survivalProb_succ, ht1, hp]

/-- Every deterministic feasible policy `ψ ∈ finiteRandStoppingPolicies X c 0` (`c ≥ 0`) stops
almost surely by stage `⌊c⌋₊ + 1`. -/
theorem survivalProb_eq_zero_of_mem_finiteRandStoppingPolicies_zero {ψ : StoppingPolicy X}
    {c : ℝ} (hψ : ψ ∈ finiteRandStoppingPolicies X c 0) (hc : 0 ≤ c) (x : ℕ → X) :
    survivalProb ψ (⌊c⌋₊ + 1) x = 0 := by
  have hle := survivalProb_le_div_of_condExpectedSampleSize_le hc (Nat.succ_pos ⌊c⌋₊)
    (mem_feasibleStoppingPolicies_iff.mp hψ.1 x)
  have hlt : c / ((⌊c⌋₊ + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast Nat.succ_pos ⌊c⌋₊)]; push_cast; exact Nat.lt_floor_add_one c
  exact (survivalProb_eq_zero_or_one_of_hasFiniteRandomizations_zero hψ.2 x
    (⌊c⌋₊ + 1)).resolve_right fun h1 ↦ by linarith

private lemma integrable_stoppingCost_shift (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    {z : ℝ} (hz : 0 ≤ z) {ψ : StoppingPolicy X} (h1 : ψ.prob 0 Fin.elim0 ≠ 1) :
    Integrable (fun x₀ ↦ stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀)
      (shiftStoppingPolicy ψ x₀)) P₀ := by
  let F : StoppingPolicy X → ℝ → (ℕ → X) → ℝ := fun φ w x ↦
    ∑' t : ℕ, kwCap (w * seqLR P₀ P₁ t x) * stopMass φ t x
  have hmeas_F : ∀ φ w, Measurable (F φ w) := fun φ w ↦ Measurable.tsum fun t ↦
    (measurable_kwCap.comp (measurable_const.mul (measurable_seqLR P₀ P₁ t))).mul
      (measurable_stopMass φ t)
  have hsumm : ∀ φ {w} (_ : 0 ≤ w) x,
      Summable (fun t : ℕ ↦ kwCap (w * seqLR P₀ P₁ t x) * stopMass φ t x) := fun φ {_} hw x ↦
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hw
      (seqLR_nonneg P₀ P₁ t x))) (stopMass_nonneg φ t x))
      (fun t ↦ mul_le_of_le_one_left (stopMass_nonneg φ t x) (kwCap_le_one _))
      (summable_stopMass φ x)
  have hIcc : ∀ φ {w} (_ : 0 ≤ w) x, F φ w x ∈ Set.Icc (0 : ℝ) 1 := fun φ {_} hw x ↦
    ⟨tsum_nonneg fun t ↦ mul_nonneg (kwCap_nonneg (mul_nonneg hw (seqLR_nonneg P₀ P₁ t x)))
      (stopMass_nonneg φ t x), ((hsumm φ hw x).tsum_le_tsum (fun t ↦ mul_le_of_le_one_left
        (stopMass_nonneg φ t x) (kwCap_le_one _)) (summable_stopMass φ x)).trans
      (tsum_stopMass_le_one φ x)⟩
  have hG_int : Integrable (fun p : X × (ℕ → X) ↦ F ψ z (consSeq p.1 p.2))
      (P₀.prod (iidSeqMeasure P₀)) :=
    Integrable.of_mem_Icc 0 1 ((hmeas_F ψ z).comp measurable_consSeq_uncurry).aemeasurable
      (Eventually.of_forall fun _ ↦ hIcc ψ hz _)
  have hinner : ∀ x₀ : X, ∫ x, F ψ z (consSeq x₀ x) ∂(iidSeqMeasure P₀) =
      ψ.prob 0 Fin.elim0 * kwCap z + (1 - ψ.prob 0 Fin.elim0) *
        stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀) := fun x₀ ↦ by
    have hshift_int : Integrable (fun x ↦
        F (shiftStoppingPolicy ψ x₀) (z * stepLR P₀ P₁ x₀) x) (iidSeqMeasure P₀) :=
      Integrable.of_mem_Icc 0 1 (hmeas_F _ _).aemeasurable (Eventually.of_forall fun x ↦
        hIcc (shiftStoppingPolicy ψ x₀) (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) x)
    have hcons : (fun x ↦ F ψ z (consSeq x₀ x)) = fun x ↦ ψ.prob 0 Fin.elim0 * kwCap z +
        (1 - ψ.prob 0 Fin.elim0) * F (shiftStoppingPolicy ψ x₀) (z * stepLR P₀ P₁ x₀) x := by
      ext x; dsimp only [F]
      rw [(hsumm ψ hz (consSeq x₀ x)).tsum_eq_zero_add, seqLR_zero, mul_one, stopMass_zero,
        seqPrefix_zero_eq, mul_comm (kwCap z), ← tsum_mul_left]
      congr 1; refine tsum_congr fun t ↦ ?_
      rw [seqLR_succ_consSeq, stopMass_succ_eq_mul_shift, seqPrefix_zero_eq, consSeq_zero,
        tailSeq_consSeq]; simp_rw [mul_assoc]; ring
    rw [hcons, integral_add (integrable_const _) (hshift_int.const_mul _), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
      ← stoppingCost_def]
  have hpos : 1 - ψ.prob 0 Fin.elim0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [show (fun x₀ : X ↦ stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀)) =
      fun x₀ ↦ ((∫ x, F ψ z (consSeq x₀ x) ∂(iidSeqMeasure P₀)) -
        ψ.prob 0 Fin.elim0 * kwCap z) / (1 - ψ.prob 0 Fin.elim0) by
    ext x₀; rw [hinner x₀]; field_simp [hpos]; ring]
  exact (hG_int.integral_prod_left.sub (integrable_const _)).div_const _

private lemma shiftStoppingPolicy_fixedSampleStoppingPolicy (N : ℕ) (x₀ : X) :
    shiftStoppingPolicy (fixedSampleStoppingPolicy X (N + 1)) x₀ =
      fixedSampleStoppingPolicy X N := by
  ext t u; simp [shiftStoppingPolicy_prob, fixedSampleStoppingPolicy_prob]

private lemma stoppingCost_fixedSampleStoppingPolicy_succ (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] {z : ℝ} (hz : 0 ≤ z) (N : ℕ) :
    stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X (N + 1)) =
      ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (fixedSampleStoppingPolicy X N) ∂P₀ := by
  rw [stoppingCost_eq_one_step P₀ P₁ hz (fixedSampleStoppingPolicy X (N + 1))]
  simp [shiftStoppingPolicy_fixedSampleStoppingPolicy]

/-- Explicit expectation formula for `stoppingCost` of `fixedSampleStoppingPolicy X N`. -/
theorem stoppingCost_fixedSampleStoppingPolicy_eq_integral (P₀ P₁ : Measure X) (z : ℝ) (N : ℕ) :
    stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X N) =
      ∫ x, kwCap (z * seqLR P₀ P₁ N x) ∂(iidSeqMeasure P₀) := by
  rw [stoppingCost_def]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [tsum_eq_single N (fun t ht ↦ by simp [stopMass_fixedSampleStoppingPolicy, ht])]
  simp [stopMass_fixedSampleStoppingPolicy]

/-- Under `P₁ ≪ P₀` and `0 ≤ z`, the fixed-sample-size stopping cost is non-increasing in `N`. -/
theorem antitone_stoppingCost_fixedSampleStoppingPolicy {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    Antitone (fun N : ℕ ↦ stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X N)) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_; induction N generalizing z with
  | zero =>
    rw [stoppingCost_fixedSampleStoppingPolicy_succ P₀ P₁ hz 0,
      stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ z
        (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies (by simp))]
    have h0 : ∀ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀)
        (fixedSampleStoppingPolicy X 0) = kwCap (z * stepLR P₀ P₁ x₀) := fun x₀ ↦
      stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ _
        (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies (by simp))
    simp_rw [h0]; exact kwCap_expectation_le P₀ (integrable_stepLR P₀ P₁) (stepLR_nonneg P₀ P₁)
      (integral_stepLR_eq_one hP).le hz
  | succ N ih =>
    rw [stoppingCost_fixedSampleStoppingPolicy_succ P₀ P₁ hz (N + 1),
      stoppingCost_fixedSampleStoppingPolicy_succ P₀ P₁ hz N]
    have hne₁ : (fixedSampleStoppingPolicy X (N + 2)).prob 0 Fin.elim0 ≠ 1 := by
      simp [fixedSampleStoppingPolicy_prob]
    have hne₂ : (fixedSampleStoppingPolicy X (N + 1)).prob 0 Fin.elim0 ≠ 1 := by
      simp [fixedSampleStoppingPolicy_prob]
    exact integral_mono (by simpa only [shiftStoppingPolicy_fixedSampleStoppingPolicy] using
        integrable_stoppingCost_shift P₀ P₁ hz hne₁)
      (by simpa only [shiftStoppingPolicy_fixedSampleStoppingPolicy] using
        integrable_stoppingCost_shift P₀ P₁ hz hne₂)
      fun x₀ ↦ ih (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀))

/-- Fixed-sample-size optimality among policies that stop with certainty by horizon `N`:
if `∀ x, survivalProb ψ (N + 1) x = 0`, then `fixedSampleStoppingPolicy X N` has cost at most
`stoppingCost P₀ P₁ z ψ`. -/
theorem stoppingCost_fixedSampleStoppingPolicy_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {N : ℕ}
    {ψ : StoppingPolicy X} (hsurv : ∀ x, survivalProb ψ (N + 1) x = 0) :
    stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X N) ≤ stoppingCost P₀ P₁ z ψ := by
  induction N generalizing z ψ with
  | zero =>
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P₀
    have hp0 : ψ.prob 0 Fin.elim0 = 1 := by
      have h0 := hsurv (fun _ ↦ x₀)
      rw [survivalProb_succ, survivalProb_zero, one_mul, seqPrefix_zero_eq, sub_eq_zero] at h0
      exact h0.symm
    rw [stoppingCost_eq_one_step P₀ P₁ hz ψ, hp0, sub_self, one_mul, zero_mul, add_zero]
    exact (stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ z
      (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies (by simp))).le
  | succ N ih =>
    rw [stoppingCost_eq_one_step P₀ P₁ hz ψ]
    have hcost_kwCap : stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X (N + 1)) ≤ kwCap z := by
      rw [← stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ z
        (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies (N := 0) (by simp))]
      exact antitone_stoppingCost_fixedSampleStoppingPolicy hP hz (Nat.zero_le (N + 1))
    by_cases h1 : ψ.prob 0 Fin.elim0 = 1
    · rw [h1, sub_self, one_mul, zero_mul, add_zero]; exact hcost_kwCap
    · have hlt1 : 0 < 1 - ψ.prob 0 Fin.elim0 :=
        sub_pos.mpr (lt_of_le_of_ne (ψ.prob_le_one 0 Fin.elim0) h1)
      have hshift_surv : ∀ x₀ x, survivalProb (shiftStoppingPolicy ψ x₀) (N + 1) x = 0 := by
        intro x₀ x; have hs := hsurv (consSeq x₀ x)
        rw [survivalProb_succ_eq_mul_shift, seqPrefix_zero_eq, consSeq_zero,
          tailSeq_consSeq] at hs; exact (mul_eq_zero.mp hs).resolve_left hlt1.ne'
      have hne : (fixedSampleStoppingPolicy X (N + 1)).prob 0 Fin.elim0 ≠ 1 := by
        simp [fixedSampleStoppingPolicy_prob]
      have hmono : stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X (N + 1)) ≤
          ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀) ∂P₀ := by
        rw [stoppingCost_fixedSampleStoppingPolicy_succ P₀ P₁ hz N]
        exact integral_mono (by simpa only [shiftStoppingPolicy_fixedSampleStoppingPolicy] using
            integrable_stoppingCost_shift P₀ P₁ hz hne)
          (integrable_stoppingCost_shift P₀ P₁ hz h1)
          fun x₀ ↦ ih (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) (hshift_surv x₀)
      calc stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X (N + 1))
          = ψ.prob 0 Fin.elim0 * stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X (N + 1)) +
              (1 - ψ.prob 0 Fin.elim0) *
                stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X (N + 1)) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcost_kwCap (ψ.prob_nonneg 0 Fin.elim0))
            (mul_le_mul_of_nonneg_left hmono hlt1.le)

/-- Lemma 4.2: under `P₁ ≪ P₀` and `0 ≤ z, c`, the deterministic optimal cost `\rho_0(z, c)`
equals the cost of the fixed-sample-size test of size `⌊c⌋₊`. -/
theorem finiteRandStoppingCost_zero {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    finiteRandStoppingCost P₀ P₁ z c 0 =
      stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X ⌊c⌋₊) := by
  refine le_antisymm (finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz
    (fixedSampleStoppingPolicy_mem_finiteRandStoppingPolicies (Nat.floor_le hc))) ?_
  rw [finiteRandStoppingCost_def]
  refine le_csInf ((nonempty_finiteRandStoppingPolicies (X := X) c 0).image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact stoppingCost_fixedSampleStoppingPolicy_le hP hz
    (survivalProb_eq_zero_of_mem_finiteRandStoppingPolicies_zero hψ hc)

/-- Lemma 4.2 integral form:
`\rho_0(z, c) = \mathbb{E}_0[g(z \prod_{t=1}^{\lfloor c\rfloor} LR_t)]`. -/
theorem finiteRandStoppingCost_zero_eq_integral {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    finiteRandStoppingCost P₀ P₁ z c 0 =
      ∫ x, kwCap (z * seqLR P₀ P₁ ⌊c⌋₊ x) ∂(iidSeqMeasure P₀) := by
  rw [finiteRandStoppingCost_zero hP hz hc, stoppingCost_fixedSampleStoppingPolicy_eq_integral]

/-- Piecewise constancy of `\rho_0(z, \bullet)` on intervals `[n, n + 1)` (`n : ℕ`). -/
theorem finiteRandStoppingCost_zero_eq_of_mem_Ico {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {n : ℕ} {c : ℝ}
    (hc : c ∈ Set.Ico (n : ℝ) (n + 1)) :
    finiteRandStoppingCost P₀ P₁ z c 0 = finiteRandStoppingCost P₀ P₁ z n 0 := by
  have hc0 : 0 ≤ c := (Nat.cast_nonneg n).trans hc.1
  rw [finiteRandStoppingCost_zero hP hz hc0, (Nat.floor_eq_iff hc0).mpr hc,
    finiteRandStoppingCost_zero hP hz (Nat.cast_nonneg n), Nat.floor_natCast]

/-- Eq. (24): explicit Type I + `z *` Type II tail-probability formula for the fixed-sample
stopping cost `stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X n)`. -/
theorem stoppingCost_fixedSampleStoppingPolicy_eq_prob_add {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z : ℝ) (n : ℕ) :
    stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X n) =
      (iidSeqMeasure P₀).real {x | 1 < z * seqLR P₀ P₁ n x} +
        z * (iidSeqMeasure P₁).real {x | z * seqLR P₀ P₁ n x ≤ 1} := by
  rw [stoppingCost_fixedSampleStoppingPolicy_eq_integral]
  let A : Set (ℕ → X) := {x | 1 < z * seqLR P₀ P₁ n x}
  let B : Set (ℕ → X) := {x | z * seqLR P₀ P₁ n x ≤ 1}
  let gB : (Fin n → X) → ℝ := ({u : Fin n → X | z * prefixLR P₀ P₁ n u ≤ 1}).indicator 1
  have hmA : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_const.mul (measurable_seqLR P₀ P₁ n))
  have hmB : MeasurableSet B :=
    measurableSet_le (measurable_const.mul (measurable_seqLR P₀ P₁ n)) measurable_const
  have hgB : Measurable gB := measurable_const.indicator
    (measurableSet_le (measurable_const.mul (measurable_prefixLR P₀ P₁ n)) measurable_const)
  have hgB_eq : ∀ x, gB (seqPrefix n x) = B.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    simp [gB, B, Set.indicator, seqLR_apply]
  have hsplit : (fun x ↦ kwCap (z * seqLR P₀ P₁ n x)) =
      fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x + z * (gB (seqPrefix n x) * seqLR P₀ P₁ n x) := by
    ext x; rw [hgB_eq]; by_cases hx : 1 < z * seqLR P₀ P₁ n x
    · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (not_le.mpr hx), zero_mul, mul_zero,
        add_zero, kwCap_of_one_le hx.le]
    · have hle := le_of_not_gt hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hle, zero_add, one_mul,
        kwCap_of_le_one hle]
  have hintB : Integrable (fun x ↦ z * (gB (seqPrefix n x) * seqLR P₀ P₁ n x))
      (iidSeqMeasure P₀) :=
    ((integrable_seqLR P₀ P₁ n).bdd_mul (c := 1)
      (hgB.comp (measurable_seqPrefix n)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply, gB]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
      ).const_mul z
  rw [hsplit, integral_add ((integrable_const (1 : ℝ)).indicator hmA) hintB,
    integral_indicator hmA, setIntegral_const, smul_eq_mul, mul_one, integral_const_mul,
    ← integral_seqPrefix_eq_integral_mul_seqLR hP n hgB, funext hgB_eq,
    integral_indicator hmB, setIntegral_const, smul_eq_mul, mul_one]

/-- Eq. (24) for `\rho_0(z, c)`: explicit error-probability expression for `c ≥ 0`. -/
theorem finiteRandStoppingCost_zero_eq_prob_add {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    finiteRandStoppingCost P₀ P₁ z c 0 =
      (iidSeqMeasure P₀).real {x | 1 < z * seqLR P₀ P₁ ⌊c⌋₊ x} +
        z * (iidSeqMeasure P₁).real {x | z * seqLR P₀ P₁ ⌊c⌋₊ x ≤ 1} := by
  rw [finiteRandStoppingCost_zero hP hz hc,
    stoppingCost_fixedSampleStoppingPolicy_eq_prob_add hP z ⌊c⌋₊]

end DeterministicCase

/-! ### 4. Randomization Gain `r_k`, Attainment, and Recursive Formula (Lemma 4.3) -/

section RecursiveCharacterization

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_finiteRandStoppingCost_stepLR {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) (k : ℕ) :
    Measurable (fun x₀ ↦ finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d k) := by
  have hg := (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_finiteRandStoppingCost_z hP d k)).measurable
  have harg : Measurable (fun x₀ : X ↦ (⟨z * stepLR P₀ P₁ x₀,
      mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)⟩ : Set.Ici (0 : ℝ))) :=
    (measurable_const.mul (measurable_stepLR P₀ P₁)).subtype_mk
  exact hg.comp harg

private lemma integrable_finiteRandStoppingCost_stepLR {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) (k : ℕ) :
    Integrable (fun x₀ ↦ finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d k) P₀ :=
  Integrable.of_mem_Icc 0 1 (measurable_finiteRandStoppingCost_stepLR hP hz d k).aemeasurable
    (Eventually.of_forall fun x₀ ↦ ⟨finiteRandStoppingCost_nonneg P₀ P₁
      (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d k,
      finiteRandStoppingCost_le_one P₀ P₁ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d k⟩)

private lemma integral_finiteRandStoppingCost_stepLR_le_kwCap {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) (k : ℕ) :
    ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d k ∂P₀ ≤ kwCap z :=
  (integral_mono (integrable_finiteRandStoppingCost_stepLR hP hz d k)
    (Integrable.of_mem_Icc 0 1 (measurable_kwCap.comp
      (measurable_const.mul (measurable_stepLR P₀ P₁))).aemeasurable
      (Eventually.of_forall fun x₀ ↦ ⟨kwCap_nonneg (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)),
        kwCap_le_one _⟩))
    fun x₀ ↦ finiteRandStoppingCost_le_kwCap P₀ P₁
      (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d k).trans
    (kwCap_expectation_le P₀ (integrable_stepLR P₀ P₁) (stepLR_nonneg P₀ P₁)
      (integral_stepLR_eq_one hP).le hz)

/-- Randomization gain `r_k(z, b)` from `\eqref{eq:r_def}`: normalized expected improvement per
unit continuation budget `b`. -/
noncomputable def randGain (P₀ P₁ : Measure X) (k : ℕ) (z b : ℝ) : ℝ :=
  (kwCap z - ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀) / b

/-- Definitional unfolding of `randGain`. -/
theorem randGain_def (P₀ P₁ : Measure X) (k : ℕ) (z : ℝ) : randGain P₀ P₁ k z = fun b ↦
    (kwCap z - ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀) / b := by
  rfl

@[simp, grind =]
theorem randGain_apply (P₀ P₁ : Measure X) (k : ℕ) (z b : ℝ) : randGain P₀ P₁ k z b =
    (kwCap z - ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀) / b := by
  rfl

/-- Nonnegativity `0 ≤ randGain P₀ P₁ k z b` for `0 ≤ z`, `0 ≤ b`, and `P₁ ≪ P₀`. -/
theorem randGain_nonneg {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP : P₁ ≪ P₀) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ randGain P₀ P₁ k z b := by
  rw [randGain_apply]
  exact div_nonneg (sub_nonneg.mpr (integral_finiteRandStoppingCost_stepLR_le_kwCap hP hz _ k)) hb

/-- Upper bound `randGain P₀ P₁ k z b ≤ kwCap z / b` for `0 ≤ z`, `0 < b`. -/
theorem randGain_le_div {P₀ P₁ : Measure X} {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) (k : ℕ) :
    randGain P₀ P₁ k z b ≤ kwCap z / b := by
  rw [randGain_apply]
  exact div_le_div_of_nonneg_right (sub_le_self _ (integral_nonneg fun x₀ ↦
    finiteRandStoppingCost_nonneg P₀ P₁ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) (b - 1) k))
    hb.le

/-- Upper bound `randGain P₀ P₁ k z b ≤ 1 / b` for `0 ≤ z`, `0 < b`. -/
theorem randGain_le_inv {P₀ P₁ : Measure X} {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) (k : ℕ) :
    randGain P₀ P₁ k z b ≤ 1 / b :=
  (randGain_le_div hz hb k).trans (div_le_div_of_nonneg_right (kwCap_le_one z) hb.le)

/-- Upper bound `randGain P₀ P₁ k z b ≤ 1` for `0 ≤ z`, `1 ≤ b`. -/
theorem randGain_le_one {P₀ P₁ : Measure X} {z b : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ b) (k : ℕ) :
    randGain P₀ P₁ k z b ≤ 1 :=
  (randGain_le_inv hz (zero_lt_one.trans_le hb) k).trans (div_le_self zero_le_one hb)

/-- Decay at infinity: `randGain P₀ P₁ k z b → 0` as `b → ∞`. -/
theorem tendsto_randGain_atTop {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    Tendsto (fun b ↦ randGain P₀ P₁ k z b) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hb ↦ randGain_nonneg hP hz (zero_le_one.trans hb) k)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hb ↦ randGain_le_inv hz (zero_lt_one.trans_le hb) k)

/-- Continuity of `z ↦ randGain P₀ P₁ k z b` on `[0, ∞)` when `P₁ ≪ P₀`. -/
theorem continuousOn_randGain_z {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ) (b : ℝ) :
    ContinuousOn (fun z ↦ randGain P₀ P₁ k z b) (Set.Ici 0) := by
  let I : ℝ → ℝ := fun w ↦ ∫ x₀, finiteRandStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀
  have hint_lip : ∀ {z₁ z₂ : ℝ}, 0 ≤ z₁ → 0 ≤ z₂ → |I z₁ - I z₂| ≤ |z₁ - z₂| := by
    intro z₁ z₂ hz₁ hz₂
    have hi₁ := integrable_finiteRandStoppingCost_stepLR hP hz₁ (b - 1) k
    have hi₂ := integrable_finiteRandStoppingCost_stepLR hP hz₂ (b - 1) k
    dsimp only [I]; rw [← integral_sub hi₁ hi₂]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hi₁.sub hi₂).abs
      ((integrable_stepLR P₀ P₁).const_mul |z₁ - z₂|) fun x₀ ↦
      (abs_finiteRandStoppingCost_sub_le hP (mul_nonneg hz₁ (stepLR_nonneg P₀ P₁ x₀))
        (mul_nonneg hz₂ (stepLR_nonneg P₀ P₁ x₀)) (b - 1) k).trans_eq
        (by rw [← sub_mul, abs_mul, abs_of_nonneg (stepLR_nonneg P₀ P₁ x₀)])).trans_eq
      (by rw [integral_const_mul, integral_stepLR_eq_one hP, mul_one]))
  refine Metric.continuousOn_iff.mpr fun z₀ hz₀ ε hε ↦ ?_
  by_cases hb0 : b = 0
  · exact ⟨1, zero_lt_one, fun z _ _ ↦ by simp [randGain_apply, hb0, hε]⟩
  · refine ⟨ε * |b| / 2, by positivity, fun z hz hzz₀ ↦ ?_⟩
    rw [Real.dist_eq] at hzz₀ ⊢; rw [randGain_apply, randGain_apply, ← sub_div, abs_div,
      div_lt_iff₀ (abs_pos.mpr hb0)]
    have h1 := abs_kwCap_sub_kwCap_le z z₀; have h2 := hint_lip hz hz₀
    have h3 : |(kwCap z - I z) - (kwCap z₀ - I z₀)| ≤ |kwCap z - kwCap z₀| + |I z - I z₀| := by
      rw [show (kwCap z - I z) - (kwCap z₀ - I z₀) = (kwCap z - kwCap z₀) - (I z - I z₀) by ring]
      exact abs_sub _ _
    linarith

/-- Supremum randomization gain `\sup_{b \ge a} r_k(z, b)` over `b ∈ [a, ∞)`. -/
noncomputable def supRandGain (P₀ P₁ : Measure X) (k : ℕ) (z a : ℝ) : ℝ :=
  ⨆ b ∈ Set.Ici a, randGain P₀ P₁ k z b

/-- Definitional unfolding of `supRandGain`. -/
theorem supRandGain_def (P₀ P₁ : Measure X) (k : ℕ) (z a : ℝ) :
    supRandGain P₀ P₁ k z a = ⨆ b ∈ Set.Ici a, randGain P₀ P₁ k z b := by rfl

/-- Every feasible `b ≥ a ≥ 1` gives `randGain P₀ P₁ k z b ≤ supRandGain P₀ P₁ k z a`. -/
theorem randGain_le_supRandGain (P₀ P₁ : Measure X) {z a b : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a)
    (hb : b ∈ Set.Ici a) (k : ℕ) : randGain P₀ P₁ k z b ≤ supRandGain P₀ P₁ k z a := by
  rw [supRandGain_def]
  have hbdd : BddAbove (Set.range fun b' : ℝ ↦ ⨆ (_ : b' ∈ Set.Ici a), randGain P₀ P₁ k z b') :=
    ⟨1, fun _ ⟨_, h⟩ ↦ h ▸
      Real.iSup_le (fun hb' ↦ randGain_le_one hz (ha.trans hb') k) zero_le_one⟩
  exact (by rw [ciSup_pos hb] : randGain P₀ P₁ k z b ≤ _).trans (le_ciSup hbdd b)

/-- Nonnegativity `0 ≤ supRandGain P₀ P₁ k z a` for `0 ≤ z` and `1 ≤ a`. -/
theorem supRandGain_nonneg {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) (k : ℕ) :
    0 ≤ supRandGain P₀ P₁ k z a :=
  (randGain_nonneg hP hz (zero_le_one.trans ha) k).trans
    (randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr le_rfl) k)

/-- Upper bound principle for `supRandGain P₀ P₁ k z a`. -/
theorem supRandGain_le (P₀ P₁ : Measure X) (k : ℕ) (z a : ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ b ∈ Set.Ici a, randGain P₀ P₁ k z b ≤ B) : supRandGain P₀ P₁ k z a ≤ B := by
  rw [supRandGain_def]; exact Real.iSup_le (fun b ↦ Real.iSup_le (fun hb ↦ hB b hb) hB0) hB0

/-- Upper bound `supRandGain P₀ P₁ k z a ≤ 1` for `0 ≤ z` and `1 ≤ a`. -/
theorem supRandGain_le_one {P₀ P₁ : Measure X} {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) (k : ℕ) :
    supRandGain P₀ P₁ k z a ≤ 1 :=
  supRandGain_le P₀ P₁ k z a zero_le_one fun _ hb ↦ randGain_le_one hz (ha.trans hb) k

/-- Antitonicity of `supRandGain P₀ P₁ k z ·` on `[1, ∞)`. -/
theorem antitoneOn_supRandGain {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    AntitoneOn (fun a ↦ supRandGain P₀ P₁ k z a) (Set.Ici 1) := fun _ ha₁ _ _ hle ↦
  supRandGain_le P₀ P₁ k z _ (supRandGain_nonneg hP hz ha₁ k) fun _ hb ↦
    randGain_le_supRandGain P₀ P₁ hz ha₁ (Set.mem_Ici.mpr (hle.trans (Set.mem_Ici.mp hb))) k

private lemma measurable_piecewise_nat {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (idx : α → ℕ) (hidx : Measurable idx) (tail : α → β)
    (htail : Measurable tail) (f : ℕ → β → γ) (hf : ∀ j, Measurable (f j)) :
    Measurable fun u ↦ f (idx u) (tail u) := fun s hs ↦ by
  rw [show (fun u ↦ f (idx u) (tail u)) ⁻¹' s =
      ⋃ j : ℕ, idx ⁻¹' {j} ∩ tail ⁻¹' (f j ⁻¹' s) by ext u; simp]
  exact MeasurableSet.iUnion fun j ↦ (hidx (measurableSet_singleton j)).inter (htail ((hf j) hs))

private lemma finiteRandStoppingCost_le_cons_step {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c d η : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hη1 : η < 1) (hbudget : (1 - η) * (1 + d) ≤ c) (m : ℕ) :
    finiteRandStoppingCost P₀ P₁ z c (if η = 0 then m else m + 1) ≤
      η * kwCap z +
        (1 - η) * ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d m ∂P₀ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / 3; have hδ : 0 < δ := by positivity
  let w : ℕ → ℝ := fun j ↦ (j : ℝ) * δ; have hw : ∀ j, 0 ≤ w j := fun j ↦ by positivity
  have hchoose : ∀ j : ℕ, ∃ φ ∈ finiteRandStoppingPolicies X d m,
      stoppingCost P₀ P₁ (w j) φ < finiteRandStoppingCost P₀ P₁ (w j) d m + δ := fun j ↦ by
    have hlt := lt_add_of_pos_right (finiteRandStoppingCost P₀ P₁ (w j) d m) hδ
    rw [finiteRandStoppingCost_def] at hlt
    rcases (csInf_lt_iff (bddBelow_finiteRandStoppingCost_image P₀ P₁ (hw j) d m)
      ((nonempty_finiteRandStoppingPolicies (X := X) d m).image _)).mp hlt with
      ⟨_, ⟨φ, hφ, rfl⟩, hc⟩; exact ⟨φ, hφ, hc⟩
  choose φ hφ_mem hφ_cost using hchoose
  let idx : X → ℕ := fun x₀ ↦ ⌊z * stepLR P₀ P₁ x₀ / δ⌋₊
  have hidx : Measurable idx :=
    Nat.floor_mono.measurable.comp ((measurable_const.mul (measurable_stepLR P₀ P₁)).div_const δ)
  let Φ : X → StoppingPolicy X := fun x₀ ↦ φ (idx x₀)
  have hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u)) := fun t ↦
    measurable_piecewise_nat (fun u : Fin (t + 1) → X ↦ idx (u 0))
      (hidx.comp (measurable_pi_apply 0)) Fin.tail
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.succ)
      (fun j v ↦ (φ j).prob t v) (fun j ↦ (φ j).measurable_prob t)
  let ψ := consStoppingPolicy η hη Φ hΦ
  have hψ_feas : ψ ∈ feasibleStoppingPolicies X c := by
    rw [mem_feasibleStoppingPolicies_iff]; intro x
    rw [condExpectedSampleSize_eq_mul_add_shift, seqPrefix_zero_eq, consStoppingPolicy_prob_zero,
      shiftStoppingPolicy_consStoppingPolicy]
    calc ENNReal.ofReal (1 - η) * (1 + condExpectedSampleSize (Φ (x 0)) (tailSeq x))
        ≤ ENNReal.ofReal (1 - η) * (1 + ENNReal.ofReal d) := mul_le_mul_of_nonneg_left
            (add_le_add_right (mem_feasibleStoppingPolicies_iff.mp (hφ_mem _).1 (tailSeq x)) 1)
            zero_le
      _ = ENNReal.ofReal ((1 - η) * (1 + d)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hd,
            ← ENNReal.ofReal_mul (sub_nonneg.mpr hη.2)]
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hbudget
  have hψ_rand : HasFiniteRandomizations ψ (if η = 0 then m else m + 1) := by
    by_cases hη0 : η = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hη0 h]; subst hη0
      exact hasFiniteRandomizations_consStoppingPolicy_zero hη Φ hΦ fun _ ↦ (hφ_mem _).2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hη0]
      exact hasFiniteRandomizations_consStoppingPolicy hη Φ hΦ fun _ ↦ (hφ_mem _).2
  have hpt : ∀ x₀ : X, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (Φ x₀) ≤
      finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d m + ε := fun x₀ ↦ by
    let v := z * stepLR P₀ P₁ x₀; have hv : 0 ≤ v := mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)
    let j := idx x₀
    have hwv1 : w j ≤ v := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hv hδ.le))
    have hwv2 : v < w j + δ := by
      have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (v / δ)); dsimp only [w]; linarith
    have habs : |v - w j| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 := (le_abs_self _).trans ((abs_stoppingCost_sub_stoppingCost_le hP hv (hw j)
      (φ j)).trans habs)
    have h2 := (le_abs_self _).trans ((abs_finiteRandStoppingCost_sub_le hP (hw j) hv d m).trans
      (abs_sub_comm (w j) v ▸ habs))
    have h3 : stoppingCost P₀ P₁ (w j) (φ j) ≤ finiteRandStoppingCost P₀ P₁ (w j) d m + δ :=
      (hφ_cost j).le
    change stoppingCost P₀ P₁ v (φ j) ≤ finiteRandStoppingCost P₀ P₁ v d m + ε
    dsimp only [δ] at *; linarith
  have hint_lhs : Integrable (fun x₀ ↦ stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (Φ x₀)) P₀ := by
    simpa only [shiftStoppingPolicy_consStoppingPolicy] using
      integrable_stoppingCost_shift P₀ P₁ hz (ψ := consStoppingPolicy η hη Φ hΦ)
        (by simp [hη1.ne])
  have hint_rhs : Integrable (fun x₀ ↦
      finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d m + ε) P₀ :=
    (integrable_finiteRandStoppingCost_stepLR hP hz d m).add (integrable_const ε)
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add (integrable_finiteRandStoppingCost_stepLR hP hz d m) (integrable_const ε),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint_mono
  have hcost := finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz ⟨hψ_feas, hψ_rand⟩
  dsimp only [ψ] at hcost
  rw [stoppingCost_eq_one_step P₀ P₁ hz (consStoppingPolicy η hη Φ hΦ),
    consStoppingPolicy_prob_zero] at hcost
  simp_rw [shiftStoppingPolicy_consStoppingPolicy] at hcost
  nlinarith [sub_nonneg.mpr hη.2, sub_le_self (1 : ℝ) hη.1]

private lemma feasible_shiftStoppingPolicy {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {c : ℝ} (hc : 0 < c) {ψ : StoppingPolicy X} (hψ : ψ ∈ feasibleStoppingPolicies X c)
    (hη_lt1 : ψ.prob 0 Fin.elim0 < 1) :
    1 ≤ c / (1 - ψ.prob 0 Fin.elim0) ∧
      ∀ x₀, shiftStoppingPolicy ψ x₀ ∈
        feasibleStoppingPolicies X (c / (1 - ψ.prob 0 Fin.elim0) - 1) := by
  let η := ψ.prob 0 Fin.elim0; let b := c / (1 - η)
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt1
  have hb_ge1 : 1 ≤ b := by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P₀
    have hess := mem_feasibleStoppingPolicies_iff.mp hψ (fun _ ↦ x₀)
    rw [condExpectedSampleSize_eq_mul_add_shift, seqPrefix_zero_eq] at hess
    have h1 : ENNReal.ofReal (1 - η) ≤ ENNReal.ofReal c := by
      have hm : ENNReal.ofReal (1 - η) * 1 ≤ ENNReal.ofReal (1 - η) *
          (1 + condExpectedSampleSize (shiftStoppingPolicy ψ x₀) (tailSeq fun _ ↦ x₀)) :=
        mul_le_mul_of_nonneg_left (le_add_right le_rfl) zero_le
      simpa using hm.trans hess
    exact (le_div_iff₀ h1η_pos).mpr (by simpa using (ENNReal.ofReal_le_ofReal_iff hc.le).mp h1)
  refine ⟨hb_ge1, fun x₀ ↦ mem_feasibleStoppingPolicies_iff.mpr fun x ↦ ?_⟩
  have hess := mem_feasibleStoppingPolicies_iff.mp hψ (consSeq x₀ x)
  rw [condExpectedSampleSize_eq_mul_add_shift, seqPrefix_zero_eq, consSeq_zero, tailSeq_consSeq,
    show ENNReal.ofReal c = ENNReal.ofReal (1 - η) * ENNReal.ofReal b by
      rw [← ENNReal.ofReal_mul h1η_pos.le]; congr 1; dsimp only [b]; field_simp [h1η_pos.ne']]
    at hess
  have hdiv := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h1η_pos).ne'
    ENNReal.ofReal_ne_top).mp hess
  rw [show ENNReal.ofReal b = 1 + ENNReal.ofReal (b - 1) by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hb_ge1)]
    congr 1; ring] at hdiv
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hdiv

private lemma finiteRandStoppingCost_succ_lower_of_mem {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z)
    (hc : 0 < c) {k : ℕ} {ψ : StoppingPolicy X}
    (hψ : ψ ∈ finiteRandStoppingPolicies X c (k + 1)) :
    (ψ.prob 0 Fin.elim0 = 1 ∧ stoppingCost P₀ P₁ z ψ = kwCap z) ∨
      (ψ.prob 0 Fin.elim0 = 0 ∧ 1 ≤ c ∧
        ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) (k + 1) ∂P₀ ≤
          stoppingCost P₀ P₁ z ψ) ∨
      (ψ.prob 0 Fin.elim0 ∈ Set.Ioo (0 : ℝ) 1 ∧ max 1 c ≤ c / (1 - ψ.prob 0 Fin.elim0) ∧
        kwCap z - c * randGain P₀ P₁ k z (c / (1 - ψ.prob 0 Fin.elim0)) ≤
          stoppingCost P₀ P₁ z ψ) := by
  let η := ψ.prob 0 Fin.elim0
  rcases eq_or_lt_of_le (ψ.prob_le_one 0 Fin.elim0) with hη1 | hη_lt1
  · left; exact ⟨hη1, by rw [stoppingCost_eq_one_step P₀ P₁ hz ψ, hη1]; simp⟩
  · have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt1
    have hint_shift := integrable_stoppingCost_shift P₀ P₁ hz hη_lt1.ne
    obtain ⟨hb_ge1, hfeas⟩ := feasible_shiftStoppingPolicy (P₀ := P₀) hc hψ.1 hη_lt1
    rcases eq_or_lt_of_le (ψ.prob_nonneg 0 Fin.elim0) with hη0 | hη_pos
    · right; left
      have hdiv1 : c / (1 - η) = c := by dsimp only [η]; rw [← hη0, sub_zero, div_one]
      rw [hdiv1] at hb_ge1 hfeas; refine ⟨hη0.symm, hb_ge1, ?_⟩
      rw [stoppingCost_eq_one_step P₀ P₁ hz ψ, ← hη0, sub_zero, zero_mul, one_mul, zero_add]
      exact integral_mono (integrable_finiteRandStoppingCost_stepLR hP hz (c - 1) (k + 1))
        hint_shift fun x₀ ↦ finiteRandStoppingCost_le_stoppingCost P₀ P₁
          (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀))
          ⟨hfeas x₀, hasFiniteRandomizations_shiftStoppingPolicy_of_prob_zero hη0.symm hψ.2 x₀⟩
    · right; right; let b := c / (1 - η)
      have hb_gt_c : c < b := (lt_div_iff₀ h1η_pos).mpr (mul_lt_of_lt_one_right hc (by linarith))
      refine ⟨⟨hη_pos, hη_lt1⟩, max_le hb_ge1 hb_gt_c.le, ?_⟩
      have hmono := integral_mono (integrable_finiteRandStoppingCost_stepLR hP hz (b - 1) k)
        hint_shift fun x₀ ↦ finiteRandStoppingCost_le_stoppingCost P₀ P₁
          (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) ⟨hfeas x₀,
            hasFiniteRandomizations_shiftStoppingPolicy_of_prob_mem_Ioo ⟨hη_pos, hη_lt1⟩ hψ.2 x₀⟩
      have hcb : 1 - ψ.prob 0 Fin.elim0 = c / b := by dsimp only [b, η]; field_simp [h1η_pos.ne']
      calc kwCap z - c * randGain P₀ P₁ k z b
          = (1 - c / b) * kwCap z + (c / b) * ∫ x₀, finiteRandStoppingCost P₀ P₁
              (z * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀ := by
            rw [randGain_apply]; field_simp [(zero_lt_one.trans_le hb_ge1).ne']; ring
        _ ≤ ψ.prob 0 Fin.elim0 * kwCap z + (1 - ψ.prob 0 Fin.elim0) *
              ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀) ∂P₀ := by
            rw [show 1 - c / b = ψ.prob 0 Fin.elim0 by linarith, ← hcb]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono h1η_pos.le)
        _ = stoppingCost P₀ P₁ z ψ := (stoppingCost_eq_one_step P₀ P₁ hz ψ).symm

private lemma supRandGain_le_cost_sub_div {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c a : ℝ} (hz : 0 ≤ z) (hc : 0 < c)
    (ha : 1 ≤ a) (hca : c ≤ a) (k : ℕ) :
    supRandGain P₀ P₁ k z a ≤ (kwCap z - finiteRandStoppingCost P₀ P₁ z c (k + 1)) / c := by
  refine supRandGain_le P₀ P₁ k z a
    (div_nonneg (sub_nonneg.mpr (finiteRandStoppingCost_le_kwCap P₀ P₁ hz c (k + 1))) hc.le)
    fun b hb ↦ ?_
  have hb1 := ha.trans hb; have hbpos : 0 < b := zero_lt_one.trans_le hb1; let η := 1 - c / b
  have hstep := finiteRandStoppingCost_le_cons_step (c := c) (d := b - 1) (η := η) hP hz
    (sub_nonneg.mpr hb1) ⟨sub_nonneg.mpr ((div_le_one hbpos).mpr (hca.trans hb)),
      sub_le_self 1 (div_nonneg hc.le hbpos.le)⟩ (sub_lt_self 1 (div_pos hc hbpos))
    (le_of_eq (by dsimp only [η]; field_simp [hbpos.ne']; ring)) k
  have hle_succ : finiteRandStoppingCost P₀ P₁ z c (k + 1) ≤
      finiteRandStoppingCost P₀ P₁ z c (if η = 0 then k else k + 1) := by
    split_ifs
    · exact antitone_finiteRandStoppingCost_k P₀ P₁ hz c (Nat.le_succ k)
    · exact le_rfl
  rw [show η * kwCap z + (1 - η) * ∫ x₀, finiteRandStoppingCost P₀ P₁
      (z * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀ = kwCap z - c * randGain P₀ P₁ k z b by
    dsimp only [η]; rw [randGain_apply]; field_simp [hbpos.ne']; ring] at hstep
  exact (le_div_iff₀ hc).mpr (by linarith [hle_succ.trans hstep])

/-- Lemma 4.3 (small budget `0 ≤ c < 1`): recursive characterization of `\rho_{k+1}(z, c)`. -/
theorem finiteRandStoppingCost_succ_lt_one {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (k : ℕ) :
    finiteRandStoppingCost P₀ P₁ z c (k + 1) = kwCap z - c * supRandGain P₀ P₁ k z 1 := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · simp [finiteRandStoppingCost_zero_right]
  refine le_antisymm ?_ ?_
  · have h := (le_div_iff₀ hc_pos).mp (supRandGain_le_cost_sub_div hP hz hc_pos le_rfl hc1.le k)
    linarith
  · rw [finiteRandStoppingCost_def]
    refine le_csInf ((nonempty_finiteRandStoppingPolicies (X := X) c (k + 1)).image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩; dsimp only
    rcases finiteRandStoppingCost_succ_lower_of_mem hP hz hc_pos hψ with
      ⟨_, hcost⟩ | ⟨_, hge1, _⟩ | ⟨_, hbmax, hcost⟩
    · rw [hcost]; exact sub_le_self _ (mul_nonneg hc0 (supRandGain_nonneg hP hz le_rfl k))
    · exact absurd hge1 (not_le.mpr hc1)
    · have hsup := randGain_le_supRandGain P₀ P₁ hz le_rfl ((le_max_left 1 c).trans hbmax) k
      nlinarith

/-- Lemma 4.3 (large budget `1 ≤ c`): recursive Bellman equation for `\rho_{k+1}(z, c)`. -/
theorem finiteRandStoppingCost_succ_one_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 1 ≤ c) (k : ℕ) :
    finiteRandStoppingCost P₀ P₁ z c (k + 1) =
      min (∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) (k + 1) ∂P₀)
        (kwCap z - c * supRandGain P₀ P₁ k z c) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  refine le_antisymm (le_min ?_ ?_) ?_
  · simpa using finiteRandStoppingCost_le_cons_step (c := c) (d := c - 1) (η := 0)
      hP hz (sub_nonneg.mpr hc) ⟨le_rfl, zero_le_one⟩ zero_lt_one (by linarith) (k + 1)
  · have h := (le_div_iff₀ hc_pos).mp (supRandGain_le_cost_sub_div hP hz hc_pos hc le_rfl k)
    linarith
  · rw [finiteRandStoppingCost_def]
    refine le_csInf ((nonempty_finiteRandStoppingPolicies (X := X) c (k + 1)).image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩; dsimp only
    rcases finiteRandStoppingCost_succ_lower_of_mem hP hz hc_pos hψ with
      ⟨_, hcost⟩ | ⟨_, _, hcost⟩ | ⟨_, hbmax, hcost⟩
    · rw [hcost]; exact (min_le_right _ _).trans
        (sub_le_self _ (mul_nonneg hc_pos.le (supRandGain_nonneg hP hz hc k)))
    · exact (min_le_left _ _).trans hcost
    · have hsup := randGain_le_supRandGain P₀ P₁ hz hc ((le_max_right 1 c).trans hbmax) k
      exact (min_le_right _ _).trans (by nlinarith)

private lemma continuousOn_integral_finiteRandStoppingCost_sub_one {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (m : ℕ) {t s : Set ℝ}
    (hcont : ∀ w ≥ 0, ContinuousOn (fun d ↦ finiteRandStoppingCost P₀ P₁ w d m) t)
    (hs : ∀ b ∈ s, 1 ≤ b ∧ b - 1 ∈ t) :
    ContinuousOn (fun b ↦
      ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) m ∂P₀) s :=
  fun b₀ hb₀ ↦ tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun b ↦
      (measurable_finiteRandStoppingCost_stepLR hP hz (b - 1) m).aestronglyMeasurable)
    (Eventually.of_forall fun b ↦ Eventually.of_forall fun x₀ ↦ by
      have hw := mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)
      rw [Real.norm_of_nonneg (finiteRandStoppingCost_nonneg P₀ P₁ hw (b - 1) m)]
      exact finiteRandStoppingCost_le_one P₀ P₁ hw (b - 1) m)
    (integrable_const 1) (Eventually.of_forall fun x₀ ↦
      ((hcont (z * stepLR P₀ P₁ x₀) (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀))).comp
        (continuous_sub_right (1 : ℝ)).continuousOn
        fun b hb ↦ (hs b hb).2).continuousWithinAt hb₀)

private lemma continuousOn_iSup_Ici {f : ℝ → ℝ} (hf0 : ∀ b ≥ 1, 0 ≤ f b)
    (hmax : ∀ a ≥ 1, ∃ bStar ∈ Set.Ici a, ∀ b ∈ Set.Ici a, f b ≤ f bStar)
    (hright : ∀ c₀ ≥ 1, ContinuousWithinAt f (Set.Ici c₀) c₀)
    (hleft : ∀ c₀ > 1, ∀ ε > 0, ∃ δ > 0, ∀ b ∈ Set.Ioo (c₀ - δ) c₀, f b ≤ f c₀ + ε) :
    ContinuousOn (fun a ↦ ⨆ b ∈ Set.Ici a, f b) (Set.Ici 1) := by
  let S : ℝ → ℝ := fun a ↦ ⨆ b ∈ Set.Ici a, f b
  have hS_le : ∀ {a B : ℝ}, 0 ≤ B → (∀ b ∈ Set.Ici a, f b ≤ B) → S a ≤ B :=
    fun hB0 hB ↦ Real.iSup_le (fun _ ↦ Real.iSup_le (fun hb ↦ hB _ hb) hB0) hB0
  have hle_S : ∀ {a b : ℝ}, 1 ≤ a → b ∈ Set.Ici a → f b ≤ S a := fun {a b} ha hb ↦ by
    obtain ⟨bStar, _, hmax'⟩ := hmax a ha
    exact (by rw [ciSup_pos hb] : f b ≤ _).trans (le_ciSup ⟨max 0 (f bStar), fun _ ⟨_, h⟩ ↦
      h ▸ Real.iSup_le (fun hb' ↦ (hmax' _ hb').trans (le_max_right _ _)) (le_max_left _ _)⟩ b)
  have hS_anti : AntitoneOn S (Set.Ici 1) := fun a₁ ha₁ _ _ hle ↦ by
    obtain ⟨bStar, hbStar, _⟩ := hmax a₁ ha₁
    exact hS_le ((hf0 bStar (ha₁.trans hbStar)).trans (hle_S ha₁ hbStar))
      fun _ hb ↦ hle_S ha₁ (hle.trans hb)
  refine Metric.continuousOn_iff.mpr fun a₀ ha₀ ε hε ↦ ?_
  obtain ⟨bStar, hbStar, hmax_b⟩ := hmax a₀ ha₀
  have hSa₀ : S a₀ = f bStar :=
    le_antisymm (hS_le (hf0 bStar (ha₀.trans hbStar)) hmax_b) (hle_S ha₀ hbStar)
  have hright_ex : ∃ δ₁ > 0, ∀ a ∈ Set.Ici a₀, a - a₀ < δ₁ → |S a - S a₀| < ε := by
    rcases lt_or_eq_of_le hbStar with hlt | heq
    · exact ⟨bStar - a₀, sub_pos.mpr hlt, fun a ha _ ↦ by
        have hSa : S a = S a₀ := le_antisymm (hS_anti ha₀ (ha₀.trans ha) ha)
          (hSa₀ ▸ hle_S (ha₀.trans ha) (by linarith : a ≤ bStar))
        simpa [hSa] using hε⟩
    · obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousWithinAt_iff.mp (hright a₀ ha₀) ε hε
      refine ⟨δ₁, hδ₁, fun a ha hdist ↦ ?_⟩
      have hfclose := hclose ha (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha)])
      have h1 := hle_S (ha₀.trans ha) (Set.mem_Ici.mpr le_rfl)
      have h2 := hS_anti ha₀ (ha₀.trans ha) ha
      rw [Real.dist_eq, heq, ← hSa₀, abs_lt] at hfclose
      rw [abs_of_nonpos (sub_nonpos.mpr h2)]; linarith
  have hleft_ex : ∃ δ₂ > 0, ∀ a ∈ Set.Ico 1 a₀, a₀ - a < δ₂ → |S a - S a₀| < ε := by
    rcases eq_or_lt_of_le ha₀ with rfl | h1a₀
    · exact ⟨1, zero_lt_one, fun a ha _ ↦ absurd (ha.1.trans_lt ha.2) (lt_irrefl 1)⟩
    · obtain ⟨δ₂, hδ₂, hbd⟩ := hleft a₀ h1a₀ (ε / 2) (half_pos hε)
      refine ⟨δ₂, hδ₂, fun a ha _ ↦ ?_⟩
      have hSa_ge := hS_anti ha.1 ha₀ ha.2.le
      have hSa_le : S a ≤ S a₀ + ε / 2 := hS_le (add_nonneg
        ((hf0 bStar (ha₀.trans hbStar)).trans hSa₀.symm.le) (half_pos hε).le) fun b hb ↦ by
        by_cases hba₀ : a₀ ≤ b
        · exact (hle_S ha₀ hba₀).trans (le_add_of_nonneg_right (half_pos hε).le)
        · exact (hbd b ⟨by linarith [Set.mem_Ici.mp hb], lt_of_not_ge hba₀⟩).trans
            (add_le_add (hle_S ha₀ (Set.mem_Ici.mpr le_rfl)) le_rfl)
      rw [abs_of_nonneg (sub_nonneg.mpr hSa_ge)]; linarith
  rcases hright_ex with ⟨δ₁, hδ₁, hr⟩; rcases hleft_ex with ⟨δ₂, hδ₂, hl⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist; by_cases haa₀ : a₀ ≤ a
  · exact hr a haa₀ (by linarith [le_abs_self (a - a₀), min_le_left δ₁ δ₂])
  · exact hl a ⟨ha, lt_of_not_ge haa₀⟩ (by linarith [neg_le_abs (a - a₀), min_le_right δ₁ δ₂])

private lemma continuousOn_finiteRandStoppingCost_c_succ_of {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ)
    (hsup : ∀ z ≥ 0, ContinuousOn (fun a ↦ supRandGain P₀ P₁ k z a) (Set.Ici 1))
    {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (fun c ↦ finiteRandStoppingCost P₀ P₁ z c (k + 1)) (Set.Ici 0) := by
  have hIcc : ∀ (n : ℕ) (w : ℝ), 0 ≤ w →
      ContinuousOn (fun c ↦ finiteRandStoppingCost P₀ P₁ w c (k + 1)) (Set.Icc 0 (n + 1)) := by
    intro n; induction n with
    | zero =>
      intro w hw
      have hlin : ContinuousOn (fun c : ℝ ↦ kwCap w - c * supRandGain P₀ P₁ k w 1)
          (Set.Icc 0 ((0 : ℕ) + 1 : ℝ)) := by fun_prop
      refine hlin.congr fun c hc ↦ ?_; rw [Nat.cast_zero, zero_add] at hc
      rcases eq_or_lt_of_le hc.2 with rfl | hc1
      · have hrg := randGain_le_supRandGain P₀ P₁ hw le_rfl (Set.mem_Ici.mpr le_rfl) k
        rw [randGain_apply, div_one] at hrg
        dsimp only; rw [finiteRandStoppingCost_succ_one_le hP hw le_rfl k]
        simp only [sub_self, finiteRandStoppingCost_zero_right] at hrg ⊢
        rw [min_eq_right (by linarith)]
      · exact finiteRandStoppingCost_succ_lt_one hP hw hc.1 hc1 k
    | succ n ih =>
      intro w hw
      have hterm₁ := continuousOn_integral_finiteRandStoppingCost_sub_one hP hw (k + 1) ih
        (s := Set.Icc (1 : ℝ) (n + 1 + 1)) fun _ hc ↦
          ⟨hc.1, sub_nonneg.mpr hc.1, by linarith [hc.2]⟩
      have hsub₂ : ContinuousOn (fun c ↦ finiteRandStoppingCost P₀ P₁ w c (k + 1))
          (Set.Icc 1 (n + 1 + 1)) :=
        (continuous_min.comp_continuousOn (hterm₁.prodMk (continuousOn_const.sub
          (continuousOn_id.mul ((hsup w hw).mono fun _ hc ↦ hc.1))))).congr fun c hc ↦
            finiteRandStoppingCost_succ_one_le hP hw hc.1 k
      have hunion : Set.Icc (0 : ℝ) (n + 1) ∪ Set.Icc 1 (n + 1 + 1) =
          Set.Icc (0 : ℝ) ((n + 1 : ℕ) + 1) := by
        push_cast; ext c; simp only [Set.mem_union, Set.mem_Icc]
        exact ⟨fun h ↦ h.elim (fun h' ↦ ⟨h'.1, h'.2.trans (by linarith)⟩)
            fun h' ↦ ⟨zero_le_one.trans h'.1, h'.2⟩,
          fun ⟨h0, h1⟩ ↦ (le_or_gt c 1).imp (fun hc1 ↦ ⟨h0, hc1.trans (by linarith)⟩)
            fun hc1 ↦ ⟨hc1.le, h1⟩⟩
      rw [← hunion]; exact (ih w hw).union_of_isClosed hsub₂ isClosed_Icc isClosed_Icc
  refine Metric.continuousOn_iff.mpr fun c₀ hc₀ ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousOn_iff.mp
    (hIcc ⌊c₀⌋₊ z hz) c₀ ⟨hc₀, (Nat.lt_floor_add_one c₀).le⟩ ε hε
  refine ⟨min δ₁ ((⌊c₀⌋₊ : ℝ) + 1 - c₀), lt_min hδ₁ (sub_pos.mpr (Nat.lt_floor_add_one c₀)),
    fun c hc hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  exact hclose c ⟨hc, by linarith [le_abs_self (c - c₀), min_le_right δ₁ ((⌊c₀⌋₊ : ℝ) + 1 - c₀)]⟩
    (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _))

private lemma randGain_zero_eq_of_mem_Ico {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {m : ℕ} (hm : 1 ≤ m)
    {b : ℝ} (hb : b ∈ Set.Ico (m : ℝ) (m + 1)) :
    randGain P₀ P₁ 0 z b =
      (kwCap z - ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (m - 1 : ℕ) 0 ∂P₀) /
        b := by
  rw [randGain_apply]; congr 2; refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
  exact finiteRandStoppingCost_zero_eq_of_mem_Ico hP (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀))
    (by rw [Nat.cast_sub hm, Nat.cast_one]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩)

private lemma exists_half_lt_randGain {P₀ P₁ : Measure X} {z a : ℝ} (k : ℕ)
    (hSpos : 0 < supRandGain P₀ P₁ k z a) :
    ∃ b₁ ∈ Set.Ici a, supRandGain P₀ P₁ k z a / 2 < randGain P₀ P₁ k z b₁ := by
  by_contra hnone; push Not at hnone
  linarith [supRandGain_le P₀ P₁ k z a (half_pos hSpos).le hnone]

private lemma exists_randGain_eq_supRandGain_zero {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    ∃ bStar ∈ Set.Ici a, randGain P₀ P₁ 0 z bStar = supRandGain P₀ P₁ 0 z a := by
  have hpiece : ∀ {m : ℕ} {b₁ b₂ : ℝ}, 1 ≤ m → b₁ ∈ Set.Ico (m : ℝ) (m + 1) →
      b₂ ∈ Set.Ico (m : ℝ) (m + 1) → b₁ ≤ b₂ →
      randGain P₀ P₁ 0 z b₂ ≤ randGain P₀ P₁ 0 z b₁ := fun {m b₁ b₂} hm hb₁ hb₂ hle ↦ by
    rw [randGain_zero_eq_of_mem_Ico hP hz hm hb₁, randGain_zero_eq_of_mem_Ico hP hz hm hb₂]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr
      (integral_finiteRandStoppingCost_stepLR_le_kwCap hP hz _ 0))
      (zero_lt_one.trans_le ((by exact_mod_cast hm : (1 : ℝ) ≤ m).trans hb₁.1)) hle
  let S := supRandGain P₀ P₁ 0 z a
  rcases eq_or_lt_of_le (supRandGain_nonneg hP hz ha 0) with hS0 | hSpos
  · exact ⟨a, Set.mem_Ici.mpr le_rfl, le_antisymm
      (randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr le_rfl) 0)
      (hS0 ▸ randGain_nonneg hP hz (zero_le_one.trans ha) 0)⟩
  · obtain ⟨b₁, hb₁_mem, hb₁⟩ := exists_half_lt_randGain 0 hSpos
    obtain ⟨M, hM⟩ := exists_nat_gt (max (2 / S) (max (⌊a⌋₊ + 1 : ℝ) b₁))
    have h2S : 2 / S < M := (le_max_left _ _).trans_lt hM
    have hMpos : (0 : ℝ) < M := (div_pos zero_lt_two hSpos).trans h2S
    have hMS : 1 / (M : ℝ) < S / 2 := by
      have h2MS : 2 < (M : ℝ) * S := (div_lt_iff₀ hSpos).mp h2S
      rw [div_lt_div_iff₀ hMpos zero_lt_two, one_mul]; linarith
    let T : Finset ℝ := insert a ((Finset.Icc (⌊a⌋₊ + 1) M).image (Nat.cast : ℕ → ℝ))
    obtain ⟨bStar, hbStar_mem, hbStar_max⟩ := T.exists_max_image (randGain P₀ P₁ 0 z)
      ⟨a, Finset.mem_insert_self a _⟩
    have hbStar_Ici : bStar ∈ Set.Ici a := by
      rcases Finset.mem_insert.mp hbStar_mem with rfl | hm
      · exact Set.mem_Ici.mpr le_rfl
      · rcases Finset.mem_image.mp hm with ⟨m, hmIcc, rfl⟩
        exact ((Nat.lt_floor_add_one a).trans_le
          (by exact_mod_cast (Finset.mem_Icc.mp hmIcc).1)).le
    have hle_M : ∀ b ∈ Set.Ici a, ⌊b⌋₊ ≤ M →
        randGain P₀ P₁ 0 z b ≤ randGain P₀ P₁ 0 z bStar := fun b hb hbM ↦ by
      by_cases hb_lt : b < (⌊a⌋₊ + 1 : ℝ)
      · exact (hpiece (Nat.le_floor (by exact_mod_cast ha))
          ⟨Nat.floor_le (zero_le_one.trans ha), Nat.lt_floor_add_one a⟩
          ⟨(Nat.floor_le (zero_le_one.trans ha)).trans hb, hb_lt⟩ hb).trans
          (hbStar_max a (Finset.mem_insert_self a _))
      · have hfl_ge : ⌊a⌋₊ + 1 ≤ ⌊b⌋₊ := Nat.le_floor (by push_cast; exact le_of_not_gt hb_lt)
        exact (hpiece (by omega) ⟨le_rfl, lt_add_one _⟩
          ⟨Nat.floor_le ((zero_le_one.trans ha).trans hb), Nat.lt_floor_add_one b⟩
          (Nat.floor_le ((zero_le_one.trans ha).trans hb))).trans
          (hbStar_max _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⌊b⌋₊, Finset.mem_Icc.mpr ⟨hfl_ge, hbM⟩, rfl⟩)))
    refine ⟨bStar, hbStar_Ici, le_antisymm (randGain_le_supRandGain P₀ P₁ hz ha hbStar_Ici 0)
      (supRandGain_le P₀ P₁ 0 z a ((randGain_nonneg hP hz (zero_le_one.trans ha) 0).trans
        (hbStar_max a (Finset.mem_insert_self a _))) fun b hb ↦ ?_)⟩
    by_cases hbM : ⌊b⌋₊ ≤ M
    · exact hle_M b hb hbM
    · have hMlt : (M : ℝ) < b := (lt_add_one (M : ℝ)).trans_le ((by exact_mod_cast
        (Nat.lt_of_not_le hbM) : (M : ℝ) + 1 ≤ ⌊b⌋₊).trans
        (Nat.floor_le ((zero_le_one.trans ha).trans hb)))
      have hMb₁ : b₁ < M := (le_max_of_le_right (le_max_right _ _)).trans_lt hM
      have hb₁_fl : ⌊b₁⌋₊ ≤ M := Nat.le_of_lt_succ ((Nat.floor_lt
        ((zero_le_one.trans ha).trans hb₁_mem)).mpr
        (hMb₁.trans (by exact_mod_cast Nat.lt_succ_self M)))
      exact ((randGain_le_inv hz (hMpos.trans hMlt) 0).trans
        (div_le_div_of_nonneg_left zero_le_one hMpos hMlt.le)).trans
        (hMS.le.trans (hb₁.le.trans (hle_M b₁ hb₁_mem hb₁_fl)))

private lemma exists_randGain_eq_supRandGain_of_cont {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) {z a : ℝ}
    (hz : 0 ≤ z) (ha : 1 ≤ a) (hcont : ContinuousOn (fun b ↦ randGain P₀ P₁ m z b) (Set.Ici 1)) :
    ∃ bStar ∈ Set.Ici a, randGain P₀ P₁ m z bStar = supRandGain P₀ P₁ m z a := by
  let S := supRandGain P₀ P₁ m z a
  rcases eq_or_lt_of_le (supRandGain_nonneg hP hz ha m) with hS0 | hSpos
  · exact ⟨a, Set.mem_Ici.mpr le_rfl, le_antisymm
      (randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr le_rfl) m)
      (hS0 ▸ randGain_nonneg hP hz (zero_le_one.trans ha) m)⟩
  · obtain ⟨b₁, hb₁_mem, hb₁⟩ := exists_half_lt_randGain m hSpos
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((tendsto_randGain_atTop hP hz m).eventually (Iio_mem_nhds (half_pos hSpos)))
    let M := max M₀ (max a b₁)
    have haM : a ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hb₁M : b₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨bStar, hbStar_mem, hbStar_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, haM⟩
      (hcont.mono fun b hb ↦ ha.trans hb.1)
    refine ⟨bStar, hbStar_mem.1, le_antisymm (randGain_le_supRandGain P₀ P₁ hz ha hbStar_mem.1 m)
      (supRandGain_le P₀ P₁ m z a ((randGain_nonneg hP hz (zero_le_one.trans ha) m).trans
        (hbStar_max ⟨le_rfl, haM⟩)) fun b hb ↦ ?_)⟩
    by_cases hbM : b ≤ M
    · exact hbStar_max ⟨hb, hbM⟩
    · have h1 := hM₀ b ((le_max_left _ _).trans (lt_of_not_ge hbM).le)
      have h2 : randGain P₀ P₁ m z b₁ ≤ randGain P₀ P₁ m z bStar := hbStar_max ⟨hb₁_mem, hb₁M⟩
      linarith

private lemma exists_and_continuous_step {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ) :
    (∀ z a, 0 ≤ z → 1 ≤ a →
      ∃ bStar ∈ Set.Ici a, randGain P₀ P₁ k z bStar = supRandGain P₀ P₁ k z a) ∧
    (∀ z ≥ 0, ContinuousOn (fun a ↦ supRandGain P₀ P₁ k z a) (Set.Ici 1)) ∧
    (∀ z ≥ 0, ContinuousOn (fun c ↦ finiteRandStoppingCost P₀ P₁ z c (k + 1)) (Set.Ici 0)) := by
  induction k with
  | zero =>
    have hmax := fun z a hz ha ↦ exists_randGain_eq_supRandGain_zero hP (z := z) (a := a) hz ha
    have hsup : ∀ z ≥ 0, ContinuousOn (fun a ↦ supRandGain P₀ P₁ 0 z a) (Set.Ici 1) := by
      intro z hz
      refine continuousOn_iSup_Ici
        (fun b hb ↦ randGain_nonneg hP hz (zero_le_one.trans hb) 0)
        (fun a ha ↦ let ⟨bStar, hbStar, hEq⟩ := hmax z a hz ha
          ⟨bStar, hbStar, fun b hb ↦ hEq ▸ randGain_le_supRandGain P₀ P₁ hz ha hb 0⟩) ?_ ?_
      · intro c₀ hc₀
        let m := ⌊c₀⌋₊; have hm : 1 ≤ m := Nat.le_floor (by norm_num; exact hc₀)
        let C := kwCap z - ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀)
          (m - 1 : ℕ) 0 ∂P₀
        have hc_div : ContinuousAt (fun b ↦ C / b) c₀ :=
          continuousAt_const.div continuousAt_id (zero_lt_one.trans_le hc₀).ne'
        refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
        obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hc_div ε hε
        refine ⟨min δ₁ ((m : ℝ) + 1 - c₀), lt_min hδ₁ (sub_pos.mpr (Nat.lt_floor_add_one c₀)),
          fun b hb hdist ↦ ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        rw [randGain_zero_eq_of_mem_Ico hP hz hm
            ⟨Nat.floor_le (zero_le_one.trans hc₀), Nat.lt_floor_add_one c₀⟩,
          randGain_zero_eq_of_mem_Ico hP hz hm
            ⟨(Nat.floor_le (zero_le_one.trans hc₀)).trans hb,
              by linarith [le_abs_self (b - c₀), min_le_right δ₁ ((m : ℝ) + 1 - c₀)]⟩]
        exact hclose (lt_of_lt_of_le hdist (min_le_left _ _))
      · intro c₀ hc₀ ε hε
        let m := ⌊c₀⌋₊; have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; exact hc₀.le)
        let j : ℕ := if (m : ℝ) = c₀ then m - 1 else m
        have hj1 : 1 ≤ j := by
          dsimp only [j]; split_ifs with hmc
          · by_contra h; have h1 : m = 1 := by omega
            rw [h1, Nat.cast_one] at hmc; linarith
          · exact hm1
        let C := kwCap z - ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀)
          (j - 1 : ℕ) 0 ∂P₀
        have hc_div : ContinuousAt (fun b ↦ C / b) c₀ :=
          continuousAt_const.div continuousAt_id (zero_lt_one.trans hc₀).ne'
        obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hc_div ε hε
        let δ₂ : ℝ := if (m : ℝ) = c₀ then 1 else c₀ - m
        have hδ₂ : 0 < δ₂ := by
          dsimp only [δ₂]; split_ifs with hmc
          · exact zero_lt_one
          · exact sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le (zero_le_one.trans hc₀.le)) hmc)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb ↦ ?_⟩
        have hb_ico : b ∈ Set.Ico (j : ℝ) (j + 1) := by
          have hlo : c₀ - δ₂ < b := by linarith [hb.1, min_le_right δ₁ δ₂]
          have hhi := hb.2; dsimp only [j, δ₂] at hlo ⊢; split_ifs at hlo ⊢ with hmc
          · rw [Nat.cast_sub hm1, Nat.cast_one]; exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, hhi.trans (Nat.lt_floor_add_one c₀)⟩
        rw [randGain_zero_eq_of_mem_Ico hP hz hj1 hb_ico]
        have hdist : dist b c₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb.2), neg_sub]
          linarith [hb.1, min_le_left δ₁ δ₂]
        have hcl := hclose hdist; rw [Real.dist_eq, abs_lt] at hcl
        have hle_c₀ : C / c₀ ≤ randGain P₀ P₁ 0 z c₀ := by
          rw [randGain_zero_eq_of_mem_Ico hP hz hm1
            ⟨Nat.floor_le (zero_le_one.trans hc₀.le), Nat.lt_floor_add_one c₀⟩]
          exact div_le_div_of_nonneg_right (sub_le_sub_left (integral_mono
            (integrable_finiteRandStoppingCost_stepLR hP hz _ 0)
            (integrable_finiteRandStoppingCost_stepLR hP hz _ 0) fun x₀ ↦
            antitone_finiteRandStoppingCost_c P₀ P₁ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) 0
              (by dsimp only [j]; split_ifs <;> exact_mod_cast (by omega : _ ≤ m - 1))) _)
            (zero_le_one.trans hc₀.le)
        linarith
    exact ⟨hmax, hsup, fun z hz ↦ continuousOn_finiteRandStoppingCost_c_succ_of hP 0 hsup hz⟩
  | succ k ih =>
    have hcont_b : ∀ z ≥ 0, ContinuousOn (fun b ↦ randGain P₀ P₁ (k + 1) z b) (Set.Ici 1) :=
      fun z hz ↦ ((continuousOn_const.sub (continuousOn_integral_finiteRandStoppingCost_sub_one
        hP hz (k + 1) ih.2.2 fun _ hb ↦ ⟨hb, sub_nonneg.mpr hb⟩)).div continuousOn_id
        fun b hb ↦ (zero_lt_one.trans_le hb).ne').congr fun b _ ↦
        (randGain_apply P₀ P₁ (k + 1) z b).symm
    have hmax : ∀ z a, 0 ≤ z → 1 ≤ a → ∃ bStar ∈ Set.Ici a,
        randGain P₀ P₁ (k + 1) z bStar = supRandGain P₀ P₁ (k + 1) z a :=
      fun z a hz ha ↦ exists_randGain_eq_supRandGain_of_cont hP (k + 1) hz ha (hcont_b z hz)
    have hsup : ∀ z ≥ 0, ContinuousOn (fun a ↦ supRandGain P₀ P₁ (k + 1) z a) (Set.Ici 1) :=
      fun z hz ↦ continuousOn_iSup_Ici
        (fun b hb ↦ randGain_nonneg hP hz (zero_le_one.trans hb) (k + 1))
        (fun a ha ↦ let ⟨bStar, hbStar, hEq⟩ := hmax z a hz ha
          ⟨bStar, hbStar, fun b hb ↦ hEq ▸ randGain_le_supRandGain P₀ P₁ hz ha hb (k + 1)⟩)
        (fun c₀ hc₀ ↦ ((hcont_b z hz).continuousWithinAt hc₀).mono fun b hb ↦ hc₀.trans hb)
        fun c₀ hc₀ ε hε ↦ by
          obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
            ((hcont_b z hz).continuousWithinAt hc₀.le) ε hε
          refine ⟨min δ (c₀ - 1), lt_min hδ (sub_pos.mpr hc₀), fun b hb ↦ ?_⟩
          have hb1 : b ∈ Set.Ici (1 : ℝ) :=
            Set.mem_Ici.mpr (by linarith [hb.1, min_le_right δ (c₀ - 1)])
          have hdist : dist b c₀ < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb.2), neg_sub]
            linarith [hb.1, min_le_left δ (c₀ - 1)]
          have hcl := hclose hb1 hdist; rw [Real.dist_eq, abs_lt] at hcl; linarith
    exact ⟨hmax, hsup, fun z hz ↦
      continuousOn_finiteRandStoppingCost_c_succ_of hP (k + 1) hsup hz⟩

/-- Attainment of the supremum in `\sup_{b \ge a} r_k(z, b)` for all `k : ℕ`, `z ≥ 0`, and
`a ≥ 1`. -/
theorem exists_randGain_eq_supRandGain {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    ∃ bStar ∈ Set.Ici a, randGain P₀ P₁ k z bStar = supRandGain P₀ P₁ k z a :=
  (exists_and_continuous_step hP k).1 z a hz ha

/-- Continuity of `c ↦ finiteRandStoppingCost P₀ P₁ z c (k + 1)` on `[0, ∞)` for every `k : ℕ`
and `z ≥ 0` under `P₁ ≪ P₀`. -/
theorem continuousOn_finiteRandStoppingCost_c {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (fun c ↦ finiteRandStoppingCost P₀ P₁ z c (k + 1)) (Set.Ici 0) :=
  (exists_and_continuous_step hP k).2.2 z hz

end RecursiveCharacterization

end Papers.arxiv_2605_31465
