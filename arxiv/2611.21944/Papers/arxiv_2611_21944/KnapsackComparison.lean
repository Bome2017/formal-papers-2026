module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitris Bertsimas, Danique de Moor, Dick den Hertog, Federica Donnini, "Decision-Weighted Limit
Theorems: Less Conservative Robust Optimization", arXiv:2611.21944 (v2),
https://arxiv.org/abs/2611.21944v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2611_21944/README.md. -/

public import Papers.arxiv_2611_21944.DualNormDominance
public import Papers.arxiv_2611_21944.WeightedCLT

/-!
# Knapsack Comparison of Weighted and Unweighted Robust Formulations

This module formalizes Section 5.1 of
`sn-article-12pages.tex` (`arXiv:2611.21944v2`): the $0$--$1$
knapsack test problem comparing the weighted and unweighted robust formulations with
$\eta_j = C \sigma_j$ and $p = 2$.

## Main declarations

* `Papers.arxiv_2611_21944.knapsackSupport`,
  `Papers.arxiv_2611_21944.knapsackIndicator`: support finset `S = {j | x j = 1}` and binary
  indicator vector of a finset `S`.
* `Papers.arxiv_2611_21944.mem_weightedFeasibleRegion_binary_iff`,
  `Papers.arxiv_2611_21944.mem_weightedFeasibleRegion_binary_iff_knapsackSupport`:
  exact reformulations of the weighted $0$--$1$ knapsack constraint
  (`\eqref{eq:knap weighted constraint}`).
* `Papers.arxiv_2611_21944.knapsackWeightedProtection`,
  `Papers.arxiv_2611_21944.knapsackUnweightedProtection`: weighted and unweighted knapsack
  protection terms $\pi_W(S)$ and $\pi_U(S)$ (`\eqref{eq:protection-terms}`).
* `Papers.arxiv_2611_21944.knapsackWeightedProtection_le_knapsackUnweightedProtection`:
  protection dominance $\pi_W(S) \le \pi_U(S)$.
* `Papers.arxiv_2611_21944.isGreatest_knapsackUnweightedProtection`,
  `Papers.arxiv_2611_21944.isGreatest_dotProduct_knapsackIndicator_unweighted`,
  `Papers.arxiv_2611_21944.mem_unweightedFeasibleRegion_binary_iff`:
  exact attainment of $\pi_U(S)$ over $\mathcal U_U^{(2)}$ and equivalence for the unweighted
  binary knapsack constraint.
* `Papers.arxiv_2611_21944.knapsackProtection_ratio_ge_inv_maxWeightRatio`: protection ratio bound
  $\pi_U(S) / \pi_W(S) \ge 1 / R(x)$ (`\eqref{eq:ratio-bound}`) when the individual bounds bind.
* `Papers.arxiv_2611_21944.knapsackComparison_witness`: concrete non-degenerate instantiation on
  `Fin 4`.

## Source correspondence

`sn-article-12pages.tex` (`\label{subsec:test-problem}`,
`arXiv:2611.21944v2`, lines 524--560):

* Binary support and weighted constraint (`\eqref{eq:knap weighted constraint}`, lines 534--537):
  `knapsackSupport`, `knapsackIndicator`, `diagEuclideanNorm_binary_eq_sqrt_sum`,
  `mem_weightedFeasibleRegion_binary_iff`,
  `mem_weightedFeasibleRegion_binary_iff_knapsackSupport`.
* Protection terms $\pi_W(S)$ and $\pi_U(S)$ (`\eqref{eq:protection-terms}`, lines 545--552):
  `knapsackWeightedProtection`, `knapsackUnweightedProtection`,
  `knapsackWeightedProtection_le_knapsackUnweightedProtection`,
  `isGreatest_knapsackUnweightedProtection`,
  `isGreatest_dotProduct_knapsackIndicator_unweighted`,
  `mem_unweightedFeasibleRegion_binary_iff`.
* Ratio bound (`\eqref{eq:ratio-bound}`, lines 552--559):
  `knapsackUnweightedProtection_div_knapsackWeightedProtection`, `sqrt_sum_sq_div_sup'_le`,
  `sqrt_sum_sq_div_sup'_eq_inv_maxWeightRatio`,
  `knapsackProtection_ratio_ge_inv_maxWeightRatio`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2611_21944

open scoped ENNReal

/-! ### Binary support and weighted knapsack constraint -/

section BinarySupport

/-- Support finset `{j | x j = 1}` of a binary decision vector `x : Fin n → ℝ`. -/
noncomputable def knapsackSupport {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ x j = 1)

/-- Definitional function equality for `knapsackSupport`. -/
lemma knapsackSupport_def {n : ℕ} :
    knapsackSupport (n := n) = fun x ↦ Finset.univ.filter (fun j ↦ x j = 1) := by
  rfl

/-- Membership characterization for `knapsackSupport`. -/
@[simp, grind =]
lemma mem_knapsackSupport_iff {n : ℕ} {x : Fin n → ℝ} {j : Fin n} :
    j ∈ knapsackSupport x ↔ x j = 1 := by
  simp [knapsackSupport]

/-- Binary indicator vector `j ↦ if j ∈ S then 1 else 0` of a finset `S : Finset (Fin n)`. -/
def knapsackIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun j ↦ if j ∈ S then 1 else 0

/-- Definitional function equality for `knapsackIndicator`. -/
lemma knapsackIndicator_def {n : ℕ} :
    knapsackIndicator (n := n) = fun S j ↦ if j ∈ S then 1 else 0 := by
  rfl

/-- Evaluation formula for `knapsackIndicator`. -/
@[simp, grind =]
lemma knapsackIndicator_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    knapsackIndicator S j = if j ∈ S then 1 else 0 := by
  rfl

/-- The support finset of `knapsackIndicator S` is `S`. -/
@[simp]
lemma knapsackSupport_knapsackIndicator {n : ℕ} (S : Finset (Fin n)) :
    knapsackSupport (knapsackIndicator S) = S := by
  ext j
  simp

/-- Every coordinate of `knapsackIndicator S` is `0` or `1`. -/
lemma knapsackIndicator_binary {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    knapsackIndicator S j = 0 ∨ knapsackIndicator S j = 1 := by
  by_cases hj : j ∈ S <;> simp [hj]

/-- A binary vector `x` equals the indicator vector of `knapsackSupport x`. -/
lemma knapsackIndicator_knapsackSupport {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    knapsackIndicator (knapsackSupport x) = x := by
  ext j
  rcases hx j with hj | hj <;> simp [hj]

/-- For a binary vector `x`, `∑ j, μ j * x j = ∑ j ∈ knapsackSupport x, μ j`. -/
theorem sum_mul_eq_sum_knapsackSupport {n : ℕ} (μ : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    ∑ j, μ j * x j = ∑ j ∈ knapsackSupport x, μ j := by
  rw [knapsackSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hx j with hj | hj <;> simp [hj]

/-- For a binary vector `x`, `diagEuclideanNorm σ x = √(∑ j, σ j ^ 2 * x j)`. -/
theorem diagEuclideanNorm_binary_eq_sqrt_sum {n : ℕ} (σ : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    diagEuclideanNorm σ x = √(∑ j, σ j ^ 2 * x j) := by
  rw [diagEuclideanNorm_eq_sqrt]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
  rcases hx j with hj | hj <;> simp [hj]

/-- For a binary vector `x`, `diagEuclideanNorm σ x = √(∑ j ∈ knapsackSupport x, σ j ^ 2)`. -/
theorem diagEuclideanNorm_binary_eq_sqrt_sum_support {n : ℕ} (σ : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    diagEuclideanNorm σ x = √(∑ j ∈ knapsackSupport x, σ j ^ 2) := by
  rw [diagEuclideanNorm_binary_eq_sqrt_sum σ hx, sum_mul_eq_sum_knapsackSupport _ hx]

private lemma norm_toLp_ofReal_two_eq_sqrt {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal 2) v‖ = √(∑ j, v j ^ 2) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2, PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
  change |v j| ^ 2 = v j ^ 2
  rw [sq_abs]

private lemma norm_toLp_ofReal_two_eq_diagEuclideanNorm {n : ℕ} (σ x : Fin n → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal 2) (fun j ↦ σ j * x j)‖ =
      diagEuclideanNorm σ x := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2, diagEuclideanNorm_apply]

end BinarySupport

/-! ### Protection terms and knapsack feasibility equivalences -/

section ProtectionTerms

/-- Weighted knapsack protection term `π_W(S) = C * √(∑ j ∈ S, σ j ^ 2)`. -/
noncomputable def knapsackWeightedProtection {n : ℕ} (σ : Fin n → ℝ) (C : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  C * √(∑ j ∈ S, σ j ^ 2)

/-- Definitional function equality for `knapsackWeightedProtection`. -/
lemma knapsackWeightedProtection_def {n : ℕ} :
    knapsackWeightedProtection (n := n) = fun σ C S ↦ C * √(∑ j ∈ S, σ j ^ 2) := by
  rfl

/-- Evaluation formula for `knapsackWeightedProtection`. -/
@[simp, grind =]
lemma knapsackWeightedProtection_apply {n : ℕ} (σ : Fin n → ℝ) (C : ℝ) (S : Finset (Fin n)) :
    knapsackWeightedProtection σ C S = C * √(∑ j ∈ S, σ j ^ 2) := by
  rfl

/-- `knapsackWeightedProtection` is nonnegative whenever `0 ≤ C`. -/
theorem knapsackWeightedProtection_nonneg {n : ℕ} (σ : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (S : Finset (Fin n)) :
    0 ≤ knapsackWeightedProtection σ C S :=
  mul_nonneg hC (Real.sqrt_nonneg _)

/-- Exact reformulation (`\eqref{eq:knap weighted constraint}`) of weighted robust feasibility for
binary decisions `x ∈ {0, 1}^n` in coordinate form. -/
theorem mem_weightedFeasibleRegion_binary_iff {n : ℕ} {μ σ : Fin n → ℝ} {C B : ℝ}
    {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    x ∈ weightedFeasibleRegion 2 {x | ∀ j, x j = 0 ∨ x j = 1} μ σ C B ↔
      ∑ j, μ j * x j + C * √(∑ j, σ j ^ 2 * x j) ≤ B := by
  rw [mem_weightedFeasibleRegion_iff, norm_toLp_ofReal_two_eq_diagEuclideanNorm,
    diagEuclideanNorm_binary_eq_sqrt_sum σ hx]
  exact and_iff_right hx

/-- Exact reformulation (`\eqref{eq:knap weighted constraint}`) of weighted robust feasibility for
binary decisions `x ∈ {0, 1}^n` in support form `S = knapsackSupport x`. -/
theorem mem_weightedFeasibleRegion_binary_iff_knapsackSupport {n : ℕ} {μ σ : Fin n → ℝ}
    {C B : ℝ} {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    x ∈ weightedFeasibleRegion 2 {x | ∀ j, x j = 0 ∨ x j = 1} μ σ C B ↔
      ∑ j ∈ knapsackSupport x, μ j +
        knapsackWeightedProtection σ C (knapsackSupport x) ≤ B := by
  rw [mem_weightedFeasibleRegion_binary_iff hx, sum_mul_eq_sum_knapsackSupport μ hx,
    knapsackWeightedProtection_apply, ← sum_mul_eq_sum_knapsackSupport (fun j ↦ σ j ^ 2) hx]

/-- Unweighted knapsack protection term
`π_U(S) = C * min (∑ j ∈ S, σ j) (√(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j)`. -/
noncomputable def knapsackUnweightedProtection {n : ℕ} (σ : Fin n → ℝ) (C : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  C * min (∑ j ∈ S, σ j) (√(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j)

/-- Definitional function equality for `knapsackUnweightedProtection`. -/
lemma knapsackUnweightedProtection_def {n : ℕ} :
    knapsackUnweightedProtection (n := n) =
      fun σ C S ↦ C * min (∑ j ∈ S, σ j) (√(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) := by
  rfl

/-- Evaluation formula for `knapsackUnweightedProtection`. -/
@[simp, grind =]
lemma knapsackUnweightedProtection_apply {n : ℕ} (σ : Fin n → ℝ) (C : ℝ) (S : Finset (Fin n)) :
    knapsackUnweightedProtection σ C S =
      C * min (∑ j ∈ S, σ j) (√(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) := by
  rfl

/-- `knapsackUnweightedProtection` is nonnegative whenever `0 ≤ C` and `0 ≤ σ j` for all `j`. -/
theorem knapsackUnweightedProtection_nonneg {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ j, 0 ≤ σ j)
    {C : ℝ} (hC : 0 ≤ C) (S : Finset (Fin n)) :
    0 ≤ knapsackUnweightedProtection σ C S := by
  rw [knapsackUnweightedProtection_apply]
  refine mul_nonneg hC (le_min (Finset.sum_nonneg fun j _ ↦ hσ j) ?_)
  exact add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ ↦ hσ j)

private lemma sum_sq_le_sq_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ S, f j ^ 2 ≤ (∑ j ∈ S, f j) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have hnonneg : 0 ≤ 2 * f a * ∑ j ∈ s, f j :=
      mul_nonneg (mul_nonneg zero_le_two (hf a)) (Finset.sum_nonneg fun j _ ↦ hf j)
    linarith

/-- Protection dominance (`π_W(S) ≤ π_U(S)`) for `0 ≤ C` and nonnegative `σ`. -/
theorem knapsackWeightedProtection_le_knapsackUnweightedProtection {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ j, 0 ≤ σ j) {C : ℝ} (hC : 0 ≤ C) (S : Finset (Fin n)) :
    knapsackWeightedProtection σ C S ≤ knapsackUnweightedProtection σ C S := by
  rw [knapsackWeightedProtection_apply, knapsackUnweightedProtection_apply]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hC
  · exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun j _ ↦ hσ j, sum_sq_le_sq_sum S hσ⟩
  · have hsub : √(∑ j ∈ S, σ j ^ 2) ≤ √(∑ j, σ j ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (σ j))
    linarith [Finset.sum_nonneg (s := Sᶜ) fun j _ ↦ hσ j]

/-- Exact characterization of `knapsackUnweightedProtection` as the maximum deviation
`∑ j ∈ S, (a j - μ j)` over `unweightedUncertaintySet 2 μ σ (fun j ↦ C * σ j) C`. -/
theorem isGreatest_knapsackUnweightedProtection {n : ℕ} (S : Finset (Fin n)) (μ : Fin n → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ j, 0 ≤ σ j) {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest
      ((fun a ↦ ∑ j ∈ S, (a j - μ j)) '' unweightedUncertaintySet 2 μ σ (fun j ↦ C * σ j) C)
      (knapsackUnweightedProtection σ C S) := by
  refine ⟨?_, ?_⟩
  · by_cases h_case : ∑ j ∈ S, σ j ≤ √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j
    · have hpi : knapsackUnweightedProtection σ C S = C * ∑ j ∈ S, σ j := by
        rw [knapsackUnweightedProtection_apply, min_eq_left h_case]
      by_cases h_sub : ∑ j ∈ S, σ j ≤ √(∑ j, σ j ^ 2)
      · let a : Fin n → ℝ := fun j ↦ if j ∈ S then μ j + C * σ j else μ j
        refine ⟨a, ?_, ?_⟩
        · rw [mem_unweightedUncertaintySet_iff, norm_toLp_ofReal_two_eq_sqrt]
          refine ⟨fun j ↦ ?_, ?_⟩
          · by_cases hj : j ∈ S
            · simp [a, hj, abs_of_nonneg (mul_nonneg hC (hσ j))]
            · simp [a, hj, mul_nonneg hC (hσ j)]
          · have hsum : ∑ j, (a j - μ j) = C * ∑ j ∈ S, σ j := by
              have hrew : (fun j ↦ a j - μ j) = fun j ↦ if j ∈ S then C * σ j else 0 := by
                ext j
                by_cases hj : j ∈ S <;> simp [a, hj]
              rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
            have hnn : 0 ≤ C * ∑ j ∈ S, σ j :=
              mul_nonneg hC (Finset.sum_nonneg fun j _ ↦ hσ j)
            rw [hsum, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left h_sub hC
        · dsimp only
          rw [hpi]
          have hS : ∑ j ∈ S, (a j - μ j) = ∑ j ∈ S, C * σ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [a, hj]
          rw [hS, ← Finset.mul_sum]
      · have h_lt : √(∑ j, σ j ^ 2) < ∑ j ∈ S, σ j := not_le.mp h_sub
        let D : ℝ := ∑ j ∈ Sᶜ, σ j
        have hD_pos : 0 < D := by linarith
        let α : ℝ := (∑ j ∈ S, σ j - √(∑ j, σ j ^ 2)) / D
        have hα_pos : 0 < α := div_pos (sub_pos.mpr h_lt) hD_pos
        have hα_le : α ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
        have hα_mul : α * D = ∑ j ∈ S, σ j - √(∑ j, σ j ^ 2) :=
          div_mul_cancel₀ _ hD_pos.ne'
        let a : Fin n → ℝ := fun j ↦ if j ∈ S then μ j + C * σ j else μ j - α * C * σ j
        refine ⟨a, ?_, ?_⟩
        · rw [mem_unweightedUncertaintySet_iff, norm_toLp_ofReal_two_eq_sqrt]
          refine ⟨fun j ↦ ?_, ?_⟩
          · by_cases hj : j ∈ S
            · simp [a, hj, abs_of_nonneg (mul_nonneg hC (hσ j))]
            · have hdiff : a j - μ j = -(α * (C * σ j)) := by
                simp [a, hj]
                ring
              have hnn : 0 ≤ α * (C * σ j) :=
                mul_nonneg hα_pos.le (mul_nonneg hC (hσ j))
              rw [hdiff, abs_neg, abs_of_nonneg hnn]
              exact mul_le_of_le_one_left (mul_nonneg hC (hσ j)) hα_le
          · have hsum : ∑ j, (a j - μ j) = C * √(∑ j, σ j ^ 2) := by
              rw [← Finset.sum_add_sum_compl S (fun j ↦ a j - μ j)]
              have h1 : ∑ j ∈ S, (a j - μ j) = C * ∑ j ∈ S, σ j := by
                have hcongr : ∑ j ∈ S, (a j - μ j) = ∑ j ∈ S, C * σ j := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  simp [a, hj]
                rw [hcongr, ← Finset.mul_sum]
              have h2 : ∑ j ∈ Sᶜ, (a j - μ j) = -(α * C * D) := by
                have hcongr : ∑ j ∈ Sᶜ, (a j - μ j) = ∑ j ∈ Sᶜ, (-(α * C * σ j)) := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hj' : j ∉ S := Finset.mem_compl.mp hj
                  simp [a, hj']
                rw [hcongr, Finset.sum_neg_distrib, ← Finset.mul_sum]
              rw [h1, h2]
              calc
                C * ∑ j ∈ S, σ j + -(α * C * D) = C * (∑ j ∈ S, σ j - α * D) := by ring
                _ = C * √(∑ j, σ j ^ 2) := by rw [hα_mul]; ring
            rw [hsum, abs_of_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))]
        · dsimp only
          rw [hpi]
          have hS : ∑ j ∈ S, (a j - μ j) = ∑ j ∈ S, C * σ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [a, hj]
          rw [hS, ← Finset.mul_sum]
    · have h_lt : √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j < ∑ j ∈ S, σ j := not_le.mp h_case
      have hpi :
          knapsackUnweightedProtection σ C S = C * (√(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) := by
        rw [knapsackUnweightedProtection_apply, min_eq_right h_lt.le]
      let Ssum : ℝ := ∑ j ∈ S, σ j
      have h_rhs_nn : 0 ≤ √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j :=
        add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ ↦ hσ j)
      have hSsum_pos : 0 < Ssum := h_rhs_nn.trans_lt h_lt
      let β : ℝ := (√(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) / Ssum
      have hβ_nn : 0 ≤ β := div_nonneg h_rhs_nn hSsum_pos.le
      have hβ_le : β ≤ 1 := (div_le_one hSsum_pos).mpr h_lt.le
      have hβ_mul : β * Ssum = √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j :=
        div_mul_cancel₀ _ hSsum_pos.ne'
      let a : Fin n → ℝ := fun j ↦ if j ∈ S then μ j + β * C * σ j else μ j - C * σ j
      refine ⟨a, ?_, ?_⟩
      · rw [mem_unweightedUncertaintySet_iff, norm_toLp_ofReal_two_eq_sqrt]
        refine ⟨fun j ↦ ?_, ?_⟩
        · by_cases hj : j ∈ S
          · have hdiff : a j - μ j = β * (C * σ j) := by
              simp [a, hj]
              ring
            have hnn : 0 ≤ β * (C * σ j) :=
              mul_nonneg hβ_nn (mul_nonneg hC (hσ j))
            rw [hdiff, abs_of_nonneg hnn]
            exact mul_le_of_le_one_left (mul_nonneg hC (hσ j)) hβ_le
          · have hdiff : a j - μ j = -(C * σ j) := by
              simp [a, hj]
            rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hC (hσ j))]
        · have hsum : ∑ j, (a j - μ j) = C * √(∑ j, σ j ^ 2) := by
            rw [← Finset.sum_add_sum_compl S (fun j ↦ a j - μ j)]
            have h1 : ∑ j ∈ S, (a j - μ j) = β * C * Ssum := by
              have hcongr : ∑ j ∈ S, (a j - μ j) = ∑ j ∈ S, β * C * σ j := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                simp [a, hj]
              rw [hcongr, ← Finset.mul_sum]
            have h2 : ∑ j ∈ Sᶜ, (a j - μ j) = -(C * ∑ j ∈ Sᶜ, σ j) := by
              have hcongr : ∑ j ∈ Sᶜ, (a j - μ j) = ∑ j ∈ Sᶜ, (-(C * σ j)) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hj' : j ∉ S := Finset.mem_compl.mp hj
                simp [a, hj']
              rw [hcongr, Finset.sum_neg_distrib, ← Finset.mul_sum]
            rw [h1, h2]
            calc
              β * C * Ssum + -(C * ∑ j ∈ Sᶜ, σ j) = C * (β * Ssum - ∑ j ∈ Sᶜ, σ j) := by ring
              _ = C * √(∑ j, σ j ^ 2) := by rw [hβ_mul]; ring
          rw [hsum, abs_of_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))]
      · dsimp only
        rw [hpi]
        have hS : ∑ j ∈ S, (a j - μ j) = β * C * Ssum := by
          have hcongr : ∑ j ∈ S, (a j - μ j) = ∑ j ∈ S, β * C * σ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [a, hj]
          rw [hcongr, ← Finset.mul_sum]
        rw [hS]
        calc
          β * C * Ssum = C * (β * Ssum) := by ring
          _ = C * (√(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) := by rw [hβ_mul]
  · rintro _ ⟨a, ha, rfl⟩
    rw [mem_unweightedUncertaintySet_iff, norm_toLp_ofReal_two_eq_sqrt] at ha
    have h1 : ∑ j ∈ S, (a j - μ j) ≤ C * ∑ j ∈ S, σ j := by
      calc
        ∑ j ∈ S, (a j - μ j) ≤ ∑ j ∈ S, |a j - μ j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ j ∈ S, C * σ j := Finset.sum_le_sum fun j _ ↦ ha.1 j
        _ = C * ∑ j ∈ S, σ j := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ j ∈ S, (a j - μ j) ≤ C * (√(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) := by
      have hsplit :
          ∑ j ∈ S, (a j - μ j) + ∑ j ∈ Sᶜ, (a j - μ j) = ∑ j, (a j - μ j) :=
        Finset.sum_add_sum_compl S (fun j ↦ a j - μ j)
      have hagg : ∑ j, (a j - μ j) ≤ C * √(∑ j, σ j ^ 2) :=
        (le_abs_self _).trans ha.2
      have hcompl : -(∑ j ∈ Sᶜ, (a j - μ j)) ≤ C * ∑ j ∈ Sᶜ, σ j := by
        calc
          -(∑ j ∈ Sᶜ, (a j - μ j)) = ∑ j ∈ Sᶜ, (-(a j - μ j)) := by
            rw [Finset.sum_neg_distrib]
          _ ≤ ∑ j ∈ Sᶜ, |a j - μ j| := Finset.sum_le_sum fun j _ ↦ neg_le_abs _
          _ ≤ ∑ j ∈ Sᶜ, C * σ j := Finset.sum_le_sum fun j _ ↦ ha.1 j
          _ = C * ∑ j ∈ Sᶜ, σ j := (Finset.mul_sum _ _ _).symm
      rw [mul_add]
      linarith
    rw [knapsackUnweightedProtection_apply, mul_min_of_nonneg _ _ hC]
    exact le_min h1 h2

private lemma sum_mul_knapsackIndicator {n : ℕ} (v : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ j, v j * knapsackIndicator S j = ∑ j ∈ S, v j := by
  have hrew : (fun j ↦ v j * knapsackIndicator S j) = fun j ↦ if j ∈ S then v j else 0 := by
    ext j
    by_cases hj : j ∈ S <;> simp [hj]
  rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]

/-- Greatest dot product of `knapsackIndicator S` over the unweighted uncertainty set
`unweightedUncertaintySet 2 μ σ (fun j ↦ C * σ j) C`. -/
theorem isGreatest_dotProduct_knapsackIndicator_unweighted {n : ℕ} (S : Finset (Fin n))
    (μ : Fin n → ℝ) {σ : Fin n → ℝ} (hσ : ∀ j, 0 ≤ σ j) {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest
      ((fun a ↦ ∑ j, a j * knapsackIndicator S j) ''
        unweightedUncertaintySet 2 μ σ (fun j ↦ C * σ j) C)
      (∑ j ∈ S, μ j + knapsackUnweightedProtection σ C S) := by
  have hmax := isGreatest_knapsackUnweightedProtection S μ hσ hC
  have hid : ∀ a : Fin n → ℝ,
      ∑ j, a j * knapsackIndicator S j = ∑ j ∈ S, μ j + ∑ j ∈ S, (a j - μ j) := fun a ↦ by
    rw [sum_mul_knapsackIndicator, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, ha_eq⟩ := hmax.1
    dsimp only at ha_eq
    refine ⟨a, ha, ?_⟩
    dsimp only
    rw [hid a, ha_eq]
  · rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [hid a]
    exact add_le_add_right (hmax.2 ⟨a, ha, rfl⟩) _

/-- Exact reformulation of unweighted robust feasibility for binary decisions `x ∈ {0, 1}^n` with
`η_j = C * σ_j` in terms of `knapsackUnweightedProtection`. -/
theorem mem_unweightedFeasibleRegion_binary_iff {n : ℕ} {μ σ : Fin n → ℝ} {C B : ℝ}
    (hC : 0 ≤ C) (hσ : ∀ j, 0 ≤ σ j) {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    x ∈ unweightedFeasibleRegion 2 {x | ∀ j, x j = 0 ∨ x j = 1} μ σ (fun j ↦ C * σ j) C B ↔
      ∑ j ∈ knapsackSupport x, μ j +
        knapsackUnweightedProtection σ C (knapsackSupport x) ≤ B := by
  have hη : ∀ j, 0 ≤ C * σ j := fun j ↦ mul_nonneg hC (hσ j)
  rw [mem_unweightedFeasibleRegion_iff_sSup_le hη hC]
  simp only [Set.mem_ofPred_eq, and_iff_right hx]
  have hmax := isGreatest_dotProduct_knapsackIndicator_unweighted (knapsackSupport x) μ hσ hC
  have h_eq :
      (fun a : Fin n → ℝ ↦ ∑ j, a j * x j) =
        fun a ↦ ∑ j, a j * knapsackIndicator (knapsackSupport x) j := by
    ext a
    rw [knapsackIndicator_knapsackSupport hx]
  rw [h_eq, hmax.csSup_eq]

end ProtectionTerms

/-! ### Protection ratio bound (`\eqref{eq:ratio-bound}`) -/

section RatioBound

/-- When the individual bounds bind (`∑ j ∈ S, σ j ≤ √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j`), the
protection ratio `π_U(S) / π_W(S)` equals `(∑ j ∈ S, σ j) / √(∑ j ∈ S, σ j ^ 2)`. -/
theorem knapsackUnweightedProtection_div_knapsackWeightedProtection {n : ℕ} {S : Finset (Fin n)}
    {σ : Fin n → ℝ} {C : ℝ} (hC : 0 < C)
    (hbind : ∑ j ∈ S, σ j ≤ √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) :
    knapsackUnweightedProtection σ C S / knapsackWeightedProtection σ C S =
      (∑ j ∈ S, σ j) / √(∑ j ∈ S, σ j ^ 2) := by
  rw [knapsackUnweightedProtection_apply, min_eq_left hbind, knapsackWeightedProtection_apply,
    mul_div_mul_left _ _ hC.ne']

/-- Cauchy-type `ℓ₁`--`ℓ₂`--`ℓ_∞` inequality (`\eqref{eq:ratio-bound}` middle step):
`√(∑ j ∈ S, σ j ^ 2) / S.sup' hS σ ≤ (∑ j ∈ S, σ j) / √(∑ j ∈ S, σ j ^ 2)`. -/
theorem sqrt_sum_sq_div_sup'_le {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) {σ : Fin n → ℝ}
    (hσ : ∀ j, 0 < σ j) :
    √(∑ j ∈ S, σ j ^ 2) / S.sup' hS σ ≤ (∑ j ∈ S, σ j) / √(∑ j ∈ S, σ j ^ 2) := by
  have ⟨j₀, hj₀⟩ := hS
  have hsup_pos : 0 < S.sup' hS σ := (hσ j₀).trans_le (Finset.le_sup' σ hj₀)
  have hsum_sq_pos : 0 < ∑ j ∈ S, σ j ^ 2 :=
    Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (hσ j)) ⟨j₀, hj₀⟩
  have hsqrt_pos : 0 < √(∑ j ∈ S, σ j ^ 2) := Real.sqrt_pos.mpr hsum_sq_pos
  have hle : ∑ j ∈ S, σ j ^ 2 ≤ S.sup' hS σ * ∑ j ∈ S, σ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' σ hj) (hσ j).le
  rw [div_le_div_iff₀ hsup_pos hsqrt_pos, ← sq,
    Real.sq_sqrt hsum_sq_pos.le]
  exact hle.trans_eq (mul_comm _ _)

/-- Exact identity `√(∑ j ∈ S, σ j ^ 2) / S.sup' hS σ = 1 / R(knapsackIndicator S)` for
nonempty `S` and positive `σ`. -/
theorem sqrt_sum_sq_div_sup'_eq_inv_maxWeightRatio {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    {σ : Fin n → ℝ} (hσ : ∀ j, 0 < σ j) :
    √(∑ j ∈ S, σ j ^ 2) / S.sup' hS σ =
      1 / maxWeightRatio σ (knapsackIndicator S) := by
  have ⟨j₀, hj₀⟩ := hS
  have : Nonempty (Fin n) := ⟨j₀⟩
  have hsup_pos : 0 < S.sup' hS σ := (hσ j₀).trans_le (Finset.le_sup' σ hj₀)
  have hD : ‖WithLp.toLp 2 (fun j ↦ σ j * knapsackIndicator S j)‖ = √(∑ j ∈ S, σ j ^ 2) := by
    rw [← diagEuclideanNorm_apply,
      diagEuclideanNorm_binary_eq_sqrt_sum_support σ (knapsackIndicator_binary S),
      knapsackSupport_knapsackIndicator]
  have hinf : ‖WithLp.toLp ⊤ (fun j ↦ σ j * knapsackIndicator S j)‖ = S.sup' hS σ := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun j ↦ ?_) (Finset.sup'_le _ _ fun j hj ↦ ?_)
    · change |σ j * knapsackIndicator S j| ≤ S.sup' hS σ
      by_cases hj : j ∈ S
      · simp [hj, abs_of_pos (hσ j), Finset.le_sup' σ hj]
      · simpa [hj] using hsup_pos.le
    · have hterm : σ j = ‖WithLp.toLp ⊤ (fun i ↦ σ i * knapsackIndicator S i) j‖ := by
        change σ j = |σ j * knapsackIndicator S j|
        simp [hj, abs_of_pos (hσ j)]
      rw [hterm]
      exact le_ciSup
        (Finite.bddAbove_range (fun i : Fin n ↦ ‖WithLp.toLp ⊤
          (fun k ↦ σ k * knapsackIndicator S k) i‖)) j
  rw [maxWeightRatio_apply, hinf, hD, one_div_div]

/-- **Protection ratio lower bound** (`\eqref{eq:ratio-bound}`): when `S` is nonempty, `σ > 0`,
`C > 0`, and the individual bounds bind (`∑ j ∈ S, σ j ≤ √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j`),
the unweighted-to-weighted protection ratio satisfies `1 / R(x) ≤ π_U(S) / π_W(S)` for
`x = knapsackIndicator S`. -/
theorem knapsackProtection_ratio_ge_inv_maxWeightRatio {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) {σ : Fin n → ℝ} (hσ : ∀ j, 0 < σ j) {C : ℝ} (hC : 0 < C)
    (hbind : ∑ j ∈ S, σ j ≤ √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) :
    1 / maxWeightRatio σ (knapsackIndicator S) ≤
      knapsackUnweightedProtection σ C S / knapsackWeightedProtection σ C S := by
  rw [knapsackUnweightedProtection_div_knapsackWeightedProtection hC hbind,
    ← sqrt_sum_sq_div_sup'_eq_inv_maxWeightRatio hS hσ]
  exact sqrt_sum_sq_div_sup'_le hS hσ

end RatioBound

/-! ### Non-vacuity intended-domain witness -/

section Witness

/-- Intended-domain non-vacuity witness on `Fin 4` with `σ = ![1, 1, 1, 1]`, `S = {0, 1}`, `C = 1`,
and `μ = 0`: verifies the binding condition `hbind`, exact protection values `π_W(S) = √2` and
`π_U(S) = 2`, `1 / R(x) = √2`, the ratio bound (`√2 ≤ 2 / √2`), and strict feasibility separation
at capacity `B = 3 / 2`. -/
theorem knapsackComparison_witness :
    let σ : Fin 4 → ℝ := ![1, 1, 1, 1]
    let S : Finset (Fin 4) := {0, 1}
    let μ : Fin 4 → ℝ := 0
    let x : Fin 4 → ℝ := knapsackIndicator S
    S.Nonempty ∧ (∀ j, 0 < σ j) ∧
      (∑ j ∈ S, σ j ≤ √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j) ∧
      knapsackWeightedProtection σ 1 S = √2 ∧
      knapsackUnweightedProtection σ 1 S = 2 ∧
      1 / maxWeightRatio σ x = √2 ∧
      1 / maxWeightRatio σ x ≤
        knapsackUnweightedProtection σ 1 S / knapsackWeightedProtection σ 1 S ∧
      x ∈ weightedFeasibleRegion 2 {y | ∀ j, y j = 0 ∨ y j = 1} μ σ 1 (3 / 2) ∧
      x ∉ unweightedFeasibleRegion 2 {y | ∀ j, y j = 0 ∨ y j = 1} μ σ (fun j ↦ 1 * σ j) 1
        (3 / 2) := by
  intro σ S μ x
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hσ : ∀ j : Fin 4, 0 < σ j := fun j ↦ by
    fin_cases j <;> simp [σ]
  have hS_sum : ∑ j ∈ S, σ j = 2 := by
    simp [S, σ]
    norm_num
  have hS_sq : ∑ j ∈ S, σ j ^ 2 = 2 := by
    simp [S, σ]
    norm_num
  have hall_sq : ∑ j : Fin 4, σ j ^ 2 = 4 := by
    simp [Fin.sum_univ_four, σ]
    norm_num
  have hSc_sum : ∑ j ∈ Sᶜ, σ j = 2 := by
    have hcomp : Sᶜ = ({2, 3} : Finset (Fin 4)) := by
      ext j
      fin_cases j <;> simp [S]
    rw [hcomp]
    simp [σ]
    norm_num
  have hbind : ∑ j ∈ S, σ j ≤ √(∑ j, σ j ^ 2) + ∑ j ∈ Sᶜ, σ j := by
    rw [hS_sum, hall_sq, hSc_sum]
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hW : knapsackWeightedProtection σ 1 S = √2 := by
    rw [knapsackWeightedProtection_apply, hS_sq, one_mul]
  have hU : knapsackUnweightedProtection σ 1 S = 2 := by
    rw [knapsackUnweightedProtection_apply, min_eq_left hbind, hS_sum, one_mul]
  have hR : 1 / maxWeightRatio σ x = √2 := by
    rw [← sqrt_sum_sq_div_sup'_eq_inv_maxWeightRatio hS hσ, hS_sq]
    have hsup : S.sup' hS σ = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) ?_
      · fin_cases j <;> simp [σ]
      · exact (Finset.le_sup' σ (by simp [S] : (0 : Fin 4) ∈ S)).trans' (by simp [σ])
    rw [hsup, div_one]
  have hratio : 1 / maxWeightRatio σ x ≤
      knapsackUnweightedProtection σ 1 S / knapsackWeightedProtection σ 1 S :=
    knapsackProtection_ratio_ge_inv_maxWeightRatio hS hσ one_pos hbind
  have h_feas_W : x ∈ weightedFeasibleRegion 2 {y | ∀ j, y j = 0 ∨ y j = 1} μ σ 1 (3 / 2) := by
    rw [mem_weightedFeasibleRegion_binary_iff_knapsackSupport (knapsackIndicator_binary S),
      knapsackSupport_knapsackIndicator, hW]
    have hμ0 : ∑ j ∈ S, μ j = 0 := by simp [μ]
    rw [hμ0, zero_add, Real.sqrt_le_iff]
    norm_num
  have h_not_U :
      x ∉ unweightedFeasibleRegion 2 {y | ∀ j, y j = 0 ∨ y j = 1} μ σ (fun j ↦ 1 * σ j) 1
        (3 / 2) := by
    rw [mem_unweightedFeasibleRegion_binary_iff zero_le_one (fun j ↦ (hσ j).le)
      (knapsackIndicator_binary S), knapsackSupport_knapsackIndicator, hU]
    have hμ0 : ∑ j ∈ S, μ j = 0 := by simp [μ]
    rw [hμ0, zero_add]
    norm_num
  exact ⟨hS, hσ, hbind, hW, hU, hR, hratio, h_feas_W, h_not_U⟩

end Witness

end Papers.arxiv_2611_21944
