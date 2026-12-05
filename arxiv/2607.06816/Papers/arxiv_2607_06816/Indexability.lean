module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06816.BacklogMonotonicity
public import Papers.arxiv_2607_06816.PriceRegularity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Indexability of the Single-Store Staffing POMDP and Priority Index Monotonicity

Formalization of the reduction lemma, indexability of the Lagrangian-relaxed single-store staffing
POMDP, priority-index breakpoint characterization, and priority-index backlog monotonicity from
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, *Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process* (`main.tex`, `arXiv:2607.06816v1`,
Sections 6.2–6.3 and Appendix A).

Combining the finite-choice envelope derivative of `qFunPrice` in `PriceRegularity.lean` with the
backlog monotonicity and bounded `v`-step increase of `optimalActionPrice` in
`BacklogMonotonicity.lean`, we prove by backward induction that
`s ↦ expectedDriversPrice m lam t s b` satisfies `HasBoundedStepGrowth m.v` at every period,
belief, and shadow price. The reduction lemma
then yields decreasing differences of `qFunPrice` in `(lam, a)` and antitonicity of
`optimalActionPrice` on `[0, ∞)`, establishing indexability. From a price-independent Lipschitz
bound on `valueFunPrice` in `s`, we prove finiteness and exact breakpoint characterization of
`priorityIndex`, together with its monotonicity in backlog and bounded `v`-step climb. All
declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Reduction lemma**:
  `Papers.arxiv_2607_06816.qFunPrice_diff_antitoneOn_of_stepGrowth`,
  `Papers.arxiv_2607_06816.qFunPrice_hasDecreasingDifferences_of_stepGrowth`,
  `Papers.arxiv_2607_06816.optimalActionPrice_antitoneOn_of_stepGrowth`,
  `Papers.arxiv_2607_06816.reduction_lemma`.
- **Single-store POMDP indexability**:
  `Papers.arxiv_2607_06816.hasBoundedStepGrowth_expectedDriversPrice`,
  `Papers.arxiv_2607_06816.qFunPrice_hasDecreasingDifferences`,
  `Papers.arxiv_2607_06816.single_store_indexable`,
  `Papers.arxiv_2607_06816.single_store_indexable_withShadowPrice`.
- **Priority index, finiteness, and breakpoint characterization**:
  `Papers.arxiv_2607_06816.priorityIndex`, `Papers.arxiv_2607_06816.priorityIndex_def`,
  `Papers.arxiv_2607_06816.valueFunPrice_sub_le_lipschitz`,
  `Papers.arxiv_2607_06816.qFunPrice_lt_aMin_of_large_price`,
  `Papers.arxiv_2607_06816.optimalActionPrice_eq_aMin_of_large_price`,
  `Papers.arxiv_2607_06816.nonempty_price_lt_set`,
  `Papers.arxiv_2607_06816.priorityIndex_nonneg`,
  `Papers.arxiv_2607_06816.priorityIndex_antitone_rank`,
  `Papers.arxiv_2607_06816.le_optimalActionPrice_iff_lt_priorityIndex`,
  `Papers.arxiv_2607_06816.priorityIndex_pos_iff_le_optimalAction`,
  `Papers.arxiv_2607_06816.priorityIndex_eq_zero_of_optimalAction_lt`,
  `Papers.arxiv_2607_06816.optimalActionPrice_eq_card_priorityIndex_gt`.
- **Priority index monotonicity and SuperGlovo witness**:
  `Papers.arxiv_2607_06816.priorityIndex_mono_backlog`,
  `Papers.arxiv_2607_06816.priorityIndex_step_le`,
  `Papers.arxiv_2607_06816.index_monotonicity`,
  `Papers.arxiv_2607_06816.superGlovo_indexable_and_index_monotone`,
  `Papers.arxiv_2607_06816.superGlovo_priorityIndex_one_two_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- Appendix A, `\label{lem:reduction}` (lines 1056–1078):
  `qFunPrice_diff_antitoneOn_of_stepGrowth`, `qFunPrice_hasDecreasingDifferences_of_stepGrowth`,
  `optimalActionPrice_antitoneOn_of_stepGrowth`, `reduction_lemma`.
- Section 6.2, `\label{prop:indexability}` (lines 789–792) and Appendix A proof
  (`\label{eq:D_decomp}`, lines 1080–1111):
  `hasBoundedStepGrowth_expectedDriversPrice`, `qFunPrice_hasDecreasingDifferences`,
  `single_store_indexable`, `single_store_indexable_withShadowPrice`.
- Section 6.3, `\label{eq:index}` (lines 812–818) and `\label{cor:index_monotone}` (lines 819–822,
  1113–1120): `priorityIndex`, `valueFunPrice_sub_le_lipschitz`,
  `optimalActionPrice_eq_aMin_of_large_price`, `nonempty_price_lt_set`, `priorityIndex_nonneg`,
  `priorityIndex_antitone_rank`, `le_optimalActionPrice_iff_lt_priorityIndex`,
  `priorityIndex_pos_iff_le_optimalAction`, `priorityIndex_eq_zero_of_optimalAction_lt`,
  `optimalActionPrice_eq_card_priorityIndex_gt`, `priorityIndex_mono_backlog`,
  `priorityIndex_step_le`, `index_monotonicity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Expectation helpers -/

section ExpectationHelpers

private lemma sum_weights_mul_sum_emission_const {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K)) (c : ℝ) :
    (∑ k : Fin K, b.weights k * ∑ x ∈ (Finset.Iic m.xMax).attach, c * m.emission t k x.1) = c := by
  have hinner : ∀ k : Fin K,
      (∑ x ∈ (Finset.Iic m.xMax).attach, c * m.emission t k x.1) = c := fun k ↦ by
    rw [← Finset.mul_sum, Finset.sum_attach (Finset.Iic m.xMax), m.hemission_sum t ht k, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, b.total_of_fintype, one_mul]

private lemma sum_weights_mul_sum_emission_le {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K))
    {f : {x // x ∈ Finset.Iic m.xMax} → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) :
    (∑ k : Fin K, b.weights k * ∑ x ∈ (Finset.Iic m.xMax).attach, f x * m.emission t k x.1) ≤
      c := by
  rw [← sum_weights_mul_sum_emission_const m ht b c]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
    (b.weights_nonneg k)
  exact mul_le_mul_of_nonneg_right (hf x) (m.hemission_nonneg t ht k x.1 (Finset.mem_Iic.mp x.2))

private lemma le_sum_weights_mul_sum_emission {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K))
    {f : {x // x ∈ Finset.Iic m.xMax} → ℝ} {c : ℝ} (hf : ∀ x, c ≤ f x) :
    c ≤ ∑ k : Fin K, b.weights k * ∑ x ∈ (Finset.Iic m.xMax).attach, f x * m.emission t k x.1 := by
  rw [← sum_weights_mul_sum_emission_const m ht b c]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
    (b.weights_nonneg k)
  exact mul_le_mul_of_nonneg_right (hf x) (m.hemission_nonneg t ht k x.1 (Finset.mem_Iic.mp x.2))

private lemma expectedDriversPrice_sub_eq_sum_attach {K : ℕ} (m : StaffingModel K) (lam : ℝ)
    {t : ℕ} (ht : t < m.T) (s₁ s₂ : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDriversPrice m lam t s₂ b - expectedDriversPrice m lam t s₁ b =
      ((optimalActionPrice m lam t s₂ b : ℝ) - (optimalActionPrice m lam t s₁ b : ℝ)) +
        ∑ k : Fin K, b.weights k *
          ∑ x ∈ (Finset.Iic m.xMax).attach,
            (expectedDriversPrice m lam (t + 1)
                (nextBacklog m.v s₂ x.1 (optimalActionPrice m lam t s₂ b))
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) -
              expectedDriversPrice m lam (t + 1)
                (nextBacklog m.v s₁ x.1 (optimalActionPrice m lam t s₁ b))
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
              m.emission t k x.1 := by
  rw [expectedDriversPrice_step_attach m lam ht s₂ b,
    expectedDriversPrice_step_attach m lam ht s₁ b, add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg (b.weights k * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

end ExpectationHelpers

/-! ### Reduction lemma (`lem:reduction`) -/

section ReductionLemma

/-- Antitonicity of discrete action differences in the shadow price: if
`expectedDriversPrice` at period `t + 1` has bounded `m.v`-step growth for every posterior belief
and nonnegative shadow price, then `lam ↦ qFunPrice m lam t s b (a + 1) - qFunPrice m lam t s b a`
is antitone on `Set.Ici 0`. -/
theorem qFunPrice_diff_antitoneOn_of_stepGrowth {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K))
    (hD : ∀ (b' : Convexity.StdSimplex ℝ (Fin K)) (lam : ℝ), 0 ≤ lam →
      HasBoundedStepGrowth m.v (fun s' ↦ expectedDriversPrice m lam (t + 1) s' b'))
    (a : ℕ) :
    AntitoneOn (fun lam ↦ qFunPrice m lam t s b (a + 1) - qFunPrice m lam t s b a)
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨E, hE_fin, hE⟩ := exists_finite_hasDerivAt_qFunPrice_diff m ht s b a
  refine Optimization.ComparativeStatics.antitoneOn_of_continuousOn_of_deriv_nonpos_compl_finite
    (convex_Ici (0 : ℝ)) (continuous_qFunPrice_diff_price m t s b a).continuousOn hE_fin
    fun lam hlam ↦ ?_
  refine ⟨_, ?_, hE lam hlam.2⟩
  have hsum_le :
      (∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
              (bayesUpdate m t ht b x hx) -
            expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x (a + 1))
              (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x) ≤ 1 := by
    refine (le_of_eq ?_).trans (sum_weights_mul_sum_emission_le m ht b fun x ↦
      ((hD (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) lam hlam.1).sub_le_one_of_le
        (nextBacklog_antitone_a m.v s x.1 (Nat.le_succ a))
        (nextBacklog_sub_le_v m.v s x.1 a)).2)
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.weights k * ·) ?_
    rw [← Finset.sum_attach (Finset.Iic m.xMax)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [dite_eq_left (Finset.mem_Iic.mp x.2)]
  linarith

/-- Decreasing differences of `qFunPrice` in `(lam, a)` on `Set.Ici 0 × Set.univ` from bounded
`m.v`-step growth of `expectedDriversPrice` at `t + 1`. -/
theorem qFunPrice_hasDecreasingDifferences_of_stepGrowth {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K))
    (hD : ∀ (b' : Convexity.StdSimplex ℝ (Fin K)) (lam : ℝ), 0 ≤ lam →
      HasBoundedStepGrowth m.v (fun s' ↦ expectedDriversPrice m lam (t + 1) s' b')) :
    PaperLib.Optimization.ComparativeStatics.HasDecreasingDifferencesOn
      (fun lam a ↦ qFunPrice m lam t s b a) (Set.Ici (0 : ℝ)) Set.univ :=
  PaperLib.Optimization.ComparativeStatics.hasDecreasingDifferencesOn_of_unit_step_nat_right
    fun _ h₁ _ h₂ hle a ↦
      qFunPrice_diff_antitoneOn_of_stepGrowth m ht s b hD a h₁ h₂ hle

/-- Antitonicity of `optimalActionPrice` on `Set.Ici 0` from bounded `m.v`-step growth of
`expectedDriversPrice` at `t + 1`. -/
theorem optimalActionPrice_antitoneOn_of_stepGrowth {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K))
    (hD : ∀ (b' : Convexity.StdSimplex ℝ (Fin K)) (lam : ℝ), 0 ≤ lam →
      HasBoundedStepGrowth m.v (fun s' ↦ expectedDriversPrice m lam (t + 1) s' b')) :
    AntitoneOn (fun lam ↦ optimalActionPrice m lam t s b) (Set.Ici (0 : ℝ)) :=
  Optimization.ComparativeStatics.antitoneOn_smallestArgmax_of_hasDecreasingDifferencesOn
    m.actionSet m.nonempty_actionSet (Set.subset_univ _)
    (qFunPrice_hasDecreasingDifferences_of_stepGrowth m ht s b hD)

/-- **Reduction Lemma**: for active period `t < m.T`, if
`s' ↦ expectedDriversPrice m lam (t + 1) s' b'` has bounded `m.v`-step growth for every posterior
belief `b'` and shadow price `0 ≤ lam`, then `qFunPrice` has decreasing differences in `(lam, a)` on
`Set.Ici 0 × Set.univ` and `optimalActionPrice` is antitone on `Set.Ici 0`. -/
theorem reduction_lemma {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T) (s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K))
    (hD : ∀ (b' : Convexity.StdSimplex ℝ (Fin K)) (lam : ℝ), 0 ≤ lam →
      HasBoundedStepGrowth m.v (fun s' ↦ expectedDriversPrice m lam (t + 1) s' b')) :
    PaperLib.Optimization.ComparativeStatics.HasDecreasingDifferencesOn
        (fun lam a ↦ qFunPrice m lam t s b a) (Set.Ici (0 : ℝ)) Set.univ ∧
      AntitoneOn (fun lam ↦ optimalActionPrice m lam t s b) (Set.Ici (0 : ℝ)) :=
  ⟨qFunPrice_hasDecreasingDifferences_of_stepGrowth m ht s b hD,
   optimalActionPrice_antitoneOn_of_stepGrowth m ht s b hD⟩

end ReductionLemma

/-! ### Indexability of the single-store POMDP (`prop:indexability`) -/

section Indexability

private lemma hasBoundedStepGrowth_expectedDriversPrice_step {K : ℕ} (m : StaffingModel K)
    (lam : ℝ) {t : ℕ} (ht : t < m.T)
    (hD : ∀ b' : Convexity.StdSimplex ℝ (Fin K),
      HasBoundedStepGrowth m.v (fun s' ↦ expectedDriversPrice m lam (t + 1) s' b'))
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    HasBoundedStepGrowth m.v (fun s ↦ expectedDriversPrice m lam t s b) := by
  let contDiff (s₁ a₁ s₂ a₂ : ℕ) : ℝ :=
    ∑ k : Fin K, b.weights k *
      ∑ x ∈ (Finset.Iic m.xMax).attach,
        (expectedDriversPrice m lam (t + 1) (nextBacklog m.v s₂ x.1 a₂)
            (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) -
          expectedDriversPrice m lam (t + 1) (nextBacklog m.v s₁ x.1 a₁)
            (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
          m.emission t k x.1
  refine ⟨monotone_nat_of_le_succ fun s ↦ ?_, fun s ↦ ?_⟩
  · have hstep := optimalActionPrice_succ_le_add_one m lam ht b s
    set a₀ := optimalActionPrice m lam t s b
    set a₁ := optimalActionPrice m lam t (s + 1) b
    have hdiff : expectedDriversPrice m lam t (s + 1) b - expectedDriversPrice m lam t s b =
        ((a₁ : ℝ) - (a₀ : ℝ)) + contDiff s a₀ (s + 1) a₁ :=
      expectedDriversPrice_sub_eq_sum_attach m lam ht s (s + 1) b
    obtain ha | ha : a₁ = a₀ ∨ a₁ = a₀ + 1 := by omega
    · have hcont : 0 ≤ contDiff s a₀ (s + 1) a₀ :=
        le_sum_weights_mul_sum_emission m ht b fun x ↦
          sub_nonneg.mpr ((hD _).1 (nextBacklog_mono_s m.v x.1 a₀ (Nat.le_succ s)))
      rw [ha] at hdiff
      linarith
    · have hcont : -1 ≤ contDiff s a₀ (s + 1) (a₀ + 1) := by
        refine le_sum_weights_mul_sum_emission m ht b fun x ↦ ?_
        have hv : 1 ≤ m.v := m.hv
        have hle : nextBacklog m.v (s + 1) x.1 (a₀ + 1) ≤ nextBacklog m.v s x.1 a₀ := by
          rw [nextBacklog_def, nextBacklog_def, Nat.mul_add, mul_one]; omega
        have hle_add : nextBacklog m.v s x.1 a₀ ≤ nextBacklog m.v (s + 1) x.1 (a₀ + 1) + m.v := by
          rw [nextBacklog_def, nextBacklog_def, Nat.mul_add, mul_one]; omega
        linarith [((hD (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))).sub_le_one_of_le
          hle hle_add).2]
      rw [ha, Nat.cast_add, Nat.cast_one] at hdiff
      linarith
  · have hstep := optimalActionPrice_step_le_add_one m lam ht b s
    set a₀ := optimalActionPrice m lam t s b
    set aᵥ := optimalActionPrice m lam t (s + m.v) b
    have hdiff : expectedDriversPrice m lam t (s + m.v) b - expectedDriversPrice m lam t s b =
        ((aᵥ : ℝ) - (a₀ : ℝ)) + contDiff s a₀ (s + m.v) aᵥ :=
      expectedDriversPrice_sub_eq_sum_attach m lam ht s (s + m.v) b
    obtain ha | ha : aᵥ = a₀ ∨ aᵥ = a₀ + 1 := by omega
    · have hcont : contDiff s a₀ (s + m.v) a₀ ≤ 1 := by
        refine sum_weights_mul_sum_emission_le m ht b fun x ↦ ?_
        have hle := nextBacklog_mono_s m.v x.1 a₀ (Nat.le_add_right s m.v)
        have hle_add : nextBacklog m.v (s + m.v) x.1 a₀ ≤ nextBacklog m.v s x.1 a₀ + m.v := by
          rw [nextBacklog_def, nextBacklog_def]; omega
        exact ((hD _).sub_le_one_of_le hle hle_add).2
      rw [ha] at hdiff
      dsimp only
      linarith
    · have hcont : contDiff s a₀ (s + m.v) (a₀ + 1) ≤ 0 :=
        sum_weights_mul_sum_emission_le m ht b fun x ↦ by rw [nextBacklog_add_v, sub_self]
      rw [ha, Nat.cast_add, Nat.cast_one] at hdiff
      dsimp only
      linarith

private lemma hasBoundedStepGrowth_expectedDriversPrice_aux {K : ℕ} (m : StaffingModel K)
    (lam : ℝ) :
    ∀ (rem : ℕ), rem ≤ m.T → ∀ (b : Convexity.StdSimplex ℝ (Fin K)),
      HasBoundedStepGrowth m.v (fun s ↦ expectedDriversPrice m lam (m.T - rem) s b)
  | 0, _, b =>
    (hasBoundedStepGrowth_zero m.v).congr fun s ↦ by simp [expectedDriversPrice_terminal]
  | rem + 1, hrem, b => by
    have ht : m.T - (rem + 1) < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    have hrem_le : rem ≤ m.T := by omega
    have hsucc : m.T - (rem + 1) + 1 = m.T - rem := by omega
    refine hasBoundedStepGrowth_expectedDriversPrice_step m lam ht (fun b' ↦ ?_) b
    rw [hsucc]
    exact hasBoundedStepGrowth_expectedDriversPrice_aux m lam rem hrem_le b'

/-- Backward-induction invariant for indexability: for every shadow
price `lam : ℝ`, period `t : ℕ`, and belief `b`, the expected remaining driver-hours functional
`s ↦ expectedDriversPrice m lam t s b` is non-decreasing with `m.v`-step growth at most `1`. -/
theorem hasBoundedStepGrowth_expectedDriversPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ)
    (t : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    HasBoundedStepGrowth m.v (fun s ↦ expectedDriversPrice m lam t s b) := by
  by_cases ht : t ≤ m.T
  · simpa only [Nat.sub_sub_self ht] using
      hasBoundedStepGrowth_expectedDriversPrice_aux m lam (m.T - t) (Nat.sub_le m.T t) b
  · exact (hasBoundedStepGrowth_zero m.v).congr fun s ↦
      (expectedDriversPrice_of_le m lam (le_of_not_ge ht) s b).symm

/-- Unconditional decreasing differences of `qFunPrice` in `(lam, a)` on `Set.Ici 0 × Set.univ`
during every active period `t < m.T`. -/
theorem qFunPrice_hasDecreasingDifferences {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    PaperLib.Optimization.ComparativeStatics.HasDecreasingDifferencesOn
      (fun lam a ↦ qFunPrice m lam t s b a) (Set.Ici (0 : ℝ)) Set.univ :=
  qFunPrice_hasDecreasingDifferences_of_stepGrowth m ht s b
    fun b' lam _ ↦ hasBoundedStepGrowth_expectedDriversPrice m lam (t + 1) b'

/-- **Indexability of the Single-Store POMDP**: for every active
period `t < m.T`, backlog `s`, and belief `b`, the optimal driver allocation
`lam ↦ optimalActionPrice m lam t s b` is non-increasing on `Set.Ici 0`. -/
theorem single_store_indexable {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    AntitoneOn (fun lam ↦ optimalActionPrice m lam t s b) (Set.Ici (0 : ℝ)) :=
  optimalActionPrice_antitoneOn_of_stepGrowth m ht s b
    fun b' lam _ ↦ hasBoundedStepGrowth_expectedDriversPrice m lam (t + 1) b'

/-- Indexability expressed directly on the Lagrangian-augmented model `m.withShadowPrice`:
raising a nonnegative shadow price `lam₁ ≤ lam₂` never increases the optimal driver count. -/
theorem single_store_indexable_withShadowPrice {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hle : lam₁ ≤ lam₂) :
    optimalAction (m.withShadowPrice hlam₂) t s b ≤
      optimalAction (m.withShadowPrice hlam₁) t s b := by
  rw [optimalAction_withShadowPrice, optimalAction_withShadowPrice]
  exact single_store_indexable m ht s b hlam₁ hlam₂ hle

end Indexability

/-! ### Priority index (`eq:index`), finiteness, and backlog monotonicity (`cor:index_monotone`) -/

section PriorityIndex

/-- Marginal driver priority index `Λ^(j)(s, b) = inf {lam ≥ 0 | a*_t(s, b; lam) < j}`. -/
noncomputable def priorityIndex {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (j : ℕ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ optimalActionPrice m lam t s b < j}

/-- Definitional equality for `priorityIndex`. -/
theorem priorityIndex_def {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (j : ℕ) :
    priorityIndex m t s b j =
      sInf {lam : ℝ | 0 ≤ lam ∧ optimalActionPrice m lam t s b < j} := rfl

private lemma valueAtRem_sub_le_lipschitz {K : ℕ} (m : StaffingModel K) (lam : ℝ) :
    ∀ (rem : ℕ) {s₁ s₂ : ℕ}, s₁ ≤ s₂ → ∀ (b : Convexity.StdSimplex ℝ (Fin K)),
      valueAtRem m lam rem s₁ b - valueAtRem m lam rem s₂ b ≤
        (m.cLost + (rem : ℝ) * m.cb) * ((s₂ - s₁ : ℕ) : ℝ)
  | 0, s₁, s₂, hs, b => by
    rw [valueAtRem_zero, valueAtRem_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_sub hs]
    ring_nf
    exact le_rfl
  | rem + 1, s₁, s₂, hs, b => by
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    let branch : ℕ → ℕ → ℝ := fun s a ↦
      ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
              valueAtRem m lam rem (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x
    have hv1 : valueAtRem m lam (rem + 1) s₁ b =
        m.actionSet.sup' m.nonempty_actionSet (branch s₁) := valueAtRem_succ m lam rem s₁ b
    have hv2 : valueAtRem m lam (rem + 1) s₂ b =
        m.actionSet.sup' m.nonempty_actionSet (branch s₂) := valueAtRem_succ m lam rem s₂ b
    obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := Finset.exists_mem_eq_sup' m.nonempty_actionSet (branch s₁)
    have hle2 : branch s₂ a₁ ≤ valueAtRem m lam (rem + 1) s₂ b := by
      rw [hv2]; exact Finset.le_sup' (f := branch s₂) ha₁_mem
    have hdiff_eq :
        branch s₁ a₁ - branch s₂ a₁ =
          ∑ k : Fin K, b.weights k *
            ∑ x ∈ (Finset.Iic m.xMax).attach,
              ((periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s₁ a₁ x.1 -
                  periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s₂ a₁ x.1) +
                (valueAtRem m lam rem (nextBacklog m.v s₁ x.1 a₁)
                    (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) -
                  valueAtRem m lam rem (nextBacklog m.v s₂ x.1 a₁)
                    (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)))) *
                m.emission t k x.1 := by
      dsimp only [branch]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_attach (Finset.Iic m.xMax)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [dite_eq_left (Finset.mem_Iic.mp x.2), dite_eq_left (Finset.mem_Iic.mp x.2)]
      ring
    have hbranch_le :
        branch s₁ a₁ - branch s₂ a₁ ≤
          (m.cLost + ((rem + 1 : ℕ) : ℝ) * m.cb) * ((s₂ - s₁ : ℕ) : ℝ) := by
      rw [hdiff_eq]
      refine sum_weights_mul_sum_emission_le m ht b fun x ↦ ?_
      have hrew_le :
          periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s₁ a₁ x.1 -
            periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s₂ a₁ x.1 ≤
              m.cb * ((s₂ - s₁ : ℕ) : ℝ) := by
        rw [periodRewardRaw_eq_netMargin, periodRewardRaw_eq_netMargin, Nat.cast_sub hs]
        have hmin_nat : min (x.1 + s₁) (m.v * a₁) ≤ min (x.1 + s₂) (m.v * a₁) := by omega
        have hmin : ((min (x.1 + s₁) (m.v * a₁) : ℕ) : ℝ) ≤
            ((min (x.1 + s₂) (m.v * a₁) : ℕ) : ℝ) := by exact_mod_cast hmin_nat
        push_cast at hmin
        linarith [mul_le_mul_of_nonneg_left hmin m.hq.le]
      have hnb_le := nextBacklog_mono_s m.v x.1 a₁ hs
      have hnb_sub : nextBacklog m.v s₂ x.1 a₁ - nextBacklog m.v s₁ x.1 a₁ ≤ s₂ - s₁ := by
        rw [nextBacklog_def, nextBacklog_def]; omega
      have hcont_ih := valueAtRem_sub_le_lipschitz m lam rem hnb_le
        (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))
      have hcoeff_nn : 0 ≤ m.cLost + (rem : ℝ) * m.cb :=
        add_nonneg m.hclost.le (mul_nonneg (Nat.cast_nonneg rem) m.hcb.le)
      have hcont_le := hcont_ih.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnb_sub) hcoeff_nn)
      push_cast
      linarith
    linarith [hv1, ha₁_eq]

/-- Shadow-price-independent Lipschitz bound for `valueFunPrice` in the backlog `s`:
for every shadow price `lam : ℝ`, period `t : ℕ`, backlogs `s₁ ≤ s₂`, and belief `b`,
`valueFunPrice m lam t s₁ b - valueFunPrice m lam t s₂ b ≤
(m.cLost + (m.T - t) * m.cb) * (s₂ - s₁)`. -/
theorem valueFunPrice_sub_le_lipschitz {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t : ℕ)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueFunPrice m lam t s₁ b - valueFunPrice m lam t s₂ b ≤
      (m.cLost + ((m.T - t : ℕ) : ℝ) * m.cb) * ((s₂ - s₁ : ℕ) : ℝ) :=
  valueAtRem_sub_le_lipschitz m lam (m.T - t) hs b

/-- Strict dominance of `m.aMin` over any strictly larger staffing action `a > m.aMin` once the
shadow price `lam` exceeds the marginal value of clearing `m.v` orders across the remaining
horizon. -/
theorem qFunPrice_lt_aMin_of_large_price {K : ℕ} (m : StaffingModel K) {lam : ℝ} {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {a : ℕ} (ha : m.aMin < a)
    (hlam : (m.v : ℝ) * (m.netMargin + m.cLost + ((m.T - (t + 1) : ℕ) : ℝ) * m.cb) - m.cₐ <
      lam) :
    qFunPrice m lam t s b a < qFunPrice m lam t s b m.aMin := by
  have hdiff_eq :
      qFunPrice m lam t s b a - qFunPrice m lam t s b m.aMin =
        ∑ k : Fin K, b.weights k *
          ∑ x ∈ (Finset.Iic m.xMax).attach,
            ((periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x.1 -
                periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s m.aMin x.1) +
              (valueFunPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
                  (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) -
                valueFunPrice m lam (t + 1) (nextBacklog m.v s x.1 m.aMin)
                  (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)))) *
              m.emission t k x.1 := by
    rw [qFunPrice_eq_sum_attach m lam ht s b a, qFunPrice_eq_sum_attach m lam ht s b m.aMin,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (b.weights k * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  set M : ℝ := (m.v : ℝ) * (m.netMargin + m.cLost + ((m.T - (t + 1) : ℕ) : ℝ) * m.cb) -
    m.cₐ - lam
  have hM_neg : M < 0 := by linarith
  have hda_pos : (0 : ℝ) < ((a - m.aMin : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ha)
  have hle_M : qFunPrice m lam t s b a - qFunPrice m lam t s b m.aMin ≤
      M * ((a - m.aMin : ℕ) : ℝ) := by
    rw [hdiff_eq]
    refine sum_weights_mul_sum_emission_le m ht b fun x ↦ ?_
    have hva_add : m.v * m.aMin + m.v * (a - m.aMin) = m.v * a := by
      rw [← Nat.mul_add, Nat.add_sub_of_le ha.le]
    have hrew :
        periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x.1 -
          periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s m.aMin x.1 ≤
            ((m.v : ℝ) * m.netMargin - m.cₐ - lam) * ((a - m.aMin : ℕ) : ℝ) := by
      have hmin_nat : min (x.1 + s) (m.v * a) ≤ min (x.1 + s) (m.v * m.aMin) + m.v * (a - m.aMin) :=
        by omega
      have hmin : ((min (x.1 + s) (m.v * a) : ℕ) : ℝ) ≤
          ((min (x.1 + s) (m.v * m.aMin) : ℕ) : ℝ) + ((m.v * (a - m.aMin) : ℕ) : ℝ) := by
        exact_mod_cast hmin_nat
      push_cast at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin m.hq.le
      rw [Nat.cast_sub ha.le] at hmul
      rw [periodRewardRaw_eq_netMargin, periodRewardRaw_eq_netMargin, StaffingModel.netMargin_def,
        Nat.cast_sub ha.le]
      linarith
    have hnb_le := nextBacklog_antitone_a m.v s x.1 ha.le
    have hnb_sub : nextBacklog m.v s x.1 m.aMin - nextBacklog m.v s x.1 a ≤ m.v * (a - m.aMin) := by
      rw [nextBacklog_def, nextBacklog_def]; omega
    have hcont_lip := valueFunPrice_sub_le_lipschitz m lam (t + 1) hnb_le
      (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))
    have hcoeff_nn : 0 ≤ m.cLost + ((m.T - (t + 1) : ℕ) : ℝ) * m.cb :=
      add_nonneg m.hclost.le (mul_nonneg (Nat.cast_nonneg _) m.hcb.le)
    have hcast : ((nextBacklog m.v s x.1 m.aMin - nextBacklog m.v s x.1 a : ℕ) : ℝ) ≤
        (m.v : ℝ) * ((a - m.aMin : ℕ) : ℝ) := by exact_mod_cast hnb_sub
    have hcont := hcont_lip.trans (mul_le_mul_of_nonneg_left hcast hcoeff_nn)
    have hsum :
        ((m.v : ℝ) * m.netMargin - m.cₐ - lam) * ((a - m.aMin : ℕ) : ℝ) +
          (m.cLost + ((m.T - (t + 1) : ℕ) : ℝ) * m.cb) * ((m.v : ℝ) * ((a - m.aMin : ℕ) : ℝ)) =
        M * ((a - m.aMin : ℕ) : ℝ) := by dsimp only [M]; ring
    linarith
  linarith [mul_neg_of_neg_of_pos hM_neg hda_pos]

/-- For sufficiently large shadow price `lam`, the smallest optimal action collapses to the floor
`m.aMin`. -/
theorem optimalActionPrice_eq_aMin_of_large_price {K : ℕ} (m : StaffingModel K) {lam : ℝ} {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K))
    (hlam : (m.v : ℝ) * (m.netMargin + m.cLost + ((m.T - (t + 1) : ℕ) : ℝ) * m.cb) - m.cₐ <
      lam) :
    optimalActionPrice m lam t s b = m.aMin := by
  rw [optimalActionPrice_def, Optimization.ComparativeStatics.smallestArgmax_eq_iff]
  refine ⟨m.mem_actionSet_iff.mpr ⟨le_rfl, m.ha⟩, fun a ha ↦ ?_, fun a ha hlt ↦ ?_⟩
  · rcases eq_or_lt_of_le (m.mem_actionSet_iff.mp ha).1 with rfl | ha_gt
    · exact le_rfl
    · exact (qFunPrice_lt_aMin_of_large_price m ht s b ha_gt hlam).le
  · have ha_ge := (m.mem_actionSet_iff.mp ha).1
    omega

/-- Nonemptiness of the priority-index threshold set
`{lam ≥ 0 | optimalActionPrice m lam t s b < j}` for every active period `t < m.T` and rank
`m.aMin < j`. -/
theorem nonempty_price_lt_set {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {j : ℕ} (hj : m.aMin < j) :
    {lam : ℝ | 0 ≤ lam ∧ optimalActionPrice m lam t s b < j}.Nonempty := by
  let bound : ℝ :=
    (m.v : ℝ) * (m.netMargin + m.cLost + ((m.T - (t + 1) : ℕ) : ℝ) * m.cb) - m.cₐ
  refine ⟨max 0 bound + 1, by linarith [le_max_left (0 : ℝ) bound], ?_⟩
  rw [optimalActionPrice_eq_aMin_of_large_price m ht s b
    (by linarith [le_max_right (0 : ℝ) bound])]
  exact hj

/-- Nonnegativity of `priorityIndex m t s b j` for every active period `t < m.T` and rank
`m.aMin < j`. -/
theorem priorityIndex_nonneg {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {j : ℕ} (hj : m.aMin < j) :
    0 ≤ priorityIndex m t s b j :=
  le_csInf (nonempty_price_lt_set m ht s b hj) fun _ h ↦ h.1

/-- Ordering of marginal driver priority indices: higher driver ranks carry
weakly smaller priority indices (`Λ^(j₂) ≤ Λ^(j₁)` for `m.aMin < j₁ ≤ j₂`). -/
theorem priorityIndex_antitone_rank {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {j₁ j₂ : ℕ} (hj₁ : m.aMin < j₁)
    (hj : j₁ ≤ j₂) :
    priorityIndex m t s b j₂ ≤ priorityIndex m t s b j₁ := by
  rw [priorityIndex_def, priorityIndex_def]
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (nonempty_price_lt_set m ht s b hj₁)
    fun _ h ↦ ⟨h.1, lt_of_lt_of_le h.2 hj⟩

/-- Breakpoint characterization of `priorityIndex`: for every active period
`t < m.T`, rank `m.aMin < j`, and shadow price `0 ≤ lam`, the store requests at least `j` drivers
at price `lam` if and only if `lam < priorityIndex m t s b j`. -/
theorem le_optimalActionPrice_iff_lt_priorityIndex {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {j : ℕ} (hj : m.aMin < j)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    j ≤ optimalActionPrice m lam t s b ↔ lam < priorityIndex m t s b j := by
  rw [priorityIndex_def]
  simpa only [optimalActionPrice_def] using
    Optimization.ComparativeStatics.le_smallestArgmax_iff_lt_sInf_of_antitoneOn
      (f := fun a lam ↦ qFunPrice m lam t s b a)
      (fun a _ ↦ (continuous_qFunPrice_price m t s b a).continuousOn)
      (single_store_indexable m ht s b) (nonempty_price_lt_set m ht s b hj) hlam

/-- Positivity characterization of `priorityIndex`: for `t < m.T` and `m.aMin < j`,
`priorityIndex m t s b j` is strictly positive if and only if `j ≤ optimalAction m t s b`. -/
theorem priorityIndex_pos_iff_le_optimalAction {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {j : ℕ} (hj : m.aMin < j) :
    0 < priorityIndex m t s b j ↔ j ≤ optimalAction m t s b :=
  (le_optimalActionPrice_iff_lt_priorityIndex m ht s b hj (le_refl (0 : ℝ))).symm

/-- Every driver rank strictly above the unpriced optimum `optimalAction m t s b` has priority
index `0`. -/
theorem priorityIndex_eq_zero_of_optimalAction_lt {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) {j : ℕ} (hj : m.aMin < j)
    (hlt : optimalAction m t s b < j) :
    priorityIndex m t s b j = 0 :=
  le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_refl (0 : ℝ), hlt⟩)
    (priorityIndex_nonneg m ht s b hj)

/-- Threshold-count representation of the optimal staffing policy when `m.aMin = 0`: at any
nonnegative shadow price `0 ≤ lam`, `optimalActionPrice m lam t s b` equals the number of ranks
`j ∈ Finset.Icc 1 (optimalAction m t s b)` whose priority index strictly exceeds `lam`. -/
theorem optimalActionPrice_eq_card_priorityIndex_gt {K : ℕ} (m : StaffingModel K)
    (haMin : m.aMin = 0) {t : ℕ} (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    optimalActionPrice m lam t s b =
      ((Finset.Icc 1 (optimalAction m t s b)).filter
        fun j ↦ lam < priorityIndex m t s b j).card := by
  have hk_le : optimalActionPrice m lam t s b ≤ optimalAction m t s b :=
    single_store_indexable m ht s b (le_refl (0 : ℝ)) hlam hlam
  have hfilter :
      (Finset.Icc 1 (optimalAction m t s b)).filter (fun j ↦ lam < priorityIndex m t s b j) =
        Finset.Icc 1 (optimalActionPrice m lam t s b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hj1, _⟩, hlt⟩ ↦ ⟨hj1,
      (le_optimalActionPrice_iff_lt_priorityIndex m ht s b (by omega) hlam).mpr hlt⟩,
      fun ⟨hj1, hjk⟩ ↦ ⟨⟨hj1, hjk.trans hk_le⟩,
        (le_optimalActionPrice_iff_lt_priorityIndex m ht s b (by omega) hlam).mp hjk⟩⟩
  rw [hfilter, Nat.card_Icc]
  omega

/-- First part of Priority Index Monotonicity: for every active
period `t < m.T`, belief `b`, and driver rank `m.aMin < j`, the priority index
`s ↦ priorityIndex m t s b j` is non-decreasing in the backlog `s`. -/
theorem priorityIndex_mono_backlog {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) {j : ℕ} (hj : m.aMin < j) :
    Monotone (fun s ↦ priorityIndex m t s b j) := fun s₁ s₂ hs ↦ by
  dsimp only
  rw [priorityIndex_def, priorityIndex_def]
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (nonempty_price_lt_set m ht s₂ b hj) fun lam hlam ↦
    ⟨hlam.1, lt_of_le_of_lt (monotone_optimalActionPrice m lam ht b hs) hlam.2⟩

/-- Second part of Priority Index Monotonicity: for every active
period `t < m.T`, belief `b`, rank `m.aMin < j`, and backlog `s`, adding `m.v` units of backlog
never lifts the `(j + 1)`-th priority index above the `j`-th priority index at backlog `s`. -/
theorem priorityIndex_step_le {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) {j : ℕ} (hj : m.aMin < j) (s : ℕ) :
    priorityIndex m t (s + m.v) b (j + 1) ≤ priorityIndex m t s b j := by
  rw [priorityIndex_def, priorityIndex_def]
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (nonempty_price_lt_set m ht s b hj) fun lam hlam ↦
    ⟨hlam.1, lt_of_le_of_lt (optimalActionPrice_step_le_add_one m lam ht b s).2
      (Nat.add_lt_add_right hlam.2 1)⟩

/-- **Priority Index Monotonicity**: for every active period
`t < m.T`, belief `b`, and driver rank `m.aMin < j`:
1. `s ↦ priorityIndex m t s b j` is non-decreasing in the backlog `s`; and
2. `priorityIndex m t (s + m.v) b (j + 1) ≤ priorityIndex m t s b j` for every backlog `s`. -/
theorem index_monotonicity {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) {j : ℕ} (hj : m.aMin < j) :
    Monotone (fun s ↦ priorityIndex m t s b j) ∧
      ∀ s : ℕ, priorityIndex m t (s + m.v) b (j + 1) ≤ priorityIndex m t s b j :=
  ⟨priorityIndex_mono_backlog m ht b hj, priorityIndex_step_le m ht b hj⟩

end PriorityIndex

/-! ### Concrete SuperGlovo end-to-end verification -/

section ConcreteSuperGlovo

/-- Concrete intended-domain witness of single-store indexability,
bounded `v`-step driver-hours growth, priority-index rank ordering, breakpoint characterization,
and priority-index monotonicity on `superGlovoBaseModel` and
`superGlovoPrior` at both active periods `t = 0` and `t = 1` for every rank `j ≥ 1`. -/
theorem superGlovo_indexable_and_index_monotone :
    ∀ t : ℕ, t = 0 ∨ t = 1 →
      (∀ s : ℕ,
        AntitoneOn (fun lam ↦ optimalActionPrice superGlovoBaseModel lam t s superGlovoPrior)
          (Set.Ici (0 : ℝ))) ∧
      (∀ lam : ℝ,
        HasBoundedStepGrowth 2
          (fun s ↦ expectedDriversPrice superGlovoBaseModel lam t s superGlovoPrior)) ∧
      (∀ {j : ℕ}, 1 ≤ j →
        Monotone (fun s ↦ priorityIndex superGlovoBaseModel t s superGlovoPrior j) ∧
        ∀ s : ℕ, priorityIndex superGlovoBaseModel t (s + 2) superGlovoPrior (j + 1) ≤
          priorityIndex superGlovoBaseModel t s superGlovoPrior j) ∧
      (∀ {s j₁ j₂ : ℕ}, 1 ≤ j₁ → j₁ ≤ j₂ →
        priorityIndex superGlovoBaseModel t s superGlovoPrior j₂ ≤
          priorityIndex superGlovoBaseModel t s superGlovoPrior j₁) ∧
      (∀ {s j : ℕ} {lam : ℝ}, 1 ≤ j → 0 ≤ lam →
        (j ≤ optimalActionPrice superGlovoBaseModel lam t s superGlovoPrior ↔
          lam < priorityIndex superGlovoBaseModel t s superGlovoPrior j)) := by
  intro t ht_cases
  have ht : t < superGlovoBaseModel.T := by change t < 2; omega
  exact ⟨fun s ↦ single_store_indexable superGlovoBaseModel ht s superGlovoPrior,
    fun lam ↦ hasBoundedStepGrowth_expectedDriversPrice superGlovoBaseModel lam t superGlovoPrior,
    fun {j} hj ↦ index_monotonicity superGlovoBaseModel ht superGlovoPrior hj,
    fun {_ j₁ _} hj₁ hj ↦
      priorityIndex_antitone_rank superGlovoBaseModel ht _ superGlovoPrior hj₁ hj,
    fun {_ _ _} hj hlam ↦
      le_optimalActionPrice_iff_lt_priorityIndex superGlovoBaseModel ht _ superGlovoPrior hj hlam⟩

/-- Exact non-degenerate evaluation of the first-driver priority index on `superGlovoBaseModel` at
the final active period `t = 1` and backlog `s = 2`: every belief yields `priorityIndex = 65`
(reflecting two guaranteed cleared orders worth `2 * (15 + 25) - 15 = 65`). -/
theorem superGlovo_priorityIndex_one_two_eq (b : Convexity.StdSimplex ℝ (Fin 3)) :
    priorityIndex superGlovoBaseModel 1 2 b 1 = 65 := by
  have ht : (1 : ℕ) < superGlovoBaseModel.T := by decide
  have hj : superGlovoBaseModel.aMin < 1 := by decide
  have hq_diff : ∀ (lam : ℝ) (a : ℕ),
      qFunPrice superGlovoBaseModel lam 1 2 b a - qFunPrice superGlovoBaseModel lam 1 2 b 0 =
        ∑ k : Fin 3, b.weights k *
          ∑ x ∈ (Finset.Iic superGlovoBaseModel.xMax).attach,
            (40 * (min ((x.1 : ℝ) + 2) (2 * (a : ℝ))) - (15 + lam) * (a : ℝ)) *
              superGlovoBaseModel.emission 1 k x.1 := fun lam a ↦ by
    rw [qFunPrice_eq_sum_attach superGlovoBaseModel lam ht 2 b a,
      qFunPrice_eq_sum_attach superGlovoBaseModel lam ht 2 b 0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hT2 : (1 : ℕ) + 1 = superGlovoBaseModel.T := rfl
    rw [hT2, valueFunPrice_terminal, valueFunPrice_terminal, periodRewardRaw_eq_netMargin,
      periodRewardRaw_eq_netMargin, nextBacklog_def, nextBacklog_def]
    have hp : superGlovoBaseModel.p = 20 := rfl
    have hcp : superGlovoBaseModel.cₚ = 5 := rfl
    have hca : superGlovoBaseModel.cₐ = 15 := rfl
    have hcb : superGlovoBaseModel.cb = 18 := rfl
    have hclost : superGlovoBaseModel.cLost = 25 := rfl
    have hv : superGlovoBaseModel.v = 2 := rfl
    rw [hp, hcp, hca, hcb, hclost, hv]
    have hnat : (x.1 + 2 - 2 * a) + min (x.1 + 2) (2 * a) = x.1 + 2 := by omega
    have hcast : ((x.1 + 2 - 2 * a : ℕ) : ℝ) + min ((x.1 : ℝ) + 2) (2 * (a : ℝ)) =
        (x.1 : ℝ) + 2 := by
      have h : ((x.1 + 2 - 2 * a : ℕ) : ℝ) + ((min (x.1 + 2) (2 * a) : ℕ) : ℝ) =
          (x.1 : ℝ) + 2 := by exact_mod_cast hnat
      push_cast at h
      exact h
    simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, Nat.sub_zero, Nat.cast_add]
    have hm0 : min ((x.1 : ℝ) + 2) 0 = 0 := min_eq_right (by positivity)
    rw [hm0]
    linear_combination -25 * hcast * superGlovoBaseModel.emission 1 k x.1
  have hle65 : priorityIndex superGlovoBaseModel 1 2 b 1 ≤ 65 := by
    rw [priorityIndex_def]
    refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨by norm_num, ?_⟩
    have hopt0 : optimalActionPrice superGlovoBaseModel 65 1 2 b = 0 := by
      rw [optimalActionPrice_def, Optimization.ComparativeStatics.smallestArgmax_eq_iff]
      refine ⟨by decide, fun a _ ↦ ?_, fun a _ hlt ↦ by omega⟩
      have hdiff_le :
          qFunPrice superGlovoBaseModel 65 1 2 b a -
            qFunPrice superGlovoBaseModel 65 1 2 b 0 ≤ 0 := by
        rw [hq_diff 65 a]
        refine sum_weights_mul_sum_emission_le superGlovoBaseModel ht b fun x ↦ ?_
        linarith [min_le_right ((x.1 : ℝ) + 2) (2 * (a : ℝ))]
      linarith
    rw [hopt0]; omega
  have hge65 : 65 ≤ priorityIndex superGlovoBaseModel 1 2 b 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hε65 : ε < 65
    · have hlam_nn : (0 : ℝ) ≤ 65 - ε := by linarith
      have hdiff_eq :
          qFunPrice superGlovoBaseModel (65 - ε) 1 2 b 1 -
            qFunPrice superGlovoBaseModel (65 - ε) 1 2 b 0 = ε := by
        rw [hq_diff (65 - ε) 1]
        conv_rhs => rw [← sum_weights_mul_sum_emission_const superGlovoBaseModel ht b ε]
        refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.weights k * ·) ?_
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Nat.cast_one, mul_one,
          min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) x.1])]
        ring
      have hone_le : 1 ≤ optimalActionPrice superGlovoBaseModel (65 - ε) 1 2 b := by
        have h1_mem : (1 : ℕ) ∈ superGlovoBaseModel.actionSet := by decide
        have hle_opt := le_qFunPrice_optimalActionPrice superGlovoBaseModel (65 - ε) 1 2 b h1_mem
        by_contra hlt; push Not at hlt
        have h0 : optimalActionPrice superGlovoBaseModel (65 - ε) 1 2 b = 0 := by omega
        rw [h0] at hle_opt; linarith
      linarith [(le_optimalActionPrice_iff_lt_priorityIndex superGlovoBaseModel ht 2 b hj
        hlam_nn).mp hone_le]
    · linarith [priorityIndex_nonneg superGlovoBaseModel ht 2 b hj]
  exact le_antisymm hle65 hge65

end ConcreteSuperGlovo

end Papers.arxiv_2607_06816
