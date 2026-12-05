module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Sy Mai, Richard J. La, Abdella Battou,
   Abderrahim Amlou, Cory Nunn, "On the Swapping Capacity of a Quantum Repeater",
   arXiv:2608.11429 (v1), https://arxiv.org/abs/2608.11429v1. Original paper licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode); copyright (c) 2026 the author(s).
   Source notice: "Any mention of commercial products in this paper is for information only; it
   does not imply any recommendation or endorsement by NIST. U.S. Government work not protected
   by U.S. copyright." Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or NIST is implied.
   See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Probability.Queueing.DoubleEndedPerishable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_11429.MultiMemoryCTMC
public import Papers.arxiv_2608_11429.QuantumNoiseFidelity

/-!
# Source Discrepancies, Counterexamples, and Repaired Statements

Formal analysis of three compiled source discrepancies in
`Final.tex` (arXiv:2608.11429v1), proved under standard Lean
axioms on the paper's canonical Markov-generator, birth–death, and quantum-state carriers:

1. **Section IV-C, Corollary 1 change of variables (`Final.tex`, lines 821–826)**:
   Setting `\tilde{\alpha}_i = (\lambda_{i|0}/\lambda_{1-i|0}) E_{1-i}` swaps indices in the
   rational rewrite of eq. (12), giving `22 / 31` vs. `5 / 7` at valid positive parameters
   (`erratum1_tildeAlpha_counterexample`); the exact coincidence locus is given in
   `erratum1_bdpThroughput_eq_sourceRewrite_iff` and the repaired identity in
   `erratum1_tildeAlpha_repair`.
2. **Section IV-C, Table I subscript mismatch (`Final.tex`, lines 743–746)**:
   Table I prints 1-based rate labels (`|n|\theta_1`, `n\theta_2`, `m_1\mu_1`, `m_2\mu_2`) for
   0-based state coordinates `(n, m_p, m_0, m_1)`. On the standing two-link domain `K₀ = K₁ = 1`
   with unit positive rates, reading `m_1 \mu_0` literally for queue-`0` resets (`m_0 > 0`) gives a
   conservative Markov generator (`isMarkovGenerator_literalTableIGenerator`) whose off-diagonal
   rate at `(0, 0, 1, 0) → default` is `0` instead of `1`
   (`erratum2_tableI_rate_discrepancy_unit_capacities`), and the unique stationary distribution
   `π_rep` of `repeaterCTMCGenerator` fails stationarity for `literalTableIGenerator`
   (`(π_rep ᵥ* Q_lit) default = -π_rep (0, 0, 1, 0) < 0`, so every stationary distribution of
   `Q_lit` differs from `π_rep`, `erratum2_tableI_stationary_discrepancy_unit_capacities`).
   Restoring consistent 0-based `m_0 \mu_0` yields the intended irreducible generator and unique
   strictly positive stationary distribution for all `1 ≤ K₀, 1 ≤ K₁`
   (`erratum2_tableI_repaired_irreducible`, `erratum2_tableI_repaired_unit_capacities`).
3. **Section V-B, eq. (19) missing lower bound (`Final.tex`, lines 950–954)**:
   Assuming only `F_{\rm req} < F_{\max}` (and printing `v_{0n}` for `v_{02}` in the denominator),
   eq. (19) claims `f_{e2e} \ge F_{\rm req} \iff A \le A_{\rm thr}`. For
   `F_{\rm req} \le (1 + v_{02}) / 4`, no finite real threshold exists
   (`erratum3_no_finite_threshold_of_le`, `erratum3_ageThreshold_counterexample`). Adding
   `(1 + v_{02}) / 4 < F_{\rm req}` with `v_{02}` restores the equivalence
   (`erratum3_ageThreshold_repair`), while `F_{\rm req} < F_{\max}` ensures `A_0 < A_{\rm thr}`
   (`erratum3_ageThreshold_strict_pos_budget`).
-/

@[expose] public section

namespace Papers.arxiv_2608_11429

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Fast-reset birth–death change-of-variables index swap -/

section ChangeOfVariablesErratum

/-- Swapped negative-index variable `(lam₀0 / lam₁ 0) * E₁` from the literal change of variables. -/
noncomputable def tildeAlpha0Source (K₁ : ℕ) (lam₁ : ℕ → ℝ) (lam₀0 W₁ : ℝ) : ℝ :=
  (lam₀0 / lam₁ 0) * bdpE1 K₁ lam₁ lam₀0 W₁
/-- Definitional expansion of `tildeAlpha0Source`. -/
theorem tildeAlpha0Source_def (K₁ : ℕ) (lam₁ : ℕ → ℝ) (lam₀0 W₁ : ℝ) :
    tildeAlpha0Source K₁ lam₁ lam₀0 W₁ = (lam₀0 / lam₁ 0) * bdpE1 K₁ lam₁ lam₀0 W₁ := rfl

/-- Swapped positive-index variable `(lam₁0 / lam₀ 0) * E₀` from the literal change of variables. -/
noncomputable def tildeAlpha1Source (K₀ : ℕ) (lam₀ : ℕ → ℝ) (lam₁0 W₀ : ℝ) : ℝ :=
  (lam₁0 / lam₀ 0) * bdpE0 K₀ lam₀ lam₁0 W₀
/-- Definitional expansion of `tildeAlpha1Source`. -/
theorem tildeAlpha1Source_def (K₀ : ℕ) (lam₀ : ℕ → ℝ) (lam₁0 W₀ : ℝ) :
    tildeAlpha1Source K₀ lam₀ lam₁0 W₀ = (lam₁0 / lam₀ 0) * bdpE0 K₀ lam₀ lam₁0 W₀ := rfl

/-- Fast-reset throughput obtained by substituting `tildeAlpha0Source` and `tildeAlpha1Source` into
the displayed rational change-of-variables formula. -/
noncomputable def bdpThroughputSourceRewrite (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ : ℝ) : ℝ :=
  q * (tildeAlpha0Source K₁ lam₁ (lam₀ 0) W₁ * lam₀ 0 +
        tildeAlpha1Source K₀ lam₀ (lam₁ 0) W₀ * lam₁ 0) /
    (1 + tildeAlpha0Source K₁ lam₁ (lam₀ 0) W₁ * (lam₀ 0 / lam₁ 0) +
      tildeAlpha1Source K₀ lam₀ (lam₁ 0) W₀ * (lam₁ 0 / lam₀ 0))
/-- Definitional expansion of `bdpThroughputSourceRewrite`. -/
theorem bdpThroughputSourceRewrite_def (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ) :
    bdpThroughputSourceRewrite q K₀ K₁ lam₀ lam₁ W₀ W₁ =
      q * (tildeAlpha0Source K₁ lam₁ (lam₀ 0) W₁ * lam₀ 0 +
            tildeAlpha1Source K₀ lam₀ (lam₁ 0) W₀ * lam₁ 0) /
        (1 + tildeAlpha0Source K₁ lam₁ (lam₀ 0) W₁ * (lam₀ 0 / lam₁ 0) +
          tildeAlpha1Source K₀ lam₀ (lam₁ 0) W₀ * (lam₁ 0 / lam₀ 0)) := rfl

/-- Concrete positive-parameter counterexample: at `K₀ = K₁ = 1`, `lam₀ ≡ 1`, `lam₁ ≡ 2`,
`W₀ = W₁ = 1`, and `q = 1`, `bdpThroughput` equals `5 / 7` while `bdpThroughputSourceRewrite`
equals `22 / 31`. -/
theorem erratum1_tildeAlpha_counterexample :
    bdpThroughput 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2) 1 1 = 5 / 7 ∧
    bdpThroughputSourceRewrite 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2) 1 1 = 22 / 31 ∧
    bdpThroughput 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2) 1 1 ≠
      bdpThroughputSourceRewrite 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2) 1 1 := by
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  have hE0 : bdpE0 1 (fun _ ↦ 1) 2 1 = 1 / 3 := by
    rw [bdpE0_def, doubleEndedBDPNegMass_def]
    simp only [hIcc, Finset.sum_singleton, Finset.prod_singleton]; norm_num
  have hE1 : bdpE1 1 (fun _ ↦ 2) 1 1 = 1 := by
    rw [bdpE1_def, doubleEndedBDPPosMass_def]
    simp only [hIcc, Finset.sum_singleton, Finset.prod_singleton]; norm_num
  have htrue : bdpThroughput 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2) 1 1 = 5 / 7 := by
    rw [bdpThroughput_def, hE0, hE1]; norm_num
  have hsrc : bdpThroughputSourceRewrite 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2) 1 1 = 22 / 31 := by
    rw [bdpThroughputSourceRewrite_def, tildeAlpha0Source_def, tildeAlpha1Source_def, hE0, hE1]
    norm_num
  exact ⟨htrue, hsrc, by rw [htrue, hsrc]; norm_num⟩

/-- Exact algebraic characterization of when `bdpThroughput` coincides with
`bdpThroughputSourceRewrite` under positive `q`, `lam₀ 0`, `lam₁ 0` and nonnegative masses. -/
theorem erratum1_bdpThroughput_eq_sourceRewrite_iff {q : ℝ} {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {W₀ W₁ : ℝ} (hq : 0 < q) (h0 : 0 < lam₀ 0) (h1 : 0 < lam₁ 0)
    (hE0 : 0 ≤ bdpE0 K₀ lam₀ (lam₁ 0) W₀) (hE1 : 0 ≤ bdpE1 K₁ lam₁ (lam₀ 0) W₁) :
    bdpThroughput q K₀ K₁ lam₀ lam₁ W₀ W₁ =
      bdpThroughputSourceRewrite q K₀ K₁ lam₀ lam₁ W₀ W₁ ↔
      lam₀ 0 = lam₁ 0 ∨
      (lam₁ 0 / lam₀ 0) * bdpE0 K₀ lam₀ (lam₁ 0) W₀ =
        (lam₀ 0 / lam₁ 0) * bdpE1 K₁ lam₁ (lam₀ 0) W₁ ∨
      (lam₁ 0 / lam₀ 0) * bdpE0 K₀ lam₀ (lam₁ 0) W₀ +
        (lam₀ 0 / lam₁ 0) * bdpE1 K₁ lam₁ (lam₀ 0) W₁ = 1 := by
  set a := lam₀ 0; set b := lam₁ 0; set E₀ := bdpE0 K₀ lam₀ b W₀; set E₁ := bdpE1 K₁ lam₁ a W₁
  have hD1 : 0 < 1 + E₀ + E₁ := by linarith
  have hD2 : 0 < 1 + (a / b * E₁) * (a / b) + (b / a * E₀) * (b / a) := by positivity
  have hdiff :
      q * (b * E₀ + a * E₁) * (1 + (a / b * E₁) * (a / b) + (b / a * E₀) * (b / a)) -
        q * (a / b * E₁ * a + b / a * E₀ * b) * (1 + E₀ + E₁) =
      q * (a - b) * (b / a * E₀ - a / b * E₁) * (1 - b / a * E₀ - a / b * E₁) := by
    field_simp [h0.ne', h1.ne']; ring
  rw [bdpThroughput_def, bdpThroughputSourceRewrite_def, tildeAlpha0Source_def,
    tildeAlpha1Source_def, div_eq_div_iff hD1.ne' hD2.ne', ← sub_eq_zero, hdiff]
  simp only [mul_eq_zero, hq.ne', false_or, sub_eq_zero]
  rw [or_assoc]
  exact or_congr_right (or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Sharp repaired change-of-variables identity for `bdpThroughput` using `tildeAlpha0` and
`tildeAlpha1` whenever `lam₀ 0 ≠ 0` and `lam₁ 0 ≠ 0`. -/
theorem erratum1_tildeAlpha_repair (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ)
    (h0 : lam₀ 0 ≠ 0) (h1 : lam₁ 0 ≠ 0) :
    bdpThroughput q K₀ K₁ lam₀ lam₁ W₀ W₁ =
      q * (tildeAlpha0 K₀ lam₀ (lam₁ 0) W₀ * lam₀ 0 +
            tildeAlpha1 K₁ lam₁ (lam₀ 0) W₁ * lam₁ 0) /
        (1 + tildeAlpha0 K₀ lam₀ (lam₁ 0) W₀ * (lam₀ 0 / lam₁ 0) +
          tildeAlpha1 K₁ lam₁ (lam₀ 0) W₁ * (lam₁ 0 / lam₀ 0)) :=
  bdpThroughput_eq_tildeAlpha q K₀ K₁ lam₀ lam₁ W₀ W₁ h0 h1

end ChangeOfVariablesErratum

/-! ### 2. Transition-table reset-subscript mismatch -/

section TransitionTableErratum

/-- Off-diagonal transition rate kernel identical to `doubleEndedQueueOffDiagRate` except that
queue-`0` memory resets (`m₀ > 0`) use the literal mismatched rate `(m₁ : ℝ) * μ₀`. -/
def literalTableIOffDiagRate (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    (s t : DoubleEndedQueueState K₀ K₁) : ℝ :=
  if 0 < s.1.2.2.1 ∧ t.1 = (s.1.1, s.1.2.1, s.1.2.2.1 - 1, s.1.2.2.2) then (s.1.2.2.2 : ℝ) * μ₀
  else doubleEndedQueueOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t
/-- Definitional expansion of `literalTableIOffDiagRate`. -/
theorem literalTableIOffDiagRate_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (θ₀ θ₁ μ₀ μ₁ μₚ : ℝ)
    (s t : DoubleEndedQueueState K₀ K₁) :
    literalTableIOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t =
      if 0 < s.1.2.2.1 ∧ t.1 = (s.1.1, s.1.2.1, s.1.2.2.1 - 1, s.1.2.2.2) then
        (s.1.2.2.2 : ℝ) * μ₀
      else doubleEndedQueueOffDiagRate K₀ K₁ lam₀ lam₁ θ₀ θ₁ μ₀ μ₁ μₚ s t := rfl

/-- Conservative CTMC generator built from `literalTableIOffDiagRate` via `stdRateMatrix`. -/
noncomputable def literalTableIGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ T₀ T₁ T_swp : ℝ) :
    Matrix (DoubleEndedQueueState K₀ K₁) (DoubleEndedQueueState K₀ K₁) ℝ :=
  stdRateMatrix (literalTableIOffDiagRate K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹)
/-- Definitional expansion of `literalTableIGenerator`. -/
theorem literalTableIGenerator_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ) :
    literalTableIGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp =
      stdRateMatrix (literalTableIOffDiagRate K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹) := rfl

/-- `literalTableIGenerator` is a genuine conservative Markov generator under nonnegative active
arrival rates and positive mean holding, reset, and swapping times. -/
theorem isMarkovGenerator_literalTableIGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ T₀ T₁ T_swp : ℝ) (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hTswp : 0 < T_swp) :
    (literalTableIGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp).IsMarkovGenerator := by
  have hrep := isMarkovGenerator_repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
    hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hTswp
  rw [literalTableIGenerator_def, isMarkovGenerator_stdRateMatrix_iff, isNonnegOffDiag_iff]
  intro s t hst; rw [literalTableIOffDiagRate_def]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hT₀).le
  · rw [← doubleEndedQueueGenerator_apply_of_ne K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹ hst]
    exact hrep.offDiag hst

/-- On the standing two-link domain `K₀ = K₁ = 1` with unit positive rates, `literalTableIGenerator`
assigns rate `0` to `(0, 0, 1, 0) → (0, 0, 0, 0)` whereas `repeaterCTMCGenerator` assigns rate
`1`. -/
theorem erratum2_tableI_rate_discrepancy_unit_capacities :
    let Q_lit := literalTableIGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1
    let Q_rep := repeaterCTMCGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1
    let s : DoubleEndedQueueState 1 1 := ⟨(0, 0, 1, 0), by simp⟩
    Q_lit s default = 0 ∧ Q_rep s default = 1 ∧ Q_lit ≠ Q_rep := by
  intro Q_lit Q_rep s
  have hne : s ≠ default := fun h ↦ by have := congrArg resetCount0 h; simp [s] at this
  have hlit : Q_lit s default = 0 := by
    rw [show Q_lit s default = literalTableIOffDiagRate 1 1 (fun _ ↦ 1) (fun _ ↦ 1)
      1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ s default from stdRateMatrix_of_ne _ hne, literalTableIOffDiagRate_def,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨Nat.zero_lt_one, rfl⟩).elim]; simp [s]
  have hrep : Q_rep s default = 1 := by
    rw [show Q_rep s default = (s.1.2.2.1 : ℝ) * (1 : ℝ)⁻¹ from
      doubleEndedQueueGenerator_reset0 (fun _ ↦ 1) (fun _ ↦ 1) 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹
        Nat.zero_lt_one rfl]; norm_num [s]
  exact ⟨hlit, hrep, fun h ↦ by
    have := congr_fun (congr_fun h s) default; rw [hlit, hrep] at this; norm_num at this⟩

/-- Stationary-distribution discrepancy strictly inside the standing two-link domain
(`K₀ = K₁ = 1`, unit positive rates): the unique stationary distribution `π_rep` of
`repeaterCTMCGenerator` fails global balance for `literalTableIGenerator` at `default`
(`(π_rep ᵥ* Q_lit) default = -π_rep (0, 0, 1, 0) < 0`), so every stationary distribution of
`literalTableIGenerator` differs from `π_rep`. -/
theorem erratum2_tableI_stationary_discrepancy_unit_capacities :
    let Q_lit := literalTableIGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1
    let Q_rep := repeaterCTMCGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1
    let s : DoubleEndedQueueState 1 1 := ⟨(0, 0, 1, 0), by simp⟩
    Q_lit.IsMarkovGenerator ∧
      ∃ π_rep : DoubleEndedQueueState 1 1 → ℝ,
        π_rep ᵥ* Q_rep = 0 ∧ (∑ u : DoubleEndedQueueState 1 1, π_rep u = 1) ∧
        (∀ u, 0 < π_rep u) ∧ (π_rep ᵥ* Q_lit) default = -π_rep s ∧
        (π_rep ᵥ* Q_lit) default < 0 ∧ π_rep ᵥ* Q_lit ≠ 0 ∧
        (∀ π_lit : DoubleEndedQueueState 1 1 → ℝ, π_lit ᵥ* Q_lit = 0 → π_lit ≠ π_rep) := by
  intro Q_lit Q_rep s
  have hmg : Q_lit.IsMarkovGenerator :=
    isMarkovGenerator_literalTableIGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨π_rep, ⟨hstat, hsum, hpos, _, _⟩, _⟩ :=
    lemma1_ctmc_steady_state 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcol_eq : ∀ u : DoubleEndedQueueState 1 1, u ≠ s → Q_lit u default = Q_rep u default := by
    intro u hus
    by_cases hud : u = default
    · subst hud
      have hoff : ∀ v : DoubleEndedQueueState 1 1,
          literalTableIOffDiagRate 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ default v =
            doubleEndedQueueOffDiagRate 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ default v :=
        fun v ↦ by
          rw [literalTableIOffDiagRate_def, ite_eq_right_iff]
          intro h
          have h0 : (default : DoubleEndedQueueState 1 1).1.2.2.1 = 0 := rfl
          exact (Nat.lt_irrefl 0 (h0 ▸ h.1)).elim
      rw [show Q_lit default default = -∑ v ∈ Finset.univ.erase default,
            literalTableIOffDiagRate 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ default v from
              stdRateMatrix_diag _ default,
        show Q_rep default default = -∑ v ∈ Finset.univ.erase default,
            doubleEndedQueueOffDiagRate 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ default v
            from stdRateMatrix_diag _ default]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun v _ ↦ hoff v)
    · rw [show Q_lit u default = literalTableIOffDiagRate 1 1 (fun _ ↦ 1) (fun _ ↦ 1)
            1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ u default from stdRateMatrix_of_ne _ hud,
        show Q_rep u default = doubleEndedQueueOffDiagRate 1 1 (fun _ ↦ 1) (fun _ ↦ 1)
            1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ 1⁻¹ u default from stdRateMatrix_of_ne _ hud,
        literalTableIOffDiagRate_def, ite_eq_right_iff]
      intro ⟨hm0, heq⟩
      refine (hus ?_).elim
      rcases u with ⟨⟨n, mp, m0, m1⟩, hu⟩
      dsimp only at hm0 heq
      have hd : (default : DoubleEndedQueueState 1 1).1 = (0, 0, 0, 0) := rfl
      rw [hd, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, hm0sub, rfl⟩
      have hm01 : m0 = 1 := by omega
      subst hm01
      rfl
  have hrate := erratum2_tableI_rate_discrepancy_unit_capacities
  have hlit_s : Q_lit s default = 0 := hrate.1
  have hrep_s : Q_rep s default = 1 := hrate.2.1
  have hdiff : (π_rep ᵥ* Q_rep) default - (π_rep ᵥ* Q_lit) default = π_rep s := by
    change ∑ u : DoubleEndedQueueState 1 1, π_rep u * Q_rep u default -
        ∑ u : DoubleEndedQueueState 1 1, π_rep u * Q_lit u default = π_rep s
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
    · rw [← mul_sub, hrep_s, hlit_s]; ring
    · intro u _ hus; rw [hcol_eq u hus, sub_self]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hval : (π_rep ᵥ* Q_lit) default = -π_rep s := by
    have h0 : (π_rep ᵥ* Q_rep) default = 0 := by rw [hstat]; rfl
    linarith
  have hneg : (π_rep ᵥ* Q_lit) default < 0 := by linarith [hpos s]
  have hne0 : π_rep ᵥ* Q_lit ≠ 0 := fun h ↦ by
    have : (π_rep ᵥ* Q_lit) default = 0 := by rw [h]; rfl
    linarith
  exact ⟨hmg, π_rep, hstat, hsum, hpos, hval, hneg, hne0, fun π_lit hlit heq ↦ hne0 (heq ▸ hlit)⟩

/-- Sharp repair: using 0-based `m₀ * T₀⁻¹` (`repeaterCTMCGenerator`), for every `0 < K₀ + K₁`
(in particular every standing two-link instance `1 ≤ K₀, 1 ≤ K₁`) and strictly positive active
rates and mean times, the generator is conservative and irreducible with a unique strictly positive
stationary distribution satisfying global balance. -/
theorem erratum2_tableI_repaired_irreducible {K₀ K₁ : ℕ} (hK : 0 < K₀ + K₁)
    (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ)
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hTswp : 0 < T_swp) :
    let Q := repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
    Q.IsMarkovGenerator ∧ Q.offDiagPart.IsIrreducible ∧
    (∃! π : DoubleEndedQueueState K₀ K₁ → ℝ,
      π ᵥ* Q = 0 ∧ (∑ s : DoubleEndedQueueState K₀ K₁, π s = 1) ∧
      (∀ s : DoubleEndedQueueState K₀ K₁, 0 < π s) ∧ IsCTMCGlobalBalance Q π) := by
  intro Q
  obtain ⟨π, ⟨hstat, hsum, hpos, hbal, _⟩, _⟩ :=
    lemma1_ctmc_steady_state K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
      hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hTswp
  exact ⟨isMarkovGenerator_repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
      (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le) hW₀ hW₁ hT₀ hT₁ hTswp,
    isIrreducible_offDiagPart_repeaterCTMCGenerator hK lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
      hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hTswp,
    ⟨π, ⟨hstat, hsum, hpos, hbal⟩, fun π' ⟨hstat', hsum', _⟩ ↦
      eq_of_repeater_balance_eq_zero hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hTswp hstat' hstat hsum' hsum⟩⟩

/-- Instantiation of `erratum2_tableI_repaired_irreducible` on the standing two-link instance
`(K₀, K₁) = (1, 1)` with unit positive rates. -/
theorem erratum2_tableI_repaired_unit_capacities :
    let Q := repeaterCTMCGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1
    Q.IsMarkovGenerator ∧ Q.offDiagPart.IsIrreducible ∧
    (∃! π : DoubleEndedQueueState 1 1 → ℝ,
      π ᵥ* Q = 0 ∧ (∑ s : DoubleEndedQueueState 1 1, π s = 1) ∧
      (∀ s : DoubleEndedQueueState 1 1, 0 < π s) ∧ IsCTMCGlobalBalance Q π) :=
  erratum2_tableI_repaired_irreducible (by decide) (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end TransitionTableErratum

/-! ### 3. Fidelity age-threshold missing lower bound -/

section AgeThresholdErratum

/-- Whenever `0 < v₀₂`, `0 < w01B`, `0 < w12B`, and `F_req ≤ (1 + v₀₂) / 4`, the fidelity strictly
exceeds `F_req` for every `A : ℝ`, so no finite real threshold `A_thr` exists. -/
theorem erratum3_no_finite_threshold_of_le {v₀₂ w01B w12B F_req : ℝ}
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hF : F_req ≤ (1 + v₀₂) / 4) :
    (∀ A : ℝ, F_req < e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A))) ∧
    (¬ ∃ A_thr : ℝ, ∀ A : ℝ, 0 ≤ A →
      (e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A)) ≥ F_req ↔ A ≤ A_thr)) ∧
    (¬ ∃ A_thr : ℝ, ∀ A : ℝ,
      e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A)) ≥ F_req ↔ A ≤ A_thr) := by
  have hgt : ∀ A : ℝ, F_req < e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A)) := fun A ↦ by
    rw [e2eFidelityFormula_def]; have : 0 < v₀₂ * (w01B * w12B * Real.exp (-A)) := by positivity
    linarith
  have hno : ¬ ∃ A_thr : ℝ, ∀ A : ℝ, 0 ≤ A →
      (e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A)) ≥ F_req ↔ A ≤ A_thr) := fun ⟨T, h⟩ ↦ by
    have hle : max 0 (T + 1) ≤ T := (h _ (le_max_left 0 _)).mp (hgt _).le
    linarith [le_max_right (0 : ℝ) (T + 1)]
  exact ⟨hgt, hno, fun ⟨T, h⟩ ↦ hno ⟨T, fun A _ ↦ h A⟩⟩

/-- Genuine-density-matrix counterexample at `v₀₂ = 4 / 5`, `w01B = w12B = 1`, `A₀ = 0`, and
`F_req = 9 / 20`: every `A ≥ 0` yields a valid two-qubit density matrix with fidelity strictly
above `9 / 20 < 17 / 20 = F_max`, so no finite real age threshold `A_thr` exists. -/
theorem erratum3_ageThreshold_counterexample :
    (∀ A : ℝ, 0 ≤ A →
      (bellDiagonalPsiStateReal (4 / 5) (1 * 1 * Real.exp (-A))).IsDensityMatrix ∧
      ((bellStatePsiPlus * bellDiagonalPsiStateReal (4 / 5) (1 * 1 * Real.exp (-A))).trace).re =
        e2eFidelityFormula (4 / 5) (Real.exp (-A))) ∧
    (9 / 20 : ℝ) < 17 / 20 ∧ e2eFidelityFormula (4 / 5) (1 * 1 * Real.exp (-(0 : ℝ))) = 17 / 20 ∧
    (9 / 20 : ℝ) = (1 + (4 / 5 : ℝ)) / 4 ∧
    (∀ A : ℝ, (9 / 20 : ℝ) < e2eFidelityFormula (4 / 5) (Real.exp (-A))) ∧
    (¬ ∃ A_thr : ℝ, ∀ A : ℝ,
      e2eFidelityFormula (4 / 5) (Real.exp (-A)) ≥ 9 / 20 ↔ A ≤ A_thr) ∧
    (¬ ∃ A_thr : ℝ, ∀ A : ℝ, 0 ≤ A →
      (e2eFidelityFormula (4 / 5) (Real.exp (-A)) ≥ 9 / 20 ↔ A ≤ A_thr)) := by
  have hstates : ∀ A : ℝ, 0 ≤ A →
      (bellDiagonalPsiStateReal (4 / 5) (1 * 1 * Real.exp (-A))).IsDensityMatrix ∧
      ((bellStatePsiPlus * bellDiagonalPsiStateReal (4 / 5) (1 * 1 * Real.exp (-A))).trace).re =
        e2eFidelityFormula (4 / 5) (Real.exp (-A)) := fun A hA ↦ by
    have hw : (1 : ℝ) * 1 * Real.exp (-A) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [one_mul, one_mul, Set.mem_Icc]
      exact ⟨by linarith [Real.exp_pos (-A)], Real.exp_le_one_iff.mpr (by linarith)⟩
    refine ⟨isDensityMatrix_bellDiagonalPsiStateReal (by norm_num) hw, ?_⟩
    rw [one_mul, one_mul, trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal, Complex.ofReal_re]
  have hgen := erratum3_no_finite_threshold_of_le (v₀₂ := 4 / 5) (w01B := 1) (w12B := 1)
    (F_req := 9 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [one_mul] at hgen
  exact ⟨hstates, by norm_num, by rw [e2eFidelityFormula_def]; norm_num, by norm_num,
    hgen.1, hgen.2.2, hgen.2.1⟩

/-- Sharp repaired fidelity-to-age equivalence under `0 < v₀₂`, `0 < w01B`, `0 < w12B`, and the
required lower bound `(1 + v₀₂) / 4 < F_req`. -/
theorem erratum3_ageThreshold_repair {v₀₂ w01B w12B F_req : ℝ}
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hF : (1 + v₀₂) / 4 < F_req) (A : ℝ) :
    e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A)) ≥ F_req ↔
      A ≤ Real.log ((2 * v₀₂ * w01B * w12B) / (4 * F_req - 1 - v₀₂)) := by
  have hN : 0 < 2 * v₀₂ * w01B * w12B := by positivity
  have hD : 0 < 4 * F_req - 1 - v₀₂ := by linarith
  have hmul : Real.exp (-A) * Real.exp A = 1 := by simp [← Real.exp_add]
  rw [Real.le_log_iff_exp_le (div_pos hN hD), le_div_iff₀ hD, e2eFidelityFormula_def, ge_iff_le]
  constructor
  · intro h
    have h2 := mul_le_mul_of_nonneg_right
      (show 4 * F_req - 1 - v₀₂ ≤ (2 * v₀₂ * w01B * w12B) * Real.exp (-A) by linarith)
      (Real.exp_pos A).le
    rw [mul_assoc, hmul, mul_one, mul_comm] at h2; exact h2
  · intro h
    have h3 := mul_le_mul_of_nonneg_right
      (show (4 * F_req - 1 - v₀₂) * Real.exp A ≤ 2 * v₀₂ * w01B * w12B by linarith)
      (Real.exp_pos (-A)).le
    rw [mul_assoc, mul_comm (Real.exp A), hmul, mul_one] at h3; linarith

/-- Complementary role of `F_req < F_max`: under `(1 + v₀₂) / 4 < F_req` and
`F_req < e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A₀))`, the repaired threshold strictly
exceeds `A₀`. -/
theorem erratum3_ageThreshold_strict_pos_budget {v₀₂ w01B w12B F_req A₀ : ℝ}
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hF : (1 + v₀₂) / 4 < F_req)
    (hFmax : F_req < e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A₀))) :
    A₀ < Real.log ((2 * v₀₂ * w01B * w12B) / (4 * F_req - 1 - v₀₂)) := by
  have hN : 0 < 2 * v₀₂ * w01B * w12B := by positivity
  have hD : 0 < 4 * F_req - 1 - v₀₂ := by linarith
  have hmul : Real.exp (-A₀) * Real.exp A₀ = 1 := by simp [← Real.exp_add]
  rw [Real.lt_log_iff_exp_lt (div_pos hN hD), lt_div_iff₀ hD]; rw [e2eFidelityFormula_def] at hFmax
  have h2 := mul_lt_mul_of_pos_right
    (show 4 * F_req - 1 - v₀₂ < (2 * v₀₂ * w01B * w12B) * Real.exp (-A₀) by linarith)
    (Real.exp_pos A₀)
  rw [mul_assoc, hmul, mul_one, mul_comm] at h2; exact h2

end AgeThresholdErratum

end Papers.arxiv_2608_11429
