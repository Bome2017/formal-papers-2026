module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_36350.VariationalEquilibrium
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Order

/-!
# Coupled Scalar Multiplier Bisection and Newton Convergence

This module formalizes `\label{thm:ve-rate}(b)` and `\label{app:proofs}` A.5 of
`arXiv:2610.36350v2` (`research_v2.tex`), using standard Lean
axioms:

1. **Bracket bisection (`bisectionBracket`, `bisectionIter`, `bisection_bracket_error_bound`)**:
   proves `b_k - a_k = (1 / 2)^k * (b₀ - a₀)` and midpoint error
   `|bisectionIter r a₀ b₀ k - μ⋆| ≤ (1 / 2)^k * (b₀ - a₀)` for any antitone residual `r` with
   unique root `μ⋆ ∈ [a₀, b₀]`.
2. **Bisection error counterexamples (`exists_bisection_violating_initial_point_bound`,
   `exists_model_bisection_violating_init_bound`)**: refutes the literal initial-point bound
   `|μ_k - μ⋆| ≤ 2^{-k} |μ_0 - μ⋆|` on an affine map and on a regular `MultiAgentModel 1 1`
   satisfying Proposition `\label{prop:r-mono}` (`ContinuousOn` on `[0, ∞)` and `StrictAntiOn` on
   `[0, 1]`).
3. **Scalar Newton `Q`-superlinear convergence (`scalar_newton_q_superlinear`,
   `scalar_newton_local_q_superlinear`)**: local contraction and `Q`-superlinear convergence for
   smooth scalar residuals with `r'(μ⋆) ≠ 0`.

## Main declarations

- `Papers.«arxiv-2610.36350».bisectionBracket`, `Papers.«arxiv-2610.36350».bisectionIter`,
  `Papers.«arxiv-2610.36350».bisection_bracket_error_bound`,
  `Papers.«arxiv-2610.36350».exists_bisection_violating_initial_point_bound`,
  `Papers.«arxiv-2610.36350».exists_model_bisection_violating_init_bound`,
  `Papers.«arxiv-2610.36350».scalar_newton_q_superlinear`,
  `Papers.«arxiv-2610.36350».scalar_newton_local_q_superlinear`.

## Source correspondence

- `\label{thm:ve-rate}(b)`, `\label{app:proofs}` A.5: `bisection_bracket_error_bound`,
  `exists_bisection_violating_initial_point_bound`, `exists_model_bisection_violating_init_bound`,
  `scalar_newton_q_superlinear`, `scalar_newton_local_q_superlinear`.
-/

public section

open Filter Set Topology
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2610_36350

noncomputable section

section MultiplierIteration

/-- Recursive bracket bisection step on `[a, b]` for a non-increasing residual `r`:
if `r((a + b)/2) ≥ 0`, move the left endpoint up to `(a + b)/2`; otherwise move the right
endpoint down to `(a + b)/2`. -/
def bisectionBracket (r : ℝ → ℝ) (a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | k + 1 =>
    let ab := bisectionBracket r a₀ b₀ k
    let mid := (ab.1 + ab.2) / 2
    if 0 ≤ r mid then (mid, ab.2) else (ab.1, mid)

/-- Midpoint `(a_k + b_k) / 2` of the `k`-th bisection bracket. -/
def bisectionIter (r : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) : ℝ :=
  ((bisectionBracket r a₀ b₀ k).1 + (bisectionBracket r a₀ b₀ k).2) / 2

/-- Definitional unfolding of `bisectionIter`. -/
lemma bisectionIter_def (r : ℝ → ℝ) (a₀ b₀ : ℝ) :
    bisectionIter r a₀ b₀ =
      fun k ↦ ((bisectionBracket r a₀ b₀ k).1 + (bisectionBracket r a₀ b₀ k).2) / 2 := by rfl

@[grind =]
lemma bisectionIter_apply (r : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) :
    bisectionIter r a₀ b₀ k =
      ((bisectionBracket r a₀ b₀ k).1 + (bisectionBracket r a₀ b₀ k).2) / 2 := by rfl

/-- **Bisection `2^{-k}` contraction (`\label{thm:ve-rate}(b)` repaired)**:
for any antitone function `r : ℝ → ℝ` and initial bracket `a₀ ≤ μ⋆ ≤ b₀` with unique root
`r(μ⋆) = 0`, step `k` of bisection maintains `a_k ≤ μ⋆ ≤ b_k` with width
`b_k - a_k = (1 / 2)^k * (b₀ - a₀)` and midpoint error
`|bisectionIter r a₀ b₀ k - μ⋆| ≤ (1 / 2)^k * (b₀ - a₀)`. -/
theorem bisection_bracket_error_bound {r : ℝ → ℝ} (hanti : Antitone r) {a₀ b₀ μStar : ℝ}
    (ha₀ : a₀ ≤ μStar) (hb₀ : μStar ≤ b₀) (hroot : r μStar = 0)
    (hstr : ∀ μ, r μ = 0 → μ = μStar) (k : ℕ) :
    (bisectionBracket r a₀ b₀ k).1 ≤ μStar ∧
      μStar ≤ (bisectionBracket r a₀ b₀ k).2 ∧
      (bisectionBracket r a₀ b₀ k).2 - (bisectionBracket r a₀ b₀ k).1 =
        (1 / 2 : ℝ) ^ k * (b₀ - a₀) ∧
      |bisectionIter r a₀ b₀ k - μStar| ≤ (1 / 2 : ℝ) ^ k * (b₀ - a₀) := by
  have hinv : ∀ m, (bisectionBracket r a₀ b₀ m).1 ≤ μStar ∧
      μStar ≤ (bisectionBracket r a₀ b₀ m).2 ∧
      (bisectionBracket r a₀ b₀ m).2 - (bisectionBracket r a₀ b₀ m).1 =
        (1 / 2 : ℝ) ^ m * (b₀ - a₀) := fun m ↦ by
    induction m with
    | zero => simp [bisectionBracket, ha₀, hb₀]
    | succ m ih =>
      obtain ⟨hl, hr, hw⟩ := ih
      simp only [bisectionBracket]
      set mid := ((bisectionBracket r a₀ b₀ m).1 + (bisectionBracket r a₀ b₀ m).2) / 2
      split_ifs with hrmid
      · refine ⟨?_, hr, by dsimp [mid]; rw [pow_succ']; linarith⟩
        by_contra hgt; push Not at hgt
        have hle_r : r mid ≤ r μStar := hanti hgt.le
        rw [hroot] at hle_r
        linarith [hstr mid (le_antisymm hle_r hrmid)]
      · push Not at hrmid
        refine ⟨hl, ?_, by dsimp [mid]; rw [pow_succ']; linarith⟩
        by_contra hlt; push Not at hlt
        have hge_r : r μStar ≤ r mid := hanti hlt.le
        rw [hroot] at hge_r; linarith
  obtain ⟨hl, hr, hw⟩ := hinv k
  refine ⟨hl, hr, hw, ?_⟩
  rw [bisectionIter, abs_le]; constructor <;> linarith

/-- **Counterexample to the literal bisection bound (`\label{thm:ve-rate}(b)` literal bound
`|μ_k - μ⋆| ≤ 2^{-k} |μ_0 - μ⋆|`)**:
for `r(μ) = 8/5 - 4 μ` on `[0, 1]` (root `μ⋆ = 2/5`), `μ_0 = 1/2` has `|μ_0 - μ⋆| = 1/10`, while
`r(1/2) = -2/5 < 0` moves to `μ_1 = 1/4` with `|μ_1 - μ⋆| = 3/20 > (1/2) * |μ_0 - μ⋆| = 1/20`. -/
theorem exists_bisection_violating_initial_point_bound :
    ∃ (r : ℝ → ℝ) (a₀ b₀ μStar : ℝ),
      StrictAnti r ∧ a₀ < b₀ ∧ r a₀ > 0 ∧ r b₀ < 0 ∧ r μStar = 0 ∧
      (1 / 2 : ℝ) ^ (1 : ℕ) * |bisectionIter r a₀ b₀ 0 - μStar| <
        |bisectionIter r a₀ b₀ 1 - μStar| := by
  refine ⟨fun μ ↦ 8 / 5 - 4 * μ, 0, 1, 2 / 5, fun _ _ _ ↦ by linarith,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h0 : bisectionIter (fun μ ↦ 8 / 5 - 4 * μ) 0 1 0 = 1 / 2 := by
    simp [bisectionIter, bisectionBracket]
  have h1 : bisectionIter (fun μ ↦ 8 / 5 - 4 * μ) 0 1 1 = 1 / 4 := by
    simp only [bisectionIter, bisectionBracket]; norm_num
  rw [h0, h1]; norm_num

private lemma mem_polyhedralBox1_iff_mult {u : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ polyhedralBox ![u] ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ u := by
  rw [mem_polyhedralBox_iff]
  exact ⟨fun ⟨h0, hu⟩ ↦ ⟨h0 0, hu 0⟩,
    fun ⟨h0, hu⟩ ↦ ⟨fun j ↦ by fin_cases j; exact h0, fun j ↦ by fin_cases j; exact hu⟩⟩

/-- **Multi-agent penalized best-response bisection counterexample (`\label{thm:ve-rate}(b)`)**:
constructs a regular `1`-agent `1`-subgroup `MultiAgentModel 1 1` with genuine rank-one factor
loading `b = ![√(1/2)]` (`rank(b bᵀ) = 1`, `dDiag = ![1/2] > 0`, `Σ = I₁ ∈ 𝕊₊₊¹`), compact convex
`X = polyhedralBox ![3] = [0, 3]`, `0 < D(x)` on `X`, `φ(x) = (x² - 2 x + 4) / (x² + 4)`, and
`R = 1 / 4`, together with its unique penalized best-response selection `xResp` (interior on
`[0, ∞)`) whose aggregate risk residual `r = M.aggregateRiskResidual xResp` is antitone,
continuous on `[0, ∞)`, strictly decreasing on `[0, 1]` (and `[0, ∞)`), and satisfies `r(0) > 0`,
`r(1) < 0`, and unique root `r(μ⋆) = 0` at `μ⋆ = 120 / 289`, yet
`(1 / 2) * |bisectionIter r 0 1 0 - μ⋆| < |bisectionIter r 0 1 1 - μ⋆|`
(`49 / 1156 < 191 / 1156`). -/
theorem exists_model_bisection_violating_init_bound :
    ∃ (M : MultiAgentModel 1 1) (xResp : ℝ → MultiAgentModel.JointSpace 1 1) (μStar : ℝ),
      0 < M.riskBudget ∧
      (∀ i, (M.agents i).IsRegular) ∧
      (∀ i, ∃ (b dDiag : Fin 1 → ℝ), (Matrix.vecMulVec b b).rank = 1 ∧ (∀ j, 0 < dDiag j) ∧
        (M.agents i).sigma = oneFactorRiskMatrix b dDiag) ∧
      M.jointFeasibleSet.Nonempty ∧ IsCompact M.jointFeasibleSet ∧
      Convex ℝ M.jointFeasibleSet ∧
      (∀ i, IsCompact (M.agents i).feasible ∧ Convex ℝ (M.agents i).feasible ∧
        ∀ x ∈ (M.agents i).feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ i, ∀ x ∈ (M.agents i).feasible, 0 < (M.agents i).costDenominator x) ∧
      M.IsPenalizedBestResponse xResp ∧ Antitone (M.aggregateRiskResidual xResp) ∧
      ContinuousOn (M.aggregateRiskResidual xResp) (Set.Ici 0) ∧
      StrictAntiOn (M.aggregateRiskResidual xResp) (Set.Icc 0 1) ∧
      0 < M.aggregateRiskResidual xResp 0 ∧ M.aggregateRiskResidual xResp 1 < 0 ∧
      M.aggregateRiskResidual xResp μStar = 0 ∧
      (∀ μ, M.aggregateRiskResidual xResp μ = 0 → μ = μStar) ∧
      (1 / 2 : ℝ) ^ (1 : ℕ) *
        |bisectionIter (M.aggregateRiskResidual xResp) 0 1 0 - μStar| <
        |bisectionIter (M.aggregateRiskResidual xResp) 0 1 1 - μStar| := by
  let p : AgentParams 1 :=
    { sigma := oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2]
      costMat := Matrix.diagonal ![1]
      numLin := WithLp.toLp 2 ![-2]
      numConst := 4
      denLin := 0
      denConst := 4
      feasible := polyhedralBox ![3] }
  have hSig1 : p.sigma = Matrix.diagonal ![1] := by
    ext i j; fin_cases i; fin_cases j
    change Real.sqrt (1 / 2) * Real.sqrt (1 / 2) + 1 / 2 = 1
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hH_pd : p.costMat.PosDef := by
    change (Matrix.diagonal ![1]).PosDef
    rw [Matrix.posDef_diagonal_iff]; intro j; fin_cases j; norm_num
  have hSig_pd : p.sigma.PosDef := oneFactorRiskMatrix_posDef _ fun j ↦ by fin_cases j; norm_num
  have hreg : p.IsRegular :=
    ⟨hH_pd, ![Real.sqrt (1 / 2)], ![1 / 2], fun j ↦ by fin_cases j; norm_num, rfl⟩
  have hrank : (Matrix.vecMulVec (![Real.sqrt (1 / 2)] : Fin 1 → ℝ) ![Real.sqrt (1 / 2)]).rank =
      1 := by
    refine rank_vecMulVec_self_eq_one fun h0 ↦ ?_
    have hval : (![Real.sqrt (1 / 2)] : Fin 1 → ℝ) 0 = 0 := congrFun h0 0
    have hpos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    simp only [Matrix.cons_val_zero] at hval; linarith
  have hfac : ∃ (b dDiag : Fin 1 → ℝ), (Matrix.vecMulVec b b).rank = 1 ∧ (∀ j, 0 < dDiag j) ∧
      p.sigma = oneFactorRiskMatrix b dDiag :=
    ⟨![Real.sqrt (1 / 2)], ![1 / 2], hrank, fun j ↦ by fin_cases j; norm_num, rfl⟩
  have hq_eq : ∀ y : EuclideanSpace ℝ (Fin 1), quadForm p.sigma y = (y.ofLp 0) ^ 2 := fun y ↦ by
    rw [hSig1, quadForm_eq_sum]; simp; ring
  have hN_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
      p.riskNumerator y = (y.ofLp 0) ^ 2 - 2 * y.ofLp 0 + 4 := fun y ↦ by
    rw [AgentParams.riskNumerator_apply, hq_eq]
    simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.cons_val_zero]; ring
  have hD_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
      p.costDenominator y = (y.ofLp 0) ^ 2 + 4 := fun y ↦ by
    rw [AgentParams.costDenominator_apply, quadForm_eq_sum]
    simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, PiLp.zero_apply]; ring
  let M : MultiAgentModel 1 1 := { agents := fun _ ↦ p, riskBudget := 1 / 4 }
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x _ ↦ by
    rw [hD_eq]; positivity
  have hpen_eq : ∀ (μ : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      p.penalizedEfficiency μ y =
        1 - 2 * y.ofLp 0 / ((y.ofLp 0) ^ 2 + 4) + μ * (y.ofLp 0) ^ 2 := fun μ y ↦ by
    rw [AgentParams.penalizedEfficiency_apply, AgentParams.efficiency_apply, hN_eq, hD_eq, hq_eq]
    have hden : (y.ofLp 0) ^ 2 + 4 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hmid_lt : ∀ (μ t₁ t₂ : ℝ), 0 ≤ μ → 0 ≤ t₁ → t₁ ≤ 3 → 0 ≤ t₂ → t₂ ≤ 3 → t₁ ≠ t₂ →
      (1 - 2 * ((t₁ + t₂) / 2) / (((t₁ + t₂) / 2) ^ 2 + 4) + μ * ((t₁ + t₂) / 2) ^ 2) <
        ((1 - 2 * t₁ / (t₁ ^ 2 + 4) + μ * t₁ ^ 2) +
          (1 - 2 * t₂ / (t₂ ^ 2 + 4) + μ * t₂ ^ 2)) / 2 := by
    intro μ t₁ t₂ hμ ht₁0 ht₁3 ht₂0 ht₂3 hne
    set m : ℝ := (t₁ + t₂) / 2
    set δ : ℝ := (t₂ - t₁) / 2
    have hm_pos : 0 < m := by
      dsimp only [m]
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith
    have hm_lt3 : m < 3 := by
      dsimp only [m]
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith
    have hδ_sq_pos : 0 < δ ^ 2 :=
      sq_pos_of_ne_zero (by dsimp only [δ]; intro h0; apply hne; linarith)
    have ht1_eq : t₁ = m - δ := by dsimp [m, δ]; ring
    have ht2_eq : t₂ = m + δ := by dsimp [m, δ]; ring
    have hd₁ : 0 < t₁ ^ 2 + 4 := by positivity
    have hd₂ : 0 < t₂ ^ 2 + 4 := by positivity
    have hdm : 0 < m ^ 2 + 4 := by positivity
    have hquad_alg : (1 - 2 * t₁ / (t₁ ^ 2 + 4)) + (1 - 2 * t₂ / (t₂ ^ 2 + 4)) -
        2 * (1 - 2 * m / (m ^ 2 + 4)) =
        4 * m * δ ^ 2 * (12 - m ^ 2 + δ ^ 2) /
          ((t₁ ^ 2 + 4) * (t₂ ^ 2 + 4) * (m ^ 2 + 4)) := by
      rw [ht1_eq, ht2_eq]
      have hd1' : 0 < (m - δ) ^ 2 + 4 := by positivity
      have hd2' : 0 < (m + δ) ^ 2 + 4 := by positivity
      field_simp [hd1'.ne', hd2'.ne', hdm.ne']
      ring
    have hmid_pos : 0 < 12 - m ^ 2 + δ ^ 2 := by nlinarith
    have hfrac_pos : 0 < (1 - 2 * t₁ / (t₁ ^ 2 + 4)) + (1 - 2 * t₂ / (t₂ ^ 2 + 4)) -
        2 * (1 - 2 * m / (m ^ 2 + 4)) := by
      rw [hquad_alg]
      exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hm_pos) hδ_sq_pos) hmid_pos)
        (mul_pos (mul_pos hd₁ hd₂) hdm)
    have hsq_le : μ * (m ^ 2) ≤ μ * ((t₁ ^ 2 + t₂ ^ 2) / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hμ
      dsimp [m]
      nlinarith [sq_nonneg (t₁ - t₂)]
    linarith
  have hcomp_p : IsCompact p.feasible := isCompact_polyhedralBox ![3]
  have hconv_p : Convex ℝ p.feasible := convex_polyhedralBox ![3]
  have hy0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ p.feasible :=
    mem_polyhedralBox1_iff_mult.mpr ⟨le_rfl, by norm_num⟩
  have hcont_pen : ∀ μ : ℝ, Continuous (p.penalizedEfficiency μ) := fun μ ↦ by
    rw [AgentParams.penalizedEfficiency_def]
    exact ((p.continuous_riskNumerator.div p.continuous_costDenominator) fun x ↦ by
      rw [hD_eq]; positivity).add (continuous_const.mul (continuous_quadForm p.sigma))
  have hex_min : ∀ μ : ℝ, ∃ y ∈ p.feasible,
      IsMinOn (p.penalizedEfficiency μ) p.feasible y := fun μ ↦
    hcomp_p.exists_isMinOn ⟨0, hy0_mem⟩ (hcont_pen μ).continuousOn
  choose yResp hyResp_mem hyResp_min using hex_min
  let xResp : ℝ → MultiAgentModel.JointSpace 1 1 := fun μ ↦ WithLp.toLp 2 fun _ ↦ yResp μ
  have hbr : M.IsPenalizedBestResponse xResp :=
    (MultiAgentModel.isPenalizedBestResponse_iff (M := M)).mpr fun μ i ↦ by
      obtain rfl := Subsingleton.elim i 0
      exact ⟨hyResp_mem μ, hyResp_min μ⟩
  have huniq_min : ∀ μ ≥ (0 : ℝ), ∀ i : Fin 1, ∀ y ∈ (M.agents i).feasible,
      IsMinOn ((M.agents i).penalizedEfficiency μ) (M.agents i).feasible y →
        y = (xResp μ).ofLp i := fun μ hμ i y hy hy_min ↦ by
    obtain rfl := Subsingleton.elim i 0
    by_contra hne
    have hne0 : y.ofLp 0 ≠ (yResp μ).ofLp 0 := fun heq ↦
      hne (by ext j; fin_cases j; exact heq)
    obtain ⟨hy0, hy3⟩ := mem_polyhedralBox1_iff_mult.mp hy
    obtain ⟨hr0, hr3⟩ := mem_polyhedralBox1_iff_mult.mp (hyResp_mem μ)
    let ymid : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(y.ofLp 0 + (yResp μ).ofLp 0) / 2]
    have hymid_mem : ymid ∈ p.feasible :=
      mem_polyhedralBox1_iff_mult.mpr ⟨by change 0 ≤ (y.ofLp 0 + (yResp μ).ofLp 0) / 2; linarith,
        by change (y.ofLp 0 + (yResp μ).ofLp 0) / 2 ≤ 3; linarith⟩
    have hlt := hmid_lt μ (y.ofLp 0) ((yResp μ).ofLp 0) hμ hy0 hy3 hr0 hr3 hne0
    have hmid_lt' : p.penalizedEfficiency μ ymid <
        (p.penalizedEfficiency μ y + p.penalizedEfficiency μ (yResp μ)) / 2 := by
      rw [hpen_eq, hpen_eq, hpen_eq]
      simpa only [ymid, Matrix.cons_val_zero] using hlt
    have h1 : p.penalizedEfficiency μ (yResp μ) ≤ p.penalizedEfficiency μ ymid :=
      hyResp_min μ hymid_mem
    have h2 : p.penalizedEfficiency μ y ≤ p.penalizedEfficiency μ (yResp μ) :=
      hy_min (hyResp_mem μ)
    linarith
  have h0_feas : ∀ i : Fin 1, (0 : MultiAgentModel.JointSpace 1 1).ofLp i ∈ (M.agents i).feasible :=
    fun _ ↦ hy0_mem
  have h0_risk : M.aggregateRisk 0 < M.riskBudget := by
    simp [MultiAgentModel.aggregateRisk_apply, M]
  have h0_joint : (0 : MultiAgentModel.JointSpace 1 1) ∈ M.jointFeasibleSet :=
    ⟨h0_feas, by rw [MultiAgentModel.sharedRiskConstraint_apply]; linarith⟩
  have hcont_r : ContinuousOn (M.aggregateRiskResidual xResp) (Set.Ici 0) :=
    (M.exists_complementaritySol_of_unique_bestResponse (fun _ ↦ hcomp_p)
      (fun _ x hx ↦ hDpos x hx) ⟨0, h0_feas, h0_risk⟩ hbr huniq_min).1
  have hint_pos : ∀ μ ≥ (0 : ℝ), (xResp μ).ofLp 0 ∈ interior p.feasible := fun μ hμ ↦ by
    obtain ⟨ht0, ht3⟩ := mem_polyhedralBox1_iff_mult.mp (hyResp_mem μ)
    set t : ℝ := (yResp μ).ofLp 0
    have hne0 : t ≠ 0 := by
      intro ht_zero
      let s : ℝ := min 1 (1 / (4 * (μ + 1)))
      have hs_pos : 0 < s := lt_min zero_lt_one (by positivity)
      have hs_le1 : s ≤ 1 := min_le_left _ _
      have hs_le_inv : s ≤ 1 / (4 * (μ + 1)) := min_le_right _ _
      let xs : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![s]
      have hxs_mem : xs ∈ p.feasible :=
        mem_polyhedralBox1_iff_mult.mpr ⟨by change 0 ≤ s; linarith, by change s ≤ 3; linarith⟩
      have hle_s : p.penalizedEfficiency μ (yResp μ) ≤ p.penalizedEfficiency μ xs :=
        hyResp_min μ hxs_mem
      rw [hpen_eq, hpen_eq, show (yResp μ).ofLp 0 = t from rfl, ht_zero,
        show xs.ofLp 0 = s from rfl] at hle_s
      simp only [mul_zero, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero] at hle_s
      have hden_s : s ^ 2 + 4 ≤ 5 := by nlinarith
      have hμs_lt : μ * s < 1 / 4 := by
        have h1 : μ * s ≤ μ * (1 / (4 * (μ + 1))) := mul_le_mul_of_nonneg_left hs_le_inv hμ
        have h2 : μ * (1 / (4 * (μ + 1))) < 1 / 4 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hneg : μ * s - 2 / (s ^ 2 + 4) < 0 := by
        have h2d : 2 / 5 ≤ 2 / (s ^ 2 + 4) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_s
        linarith
      have hprod_lt : s * (μ * s - 2 / (s ^ 2 + 4)) < 0 := mul_neg_of_pos_of_neg hs_pos hneg
      have hrew : 1 - 2 * s / (s ^ 2 + 4) + μ * s ^ 2 - 1 =
          s * (μ * s - 2 / (s ^ 2 + 4)) := by ring
      linarith
    have hne3 : t ≠ 3 := by
      intro ht_three
      let x2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
      have hx2_mem : x2 ∈ p.feasible :=
        mem_polyhedralBox1_iff_mult.mpr ⟨by norm_num [x2], by norm_num [x2]⟩
      have hle_2 : p.penalizedEfficiency μ (yResp μ) ≤ p.penalizedEfficiency μ x2 :=
        hyResp_min μ hx2_mem
      rw [hpen_eq, hpen_eq, show (yResp μ).ofLp 0 = t from rfl, ht_three,
        show x2.ofLp 0 = 2 from rfl] at hle_2
      linarith
    have ht_gt : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne0)
    have ht_lt : t < 3 := lt_of_le_of_ne ht3 hne3
    refine mem_interior.mpr ⟨Metric.ball (yResp μ) (min t (3 - t)), fun z hz ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (lt_min ht_gt (sub_pos.mpr ht_lt))⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hsub_val : (z - yResp μ).ofLp 0 = z.ofLp 0 - t := rfl
    have hcoord : |z.ofLp 0 - t| < min t (3 - t) := by
      rw [← hsub_val, ← Real.norm_eq_abs]
      exact lt_of_le_of_lt (PiLp.norm_apply_le (z - yResp μ) 0) hz
    have h1 := (abs_lt.mp (hcoord.trans_le (min_le_left _ _))).1
    have h2 := (abs_lt.mp (hcoord.trans_le (min_le_right _ _))).2
    exact mem_polyhedralBox1_iff_mult.mpr ⟨by linarith, by linarith⟩
  have hstr_Ici : StrictAntiOn (M.aggregateRiskResidual xResp) (Set.Ici 0) := by
    intro μ₁ hμ₁ μ₂ hμ₂ hlt
    exact M.aggregateRiskResidual_strict_lt_of_interior hbr hlt (i₀ := 0) hSig_pd
      (fun y hy j ↦ (mem_polyhedralBox_iff.mp hy).1 j)
      (hint_pos μ₂ (hμ₁.trans hlt.le)) (hDpos _ (hyResp_mem μ₂)).ne'
  have hstr_Icc : StrictAntiOn (M.aggregateRiskResidual xResp) (Set.Icc 0 1) :=
    hstr_Ici.mono Set.Icc_subset_Ici_self
  have hmuStar_val : (xResp (120 / 289)).ofLp 0 = WithLp.toLp 2 ![1 / 2] := by
    refine (huniq_min (120 / 289) (by norm_num) 0 _
      (mem_polyhedralBox1_iff_mult.mpr ⟨by norm_num, by norm_num⟩) fun y _ ↦ ?_).symm
    change p.penalizedEfficiency (120 / 289) (WithLp.toLp 2 ![1 / 2]) ≤
      p.penalizedEfficiency (120 / 289) y
    rw [hpen_eq, hpen_eq, show (WithLp.toLp 2 (![1 / 2] : Fin 1 → ℝ)).ofLp 0 = 1 / 2 from rfl]
    set s : ℝ := y.ofLp 0
    have hs_den : (s ^ 2 + 4) ≠ 0 := by positivity
    have hident : (1 - 2 * s / (s ^ 2 + 4) + (120 / 289 : ℝ) * s ^ 2) -
        (1 - 2 * (1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 + 4) + (120 / 289 : ℝ) * (1 / 2 : ℝ) ^ 2) =
        (2 * s - 1) ^ 2 * (30 * s ^ 2 + 30 * s + 152) / (289 * (s ^ 2 + 4)) := by
      field_simp [hs_den]; ring
    have hnn : 0 ≤ (2 * s - 1) ^ 2 * (30 * s ^ 2 + 30 * s + 152) / (289 * (s ^ 2 + 4)) := by
      have hquad : 0 < 30 * s ^ 2 + 30 * s + 152 := by nlinarith [sq_nonneg (s + 1 / 2)]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hquad.le) (by positivity)
    linarith
  have hr_muStar : M.aggregateRiskResidual xResp (120 / 289) = 0 := by
    rw [MultiAgentModel.aggregateRiskResidual_apply, MultiAgentModel.aggregateRisk_apply,
      Fin.sum_univ_one, hmuStar_val]
    change quadForm p.sigma (WithLp.toLp 2 ![1 / 2]) - 1 / 4 = 0
    rw [hq_eq]; norm_num
  have hr_0 : 0 < M.aggregateRiskResidual xResp 0 := by
    have h := hstr_Ici (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 120 / 289) (by norm_num)
    linarith
  have hr_half : M.aggregateRiskResidual xResp (1 / 2) < 0 := by
    have h := hstr_Ici (by norm_num : (0 : ℝ) ≤ 120 / 289) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    linarith
  have hr_1 : M.aggregateRiskResidual xResp 1 < 0 := by
    have h := hstr_Ici (by norm_num : (0 : ℝ) ≤ 120 / 289) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    linarith
  have hanti : Antitone (M.aggregateRiskResidual xResp) :=
    (M.aggregateRiskResidual_antitone hbr).2
  have huniq_root : ∀ μ, M.aggregateRiskResidual xResp μ = 0 → μ = 120 / 289 := fun μ hμ ↦ by
    rcases lt_or_ge μ 0 with hlt | hnn
    · have hle : M.aggregateRiskResidual xResp 0 ≤ M.aggregateRiskResidual xResp μ :=
        hanti hlt.le
      linarith
    · exact hstr_Ici.injOn hnn (by norm_num : (0 : ℝ) ≤ 120 / 289) (hμ.trans hr_muStar.symm)
  have hb0 : bisectionIter (M.aggregateRiskResidual xResp) 0 1 0 = 1 / 2 := by
    simp [bisectionIter, bisectionBracket]
  have hb1 : bisectionIter (M.aggregateRiskResidual xResp) 0 1 1 = 1 / 4 := by
    have hnot : ¬ (0 : ℝ) ≤ M.aggregateRiskResidual xResp (((0 + 1 : ℝ) / 2)) := by
      rw [show ((0 + 1 : ℝ) / 2) = 1 / 2 by norm_num]; exact not_le.mpr hr_half
    have hbr1 : bisectionBracket (M.aggregateRiskResidual xResp) 0 1 1 = (0, (0 + 1 : ℝ) / 2) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [bisectionIter, hbr1]; norm_num
  refine ⟨M, xResp, 120 / 289, by norm_num [M], fun _ ↦ hreg, fun _ ↦ hfac,
    ⟨0, h0_joint⟩, M.isCompact_jointFeasibleSet (fun _ ↦ hcomp_p),
    M.convex_jointFeasibleSet (fun _ ↦ hconv_p) (fun _ ↦ hreg.sigma_posSemidef),
    fun _ ↦ ⟨hcomp_p, hconv_p, fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j⟩,
    fun _ x hx ↦ hDpos x hx, hbr, hanti, hcont_r, hstr_Icc, hr_0, hr_1, hr_muStar,
    huniq_root, ?_⟩
  rw [hb0, hb1]; norm_num

/-- **`Q`-superlinear scalar Newton rate (`\label{thm:ve-rate}(b)`)**:
if `r : ℝ → ℝ` has root `r(μ⋆) = 0`, `HasDerivAt r r'Star μ⋆` with `r'Star ≠ 0`, `r'` is
continuous at `μ⋆` with `r'(μ⋆) = r'Star`, and `μ_{k+1} = μ_k - r(μ_k) / r'(μ_k)` converges to
`μ⋆`, then `(μ_{k+1} - μ⋆) / (μ_k - μ⋆) → 0`. -/
theorem scalar_newton_q_superlinear {r r' : ℝ → ℝ} {μStar r'Star : ℝ}
    (hroot : r μStar = 0) (hderiv : HasDerivAt r r'Star μStar) (hne0 : r'Star ≠ 0)
    (hcont : ContinuousAt r' μStar) (heq : r' μStar = r'Star)
    {μ : ℕ → ℝ} (hstep : ∀ k, μ (k + 1) = μ k - r (μ k) / r' (μ k))
    (hlim : Tendsto μ atTop (𝓝 μStar)) :
    Tendsto (fun k ↦ (μ (k + 1) - μStar) / (μ k - μStar)) atTop (𝓝 0) := by
  have hslope0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (r (μStar + t) - r μStar)) (𝓝[≠] 0) (𝓝 r'Star) := by
    simpa only [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hr'_lim : Tendsto (fun k ↦ r' (μ k)) atTop (𝓝 r'Star) := heq ▸ (hcont.tendsto.comp hlim)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have habs : 0 < |r'Star| := abs_pos.mpr hne0
  have hε1 : 0 < |r'Star| * min ε 1 / 4 := by positivity
  obtain ⟨δ, hδ, hδ_slope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope0
    (|r'Star| * min ε 1 / 4) hε1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hr'_lim
    (min (|r'Star| / 2) (|r'Star| * min ε 1 / 4)) (lt_min (by positivity) hε1)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_cases hterm : μ k = μStar
  · simp [hterm, hε]
  · have hk1 : dist (μ k) μStar < δ := hN₁ k (le_of_max_le_left hk)
    have hk2 := hN₂ k (le_of_max_le_right hk)
    rw [Real.dist_eq] at hk2
    have hr'k_diff1 : |r' (μ k) - r'Star| < |r'Star| / 2 := hk2.trans_le (min_le_left _ _)
    have hr'k_diff2 : |r' (μ k) - r'Star| < |r'Star| * min ε 1 / 4 :=
      hk2.trans_le (min_le_right _ _)
    have hr'k_low : |r'Star| / 2 ≤ |r' (μ k)| := by
      have htri := abs_sub_abs_le_abs_sub r'Star (r' (μ k))
      rw [abs_sub_comm] at htri; linarith
    have hr'k_pos : 0 < |r' (μ k)| := lt_of_lt_of_le (by positivity) hr'k_low
    have hsub_ne : μ k - μStar ≠ 0 := sub_ne_zero.mpr hterm
    have hslk : |r (μ k) / (μ k - μStar) - r'Star| < |r'Star| * min ε 1 / 4 := by
      have hs := hδ_slope (show μ k - μStar ∈ ({0} : Set ℝ)ᶜ from hsub_ne)
        (by simpa [Real.dist_eq] using hk1)
      rwa [Real.dist_eq, show μStar + (μ k - μStar) = μ k by ring, hroot, sub_zero,
        inv_mul_eq_div] at hs
    have hrew : (μ (k + 1) - μStar) / (μ k - μStar) =
        ((r' (μ k) - r'Star) - (r (μ k) / (μ k - μStar) - r'Star)) / r' (μ k) := by
      rw [hstep k]; field_simp [abs_pos.mp hr'k_pos, hsub_ne]; ring
    rw [hrew, abs_div]
    have hnum : |(r' (μ k) - r'Star) - (r (μ k) / (μ k - μStar) - r'Star)| <
        |r'Star| * min ε 1 / 2 := (abs_sub _ _).trans_lt (by linarith)
    calc |(r' (μ k) - r'Star) - (r (μ k) / (μ k - μStar) - r'Star)| / |r' (μ k)|
        < (|r'Star| * min ε 1 / 2) / |r' (μ k)| := div_lt_div_of_pos_right hnum hr'k_pos
      _ ≤ (|r'Star| * min ε 1 / 2) / (|r'Star| / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hr'k_low
      _ = min ε 1 := by field_simp [habs.ne']
      _ ≤ ε := min_le_left _ _

/-- **Local convergence and `Q`-superlinear rate of scalar Newton (`\label{thm:ve-rate}(b)`)**:
if `r(μ⋆) = 0`, `HasDerivAt r r'Star μ⋆` with `r'Star ≠ 0`, and `deriv r` is continuous at `μ⋆`,
then there exists a radius `δ > 0` such that any Newton sequence
`μ (k + 1) = μ k - r (μ k) / deriv r (μ k)` started in `|μ 0 - μ⋆| < δ` converges to `μ⋆` and
satisfies `(μ (k + 1) - μ⋆) / (μ k - μ⋆) → 0`. -/
theorem scalar_newton_local_q_superlinear {r : ℝ → ℝ} {μStar r'Star : ℝ}
    (hroot : r μStar = 0) (hderiv : HasDerivAt r r'Star μStar) (hne0 : r'Star ≠ 0)
    (hcont : ContinuousAt (deriv r) μStar) :
    ∃ δ > 0, ∀ μ : ℕ → ℝ,
      (∀ k, μ (k + 1) = μ k - r (μ k) / deriv r (μ k)) →
      |μ 0 - μStar| < δ →
      Tendsto μ atTop (𝓝 μStar) ∧
        Tendsto (fun k ↦ (μ (k + 1) - μStar) / (μ k - μStar)) atTop (𝓝 0) := by
  have habs : 0 < |r'Star| := abs_pos.mpr hne0
  have hslope0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (r (μStar + t) - r μStar)) (𝓝[≠] 0) (𝓝 r'Star) := by
    simpa only [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  obtain ⟨δ₁, hδ₁, hδ₁_slope⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hslope0 (|r'Star| / 6) (by positivity)
  have hderiv_eq : deriv r μStar = r'Star := hderiv.deriv
  obtain ⟨δ₂, hδ₂, hδ₂_cont⟩ :=
    Metric.continuousAt_iff.mp hcont (|r'Star| / 6) (by positivity)
  set δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  have hstep_contr : ∀ u : ℝ, |u - μStar| < δ →
      |(u - r u / deriv r u) - μStar| ≤ (2 / 5 : ℝ) * |u - μStar| := by
    intro u hu
    rcases eq_or_ne u μStar with rfl | hne
    · simp [hroot]
    · have hsub_ne : u - μStar ≠ 0 := sub_ne_zero.mpr hne
      have hs := hδ₁_slope (show u - μStar ∈ ({0} : Set ℝ)ᶜ from hsub_ne)
        (by simpa [Real.dist_eq] using hu.trans_le (min_le_left _ _))
      rw [Real.dist_eq, show μStar + (u - μStar) = u by ring, hroot, sub_zero,
        inv_mul_eq_div] at hs
      have hr_bound : |r u - r'Star * (u - μStar)| ≤ (|r'Star| / 6) * |u - μStar| := by
        rw [show r u - r'Star * (u - μStar) = (r u / (u - μStar) - r'Star) * (u - μStar) by
          field_simp [hsub_ne], abs_mul]
        exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
      have hd := hδ₂_cont (by simpa [Real.dist_eq] using hu.trans_le (min_le_right _ _))
      rw [Real.dist_eq, hderiv_eq] at hd
      have hd_low : (5 / 6 : ℝ) * |r'Star| ≤ |deriv r u| := by
        have htri := abs_sub_abs_le_abs_sub r'Star (deriv r u)
        rw [abs_sub_comm] at htri; linarith
      have hd_pos : 0 < |deriv r u| := lt_of_lt_of_le (by positivity) hd_low
      have hrew : (u - r u / deriv r u) - μStar =
          ((deriv r u - r'Star) * (u - μStar) - (r u - r'Star * (u - μStar))) / deriv r u := by
        field_simp [abs_pos.mp hd_pos]; ring
      rw [hrew, abs_div]
      have hnum : |(deriv r u - r'Star) * (u - μStar) - (r u - r'Star * (u - μStar))| ≤
          (|r'Star| / 3) * |u - μStar| := by
        have h1 : |(deriv r u - r'Star) * (u - μStar)| ≤ (|r'Star| / 6) * |u - μStar| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd.le (abs_nonneg _)
        exact (abs_sub _ _).trans (by linarith)
      calc |(deriv r u - r'Star) * (u - μStar) - (r u - r'Star * (u - μStar))| / |deriv r u|
          ≤ ((|r'Star| / 3) * |u - μStar|) / |deriv r u| :=
            div_le_div_of_nonneg_right hnum hd_pos.le
        _ ≤ ((|r'Star| / 3) * |u - μStar|) / ((5 / 6 : ℝ) * |r'Star|) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hd_low
        _ = (2 / 5 : ℝ) * |u - μStar| := by field_simp [habs.ne']; ring
  refine ⟨δ, hδ_pos, fun μ hstep h0 ↦ ?_⟩
  have hinv : ∀ k, |μ k - μStar| ≤ (2 / 5 : ℝ) ^ k * |μ 0 - μStar| ∧ |μ k - μStar| < δ := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ m ih =>
      rw [hstep m]
      have hc := hstep_contr (μ m) ih.2
      refine ⟨hc.trans ?_, by linarith [abs_nonneg (μ m - μStar), ih.2]⟩
      calc (2 / 5 : ℝ) * |μ m - μStar|
          ≤ (2 / 5 : ℝ) * ((2 / 5 : ℝ) ^ m * |μ 0 - μStar|) :=
            mul_le_mul_of_nonneg_left ih.1 (by norm_num)
        _ = (2 / 5 : ℝ) ^ (m + 1) * |μ 0 - μStar| := by rw [pow_succ']; ring
  have hpow0 : Tendsto (fun k ↦ (2 / 5 : ℝ) ^ k * |μ 0 - μStar|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
      |μ 0 - μStar|
  have hnorm0 : Tendsto (fun k ↦ ‖μ k - μStar‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using (hinv k).1) hpow0
  have hlim : Tendsto μ atTop (𝓝 μStar) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  exact ⟨hlim, scalar_newton_q_superlinear hroot hderiv hne0 hcont hderiv_eq hstep hlim⟩

end MultiplierIteration

end

end Papers.arxiv_2610_36350
