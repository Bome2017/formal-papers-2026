module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil and César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   Jhojan A. Rodriguez-Gil and César A. Uribe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.ConvergenceAnalysis

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# High-Probability Global Convergence of ReLU Policy Gradient (Theorem 1)

This module formalizes Remark 4 (`\label{remark_activation_freeze}`) and Theorem 1
(`\label{theorem_main_result}`, Eq. `\label{eq_lambda_star_thm}`) of Jhojan A. Rodriguez-Gil and
César A. Uribe, *Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar
LQR* (`arXiv:2604.22138v2`, `main.tex`, up to `\end{document}`),
together with an unconditional concrete non-vacuity witness on an open-loop unstable system with
nonzero stabilizing baseline gain and unbalanced initial-state moments, all proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.22138».benignMassLower_eq_formula`: closed-form formula for the controller
  preconditioner mass lower bound $\lambda_\ast$ (Eq. `\label{eq_lambda_star_thm}`).
- `Papers.«arxiv-2604.22138».exp_two_mul_lt_of_mul_exp_lt_one`,
  `Papers.«arxiv-2604.22138».posSideMass_le_exp_mul_of_fixed_group`,
  `Papers.«arxiv-2604.22138».negSideMass_le_exp_mul_of_fixed_group`,
  `Papers.«arxiv-2604.22138».posSideMass_div_le_of_fixed_group`,
  `Papers.«arxiv-2604.22138».negSideMass_div_le_of_fixed_group`: Remark 4
  (`\label{remark_activation_freeze}`) upper bound `e^{2B} < 3.109` on preconditioner mass
  amplification when an activation group stays fixed under `B e^B < 1`.
- `Papers.«arxiv-2604.22138».main_pg_convergence_of_lipschitz`: Theorem 1 for any explicit
  Lipschitz constant `L_K > 0` of `policyGrad` on `safeSet a b δ`.
- `Papers.«arxiv-2604.22138».main_pg_convergence`: headline Theorem 1
  (`\label{theorem_main_result}`).
- `Papers.«arxiv-2604.22138».nonvacuity_main_pg_convergence`: unconditional concrete
  non-vacuity witness directly instantiating `main_pg_convergence` on `a = 6 / 5 > 1`,
  `K₀ = -(6 / 5) ≠ 0`, `twoPointMeasure 1 (-2)`, and a canonical product-Gaussian initialization.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{theorem_main_result}`, Eq. `\label{eq_lambda_star_thm}`):
    `benignMassLower_eq_formula`, `main_pg_convergence_of_lipschitz`, `main_pg_convergence`.
  - Section 5 (`\label{section_proof_main_result}`, Remark 4 `\label{remark_activation_freeze}`):
    `exp_two_mul_lt_of_mul_exp_lt_one`, `posSideMass_le_exp_mul_of_fixed_group`,
    `negSideMass_le_exp_mul_of_fixed_group`, `posSideMass_div_le_of_fixed_group`,
    `negSideMass_div_le_of_fixed_group`, `main_pg_convergence_of_lipschitz`, `main_pg_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2604_22138

universe u

private lemma benignInitRadiusSq_gt_sum {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    (β ^ 2)⁻¹ + β < benignInitRadiusSq β ε := by
  rw [benignInitRadiusSq_def]
  have hsum : 0 < (β ^ 2)⁻¹ + β := by positivity
  nlinarith

private lemma benignBackboneFrac_lt_backboneProb {s S V β ε : ℝ}
    (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε0 : 0 < ε) :
    benignBackboneFrac s S V β ε <
      backboneProb ((β ^ 2)⁻¹) β (benignTau s β) (benignUpperW S β) V := by
  have h0_cdf : stdGaussianCDF 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdf_sS : 0 < stdGaussianCDF S - stdGaussianCDF s :=
    sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hsS)
  have hcdf_Vβ : 0 < 2 * stdGaussianCDF (V * β) - 1 := by
    have : 1 / 2 < stdGaussianCDF (V * β) := by
      rw [← h0_cdf]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (mul_pos hV hβ)
    linarith
  have hprob_eq : backboneProb ((β ^ 2)⁻¹) β (benignTau s β) (benignUpperW S β) V =
      (stdGaussianCDF S - stdGaussianCDF s) * (2 * stdGaussianCDF (V * β) - 1) := by
    rw [backboneProb_def, benignTau_def, benignUpperW_def]
    have hsβ_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hinv_sqrt : Real.sqrt ((β ^ 2)⁻¹) = β⁻¹ := by
      rw [Real.sqrt_inv, Real.sqrt_sq hβ.le]
    rw [mul_div_cancel_right₀ S hsβ_ne, mul_div_cancel_right₀ s hsβ_ne, hinv_sqrt, div_inv_eq_mul]
  rw [benignBackboneFrac_def, hprob_eq]
  have hp_pos : 0 < (stdGaussianCDF S - stdGaussianCDF s) * (2 * stdGaussianCDF (V * β) - 1) :=
    mul_pos hcdf_sS hcdf_Vβ
  nlinarith

private lemma neuron_sq_sum_le_exp_mul {a b q r γ σ₁Sq σ₂Sq K₀ η B : ℝ} {m : ℕ}
    {w₀ v₀ : Fin m → ℝ} {k s : ℕ} (hη : 0 ≤ η)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hs : s ≤ k + 1) (j : Fin m) :
    reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s j ^ 2 +
        reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s j ^ 2 ≤
      Real.exp (2 * B) * (w₀ j ^ 2 + v₀ j ^ 2) := by
  have hr_j := neuron_norm_le_exp_mul hη hsum hs j
  have hsq : Real.sqrt (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s j ^ 2 +
        reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s j ^ 2) ^ 2 ≤
      (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_j 2
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), mul_pow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), ← Real.exp_nat_mul] at hsq
  push_cast at hsq
  exact hsq

private lemma exists_nat_prob_half_le {C : ℝ} (hC : 0 < C) :
    ∃ m_prob : ℕ, ∀ n ≥ m_prob, (1 / 2 : ℝ) ≤ 1 - Real.exp (-C * n) := by
  obtain ⟨m_prob, hm_prob⟩ := exists_nat_gt (1 / C)
  refine ⟨m_prob, fun n hn ↦ ?_⟩
  have hn_gt : 1 / C < (n : ℝ) := hm_prob.trans_le (Nat.cast_le.mpr hn)
  have hCn_gt : 1 < C * n := by
    have h := (div_lt_iff₀ hC).mp hn_gt
    linarith
  have hexp_gt : (2 : ℝ) < Real.exp (C * n) := by
    linarith [Real.add_one_le_exp (C * n)]
  have hexp_neg_lt : Real.exp (-C * n) < 1 / 2 := by
    rw [show -C * (n : ℝ) = -(C * n) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    simpa [one_div] using hexp_gt
  linarith

/-- **Closed-form preconditioner mass lower bound** (Eq. `\label{eq_lambda_star_thm}`):
for `β ≥ 0`,
`λ_* = (1 - ε) * (Φ(S) - Φ(s)) * (2 * Φ(V * β) - 1) * (s ^ 2 * β / 4)`. -/
theorem benignMassLower_eq_formula {s S V β ε : ℝ} (hβ : 0 ≤ β) :
    benignMassLower s S V β ε =
      (1 - ε) * (stdGaussianCDF S - stdGaussianCDF s) * (2 * stdGaussianCDF (V * β) - 1) *
        (s ^ 2 * β / 4) := by
  rw [benignMassLower_def, benignBackboneFrac_def, benignTau_def, mul_pow, Real.sq_sqrt hβ]
  ring

/-- **Remark 4 (`remark_activation_freeze`), positive-side mass amplification**:
when the accumulated gradient budget up to `k` is bounded by `B` and the positive activation group
`posIndexSet` at step `s ≤ k + 1` matches `posIndexSet w₀`, the positive preconditioner mass
satisfies `posSideMass (w s) (v s) ≤ Real.exp (2 * B) * posSideMass w₀ v₀`. -/
theorem posSideMass_le_exp_mul_of_fixed_group
    {a b q r γ σ₁Sq σ₂Sq K₀ η B : ℝ} {m : ℕ} {w₀ v₀ : Fin m → ℝ} {k s : ℕ}
    (hη : 0 ≤ η)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hs : s ≤ k + 1)
    (hgroup : posIndexSet (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) = posIndexSet w₀) :
    posSideMass
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s)
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) ≤
      Real.exp (2 * B) * posSideMass w₀ v₀ := by
  rw [posSideMass_def, posSideMass_def, hgroup, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ neuron_sq_sum_le_exp_mul hη hsum hs j

/-- **Remark 4 (`remark_activation_freeze`), negative-side mass amplification**:
when the accumulated gradient budget up to `k` is bounded by `B` and the negative activation group
`negIndexSet` at step `s ≤ k + 1` matches `negIndexSet w₀`, the negative preconditioner mass
satisfies `negSideMass (w s) (v s) ≤ Real.exp (2 * B) * negSideMass w₀ v₀`. -/
theorem negSideMass_le_exp_mul_of_fixed_group
    {a b q r γ σ₁Sq σ₂Sq K₀ η B : ℝ} {m : ℕ} {w₀ v₀ : Fin m → ℝ} {k s : ℕ}
    (hη : 0 ≤ η)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hs : s ≤ k + 1)
    (hgroup : negIndexSet (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) = negIndexSet w₀) :
    negSideMass
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s)
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) ≤
      Real.exp (2 * B) * negSideMass w₀ v₀ := by
  rw [negSideMass_def, negSideMass_def, hgroup, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ neuron_sq_sum_le_exp_mul hη hsum hs j

/-- **Remark 4 (`remark_activation_freeze`), numerical amplification cap**:
if `B * Real.exp B < 1`, then `Real.exp (2 * B) < 3.109`. -/
theorem exp_two_mul_lt_of_mul_exp_lt_one {B : ℝ} (hBe : B * Real.exp B < 1) :
    Real.exp (2 * B) < (3109 / 1000 : ℝ) := by
  let b₀ : ℝ := 567145 / 1000000
  have hb₀_nn : 0 ≤ b₀ := by dsimp [b₀]; norm_num
  have hb₀_abs : |b₀| ≤ 1 := by dsimp [b₀]; norm_num
  have hlow : (∑ i ∈ Finset.range 8, b₀ ^ i / (i.factorial : ℝ)) ≤ Real.exp b₀ :=
    Real.sum_le_exp_of_nonneg hb₀_nn 8
  have hb₀_prod : 1 ≤ b₀ * Real.exp b₀ := by
    have hnum : (1 : ℝ) ≤ b₀ * ∑ i ∈ Finset.range 8, b₀ ^ i / (i.factorial : ℝ) := by
      dsimp [b₀]
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans (mul_le_mul_of_nonneg_left hlow hb₀_nn)
  have hB_lt : B < b₀ := by
    by_contra hnot
    rw [not_lt] at hnot
    have hle : b₀ * Real.exp b₀ ≤ B * Real.exp B :=
      mul_le_mul hnot (Real.exp_le_exp.mpr hnot) (Real.exp_pos b₀).le (hb₀_nn.trans hnot)
    linarith
  have hbound := Real.exp_bound hb₀_abs (n := 8) (by norm_num)
  have hexp_b₀_le : Real.exp b₀ ≤ (176323 / 100000 : ℝ) := by
    have h1 := (abs_le.mp hbound).2
    have h2 : (∑ i ∈ Finset.range 8, b₀ ^ i / (i.factorial : ℝ)) +
        |b₀| ^ 8 * ((Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) ≤ (176323 / 100000 : ℝ) := by
      dsimp [b₀]
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_B_lt : Real.exp B < (176323 / 100000 : ℝ) :=
    (Real.exp_lt_exp.mpr hB_lt).trans_le hexp_b₀_le
  have hsq : Real.exp (2 * B) = Real.exp B ^ 2 := by
    rw [show (2 : ℝ) * B = B + B by ring, Real.exp_add, sq]
  rw [hsq]
  have hlt_sq : Real.exp B ^ 2 < (176323 / 100000 : ℝ) ^ 2 := by
    have hpos := Real.exp_pos B
    nlinarith
  linarith [show ((176323 / 100000 : ℝ) ^ 2) < 3109 / 1000 by norm_num]

/-- **Remark 4 (`remark_activation_freeze`), positive-side mass amplification ratio**:
when the positive activation group remains fixed through step `s ≤ k + 1` and `B * Real.exp B < 1`,
`posSideMass (w s) (v s) / posSideMass w₀ v₀ ≤ Real.exp (2 * B) < 3.109`. -/
theorem posSideMass_div_le_of_fixed_group
    {a b q r γ σ₁Sq σ₂Sq K₀ η B : ℝ} {m : ℕ} {w₀ v₀ : Fin m → ℝ} {k s : ℕ}
    (hη : 0 ≤ η) (hBe : B * Real.exp B < 1) (hG0 : 0 < posSideMass w₀ v₀)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hs : s ≤ k + 1)
    (hgroup : posIndexSet (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) = posIndexSet w₀) :
    posSideMass
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s)
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) /
      posSideMass w₀ v₀ ≤ Real.exp (2 * B) ∧
      Real.exp (2 * B) < (3109 / 1000 : ℝ) :=
  ⟨(div_le_iff₀ hG0).mpr (posSideMass_le_exp_mul_of_fixed_group hη hsum hs hgroup),
    exp_two_mul_lt_of_mul_exp_lt_one hBe⟩

/-- **Remark 4 (`remark_activation_freeze`), negative-side mass amplification ratio**:
when the negative activation group remains fixed through step `s ≤ k + 1` and `B * Real.exp B < 1`,
`negSideMass (w s) (v s) / negSideMass w₀ v₀ ≤ Real.exp (2 * B) < 3.109`. -/
theorem negSideMass_div_le_of_fixed_group
    {a b q r γ σ₁Sq σ₂Sq K₀ η B : ℝ} {m : ℕ} {w₀ v₀ : Fin m → ℝ} {k s : ℕ}
    (hη : 0 ≤ η) (hBe : B * Real.exp B < 1) (hG0 : 0 < negSideMass w₀ v₀)
    (hsum : η * ∑ t ∈ Finset.range (k + 1),
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq
        (effectiveGains K₀ (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t)
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ t))‖ ≤ B)
    (hs : s ≤ k + 1)
    (hgroup : negIndexSet (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) = negIndexSet w₀) :
    negSideMass
        (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s)
        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ s) /
      negSideMass w₀ v₀ ≤ Real.exp (2 * B) ∧
      Real.exp (2 * B) < (3109 / 1000 : ℝ) :=
  ⟨(div_le_iff₀ hG0).mpr (negSideMass_le_exp_mul_of_fixed_group hη hsum hs hgroup),
    exp_two_mul_lt_of_mul_exp_lt_one hBe⟩

/-- **Theorem 1 (`theorem_main_result`) for any explicit Lipschitz constant `L_K > 0` on
`safeSet a b δ`**: under Assumptions 1–2, `0 < δ < commonMargin a b q r γ K₀`, `0 < s < S`,
`V > 0`, and `0 < ε < 1`, there exist `β₀ > 0` and maps `m₀(·) ≥ 2`, `C₀(·) > 0` such that for
every `β ≥ β₀`, `IsBenignScale` holds and `0 < admissibleStepCap`, and for every width
`m ≥ m₀ β`, every admissible step size `η`, and every independent Gaussian initialization
`w_{j,0} ~ 𝒩(0, β/m)`, `v_{j,0} ~ 𝒩(0, β^{-2}/m)`, we have `7 / 9 ≤ ϱ < 1` and with
probability at least `1 - exp(-C₀(β) m)` all iterates stay in `safeSet a b δ`, decay geometrically
in both excess cost and squared controller error at rate `ϱ`, and converge in weight space to a
realization of `optimalTwoGain a b q r γ`. -/
theorem main_pg_convergence_of_lipschitz
    {a b q r γ σ₁Sq σ₂Sq K₀ δ L_K s S V ε : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hK₀ : |a + b * K₀| < 1) (hopt : |a + b * optimalGain a b q r γ| < 1)
    (hδ : 0 < δ) (hδ_lt : δ < commonMargin a b q r γ K₀)
    (hL0 : 0 < L_K)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_K * ‖μ₁ - μ₂‖)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ β₀ > 0, ∃ (m₀ : ℝ → ℕ) (C₀ : ℝ → ℝ),
      ∀ β ≥ β₀,
        2 ≤ m₀ β ∧ 0 < C₀ β ∧
        let α_K := plConstant a b q r γ σ₁Sq σ₂Sq ρ
        let G_max := maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ
        let Δ_max := maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ
        let C_grad := gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K
        let M_w := benignMw α_K Δ_max C_grad s S V β ε
        let M_v := benignMv β V
        IsBenignScale a b q r γ σ₁Sq σ₂Sq δ G_max α_K Δ_max C_grad s S V β ε M_w M_v ∧
        0 < admissibleStepCap a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w
          M_v ∧
        ∀ (m : ℕ), m₀ β ≤ m →
          ∀ {η : ℝ},
            IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w
              M_v η →
            let ϱ := benignRate α_K s S V β η ε
            (7 / 9 : ℝ) ≤ ϱ ∧ ϱ < 1 ∧
            ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
              {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P ((β ^ 2)⁻¹) β w₀ v₀ →
              let μ_opt := optimalTwoGain a b q r γ
              1 - Real.exp (-(C₀ β) * m) ≤
                P.real {ω |
                  (∀ k : ℕ,
                    let w_k := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                      (fun j ↦ v₀ j ω) k
                    let v_k := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                      (fun j ↦ v₀ j ω) k
                    let μ_k := effectiveGains K₀ w_k v_k
                    μ_k ∈ safeSet a b δ ∧
                      expectedCost a b q r γ ρ (twoGainPolicy μ_k) -
                          expectedCost a b q r γ ρ (twoGainPolicy μ_opt) ≤
                        ϱ ^ k * (expectedCost a b q r γ ρ (twoGainPolicy
                            (effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω))) -
                          expectedCost a b q r γ ρ (twoGainPolicy μ_opt)) ∧
                      ‖μ_k - μ_opt‖ ^ 2 ≤
                        (ϱ ^ k * (expectedCost a b q r γ ρ (twoGainPolicy
                              (effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω))) -
                            expectedCost a b q r γ ρ (twoGainPolicy μ_opt))) /
                          ((r + γ * b ^ 2 * riccatiCoeff a b q r γ) *
                            minSecondMoment σ₁Sq σ₂Sq)) ∧
                  Summable (fun k : ℕ ↦ Real.sqrt (∑ j : Fin m,
                    ((reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                          (fun j ↦ v₀ j ω) (k + 1) j -
                        reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                          (fun j ↦ v₀ j ω) k j) ^ 2 +
                      (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                          (fun j ↦ v₀ j ω) (k + 1) j -
                        reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                          (fun j ↦ v₀ j ω) k j) ^ 2))) ∧
                  ∃ w_lim v_lim : Fin m → ℝ,
                    Tendsto (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                        (fun j ↦ v₀ j ω)) atTop (𝓝 w_lim) ∧
                    Tendsto (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                        (fun j ↦ v₀ j ω)) atTop (𝓝 v_lim) ∧
                    effectiveGains K₀ w_lim v_lim = μ_opt} := by
  let δ₀ := commonMargin a b q r γ K₀
  have hδ₀ : 0 < δ₀ := commonMargin_pos hK₀ hopt
  have hK₀_margin : |a + b * K₀| ≤ 1 - δ₀ := by
    have hle : δ₀ ≤ 1 - |a + b * K₀| := min_le_left _ _
    linarith
  have hopt_margin : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀ := by
    have hle : δ₀ ≤ 1 - |a + b * optimalGain a b q r γ| := min_le_right _ _
    linarith
  have hδ2 : δ < 2 := by
    have hδ₀_le : δ₀ ≤ 1 := commonMargin_le_one a b q r γ K₀
    linarith
  let α_K := plConstant a b q r γ σ₁Sq σ₂Sq ρ
  let G_max := maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ
  let Δ_max := maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ
  let C_grad := gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K
  have hα_K : 0 < α_K := plConstant_pos hρ hb hq hr hγ0 hγ1 hopt
  have hG_max : 0 < G_max :=
    maxPolicyGradNorm_pos hb hq.le hr hγ0.le hγ1 hδ hδ2 (add_pos hρ.1 hρ.2.1)
  have hΔ_max : 0 < Δ_max := maxInitCostGap_pos hρ hb hq hr hγ0 hγ1 hδ hδ_lt hopt_margin
  have hC_grad : 0 < C_grad := gradUpperConst_pos hb hq hr hγ0 hρ.1 hρ.2.1 hL0
  have hα_le : α_K ≤ L_K :=
    plConstant_le_lipschitz hρ hb hq hr hγ0 hγ1 hδ hδ2 hδ_lt.le hopt_margin hL0.le hLip
  obtain ⟨β₀, hβ₀, hscale_all⟩ := exists_benign_scale_admissible
    (a := a) (b := b) (q := q) (r := r) (γ := γ) (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq)
    (δ := δ) (δ₀ := δ₀) (G_max := G_max) (L_K := L_K) (α_K := α_K) (Δ_max := Δ_max)
    (C_grad := C_grad) (s := s) (S := S) (V := V) (ε := ε)
    hq hr hγ0 hγ1 hδ hδ_lt hopt_margin hρ.1 hρ.2.1 hL0 hα_K hG_max hs0 hsS hV hε0 hε1
  have hprob_exists : ∀ β : ℝ, β₀ ≤ β →
      ∃ m_E : ℕ, ∃ C > 0, 2 ≤ m_E ∧ ∀ (m : ℕ), m_E ≤ m →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P ((β ^ 2)⁻¹) β w₀ v₀ →
          1 - Real.exp (-C * m) ≤
            P.real {ω | goodInitEvent a b K₀ δ
              (benignBackboneFrac s S V β ε) (benignTau s β) (benignUpperW S β) V
              (benignInitRadiusSq β ε)
              (badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V)
              (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V)
              (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)} := by
    intro β hβ
    have hβ_pos : 0 < β := hβ₀.trans_le hβ
    have hbenign := (hscale_all β hβ).1
    rw [isBenignScale_iff] at hbenign
    dsimp only at hbenign
    have hBe : Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
        benignGradSumBound α_K Δ_max C_grad s S V β ε < 1 := hbenign.2.1
    have hMw := expectedBadMassW_lt_benignMw_of_pos hα_K hΔ_max hC_grad hs0 hsS hV hβ_pos hε1 hBe
    have hMv := expectedBadMassV_lt_benignMv hβ_pos hV.le
    have hτW : benignTau s β < benignUpperW S β := by
      rw [benignTau_def, benignUpperW_def]
      exact mul_lt_mul_of_pos_right hsS (Real.sqrt_pos.mpr hβ_pos)
    obtain ⟨m_E, C, hC, hprob⟩ := prob_goodInitEvent_ge
      (a := a) (b := b) (δ₀ := δ₀) (δ := δ) (α := (β ^ 2)⁻¹) (β := β)
      (c := benignBackboneFrac s S V β ε) (τ := benignTau s β) (W := benignUpperW S β)
      (V := V) (R_sq := benignInitRadiusSq β ε)
      (τ_w := badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V)
      (M_w := benignMw α_K Δ_max C_grad s S V β ε) (M_v := benignMv β V)
      hb K₀ hK₀_margin hδ_lt (by positivity) hβ_pos (benignInitRadiusSq_gt_sum hβ_pos hε0)
      hτW hV (benignBackboneFrac_pos hsS hV hβ_pos hε1)
      (benignBackboneFrac_lt_backboneProb hsS hV hβ_pos hε0) hMw hMv
    exact ⟨max 2 m_E, C, hC, le_max_left 2 m_E,
      fun m hm {Ω} _ {P} _ {w₀ v₀} hinit ↦ hprob m ((le_max_right 2 m_E).trans hm) hinit⟩
  let m₀ : ℝ → ℕ := fun β ↦ if h : β₀ ≤ β then (hprob_exists β h).choose else 2
  let C₀ : ℝ → ℝ := fun β ↦ if h : β₀ ≤ β then (hprob_exists β h).choose_spec.choose else 1
  refine ⟨β₀, hβ₀, m₀, C₀, fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := hβ₀.trans_le hβ
  obtain ⟨hC_pos, hm_ge2, hprob⟩ := (hprob_exists β hβ).choose_spec.choose_spec
  obtain ⟨hbenign, hcap_pos⟩ := hscale_all β hβ
  dsimp only [m₀, C₀]
  simp only [hβ, ↓reduceDIte]
  refine ⟨hm_ge2, hC_pos, hbenign, hcap_pos, fun m hm η hη ↦ ?_⟩
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) (hm_ge2.trans hm)
  have hMw_nn : 0 ≤ benignMw α_K Δ_max C_grad s S V β ε := by
    rw [benignMw_def]
    exact mul_nonneg zero_le_two (expectedBadMassW_nonneg (by positivity) hβ_pos.le _)
  have hMv_nn : 0 ≤ benignMv β V := by
    rw [benignMv_def]
    exact mul_nonneg zero_le_two (expectedBadMassV_nonneg (by positivity) hβ_pos.le V)
  have hrate := benignRate_ge_seven_ninths_and_lt_one hs0 hsS hV hβ_pos hε0 hε1
    hα_K hα_le hG_max hMw_nn hMv_nn hη
  refine ⟨hrate.1, hrate.2, fun {Ω} _ {P} _ {w₀ v₀} hinit ↦ ?_⟩
  refine (hprob m hm hinit).trans (measureReal_mono fun ω hω ↦ ?_)
  exact ⟨deterministic_pg_convergence_on_goodInitEvent hρ hb hq hr hγ0 hγ1 hδ₀ hopt_margin
      hδ hδ_lt hL0 hLip hs0 hsS hV hβ_pos hε0 hε1 hbenign hη hm_pos hω,
    weights_converge_to_optimal_of_goodInitEvent hρ hb hq hr hγ0 hγ1 hδ₀ hopt_margin
      hδ hδ_lt hL0 hLip hs0 hsS hV hβ_pos hε0 hε1 hbenign hη hm_pos hω⟩

/-- **Theorem 1 (`theorem_main_result`), High-Probability Global Convergence of ReLU Policy
Gradient**: under Assumptions 1–2 (`b ≠ 0`, `|a + b * K₀| < 1`, `|a + b * K⋆| < 1`,
`HasInitialMoments ρ σ₁Sq σ₂Sq`), `0 < δ < commonMargin a b q r γ K₀`, `0 < s < S`, `V > 0`, and
`0 < ε < 1`, there exist a `policyGrad` Lipschitz constant `L_K > 0` on `safeSet a b δ` (with
`α_K ≤ L_K`), an initialization scale threshold `β₀ > 0`, and maps `m₀(·) ≥ 2` and `C₀(·) > 0`
such that for every `β ≥ β₀`, every width `m ≥ m₀ β`, every admissible step size `0 < η ≤ η₀(β)`,
and every independent Gaussian initialization `w_{j,0} ~ 𝒩(0, β/m)`, `v_{j,0} ~ 𝒩(0, β^{-2}/m)`,
the contraction factor satisfies `7 / 9 ≤ ϱ < 1` and with probability at least `1 - exp(-C₀(β) m)`
all ReLU policy-gradient iterates remain in `safeSet a b δ`, decay geometrically in excess cost
and squared controller distance at rate `ϱ`, and converge in weight space to a realization of
`optimalTwoGain a b q r γ`. -/
theorem main_pg_convergence
    {a b q r γ σ₁Sq σ₂Sq K₀ δ s S V ε : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hK₀ : |a + b * K₀| < 1) (hopt : |a + b * optimalGain a b q r γ| < 1)
    (hδ : 0 < δ) (hδ_lt : δ < commonMargin a b q r γ K₀)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ L_K > 0,
      (∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
        ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
          L_K * ‖μ₁ - μ₂‖) ∧
      plConstant a b q r γ σ₁Sq σ₂Sq ρ ≤ L_K ∧
      ∃ β₀ > 0, ∃ (m₀ : ℝ → ℕ) (C₀ : ℝ → ℝ),
        ∀ β ≥ β₀,
          2 ≤ m₀ β ∧ 0 < C₀ β ∧
          let α_K := plConstant a b q r γ σ₁Sq σ₂Sq ρ
          let G_max := maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ
          let Δ_max := maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ
          let C_grad := gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K
          let M_w := benignMw α_K Δ_max C_grad s S V β ε
          let M_v := benignMv β V
          IsBenignScale a b q r γ σ₁Sq σ₂Sq δ G_max α_K Δ_max C_grad s S V β ε M_w M_v ∧
          0 < admissibleStepCap a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w
            M_v ∧
          ∀ (m : ℕ), m₀ β ≤ m →
            ∀ {η : ℝ},
              IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w
                M_v η →
              let ϱ := benignRate α_K s S V β η ε
              (7 / 9 : ℝ) ≤ ϱ ∧ ϱ < 1 ∧
              ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
                {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P ((β ^ 2)⁻¹) β w₀ v₀ →
                let μ_opt := optimalTwoGain a b q r γ
                1 - Real.exp (-(C₀ β) * m) ≤
                  P.real {ω |
                    (∀ k : ℕ,
                      let w_k := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                        (fun j ↦ v₀ j ω) k
                      let v_k := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                        (fun j ↦ v₀ j ω) k
                      let μ_k := effectiveGains K₀ w_k v_k
                      μ_k ∈ safeSet a b δ ∧
                        expectedCost a b q r γ ρ (twoGainPolicy μ_k) -
                            expectedCost a b q r γ ρ (twoGainPolicy μ_opt) ≤
                          ϱ ^ k * (expectedCost a b q r γ ρ (twoGainPolicy
                              (effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω))) -
                            expectedCost a b q r γ ρ (twoGainPolicy μ_opt)) ∧
                        ‖μ_k - μ_opt‖ ^ 2 ≤
                          (ϱ ^ k * (expectedCost a b q r γ ρ (twoGainPolicy
                                (effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω))) -
                              expectedCost a b q r γ ρ (twoGainPolicy μ_opt))) /
                            ((r + γ * b ^ 2 * riccatiCoeff a b q r γ) *
                              minSecondMoment σ₁Sq σ₂Sq)) ∧
                    Summable (fun k : ℕ ↦ Real.sqrt (∑ j : Fin m,
                      ((reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                            (fun j ↦ v₀ j ω) (k + 1) j -
                          reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                            (fun j ↦ v₀ j ω) k j) ^ 2 +
                        (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                            (fun j ↦ v₀ j ω) (k + 1) j -
                          reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                            (fun j ↦ v₀ j ω) k j) ^ 2))) ∧
                    ∃ w_lim v_lim : Fin m → ℝ,
                      Tendsto (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                          (fun j ↦ v₀ j ω)) atTop (𝓝 w_lim) ∧
                      Tendsto (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η (fun j ↦ w₀ j ω)
                          (fun j ↦ v₀ j ω)) atTop (𝓝 v_lim) ∧
                      effectiveGains K₀ w_lim v_lim = μ_opt} := by
  let δ₀ := commonMargin a b q r γ K₀
  have hδ₀ : 0 < δ₀ := commonMargin_pos hK₀ hopt
  have hopt_margin : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀ := by
    have hle : δ₀ ≤ 1 - |a + b * optimalGain a b q r γ| := min_le_right _ _
    linarith
  have hδ2 : δ < 2 := by
    have hδ₀_le : δ₀ ≤ 1 := commonMargin_le_one a b q r γ K₀
    linarith
  obtain ⟨L_K, hL0, hLip⟩ :=
    exists_lipschitz_policyGrad (a := a) (b := b) (q := q) (r := r) (γ := γ)
      (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (δ := δ)
      hb hq.le hr.le hγ0.le hγ1 hδ hδ2 hρ.1.le hρ.2.1.le (add_pos hρ.1 hρ.2.1)
  have hα_le : plConstant a b q r γ σ₁Sq σ₂Sq ρ ≤ L_K :=
    plConstant_le_lipschitz hρ hb hq hr hγ0 hγ1 hδ hδ2 hδ_lt.le hopt_margin hL0.le hLip
  exact ⟨L_K, hL0, hLip, hα_le,
    main_pg_convergence_of_lipschitz hρ hb hq hr hγ0 hγ1 hK₀ hopt hδ hδ_lt hL0 hLip
      hs0 hsS hV hε0 hε1⟩

/-- **Unconditional concrete non-vacuity witness for Theorem 1 (`main_pg_convergence`)**:
instantiates `main_pg_convergence` directly on the open-loop unstable LQR system `a = 6 / 5 > 1`,
`b = 1`, nonzero stabilizing baseline `K₀ = -(6 / 5) ≠ 0`, `q = 1`, `r = 1`, `γ = 1 / 2`, genuinely
unbalanced two-point initial-state distribution `twoPointMeasure 1 (-2)` (`σ₁Sq = 1 / 2 ≠ 2 =
σ₂Sq`), `δ = 1 / 10`, `s = 1 / 2`, `S = 2`, `V = 2`, `ε = 1 / 2`, `β = β₀`,
`η = admissibleStepCap ...`, `m = max (m₀ β₀) m_prob`, and canonical product Gaussian probability
space `(Ω, P, w₀, v₀)` certifying `1 / 2 ≤ 1 - exp(-C₀ m) ≤ P.real {ω | ...}`. -/
theorem nonvacuity_main_pg_convergence :
    ∃ (L_K β η C₀ : ℝ) (m₀ m : ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (w₀ v₀ : Fin m → Ω → ℝ),
      let a : ℝ := 6 / 5; let K₀ : ℝ := -(6 / 5); let ρ := twoPointMeasure 1 (-2)
      let α_K := plConstant a 1 1 1 (1 / 2) (1 / 2) 2 ρ
      let G_max := maxPolicyGradNorm a 1 1 1 (1 / 2) (1 / 2) 2 (1 / 10)
      let Δ_max := maxInitCostGap a 1 1 1 (1 / 2) (1 / 2) 2 (1 / 10) ρ
      let C_grad := gradUpperConst a 1 1 1 (1 / 2) (1 / 2) 2 L_K
      let M_w := benignMw α_K Δ_max C_grad (1 / 2) 2 2 β (1 / 2)
      let M_v := benignMv β 2; let ϱ := benignRate α_K (1 / 2) 2 2 β η (1 / 2)
      1 < a ∧ K₀ ≠ 0 ∧ optimalGain (6 / 5) 1 1 1 (1 / 2) ≠ 0 ∧ HasInitialMoments ρ (1 / 2) 2 ∧
      0 < L_K ∧ 0 < β ∧ 2 ≤ m₀ ∧ m₀ ≤ m ∧ 0 < C₀ ∧
      IsBenignScale a 1 1 1 (1 / 2) (1 / 2) 2 (1 / 10) G_max α_K Δ_max C_grad
        (1 / 2) 2 2 β (1 / 2) M_w M_v ∧
      IsAdmissibleStepSize a 1 1 1 (1 / 2) (1 / 2) 2 (1 / 10) G_max L_K α_K Δ_max C_grad
        (1 / 2) 2 2 β (1 / 2) M_w M_v η ∧
      (7 / 9 : ℝ) ≤ ϱ ∧ ϱ < 1 ∧
      IsGaussianInit P ((β ^ 2)⁻¹) β w₀ v₀ ∧
      (1 / 2 : ℝ) ≤ 1 - Real.exp (-C₀ * m) ∧
      1 - Real.exp (-C₀ * m) ≤
        P.real {ω |
          (∀ k : ℕ,
            let w_k := reluGradIterW a 1 1 1 (1 / 2) (1 / 2) 2 K₀ η (fun j ↦ w₀ j ω)
              (fun j ↦ v₀ j ω) k
            let v_k := reluGradIterV a 1 1 1 (1 / 2) (1 / 2) 2 K₀ η (fun j ↦ w₀ j ω)
              (fun j ↦ v₀ j ω) k
            let μ_k := effectiveGains K₀ w_k v_k
            let μ_opt := optimalTwoGain a 1 1 1 (1 / 2)
            μ_k ∈ safeSet a 1 (1 / 10) ∧
              expectedCost a 1 1 1 (1 / 2) ρ (twoGainPolicy μ_k) -
                  expectedCost a 1 1 1 (1 / 2) ρ (twoGainPolicy μ_opt) ≤
                ϱ ^ k * (expectedCost a 1 1 1 (1 / 2) ρ
                  (twoGainPolicy (effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω))) -
                  expectedCost a 1 1 1 (1 / 2) ρ (twoGainPolicy μ_opt)) ∧
              ‖μ_k - μ_opt‖ ^ 2 ≤
                (ϱ ^ k * (expectedCost a 1 1 1 (1 / 2) ρ
                    (twoGainPolicy (effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω))) -
                    expectedCost a 1 1 1 (1 / 2) ρ (twoGainPolicy μ_opt))) /
                  ((1 + (1 / 2) * 1 ^ 2 * riccatiCoeff a 1 1 1 (1 / 2)) *
                    minSecondMoment (1 / 2) 2)) ∧
          Summable (fun k : ℕ ↦ Real.sqrt (∑ j : Fin m,
            ((reluGradIterW a 1 1 1 (1 / 2) (1 / 2) 2 K₀ η (fun j ↦ w₀ j ω)
                  (fun j ↦ v₀ j ω) (k + 1) j -
                reluGradIterW a 1 1 1 (1 / 2) (1 / 2) 2 K₀ η (fun j ↦ w₀ j ω)
                  (fun j ↦ v₀ j ω) k j) ^ 2 +
              (reluGradIterV a 1 1 1 (1 / 2) (1 / 2) 2 K₀ η (fun j ↦ w₀ j ω)
                  (fun j ↦ v₀ j ω) (k + 1) j -
                reluGradIterV a 1 1 1 (1 / 2) (1 / 2) 2 K₀ η (fun j ↦ w₀ j ω)
                  (fun j ↦ v₀ j ω) k j) ^ 2))) ∧
          ∃ w_lim v_lim : Fin m → ℝ,
            Tendsto (reluGradIterW a 1 1 1 (1 / 2) (1 / 2) 2 K₀ η (fun j ↦ w₀ j ω)
                (fun j ↦ v₀ j ω)) atTop (𝓝 w_lim) ∧
            Tendsto (reluGradIterV a 1 1 1 (1 / 2) (1 / 2) 2 K₀ η (fun j ↦ w₀ j ω)
                (fun j ↦ v₀ j ω)) atTop (𝓝 v_lim) ∧
            effectiveGains K₀ w_lim v_lim = optimalTwoGain a 1 1 1 (1 / 2)} := by
  let a : ℝ := 6 / 5; let K₀ : ℝ := -(6 / 5); let ρ : Measure ℝ := twoPointMeasure 1 (-2)
  have hρ : HasInitialMoments ρ (1 / 2) 2 := hasInitialMoments_twoPointMeasure_one_neg_two
  have hK₀ : |a + 1 * K₀| < 1 := by dsimp [a, K₀]; norm_num
  have hP_ge1 : 1 ≤ riccatiCoeff a 1 1 1 (1 / 2) :=
    riccatiCoeff_ge_q one_ne_zero zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hP_pos : 0 < riccatiCoeff a 1 1 1 (1 / 2) := zero_lt_one.trans_le hP_ge1
  have hopt_le : |a + 1 * optimalGain a 1 1 1 (1 / 2)| ≤ 4 / 5 := by
    rw [add_mul_optimalGain_eq one_ne_zero zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)]
    have hden_pos : 0 < 1 + (1 / 2 : ℝ) * 1 ^ 2 * riccatiCoeff a 1 1 1 (1 / 2) := by positivity
    rw [abs_of_nonneg (div_nonneg (by dsimp [a]; norm_num) hden_pos.le), div_le_iff₀ hden_pos]
    dsimp [a]; nlinarith
  have hopt : |a + 1 * optimalGain a 1 1 1 (1 / 2)| < 1 := hopt_le.trans_lt (by norm_num)
  have hδ_lt : (1 / 10 : ℝ) < commonMargin a 1 1 1 (1 / 2) K₀ := by
    rw [commonMargin_def]
    exact lt_min (by dsimp [a, K₀]; norm_num) (by linarith)
  have hK_opt_ne : optimalGain (6 / 5) 1 1 1 (1 / 2) ≠ 0 := by
    rw [optimalGain_def]
    have hnum_pos : 0 < (1 / 2 : ℝ) * (6 / 5) * 1 * riccatiCoeff (6 / 5) 1 1 1 (1 / 2) := by
      have := hP_pos; dsimp [a] at this; positivity
    have hden_pos : 0 < 1 + (1 / 2 : ℝ) * 1 ^ 2 * riccatiCoeff (6 / 5) 1 1 1 (1 / 2) := by
      have := hP_pos; dsimp [a] at this; positivity
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos hnum_pos) hden_pos).ne
  obtain ⟨L_K, hL0, _hLip, _hα_le, β₀, hβ₀, m₀_fn, C₀_fn, hconv⟩ :=
    main_pg_convergence (s := 1 / 2) (S := 2) (V := 2) (ε := 1 / 2) hρ one_ne_zero zero_lt_one
      zero_lt_one (by norm_num) (by norm_num) hK₀ hopt (by norm_num) hδ_lt (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hm₀_ge2, hC₀_pos, hbenign, hcap_pos, hfor_m⟩ := hconv β₀ le_rfl
  let α_K := plConstant a 1 1 1 (1 / 2) (1 / 2) 2 ρ
  let G_max := maxPolicyGradNorm a 1 1 1 (1 / 2) (1 / 2) 2 (1 / 10)
  let Δ_max := maxInitCostGap a 1 1 1 (1 / 2) (1 / 2) 2 (1 / 10) ρ
  let C_grad := gradUpperConst a 1 1 1 (1 / 2) (1 / 2) 2 L_K
  let M_w := benignMw α_K Δ_max C_grad (1 / 2) 2 2 β₀ (1 / 2)
  let M_v := benignMv β₀ 2
  let η : ℝ := admissibleStepCap a 1 1 1 (1 / 2) (1 / 2) 2 (1 / 10) G_max L_K α_K Δ_max C_grad
    (1 / 2) 2 2 β₀ (1 / 2) M_w M_v
  have hη : IsAdmissibleStepSize a 1 1 1 (1 / 2) (1 / 2) 2 (1 / 10) G_max L_K α_K Δ_max C_grad
      (1 / 2) 2 2 β₀ (1 / 2) M_w M_v η := ⟨hcap_pos, le_rfl⟩
  obtain ⟨m_prob, hm_prob⟩ := exists_nat_prob_half_le hC₀_pos
  let m : ℕ := max (m₀_fn β₀) m_prob
  have hm_ge_m0 : m₀_fn β₀ ≤ m := le_max_left _ _
  have hm_ge_prob : m_prob ≤ m := le_max_right _ _
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) (hm₀_ge2.trans hm_ge_m0)
  obtain ⟨hrate_ge, hrate_lt, hprob_all⟩ := hfor_m m hm_ge_m0 hη
  obtain ⟨Ω, instM, P, instP, w₀, v₀, hinit⟩ :=
    exists_isGaussianInit (α := (β₀ ^ 2)⁻¹) (β := β₀) (m := m) (by positivity) hβ₀ hm_pos
  refine ⟨L_K, β₀, η, C₀_fn β₀, m₀_fn β₀, m, Ω, instM, P, instP, w₀, v₀,
    (by norm_num : (1 : ℝ) < a), (by norm_num : K₀ ≠ 0), hK_opt_ne, hρ, hL0, hβ₀,
    hm₀_ge2, hm_ge_m0, hC₀_pos, hbenign, hη, hrate_ge, hrate_lt, hinit, hm_prob m hm_ge_prob, ?_⟩
  exact hprob_all hinit

end Papers.arxiv_2604_22138
