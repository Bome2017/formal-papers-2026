module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Michael Neilan,
   Charles Parker, L. Ridgway Scott, "On the convergence of iterated penalty methods for
   structure-preserving discretizations of saddle point problems", arXiv:2605.27069 (v1),
   https://arxiv.org/abs/2605.27069v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27069.IteratedPenaltyStep

import Papers.arxiv_2605_27069.Implementation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two-Parameter Error Estimates and Geometric Convergence of Iterated Penalty Methods

This module establishes the two-parameter error estimates and geometric convergence theory for the
iterated penalty method on real Hilbert spaces `V` and `Q` (without finite-dimensionality),
covering general `λ ≠ ρ` iterations, single-parameter `λ = ρ` geometric convergence rates across
all four stability regimes, exact two-step and geometric convergence when `a` vanishes on
`leftAOrth a D`, verified counterexamples for two minor discrepancies in the source text, and an
explicit indefinite saddle-point witness demonstrating non-vacuity of the general regime outside
`(A1)`–`(A3)`.

## Main declarations

- **Convergence rate functions**: `etaRate`, `tauRate`, `xiRate`, `convRateA1`, `convRateA2`.
- **Two-parameter operator bounds and error estimates**: `primalErrorPropOp_eq_combo`,
  `multiplierErrorPropOp_eq_combo`, `iterPenalty2_error_{gen,A1,A2,A3}`.
- **Geometric sum identity, counterexample, and qualitative convergence**: `geom_sum_eta_tau`,
  `geom_sum_eta_tau_extra_factor_counterexample`, `iterPenalty2_tendsto_{gen,A1,A2,A3}`.
- **Single-parameter (`λ = ρ`) geometric convergence**: `c4Gen_div_eq_convRateGen`,
  `convRateGen_eq_rho0_div`, `convRateGen_eq_explicit`, `convRateGen_lt_one`,
  `beta_le_of_nontrivial`, `xiRate_same_gen_eq_and_le_tauRate`, `convRateA1_lt_one`,
  `convRateA2_lt_one`, `iterPenalty_oneParam_conv_{gen,A1,A2,A3}`.
- **Maximally rank-deficient `a` on `leftAOrth` (`A Z̃ = {0}`)**:
  `D_inverse_DStar_of_leftAOrth_apply_zero`, `iterPenalty_error_of_leftAOrth_apply_zero`,
  `iterPenalty_exact_two_steps_of_leftAOrth_apply_zero`,
  `iterPenalty_tendsto_of_leftAOrth_apply_zero`, `leftAOrthZeroWitnessA`,
  `leftAOrth_zero_two_param_counterexample`.
- **Indefinite general-regime witness**: `indefiniteWitnessA`, `indefiniteConvWitness_nonvacuous`.

## Source correspondence

- `paper-ima.tex` (arXiv:2605.27069v1):
  - `\label{thm:iter-penalty-2param-error}`,
    `\label{eqn:iter-penalty-2param-error-px-agen}` (Section 4, lines 1649–1798):
    `etaRate`, `tauRate`, `xiRate`, `iterPenalty2_error_{gen,A1,A2,A3}`, `geom_sum_eta_tau`,
    `geom_sum_eta_tau_extra_factor_counterexample`, `iterPenalty2_tendsto_{gen,A1,A2,A3}`.
  - `\label{cor:iter-penalty-conv}`, `\label{eqn:iter-penalty-geo-rate-conv-asspd}`
    (Section 4, lines 1800–1885): `convRateA1`, `convRateA2`, `c4Gen_div_eq_convRateGen`,
    `convRateGen_eq_rho0_div`, `convRateGen_eq_explicit`, `convRateGen_lt_one`,
    `xiRate_same_gen_eq_and_le_tauRate`, `iterPenalty_oneParam_conv_{gen,A1,A2,A3}`.
  - Remark 4.2 (Section 4, lines 1887–1921): `iterPenalty_error_of_leftAOrth_apply_zero`,
    `iterPenalty_exact_two_steps_of_leftAOrth_apply_zero`,
    `iterPenalty_tendsto_of_leftAOrth_apply_zero`, `leftAOrth_zero_two_param_counterexample`.

## Formalization Notes

1. In the unnumbered display immediately following Theorem 4.3 (`paper-ima.tex`, lines 1787–1791,
   `arXiv:2605.27069v1`), the geometric sum `\sum_{i=1}^n \eta^{n-i} \tau^{i-1}` is written with an
   extra leading factor `\tau` in the numerator (`\tau(\tau^n - \eta^n) / (\tau - \eta)`). At
   `n = 1` the sum equals `1`, whereas the printed right-hand side evaluates to `\tau`
   (`geom_sum_eta_tau_extra_factor_counterexample`). The sharp identity without the leading `\tau`
   factor is proved in `geom_sum_eta_tau`.
2. In Remark 4.2 (`paper-ima.tex`, lines 1891–1920, `arXiv:2605.27069v1`), when `a` vanishes on
   `leftAOrth a D`, the two-parameter iteration is stated to converge in two iterations for all
   `λ, ρ > 0`, while the proof implicitly specializes to `ρ = λ` when identifying `(e_X^1, r_X^1)`
   with the penalized error at `ε = λ⁻¹`. In general, `pX - p^n = (1 - ρ / λ)^n • pX` and
   `uX - u^n = (1 - ρ / λ)^{n-1} • (uX - u_{X, 1/λ})` (`iterPenalty_error_of_leftAOrth_apply_zero`),
   giving exact two-step convergence for `ρ = λ > 0`
   (`iterPenalty_exact_two_steps_of_leftAOrth_apply_zero`), geometric convergence for
   `0 < ρ < 2λ` (`iterPenalty_tendsto_of_leftAOrth_apply_zero`), and non-termination in two steps
   at `(λ, ρ) = (2, 1)` as well as divergence at `(λ, ρ) = (1, 3)`
   (`leftAOrth_zero_two_param_counterexample`).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2605_27069

/-! ### 1. Convergence Rate Functions -/

section Rates

/-- Step-mismatch factor `η_{λ, ρ} = |1 - ρ / λ|`. -/
def etaRate (lam rho : ℝ) : ℝ := |1 - rho / lam|

/-- Definitional unfolding of `etaRate`. -/
lemma etaRate_def (lam rho : ℝ) : etaRate lam rho = |1 - rho / lam| := by rfl

/-- Nonnegativity of `etaRate lam rho`. -/
lemma etaRate_nonneg (lam rho : ℝ) : 0 ≤ etaRate lam rho := abs_nonneg _

@[simp]
lemma etaRate_self {rho : ℝ} (hrho : rho ≠ 0) : etaRate rho rho = 0 := by
  rw [etaRate_def, div_self hrho, sub_self, abs_zero]

/-- Primal error contraction factor
`τ_{X, λ, ρ} = (ρ M_a / λ²) * min(C2, (1 / β) C3) + η_{λ, ρ}`. -/
def tauRate (M_a β lam rho C2 C3 : ℝ) : ℝ :=
  (rho * M_a / lam ^ 2) * min C2 ((1 / β) * C3) + etaRate lam rho

/-- Definitional unfolding of `tauRate`. -/
lemma tauRate_def (M_a β lam rho C2 C3 : ℝ) :
    tauRate M_a β lam rho C2 C3 =
      (rho * M_a / lam ^ 2) * min C2 ((1 / β) * C3) + etaRate lam rho := by
  rfl

/-- Nonnegativity of `tauRate` for nonnegative parameters and `0 < β`. -/
lemma tauRate_nonneg {M_a β lam rho C2 C3 : ℝ} (hMa : 0 ≤ M_a) (hβ : 0 < β) (hrho : 0 ≤ rho)
    (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) : 0 ≤ tauRate M_a β lam rho C2 C3 := by
  rw [tauRate_def]
  exact add_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg hrho hMa) (sq_nonneg lam))
      (le_min hC2 (mul_nonneg (one_div_nonneg.mpr hβ.le) hC3)))
    (etaRate_nonneg lam rho)

/-- Multiplier error contraction factor
`ξ_{X, λ, ρ} = (ρ / λ²) * min((M_a / β) c23(M_D, C2, C3), C4) + η_{λ, ρ}`. -/
def xiRate (M_a M_D β lam rho C2 C3 C4 : ℝ) : ℝ :=
  (rho / lam ^ 2) * min ((M_a / β) * c23 M_D C2 C3) C4 + etaRate lam rho

/-- Definitional unfolding of `xiRate`. -/
lemma xiRate_def (M_a M_D β lam rho C2 C3 C4 : ℝ) :
    xiRate M_a M_D β lam rho C2 C3 C4 =
      (rho / lam ^ 2) * min ((M_a / β) * c23 M_D C2 C3) C4 + etaRate lam rho := by
  rfl

private lemma c23_nonneg {M_D C2 C3 : ℝ} (hMD : 0 ≤ M_D) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) :
    0 ≤ c23 M_D C2 C3 := by
  rw [c23_def]; exact le_min (mul_nonneg hMD hC2) hC3

/-- Lower bound `etaRate lam rho ≤ xiRate ...` for nonnegative constants and `0 < β`. -/
lemma etaRate_le_xiRate {M_a M_D β lam rho C2 C3 C4 : ℝ} (hMa : 0 ≤ M_a) (hMD : 0 ≤ M_D)
    (hβ : 0 < β) (hrho : 0 ≤ rho) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) :
    etaRate lam rho ≤ xiRate M_a M_D β lam rho C2 C3 C4 := by
  rw [xiRate_def]
  have hc23 : 0 ≤ c23 M_D C2 C3 := c23_nonneg hMD hC2 hC3
  have hterm : 0 ≤ (rho / lam ^ 2) * min ((M_a / β) * c23 M_D C2 C3) C4 :=
    mul_nonneg (div_nonneg hrho (sq_nonneg lam))
      (le_min (mul_nonneg (div_nonneg hMa hβ.le) hc23) hC4)
  linarith

/-- Nonnegativity of `xiRate` for nonnegative constants and `0 < β`. -/
lemma xiRate_nonneg {M_a M_D β lam rho C2 C3 C4 : ℝ} (hMa : 0 ≤ M_a) (hMD : 0 ≤ M_D)
    (hβ : 0 < β) (hrho : 0 ≤ rho) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) :
    0 ≤ xiRate M_a M_D β lam rho C2 C3 C4 :=
  (etaRate_nonneg lam rho).trans (etaRate_le_xiRate hMa hMD hβ hrho hC2 hC3 hC4)

/-- Single-parameter geometric convergence rate `M_a / (M_a + ρ β²)` under `(A1)` and `(A3)`. -/
def convRateA1 (M_a β rho : ℝ) : ℝ := M_a / (M_a + rho * β ^ 2)

/-- Definitional unfolding of `convRateA1`. -/
lemma convRateA1_def (M_a β rho : ℝ) : convRateA1 M_a β rho = M_a / (M_a + rho * β ^ 2) := by rfl

/-- Strict positivity and contraction `0 < convRateA1 M_a β rho < 1` for `0 < M_a`, `0 < β`,
and `0 < rho`. -/
theorem convRateA1_lt_one {M_a β rho : ℝ} (hMa : 0 < M_a) (hβ : 0 < β) (hrho : 0 < rho) :
    0 < convRateA1 M_a β rho ∧ convRateA1 M_a β rho < 1 := by
  rw [convRateA1_def]
  have hden : 0 < M_a + rho * β ^ 2 := by positivity
  refine ⟨div_pos hMa hden, (div_lt_one hden).mpr ?_⟩
  have hrb : 0 < rho * β ^ 2 := by positivity
  linarith

/-- Single-parameter geometric convergence rate `M_a Υ / (M_a Υ + ρ β²)` under `(A2)`. -/
def convRateA2 (M_a αt β rho : ℝ) : ℝ :=
  M_a * upsilonA2 M_a αt / (M_a * upsilonA2 M_a αt + rho * β ^ 2)

/-- Definitional unfolding of `convRateA2`. -/
lemma convRateA2_def (M_a αt β rho : ℝ) :
    convRateA2 M_a αt β rho =
      M_a * upsilonA2 M_a αt / (M_a * upsilonA2 M_a αt + rho * β ^ 2) := by
  rfl

/-- Strict positivity and contraction `0 < convRateA2 M_a αt β rho < 1` for `0 < M_a`, `0 < αt`,
`0 < β`, and `0 < rho`. -/
theorem convRateA2_lt_one {M_a αt β rho : ℝ} (hMa : 0 < M_a) (hαt : 0 < αt) (hβ : 0 < β)
    (hrho : 0 < rho) :
    0 < convRateA2 M_a αt β rho ∧ convRateA2 M_a αt β rho < 1 := by
  rw [convRateA2_def]
  have hυ : 0 < upsilonA2 M_a αt := upsilonA2_pos hMa hαt
  have hnum : 0 < M_a * upsilonA2 M_a αt := mul_pos hMa hυ
  have hden : 0 < M_a * upsilonA2 M_a αt + rho * β ^ 2 := by positivity
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  have hrb : 0 < rho * β ^ 2 := by positivity
  linarith

end Rates

/-! ### 2. Two-Parameter Error Estimates -/

section TwoParamError

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

omit [CompleteSpace V] in
/-- Convex-combination decomposition of `primalErrorPropOp a D lam rho` in terms of
`primalErrorPropOp a D lam lam` and the identity when `lam ≠ 0`. -/
theorem primalErrorPropOp_eq_combo {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    (hlam : lam ≠ 0) (rho : ℝ) (v : V) :
    primalErrorPropOp a D lam rho v =
      (rho / lam) • primalErrorPropOp a D lam lam v + (1 - rho / lam) • v := by
  rw [primalErrorPropOp_apply, primalErrorPropOp_apply, smul_sub, smul_smul,
    div_mul_cancel₀ rho hlam, sub_eq_add_neg, sub_eq_add_neg, add_right_comm, ← add_smul]
  have h1 : rho / lam + (1 - rho / lam) = 1 := by ring
  rw [h1, one_smul]

omit [CompleteSpace V] in
/-- Convex-combination decomposition of `multiplierErrorPropOp a D lam rho` in terms of
`multiplierErrorPropOp a D lam lam` and the identity when `lam ≠ 0`. -/
theorem multiplierErrorPropOp_eq_combo {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    (hlam : lam ≠ 0) (rho : ℝ) (q : Q) :
    multiplierErrorPropOp a D lam rho q =
      (rho / lam) • multiplierErrorPropOp a D lam lam q + (1 - rho / lam) • q := by
  rw [multiplierErrorPropOp_apply, multiplierErrorPropOp_apply, smul_sub, smul_smul,
    div_mul_cancel₀ rho hlam, sub_eq_add_neg, sub_eq_add_neg, add_right_comm, ← add_smul]
  have h1 : rho / lam + (1 - rho / lam) = 1 := by ring
  rw [h1, one_smul]

private lemma sum_Icc_eta_tau_succ (η τ : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (n + 1), η ^ (n + 1 - i) * τ ^ (i - 1) =
      η * (∑ i ∈ Finset.Icc 1 n, η ^ (n - i) * τ ^ (i - 1)) + τ ^ n := by
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.sub_self, pow_zero, one_mul,
    Nat.add_sub_cancel, Finset.mul_sum]
  refine congrArg (· + τ ^ n) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hexp : n + 1 - i = (n - i) + 1 := by omega
  rw [hexp, pow_succ']; ring

private lemma iterPenalty2_error_abstract {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D β lam rho C2 C3 C4 : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam) (hrho : 0 < rho)
    (hinv : (augmentedForm a D lam).IsInvertible) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hinv_bd : ∀ q : Q, ‖(augmentedForm a D lam).inverse (DStar D q)‖ ≤
      (1 / lam) * c23 M_D C2 C3 * ‖q‖)
    (hu_same : ∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam lam zt‖ ≤
      (M_a / lam) * min C2 ((1 / β) * C3) * ‖zt‖)
    (hp_same : ∀ q : Q, ‖multiplierErrorPropOp a D lam lam q‖ ≤
      (1 / lam) * min ((M_a / β) * c23 M_D C2 C3) C4 * ‖q‖)
    (hsol : IsSaddleSolution a D F G uX pX) :
    (∀ zt ∈ leftAOrth a D,
        ‖primalErrorPropOp a D lam rho zt‖ ≤ tauRate M_a β lam rho C2 C3 * ‖zt‖) ∧
      (∀ q : Q,
        ‖multiplierErrorPropOp a D lam rho q‖ ≤ xiRate M_a M_D β lam rho C2 C3 C4 * ‖q‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          tauRate M_a β lam rho C2 C3 ^ (n - 1) *
            ‖uX - decoupledPenalizedPrimal a D lam F G‖) ∧
      (∀ n : ℕ,
        ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
          (rho * M_a / (lam * β)) *
              (∑ i ∈ Finset.Icc 1 n,
                etaRate lam rho ^ (n - i) * tauRate M_a β lam rho C2 C3 ^ (i - 1)) *
              ‖uX - decoupledPenalizedPrimal a D lam F G‖ +
            etaRate lam rho ^ n * ‖pX‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          (1 / lam) * c23 M_D C2 C3 * xiRate M_a M_D β lam rho C2 C3 C4 ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ,
        ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
          xiRate M_a M_D β lam rho C2 C3 C4 ^ n * ‖pX‖) := by
  let τ := tauRate M_a β lam rho C2 C3
  let ξ := xiRate M_a M_D β lam rho C2 C3 C4
  have hMD_nn : 0 ≤ M_D := (norm_nonneg D).trans hMD
  have hβ_pos : 0 < β := hβ.pos
  have hτ_nn : 0 ≤ τ := tauRate_nonneg hMa_pos.le hβ_pos hrho.le hC2 hC3
  have hξ_nn : 0 ≤ ξ := xiRate_nonneg hMa_pos.le hMD_nn hβ_pos hrho.le hC2 hC3 hC4
  have hc23_nn : 0 ≤ c23 M_D C2 C3 := c23_nonneg hMD_nn hC2 hC3
  have hu_step (zt : V) (hzt : zt ∈ leftAOrth a D) :
      ‖primalErrorPropOp a D lam rho zt‖ ≤ τ * ‖zt‖ := by
    rw [primalErrorPropOp_eq_combo hlam.ne' rho zt]
    calc ‖(rho / lam) • primalErrorPropOp a D lam lam zt + (1 - rho / lam) • zt‖
        ≤ ‖(rho / lam) • primalErrorPropOp a D lam lam zt‖ + ‖(1 - rho / lam) • zt‖ :=
          norm_add_le _ _
      _ = (rho / lam) * ‖primalErrorPropOp a D lam lam zt‖ + etaRate lam rho * ‖zt‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (div_pos hrho hlam), etaRate_def]
      _ ≤ (rho / lam) * ((M_a / lam) * min C2 ((1 / β) * C3) * ‖zt‖) +
            etaRate lam rho * ‖zt‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hu_same zt hzt) (div_nonneg hrho.le hlam.le))
            _
      _ = τ * ‖zt‖ := by dsimp only [τ]; rw [tauRate_def]; ring
  have hp_step (q : Q) : ‖multiplierErrorPropOp a D lam rho q‖ ≤ ξ * ‖q‖ := by
    rw [multiplierErrorPropOp_eq_combo hlam.ne' rho q]
    calc ‖(rho / lam) • multiplierErrorPropOp a D lam lam q + (1 - rho / lam) • q‖
        ≤ ‖(rho / lam) • multiplierErrorPropOp a D lam lam q‖ + ‖(1 - rho / lam) • q‖ :=
          norm_add_le _ _
      _ = (rho / lam) * ‖multiplierErrorPropOp a D lam lam q‖ + etaRate lam rho * ‖q‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (div_pos hrho hlam), etaRate_def]
      _ ≤ (rho / lam) * ((1 / lam) * min ((M_a / β) * c23 M_D C2 C3) C4 * ‖q‖) +
            etaRate lam rho * ‖q‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hp_same q) (div_nonneg hrho.le hlam.le)) _
      _ = ξ * ‖q‖ := by dsimp only [ξ]; rw [xiRate_def]; ring
  have hu_pow : ∀ (k : ℕ) {zt : V}, zt ∈ leftAOrth a D →
      ‖((primalErrorPropOp a D lam rho) ^ k) zt‖ ≤ τ ^ k * ‖zt‖ := by
    intro k
    induction k with
    | zero => intro zt _; simp
    | succ k ih =>
      intro zt hzt
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      calc ‖primalErrorPropOp a D lam rho (((primalErrorPropOp a D lam rho) ^ k) zt)‖
          ≤ τ * ‖((primalErrorPropOp a D lam rho) ^ k) zt‖ :=
            hu_step _ (primalErrorPropOp_pow_mem_leftAOrth hinv rho k hzt)
        _ ≤ τ * (τ ^ k * ‖zt‖) := mul_le_mul_of_nonneg_left (ih hzt) hτ_nn
        _ = τ * τ ^ k * ‖zt‖ := by ring
  have hp_pow : ∀ (k : ℕ) (q : Q),
      ‖((multiplierErrorPropOp a D lam rho) ^ k) q‖ ≤ ξ ^ k * ‖q‖ := by
    intro k q
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      calc ‖multiplierErrorPropOp a D lam rho (((multiplierErrorPropOp a D lam rho) ^ k) q)‖
          ≤ ξ * ‖((multiplierErrorPropOp a D lam rho) ^ k) q‖ := hp_step _
        _ ≤ ξ * (ξ ^ k * ‖q‖) := mul_le_mul_of_nonneg_left ih hξ_nn
        _ = ξ * ξ ^ k * ‖q‖ := by ring
  obtain ⟨he_mem, he_prop, hr_prop⟩ := iterPenalty_error_prop hinv hsol rho
  have he1_mem : uX - decoupledPenalizedPrimal a D lam F G ∈ leftAOrth a D := by
    rw [← iterPenaltyU_one_eq_decoupledPenalizedPrimal a D lam rho F G]
    exact he_mem le_rfl
  have hu_e1 : ∀ {n : ℕ}, 1 ≤ n →
      ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
        τ ^ (n - 1) * ‖uX - decoupledPenalizedPrimal a D lam F G‖ := by
    intro n hn
    rw [he_prop hn]
    exact hu_pow (n - 1) he1_mem
  have hp_px : ∀ n : ℕ, ‖pX - iterPenaltyP a D lam rho F G n‖ ≤ ξ ^ n * ‖pX‖ := by
    intro n; rw [hr_prop n]; exact hp_pow n pX
  have hu_px : ∀ {n : ℕ}, 1 ≤ n →
      ‖uX - iterPenaltyU a D lam rho F G n‖ ≤ (1 / lam) * c23 M_D C2 C3 * ξ ^ (n - 1) * ‖pX‖ := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, sub_iterPenaltyU_succ_eq_neg_inverse_DStar hinv hsol rho k, norm_neg]
    calc ‖(augmentedForm a D lam).inverse (DStar D (pX - iterPenaltyP a D lam rho F G k))‖
        ≤ (1 / lam) * c23 M_D C2 C3 * ‖pX - iterPenaltyP a D lam rho F G k‖ := hinv_bd _
      _ ≤ (1 / lam) * c23 M_D C2 C3 * (ξ ^ k * ‖pX‖) :=
          mul_le_mul_of_nonneg_left (hp_px k) (mul_nonneg (one_div_nonneg.mpr hlam.le) hc23_nn)
      _ = (1 / lam) * c23 M_D C2 C3 * ξ ^ k * ‖pX‖ := by ring
  have hp_e1 : ∀ n : ℕ,
      ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
        (rho * M_a / (lam * β)) *
            (∑ i ∈ Finset.Icc 1 n, etaRate lam rho ^ (n - i) * τ ^ (i - 1)) *
            ‖uX - decoupledPenalizedPrimal a D lam F G‖ +
          etaRate lam rho ^ n * ‖pX‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hrec := norm_sub_iterPenaltyP_succ_le hlam hrho hMa hβ hinv hsol n
      rw [← etaRate_def] at hrec
      have he_succ : ‖uX - iterPenaltyU a D lam rho F G (n + 1)‖ ≤
          τ ^ n * ‖uX - decoupledPenalizedPrimal a D lam F G‖ := by
        simpa using hu_e1 (Nat.le_add_left 1 n)
      have hK_nn : 0 ≤ rho * M_a / (lam * β) := by positivity
      have hη_nn : 0 ≤ etaRate lam rho := etaRate_nonneg lam rho
      rw [sum_Icc_eta_tau_succ, pow_succ']
      calc ‖pX - iterPenaltyP a D lam rho F G (n + 1)‖
          ≤ (rho * M_a / (lam * β)) * (τ ^ n * ‖uX - decoupledPenalizedPrimal a D lam F G‖) +
              etaRate lam rho *
                ((rho * M_a / (lam * β)) *
                    (∑ i ∈ Finset.Icc 1 n, etaRate lam rho ^ (n - i) * τ ^ (i - 1)) *
                    ‖uX - decoupledPenalizedPrimal a D lam F G‖ +
                  etaRate lam rho ^ n * ‖pX‖) :=
            hrec.trans (add_le_add (mul_le_mul_of_nonneg_left he_succ hK_nn)
              (mul_le_mul_of_nonneg_left ih hη_nn))
        _ = (rho * M_a / (lam * β)) *
              (etaRate lam rho * (∑ i ∈ Finset.Icc 1 n, etaRate lam rho ^ (n - i) * τ ^ (i - 1)) +
                τ ^ n) *
              ‖uX - decoupledPenalizedPrimal a D lam F G‖ +
            etaRate lam rho * etaRate lam rho ^ n * ‖pX‖ := by ring
  exact ⟨hu_step, hp_step, hu_e1, hp_e1, hu_px, hp_px⟩

/-- Two-parameter iterated penalty error estimates in the general well-posed case
(`1 / eps0Gen M_a α β < lam`, `0 < rho`). -/
theorem iterPenalty2_error_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D α β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hwp : IsSaddleWellPosed a D α β) (hlam : 1 / eps0Gen M_a α β < lam) (hrho : 0 < rho)
    (hsol : IsSaddleSolution a D F G uX pX) :
    (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam rho zt‖ ≤
        tauRate M_a β lam rho (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹) * ‖zt‖) ∧
      (∀ q : Q, ‖multiplierErrorPropOp a D lam rho q‖ ≤
        xiRate M_a M_D β lam rho (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹)
          (c4Gen M_a α β lam⁻¹) * ‖q‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          tauRate M_a β lam rho (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹) ^ (n - 1) *
            ‖uX - decoupledPenalizedPrimal a D lam F G‖) ∧
      (∀ n : ℕ,
        ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
          (rho * M_a / (lam * β)) *
              (∑ i ∈ Finset.Icc 1 n, etaRate lam rho ^ (n - i) *
                tauRate M_a β lam rho (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹) ^ (i - 1)) *
              ‖uX - decoupledPenalizedPrimal a D lam F G‖ +
            etaRate lam rho ^ n * ‖pX‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          (1 / lam) * c23 M_D (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹) *
            xiRate M_a M_D β lam rho (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹)
              (c4Gen M_a α β lam⁻¹) ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
        xiRate M_a M_D β lam rho (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹)
          (c4Gen M_a α β lam⁻¹) ^ n * ‖pX‖) := by
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  have hlam_pos : 0 < lam := (one_div_pos.mpr hε0).trans hlam
  have hinv_lt : lam⁻¹ < eps0Gen M_a α β := by
    rw [div_lt_iff₀ hε0] at hlam; rw [inv_eq_one_div, div_lt_iff₀ hlam_pos]; linarith
  obtain ⟨-, hu_same, hp_same⟩ := error_prop_continuity_gen hMa_pos hMa hMD hwp hlam
  exact iterPenalty2_error_abstract hMa_pos hMa hMD hwp.DStar_infSup hlam_pos hrho
    (isInvertible_augmentedForm_gen hMa_pos hMa hwp hlam)
    (c2Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
    (c3Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
    (c4Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
    (norm_inverse_DStar_le_gen hMa_pos hMa hMD hwp hlam) hu_same hp_same hsol

/-- Two-parameter iterated penalty error estimates under assumption `(A1)`
(`0 < lam`, `0 < rho`). -/
theorem iterPenalty2_error_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (hrho : 0 < rho) (hsol : IsSaddleSolution a D F G uX pX) :
    (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam rho zt‖ ≤
        tauRate M_a β lam rho (c2A1 M_a αt β) (c3A1 M_a αt β) * ‖zt‖) ∧
      (∀ q : Q, ‖multiplierErrorPropOp a D lam rho q‖ ≤
        xiRate M_a M_D β lam rho (c2A1 M_a αt β) (c3A1 M_a αt β) (c4A1 M_a β lam⁻¹) * ‖q‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          tauRate M_a β lam rho (c2A1 M_a αt β) (c3A1 M_a αt β) ^ (n - 1) *
            ‖uX - decoupledPenalizedPrimal a D lam F G‖) ∧
      (∀ n : ℕ,
        ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
          (rho * M_a / (lam * β)) *
              (∑ i ∈ Finset.Icc 1 n, etaRate lam rho ^ (n - i) *
                tauRate M_a β lam rho (c2A1 M_a αt β) (c3A1 M_a αt β) ^ (i - 1)) *
              ‖uX - decoupledPenalizedPrimal a D lam F G‖ +
            etaRate lam rho ^ n * ‖pX‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          (1 / lam) * c23 M_D (c2A1 M_a αt β) (c3A1 M_a αt β) *
            xiRate M_a M_D β lam rho (c2A1 M_a αt β) (c3A1 M_a αt β)
              (c4A1 M_a β lam⁻¹) ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
        xiRate M_a M_D β lam rho (c2A1 M_a αt β) (c3A1 M_a αt β)
          (c4A1 M_a β lam⁻¹) ^ n * ‖pX‖) := by
  obtain ⟨-, hu_same, hp_same⟩ := error_prop_continuity_A1 hMa_pos hMa hMD hA1 hβ hlam
  exact iterPenalty2_error_abstract hMa_pos hMa hMD hβ hlam hrho
    (isInvertible_augmentedForm_A1 hMa_pos hMa hA1 hβ hlam)
    (c2A1_pos M_a αt hβ.pos).le (c3A1_pos M_a αt hβ.pos).le
    (c4A1_pos hMa_pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (norm_inverse_DStar_le_A1 hMa_pos hMa hMD hA1 hβ hlam) hu_same hp_same hsol

/-- Two-parameter iterated penalty error estimates under assumption `(A2)`
(`0 < lam`, `0 < rho`). -/
theorem iterPenalty2_error_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (hrho : 0 < rho) (hsol : IsSaddleSolution a D F G uX pX) :
    (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam rho zt‖ ≤
        tauRate M_a β lam rho (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹) * ‖zt‖) ∧
      (∀ q : Q, ‖multiplierErrorPropOp a D lam rho q‖ ≤
        xiRate M_a M_D β lam rho (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹)
          (c4A2 M_a αt β lam⁻¹) * ‖q‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          tauRate M_a β lam rho (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹) ^ (n - 1) *
            ‖uX - decoupledPenalizedPrimal a D lam F G‖) ∧
      (∀ n : ℕ,
        ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
          (rho * M_a / (lam * β)) *
              (∑ i ∈ Finset.Icc 1 n, etaRate lam rho ^ (n - i) *
                tauRate M_a β lam rho (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹) ^ (i - 1)) *
              ‖uX - decoupledPenalizedPrimal a D lam F G‖ +
            etaRate lam rho ^ n * ‖pX‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          (1 / lam) * c23 M_D (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹) *
            xiRate M_a M_D β lam rho (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹)
              (c4A2 M_a αt β lam⁻¹) ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
        xiRate M_a M_D β lam rho (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹)
          (c4A2 M_a αt β lam⁻¹) ^ n * ‖pX‖) := by
  obtain ⟨-, hu_same, hp_same⟩ := error_prop_continuity_A2 hMa_pos hMa hMD_pos hMD hA2 hβ hlam
  exact iterPenalty2_error_abstract hMa_pos hMa hMD hβ hlam hrho
    (isInvertible_augmentedForm_A2 hMa_pos hMa hA2 hβ hlam)
    (c2A2_pos hMa_pos hA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (c3A2_pos hMa_pos hA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hlam.le)).le
    (c4A2_pos hMa_pos hA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (norm_inverse_DStar_le_A2 hMa_pos hMa hMD_pos hMD hA2 hβ hlam) hu_same hp_same hsol

/-- Two-parameter iterated penalty error estimates under assumption `(A3)`
(`0 < lam`, `0 < rho`). -/
theorem iterPenalty2_error_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (hrho : 0 < rho) (hsol : IsSaddleSolution a D F G uX pX) :
    (∀ zt ∈ leftAOrth a D, ‖primalErrorPropOp a D lam rho zt‖ ≤
        tauRate M_a β lam rho (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹) * ‖zt‖) ∧
      (∀ q : Q, ‖multiplierErrorPropOp a D lam rho q‖ ≤
        xiRate M_a M_D β lam rho (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹)
          (c4A1 M_a β lam⁻¹) * ‖q‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          tauRate M_a β lam rho (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹) ^ (n - 1) *
            ‖uX - decoupledPenalizedPrimal a D lam F G‖) ∧
      (∀ n : ℕ,
        ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
          (rho * M_a / (lam * β)) *
              (∑ i ∈ Finset.Icc 1 n, etaRate lam rho ^ (n - i) *
                tauRate M_a β lam rho (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹) ^ (i - 1)) *
              ‖uX - decoupledPenalizedPrimal a D lam F G‖ +
            etaRate lam rho ^ n * ‖pX‖) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D lam rho F G n‖ ≤
          (1 / lam) * c23 M_D (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹) *
            xiRate M_a M_D β lam rho (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹)
              (c4A1 M_a β lam⁻¹) ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - iterPenaltyP a D lam rho F G n‖ ≤
        xiRate M_a M_D β lam rho (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹)
          (c4A1 M_a β lam⁻¹) ^ n * ‖pX‖) := by
  obtain ⟨-, hu_same, hp_same⟩ := error_prop_continuity_A3 hMa_pos hMa hMD_pos hMD hA3 hβ hlam
  exact iterPenalty2_error_abstract hMa_pos hMa hMD hβ hlam hrho
    (isInvertible_augmentedForm_A3 hMa_pos hMa hA3 hβ hlam)
    (c2A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (c3A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hlam.le)).le
    (c4A1_pos hMa_pos hβ.pos (inv_nonneg.mpr hlam.le)).le
    (norm_inverse_DStar_le_A3 hMa_pos hMa hMD_pos hMD hA3 hβ hlam) hu_same hp_same hsol

end TwoParamError

/-! ### 3. Geometric Sum Identity, Counterexample, and Qualitative Convergence -/

section GeomSumAndTendsto

/-- Sharp algebraic identity
`∑ i ∈ Finset.Icc 1 n, η ^ (n - i) * τ ^ (i - 1) = (τ ^ n - η ^ n) / (τ - η)`
for `τ ≠ η` (without the spurious leading `τ` factor). -/
theorem geom_sum_eta_tau {η τ : ℝ} (hne : τ ≠ η) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, η ^ (n - i) * τ ^ (i - 1) = (τ ^ n - η ^ n) / (τ - η) := by
  have hsub : τ - η ≠ 0 := sub_ne_zero.mpr hne
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_eta_tau_succ, ih]
    field_simp [hsub]
    ring

/-- Well-posed two-parameter saddle-point counterexample on `V = EuclideanSpace ℝ (Fin 2)` and
`Q = ℝ` with nontrivial `kerD D` and distinct penalty parameters `(lam, rho) = (10, 9)`
(`1 / eps0Gen 1 1 1 < 10`, `0 < η < 1`, `0 < τ < 1`, `τ ≠ η`), showing that the leading-`τ`
formula `τ * (τ ^ n - η ^ n) / (τ - η)` disagrees with
`∑ i ∈ Finset.Icc 1 n, η ^ (n - i) * τ ^ (i - 1)` at `n = 1` (`1 ≠ 2 / 5`). -/
theorem geom_sum_eta_tau_extra_factor_counterexample :
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin 2))).toContinuousLinearEquiv.toContinuousLinearMap
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let η : ℝ := etaRate 10 9
    let τ : ℝ := tauRate 1 1 10 9 (c2Gen 1 1 1 10⁻¹) (c3Gen 1 1 1 10⁻¹)
    SatisfiesA3 a 1 ∧ IsSaddleWellPosed a D 1 1 ∧ (∃ z ∈ kerD D, z ≠ 0) ∧
      ‖a‖ ≤ 1 ∧ ‖D‖ ≤ 1 ∧ 1 / eps0Gen 1 1 1 < 10 ∧ (10 : ℝ) ≠ 9 ∧
      0 < η ∧ η < 1 ∧ 0 < τ ∧ τ < 1 ∧ τ ≠ η ∧
      ∑ i ∈ Finset.Icc 1 1, η ^ (1 - i) * τ ^ (i - 1) = (τ ^ 1 - η ^ 1) / (τ - η) ∧
      ∑ i ∈ Finset.Icc 1 1, η ^ (1 - i) * τ ^ (i - 1) ≠ τ * (τ ^ 1 - η ^ 1) / (τ - η) := by
  intro a D η τ
  have ha_apply (x y : EuclideanSpace ℝ (Fin 2)) : a x y = ⟪x, y⟫_ℝ := by simp [a]
  have hA3 : SatisfiesA3 a 1 := by
    rw [satisfiesA3_def, isSymmForm_def, satisfiesA2_def]
    exact ⟨fun x y ↦ by rw [ha_apply, ha_apply, real_inner_comm], zero_lt_one,
      fun x ↦ by rw [one_mul, ha_apply, real_inner_self_eq_norm_sq]⟩
  have hβ : (DStar D).SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun q ↦ ?_⟩
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    calc 1 * ‖q‖ = ‖DStar D q e₁‖ := by simp [DStar_apply, D, e₁]
      _ ≤ ‖DStar D q‖ := ((DStar D q).le_opNorm e₁).trans_eq (by simp [e₁])
  have hwp : IsSaddleWellPosed a D 1 1 := (hA3.satisfiesA1 (D := D)).isSaddleWellPosed hβ
  have hker : ∃ z ∈ kerD D, z ≠ 0 := by
    refine ⟨EuclideanSpace.single 0 1, mem_kerD_iff.mpr (by simp [D]), ?_⟩
    intro h0
    have h1 : (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1) 0 = 0 := by rw [h0]; simp
    simp at h1
  have ha_norm : ‖a‖ ≤ 1 := a.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]
    refine (a x).opNorm_le_bound (norm_nonneg x) fun y ↦ ?_
    rw [Real.norm_eq_abs, ha_apply]
    exact abs_real_inner_le_norm x y
  have hD_norm : ‖D‖ ≤ 1 := D.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (D v)), ← Real.sqrt_sq (norm_nonneg v)]
    refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖v 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2; linarith [sq_nonneg ‖v 0‖]
  have hε0 : eps0Gen 1 1 1 = 1 / 4 := by rw [eps0Gen_def, upsilonGen_def]; norm_num
  have hη : η = 1 / 10 := by dsimp only [η]; rw [etaRate_def]; norm_num
  have hτ : τ = 2 / 5 := by
    dsimp only [τ]
    rw [tauRate_def, etaRate_def, c2Gen_def, c3Gen_def, hε0, upsilonGen_def]
    norm_num
  have hne : τ ≠ η := by rw [hτ, hη]; norm_num
  refine ⟨hA3, hwp, hker, ha_norm, hD_norm, by rw [hε0]; norm_num, by norm_num,
    by rw [hη]; norm_num, by rw [hη]; norm_num, by rw [hτ]; norm_num, by rw [hτ]; norm_num,
    hne, geom_sum_eta_tau hne 1, ?_⟩
  rw [Finset.Icc_self, Finset.sum_singleton, hη, hτ]
  norm_num

section Tendsto

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

omit [InnerProductSpace ℝ V] [CompleteSpace V] [InnerProductSpace ℝ Q] [CompleteSpace Q] in
private lemma tendsto_of_two_param_bounds {u : ℕ → V} {p : ℕ → Q} {uX : V} {pX : Q}
    {η τ ξ C_e K C_u : ℝ} (hη_nn : 0 ≤ η) (hτ_nn : 0 ≤ τ) (hξ_nn : 0 ≤ ξ)
    (hC_e : 0 ≤ C_e) (hK : 0 ≤ K)
    (hη_lt : η < 1) (hconv : τ < 1 ∨ ξ < 1)
    (hu_τ : ∀ {n : ℕ}, 1 ≤ n → ‖uX - u n‖ ≤ τ ^ (n - 1) * C_e)
    (hp_τ : ∀ n : ℕ, ‖pX - p n‖ ≤ K * (∑ i ∈ Finset.Icc 1 n, η ^ (n - i) * τ ^ (i - 1)) * C_e +
      η ^ n * ‖pX‖)
    (hu_ξ : ∀ {n : ℕ}, 1 ≤ n → ‖uX - u n‖ ≤ C_u * ξ ^ (n - 1) * ‖pX‖)
    (hp_ξ : ∀ n : ℕ, ‖pX - p n‖ ≤ ξ ^ n * ‖pX‖) :
    Filter.Tendsto (fun n ↦ (u n, p n)) Filter.atTop (nhds (uX, pX)) := by
  rw [nhds_prod_eq, Filter.tendsto_prod_iff']
  rcases hconv with hτ_lt | hξ_lt
  · let r : ℝ := max η τ
    have hr_nn : 0 ≤ r := le_max_of_le_left hη_nn
    have hr_lt : r < 1 := max_lt hη_lt hτ_lt
    let q : ℝ := (r + 1) / 2
    have hq_nn : 0 ≤ q := by positivity
    have hr_lt_q : r < q := by dsimp only [q]; linarith
    have hq_lt : q < 1 := by dsimp only [q]; linarith
    have hsum_le (n : ℕ) :
        ∑ i ∈ Finset.Icc 1 n, η ^ (n - i) * τ ^ (i - 1) ≤ q ^ n / (q - r) := by
      calc ∑ i ∈ Finset.Icc 1 n, η ^ (n - i) * τ ^ (i - 1)
          ≤ ∑ i ∈ Finset.Icc 1 n, q ^ (n - i) * r ^ (i - 1) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul
              (pow_le_pow_left₀ hη_nn ((le_max_left η τ).trans hr_lt_q.le) _)
              (pow_le_pow_left₀ hτ_nn (le_max_right η τ) _)
              (pow_nonneg hτ_nn _) (pow_nonneg hq_nn _)
        _ = (r ^ n - q ^ n) / (r - q) := geom_sum_eta_tau hr_lt_q.ne n
        _ = (q ^ n - r ^ n) / (q - r) := by rw [← neg_sub q r, div_neg, ← neg_div, neg_sub]
        _ ≤ q ^ n / (q - r) :=
            div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr_nn n))
              (sub_pos.mpr hr_lt_q).le
    have hτ_pow := tendsto_pow_atTop_nhds_zero_of_lt_one hτ_nn hτ_lt
    have hη_pow := tendsto_pow_atTop_nhds_zero_of_lt_one hη_nn hη_lt
    have hq_pow := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    · refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ τ ^ (n - 1) * C_e) 1).mp
          (by simpa using hτ_pow.mul_const C_e))
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [norm_sub_rev]; exact hu_τ hn
    · have hlim : Filter.Tendsto
          (fun n : ℕ ↦ K * (q ^ n / (q - r)) * C_e + η ^ n * ‖pX‖) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ K * (q ^ n / (q - r)) * C_e)
            Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using
            ((hq_pow.mul_const (q - r)⁻¹).const_mul K).mul_const C_e
        have h2 : Filter.Tendsto (fun n : ℕ ↦ η ^ n * ‖pX‖) Filter.atTop (nhds 0) := by
          simpa using hη_pow.mul_const ‖pX‖
        simpa using h1.add h2
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
      rw [norm_sub_rev]
      exact (hp_τ n).trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum_le n) hK) hC_e) _)
  · have hξ_pow := tendsto_pow_atTop_nhds_zero_of_lt_one hξ_nn hξ_lt
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    · refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ C_u * ξ ^ (n - 1) * ‖pX‖) 1).mp
          (by simpa using (hξ_pow.const_mul C_u).mul_const ‖pX‖))
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [norm_sub_rev]; exact hu_ξ hn
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hξ_pow.mul_const ‖pX‖)
      rw [norm_sub_rev]; exact hp_ξ n

/-- Convergence `(u^n, p^n) → (uX, pX)` of the two-parameter iterated penalty method in the general
well-posed case when `etaRate lam rho < 1` and either `tauRate < 1` or `xiRate < 1`. -/
theorem iterPenalty2_tendsto_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D α β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hwp : IsSaddleWellPosed a D α β) (hlam : 1 / eps0Gen M_a α β < lam) (hrho : 0 < rho)
    (hη : etaRate lam rho < 1)
    (hconv : tauRate M_a β lam rho (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹) < 1 ∨
      xiRate M_a M_D β lam rho (c2Gen M_a α β lam⁻¹) (c3Gen M_a α β lam⁻¹)
        (c4Gen M_a α β lam⁻¹) < 1)
    (hsol : IsSaddleSolution a D F G uX pX) :
    Filter.Tendsto (fun n ↦ (iterPenaltyU a D lam rho F G n, iterPenaltyP a D lam rho F G n))
      Filter.atTop (nhds (uX, pX)) := by
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  have hlam_pos : 0 < lam := (one_div_pos.mpr hε0).trans hlam
  have hinv_lt : lam⁻¹ < eps0Gen M_a α β := by
    rw [div_lt_iff₀ hε0] at hlam; rw [inv_eq_one_div, div_lt_iff₀ hlam_pos]; linarith
  have hMD_nn : 0 ≤ M_D := (norm_nonneg D).trans hMD
  have hC2 := (c2Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
  have hC3 := (c3Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
  have hC4 := (c4Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
  obtain ⟨-, -, hu_τ, hp_τ, hu_ξ, hp_ξ⟩ :=
    iterPenalty2_error_gen hMa_pos hMa hMD hwp hlam hrho hsol
  exact tendsto_of_two_param_bounds (etaRate_nonneg lam rho)
    (tauRate_nonneg hMa_pos.le hwp.beta_pos hrho.le hC2 hC3)
    (xiRate_nonneg hMa_pos.le hMD_nn hwp.beta_pos hrho.le hC2 hC3 hC4)
    (norm_nonneg _) (by have := hwp.beta_pos; positivity)
    hη hconv hu_τ hp_τ hu_ξ hp_ξ

/-- Convergence `(u^n, p^n) → (uX, pX)` of the two-parameter iterated penalty method under `(A1)`
when `etaRate lam rho < 1` and either `tauRate < 1` or `xiRate < 1`. -/
theorem iterPenalty2_tendsto_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (hrho : 0 < rho) (hη : etaRate lam rho < 1)
    (hconv : tauRate M_a β lam rho (c2A1 M_a αt β) (c3A1 M_a αt β) < 1 ∨
      xiRate M_a M_D β lam rho (c2A1 M_a αt β) (c3A1 M_a αt β) (c4A1 M_a β lam⁻¹) < 1)
    (hsol : IsSaddleSolution a D F G uX pX) :
    Filter.Tendsto (fun n ↦ (iterPenaltyU a D lam rho F G n, iterPenaltyP a D lam rho F G n))
      Filter.atTop (nhds (uX, pX)) := by
  have hMD_nn : 0 ≤ M_D := (norm_nonneg D).trans hMD
  have hC2 := (c2A1_pos M_a αt hβ.pos).le
  have hC3 := (c3A1_pos M_a αt hβ.pos).le
  have hC4 := (c4A1_pos hMa_pos hβ.pos (inv_nonneg.mpr hlam.le)).le
  obtain ⟨-, -, hu_τ, hp_τ, hu_ξ, hp_ξ⟩ :=
    iterPenalty2_error_A1 hMa_pos hMa hMD hA1 hβ hlam hrho hsol
  exact tendsto_of_two_param_bounds (etaRate_nonneg lam rho)
    (tauRate_nonneg hMa_pos.le hβ.pos hrho.le hC2 hC3)
    (xiRate_nonneg hMa_pos.le hMD_nn hβ.pos hrho.le hC2 hC3 hC4)
    (norm_nonneg _) (by have := hβ.pos; positivity)
    hη hconv hu_τ hp_τ hu_ξ hp_ξ

/-- Convergence `(u^n, p^n) → (uX, pX)` of the two-parameter iterated penalty method under `(A2)`
when `etaRate lam rho < 1` and either `tauRate < 1` or `xiRate < 1`. -/
theorem iterPenalty2_tendsto_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (hrho : 0 < rho) (hη : etaRate lam rho < 1)
    (hconv : tauRate M_a β lam rho (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹) < 1 ∨
      xiRate M_a M_D β lam rho (c2A2 M_a αt β lam⁻¹) (c3A2 M_a αt β M_D lam⁻¹)
        (c4A2 M_a αt β lam⁻¹) < 1)
    (hsol : IsSaddleSolution a D F G uX pX) :
    Filter.Tendsto (fun n ↦ (iterPenaltyU a D lam rho F G n, iterPenaltyP a D lam rho F G n))
      Filter.atTop (nhds (uX, pX)) := by
  have hC2 := (c2A2_pos hMa_pos hA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
  have hC3 := (c3A2_pos hMa_pos hA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hlam.le)).le
  have hC4 := (c4A2_pos hMa_pos hA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
  obtain ⟨-, -, hu_τ, hp_τ, hu_ξ, hp_ξ⟩ :=
    iterPenalty2_error_A2 hMa_pos hMa hMD_pos hMD hA2 hβ hlam hrho hsol
  exact tendsto_of_two_param_bounds (etaRate_nonneg lam rho)
    (tauRate_nonneg hMa_pos.le hβ.pos hrho.le hC2 hC3)
    (xiRate_nonneg hMa_pos.le hMD_pos.le hβ.pos hrho.le hC2 hC3 hC4)
    (norm_nonneg _) (by have := hβ.pos; positivity)
    hη hconv hu_τ hp_τ hu_ξ hp_ξ

/-- Convergence `(u^n, p^n) → (uX, pX)` of the two-parameter iterated penalty method under `(A3)`
when `etaRate lam rho < 1` and either `tauRate < 1` or `xiRate < 1`. -/
theorem iterPenalty2_tendsto_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (hrho : 0 < rho) (hη : etaRate lam rho < 1)
    (hconv : tauRate M_a β lam rho (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹) < 1 ∨
      xiRate M_a M_D β lam rho (c2A3 M_a αt β lam⁻¹) (c3A3 M_a αt β M_D lam⁻¹)
        (c4A1 M_a β lam⁻¹) < 1)
    (hsol : IsSaddleSolution a D F G uX pX) :
    Filter.Tendsto (fun n ↦ (iterPenaltyU a D lam rho F G n, iterPenaltyP a D lam rho F G n))
      Filter.atTop (nhds (uX, pX)) := by
  have hC2 := (c2A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos (inv_nonneg.mpr hlam.le)).le
  have hC3 := (c3A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hlam.le)).le
  have hC4 := (c4A1_pos hMa_pos hβ.pos (inv_nonneg.mpr hlam.le)).le
  obtain ⟨-, -, hu_τ, hp_τ, hu_ξ, hp_ξ⟩ :=
    iterPenalty2_error_A3 hMa_pos hMa hMD_pos hMD hA3 hβ hlam hrho hsol
  exact tendsto_of_two_param_bounds (etaRate_nonneg lam rho)
    (tauRate_nonneg hMa_pos.le hβ.pos hrho.le hC2 hC3)
    (xiRate_nonneg hMa_pos.le hMD_pos.le hβ.pos hrho.le hC2 hC3 hC4)
    (norm_nonneg _) (by have := hβ.pos; positivity)
    hη hconv hu_τ hp_τ hu_ξ hp_ξ

end Tendsto

end GeomSumAndTendsto

/-! ### 4. Single-Parameter (`λ = ρ`) Geometric Convergence -/

section SingleParamConvergence

/-- Identity `c4Gen M_a α β rho⁻¹ / rho = convRateGen M_a α β rho` for positive parameters and
`1 / eps0Gen M_a α β < rho`. -/
theorem c4Gen_div_eq_convRateGen {M_a α β rho : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β)
    (hrho : 1 / eps0Gen M_a α β < rho) :
    c4Gen M_a α β rho⁻¹ / rho = convRateGen M_a α β rho := by
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa hα hβ
  have hυ : 0 < upsilonGen M_a α := upsilonGen_pos hMa.le hα
  have hrho_pos : 0 < rho := (one_div_pos.mpr hε0).trans hrho
  have hprod : 1 < rho * eps0Gen M_a α β := (div_lt_iff₀ hε0).mp hrho
  have hsub2 : rho * eps0Gen M_a α β - 1 ≠ 0 := sub_ne_zero.mpr hprod.ne'
  rw [c4Gen_def, convRateGen_def]
  have hε0_id : M_a * upsilonGen M_a α / β ^ 2 * eps0Gen M_a α β = 1 / upsilonGen M_a α := by
    rw [eps0Gen_def]; field_simp [hMa.ne', hβ.ne', hυ.ne']
  calc M_a * upsilonGen M_a α / β ^ 2 * (eps0Gen M_a α β / (eps0Gen M_a α β - rho⁻¹)) / rho
      = (M_a * upsilonGen M_a α / β ^ 2 * eps0Gen M_a α β) /
          ((eps0Gen M_a α β - rho⁻¹) * rho) := by rw [← mul_div_assoc, div_div]
    _ = (1 / upsilonGen M_a α) / (rho * eps0Gen M_a α β - 1) := by
        rw [hε0_id, sub_mul, inv_mul_cancel₀ hrho_pos.ne', mul_comm (eps0Gen M_a α β) rho]
    _ = 1 / (upsilonGen M_a α * (rho * eps0Gen M_a α β - 1)) := by
        field_simp [hυ.ne', hsub2]

/-- Second rate representation
`convRateGen M_a α β rho = rho0 M_a α β / (upsilonGen M_a α * (rho - rho0 M_a α β) + rho)`. -/
theorem convRateGen_eq_rho0_div {M_a α β rho : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β)
    (hrho : 1 / eps0Gen M_a α β < rho) :
    convRateGen M_a α β rho =
      rho0 M_a α β / (upsilonGen M_a α * (rho - rho0 M_a α β) + rho) := by
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa hα hβ
  have hυ : 0 < upsilonGen M_a α := upsilonGen_pos hMa.le hα
  have hprod : 1 < rho * eps0Gen M_a α β := (div_lt_iff₀ hε0).mp hrho
  have hsub : rho * eps0Gen M_a α β - 1 ≠ 0 := sub_ne_zero.mpr hprod.ne'
  have hυ1 : upsilonGen M_a α + 1 ≠ 0 := by linarith
  have hden_eq : upsilonGen M_a α * (rho - rho0 M_a α β) + rho =
      ((upsilonGen M_a α + 1) / eps0Gen M_a α β) * (rho * eps0Gen M_a α β - 1) := by
    rw [rho0_def]; field_simp [hε0.ne', hυ.ne']; ring
  rw [hden_eq, convRateGen_def, rho0_def]
  field_simp [hε0.ne', hυ.ne', hsub, hυ1]

/-- Third rate representation
`convRateGen M_a α β rho = M_a * α * (α + M_a) / (rho * α ^ 2 * β ^ 2 - M_a * (α + M_a) ^ 2)`. -/
theorem convRateGen_eq_explicit {M_a α β rho : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β)
    (hrho : 1 / eps0Gen M_a α β < rho) :
    convRateGen M_a α β rho =
      M_a * α * (α + M_a) / (rho * α ^ 2 * β ^ 2 - M_a * (α + M_a) ^ 2) := by
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa hα hβ
  have hprod : 1 < rho * eps0Gen M_a α β := (div_lt_iff₀ hε0).mp hrho
  have hsum_pos : 0 < α + M_a := add_pos hα hMa
  have hden_pos : 0 < rho * α ^ 2 * β ^ 2 - M_a * (α + M_a) ^ 2 := by
    rw [eps0Gen_def, upsilonGen_def] at hprod
    have hmul : M_a * (α + M_a) ^ 2 < rho * α ^ 2 * β ^ 2 := by
      have h1 : 0 < M_a * (α + M_a) ^ 2 := by positivity
      have heq : rho * (1 / M_a * (β / (1 + M_a / α)) ^ 2) * (M_a * (α + M_a) ^ 2) =
          rho * α ^ 2 * β ^ 2 := by
        field_simp [hMa.ne', hα.ne', hsum_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right hprod h1]
    linarith
  have hsub : rho * eps0Gen M_a α β - 1 ≠ 0 := sub_ne_zero.mpr hprod.ne'
  rw [convRateGen_def, eps0Gen_def, upsilonGen_def]
  field_simp [hMa.ne', hα.ne', hβ.ne', hsum_pos.ne', hden_pos.ne', hsub]

/-- Positivity and strict contraction `0 < convRateGen M_a α β rho < 1` whenever
`rho0 M_a α β < rho`. -/
theorem convRateGen_lt_one {M_a α β rho : ℝ} (hMa : 0 < M_a) (hα : 0 < α) (hβ : 0 < β)
    (hrho : rho0 M_a α β < rho) :
    0 < convRateGen M_a α β rho ∧ convRateGen M_a α β rho < 1 := by
  have hlam : 1 / eps0Gen M_a α β < rho := (one_div_eps0Gen_lt_rho0 hMa hα hβ).trans hrho
  have hρ0_pos : 0 < rho0 M_a α β := rho0_pos hMa hα hβ
  have hrho_pos : 0 < rho := hρ0_pos.trans hrho
  have hυ_pos : 0 < upsilonGen M_a α := upsilonGen_pos hMa.le hα
  rw [convRateGen_eq_rho0_div hMa hα hβ hlam]
  have hsub_pos : 0 < rho - rho0 M_a α β := sub_pos.mpr hrho
  have hden_pos : 0 < upsilonGen M_a α * (rho - rho0 M_a α β) + rho := by positivity
  refine ⟨div_pos hρ0_pos hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  nlinarith

section HilbertSingleParam

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

omit [CompleteSpace V] in
/-- On any nontrivial space `Q`, the LBB inf–sup constant satisfies `β ≤ M_D` whenever
`‖D‖ ≤ M_D`. -/
theorem beta_le_of_nontrivial [Nontrivial Q] {D : V →L[ℝ] Q} {β M_D : ℝ}
    (hβ : (DStar D).SatisfiesInfSupWith β) (hMD : ‖D‖ ≤ M_D) : β ≤ M_D := by
  obtain ⟨q, hq⟩ := exists_ne (0 : Q)
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  exact le_of_mul_le_mul_right
    ((beta_mul_norm_le_norm_DStar hβ q).trans (norm_DStar_apply_le hMD q)) hq_pos

omit [CompleteSpace V] in
/-- When `Q` is nontrivial and `1 / eps0Gen M_a α β < rho`, the single-parameter rate `xiRate` at
`lam = rho` equals `convRateGen M_a α β rho` and satisfies `xiRate ≤ tauRate`. -/
theorem xiRate_same_gen_eq_and_le_tauRate [Nontrivial Q] {D : V →L[ℝ] Q}
    {M_a M_D α β rho : ℝ} (hMa : 0 < M_a) (hMD : ‖D‖ ≤ M_D) (hα : 0 < α)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hrho : 1 / eps0Gen M_a α β < rho) :
    let C2 := c2Gen M_a α β rho⁻¹
    let C3 := c3Gen M_a α β rho⁻¹
    let C4 := c4Gen M_a α β rho⁻¹
    xiRate M_a M_D β rho rho C2 C3 C4 = convRateGen M_a α β rho ∧
      xiRate M_a M_D β rho rho C2 C3 C4 ≤ tauRate M_a β rho rho C2 C3 := by
  intro C2 C3 C4
  have hβ_pos : 0 < β := hβ.pos
  have hβ_le : β ≤ M_D := beta_le_of_nontrivial hβ hMD
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa hα hβ_pos
  have hrho_pos : 0 < rho := (one_div_pos.mpr hε0).trans hrho
  have hinv_lt : rho⁻¹ < eps0Gen M_a α β := by
    rw [div_lt_iff₀ hε0] at hrho; rw [inv_eq_one_div, div_lt_iff₀ hrho_pos]; linarith
  have hC2_pos : 0 < C2 := c2Gen_pos hMa hα hβ_pos hinv_lt
  have hυ_ge : 1 ≤ upsilonGen M_a α := by rw [upsilonGen_def]; linarith [div_nonneg hMa.le hα.le]
  have hc3_eq : C3 = (β / upsilonGen M_a α) * C2 := by
    dsimp only [C2, C3]; rw [c2Gen_def, c3Gen_def]
    field_simp [hβ_pos.ne', (upsilonGen_pos hMa.le hα).ne']
  have hc4_eq : C4 = (M_a / β) * C3 := by
    dsimp only [C3, C4]; rw [c3Gen_def, c4Gen_def]; field_simp [hβ_pos.ne']
  have hc3_le : C3 ≤ M_D * C2 := by
    rw [hc3_eq]
    refine mul_le_mul_of_nonneg_right ?_ hC2_pos.le
    calc β / upsilonGen M_a α ≤ β / 1 := div_le_div_of_nonneg_left hβ_pos.le zero_lt_one hυ_ge
      _ ≤ M_D := by linarith
  have hc23_eq : c23 M_D C2 C3 = C3 := by rw [c23_def]; exact min_eq_right hc3_le
  have hxi_eq : xiRate M_a M_D β rho rho C2 C3 C4 = C4 / rho := by
    rw [xiRate_def, etaRate_self hrho_pos.ne', add_zero, hc23_eq, ← hc4_eq, min_self]
    field_simp [hrho_pos.ne']
  have h1β_le : (1 / β) * C3 ≤ C2 := by
    rw [hc3_eq]
    calc (1 / β) * (β / upsilonGen M_a α * C2)
        = (1 / upsilonGen M_a α) * C2 := by field_simp [hβ_pos.ne']
      _ ≤ 1 * C2 := mul_le_mul_of_nonneg_right
          ((div_le_one (upsilonGen_pos hMa.le hα)).mpr hυ_ge) hC2_pos.le
      _ = C2 := one_mul C2
  have htau_eq : tauRate M_a β rho rho C2 C3 = C4 / rho := by
    rw [tauRate_def, etaRate_self hrho_pos.ne', add_zero, min_eq_right h1β_le, hc4_eq]
    field_simp [hrho_pos.ne', hβ_pos.ne']
  exact ⟨hxi_eq.trans (c4Gen_div_eq_convRateGen hMa hα hβ_pos hrho), by rw [hxi_eq, htau_eq]⟩

omit [InnerProductSpace ℝ V] [CompleteSpace V] [InnerProductSpace ℝ Q] [CompleteSpace Q] in
private lemma oneParam_conv_of_xi_le {u : ℕ → V} {p : ℕ → Q} {uX : V} {pX : Q}
    {ξ r C_u : ℝ} (hξ_nn : 0 ≤ ξ) (hC_u : 0 ≤ C_u) (hξ_le : ξ ≤ r) (hr_lt : r < 1)
    (hu_ξ : ∀ {n : ℕ}, 1 ≤ n → ‖uX - u n‖ ≤ C_u * ξ ^ (n - 1) * ‖pX‖)
    (hp_ξ : ∀ n : ℕ, ‖pX - p n‖ ≤ ξ ^ n * ‖pX‖) :
    (∀ {n : ℕ}, 1 ≤ n → ‖uX - u n‖ ≤ C_u * r ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - p n‖ ≤ r ^ n * ‖pX‖) ∧
      Filter.Tendsto (fun n ↦ (u n, p n)) Filter.atTop (nhds (uX, pX)) := by
  have hr_nn : 0 ≤ r := hξ_nn.trans hξ_le
  have hu_r : ∀ {n : ℕ}, 1 ≤ n → ‖uX - u n‖ ≤ C_u * r ^ (n - 1) * ‖pX‖ := fun {n} hn ↦
    (hu_ξ hn).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ_nn hξ_le _) hC_u) (norm_nonneg pX)
  have hp_r : ∀ n : ℕ, ‖pX - p n‖ ≤ r ^ n * ‖pX‖ := fun n ↦
    (hp_ξ n).trans <| mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hξ_nn hξ_le _) (norm_nonneg pX)
  have hr_pow := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
  refine ⟨hu_r, hp_r, ?_⟩
  rw [nhds_prod_eq, Filter.tendsto_prod_iff']
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  · refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ C_u * r ^ (n - 1) * ‖pX‖) 1).mp
        (by simpa using (hr_pow.const_mul C_u).mul_const ‖pX‖))
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [norm_sub_rev]; exact hu_r hn
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hr_pow.mul_const ‖pX‖)
    rw [norm_sub_rev]; exact hp_r n

/-- Single-parameter (`λ = ρ`) geometric convergence in the general well-posed case whenever
`rho0 M_a α β < rho`, with contraction rate `convRateGen M_a α β rho < 1`. -/
theorem iterPenalty_oneParam_conv_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D α β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hwp : IsSaddleWellPosed a D α β) (hrho : rho0 M_a α β < rho)
    (hsol : IsSaddleSolution a D F G uX pX) :
    convRateGen M_a α β rho < 1 ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D rho rho F G n‖ ≤
          (1 / rho) * c23 M_D (c2Gen M_a α β rho⁻¹) (c3Gen M_a α β rho⁻¹) *
            convRateGen M_a α β rho ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - iterPenaltyP a D rho rho F G n‖ ≤ convRateGen M_a α β rho ^ n * ‖pX‖) ∧
      Filter.Tendsto (fun n ↦ (iterPenaltyU a D rho rho F G n, iterPenaltyP a D rho rho F G n))
        Filter.atTop (nhds (uX, pX)) := by
  have hlam : 1 / eps0Gen M_a α β < rho :=
    (one_div_eps0Gen_lt_rho0 hMa_pos hwp.alpha_pos hwp.beta_pos).trans hrho
  have hrho_pos : 0 < rho := (rho0_pos hMa_pos hwp.alpha_pos hwp.beta_pos).trans hrho
  have hMD_nn : 0 ≤ M_D := (norm_nonneg D).trans hMD
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  have hinv_lt : rho⁻¹ < eps0Gen M_a α β := by
    rw [div_lt_iff₀ hε0] at hlam; rw [inv_eq_one_div, div_lt_iff₀ hrho_pos]; linarith
  have hC2 := (c2Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
  have hC3 := (c3Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
  have hC4 := (c4Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos hinv_lt).le
  have hr_lt := (convRateGen_lt_one hMa_pos hwp.alpha_pos hwp.beta_pos hrho).2
  have hξ_le : xiRate M_a M_D β rho rho (c2Gen M_a α β rho⁻¹) (c3Gen M_a α β rho⁻¹)
      (c4Gen M_a α β rho⁻¹) ≤ convRateGen M_a α β rho := by
    rw [xiRate_def, etaRate_self hrho_pos.ne', add_zero,
      ← c4Gen_div_eq_convRateGen hMa_pos hwp.alpha_pos hwp.beta_pos hlam]
    calc (rho / rho ^ 2) * min ((M_a / β) *
            c23 M_D (c2Gen M_a α β rho⁻¹) (c3Gen M_a α β rho⁻¹)) (c4Gen M_a α β rho⁻¹)
        ≤ (rho / rho ^ 2) * c4Gen M_a α β rho⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = c4Gen M_a α β rho⁻¹ / rho := by field_simp [hrho_pos.ne']
  obtain ⟨-, -, -, -, hu_ξ, hp_ξ⟩ :=
    iterPenalty2_error_gen hMa_pos hMa hMD hwp hlam hrho_pos hsol
  exact ⟨hr_lt, oneParam_conv_of_xi_le
    (xiRate_nonneg hMa_pos.le hMD_nn hwp.beta_pos hrho_pos.le hC2 hC3 hC4)
    (mul_nonneg (one_div_nonneg.mpr hrho_pos.le) (c23_nonneg hMD_nn hC2 hC3))
    hξ_le hr_lt hu_ξ hp_ξ⟩

/-- Single-parameter (`λ = ρ`) geometric convergence under assumption `(A1)` for every `0 < rho`,
with contraction rate `convRateA1 M_a β rho = M_a / (M_a + ρ β²) < 1`. -/
theorem iterPenalty_oneParam_conv_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hrho : 0 < rho)
    (hsol : IsSaddleSolution a D F G uX pX) :
    convRateA1 M_a β rho < 1 ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D rho rho F G n‖ ≤
          (1 / rho) * c23 M_D (c2A1 M_a αt β) (c3A1 M_a αt β) *
            convRateA1 M_a β rho ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - iterPenaltyP a D rho rho F G n‖ ≤ convRateA1 M_a β rho ^ n * ‖pX‖) ∧
      Filter.Tendsto (fun n ↦ (iterPenaltyU a D rho rho F G n, iterPenaltyP a D rho rho F G n))
        Filter.atTop (nhds (uX, pX)) := by
  have hMD_nn : 0 ≤ M_D := (norm_nonneg D).trans hMD
  have hC2 := (c2A1_pos M_a αt hβ.pos).le
  have hC3 := (c3A1_pos M_a αt hβ.pos).le
  have hC4 := (c4A1_pos hMa_pos hβ.pos (inv_nonneg.mpr hrho.le)).le
  have hr_lt := (convRateA1_lt_one hMa_pos hβ.pos hrho).2
  have hc4_div : c4A1 M_a β rho⁻¹ / rho = convRateA1 M_a β rho := by
    have hden1 : rho⁻¹ * M_a + β ^ 2 ≠ 0 := by have := hβ.pos; positivity
    have hden2 : M_a + rho * β ^ 2 ≠ 0 := by have := hβ.pos; positivity
    rw [c4A1_def, convRateA1_def]; field_simp [hrho.ne', hden1, hden2]
  have hξ_le : xiRate M_a M_D β rho rho (c2A1 M_a αt β) (c3A1 M_a αt β) (c4A1 M_a β rho⁻¹) ≤
      convRateA1 M_a β rho := by
    rw [xiRate_def, etaRate_self hrho.ne', add_zero, ← hc4_div]
    calc (rho / rho ^ 2) * min ((M_a / β) * c23 M_D (c2A1 M_a αt β) (c3A1 M_a αt β))
            (c4A1 M_a β rho⁻¹)
        ≤ (rho / rho ^ 2) * c4A1 M_a β rho⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = c4A1 M_a β rho⁻¹ / rho := by field_simp [hrho.ne']
  obtain ⟨-, -, -, -, hu_ξ, hp_ξ⟩ :=
    iterPenalty2_error_A1 hMa_pos hMa hMD hA1 hβ hrho hrho hsol
  exact ⟨hr_lt, oneParam_conv_of_xi_le
    (xiRate_nonneg hMa_pos.le hMD_nn hβ.pos hrho.le hC2 hC3 hC4)
    (mul_nonneg (one_div_nonneg.mpr hrho.le) (c23_nonneg hMD_nn hC2 hC3))
    hξ_le hr_lt hu_ξ hp_ξ⟩

/-- Single-parameter (`λ = ρ`) geometric convergence under assumption `(A2)` for every `0 < rho`,
with contraction rate `convRateA2 M_a αt β rho = M_a Υ / (M_a Υ + ρ β²) < 1`. -/
theorem iterPenalty_oneParam_conv_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hrho : 0 < rho)
    (hsol : IsSaddleSolution a D F G uX pX) :
    convRateA2 M_a αt β rho < 1 ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D rho rho F G n‖ ≤
          (1 / rho) * c23 M_D (c2A2 M_a αt β rho⁻¹) (c3A2 M_a αt β M_D rho⁻¹) *
            convRateA2 M_a αt β rho ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - iterPenaltyP a D rho rho F G n‖ ≤ convRateA2 M_a αt β rho ^ n * ‖pX‖) ∧
      Filter.Tendsto (fun n ↦ (iterPenaltyU a D rho rho F G n, iterPenaltyP a D rho rho F G n))
        Filter.atTop (nhds (uX, pX)) := by
  have hC2 := (c2A2_pos hMa_pos hA2.pos hβ.pos (inv_nonneg.mpr hrho.le)).le
  have hC3 := (c3A2_pos hMa_pos hA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hrho.le)).le
  have hC4 := (c4A2_pos hMa_pos hA2.pos hβ.pos (inv_nonneg.mpr hrho.le)).le
  have hr_lt := (convRateA2_lt_one hMa_pos hA2.pos hβ.pos hrho).2
  have hυ_pos : 0 < upsilonA2 M_a αt := upsilonA2_pos hMa_pos hA2.pos
  have hc4_div : c4A2 M_a αt β rho⁻¹ / rho = convRateA2 M_a αt β rho := by
    have hden1 : rho⁻¹ * M_a * upsilonA2 M_a αt + β ^ 2 ≠ 0 := by have := hβ.pos; positivity
    have hden2 : M_a * upsilonA2 M_a αt + rho * β ^ 2 ≠ 0 := by have := hβ.pos; positivity
    rw [c4A2_def, convRateA2_def]; field_simp [hrho.ne', hden1, hden2]
  have hξ_le : xiRate M_a M_D β rho rho (c2A2 M_a αt β rho⁻¹) (c3A2 M_a αt β M_D rho⁻¹)
      (c4A2 M_a αt β rho⁻¹) ≤ convRateA2 M_a αt β rho := by
    rw [xiRate_def, etaRate_self hrho.ne', add_zero, ← hc4_div]
    calc (rho / rho ^ 2) * min ((M_a / β) *
            c23 M_D (c2A2 M_a αt β rho⁻¹) (c3A2 M_a αt β M_D rho⁻¹)) (c4A2 M_a αt β rho⁻¹)
        ≤ (rho / rho ^ 2) * c4A2 M_a αt β rho⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = c4A2 M_a αt β rho⁻¹ / rho := by field_simp [hrho.ne']
  obtain ⟨-, -, -, -, hu_ξ, hp_ξ⟩ :=
    iterPenalty2_error_A2 hMa_pos hMa hMD_pos hMD hA2 hβ hrho hrho hsol
  exact ⟨hr_lt, oneParam_conv_of_xi_le
    (xiRate_nonneg hMa_pos.le hMD_pos.le hβ.pos hrho.le hC2 hC3 hC4)
    (mul_nonneg (one_div_nonneg.mpr hrho.le) (c23_nonneg hMD_pos.le hC2 hC3))
    hξ_le hr_lt hu_ξ hp_ξ⟩

/-- Single-parameter (`λ = ρ`) geometric convergence under assumption `(A3)` for every `0 < rho`,
with contraction rate `convRateA1 M_a β rho = M_a / (M_a + ρ β²) < 1` and `(A3)` prefactors. -/
theorem iterPenalty_oneParam_conv_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D αt β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hrho : 0 < rho)
    (hsol : IsSaddleSolution a D F G uX pX) :
    convRateA1 M_a β rho < 1 ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖uX - iterPenaltyU a D rho rho F G n‖ ≤
          (1 / rho) * c23 M_D (c2A3 M_a αt β rho⁻¹) (c3A3 M_a αt β M_D rho⁻¹) *
            convRateA1 M_a β rho ^ (n - 1) * ‖pX‖) ∧
      (∀ n : ℕ, ‖pX - iterPenaltyP a D rho rho F G n‖ ≤ convRateA1 M_a β rho ^ n * ‖pX‖) ∧
      Filter.Tendsto (fun n ↦ (iterPenaltyU a D rho rho F G n, iterPenaltyP a D rho rho F G n))
        Filter.atTop (nhds (uX, pX)) := by
  have hC2 := (c2A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos (inv_nonneg.mpr hrho.le)).le
  have hC3 := (c3A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos hMD_pos (inv_nonneg.mpr hrho.le)).le
  have hC4 := (c4A1_pos hMa_pos hβ.pos (inv_nonneg.mpr hrho.le)).le
  have hr_lt := (convRateA1_lt_one hMa_pos hβ.pos hrho).2
  have hc4_div : c4A1 M_a β rho⁻¹ / rho = convRateA1 M_a β rho := by
    have hden1 : rho⁻¹ * M_a + β ^ 2 ≠ 0 := by have := hβ.pos; positivity
    have hden2 : M_a + rho * β ^ 2 ≠ 0 := by have := hβ.pos; positivity
    rw [c4A1_def, convRateA1_def]; field_simp [hrho.ne', hden1, hden2]
  have hξ_le : xiRate M_a M_D β rho rho (c2A3 M_a αt β rho⁻¹) (c3A3 M_a αt β M_D rho⁻¹)
      (c4A1 M_a β rho⁻¹) ≤ convRateA1 M_a β rho := by
    rw [xiRate_def, etaRate_self hrho.ne', add_zero, ← hc4_div]
    calc (rho / rho ^ 2) * min ((M_a / β) *
            c23 M_D (c2A3 M_a αt β rho⁻¹) (c3A3 M_a αt β M_D rho⁻¹)) (c4A1 M_a β rho⁻¹)
        ≤ (rho / rho ^ 2) * c4A1 M_a β rho⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = c4A1 M_a β rho⁻¹ / rho := by field_simp [hrho.ne']
  obtain ⟨-, -, -, -, hu_ξ, hp_ξ⟩ :=
    iterPenalty2_error_A3 hMa_pos hMa hMD_pos hMD hA3 hβ hrho hrho hsol
  exact ⟨hr_lt, oneParam_conv_of_xi_le
    (xiRate_nonneg hMa_pos.le hMD_pos.le hβ.pos hrho.le hC2 hC3 hC4)
    (mul_nonneg (one_div_nonneg.mpr hrho.le) (c23_nonneg hMD_pos.le hC2 hC3))
    hξ_le hr_lt hu_ξ hp_ξ⟩

end HilbertSingleParam

end SingleParamConvergence

/-! ### 5. Maximally Rank-Deficient `a` on `leftAOrth` (`A Z̃ = {0}`) and Non-Vacuity Witnesses -/

section RankDeficientAndWitnesses

section GeneralHilbert

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- When `IsSaddleWellPosed a D α β` holds and `a` vanishes on `leftAOrth a D`,
`D ((augmentedForm a D lam).inverse (DStar D q)) = lam⁻¹ • q` for every `0 < lam` and `q : Q`. -/
theorem D_inverse_DStar_of_leftAOrth_apply_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β lam : ℝ} (hwp : IsSaddleWellPosed a D α β)
    (hzero : ∀ zt ∈ leftAOrth a D, a zt = 0) (hlam : 0 < lam) (q : Q) :
    D ((augmentedForm a D lam).inverse (DStar D q)) = lam⁻¹ • q := by
  have hinv := isInvertible_augmentedForm_of_leftAOrth_apply_zero hwp hzero hlam
  let u : V := (augmentedForm a D lam).inverse (DStar D q)
  have hu_mem : u ∈ leftAOrth a D := inverse_DStar_mem_leftAOrth hinv q
  have hform (v : V) : lam * ⟪D u, D v⟫_ℝ = ⟪D v, q⟫_ℝ := by
    have heq := hinv.self_apply_inverse (DStar D q)
    have hv : augmentedForm a D lam u v = DStar D q v := congr($heq v)
    rwa [augmentedForm_apply, hzero u hu_mem, zero_apply, zero_add, DStar_apply] at hv
  obtain ⟨w, hDw, -⟩ := exists_D_eq_with_norm_le hwp.DStar_infSup (lam • D u - q)
  have hsq : ⟪lam • D u - q, lam • D u - q⟫_ℝ = 0 := by
    calc ⟪lam • D u - q, lam • D u - q⟫_ℝ
        = ⟪lam • D u - q, D w⟫_ℝ := by rw [hDw]
      _ = lam * ⟪D u, D w⟫_ℝ - ⟪D w, q⟫_ℝ := by
          rw [inner_sub_left, inner_smul_left, real_inner_comm q (D w)]
          simp only [conj_trivial]
      _ = 0 := sub_eq_zero.mpr (hform w)
  have hlam_eq : lam • D u = q := sub_eq_zero.mp (inner_self_eq_zero.mp hsq)
  change D u = lam⁻¹ • q
  rw [← hlam_eq, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Closed-form error formula for the two-parameter iterated penalty method when `a` vanishes on
`leftAOrth a D`: for every `0 < lam` and `rho : ℝ`, `pX - p^n = (1 - rho / lam) ^ n • pX` (`∀ n`)
and `uX - u^n = (1 - rho / lam) ^ (n - 1) • (uX - u_{X, 1/λ})` (`∀ n ≥ 1`). -/
theorem iterPenalty_error_of_leftAOrth_apply_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β lam : ℝ} (hwp : IsSaddleWellPosed a D α β)
    (hzero : ∀ zt ∈ leftAOrth a D, a zt = 0) (hlam : 0 < lam) (rho : ℝ)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) :
    (∀ {n : ℕ}, 1 ≤ n →
      uX - iterPenaltyU a D lam rho F G n =
        (1 - rho / lam) ^ (n - 1) • (uX - decoupledPenalizedPrimal a D lam F G)) ∧
      (∀ n : ℕ, pX - iterPenaltyP a D lam rho F G n = (1 - rho / lam) ^ n • pX) := by
  have hinv := isInvertible_augmentedForm_of_leftAOrth_apply_zero hwp hzero hlam
  have hp_op (q : Q) : multiplierErrorPropOp a D lam rho q = (1 - rho / lam) • q := by
    rw [multiplierErrorPropOp_apply, D_inverse_DStar_of_leftAOrth_apply_zero hwp hzero hlam q,
      smul_smul, sub_smul, one_smul, div_eq_mul_inv]
  have hu_op {zt : V} (hzt : zt ∈ leftAOrth a D) :
      primalErrorPropOp a D lam rho zt = (1 - rho / lam) • zt := by
    let w : V := primalPenalizedProj a D lam zt
    have hw_mem : w ∈ leftAOrth a D := primalPenalizedProj_mem_leftAOrth hinv zt
    have hDw : D (w - lam⁻¹ • zt) = 0 := by
      dsimp only [w]
      rw [map_sub, map_smul, primalPenalizedProj_apply,
        D_inverse_DStar_of_leftAOrth_apply_zero hwp hzero hlam (D zt), sub_self]
    have hw_eq : w = lam⁻¹ • zt := sub_eq_zero.mp <|
      (Submodule.eq_bot_iff _).mp (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) (w - lam⁻¹ • zt)
        ⟨mem_kerD_iff.mpr hDw, Submodule.sub_mem _ hw_mem (Submodule.smul_mem _ _ hzt)⟩
    rw [primalErrorPropOp_apply, show primalPenalizedProj a D lam zt = w from rfl, hw_eq,
      smul_smul, sub_smul, one_smul, div_eq_mul_inv]
  have hp_pow : ∀ (k : ℕ) (q : Q),
      ((multiplierErrorPropOp a D lam rho) ^ k) q = (1 - rho / lam) ^ k • q := by
    intro k q
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hp_op, smul_smul, pow_succ', mul_comm]
  have hu_pow : ∀ (k : ℕ) {zt : V}, zt ∈ leftAOrth a D →
      ((primalErrorPropOp a D lam rho) ^ k) zt = (1 - rho / lam) ^ k • zt := by
    intro k
    induction k with
    | zero => intro zt _; simp
    | succ k ih =>
      intro zt hzt
      rw [pow_succ', mul_apply_eq_comp, ih hzt, map_smul, hu_op hzt, smul_smul, pow_succ',
        mul_comm]
  obtain ⟨he_mem, he_prop, hr_prop⟩ := iterPenalty_error_prop hinv hsol rho
  have he1_mem : uX - decoupledPenalizedPrimal a D lam F G ∈ leftAOrth a D := by
    rw [← iterPenaltyU_one_eq_decoupledPenalizedPrimal a D lam rho F G]
    exact he_mem le_rfl
  exact ⟨fun {n} hn ↦ (he_prop hn).trans (hu_pow (n - 1) he1_mem),
    fun n ↦ (hr_prop n).trans (hp_pow n pX)⟩

/-- Exact two-step convergence when `a` vanishes on `leftAOrth a D` and `rho = lam > 0`:
`p^1 = pX`, and for every `n ≥ 2`, `u^n = uX` and `p^n = pX`. -/
theorem iterPenalty_exact_two_steps_of_leftAOrth_apply_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β lam : ℝ} (hwp : IsSaddleWellPosed a D α β)
    (hzero : ∀ zt ∈ leftAOrth a D, a zt = 0) (hlam : 0 < lam)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) :
    iterPenaltyP a D lam lam F G 1 = pX ∧
      (∀ {n : ℕ}, 2 ≤ n → iterPenaltyU a D lam lam F G n = uX ∧
        iterPenaltyP a D lam lam F G n = pX) := by
  obtain ⟨hu, hp⟩ := iterPenalty_error_of_leftAOrth_apply_zero hwp hzero hlam lam hsol
  have hp1 : iterPenaltyP a D lam lam F G 1 = pX := by
    have h1 := hp 1
    rw [div_self hlam.ne', sub_self, pow_one, zero_smul] at h1
    exact (sub_eq_zero.mp h1).symm
  refine ⟨hp1, fun {n} hn ↦ ⟨?_, ?_⟩⟩
  · have hu_n := hu (by omega : 1 ≤ n)
    have hne : n - 1 ≠ 0 := by omega
    rw [div_self hlam.ne', sub_self, zero_pow hne, zero_smul] at hu_n
    exact (sub_eq_zero.mp hu_n).symm
  · have hp_n := hp n
    have hne : n ≠ 0 := by omega
    rw [div_self hlam.ne', sub_self, zero_pow hne, zero_smul] at hp_n
    exact (sub_eq_zero.mp hp_n).symm

/-- Geometric convergence `(u^n, p^n) → (uX, pX)` when `a` vanishes on `leftAOrth a D`, `0 < lam`,
and `0 < rho < 2 * lam`. -/
theorem iterPenalty_tendsto_of_leftAOrth_apply_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β lam rho : ℝ} (hwp : IsSaddleWellPosed a D α β)
    (hzero : ∀ zt ∈ leftAOrth a D, a zt = 0) (hlam : 0 < lam) (hrho : 0 < rho)
    (hrho_lt : rho < 2 * lam) {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) :
    etaRate lam rho < 1 ∧
      Filter.Tendsto (fun n ↦ (iterPenaltyU a D lam rho F G n, iterPenaltyP a D lam rho F G n))
        Filter.atTop (nhds (uX, pX)) := by
  have hη_lt : etaRate lam rho < 1 := by
    rw [etaRate_def, abs_lt]
    have hdiv_pos : 0 < rho / lam := div_pos hrho hlam
    have hdiv_lt : rho / lam < 2 := (div_lt_iff₀ hlam).mpr hrho_lt
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hu, hp⟩ := iterPenalty_error_of_leftAOrth_apply_zero hwp hzero hlam rho hsol
  have hη_pow := tendsto_pow_atTop_nhds_zero_of_lt_one (etaRate_nonneg lam rho) hη_lt
  refine ⟨hη_lt, ?_⟩
  rw [nhds_prod_eq, Filter.tendsto_prod_iff']
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  · let C : ℝ := ‖uX - decoupledPenalizedPrimal a D lam F G‖
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ etaRate lam rho ^ (n - 1) * C) 1).mp
        (by simpa using hη_pow.mul_const C))
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [norm_sub_rev, hu hn, norm_smul, Real.norm_eq_abs, abs_pow, ← etaRate_def]
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hη_pow.mul_const ‖pX‖)
    rw [norm_sub_rev, hp n, norm_smul, Real.norm_eq_abs, abs_pow, ← etaRate_def]

end GeneralHilbert

/-- Rank-deficient symmetric positive semidefinite form `a(u, v) = u 0 * v 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
def leftAOrthZeroWitnessA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

/-- Definitional unfolding of `leftAOrthZeroWitnessA`. -/
lemma leftAOrthZeroWitnessA_def :
    leftAOrthZeroWitnessA =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
  rfl

@[simp, grind =]
lemma leftAOrthZeroWitnessA_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    leftAOrthZeroWitnessA u v = u 0 * v 0 := by
  simp [leftAOrthZeroWitnessA_def]

/-- Genuine saddle-point counterexample on `V = EuclideanSpace ℝ (Fin 2)` and `Q = ℝ` satisfying
`SatisfiesA1 a D 1`, `IsSaddleWellPosed a D 1 1`, and `∀ zt ∈ leftAOrth a D, a zt = 0`:
for `(λ, ρ) = (2, 1)` the two-parameter iteration does not converge in two iterations
(`u^2 ≠ uX`, `p^2 ≠ pX`), and for `(λ, ρ) = (1, 3)` the multiplier iterates diverge. -/
theorem leftAOrth_zero_two_param_counterexample :
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let F : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    SatisfiesA1 leftAOrthZeroWitnessA D 1 ∧
      IsSaddleWellPosed leftAOrthZeroWitnessA D 1 1 ∧
      (∀ zt ∈ leftAOrth leftAOrthZeroWitnessA D, leftAOrthZeroWitnessA zt = 0) ∧
      IsSaddleSolution leftAOrthZeroWitnessA D F 0 0 1 ∧
      iterPenaltyU leftAOrthZeroWitnessA D 2 1 F 0 2 ≠ 0 ∧
      iterPenaltyP leftAOrthZeroWitnessA D 2 1 F 0 2 ≠ 1 ∧
      ¬ Filter.Tendsto (iterPenaltyP leftAOrthZeroWitnessA D 1 3 F 0) Filter.atTop (nhds 1) := by
  intro D F
  have hA1 : SatisfiesA1 leftAOrthZeroWitnessA D 1 := by
    rw [satisfiesA1_def, isSymmForm_def]
    refine ⟨fun u v ↦ by simp [mul_comm], zero_lt_one,
      fun u ↦ by rw [leftAOrthZeroWitnessA_apply]; exact mul_self_nonneg _, fun z hz ↦ ?_⟩
    have hz1 : z 1 = 0 := mem_kerD_iff.mp hz
    rw [one_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, leftAOrthZeroWitnessA_apply]
    change ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≤ z 0 * z 0
    rw [hz1, norm_zero, Real.norm_eq_abs, sq_abs]
    linarith
  have hβ : (DStar D).SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨zero_lt_one, fun q ↦ ?_⟩
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    calc 1 * ‖q‖ = ‖DStar D q e₁‖ := by simp [DStar_apply, D, e₁]
      _ ≤ ‖DStar D q‖ := ((DStar D q).le_opNorm e₁).trans_eq (by simp [e₁])
  have hwp : IsSaddleWellPosed leftAOrthZeroWitnessA D 1 1 := hA1.isSaddleWellPosed hβ
  have hzero (zt : EuclideanSpace ℝ (Fin 2)) (hzt : zt ∈ leftAOrth leftAOrthZeroWitnessA D) :
      leftAOrthZeroWitnessA zt = 0 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : e₀ ∈ kerD D := mem_kerD_iff.mpr (by simp [D, e₀])
    have hzt0 : zt 0 = 0 := by simpa [e₀] using (mem_leftAOrth_iff.mp hzt) e₀ he₀
    ext v; simp [hzt0]
  have hsol : IsSaddleSolution leftAOrthZeroWitnessA D F 0 0 1 :=
    (isSaddleSolution_def _ D F 0 0 1).mpr ⟨fun v ↦ by simp [D, F], fun q ↦ by simp [D]⟩
  obtain ⟨hu_21, hp_21⟩ :=
    iterPenalty_error_of_leftAOrth_apply_zero hwp hzero (by norm_num : (0 : ℝ) < 2) 1 hsol
  obtain ⟨-, hp_13⟩ :=
    iterPenalty_error_of_leftAOrth_apply_zero hwp hzero (by norm_num : (0 : ℝ) < 1) 3 hsol
  have hp2_ne : iterPenaltyP leftAOrthZeroWitnessA D 2 1 F 0 2 ≠ 1 := by
    have h := hp_21 2
    intro heq
    rw [heq, sub_self] at h
    norm_num at h
  have hu2_ne : iterPenaltyU leftAOrthZeroWitnessA D 2 1 F 0 2 ≠ 0 := by
    have h := hu_21 (by norm_num : 1 ≤ 2)
    have hu1_ne : decoupledPenalizedPrimal leftAOrthZeroWitnessA D 2 F 0 ≠ 0 := by
      have hinv := isInvertible_augmentedForm_of_leftAOrth_apply_zero hwp hzero
        (by norm_num : (0 : ℝ) < 2)
      let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      have happ := augmentedForm_decoupledPenalizedPrimal hinv F 0 e₁
      intro h0
      rw [h0, map_zero, zero_apply] at happ
      simp [F, e₁] at happ
    intro hu2
    rw [hu2, sub_zero] at h
    rcases smul_eq_zero.mp h.symm with hc | hsub
    · norm_num at hc
    · exact hu1_ne (sub_eq_zero.mp hsub).symm
  have hdiv : ¬ Filter.Tendsto (iterPenaltyP leftAOrthZeroWitnessA D 1 3 F 0)
      Filter.atTop (nhds 1) := by
    intro htend
    have hnorm0 : Filter.Tendsto
        (fun n ↦ ‖(1 : ℝ) - iterPenaltyP leftAOrthZeroWitnessA D 1 3 F 0 n‖)
        Filter.atTop (nhds 0) := by
      simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp htend
    have hge1 : ∀ n : ℕ, 1 ≤ ‖(1 : ℝ) - iterPenaltyP leftAOrthZeroWitnessA D 1 3 F 0 n‖ := by
      intro n
      rw [hp_13 n]
      have h2 : |(1 - (3 : ℝ) / 1) ^ n| = 2 ^ n := by
        rw [abs_pow, show |(1 : ℝ) - 3 / 1| = 2 by norm_num]
      simp only [smul_eq_mul, mul_one, Real.norm_eq_abs, h2]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hnorm0 hge1
    norm_num at hle0
  exact ⟨hA1, hwp, hzero, hsol, hu2_ne, hp2_ne, hdiv⟩

/-- Indefinite symmetric bilinear form `a(u, v) = u 0 * v 0 - u 1 * v 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
def indefiniteWitnessA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

@[simp, grind =]
lemma indefiniteWitnessA_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    indefiniteWitnessA u v = u 0 * v 0 - u 1 * v 1 := by
  simp [indefiniteWitnessA]

/-- Non-vacuity witness for the general single-parameter convergence theorem
`iterPenalty_oneParam_conv_gen` outside `(A1)`–`(A3)`: on `V = EuclideanSpace ℝ (Fin 2)` and
`Q = ℝ`, `indefiniteWitnessA` violates `(A1)`, `(A2)`, and `(A3)` for every `αt`, yet satisfies
`IsSaddleWellPosed _ D 1 1` with `‖a‖ ≤ 1`, `‖D‖ ≤ 1`, `rho0 1 1 1 = 6`, and at `rho = 7`
converges geometrically at rate `2 / 3 < 1` to the nonzero solution `((1, 1), 2)`. -/
theorem indefiniteConvWitness_nonvacuous :
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let F : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let G : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    let uX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (∀ αt : ℝ, ¬ SatisfiesA1 indefiniteWitnessA D αt) ∧
      (∀ αt : ℝ, ¬ SatisfiesA2 indefiniteWitnessA αt) ∧
      (∀ αt : ℝ, ¬ SatisfiesA3 indefiniteWitnessA αt) ∧
      IsSaddleWellPosed indefiniteWitnessA D 1 1 ∧
      ‖indefiniteWitnessA‖ ≤ 1 ∧ ‖D‖ ≤ 1 ∧ rho0 1 1 1 = 6 ∧ convRateGen 1 1 1 7 = 2 / 3 ∧
      IsSaddleSolution indefiniteWitnessA D F G uX 2 ∧
      Filter.Tendsto
        (fun n ↦ (iterPenaltyU indefiniteWitnessA D 7 7 F G n,
          iterPenaltyP indefiniteWitnessA D 7 7 F G n))
        Filter.atTop (nhds (uX, (2 : ℝ))) := by
  intro D F G uX
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_neg : indefiniteWitnessA e₁ e₁ = -1 := by simp [e₁]
  have hnotA1 (αt : ℝ) : ¬ SatisfiesA1 indefiniteWitnessA D αt := fun h ↦ by
    have hnn := h.nonneg e₁; linarith
  have hnotA2 (αt : ℝ) : ¬ SatisfiesA2 indefiniteWitnessA αt := fun h ↦ by
    have hpos := h.pos; have hc := h.coercive e₁
    have hnn : 0 ≤ αt * ‖e₁‖ ^ 2 := by positivity
    linarith
  have hnotA3 (αt : ℝ) : ¬ SatisfiesA3 indefiniteWitnessA αt :=
    fun h ↦ hnotA2 αt h.satisfiesA2
  have hker_coer : ∀ z ∈ kerD D, 1 * ‖z‖ ^ 2 ≤ indefiniteWitnessA z z := by
    intro z hz
    have hz1 : z 1 = 0 := mem_kerD_iff.mp hz
    rw [one_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, indefiniteWitnessA_apply]
    change ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≤ z 0 * z 0 - z 1 * z 1
    rw [hz1, norm_zero, Real.norm_eq_abs, sq_abs]; linarith
  have hα1 : (aOnKer indefiniteWitnessA D).SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun z ↦ ?_⟩
    by_cases hz : ‖z‖ = 0
    · rw [hz, mul_zero]; exact norm_nonneg _
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
      have h1 : 1 * ‖z‖ ^ 2 ≤ ‖aOnKer indefiniteWitnessA D z‖ * ‖z‖ := by
        calc 1 * ‖z‖ ^ 2 ≤ indefiniteWitnessA z.1 z.1 := hker_coer z.1 z.2
          _ = aOnKer indefiniteWitnessA D z z := (aOnKer_apply _ _ z z).symm
          _ ≤ |aOnKer indefiniteWitnessA D z z| := le_abs_self _
          _ = ‖aOnKer indefiniteWitnessA D z z‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖aOnKer indefiniteWitnessA D z‖ * ‖z‖ := (aOnKer indefiniteWitnessA D z).le_opNorm z
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) hz_pos
  have hflip : (aOnKer indefiniteWitnessA D).flip = aOnKer indefiniteWitnessA D := by
    ext z w; simp [aOnKer_apply, mul_comm]
  have hβ : (DStar D).SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨zero_lt_one, fun q ↦ ?_⟩
    calc 1 * ‖q‖ = ‖DStar D q e₁‖ := by simp [DStar_apply, D, e₁]
      _ ≤ ‖DStar D q‖ := ((DStar D q).le_opNorm e₁).trans_eq (by simp [e₁])
  have hwp : IsSaddleWellPosed indefiniteWitnessA D 1 1 :=
    (isSaddleWellPosed_def _ D 1 1).mpr ⟨hα1, hflip ▸ hα1, hβ⟩
  have ha_norm : ‖indefiniteWitnessA‖ ≤ 1 :=
    indefiniteWitnessA.opNorm_le_bound zero_le_one fun u ↦ by
      rw [one_mul]
      refine (indefiniteWitnessA u).opNorm_le_bound (norm_nonneg u) fun v ↦ ?_
      rw [Real.norm_eq_abs, indefiniteWitnessA_apply]
      have hcs : (|u 0| * |v 0| + |u 1| * |v 1|) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        change (|u 0| * |v 0| + |u 1| * |v 1|) ^ 2 ≤
          (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
        simp only [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|u 0| * |v 1| - |u 1| * |v 0|)]
      have hsum : |u 0| * |v 0| + |u 1| * |v 1| ≤ ‖u‖ * ‖v‖ := by
        have hnn : 0 ≤ |u 0| * |v 0| + |u 1| * |v 1| := by positivity
        rw [← Real.sqrt_sq hnn,
          ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v)), mul_pow]
        exact Real.sqrt_le_sqrt hcs
      calc |u 0 * v 0 - u 1 * v 1| ≤ |u 0 * v 0| + |u 1 * v 1| := abs_sub _ _
        _ = |u 0| * |v 0| + |u 1| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ ‖u‖ * ‖v‖ := hsum
  have hD_norm : ‖D‖ ≤ 1 := D.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (D v)), ← Real.sqrt_sq (norm_nonneg v)]
    refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖v 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2; linarith [sq_nonneg ‖v 0‖]
  have hrho0 : rho0 1 1 1 = 6 := by
    rw [rho0_eq_explicit zero_lt_one zero_lt_one zero_lt_one]; norm_num
  have hrate : convRateGen 1 1 1 7 = 2 / 3 := by
    rw [convRateGen_def, eps0Gen_def, upsilonGen_def]; norm_num
  have hsol : IsSaddleSolution indefiniteWitnessA D F G uX 2 :=
    (isSaddleSolution_def _ D F G uX 2).mpr
      ⟨fun v ↦ by simp [uX, D, F]; ring, fun q ↦ by simp [uX, D, G]⟩
  have hconv := (iterPenalty_oneParam_conv_gen zero_lt_one ha_norm hD_norm hwp
    (by rw [hrho0]; norm_num : rho0 1 1 1 < 7) hsol).2.2.2
  exact ⟨hnotA1, hnotA2, hnotA3, hwp, ha_norm, hD_norm, hrho0, hrate, hsol, hconv⟩

end RankDeficientAndWitnesses

end Papers.arxiv_2605_27069
end
