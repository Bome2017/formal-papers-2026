module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Concentration and
   Mean-Square Bounds for Contractive Stochastic Approximation: A Unified Elementary Approach",
   arXiv:2607.17595 (v1), https://arxiv.org/abs/2607.17595v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17595.AuxLemmas

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Probability.Moments.Azuma

/-!
# Sub-Gaussian Maximal Concentration Bounds for Contractive Stochastic Approximation

All-time (maximal) sub-Gaussian high-probability concentration bounds for contractive stochastic
approximation under multiplicative and additive martingale-difference noise from Siddharth Chandak,
*Concentration and Mean-Square Bounds for Contractive Stochastic Approximation: A Unified
Elementary Approach* (`arXiv:2607.17595v1`).

## Main declarations

* `Papers.arxiv_2607_17595.gamma3`, `Papers.arxiv_2607_17595.concA`,
  `Papers.arxiv_2607_17595.concC3`, `Papers.arxiv_2607_17595.concC4`: constants $\Gamma_3$, $A$,
  $\mathfrak{c}_3$, and $\mathfrak{c}_4$ for the multiplicative-noise concentration analysis.
* `Papers.arxiv_2607_17595.eventA`, `Papers.arxiv_2607_17595.eventB`,
  `Papers.arxiv_2607_17595.eventC`: good events $A_k$, $B_k$, and $C_k$.
* `Papers.arxiv_2607_17595.mTilde`, `Papers.arxiv_2607_17595.isMartingaleDifference_mTilde`:
  truncated noise $\widetilde{M}_{k+1} = M_{k+1} \mathbbm{1}_{C_k}$ and its martingale-difference
  property.
* `Papers.arxiv_2607_17595.lemma_conc_1_part_a_subset`,
  `Papers.arxiv_2607_17595.lemma_conc_1_part_a_eq`,
  `Papers.arxiv_2607_17595.lemma_conc_1_part_b`, `Papers.arxiv_2607_17595.lemma_conc_2_part_a`,
  `Papers.arxiv_2607_17595.lemma_conc_2_part_b`, `Papers.arxiv_2607_17595.lemma_conc_3`:
  first-failure decomposition, inductive propagation, and coordinate-wise Azuma–Hoeffding bound.
* `Papers.arxiv_2607_17595.thm_conc_explicit`, `Papers.arxiv_2607_17595.thm_conc`,
  `Papers.arxiv_2607_17595.thm_conc_additive_explicit`,
  `Papers.arxiv_2607_17595.thm_conc_additive`: maximal concentration bounds under multiplicative
  and additive noise.

## Source correspondence

* Theorem `\label{thm-conc}` (Section 2.2, Appendix B.4): `concA`, `concC3`, `concC4`,
  `concC3_is_omega_log_inv`, `thm_conc_explicit`, `thm_conc`.
* Lemma `\label{lemma:conc-1}` (Section 3.2, Appendix B.1): `eventA_inter_eventB_subset_eventC`,
  `lemma_conc_1_part_a_subset`, `lemma_conc_1_part_a_eq`, `lemma_conc_1_part_b`.
* Lemma `\label{lemma:conc-2}` (Section 3.2, Appendix B.2): `mTilde`,
  `isMartingaleDifference_mTilde`, `iInter_eventB_subset_eventA`, `lemma_conc_2_part_a`,
  `lemma_conc_2_part_b`.
* Lemma `\label{lemma:conc-3}` (Section 3.2, Appendix B.3): `measureReal_norm_xi_sq_gt_le`,
  `lemma_conc_3`.
* Theorem `\label{thm:conc-additive}` (Appendix C.2): `concC6`, `concC7`, `eventG`,
  `measureReal_compl_eventG_le`, `thm_conc_additive_explicit`, `thm_conc_additive`.

## Formalization Notes

* In Theorem `\label{thm-conc}`, $\mathfrak{c}_3 = 2\beta + A \log(Ad/\delta) + 1$ depends on
  $\delta$ and $\mathfrak{c}_4$ depends on $h$ and $\delta$; `thm_conc` places
  $\forall \delta \in (0, 1)$ before $\exists \mathfrak{c}_3 > 0$ and $\forall h \ge \mathfrak{c}_3$
  before $\exists \mathfrak{c}_4 > 0$.
* In Theorem `\label{thm:conc-additive}`, $\mathfrak{c}_6 = 2 h \|x_0 - x^*\|_c^2$ vanishes when
  $x_0 = x^*$; `thm_conc_additive_explicit` proves the sharp bound with $2 h \|x_0 - x^*\|_c^2$ and
  `thm_conc_additive` witnesses $\mathfrak{c}_6 = 2 h \|x_0 - x^*\|_c^2 + 1 > 0$.
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2607_17595

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Constants $\Gamma_3$, $A$, $\mathfrak{c}_3$, and $\mathfrak{c}_4$ -/

section Constants
variable (E)

/-- The scale factor $\Gamma_3 = 24 \beta \zeta_2(\|\cdot\|_c, d) \sigma^2 (1 + 2\|x^*\|_c^2 +
4\|x_0 - x^*\|_c^2)$ governing the good events $A_k$, $B_k$, and $C_k$. -/
noncomputable def gamma3 (β σ : ℝ) (x₀ xStar : E) : ℝ :=
  24 * β * zeta2 E * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2)

/-- Definitional expansion of `gamma3`. -/
theorem gamma3_def (β σ : ℝ) (x₀ xStar : E) : gamma3 E β σ x₀ xStar =
      24 * β * zeta2 E * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2) := by rfl

/-- Evaluation formula for `gamma3`. -/
@[simp, grind =] theorem gamma3_apply (β σ : ℝ) (x₀ xStar : E) : gamma3 E β σ x₀ xStar =
      24 * β * zeta2 E * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2) := by rfl

/-- For $\beta > 0$ and $\sigma > 0$, $\Gamma_3 > 0$. -/
theorem gamma3_pos {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (x₀ xStar : E) :
    0 < gamma3 E β σ x₀ xStar := by rw [gamma3_def]; have := zeta2_pos E; positivity

/-- For $\beta \ge 0$, $\Gamma_3 \ge 0$. -/
theorem gamma3_nonneg {β : ℝ} (hβ : 0 ≤ β) (σ : ℝ) (x₀ xStar : E) :
    0 ≤ gamma3 E β σ x₀ xStar := by rw [gamma3_def]; have := zeta2_pos E; positivity

/-- The auxiliary constant $A = 672 \zeta_2(\|\cdot\|_c, d) \beta \sigma^2 / (1 - \lambda)^2$
appearing in the threshold $\mathfrak{c}_3$. -/
noncomputable def concA (lam : ℝ≥0) (β σ : ℝ) : ℝ := 672 * zeta2 E * β * σ ^ 2 / (1 - (lam : ℝ)) ^ 2

/-- Definitional expansion of `concA`. -/
theorem concA_def (lam : ℝ≥0) (β σ : ℝ) :
    concA E lam β σ = 672 * zeta2 E * β * σ ^ 2 / (1 - (lam : ℝ)) ^ 2 := by rfl

/-- Evaluation formula for `concA`. -/
@[simp, grind =] theorem concA_apply (lam : ℝ≥0) (β σ : ℝ) :
    concA E lam β σ = 672 * zeta2 E * β * σ ^ 2 / (1 - (lam : ℝ)) ^ 2 := by rfl

/-- For $\lambda < 1$, $\beta > 0$, and $\sigma > 0$, $A > 0$. -/
theorem concA_pos {lam : ℝ≥0} (hlam : (lam : ℝ) < 1) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    0 < concA E lam β σ := by
  rw [concA_def]; have := zeta2_pos E; have := sub_pos.mpr hlam; positivity

/-- The offset threshold $\mathfrak{c}_3 = 2\beta + A \log(A d / \delta) + 1$ above which the
stepsize offset $h$ guarantees sub-Gaussian maximal concentration. -/
noncomputable def concC3 (lam : ℝ≥0) (β σ δ : ℝ) : ℝ :=
  2 * β + concA E lam β σ * Real.log (concA E lam β σ * (Module.finrank ℝ E : ℝ) / δ) + 1

/-- Definitional expansion of `concC3`. -/
theorem concC3_def (lam : ℝ≥0) (β σ δ : ℝ) : concC3 E lam β σ δ =
      2 * β + concA E lam β σ * Real.log (concA E lam β σ * (Module.finrank ℝ E : ℝ) / δ) + 1 := by
  rfl

/-- Evaluation formula for `concC3`. -/
@[simp, grind =] theorem concC3_apply (lam : ℝ≥0) (β σ δ : ℝ) : concC3 E lam β σ δ =
      2 * β + concA E lam β σ * Real.log (concA E lam β σ * (Module.finrank ℝ E : ℝ) / δ) + 1 := by
  rfl

private lemma one_le_finrank_real [Nontrivial E] : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := E))

private lemma one_lt_finrank_mul_add_one_div [Nontrivial E] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : ℕ) : 1 < (Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ := by
  rw [one_lt_div hδ0]
  have hd := one_le_finrank_real E
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith

private lemma log_finrank_div_pos [Nontrivial E] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.log ((Module.finrank ℝ E : ℝ) / δ) := by
  simpa using Real.log_pos (one_lt_finrank_mul_add_one_div E hδ0 hδ1 0)

private lemma log_finrank_mul_add_one_div_pos [Nontrivial E] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : ℕ) : 0 < Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) :=
  Real.log_pos (one_lt_finrank_mul_add_one_div E hδ0 hδ1 k)

private lemma log_finrank_div_le_log_finrank_mul_add_one_div [Nontrivial E] {δ : ℝ} (hδ0 : 0 < δ)
    (k : ℕ) : Real.log ((Module.finrank ℝ E : ℝ) / δ) ≤
      Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) := by
  have hd := one_le_finrank_real E
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine Real.log_le_log (div_pos (by linarith) hδ0) ?_
  exact div_le_div_of_nonneg_right (by nlinarith) hδ0.le

private lemma concC3_split [Nontrivial E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β σ δ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hδ0 : 0 < δ) : concC3 E lam β σ δ =
      2 * β + (concA E lam β σ * Real.log (concA E lam β σ) + 1) +
        concA E lam β σ * Real.log ((Module.finrank ℝ E : ℝ) / δ) := by
  have hA := concA_pos E hlam hβ hσ
  have hd : 0 < (Module.finrank ℝ E : ℝ) := zero_lt_one.trans_le (one_le_finrank_real E)
  rw [concC3_def, mul_div_assoc, Real.log_mul hA.ne' (div_pos hd hδ0).ne']; ring

end Constants

private lemma mul_log_add_one_ge_self {x : ℝ} (hx : 0 < x) : x ≤ x * Real.log x + 1 := by
  have h1 : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  rw [one_div, Real.log_inv] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hx.le
  have h3 : x * (x⁻¹ - 1) = 1 - x := by rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one]
  linarith

section MoreConstants
variable (E)

/-- Under $0 < \delta < 1$, $\lambda < 1$, $\beta > 0$, and $\sigma > 0$, $2\beta \le
\mathfrak{c}_3$. -/
theorem two_mul_le_concC3 [Nontrivial E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β σ δ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 * β ≤ concC3 E lam β σ δ := by
  rw [concC3_split E hlam hβ hσ hδ0]
  have hA := concA_pos E hlam hβ hσ
  linarith [mul_log_add_one_ge_self hA, mul_pos hA (log_finrank_div_pos E hδ0 hδ1)]

/-- Under $0 < \delta < 1$, $\lambda < 1$, $\beta > 0$, and $\sigma > 0$, $A \log A + 1 \le
\mathfrak{c}_3$. -/
theorem concA_mul_log_concA_add_one_le_concC3 [Nontrivial E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β σ δ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    concA E lam β σ * Real.log (concA E lam β σ) + 1 ≤ concC3 E lam β σ δ := by
  rw [concC3_split E hlam hβ hσ hδ0]
  linarith [mul_pos (concA_pos E hlam hβ hσ) (log_finrank_div_pos E hδ0 hδ1)]

/-- Under $0 < \delta < 1$, $\lambda < 1$, $\beta > 0$, and $\sigma > 0$, $A \log(d / \delta) \le
\mathfrak{c}_3$. -/
theorem concA_mul_log_finrank_div_le_concC3 [Nontrivial E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β σ δ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hδ0 : 0 < δ) :
    concA E lam β σ * Real.log ((Module.finrank ℝ E : ℝ) / δ) ≤ concC3 E lam β σ δ := by
  rw [concC3_split E hlam hβ hσ hδ0]
  have hA := concA_pos E hlam hβ hσ
  linarith [mul_log_add_one_ge_self hA]

/-- The threshold $\mathfrak{c}_3$ grows at least logarithmically in $1/\delta$: $A \log(1/\delta)
\le \mathfrak{c}_3$ for all $\delta \in (0, 1)$, establishing $\mathfrak{c}_3 =
\Omega(\log(1/\delta))$. -/
theorem concA_mul_log_inv_le_concC3 [Nontrivial E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β σ δ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hδ0 : 0 < δ) :
    concA E lam β σ * Real.log (1 / δ) ≤ concC3 E lam β σ δ := by
  have hA := concA_pos E hlam hβ hσ
  have hlog : Real.log (1 / δ) ≤ Real.log ((Module.finrank ℝ E : ℝ) / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ0)
      (div_le_div_of_nonneg_right (one_le_finrank_real E) hδ0.le)
  exact (mul_le_mul_of_nonneg_left hlog hA.le).trans
    (concA_mul_log_finrank_div_le_concC3 E hlam hβ hσ hδ0)

/-- Uniform $\Omega(\log(1/\delta))$ lower bound on $\mathfrak{c}_3$: there exists a
$\delta$-independent constant $\kappa > 0$ (namely $\kappa = A$) such that $\kappa \log(1/\delta)
\le \mathfrak{c}_3(\delta)$ for all $\delta \in (0, 1)$. -/
theorem concC3_is_omega_log_inv [Nontrivial E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    ∃ κ > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 → κ * Real.log (1 / δ) ≤ concC3 E lam β σ δ :=
  ⟨concA E lam β σ, concA_pos E hlam hβ hσ,
    fun hδ0 _ ↦ concA_mul_log_inv_le_concC3 E hlam hβ hσ hδ0⟩

/-- Under $0 < \delta < 1$, $\lambda < 1$, $\beta > 0$, and $\sigma > 0$, $\mathfrak{c}_3 > 0$. -/
theorem concC3_pos [Nontrivial E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β σ δ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < concC3 E lam β σ δ := by linarith [two_mul_le_concC3 E hlam hβ hσ hδ0 hδ1]

/-- The constant $\mathfrak{c}_4 = \frac{2h\|x_0 - x^*\|_c^2}{\log(d/\delta)} +
\frac{336\beta\zeta_2(\|\cdot\|_c, d)\sigma^2(1 + 2\|x^*\|_c^2 + 4\|x_0 - x^*\|_c^2)} {(1 -
\lambda)^2}$ in the maximal concentration bound under multiplicative noise. -/
noncomputable def concC4 (lam : ℝ≥0) (β h σ : ℝ) (x₀ xStar : E) (δ : ℝ) : ℝ :=
  2 * h * ‖x₀ - xStar‖ ^ 2 / Real.log ((Module.finrank ℝ E : ℝ) / δ) +
    336 * β * zeta2 E * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2) / (1 - (lam : ℝ)) ^ 2

/-- Definitional expansion of `concC4`. -/
theorem concC4_def (lam : ℝ≥0) (β h σ : ℝ) (x₀ xStar : E) (δ : ℝ) : concC4 E lam β h σ x₀ xStar δ =
      2 * h * ‖x₀ - xStar‖ ^ 2 / Real.log ((Module.finrank ℝ E : ℝ) / δ) +
        336 * β * zeta2 E * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2) /
          (1 - (lam : ℝ)) ^ 2 := by rfl

/-- Evaluation formula for `concC4`. -/
@[simp, grind =] theorem concC4_apply (lam : ℝ≥0) (β h σ : ℝ) (x₀ xStar : E) (δ : ℝ) :
    concC4 E lam β h σ x₀ xStar δ =
      2 * h * ‖x₀ - xStar‖ ^ 2 / Real.log ((Module.finrank ℝ E : ℝ) / δ) +
        336 * β * zeta2 E * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2) /
          (1 - (lam : ℝ)) ^ 2 := by rfl

/-- Algebraic relation between `concC4` and `gamma3`: $\mathfrak{c}_4 = \frac{2h\|x_0 -
x^*\|_c^2}{\log(d/\delta)} + \frac{14 \Gamma_3}{(1 - \lambda)^2}$. -/
theorem concC4_eq_add_fourteen_mul_gamma3 (lam : ℝ≥0) (β h σ : ℝ) (x₀ xStar : E) (δ : ℝ) :
    concC4 E lam β h σ x₀ xStar δ =
      2 * h * ‖x₀ - xStar‖ ^ 2 / Real.log ((Module.finrank ℝ E : ℝ) / δ) +
        14 * gamma3 E β σ x₀ xStar / (1 - (lam : ℝ)) ^ 2 := by
  rw [concC4_def, gamma3_def]; ring

/-- For $\lambda < 1$, $\beta > 0$, $h \ge 0$, $\sigma > 0$, and $0 < \delta < 1$, $\mathfrak{c}_4
> 0$. -/
theorem concC4_pos [Nontrivial E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β h σ δ : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (x₀ xStar : E) : 0 < concC4 E lam β h σ x₀ xStar δ := by
  rw [concC4_eq_add_fourteen_mul_gamma3]
  have := log_finrank_div_pos E hδ0 hδ1
  have := gamma3_pos E hβ hσ x₀ xStar
  have := sub_pos.mpr hlam
  positivity

end MoreConstants

/-! ### Good events $A_k$, $B_k$, and $C_k$ -/

/-- The good event $A_k$ controlling the auxiliary iterate error $\|z_k - x^*\|_c^2$: $A_k =
\left\{\|z_k - x^*\|_c^2 \le \frac{h}{k+h}\|x_0 - x^*\|_c^2 +
\frac{6}{(1-\lambda)^2}\frac{\Gamma_3}{k+h}\log\frac{d(k+1)}{\delta}\right\}$. -/
noncomputable def eventA (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) : Set Ω :=
  {ω | ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤ h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
      6 / (1 - (lam : ℝ)) ^ 2 * (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
        Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)}

/-- Definitional expansion of `eventA`. -/
theorem eventA_def (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) : eventA f lam β h σ M x₀ xStar δ k =
      {ω | ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤ h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
          6 / (1 - (lam : ℝ)) ^ 2 * (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
            Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)} := by rfl

/-- Membership characterization for `eventA`. -/
@[simp, grind =] theorem mem_eventA_iff (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) (ω : Ω) : ω ∈ eventA f lam β h σ M x₀ xStar δ k ↔
      ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤ h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
          6 / (1 - (lam : ℝ)) ^ 2 * (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
            Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) := by rfl

/-- The good event $B_k$ controlling the averaged noise $\|\xi_k\|_c^2$: $B_k =
\left\{\|\xi_k\|_c^2 \le \frac{\Gamma_3}{k+h}\log\frac{d(k+1)}{\delta}\right\}$. -/
noncomputable def eventB (β h σ : ℝ) (M : ℕ → Ω → E) (x₀ xStar : E) (δ : ℝ) (k : ℕ) : Set Ω :=
  {ω | ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤ (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
      Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)}

/-- Definitional expansion of `eventB`. -/
theorem eventB_def (β h σ : ℝ) (M : ℕ → Ω → E) (x₀ xStar : E) (δ : ℝ) (k : ℕ) :
    eventB β h σ M x₀ xStar δ k = {ω | ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤
        (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
          Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)} := by rfl

/-- Membership characterization for `eventB`. -/
@[simp, grind =] theorem mem_eventB_iff (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) (ω : Ω) : ω ∈ eventB β h σ M x₀ xStar δ k ↔
      ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤ (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
          Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) := by rfl

/-- The good event $C_k$ controlling the SA iterate error $\|x_k - x^*\|_c^2$: $C_k = \left\{\|x_k
- x^*\|_c^2 \le \frac{2h}{k+h}\|x_0 - x^*\|_c^2 +
\frac{14}{(1-\lambda)^2}\frac{\Gamma_3}{k+h}\log\frac{d(k+1)}{\delta}\right\}$. -/
noncomputable def eventC (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) : Set Ω := {ω | ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤
    2 * h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
      14 / (1 - (lam : ℝ)) ^ 2 * (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
        Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)}

/-- Definitional expansion of `eventC`. -/
theorem eventC_def (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) : eventC f lam β h σ M x₀ xStar δ k =
      {ω | ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤
        2 * h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
          14 / (1 - (lam : ℝ)) ^ 2 * (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
            Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)} := by rfl

/-- Membership characterization for `eventC`. -/
@[simp, grind =] theorem mem_eventC_iff (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) (ω : Ω) : ω ∈ eventC f lam β h σ M x₀ xStar δ k ↔
      ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤ 2 * h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
          14 / (1 - (lam : ℝ)) ^ 2 * (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
            Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) := by rfl

/-- When $f$ is continuous and each $M_k$ is strongly $\mathcal{F}_{k+1}$-measurable, the event
$A_k$ is $\mathcal{F}_k$-measurable. -/
theorem measurableSet_eventA {mΩ : MeasurableSpace Ω} {f : E → E} (hf : Continuous f)
    (lam : ℝ≥0) (β h σ : ℝ) {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hM : ∀ i, StronglyMeasurable[ℱ (i + 1)] (M i)) (x₀ xStar : E) (δ : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (eventA f lam β h σ M x₀ xStar δ k) := by
  have hadp := stronglyAdapted_auxIter hf β h (x₀ := fun _ ↦ x₀) stronglyMeasurable_const hM k
  exact measurableSet_Iic.preimage (((hadp.sub stronglyMeasurable_const).norm.pow 2).measurable)

/-- When each $M_k$ is strongly $\mathcal{F}_{k+1}$-measurable, the event $B_k$ is
$\mathcal{F}_k$-measurable. -/
theorem measurableSet_eventB {mΩ : MeasurableSpace Ω} (β h σ : ℝ)
    {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hM : ∀ i, StronglyMeasurable[ℱ (i + 1)] (M i)) (x₀ xStar : E) (δ : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (eventB β h σ M x₀ xStar δ k) := by
  have hadp := stronglyAdapted_xi β h hM k
  exact measurableSet_Iic.preimage ((hadp.norm.pow 2).measurable)

/-- When $f$ is continuous and each $M_k$ is strongly $\mathcal{F}_{k+1}$-measurable, the event
$C_k$ is $\mathcal{F}_k$-measurable. -/
theorem measurableSet_eventC {mΩ : MeasurableSpace Ω} {f : E → E} (hf : Continuous f)
    (lam : ℝ≥0) (β h σ : ℝ) {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hM : ∀ i, StronglyMeasurable[ℱ (i + 1)] (M i)) (x₀ xStar : E) (δ : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (eventC f lam β h σ M x₀ xStar δ k) := by
  have hadp := stronglyAdapted_saIter hf β h (x₀ := fun _ ↦ x₀) stronglyMeasurable_const hM k
  exact measurableSet_Iic.preimage (((hadp.sub stronglyMeasurable_const).norm.pow 2).measurable)

/-- On the event $C_k$, the error $\|x_k - x^*\|_c^2$ is bounded by $\frac{\mathfrak{c}_4
\log(d(k+1)/\delta)}{k + h}$. -/
theorem norm_saIter_sub_sq_le_concC4_of_mem_eventC [Nontrivial E]
    {f : E → E} {lam : ℝ≥0} {β h σ δ : ℝ} {M : ℕ → Ω → E} {x₀ xStar : E}
    (hh : 0 < h) (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ} {ω : Ω}
    (hω : ω ∈ eventC f lam β h σ M x₀ xStar δ k) : ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤
      concC4 E lam β h σ x₀ xStar δ *
        Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) / ((k : ℝ) + h) := by
  rw [mem_eventC_iff] at hω
  have hkh : 0 < (k : ℝ) + h := by positivity
  have hlog0 : 0 < Real.log ((Module.finrank ℝ E : ℝ) / δ) := log_finrank_div_pos E hδ0 hδ1
  have hlog_le := log_finrank_div_le_log_finrank_mul_add_one_div E hδ0 k
  have hterm1 : 2 * h * ‖x₀ - xStar‖ ^ 2 ≤
      (2 * h * ‖x₀ - xStar‖ ^ 2 / Real.log ((Module.finrank ℝ E : ℝ) / δ)) *
        Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) := by
    calc 2 * h * ‖x₀ - xStar‖ ^ 2
        = (2 * h * ‖x₀ - xStar‖ ^ 2 / Real.log ((Module.finrank ℝ E : ℝ) / δ)) *
            Real.log ((Module.finrank ℝ E : ℝ) / δ) := by rw [div_mul_cancel₀ _ hlog0.ne']
      _ ≤ (2 * h * ‖x₀ - xStar‖ ^ 2 / Real.log ((Module.finrank ℝ E : ℝ) / δ)) *
            Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hterm1_div : 2 * h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 ≤
      (2 * h * ‖x₀ - xStar‖ ^ 2 / Real.log ((Module.finrank ℝ E : ℝ) / δ)) *
        Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) / ((k : ℝ) + h) := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hterm1 hkh.le
  rw [concC4_eq_add_fourteen_mul_gamma3, add_mul, add_div]
  have hterm2_eq : 14 / (1 - (lam : ℝ)) ^ 2 * (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
        Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) =
      14 * gamma3 E β σ x₀ xStar / (1 - (lam : ℝ)) ^ 2 *
        Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) / ((k : ℝ) + h) := by ring
  linarith

/-! ### Lemma 7 (`lemma_conc_1`): Event decomposition and first-failure union bound -/

/-- If $\omega \in A_k \cap B_k$, then $\omega \in C_k$, i.e., $A_k \cap B_k \subseteq C_k$. -/
theorem eventA_inter_eventB_subset_eventC [Nontrivial E]
    {f : E → E} {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β h σ δ : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : ℕ → Ω → E) (x₀ xStar : E) (k : ℕ) :
    eventA f lam β h σ M x₀ xStar δ k ∩ eventB β h σ M x₀ xStar δ k ⊆
      eventC f lam β h σ M x₀ xStar δ k := by
  rintro ω ⟨hA, hB⟩
  rw [mem_eventA_iff] at hA; rw [mem_eventB_iff] at hB; rw [mem_eventC_iff]
  have hsq := norm_saIter_sub_sq_le f β h (fun i ↦ M i ω) x₀ xStar k
  have hlam'_pos : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam
  have hlam'_le_one : 1 - (lam : ℝ) ≤ 1 := by linarith [lam.coe_nonneg]
  have h1_le_inv : 1 ≤ 1 / (1 - (lam : ℝ)) ^ 2 :=
    (one_le_div (sq_pos_of_pos hlam'_pos)).mpr (by nlinarith)
  have hkh : 0 < (k : ℝ) + h := by positivity
  have hγ := gamma3_nonneg E hβ σ x₀ xStar
  have hlog := (log_finrank_mul_add_one_div_pos E hδ0 hδ1 k).le
  let F_k : ℝ := (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
      Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)
  have hfactor : 0 ≤ F_k := mul_nonneg (div_nonneg hγ hkh.le) hlog
  have hcoeff : 2 * (6 / (1 - (lam : ℝ)) ^ 2) + 2 ≤ 14 / (1 - (lam : ℝ)) ^ 2 := by
    have h2 : (2 : ℝ) * 1 ≤ 2 * (1 / (1 - (lam : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left h1_le_inv (by norm_num)
    have h14 : 2 * (6 / (1 - (lam : ℝ)) ^ 2) + 2 * (1 / (1 - (lam : ℝ)) ^ 2) =
        14 / (1 - (lam : ℝ)) ^ 2 := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hfactor
  have hA' : ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤
      h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 + (6 / (1 - (lam : ℝ)) ^ 2) * F_k := by
    dsimp only [F_k]; linarith
  have hB' : ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤ F_k := hB
  have hgoal_eq : 2 * h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
        14 / (1 - (lam : ℝ)) ^ 2 * (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
          Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) =
      2 * (h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2) + (14 / (1 - (lam : ℝ)) ^ 2) * F_k := by
    dsimp only [F_k]; ring
  rw [hgoal_eq]; linarith

/-- Inclusion of bad-event unions: $\bigcup_{k=0}^\infty \overline{C}_k \subseteq
\bigcup_{k=0}^\infty (\overline{A}_k \cup \overline{B}_k)$. -/
theorem lemma_conc_1_part_a_subset [Nontrivial E] {f : E → E} {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β h σ δ : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : ℕ → Ω → E) (x₀ xStar : E) : (⋃ k : ℕ, (eventC f lam β h σ M x₀ xStar δ k)ᶜ) ⊆
      ⋃ k : ℕ, ((eventA f lam β h σ M x₀ xStar δ k)ᶜ ∪ (eventB β h σ M x₀ xStar δ k)ᶜ) := by
  refine Set.iUnion_mono fun k ↦ ?_
  rw [← Set.compl_inter]
  exact Set.compl_subset_compl.mpr
    (eventA_inter_eventB_subset_eventC hlam hβ hh hδ0 hδ1 M x₀ xStar k)

/-- General first-failure decomposition for any sequence of events $E_k$: $\bigcup_{k=0}^\infty
E_k = \bigcup_{k=0}^\infty \left(\left(\bigcap_{i < k} E_i^c\right) \cap E_k\right)$. -/
theorem iUnion_eq_iUnion_first_failure (E_seq : ℕ → Set Ω) :
    (⋃ k : ℕ, E_seq k) = ⋃ k : ℕ, ((⋂ i < k, (E_seq i)ᶜ) ∩ E_seq k) := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  constructor
  · rintro ⟨k, hk⟩
    classical
    have hex : ∃ n, ω ∈ E_seq n := ⟨k, hk⟩
    refine ⟨Nat.find hex, fun i hi ↦ Nat.find_min hex hi, Nat.find_spec hex⟩
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩

/-- First-failure decomposition of the bad-event union: $\bigcup_{k=0}^\infty (\overline{A}_k
\cup \overline{B}_k) = \bigcup_{k=0}^\infty \left(\left(\bigcap_{i < k} (A_i \cap B_i)\right) \cap
(\overline{A}_k \cup \overline{B}_k)\right)$. -/
theorem lemma_conc_1_part_a_eq (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) :
    (⋃ k : ℕ, ((eventA f lam β h σ M x₀ xStar δ k)ᶜ ∪ (eventB β h σ M x₀ xStar δ k)ᶜ)) = ⋃ k : ℕ,
        ((⋂ i < k, (eventA f lam β h σ M x₀ xStar δ i ∩ eventB β h σ M x₀ xStar δ i)) ∩
          ((eventA f lam β h σ M x₀ xStar δ k)ᶜ ∪ (eventB β h σ M x₀ xStar δ k)ᶜ)) := by
  classical
  refine (iUnion_eq_iUnion_first_failure _).trans ?_
  congr 1; ext k ω
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_union, not_or,
    Classical.not_not]

private lemma pairwise_disjoint_first_failure (H : ℕ → Set Ω) :
    Pairwise fun j k : ℕ ↦ Disjoint ((⋂ i < j, H i) ∩ (H j)ᶜ) ((⋂ i < k, H i) ∩ (H k)ᶜ) := by
  intro j k hjk; rw [Set.disjoint_iff]
  rintro ω ⟨⟨hj_all, hj_not⟩, ⟨hk_all, hk_not⟩⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact hj_not (Set.mem_iInter₂.mp hk_all j hlt)
  · exact hk_not (Set.mem_iInter₂.mp hj_all k hgt)

private lemma summable_measureReal_of_subset_first_failure {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {H S : ℕ → Set Ω}
    (hH : ∀ k, MeasurableSet (H k)) (hsub : ∀ k, S k ⊆ (⋂ i < k, H i) ∩ (H k)ᶜ) :
    Summable (fun k : ℕ ↦ μ.real (S k)) := by
  let G : ℕ → Set Ω := fun k ↦ (⋂ i < k, H i) ∩ (H k)ᶜ
  have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦
    (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ hH i).inter (hH k).compl
  have hG_disj := pairwise_disjoint_first_failure H
  have hG_sum : Summable (fun k : ℕ ↦ μ.real (G k)) := by
    refine summable_of_sum_le (c := μ.real Set.univ) (fun _ ↦ measureReal_nonneg) (fun s ↦ ?_)
    have hdisj_s : (s : Set ℕ).PairwiseDisjoint G := fun i _ j _ hij ↦ hG_disj hij
    rw [← measureReal_biUnion_finset hdisj_s (fun i _ ↦ hG_meas i)]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun k ↦ measureReal_mono (hsub k) (measure_ne_top μ _)) hG_sum

private lemma measureReal_iUnion_le_tsum {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Set Ω}
    (hsum : Summable (fun k : ℕ ↦ μ.real (f k))) :
    μ.real (⋃ k : ℕ, f k) ≤ ∑' k : ℕ, μ.real (f k) := by
  have h1 : μ (⋃ k : ℕ, f k) ≤ ENNReal.ofReal (∑' k : ℕ, μ.real (f k)) := by
    calc μ (⋃ k : ℕ, f k)
        ≤ ∑' k : ℕ, μ (f k) := measure_iUnion_le f
      _ = ∑' k : ℕ, ENNReal.ofReal (μ.real (f k)) := by
          congr 1; ext k; exact (ENNReal.ofReal_toReal (measure_ne_top μ (f k))).symm
      _ = ENNReal.ofReal (∑' k : ℕ, μ.real (f k)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum).symm
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h2

private lemma measureReal_biUnion_finset_le_sum {ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

/-- First-failure union bound: $\mathbb{P}\left(\bigcup_{k=0}^\infty
\overline{C}_k\right) \le \sum_{k=0}^\infty \mathbb{P}\left(\left(\bigcap_{i=0}^{k-1} (A_i \cap
B_i)\right) \cap \overline{A}_k\right) + \sum_{k=0}^\infty
\mathbb{P}\left(\left(\bigcap_{i=0}^{k-1} (A_i \cap B_i)\right) \cap \overline{B}_k\right)$. -/
theorem lemma_conc_1_part_b {mΩ : MeasurableSpace Ω} [Nontrivial E]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : E → E} (hf : Continuous f) {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β h σ δ : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hM : ∀ i, StronglyMeasurable[ℱ (i + 1)] (M i)) (x₀ xStar : E) :
    μ.real (⋃ k : ℕ, (eventC f lam β h σ M x₀ xStar δ k)ᶜ) ≤ (∑' k : ℕ,
        μ.real ((⋂ i < k, (eventA f lam β h σ M x₀ xStar δ i ∩ eventB β h σ M x₀ xStar δ i)) ∩
          (eventA f lam β h σ M x₀ xStar δ k)ᶜ)) + (∑' k : ℕ,
        μ.real ((⋂ i < k, (eventA f lam β h σ M x₀ xStar δ i ∩ eventB β h σ M x₀ xStar δ i)) ∩
          (eventB β h σ M x₀ xStar δ k)ᶜ)) := by
  let A := eventA f lam β h σ M x₀ xStar δ
  let B := eventB β h σ M x₀ xStar δ
  let C := eventC f lam β h σ M x₀ xStar δ
  let H : ℕ → Set Ω := fun k ↦ A k ∩ B k
  let F : ℕ → Set Ω := fun k ↦ ⋂ i < k, H i
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    ℱ.le k _ (measurableSet_eventA hf lam β h σ hM x₀ xStar δ k)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    ℱ.le k _ (measurableSet_eventB β h σ hM x₀ xStar δ k)
  have hH_meas : ∀ k, MeasurableSet (H k) := fun k ↦ (hA_meas k).inter (hB_meas k)
  have hsumA : Summable (fun k : ℕ ↦ μ.real (F k ∩ (A k)ᶜ)) :=
    summable_measureReal_of_subset_first_failure hH_meas fun k _ ⟨hF, hAk⟩ ↦
      ⟨hF, fun hHk ↦ hAk hHk.1⟩
  have hsumB : Summable (fun k : ℕ ↦ μ.real (F k ∩ (B k)ᶜ)) :=
    summable_measureReal_of_subset_first_failure hH_meas fun k _ ⟨hF, hBk⟩ ↦
      ⟨hF, fun hHk ↦ hBk hHk.2⟩
  have hsumAB : Summable (fun k : ℕ ↦ μ.real ((F k ∩ (A k)ᶜ) ∪ (F k ∩ (B k)ᶜ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_union_le _ _) (hsumA.add hsumB)
  have hsub : (⋃ k : ℕ, (C k)ᶜ) ⊆ ⋃ k : ℕ, ((F k ∩ (A k)ᶜ) ∪ (F k ∩ (B k)ᶜ)) := by
    refine (lemma_conc_1_part_a_subset hlam hβ hh hδ0 hδ1 M x₀ xStar).trans ?_
    rw [lemma_conc_1_part_a_eq]
    refine Set.iUnion_mono fun k ↦ ?_; rw [Set.inter_union_distrib_left]
  calc μ.real (⋃ k : ℕ, (C k)ᶜ)
      ≤ μ.real (⋃ k : ℕ, ((F k ∩ (A k)ᶜ) ∪ (F k ∩ (B k)ᶜ))) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑' k : ℕ, μ.real ((F k ∩ (A k)ᶜ) ∪ (F k ∩ (B k)ᶜ)) := measureReal_iUnion_le_tsum hsumAB
    _ ≤ ∑' k : ℕ, (μ.real (F k ∩ (A k)ᶜ) + μ.real (F k ∩ (B k)ᶜ)) :=
        Summable.tsum_le_tsum (fun _ ↦ measureReal_union_le _ _) hsumAB (hsumA.add hsumB)
    _ = (∑' k : ℕ, μ.real (F k ∩ (A k)ᶜ)) + (∑' k : ℕ, μ.real (F k ∩ (B k)ᶜ)) :=
        hsumA.tsum_add hsumB

/-! ### Lemma 8 (`lemma_conc_2`): Truncated noise $\widetilde{M}_k$ and inductive step -/

/-- The indicator-truncated noise sequence $\widetilde{M}_k(\omega) = \mathbbm{1}_{C_k}(\omega)
M_k(\omega)$ (written $\widetilde{M}_{k+1} = M_{k+1} \mathbbm{1}_{C_k}$ in the paper's 1-indexed
noise notation). -/
noncomputable def mTilde (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) (ω : Ω) : E :=
  (eventC f lam β h σ M x₀ xStar δ k).indicator (M k) ω

/-- Definitional expansion of `mTilde`. -/
theorem mTilde_def (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) (ω : Ω) : mTilde f lam β h σ M x₀ xStar δ k ω =
      (eventC f lam β h σ M x₀ xStar δ k).indicator (M k) ω := by rfl

/-- Evaluation formula for `mTilde`. -/
@[simp, grind =] theorem mTilde_apply (f : E → E) (lam : ℝ≥0) (β h σ : ℝ) (M : ℕ → Ω → E)
    (x₀ xStar : E) (δ : ℝ) (k : ℕ) (ω : Ω) : mTilde f lam β h σ M x₀ xStar δ k ω =
      (eventC f lam β h σ M x₀ xStar δ k).indicator (M k) ω := by rfl

/-- On the good event $C_k$, $\widetilde{M}_k(\omega) = M_k(\omega)$. -/
theorem mTilde_of_mem_eventC {f : E → E} {lam : ℝ≥0} {β h σ δ : ℝ} {M : ℕ → Ω → E}
    {x₀ xStar : E} {k : ℕ} {ω : Ω} (hω : ω ∈ eventC f lam β h σ M x₀ xStar δ k) :
    mTilde f lam β h σ M x₀ xStar δ k ω = M k ω := Set.indicator_of_mem hω (M k)

/-- Outside the good event $C_k$, $\widetilde{M}_k(\omega) = 0$. -/
theorem mTilde_of_notMem_eventC {f : E → E} {lam : ℝ≥0} {β h σ δ : ℝ} {M : ℕ → Ω → E}
    {x₀ xStar : E} {k : ℕ} {ω : Ω} (hω : ω ∉ eventC f lam β h σ M x₀ xStar δ k) :
    mTilde f lam β h σ M x₀ xStar δ k ω = 0 := Set.indicator_of_notMem hω (M k)

/-- If $f$ is continuous and $M$ is a martingale-difference sequence with respect to
$(\mathcal{F}, \mu)$, then the indicator-truncated noise sequence $\widetilde{M}_k =
\mathbbm{1}_{C_k} M_k$ is also a martingale-difference sequence with respect to $(\mathcal{F},
\mu)$. -/
theorem isMartingaleDifference_mTilde {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} {f : E → E} (hf : Continuous f) (lam : ℝ≥0) (β h σ : ℝ)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (x₀ xStar : E) (δ : ℝ) :
    IsMartingaleDifference (mTilde f lam β h σ M x₀ xStar δ) ℱ μ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [isMartingaleDifference_iff]
  have hC_meas : ∀ k, MeasurableSet[ℱ k] (eventC f lam β h σ M x₀ xStar δ k) := fun k ↦
    measurableSet_eventC hf lam β h σ hM.stronglyMeasurable_succ x₀ xStar δ k
  refine ⟨fun k ↦ (hM.stronglyMeasurable_succ k).indicator (ℱ.mono (Nat.le_succ k) _ (hC_meas k)),
    fun k ↦ (hM.integrable k).indicator (ℱ.le k _ (hC_meas k)), fun k ↦ ?_⟩
  change μ[(eventC f lam β h σ M x₀ xStar δ k).indicator (M k) | ℱ k] =ᵐ[μ] 0
  filter_upwards [condExp_indicator (hM.integrable k) (hC_meas k),
    hM.condExp_ae_eq_zero k] with ω h1 h2
  rw [Pi.zero_apply, h1]
  by_cases hω : ω ∈ eventC f lam β h σ M x₀ xStar δ k
  · rw [Set.indicator_of_mem hω, h2, Pi.zero_apply]
  · rw [Set.indicator_of_notMem hω]

private lemma norm_auxIter_sub_sq_le_of_xi_bound [Nontrivial E]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f) {xStar : E} (hfix : f xStar = xStar)
    {β h δ C : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 ≤ C) (mSeq : ℕ → E) (x₀ : E) (k : ℕ) (hxi_bound : ∀ i < k,
      ‖xi β h mSeq i‖ ^ 2 ≤
        (C / ((i : ℝ) + h)) * Real.log ((Module.finrank ℝ E : ℝ) * ((i : ℝ) + 1) / δ)) :
    ‖auxIter f β h mSeq x₀ k - xStar‖ ^ 2 ≤ h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
        6 / (1 - (lam : ℝ)) ^ 2 * (C / ((k : ℝ) + h)) *
          Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) := by
  let lam' : ℝ := 1 - (lam : ℝ)
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < lam' := sub_pos.mpr hlam_lt
  have hlam'_le_one : lam' ≤ 1 := by dsimp only [lam']; linarith [lam.coe_nonneg]
  have h2_le_lam'β : 2 ≤ lam' * β := (div_le_iff₀' hlam'_pos).mp hβ
  have hβ_pos : 0 < β := by nlinarith
  have hh_pos : 0 < h := by linarith
  have hlam'β_le_h : lam' * β ≤ h := by nlinarith
  have hβ_nonneg : ∀ i < k, 0 ≤ stepsize β h i := fun i _ ↦ stepsize_nonneg hβ_pos.le hh_pos.le i
  have hβ_le_half : ∀ i < k, stepsize β h i ≤ 1 / 2 :=
    fun i _ ↦ stepsize_le_half hβ_pos.le hh_pos hh i
  have hunroll := lemma_drift_unrolled hlam hfix β h mSeq x₀ k hβ_nonneg hβ_le_half
  have hprod_eq : (∏ i ∈ Finset.range k, (1 - lam' * stepsize β h i)) =
      ∏ i ∈ Finset.range k, (1 - (lam' * β) / ((i : ℝ) + h)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [stepsize_def, mul_div_assoc]
  have hterm1 : (∏ i ∈ Finset.range k, (1 - lam' * stepsize β h i)) * ‖x₀ - xStar‖ ^ 2 ≤
      h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 := by
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right
      (lemma_aux1_of_le hh_pos (by linarith) hlam'β_le_h k) (sq_nonneg _)
  let L_k : ℝ := Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)
  have hLk_pos : 0 < L_k := log_finrank_mul_add_one_div_pos E hδ0 hδ1 k
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := zero_lt_one.trans_le (one_le_finrank_real E)
  have hsum_le : ∑ i ∈ Finset.range k, (stepsize β h i * ‖xi β h mSeq i‖ ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) ≤ ∑ i ∈ Finset.range k,
        ((β * C * L_k) / ((i : ℝ) + h) ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' * β) / ((j : ℝ) + h)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hlog_mono : Real.log ((Module.finrank ℝ E : ℝ) * ((i : ℝ) + 1) / δ) ≤ L_k := by
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ0.le)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hi.le) hd_pos.le
    have hih_pos : 0 < (i : ℝ) + h := by positivity
    have hxi_le : ‖xi β h mSeq i‖ ^ 2 ≤ (C / ((i : ℝ) + h)) * L_k :=
      (hxi_bound i hi).trans (mul_le_mul_of_nonneg_left hlog_mono (div_nonneg hC hih_pos.le))
    have hprod_id : ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) =
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' * β) / ((j : ℝ) + h)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [stepsize_def, mul_div_assoc]
    rw [hprod_id]
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' * β) / ((j : ℝ) + h)) := by
      refine Finset.prod_nonneg fun j _ ↦ ?_
      have h1 := stepsize_le_one hh_pos hlam'β_le_h j; rw [stepsize_def] at h1; linarith
    refine mul_le_mul_of_nonneg_right ?_ hprod_nonneg
    calc stepsize β h i * ‖xi β h mSeq i‖ ^ 2
        ≤ stepsize β h i * ((C / ((i : ℝ) + h)) * L_k) :=
          mul_le_mul_of_nonneg_left hxi_le (hβ_nonneg i hi)
      _ = (β * C * L_k) / ((i : ℝ) + h) ^ 2 := by rw [stepsize_def]; field_simp [hih_pos.ne']
  have haux2 := lemma_aux2_sq (φ := lam' * β) (h := h)
    (ε := β * C * L_k) hh_pos (by positivity) h2_le_lam'β hlam'β_le_h k
  have hterm2 : (3 / lam') * ∑ i ∈ Finset.range k, (stepsize β h i * ‖xi β h mSeq i‖ ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) ≤
      6 / lam' ^ 2 * (C / ((k : ℝ) + h)) * L_k := by
    have hle := mul_le_mul_of_nonneg_left (hsum_le.trans haux2) (by positivity : 0 ≤ (3 : ℝ) / lam')
    have hkh : 0 < (k : ℝ) + h := by positivity
    have heq : (3 / lam') * (2 * (β * C * L_k / (lam' * β * ((k : ℝ) + h)))) =
        6 / lam' ^ 2 * (C / ((k : ℝ) + h)) * L_k := by
      field_simp [hlam'_pos.ne', hβ_pos.ne', hkh.ne']; ring
    exact hle.trans_eq heq
  dsimp only [lam', L_k] at hunroll hterm1 hterm2; linarith

/-- Deterministic inclusion for the good events: if $\beta \ge 2/(1 - \lambda)$ and $h \ge
2\beta$, then $\bigcap_{i < k} B_i \subseteq A_k$ for all $k \ge 0$. -/
theorem iInter_eventB_subset_eventA [Nontrivial E]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f) {xStar : E} (hfix : f xStar = xStar)
    {β h σ δ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (M : ℕ → Ω → E) (x₀ : E) (k : ℕ) :
    (⋂ i < k, eventB β h σ M x₀ xStar δ i) ⊆ eventA f lam β h σ M x₀ xStar δ k := by
  intro ω hω
  rw [Set.mem_iInter₂] at hω; rw [mem_eventA_iff]
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam_lt
  have h2_le_lam'β : 2 ≤ (1 - (lam : ℝ)) * β := (div_le_iff₀' hlam'_pos).mp hβ
  have hlam'_le_one : 1 - (lam : ℝ) ≤ 1 := by linarith [lam.coe_nonneg]
  have hβ_pos : 0 < β := by nlinarith
  exact norm_auxIter_sub_sq_le_of_xi_bound hlam hfix hβ hh hδ0 hδ1
    (gamma3_nonneg E hβ_pos.le σ x₀ xStar) (fun i ↦ M i ω) x₀ k fun i hi ↦ hω i hi

/-- Probability-zero failure bound for the auxiliary iterate event:
$\mathbb{P}\left(\left(\bigcap_{i=0}^{k-1} (A_i \cap B_i)\right) \cap \overline{A}_k\right) = 0$. -/
theorem lemma_conc_2_part_a [MeasurableSpace Ω] [Nontrivial E] (μ : Measure Ω)
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f) {xStar : E} (hfix : f xStar = xStar)
    {β h σ δ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (M : ℕ → Ω → E) (x₀ : E) (k : ℕ) :
    μ.real ((⋂ i < k, (eventA f lam β h σ M x₀ xStar δ i ∩ eventB β h σ M x₀ xStar δ i)) ∩
      (eventA f lam β h σ M x₀ xStar δ k)ᶜ) = 0 := by
  have hempty : (⋂ i < k, (eventA f lam β h σ M x₀ xStar δ i ∩ eventB β h σ M x₀ xStar δ i)) ∩
      (eventA f lam β h σ M x₀ xStar δ k)ᶜ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ω ⟨hF, hAk⟩
    have hB : ω ∈ ⋂ i < k, eventB β h σ M x₀ xStar δ i :=
      Set.mem_iInter₂.mpr fun i hi ↦ (Set.mem_iInter₂.mp hF i hi).2
    exact hAk (iInter_eventB_subset_eventA hlam hfix hβ hh hδ0 hδ1 M x₀ k hB)
  rw [hempty, measureReal_empty]

/-- Reduction of the noise-event failure probability to the truncated martingale difference: for all
$k \ge 0$, $\mathbb{P}\left(\left(\bigcap_{i=0}^{k-1} (A_i \cap B_i)\right) \cap
\overline{B}_k\right) \le \mathbb{P}\left(\left\|\sum_{i=0}^{k-1} \beta_i \prod_{j=i+1}^{k-1}
(1 - \beta_j) \widetilde{M}_{i+1}\right\|_c^2 > \frac{\Gamma_3}{k+h}
\log\frac{d(k+1)}{\delta}\right)$. -/
theorem lemma_conc_2_part_b [MeasurableSpace Ω] [Nontrivial E]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : E → E} {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β h σ δ : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : ℕ → Ω → E) (x₀ xStar : E) (k : ℕ) :
    μ.real ((⋂ i < k, (eventA f lam β h σ M x₀ xStar δ i ∩ eventB β h σ M x₀ xStar δ i)) ∩
      (eventB β h σ M x₀ xStar δ k)ᶜ) ≤ μ.real {ω | (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
            Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) <
          ‖xi β h (fun i ↦ mTilde f lam β h σ M x₀ xStar δ i ω) k‖ ^ 2} := by
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro ω ⟨hF, hBk⟩
  rw [Set.mem_compl_iff, mem_eventB_iff, not_le] at hBk
  change (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
      Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) <
    ‖xi β h (fun i ↦ mTilde f lam β h σ M x₀ xStar δ i ω) k‖ ^ 2
  have hxi_eq : xi β h (fun i ↦ mTilde f lam β h σ M x₀ xStar δ i ω) k =
      xi β h (fun i ↦ M i ω) k := by
    rw [xi_eq_sum, xi_eq_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hCi : ω ∈ eventC f lam β h σ M x₀ xStar δ i :=
      eventA_inter_eventB_subset_eventC hlam hβ hh hδ0 hδ1 M x₀ xStar i (Set.mem_iInter₂.mp hF i hi)
    rw [mTilde_of_mem_eventC hCi]
  rw [hxi_eq]; exact hBk

/-! ### Lemma 9 (`lemma_conc_3`): Coordinate-wise Azuma–Hoeffding tail bound -/

private def shiftFiltration {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq i := ℱ (i + 1)
  mono' _ _ hij := ℱ.mono (Nat.succ_le_succ hij)
  le' i := ℱ.le (i + 1)

/-- General coordinate-wise Azuma–Hoeffding tail bound for the averaged noise sequence $\xi_k =
\sum_{i=0}^{k-1} \beta_i \prod_{j=i+1}^{k-1} (1 - \beta_j) N_i$ of any martingale-difference
sequence $N$ satisfying $\|N_i\|_c^2 \le R_i$ almost surely for $i < k$. -/
theorem measureReal_norm_xi_sq_gt_le {mΩ : MeasurableSpace Ω} [Nontrivial E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ → Ω → E} (hN : IsMartingaleDifference N ℱ μ) (β h : ℝ) (k : ℕ)
    (hβ_pos : 0 < β) (hh_pos : 0 < h) (hβh : 2 * β ≤ h) {R : ℕ → ℝ} (hR_pos : ∀ i, 0 < R i)
    (hN_bound : ∀ i < k, ∀ᵐ ω ∂μ, ‖N i ω‖ ^ 2 ≤ R i) {v : ℝ} (hv : 0 < v) :
    μ.real {ω | v < ‖xi β h (fun i ↦ N i ω) k‖ ^ 2} ≤ 2 * (Module.finrank ℝ E : ℝ) *
        Real.exp (-v / (2 * zeta2 E * ∑ i ∈ Finset.range k,
            stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : {ω : Ω | v < ‖xi β h (fun i ↦ N i ω) 0‖ ^ 2} = ∅ := by
      ext ω; simp [not_lt_of_ge hv.le]
    rw [hempty, measureReal_empty]; have := one_le_finrank_real E; positivity
  · let ε : ℝ := Real.sqrt (v / uInfConst E ^ 2)
    have hu_pos : 0 < uInfConst E := uInfConst_pos E
    have hl_pos : 0 < lInfConst E := lInfConst_pos E
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hv (sq_pos_of_pos hu_pos))
    have hε_sq : ε ^ 2 = v / uInfConst E ^ 2 := Real.sq_sqrt (div_nonneg hv.le (sq_nonneg _))
    let Y : Fin (Module.finrank ℝ E) → ℕ → Ω → ℝ :=
      fun q i ω ↦ xiWeight β h k i * coordCLM E q (N i ω)
    have hsub : {ω : Ω | v < ‖xi β h (fun i ↦ N i ω) k‖ ^ 2} ⊆
        ⋃ q ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
          {ω : Ω | ε ≤ |∑ i ∈ Finset.range k, Y q i ω|} := by
      intro ω hω
      obtain ⟨q, hq⟩ := exists_coordCLM_sq_gt_of_norm_sq_gt hv.le hω
      rw [Set.mem_iUnion₂]; refine ⟨q, Finset.mem_univ q, ?_⟩
      change ε ≤ |∑ i ∈ Finset.range k, Y q i ω|
      have hcoord_sum :
          coordCLM E q (xi β h (fun i ↦ N i ω) k) = ∑ i ∈ Finset.range k, Y q i ω := by
        rw [xi_eq_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, ← xiWeight_def]
      rw [← hcoord_sum]
      have hsq_lt : ε ^ 2 < |coordCLM E q (xi β h (fun i ↦ N i ω) k)| ^ 2 := by
        rwa [sq_abs, hε_sq]
      nlinarith [abs_nonneg (coordCLM E q (xi β h (fun i ↦ N i ω) k))]
    have hP_bounds : ∀ i, 0 < ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) ∧
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) ≤ 1 := by
      intro i
      refine ⟨Finset.prod_pos fun j _ ↦ by linarith [stepsize_le_half hβ_pos.le hh_pos hβh j], ?_⟩
      calc ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)
          ≤ ∏ _j ∈ Finset.Ico (i + 1) k, (1 : ℝ) := by
            gcongr with j _
            · intro j _; linarith [stepsize_le_half hβ_pos.le hh_pos hβh j]
            · linarith [stepsize_pos hβ_pos hh_pos j]
        _ = 1 := Finset.prod_const_one
    let b_real : ℕ → ℝ := fun i ↦
      stepsize β h i * Real.sqrt (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
        (lInfConst E)⁻¹ * Real.sqrt (R i)
    have hb_nonneg : ∀ i, 0 ≤ b_real i := fun i ↦ by
      dsimp only [b_real]; have := (stepsize_pos hβ_pos hh_pos i).le; positivity
    let b : ℕ → ℝ≥0 := fun i ↦ ⟨b_real i, hb_nonneg i⟩
    have hb_sq_eq : ∀ i ∈ Finset.range k, (b i : ℝ) ^ 2 = (lInfConst E)⁻¹ ^ 2 *
          (stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i) := by
      intro i _
      have hP_pos := (hP_bounds i).1
      have hRi_pos := hR_pos i
      change b_real i ^ 2 = _; dsimp only [b_real]
      calc (stepsize β h i * Real.sqrt (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
            (lInfConst E)⁻¹ * Real.sqrt (R i)) ^ 2
          = (lInfConst E)⁻¹ ^ 2 * (stepsize β h i ^ 2 *
              Real.sqrt (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) ^ 2 *
              Real.sqrt (R i) ^ 2) := by ring
        _ = (lInfConst E)⁻¹ ^ 2 * (stepsize β h i ^ 2 *
              (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i) := by
            rw [Real.sq_sqrt hP_pos.le, Real.sq_sqrt hRi_pos.le]
    let ℱ' := shiftFiltration ℱ
    have hcoord_azuma : ∀ q : Fin (Module.finrank ℝ E),
        μ.real {ω : Ω | ε ≤ |∑ i ∈ Finset.range k, Y q i ω|} ≤
          2 * Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range k, (b i : ℝ) ^ 2)) := by
      intro q
      have hYq_md : IsMartingaleDifference (Y q) ℱ μ :=
        (isMartingaleDifference_comp_clm hN (coordCLM E q)).smul_deterministic (xiWeight β h k)
      have hadp : StronglyAdapted ℱ' (Y q) := fun i ↦ hYq_md.stronglyMeasurable_succ i
      have hmean0 : ∫ ω, Y q 0 ω ∂μ = 0 := by
        rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hYq_md.condExp_ae_eq_zero 0)]; simp
      have hmean : ∀ i < k - 1, μ[Y q (i + 1) | ℱ' i] =ᵐ[μ] 0 :=
        fun i _ ↦ hYq_md.condExp_ae_eq_zero (i + 1)
      have hbound : ∀ i < k, ∀ᵐ ω ∂μ, |Y q i ω| ≤ (b i : ℝ) := by
        intro i hi
        obtain ⟨hP_pos, hP_le_one⟩ := hP_bounds i
        have hβi_pos := stepsize_pos hβ_pos hh_pos i
        have hxiW_pos : 0 < xiWeight β h k i := by rw [xiWeight_def]; exact mul_pos hβi_pos hP_pos
        have hP_le_sqrt : ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) ≤
            Real.sqrt (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) :=
          Real.le_sqrt_of_sq_le (by nlinarith)
        filter_upwards [hN_bound i hi] with ω hNω
        have hnorm_le : ‖N i ω‖ ≤ Real.sqrt (R i) := Real.le_sqrt_of_sq_le hNω
        dsimp only [Y]; rw [abs_mul, abs_of_pos hxiW_pos]
        change xiWeight β h k i * |coordCLM E q (N i ω)| ≤ b_real i
        dsimp only [b_real]; rw [xiWeight_def]
        have h1 : |coordCLM E q (N i ω)| ≤ (lInfConst E)⁻¹ * Real.sqrt (R i) :=
          (abs_coordCLM_le q (N i ω)).trans
            (mul_le_mul_of_nonneg_left hnorm_le (inv_pos.mpr hl_pos).le)
        have h2 : stepsize β h i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) ≤
            stepsize β h i * Real.sqrt (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) :=
          mul_le_mul_of_nonneg_left hP_le_sqrt hβi_pos.le
        calc (stepsize β h i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
              |coordCLM E q (N i ω)|
            ≤ (stepsize β h i * Real.sqrt (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j))) *
                ((lInfConst E)⁻¹ * Real.sqrt (R i)) :=
              mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
          _ = stepsize β h i * Real.sqrt (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
                (lInfConst E)⁻¹ * Real.sqrt (R i) := by ring
      exact TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
        hadp k hbound hmean0 hmean hε_pos.le
    calc μ.real {ω | v < ‖xi β h (fun i ↦ N i ω) k‖ ^ 2}
        ≤ μ.real (⋃ q ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
            {ω : Ω | ε ≤ |∑ i ∈ Finset.range k, Y q i ω|}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
            μ.real {ω : Ω | ε ≤ |∑ i ∈ Finset.range k, Y q i ω|} :=
          measureReal_biUnion_finset_le_sum _ _
      _ ≤ ∑ _q ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
            2 * Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range k, (b i : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun q _ ↦ hcoord_azuma q
      _ = 2 * (Module.finrank ℝ E : ℝ) * Real.exp (-v / (2 * zeta2 E * ∑ i ∈ Finset.range k,
                stepsize β h i ^ 2 *
                  (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsum_b : ∑ i ∈ Finset.range k, (b i : ℝ) ^ 2 =
              (lInfConst E)⁻¹ ^ 2 * ∑ i ∈ Finset.range k, stepsize β h i ^ 2 *
                  (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl hb_sq_eq
          have hexp_eq : -ε ^ 2 / (2 * ∑ i ∈ Finset.range k, (b i : ℝ) ^ 2) =
              -v / (2 * zeta2 E * ∑ i ∈ Finset.range k, stepsize β h i ^ 2 *
                  (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i) := by
            rw [hsum_b, hε_sq, zeta2_def, inv_pow]; field_simp [hu_pos.ne', hl_pos.ne']
          rw [hexp_eq]; ring

private lemma mul_log_add_one_le_add_of_mul_log_add_one_le
    {A h : ℝ} (hA : 0 < A) (hh : A * Real.log A + 1 ≤ h) (k : ℕ) :
    A * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) + h := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hA)
  rw [Real.log_div hk1.ne' hA.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hA.le
  have hcancel : A * (((k : ℝ) + 1) / A - 1) = (k : ℝ) + 1 - A := by
    rw [mul_sub, mul_div_cancel₀ _ hA.ne', mul_one]
  linarith

private lemma two_mul_finrank_mul_exp_neg_two_log_le [Nontrivial E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) : 2 * (Module.finrank ℝ E : ℝ) *
      Real.exp (-2 * Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)) ≤
      2 * δ / ((k : ℝ) + 1) ^ 2 := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 1 ≤ d := one_le_finrank_real E
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  have harg_pos : 0 < d * ((k : ℝ) + 1) / δ := by positivity
  have hexp : Real.exp (-2 * Real.log (d * ((k : ℝ) + 1) / δ)) =
      δ ^ 2 / (d ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    have h1 : -2 * Real.log (d * ((k : ℝ) + 1) / δ) =
        Real.log ((d * ((k : ℝ) + 1) / δ)⁻¹ ^ 2) := by rw [Real.log_pow, Real.log_inv]; ring
    rw [h1, Real.exp_log (pow_pos (inv_pos.mpr harg_pos) 2), inv_div, div_pow, mul_pow]
  rw [hexp]
  have hsimpl : 2 * d * (δ ^ 2 / (d ^ 2 * ((k : ℝ) + 1) ^ 2)) =
      (2 * δ / ((k : ℝ) + 1) ^ 2) * (δ / d) := by field_simp [hd_pos.ne', hk1_pos.ne']
  rw [hsimpl]
  have hratio : δ / d ≤ 1 := (div_le_one hd_pos).mpr (hδ1.le.trans hd)
  calc (2 * δ / ((k : ℝ) + 1) ^ 2) * (δ / d)
      ≤ (2 * δ / ((k : ℝ) + 1) ^ 2) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 2 * δ / ((k : ℝ) + 1) ^ 2 := mul_one _

private lemma sum_stepsize_sq_mul_prod_le {β h C : ℝ} (hβ : 2 ≤ β) (hh : 2 * β ≤ h)
    (hC : 0 ≤ C) (k : ℕ) : ∑ i ∈ Finset.range k,
        stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * C ≤
      2 * C * stepsize β h k := by
  have hβ_pos : 0 < β := by linarith
  have hh_pos : 0 < h := by linarith
  have hkh_pos : 0 < (k : ℝ) + h := by positivity
  have hrewrite : ∑ i ∈ Finset.range k,
        stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * C =
      ∑ i ∈ Finset.range k, ((β ^ 2 * C) / ((i : ℝ) + h) ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - β / ((j : ℝ) + h)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod : ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) =
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - β / ((j : ℝ) + h)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [stepsize_def]
    rw [hprod, stepsize_def β h i, div_pow]; ring
  rw [hrewrite]
  have haux := lemma_aux2_sq (φ := β) (h := h) (ε := β ^ 2 * C)
    hh_pos (by positivity) hβ (by linarith) k
  have heq : 2 * (β ^ 2 * C / (β * ((k : ℝ) + h))) = 2 * C * stepsize β h k := by
    rw [stepsize_def]; field_simp [hβ_pos.ne', hkh_pos.ne']
  exact haux.trans_eq heq

private lemma measureReal_norm_xi_sq_gt_le_two_mul_div_sq {mΩ : MeasurableSpace Ω} [Nontrivial E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ → Ω → E} (hN : IsMartingaleDifference N ℱ μ) {β h δ : ℝ} (k : ℕ)
    (hβ_pos : 0 < β) (hh_pos : 0 < h) (hβh : 2 * β ≤ h) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {R : ℕ → ℝ} (hR_pos : ∀ i, 0 < R i)
    (hN_bound : ∀ i < k, ∀ᵐ ω ∂μ, ‖N i ω‖ ^ 2 ≤ R i) {v : ℝ} (hv : 0 < v) (hdenom_le : 2 * zeta2 E *
          ∑ i ∈ Finset.range k,
            stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i ≤
        v / (2 * Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ))) :
    μ.real {ω | v < ‖xi β h (fun i ↦ N i ω) k‖ ^ 2} ≤ 2 * δ / ((k : ℝ) + 1) ^ 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : {ω : Ω | v < ‖xi β h (fun i ↦ N i ω) 0‖ ^ 2} = ∅ := by
      ext ω; simp [not_lt_of_ge hv.le]
    rw [hempty, measureReal_empty]; positivity
  · have hazuma := measureReal_norm_xi_sq_gt_le hN β h k hβ_pos hh_pos hβh hR_pos hN_bound hv
    let L_k : ℝ := Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)
    have hLk_pos : 0 < L_k := log_finrank_mul_add_one_div_pos E hδ0 hδ1 k
    have hsum_pos : 0 < ∑ i ∈ Finset.range k,
        stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i := by
      refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.nonempty_range_iff.mpr hk0)
      have hβi := stepsize_pos hβ_pos hh_pos i
      have hP : 0 < ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) :=
        Finset.prod_pos fun j _ ↦ by linarith [stepsize_le_half hβ_pos.le hh_pos hβh j]
      have hRi := hR_pos i; positivity
    have hdenom_pos : 0 < 2 * zeta2 E * ∑ i ∈ Finset.range k,
        stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i := by
      have := zeta2_pos E; positivity
    have hexp_le : -v / (2 * zeta2 E * ∑ i ∈ Finset.range k,
          stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i) ≤
        -2 * L_k := by
      have h1 := div_le_div_of_nonneg_left hv.le hdenom_pos hdenom_le
      have h2 : v / (v / (2 * L_k)) = 2 * L_k := by field_simp [hv.ne', hLk_pos.ne']
      rw [h2] at h1; rw [neg_div]; linarith
    have hstep_exp : 2 * (Module.finrank ℝ E : ℝ) *
          Real.exp (-v / (2 * zeta2 E * ∑ i ∈ Finset.range k,
            stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i)) ≤
        2 * (Module.finrank ℝ E : ℝ) * Real.exp (-2 * L_k) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    exact hazuma.trans (hstep_exp.trans (two_mul_finrank_mul_exp_neg_two_log_le hδ0 hδ1 k))

/-- Coordinate-wise Azuma–Hoeffding tail bound for the truncated martingale difference: under
the multiplicative-noise concentration hypotheses, for all $k \ge 0$,
$\mathbb{P}\left(\left\|\sum_{i=0}^{k-1} \beta_i \prod_{j=i+1}^{k-1} (1 - \beta_j)
\widetilde{M}_{i+1}\right\|_c^2 > \frac{\Gamma_3}{k+h}\log\frac{d(k+1)}{\delta}\right) \le
\frac{2\delta}{(k+1)^2}$. -/
theorem lemma_conc_3 {mΩ : MeasurableSpace Ω} [Nontrivial E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ)
    {β h σ δ : ℝ} (hσ : 0 < σ) (hβ : 4 / (1 - (lam : ℝ)) ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : concC3 E lam β σ δ ≤ h) (x₀ xStar : E)
    (hM_bound : ∀ i, ∀ᵐ ω ∂μ,
      ‖M i ω‖ ^ 2 ≤ σ ^ 2 * (1 + ‖saIter f β h (fun j ↦ M j ω) x₀ i‖ ^ 2)) (k : ℕ) : μ.real {ω |
      (gamma3 E β σ x₀ xStar / ((k : ℝ) + h)) *
          Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) <
        ‖xi β h (fun i ↦ mTilde f lam β h σ M x₀ xStar δ i ω) k‖ ^ 2} ≤
      2 * δ / ((k : ℝ) + 1) ^ 2 := by
  let lam' : ℝ := 1 - (lam : ℝ)
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < lam' := sub_pos.mpr hlam_lt
  have hlam'_le_one : lam' ≤ 1 := by dsimp only [lam']; linarith [lam.coe_nonneg]
  have h4_le_lam'β : 4 ≤ lam' * β := (div_le_iff₀' hlam'_pos).mp hβ
  have h4_le_β : 4 ≤ β := by nlinarith
  have hβ_pos : 0 < β := by linarith
  have h2β_le_h : 2 * β ≤ h := (two_mul_le_concC3 E hlam_lt hβ_pos hσ hδ0 hδ1).trans hh
  have hh_pos : 0 < h := by linarith
  have hkh_pos : 0 < (k : ℝ) + h := by positivity
  let L_k : ℝ := Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)
  have hLk_pos : 0 < L_k := log_finrank_mul_add_one_div_pos E hδ0 hδ1 k
  let Γ₃ : ℝ := gamma3 E β σ x₀ xStar
  have hΓ₃_pos : 0 < Γ₃ := gamma3_pos E hβ_pos hσ x₀ xStar
  let v_k : ℝ := (Γ₃ / ((k : ℝ) + h)) * L_k
  have hvk_pos : 0 < v_k := mul_pos (div_pos hΓ₃_pos hkh_pos) hLk_pos
  let K₀ : ℝ := 1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀]; positivity
  let R : ℕ → ℝ := fun i ↦ σ ^ 2 * (K₀ + 28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) * L_k)
  have hR_pos : ∀ i, 0 < R i := fun i ↦ by
    dsimp only [R]
    have hih : 0 < (i : ℝ) + h := by positivity
    positivity
  have hmTilde_md := isMartingaleDifference_mTilde hlam.2.continuous lam β h σ hM x₀ xStar δ
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := zero_lt_one.trans_le (one_le_finrank_real E)
  have hmTilde_bound : ∀ i < k, ∀ᵐ ω ∂μ, ‖mTilde f lam β h σ M x₀ xStar δ i ω‖ ^ 2 ≤ R i := by
    intro i hi
    filter_upwards [hM_bound i] with ω hMω
    by_cases hCi : ω ∈ eventC f lam β h σ M x₀ xStar δ i
    · rw [mTilde_of_mem_eventC hCi]; rw [mem_eventC_iff] at hCi
      let x_i := saIter f β h (fun j ↦ M j ω) x₀ i
      have hxi_sq : ‖x_i‖ ^ 2 ≤ 2 * ‖x_i - xStar‖ ^ 2 + 2 * ‖xStar‖ ^ 2 := by
        have htri := norm_le_insert' x_i xStar
        nlinarith [norm_nonneg x_i, sq_nonneg (‖x_i - xStar‖ - ‖xStar‖)]
      have hih_pos : 0 < (i : ℝ) + h := by positivity
      have hh_div_le : h / ((i : ℝ) + h) ≤ 1 := by
        rw [div_le_one hih_pos]; linarith [Nat.cast_nonneg (α := ℝ) i]
      have h2h_le : 2 * (2 * h / ((i : ℝ) + h)) * ‖x₀ - xStar‖ ^ 2 ≤ 4 * ‖x₀ - xStar‖ ^ 2 := by
        have : 2 * (2 * h / ((i : ℝ) + h)) = 4 * (h / ((i : ℝ) + h)) := by ring
        rw [this]; nlinarith [sq_nonneg ‖x₀ - xStar‖]
      have hlog_mono : Real.log ((Module.finrank ℝ E : ℝ) * ((i : ℝ) + 1) / δ) ≤ L_k := by
        refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ0.le)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hi.le) hd_pos.le
      have hlog_term : 2 * (14 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) *
            Real.log ((Module.finrank ℝ E : ℝ) * ((i : ℝ) + 1) / δ)) ≤
          28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) * L_k := by
        calc 2 * (14 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) *
              Real.log ((Module.finrank ℝ E : ℝ) * ((i : ℝ) + 1) / δ))
            = (28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h))) *
                Real.log ((Module.finrank ℝ E : ℝ) * ((i : ℝ) + 1) / δ) := by ring
          _ ≤ (28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h))) * L_k :=
              mul_le_mul_of_nonneg_left hlog_mono (by positivity)
      have h1_plus : 1 + ‖x_i‖ ^ 2 ≤ K₀ + 28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) * L_k := by
        dsimp only [K₀, x_i, Γ₃, lam'] at hxi_sq hCi h2h_le hlog_term ⊢; linarith
      exact hMω.trans (mul_le_mul_of_nonneg_left h1_plus (sq_nonneg σ))
    · rw [mTilde_of_notMem_eventC hCi, norm_zero, sq, mul_zero]; exact (hR_pos i).le
  refine measureReal_norm_xi_sq_gt_le_two_mul_div_sq hmTilde_md k hβ_pos hh_pos h2β_le_h
    hδ0 hδ1 hR_pos hmTilde_bound hvk_pos ?_
  have hsum1 := sum_stepsize_sq_mul_prod_le (by linarith : 2 ≤ β) h2β_le_h hK₀_pos.le k
  have hsum2 : ∑ i ∈ Finset.range k,
        stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
          (28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) * L_k) ≤
      56 * β * Γ₃ / (lam' ^ 2 * ((k : ℝ) + h) ^ 2) * L_k := by
    let ε₂ : ℝ := β ^ 2 * 28 * Γ₃ * L_k / lam' ^ 2
    have hε₂_nonneg : 0 ≤ ε₂ := by dsimp only [ε₂]; positivity
    have hrewrite : ∑ i ∈ Finset.range k,
          stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
            (28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) * L_k) = ∑ i ∈ Finset.range k,
          (ε₂ / ((i : ℝ) + h) ^ (3 : ℝ)) * ∏ j ∈ Finset.Ico (i + 1) k, (1 - β / ((j : ℝ) + h)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hih_pos : 0 < (i : ℝ) + h := by positivity
      have hrpow3 : ((i : ℝ) + h) ^ (3 : ℝ) = ((i : ℝ) + h) ^ 2 * ((i : ℝ) + h) := by
        rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.rpow_add_one hih_pos.ne', Real.rpow_two]
      have hprod : ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) =
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - β / ((j : ℝ) + h)) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [stepsize_def]
      rw [hrpow3, hprod, stepsize_def β h i]
      dsimp only [ε₂]; field_simp [hih_pos.ne', hlam'_pos.ne']
    rw [hrewrite]
    have haux := lemma_aux2 (φ := β) (h := h) (ε := ε₂) (e := 3)
      hβ_pos hh_pos hε₂_nonneg (by norm_num) (by linarith) k
      (fun i _ ↦ by simpa only [stepsize_def] using stepsize_le_one hh_pos (by linarith) i)
    have hrpow3_k : ((k : ℝ) + h) ^ (3 : ℝ) = ((k : ℝ) + h) ^ 2 * ((k : ℝ) + h) := by
      rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.rpow_add_one hkh_pos.ne', Real.rpow_two]
    have heq : 2 * ((ε₂ / ((k : ℝ) + h) ^ (3 : ℝ)) / (β / ((k : ℝ) + h))) =
        56 * β * Γ₃ / (lam' ^ 2 * ((k : ℝ) + h) ^ 2) * L_k := by
      rw [hrpow3_k]; dsimp only [ε₂]; field_simp [hβ_pos.ne', hkh_pos.ne', hlam'_pos.ne']; ring
    exact haux.trans_eq heq
  have hsplit_sum : (∑ i ∈ Finset.range k,
        stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * R i) =
      σ ^ 2 * ((∑ i ∈ Finset.range k,
            stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * K₀) +
          (∑ i ∈ Finset.range k,
            stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
              (28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) * L_k))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [R]; ring
  rw [hsplit_sum]
  have hzeta_pos : 0 < zeta2 E := zeta2_pos E
  have hstep1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (sq_nonneg σ))
    (by positivity : 0 ≤ 2 * zeta2 E)
  let A : ℝ := concA E lam β σ
  have hA_pos : 0 < A := concA_pos E hlam_lt hβ_pos hσ
  have hA_log_k1 : A * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) + h :=
    mul_log_add_one_le_add_of_mul_log_add_one_le hA_pos
      ((concA_mul_log_concA_add_one_le_concC3 E hlam_lt hβ_pos hσ hδ0 hδ1).trans hh) k
  have hA_log_dd : A * Real.log ((Module.finrank ℝ E : ℝ) / δ) ≤ (k : ℝ) + h := by
    have h1 := (concA_mul_log_finrank_div_le_concC3 E hlam_lt hβ_pos hσ hδ0).trans hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hLk_split : L_k = Real.log ((Module.finrank ℝ E : ℝ) / δ) + Real.log ((k : ℝ) + 1) := by
    dsimp only [L_k]
    have hdd_pos : 0 < (Module.finrank ℝ E : ℝ) / δ := div_pos hd_pos hδ0
    have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
    rw [show (Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ =
      ((Module.finrank ℝ E : ℝ) / δ) * ((k : ℝ) + 1) by ring,
      Real.log_mul hdd_pos.ne' hk1_pos.ne']
  have hA_Lk : A * L_k ≤ 2 * ((k : ℝ) + h) := by rw [hLk_split, mul_add]; linarith
  have hterm_K₀ : 2 * zeta2 E * (σ ^ 2 * (2 * K₀ * stepsize β h k)) =
      (1 / 3) * (Γ₃ / (2 * ((k : ℝ) + h))) := by
    dsimp only [Γ₃, K₀]; rw [stepsize_def, gamma3_def]; field_simp [hkh_pos.ne']; ring
  have hterm_Lk : 2 * zeta2 E * (σ ^ 2 * (56 * β * Γ₃ / (lam' ^ 2 * ((k : ℝ) + h) ^ 2) * L_k)) =
      ((A * L_k) / (3 * ((k : ℝ) + h))) * (Γ₃ / (2 * ((k : ℝ) + h))) := by
    dsimp only [A, lam']; rw [concA_def]; field_simp [hlam'_pos.ne', hkh_pos.ne']; ring
  have hratio_le : (A * L_k) / (3 * ((k : ℝ) + h)) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hvk_div : v_k / (2 * L_k) = Γ₃ / (2 * ((k : ℝ) + h)) := by
    dsimp only [v_k]; field_simp [hkh_pos.ne', hLk_pos.ne']
  change _ ≤ v_k / (2 * L_k); rw [hvk_div]
  calc 2 * zeta2 E * (σ ^ 2 * ((∑ i ∈ Finset.range k,
              stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * K₀) +
            (∑ i ∈ Finset.range k,
              stepsize β h i ^ 2 * (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
                (28 / lam' ^ 2 * (Γ₃ / ((i : ℝ) + h)) * L_k))))
      ≤ 2 * zeta2 E * (σ ^ 2 * (2 * K₀ * stepsize β h k)) +
          2 * zeta2 E * (σ ^ 2 * (56 * β * Γ₃ / (lam' ^ 2 * ((k : ℝ) + h) ^ 2) * L_k)) := by
        linarith
    _ = (1 / 3 + (A * L_k) / (3 * ((k : ℝ) + h))) * (Γ₃ / (2 * ((k : ℝ) + h))) := by
        rw [hterm_K₀, hterm_Lk]; ring
    _ ≤ (1 / 3 + 2 / 3) * (Γ₃ / (2 * ((k : ℝ) + h))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Γ₃ / (2 * ((k : ℝ) + h)) := by ring

/-! ### Theorem 2 (`thm_conc`) and Theorem 11 (`thm_conc_additive`) -/

private lemma hasSum_two_mul_div_sq (δ : ℝ) :
    HasSum (fun k : ℕ ↦ 2 * δ / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 3 * δ) := by
  have hzeta_shift : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) (Real.pi ^ 2 / 6) := by
    have hz1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at hz1
    exact hz1.congr_fun fun k ↦ by push_cast; rw [inv_pow, one_div]
  have hmul := (hzeta_shift.mul_left (2 * δ)).congr_fun fun k ↦ by rw [inv_pow, ← div_eq_mul_inv]
  convert hmul using 1; ring

private lemma measureReal_forall_ge_of_compl_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E_seq : ℕ → Set Ω} {S : Set Ω} {B : ℝ}
    (hS_meas : MeasurableSet S) (hsub : (⋂ k : ℕ, E_seq k) ⊆ S)
    (hcompl : μ.real (⋃ k : ℕ, (E_seq k)ᶜ) ≤ B) : 1 - B ≤ μ.real S := by
  have hcompl_S : Sᶜ ⊆ ⋃ k : ℕ, (E_seq k)ᶜ := by
    rw [← Set.compl_iInter]; exact Set.compl_subset_compl.mpr hsub
  have hS_compl_le : μ.real Sᶜ ≤ B := (measureReal_mono hcompl_S (measure_ne_top μ _)).trans hcompl
  have hprob : μ.real S + μ.real Sᶜ = 1 :=
    (measureReal_add_measureReal_compl (μ := μ) hS_meas).trans (probReal_univ (μ := μ))
  linarith

/-- Maximal sub-Gaussian concentration bound with explicit constants $\mathfrak{c}_3$ (`concC3`)
and $\mathfrak{c}_4$ (`concC4`): under a $\lambda$-contractive operator $f$, a
martingale-difference noise sequence $M$ satisfying $\|M_k\|_c^2 \le \sigma^2 (1 + \|x_k\|_c^2)$
almost surely, $\beta \ge 4/(1 - \lambda)$, $\delta \in (0, 1)$, and $h \ge \mathfrak{c}_3$, with
probability at least $1 - \frac{\pi^2}{3}\delta$, $\|x_k - x^*\|_c^2 \le \frac{\mathfrak{c}_4
\log(d(k+1)/\delta)}{k + h}$ holds simultaneously for all $k \ge 0$. -/
theorem thm_conc_explicit {mΩ : MeasurableSpace Ω} [Nontrivial E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ)
    {β h σ δ : ℝ} (hσ : 0 < σ) (hβ : 4 / (1 - (lam : ℝ)) ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : concC3 E lam β σ δ ≤ h) (x₀ : E) (hM_bound : ∀ k, ∀ᵐ ω ∂μ,
      ‖M k ω‖ ^ 2 ≤ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2)) :
    1 - Real.pi ^ 2 / 3 * δ ≤ μ.real {ω | ∀ k : ℕ,
        ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ≤
          concC4 E lam β h σ x₀ (hlam.fixedPoint f) δ *
            Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) / ((k : ℝ) + h)} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let xStar : E := hlam.fixedPoint f
  have hfix : f xStar = xStar := hlam.fixedPoint_isFixedPt
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam_lt
  have h4_le_lam'β : 4 ≤ (1 - (lam : ℝ)) * β := (div_le_iff₀' hlam'_pos).mp hβ
  have h2_div_le_β : 2 / (1 - (lam : ℝ)) ≤ β := by rw [div_le_iff₀' hlam'_pos]; linarith
  have hlam'_le_one : 1 - (lam : ℝ) ≤ 1 := by linarith [lam.coe_nonneg]
  have hβ_pos : 0 < β := by nlinarith
  have h2β_le_h : 2 * β ≤ h := (two_mul_le_concC3 E hlam_lt hβ_pos hσ hδ0 hδ1).trans hh
  have hh_pos : 0 < h := by linarith
  let A := eventA f lam β h σ M x₀ xStar δ
  let B := eventB β h σ M x₀ xStar δ
  let C := eventC f lam β h σ M x₀ xStar δ
  have hunion_le : μ.real (⋃ k : ℕ, (C k)ᶜ) ≤ Real.pi ^ 2 / 3 * δ := by
    have h1 := lemma_conc_1_part_b (σ := σ) μ hlam.2.continuous hlam_lt hβ_pos.le hh_pos hδ0 hδ1
      hM.stronglyMeasurable_succ x₀ xStar
    have h2 : (∑' k : ℕ, μ.real ((⋂ i < k, (A i ∩ B i)) ∩ (A k)ᶜ)) = 0 := by
      dsimp only [A, B]
      simp_rw [lemma_conc_2_part_a μ hlam hfix h2_div_le_β h2β_le_h hδ0 hδ1 M x₀]
      exact tsum_zero
    have hsumB : Summable (fun k : ℕ ↦ μ.real ((⋂ i < k, (A i ∩ B i)) ∩ (B k)ᶜ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun k ↦ (lemma_conc_2_part_b μ hlam_lt hβ_pos.le hh_pos hδ0 hδ1 M x₀ xStar k).trans
          (lemma_conc_3 hlam hM hσ hβ hδ0 hδ1 hh x₀ xStar hM_bound k))
        (hasSum_two_mul_div_sq δ).summable
    have h3 : (∑' k : ℕ, μ.real ((⋂ i < k, (A i ∩ B i)) ∩ (B k)ᶜ)) ≤ Real.pi ^ 2 / 3 * δ := by
      rw [← (hasSum_two_mul_div_sq δ).tsum_eq]
      exact Summable.tsum_le_tsum
        (fun k ↦ (lemma_conc_2_part_b μ hlam_lt hβ_pos.le hh_pos hδ0 hδ1 M x₀ xStar k).trans
          (lemma_conc_3 hlam hM hσ hβ hδ0 hδ1 hh x₀ xStar hM_bound k))
        hsumB (hasSum_two_mul_div_sq δ).summable
    linarith
  let S : Set Ω := {ω | ∀ k : ℕ, ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤
      concC4 E lam β h σ x₀ xStar δ *
        Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) / ((k : ℝ) + h)}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋂ k : ℕ, {ω | ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤
          concC4 E lam β h σ x₀ xStar δ *
            Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) / ((k : ℝ) + h)} := by
      ext ω; simp [S]
    rw [hS_eq]
    refine MeasurableSet.iInter fun k ↦ ?_
    have hadp := (stronglyAdapted_saIter hlam.2.continuous β h
      (x₀ := fun _ ↦ x₀) stronglyMeasurable_const hM.stronglyMeasurable_succ k).mono (ℱ.le k)
    exact measurableSet_Iic.preimage (((hadp.sub stronglyMeasurable_const).norm.pow 2).measurable)
  refine measureReal_forall_ge_of_compl_le hS_meas ?_ hunion_le
  intro ω hω k
  exact norm_saIter_sub_sq_le_concC4_of_mem_eventC hh_pos hδ0 hδ1 (Set.mem_iInter.mp hω k)

/-- Sub-Gaussian maximal concentration bound for contractive stochastic approximation under
multiplicative noise. For every $\delta \in (0, 1)$, there exists a threshold $\mathfrak{c}_3 > 0$
(with $\mathfrak{c}_3 \ge A \log(1/\delta)$) such that whenever $h \ge \mathfrak{c}_3$, there
exists $\mathfrak{c}_4 > 0$ such that $\mathbb{P}\left(\forall k \ge 0,\; \|x_k - x^*\|_c^2 \le
\frac{\mathfrak{c}_4 \log(d(k+1)/\delta)}{k + h}\right) \ge 1 - \frac{\pi^2}{3}\delta$. -/
theorem thm_conc {mΩ : MeasurableSpace Ω} [Nontrivial E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ)
    {β σ : ℝ} (hσ : 0 < σ) (hβ : 4 / (1 - (lam : ℝ)) ≤ β)
    (x₀ : E) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₃ > 0, concA E lam β σ * Real.log (1 / δ) ≤ c₃ ∧ ∀ {h : ℝ}, c₃ ≤ h → (∀ k, ∀ᵐ ω ∂μ,
          ‖M k ω‖ ^ 2 ≤ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2)) →
        ∃ c₄ > 0, 1 - Real.pi ^ 2 / 3 * δ ≤ μ.real {ω | ∀ k : ℕ,
              ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ≤
                c₄ * Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) / ((k : ℝ) + h)} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam_lt
  have h4_le_lam'β : 4 ≤ (1 - (lam : ℝ)) * β := (div_le_iff₀' hlam'_pos).mp hβ
  have hlam'_le_one : 1 - (lam : ℝ) ≤ 1 := by linarith [lam.coe_nonneg]
  have hβ_pos : 0 < β := by nlinarith
  refine ⟨concC3 E lam β σ δ, concC3_pos E hlam_lt hβ_pos hσ hδ0 hδ1,
    concA_mul_log_inv_le_concC3 E hlam_lt hβ_pos hσ hδ0, fun {h} hh hM_bound ↦ ?_⟩
  have hh_pos : 0 < h := (concC3_pos E hlam_lt hβ_pos hσ hδ0 hδ1).trans_le hh
  refine ⟨concC4 E lam β h σ x₀ (hlam.fixedPoint f) δ,
    concC4_pos E hlam_lt hβ_pos hh_pos.le hσ hδ0 hδ1 x₀ (hlam.fixedPoint f),
    thm_conc_explicit hlam hM hσ hβ hδ0 hδ1 hh x₀ hM_bound⟩

/-! ### Additive-noise maximal concentration bound (Appendix C.2, Theorem 11) -/

/-- The positive constant $\mathfrak{c}_6 = 2 h \|x_0 - x^*\|_c^2 + 1 > 0$ for the additive-noise
concentration bound. -/
noncomputable def concC6 (h : ℝ) (x₀ xStar : E) : ℝ := 2 * h * ‖x₀ - xStar‖ ^ 2 + 1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Definitional expansion of `concC6`. -/
theorem concC6_def (h : ℝ) (x₀ xStar : E) : concC6 h x₀ xStar = 2 * h * ‖x₀ - xStar‖ ^ 2 + 1 := by
  rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Evaluation formula for `concC6`. -/
@[simp, grind =] theorem concC6_apply (h : ℝ) (x₀ xStar : E) :
    concC6 h x₀ xStar = 2 * h * ‖x₀ - xStar‖ ^ 2 + 1 := by rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For $h \ge 0$, $\mathfrak{c}_6 > 0$. -/
theorem concC6_pos {h : ℝ} (hh : 0 ≤ h) (x₀ xStar : E) : 0 < concC6 h x₀ xStar := by
  rw [concC6_def]; positivity

section AdditiveConstants
variable (E)

/-- The constant $\mathfrak{c}_7 = 112 \sigma^2 \zeta_2(\|\cdot\|_c, d) \beta / (1 - \lambda)^2$
in the additive-noise concentration bound. -/
noncomputable def concC7 (lam : ℝ≥0) (β σ : ℝ) : ℝ :=
  112 * σ ^ 2 * zeta2 E * β / (1 - (lam : ℝ)) ^ 2

/-- Definitional expansion of `concC7`. -/
theorem concC7_def (lam : ℝ≥0) (β σ : ℝ) :
    concC7 E lam β σ = 112 * σ ^ 2 * zeta2 E * β / (1 - (lam : ℝ)) ^ 2 := by rfl

/-- Evaluation formula for `concC7`. -/
@[simp, grind =] theorem concC7_apply (lam : ℝ≥0) (β σ : ℝ) :
    concC7 E lam β σ = 112 * σ ^ 2 * zeta2 E * β / (1 - (lam : ℝ)) ^ 2 := by rfl

/-- For $\lambda < 1$, $\beta > 0$, and $\sigma > 0$, $\mathfrak{c}_7 > 0$. -/
theorem concC7_pos {lam : ℝ≥0} (hlam : (lam : ℝ) < 1) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    0 < concC7 E lam β σ := by
  rw [concC7_def]; have := zeta2_pos E; have := sub_pos.mpr hlam; positivity

/-- The good event $G_k$ for the additive-noise concentration proof: $G_k = \left\{\|\xi_k\|_c^2
\le 8 \sigma^2 \zeta_2(\|\cdot\|_c, d) \beta_k \log\frac{d(k+1)}{\delta}\right\}$. -/
noncomputable def eventG (β h σ : ℝ) (M : ℕ → Ω → E) (δ : ℝ) (k : ℕ) : Set Ω :=
  {ω | ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤ 8 * σ ^ 2 * zeta2 E * stepsize β h k *
      Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)}

/-- Definitional expansion of `eventG`. -/
theorem eventG_def (β h σ : ℝ) (M : ℕ → Ω → E) (δ : ℝ) (k : ℕ) : eventG E β h σ M δ k =
      {ω | ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤ 8 * σ ^ 2 * zeta2 E * stepsize β h k *
          Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)} := by rfl

/-- Membership characterization for `eventG`. -/
@[simp, grind =] theorem mem_eventG_iff (β h σ : ℝ) (M : ℕ → Ω → E) (δ : ℝ) (k : ℕ) (ω : Ω) :
    ω ∈ eventG E β h σ M δ k ↔ ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤
        8 * σ ^ 2 * zeta2 E * stepsize β h k *
          Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ) := by rfl

end AdditiveConstants

/-- Tail bound for the additive-noise good event $G_k$: if $\|M_i\|_c^2 \le \sigma^2$ almost
surely, $\beta \ge 2$, and $h \ge 2\beta$, then $\mathbb{P}(\overline{G}_k) \le
\frac{2\delta}{(k+1)^2}$. -/
theorem measureReal_compl_eventG_le {mΩ : MeasurableSpace Ω} [Nontrivial E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ)
    {β h σ δ : ℝ} (hσ : 0 < σ) (hβ : 2 ≤ β) (hh : 2 * β ≤ h)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM_bound : ∀ i, ∀ᵐ ω ∂μ, ‖M i ω‖ ^ 2 ≤ σ ^ 2) (k : ℕ) :
    μ.real (eventG E β h σ M δ k)ᶜ ≤ 2 * δ / ((k : ℝ) + 1) ^ 2 := by
  have hβ_pos : 0 < β := by linarith
  have hh_pos : 0 < h := by linarith
  have hβk_pos : 0 < stepsize β h k := stepsize_pos hβ_pos hh_pos k
  have hzeta_pos : 0 < zeta2 E := zeta2_pos E
  let L_k : ℝ := Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)
  have hLk_pos : 0 < L_k := log_finrank_mul_add_one_div_pos E hδ0 hδ1 k
  let v_k : ℝ := 8 * σ ^ 2 * zeta2 E * stepsize β h k * L_k
  have hvk_pos : 0 < v_k := by dsimp only [v_k]; positivity
  have hcompl_eq : (eventG E β h σ M δ k)ᶜ = {ω | v_k < ‖xi β h (fun i ↦ M i ω) k‖ ^ 2} := by
    ext ω; simp [eventG_def, v_k, L_k]
  rw [hcompl_eq]
  refine measureReal_norm_xi_sq_gt_le_two_mul_div_sq hM k hβ_pos hh_pos hh hδ0 hδ1
    (R := fun _ ↦ σ ^ 2) (fun _ ↦ sq_pos_of_pos hσ) (fun i _ ↦ hM_bound i) hvk_pos ?_
  have h1 := mul_le_mul_of_nonneg_left
    (sum_stepsize_sq_mul_prod_le hβ hh (sq_nonneg σ) k) (by positivity : 0 ≤ 2 * zeta2 E)
  have h2 : 2 * zeta2 E * (2 * σ ^ 2 * stepsize β h k) = v_k / (2 * L_k) := by
    dsimp only [v_k]; field_simp [hLk_pos.ne']; ring
  exact h1.trans_eq h2

/-- Sharp explicit additive-noise maximal concentration bound: under a $\lambda$-contractive
operator $f$, an almost-surely bounded martingale-difference noise sequence $\|M_k\|_c^2 \le
\sigma^2$, $\beta \ge 2/(1 - \lambda)$, $h \ge 2\beta$, and $\delta \in (0, 1)$, with probability
at least $1 - \frac{\pi^2}{3}\delta$, $\|x_k - x^*\|_c^2 \le \frac{2 h \|x_0 - x^*\|_c^2 +
\mathfrak{c}_7 \log(d(k+1)/\delta)}{k + h}$ holds simultaneously for all $k \ge 0$. -/
theorem thm_conc_additive_explicit {mΩ : MeasurableSpace Ω} [Nontrivial E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ)
    {β h σ δ : ℝ} (hσ : 0 < σ) (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM_bound : ∀ k, ∀ᵐ ω ∂μ, ‖M k ω‖ ^ 2 ≤ σ ^ 2) (x₀ : E) :
    1 - Real.pi ^ 2 / 3 * δ ≤ μ.real {ω | ∀ k : ℕ,
        ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ≤
          (2 * h * ‖x₀ - hlam.fixedPoint f‖ ^ 2 + concC7 E lam β σ *
              Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)) / ((k : ℝ) + h)} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let xStar : E := hlam.fixedPoint f
  have hfix : f xStar = xStar := hlam.fixedPoint_isFixedPt
  let lam' : ℝ := 1 - (lam : ℝ)
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < lam' := sub_pos.mpr hlam_lt
  have hlam'_le_one : lam' ≤ 1 := by dsimp only [lam']; linarith [lam.coe_nonneg]
  have h2_le_lam'β : 2 ≤ lam' * β := (div_le_iff₀' hlam'_pos).mp hβ
  have h2_le_β : 2 ≤ β := by nlinarith
  have hβ_pos : 0 < β := by linarith
  have hh_pos : 0 < h := by linarith
  let G := eventG E β h σ M δ
  have hunion_le : μ.real (⋃ k : ℕ, (G k)ᶜ) ≤ Real.pi ^ 2 / 3 * δ := by
    have hsumG : Summable (fun k : ℕ ↦ μ.real (G k)ᶜ) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (measureReal_compl_eventG_le hM hσ h2_le_β hh hδ0 hδ1 hM_bound)
        (hasSum_two_mul_div_sq δ).summable
    refine (measureReal_iUnion_le_tsum hsumG).trans ?_
    rw [← (hasSum_two_mul_div_sq δ).tsum_eq]
    exact Summable.tsum_le_tsum (measureReal_compl_eventG_le hM hσ h2_le_β hh hδ0 hδ1 hM_bound)
      hsumG (hasSum_two_mul_div_sq δ).summable
  let S : Set Ω := {ω | ∀ k : ℕ, ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤
      (2 * h * ‖x₀ - xStar‖ ^ 2 + concC7 E lam β σ *
          Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)) / ((k : ℝ) + h)}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋂ k : ℕ, {ω | ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ≤
          (2 * h * ‖x₀ - xStar‖ ^ 2 + concC7 E lam β σ *
              Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)) / ((k : ℝ) + h)} := by
      ext ω; simp [S]
    rw [hS_eq]
    refine MeasurableSet.iInter fun k ↦ ?_
    have hadp := (stronglyAdapted_saIter hlam.2.continuous β h
      (x₀ := fun _ ↦ x₀) stronglyMeasurable_const hM.stronglyMeasurable_succ k).mono (ℱ.le k)
    exact measurableSet_Iic.preimage (((hadp.sub stronglyMeasurable_const).norm.pow 2).measurable)
  refine measureReal_forall_ge_of_compl_le hS_meas ?_ hunion_le
  intro ω hω k
  have hzeta_pos : 0 < zeta2 E := zeta2_pos E
  have hzk_le := norm_auxIter_sub_sq_le_of_xi_bound hlam hfix hβ hh hδ0 hδ1
    (by positivity : 0 ≤ 8 * σ ^ 2 * zeta2 E * β) (fun i ↦ M i ω) x₀ k fun i _ ↦ by
      have hGi := Set.mem_iInter.mp hω i
      rw [mem_eventG_iff, stepsize_def] at hGi
      exact hGi.trans_eq (by ring)
  let L_k : ℝ := Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)
  have hLk_pos : 0 < L_k := log_finrank_mul_add_one_div_pos E hδ0 hδ1 k
  have hkh_pos : 0 < (k : ℝ) + h := by positivity
  have hGk := Set.mem_iInter.mp hω k
  rw [mem_eventG_iff] at hGk
  have h1_le_inv_lam'_sq : 1 ≤ 1 / lam' ^ 2 :=
    (one_le_div (sq_pos_of_pos hlam'_pos)).mpr (by nlinarith)
  have hxi_k_le : 2 * ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤
      16 * σ ^ 2 * zeta2 E * β / lam' ^ 2 * L_k / ((k : ℝ) + h) := by
    have h1 : 2 * ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ≤
        (16 * σ ^ 2 * zeta2 E * β * L_k / ((k : ℝ) + h)) * 1 := by
      have : 2 * (8 * σ ^ 2 * zeta2 E * stepsize β h k * L_k) =
          (16 * σ ^ 2 * zeta2 E * β * L_k / ((k : ℝ) + h)) * 1 := by rw [stepsize_def]; ring
      dsimp only [L_k] at hGk this ⊢; linarith
    have h2 : (16 * σ ^ 2 * zeta2 E * β * L_k / ((k : ℝ) + h)) * 1 ≤
        (16 * σ ^ 2 * zeta2 E * β * L_k / ((k : ℝ) + h)) * (1 / lam' ^ 2) :=
      mul_le_mul_of_nonneg_left h1_le_inv_lam'_sq (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  have hsq := norm_saIter_sub_sq_le f β h (fun i ↦ M i ω) x₀ xStar k
  have hcomb : 2 * (h / ((k : ℝ) + h) * ‖x₀ - xStar‖ ^ 2 +
        6 / lam' ^ 2 * ((8 * σ ^ 2 * zeta2 E * β) / ((k : ℝ) + h)) * L_k) +
      16 * σ ^ 2 * zeta2 E * β / lam' ^ 2 * L_k / ((k : ℝ) + h) =
    (2 * h * ‖x₀ - xStar‖ ^ 2 + concC7 E lam β σ * L_k) / ((k : ℝ) + h) := by
    rw [concC7_def]; dsimp only [lam']; ring
  dsimp only [lam', L_k] at hzk_le hxi_k_le hcomb; linarith

/-- Maximal sub-Gaussian concentration bound under additive almost-surely bounded noise. There
exist $\delta$-independent constants $\mathfrak{c}_6, \mathfrak{c}_7 > 0$ such that for all
$\delta \in (0, 1)$, $\mathbb{P}\left(\forall k \ge 0,\; \|x_k - x^*\|_c^2 \le
\frac{\mathfrak{c}_6 + \mathfrak{c}_7 \log(d(k+1)/\delta)}{k + h}\right) \ge 1 -
\frac{\pi^2}{3}\delta$. -/
theorem thm_conc_additive {mΩ : MeasurableSpace Ω} [Nontrivial E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ)
    {β h σ : ℝ} (hσ : 0 < σ) (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h)
    (hM_bound : ∀ k, ∀ᵐ ω ∂μ, ‖M k ω‖ ^ 2 ≤ σ ^ 2) (x₀ : E) :
    ∃ c₆ > 0, ∃ c₇ > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 → 1 - Real.pi ^ 2 / 3 * δ ≤ μ.real {ω | ∀ k : ℕ,
          ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ≤
            (c₆ + c₇ * Real.log ((Module.finrank ℝ E : ℝ) * ((k : ℝ) + 1) / δ)) /
              ((k : ℝ) + h)} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam_lt
  have h2_le_lam'β : 2 ≤ (1 - (lam : ℝ)) * β := (div_le_iff₀' hlam'_pos).mp hβ
  have hlam'_le_one : 1 - (lam : ℝ) ≤ 1 := by linarith [lam.coe_nonneg]
  have hβ_pos : 0 < β := by nlinarith
  have hh_pos : 0 < h := by linarith
  refine ⟨concC6 h x₀ (hlam.fixedPoint f), concC6_pos hh_pos.le x₀ (hlam.fixedPoint f),
    concC7 E lam β σ, concC7_pos E hlam_lt hβ_pos hσ, fun {δ} hδ0 hδ1 ↦ ?_⟩
  refine (thm_conc_additive_explicit hlam hM hσ hβ hh hδ0 hδ1 hM_bound x₀).trans
    (measureReal_mono (fun ω hω k ↦ (hω k).trans ?_) (measure_ne_top μ _))
  have hkh_pos : 0 < (k : ℝ) + h := by positivity
  refine div_le_div_of_nonneg_right ?_ hkh_pos.le
  rw [concC6_def]; linarith

end Papers.arxiv_2607_17595
