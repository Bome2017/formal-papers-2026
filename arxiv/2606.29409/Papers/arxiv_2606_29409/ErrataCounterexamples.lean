module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Meromorphic.Basic
public import Papers.arxiv_2606_29409.Defs
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Counterexamples for Source Discrepancies in Appendix A

Formalizes standard-Lean-axioms counterexamples for four literal typographical discrepancies in
Appendix A of `main.tex`:

1. `main.tex:341` (`\eqref{gci}`): literal integrand uses $\theta(z q a_1^{-1} b_2 b_3; q)$
   instead of $\theta(z q a_1^{-1} b_2^{-1} b_3^{-1}; q)$.
2. `main.tex:350` (`\eqref{gcig}`): allowing $f$ merely meromorphic on
   $\mathbb{C} \setminus \{0\}$ (rather than holomorphic there) violates the integral identity.
3. `main.tex:374` (`\eqref{threetermiden}`): printed RHS $\theta(a x^\pm + b c^\pm; p)$ fails
   under both additive readings of the $+$ sign.
4. `main.tex:381` (`\eqref{lhs}`): writing $\theta(q a_i^{-1} b_j^{-1}; q^2)_\infty$ instead of
   $(q a_i^{-1} b_j^{-1}; q^2)_\infty$ introduces an extra non-unit factor in $(0, 1)$.

## Main declarations

* `Papers.arxiv_2606_29409.errataWitness_nonvacuous`: non-vacuity and non-resonance witness.
* `Papers.arxiv_2606_29409.erratum1_literal_gci_ne_gasperRHS`: refutes literal `L341`.
* `Papers.arxiv_2606_29409.erratum2_gcig_meromorphic_counterexample`: refutes literal `L350`.
* `Papers.arxiv_2606_29409.erratum3_literal_threetermiden_ne`: refutes literal `L374`.
* `Papers.arxiv_2606_29409.erratum4_literal_l381_ne_repaired`: refutes literal `L381`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Metric Set TauCeti TauCeti.Contour
open scoped Real

/-! ### Witness parameters and literal Appendix A expressions -/

/-- Shared nome witness $q = 2^{-27}$ used in the Appendix A counterexamples. -/
noncomputable def errataWitnessQ : ℂ := (2 : ℂ)⁻¹ ^ 27
theorem errataWitnessQ_def : errataWitnessQ = (2 : ℂ)⁻¹ ^ 27 := by rw [errataWitnessQ]

/-- Shared parameter tuple $a = (1/4, 1/8, 1/16)$ for the Appendix A counterexamples. -/
noncomputable def errataWitnessA : Fin 3 → ℂ := ![1 / 4, 1 / 8, 1 / 16]
theorem errataWitnessA_def : errataWitnessA = ![1 / 4, 1 / 8, 1 / 16] := by rw [errataWitnessA]

/-- Shared parameter tuple $b = (1/32, 1/64, 1/128)$ for the Appendix A counterexamples. -/
noncomputable def errataWitnessB : Fin 3 → ℂ := ![1 / 32, 1 / 64, 1 / 128]
theorem errataWitnessB_def : errataWitnessB = ![1 / 32, 1 / 64, 1 / 128] := by rw [errataWitnessB]

/-- Literal integrand printed at `main.tex:341` (`\eqref{gci}`). -/
noncomputable def literalGciIntegrand (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  (qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q *
      qTheta q (z * q * (a 0)⁻¹ * b 1 * b 2)) /
    (qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
      qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q)
theorem literalGciIntegrand_def (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) :
    literalGciIntegrand q a b z = (qPochhammerInf (z * q * (b 0)⁻¹) q *
        qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q * qTheta q (z * q * (a 0)⁻¹ * b 1 * b 2)) /
      (qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
        qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q) := by
  rw [literalGciIntegrand]

/-- Meromorphic quasi-periodic function on $\mathbb{C} \setminus \{0\}$ vanishing at $a_0^{-1}$
and $a_1^{-1}$, witnessing the missing holomorphy hypothesis at `main.tex:350`. -/
noncomputable def erratum2PoleFn (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  qTheta q (z * a 0) * qTheta q (z * a 1) * qTheta q (q * (b 0)⁻¹ * z) *
    qTheta q (q * (b 1)⁻¹ * z) / qTheta q (a 0 * a 1 * b 2 * z)
theorem erratum2PoleFn_def (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) : erratum2PoleFn q a b z =
    qTheta q (z * a 0) * qTheta q (z * a 1) * qTheta q (q * (b 0)⁻¹ * z) *
      qTheta q (q * (b 1)⁻¹ * z) / qTheta q (a 0 * a 1 * b 2 * z) := by rw [erratum2PoleFn]

/-- Left-hand side of `\eqref{threetermiden}` at `main.tex:374`. -/
noncomputable def threeTermLHS (p a b c x : ℂ) : ℂ :=
  qTheta p (b * x) * qTheta p (b / x) * qTheta p (a * c) * qTheta p (a / c) +
    (a / c) * qTheta p (c * x) * qTheta p (c / x) * qTheta p (b * a) * qTheta p (b / a)
theorem threeTermLHS_def (p a b c x : ℂ) : threeTermLHS p a b c x =
    qTheta p (b * x) * qTheta p (b / x) * qTheta p (a * c) * qTheta p (a / c) +
      (a / c) * qTheta p (c * x) * qTheta p (c / x) * qTheta p (b * a) * qTheta p (b / a) := by
  rw [threeTermLHS]

/-- First literal additive reading of `\theta(ax^\pm + bc^\pm; p)` at `main.tex:374`. -/
noncomputable def literalThreeTermRHSAddProd (p a b c x : ℂ) : ℂ :=
  qTheta p (a * x) * qTheta p (a / x) + qTheta p (b * c) * qTheta p (b / c)
theorem literalThreeTermRHSAddProd_def (p a b c x : ℂ) : literalThreeTermRHSAddProd p a b c x =
    qTheta p (a * x) * qTheta p (a / x) + qTheta p (b * c) * qTheta p (b / c) := by
  rw [literalThreeTermRHSAddProd]

/-- Second literal additive reading of `\theta(ax^\pm + bc^\pm; p)` at `main.tex:374`. -/
noncomputable def literalThreeTermRHSAddArg (p a b c x : ℂ) : ℂ :=
  qTheta p (a * x + b * c) * qTheta p (a / x + b / c)
theorem literalThreeTermRHSAddArg_def (p a b c x : ℂ) : literalThreeTermRHSAddArg p a b c x =
    qTheta p (a * x + b * c) * qTheta p (a / x + b / c) := by rw [literalThreeTermRHSAddArg]

/-- Literal expression printed at `main.tex:381`. -/
noncomputable def literalL381RHS (q : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  (qTheta (q ^ 2) q / qPochhammerInf q q) * ∏ i : Fin 3, ∏ j : Fin 3,
    qTheta (q ^ 2) (q * (a i)⁻¹ * (b j)⁻¹) / qPochhammerInf (a i * b j) (q ^ 2)
theorem literalL381RHS_def (q : ℂ) (a b : Fin 3 → ℂ) : literalL381RHS q a b =
    (qTheta (q ^ 2) q / qPochhammerInf q q) * ∏ i : Fin 3, ∏ j : Fin 3,
      qTheta (q ^ 2) (q * (a i)⁻¹ * (b j)⁻¹) / qPochhammerInf (a i * b j) (q ^ 2) := by
  rw [literalL381RHS]

/-- Repaired value of `\eqref{lhs}` at `main.tex:381`. -/
noncomputable def repairedL381RHS (q : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  (qTheta (q ^ 2) q / qPochhammerInf q q) * mainRHS q a b
theorem repairedL381RHS_def (q : ℂ) (a b : Fin 3 → ℂ) : repairedL381RHS q a b =
    (qTheta (q ^ 2) q / qPochhammerInf q q) * mainRHS q a b := by rw [repairedL381RHS]

/-! ### Private analytic and algebraic helpers -/

private lemma witnessQ_norm : ‖errataWitnessQ‖ = 2⁻¹ ^ 27 := by rw [errataWitnessQ_def]; norm_num
private lemma witnessQ_le : ‖errataWitnessQ‖ ≤ 2⁻¹ ^ 27 := witnessQ_norm.le
private lemma witnessQ_ne : errataWitnessQ ≠ 0 := by rw [errataWitnessQ_def]; norm_num
private lemma witnessQ_lt1 : ‖errataWitnessQ‖ < 1 := by rw [witnessQ_norm]; norm_num
private lemma witnessQ2_norm : ‖errataWitnessQ ^ 2‖ = 2⁻¹ ^ 54 := by
  rw [norm_pow, witnessQ_norm]; norm_num
private lemma witnessA_ne (i : Fin 3) : errataWitnessA i ≠ 0 := by
  rw [errataWitnessA_def]; fin_cases i <;> norm_num
private lemma witnessB_ne (i : Fin 3) : errataWitnessB i ≠ 0 := by
  rw [errataWitnessB_def]; fin_cases i <;> norm_num
private lemma norm_witnessA_le (i : Fin 3) : ‖errataWitnessA i‖ ≤ 1 / 4 := by
  rw [errataWitnessA_def]; fin_cases i <;> norm_num
private lemma norm_witnessB_le (j : Fin 3) : ‖errataWitnessB j‖ ≤ 1 / 32 := by
  rw [errataWitnessB_def]; fin_cases j <;> norm_num
private lemma sphere_ne_zero {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : z ≠ 0 :=
  fun h ↦ by subst h; simp at hz
private lemma witness_qp_ne {w : ℂ} (hw : ‖w‖ < 1) : qPochhammerInf w errataWitnessQ ≠ 0 :=
  qPochhammerInf_ne_zero_of_norm_lt_one witnessQ_lt1 hw
private lemma witness_qp_zmul_ne {z c : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hc : ‖c‖ < 1) :
    qPochhammerInf (z * c) errataWitnessQ ≠ 0 :=
  witness_qp_ne (by simpa [mem_sphere_zero_iff_norm.mp hz] using hc)
private lemma qp_za_ne {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (i : Fin 3) :
    qPochhammerInf (z * errataWitnessA i) errataWitnessQ ≠ 0 :=
  witness_qp_zmul_ne hz ((norm_witnessA_le i).trans_lt (by norm_num))
private lemma qp_bz_ne {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (j : Fin 3) :
    qPochhammerInf (errataWitnessB j * z⁻¹) errataWitnessQ ≠ 0 :=
  witness_qp_ne (by
    simpa [mem_sphere_zero_iff_norm.mp hz] using (norm_witnessB_le j).trans_lt (by norm_num))

private lemma norm_tprod_sub_one_le {r w : ℂ} {M : ℝ} (hr : ‖r‖ ≤ 1 / 2)
    (hM : 4 * (‖r‖ * ‖w‖) ≤ M) (hM1 : M ≤ 1 / 2) :
    ‖(∏' n : ℕ, (1 - r ^ (n + 1) * w)) - 1‖ ≤ M := by
  set y := ‖r‖ * ‖w‖ / (1 - ‖r‖)
  have hy0 : 0 ≤ y := div_nonneg (by positivity) (by linarith)
  have hy_le : y ≤ 2 * (‖r‖ * ‖w‖) := (div_le_iff₀ (by linarith)).mpr
    (by nlinarith [mul_nonneg (norm_nonneg r) (norm_nonneg w)])
  have h2 : 1 / (1 - y) - 1 ≤ 2 * y := by
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  exact (norm_tprod_one_sub_pow_mul_sub_one_le (hr.trans_lt (by norm_num)) w).trans
    ((sub_le_sub_right (Real.exp_bound_div_one_sub_of_interval hy0 (by linarith)) 1).trans
      (by linarith))

private lemma norm_qp_sub {r w : ℂ} {B C : ℝ} (hr : ‖r‖ ≤ 2⁻¹ ^ 27) (hw : ‖w‖ ≤ B)
    (hB : B ≤ 1 / 2) (hC : B + 2⁻¹ ^ 25 ≤ C) : ‖qPochhammerInf w r - 1‖ ≤ C := by
  have hT := norm_tprod_sub_one_le (hr.trans (by norm_num))
    (show 4 * (‖r‖ * ‖w‖) ≤ 2⁻¹ ^ 26 by nlinarith [norm_nonneg r, norm_nonneg w]) (by norm_num)
  have h1w : ‖1 - w‖ ≤ 1 + B := by linarith [norm_sub_le (1 : ℂ) w, norm_one (α := ℂ)]
  rw [show qPochhammerInf w r - 1 = (1 - w) * (∏' n : ℕ, (1 - r ^ (n + 1) * w) - 1) - w by
    rw [qPochhammerInf_def]; ring]
  linarith [norm_sub_le ((1 - w) * (∏' n : ℕ, (1 - r ^ (n + 1) * w) - 1)) w,
    norm_mul_le (1 - w) (∏' n : ℕ, (1 - r ^ (n + 1) * w) - 1),
    mul_le_mul h1w hT (norm_nonneg _) (by linarith [norm_nonneg w])]

private lemma norm_qp_inv {r w : ℂ} {B C : ℝ} (hr : ‖r‖ ≤ 2⁻¹ ^ 27) (hw : ‖w‖ ≤ B)
    (hB : B ≤ 1 / 2) (hC : (B + 2⁻¹ ^ 25) / (1 - (B + 2⁻¹ ^ 25)) ≤ C) :
    ‖(qPochhammerInf w r)⁻¹ - 1‖ ≤ C := by
  have hnum : ‖1 - qPochhammerInf w r‖ ≤ B + 2⁻¹ ^ 25 :=
    norm_sub_rev (1 : ℂ) _ ▸ norm_qp_sub hr hw hB le_rfl
  have hlow : 1 - (B + 2⁻¹ ^ 25) ≤ ‖qPochhammerInf w r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - qPochhammerInf w r)
    rw [sub_sub_cancel, norm_one] at this; linarith
  rw [show (qPochhammerInf w r)⁻¹ - 1 = (1 - qPochhammerInf w r) / qPochhammerInf w r by
    field_simp [norm_pos_iff.mp (by linarith)], norm_div]
  exact (div_le_div₀ (by linarith [norm_nonneg w]) hnum (by linarith) hlow).trans hC

private lemma qp_sub_tiny {r w : ℂ} (hr : ‖r‖ ≤ 2⁻¹ ^ 27) (hw : ‖w‖ ≤ 2⁻¹ ^ 12) :
    ‖qPochhammerInf w r - 1‖ ≤ 1 / 1000 := norm_qp_sub hr hw (by norm_num) (by norm_num)
private lemma qp_inv_tiny {r w : ℂ} (hr : ‖r‖ ≤ 2⁻¹ ^ 27) (hw : ‖w‖ ≤ 2⁻¹ ^ 12) :
    ‖(qPochhammerInf w r)⁻¹ - 1‖ ≤ 1 / 1000 := norm_qp_inv hr hw (by norm_num) (by norm_num)
private lemma qp_inv_small {r w : ℂ} (hr : ‖r‖ ≤ 2⁻¹ ^ 27) (hw : ‖w‖ ≤ 1 / 64) :
    ‖(qPochhammerInf w r)⁻¹ - 1‖ ≤ 1 / 50 := norm_qp_inv hr hw (by norm_num) (by norm_num)
private lemma qp_inv_med {r w : ℂ} (hr : ‖r‖ ≤ 2⁻¹ ^ 27) (hw : ‖w‖ ≤ 1 / 16) :
    ‖(qPochhammerInf w r)⁻¹ - 1‖ ≤ 1 / 12 := norm_qp_inv hr hw (by norm_num) (by norm_num)

private lemma norm_mul_sub_one_le {x y : ℂ} {dx dy : ℝ}
    (hx : ‖x - 1‖ ≤ dx) (hy : ‖y - 1‖ ≤ dy) : ‖x * y - 1‖ ≤ (1 + dx) * (1 + dy) - 1 := by
  rw [show x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) by ring]
  linarith [norm_add_le ((x - 1) * (y - 1) + (x - 1)) (y - 1),
    norm_add_le ((x - 1) * (y - 1)) (x - 1), norm_mul_le (x - 1) (y - 1),
    mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)]

private lemma norm_fin3_prod_sub_one_le {f : Fin 3 → ℂ} {a : ℝ} (hf : ∀ i, ‖f i - 1‖ ≤ a - 1) :
    ‖∏ i : Fin 3, f i - 1‖ ≤ a ^ 3 - 1 := by
  rw [Fin.prod_univ_three]
  exact (norm_mul_sub_one_le (norm_mul_sub_one_le (hf 0) (hf 1)) (hf 2)).trans_eq (by ring)

private lemma norm_prod8_sub_one_le {x1 x2 x3 x4 x5 x6 x7 x8 : ℂ}
    (d1 d2 d3 d4 d5 d6 d7 d8 B : ℝ) (h1 : ‖x1 - 1‖ ≤ d1) (h2 : ‖x2 - 1‖ ≤ d2)
    (h3 : ‖x3 - 1‖ ≤ d3) (h4 : ‖x4 - 1‖ ≤ d4) (h5 : ‖x5 - 1‖ ≤ d5) (h6 : ‖x6 - 1‖ ≤ d6)
    (h7 : ‖x7 - 1‖ ≤ d7) (h8 : ‖x8 - 1‖ ≤ d8) (hB : (1 + d1) * (1 + d2) * (1 + d3) *
      (1 + d4) * (1 + d5) * (1 + d6) * (1 + d7) * (1 + d8) - 1 ≤ B) :
    ‖x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 - 1‖ ≤ B := by
  have h := norm_mul_sub_one_le (norm_mul_sub_one_le (norm_mul_sub_one_le (norm_mul_sub_one_le
    (norm_mul_sub_one_le (norm_mul_sub_one_le (norm_mul_sub_one_le h1 h2) h3) h4) h5) h6) h7) h8
  simp only [add_sub_cancel] at h; exact h.trans hB

private lemma norm_prod5_sub_one_le {x1 x2 x3 x4 x5 : ℂ} (d B : ℝ) (h1 : ‖x1 - 1‖ ≤ d)
    (h2 : ‖x2 - 1‖ ≤ d) (h3 : ‖x3 - 1‖ ≤ d) (h4 : ‖x4 - 1‖ ≤ d) (h5 : ‖x5 - 1‖ ≤ d)
    (hB : (1 + d) ^ 5 - 1 ≤ B) : ‖x1 * x2 * x3 * x4 * x5 - 1‖ ≤ B := by
  simpa only [mul_one] using norm_prod8_sub_one_le (x6 := 1) (x7 := 1) (x8 := 1) d d d d d 0 0 0 B
    h1 h2 h3 h4 h5 (by simp) (by simp) (by simp) (by linear_combination hB)

private lemma re_ge_of_norm_sub_one_le {z : ℂ} {ε : ℝ} (h : ‖z - 1‖ ≤ ε) : 1 - ε ≤ z.re := by
  have hre := (Complex.re_le_norm _).trans (norm_sub_rev (1 : ℂ) z ▸ h)
  simp only [Complex.sub_re, Complex.one_re] at hre; linarith
private lemma re_pos_of_norm_sub_one_le {z : ℂ} (ε : ℝ) (hε : ε < 1)
    (h : ‖z - 1‖ ≤ ε) : 0 < z.re := by linarith [re_ge_of_norm_sub_one_le h]

private lemma trace_circleOne : Cycle.trace (circleCycle 0 1) = sphere (0 : ℂ) 1 := by
  simp [Cycle.trace_circleCycle]
private lemma zero_not_mem_circleOne : (0 : ℂ) ∉ Cycle.trace (circleCycle 0 1) := by
  rw [trace_circleOne]; simp

private lemma norm_contourIntegral_circleOne_le {g : ℂ → ℂ} {B : ℝ}
    (hB : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ ≤ B) : ‖contourIntegral (circleCycle 0 1) g‖ ≤ B := by
  rw [contourIntegral_circleCycle, show (∮ z in C(0, 1), (2 * Real.pi * Complex.I * z)⁻¹ * g z) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), z⁻¹ * g z from by
    rw [smul_eq_mul, ← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr zero_le_one fun _ _ ↦ by simp only [mul_inv_rev]; ring]
  simpa only [one_mul] using circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    zero_le_one fun z hz ↦ by
      rw [norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp hz, inv_one, one_mul]; exact hB z hz

private lemma contourIntegral_circleOne_zpow (k : ℤ) :
    contourIntegral (circleCycle 0 1) (fun z ↦ z ^ k) = if k = 0 then 1 else 0 := by
  rw [contourIntegral_circleCycle, show (∮ z in C(0, 1), (2 * Real.pi * Complex.I * z)⁻¹ * z ^ k) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(0, 1), (z - 0) ^ (k - 1) from by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    simp only [sub_zero, mul_inv_rev, show (k - 1 : ℤ) = -1 + k by ring,
      zpow_add₀ (sphere_ne_zero hz), zpow_neg_one]; ring]
  split_ifs with hk
  · subst hk; simp only [zero_sub, zpow_neg_one, circleIntegral.integral_sub_center_inv 0
      one_ne_zero]; field_simp [Real.pi_ne_zero, I_ne_zero]
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 1, mul_zero]

private lemma contourIntegral_circleOne_const (c : ℂ) :
    contourIntegral (circleCycle 0 1) (fun _ ↦ c) = c := by
  simpa using (contourIntegral_const_mul (circleCycle 0 1) c (fun z ↦ z ^ (0 : ℤ))).trans
    (by rw [contourIntegral_circleOne_zpow 0]; simp)

private lemma ne_zpow_of_norm_bounds {x r : ℂ} (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1)
    (hx0 : ‖r‖ < ‖x‖) (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ < ‖r‖⁻¹) (k : ℤ) : x ≠ r ^ k := by
  intro h; have hn := congrArg norm h; rw [norm_zpow] at hn
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · linarith [zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega : k ≤ -1), zpow_neg_one ‖r‖]
  · exact hx1 (by simpa using hn)
  · have h1 := zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega : (1 : ℤ) ≤ k)
    rw [zpow_one] at h1; linarith

private lemma neg_real_ne_pos_real_zpow {r x : ℝ} (hr : 0 < r) (hx : x < 0) (k : ℤ) :
    (x : ℂ) ≠ (r : ℂ) ^ k := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, ← Complex.ofReal_zpow] at hre; linarith [zpow_pos hr k]

private lemma cont_qp {g : ℂ → ℂ} (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    ContinuousOn (fun z ↦ qPochhammerInf (g z) errataWitnessQ) (sphere (0 : ℂ) 1) :=
  (continuous_qPochhammerInf_left witnessQ_lt1).continuousOn.comp hg (Set.mapsTo_univ _ _)
private lemma cont_th_right {c : ℂ} (hc : c ≠ 0) :
    ContinuousOn (fun z ↦ qTheta errataWitnessQ (z * c)) (sphere (0 : ℂ) 1) :=
  (TauCeti.differentiableOn_qTheta witnessQ_lt1).continuousOn.comp
    (continuousOn_id.fun_mul continuousOn_const) fun _ hz ↦ mul_ne_zero (sphere_ne_zero hz) hc
private lemma cont_th_left {c : ℂ} (hc : c ≠ 0) :
    ContinuousOn (fun z ↦ qTheta errataWitnessQ (c * z)) (sphere (0 : ℂ) 1) := by
  simpa only [mul_comm c] using cont_th_right hc
private lemma cont_mul_inv (c : ℂ) : ContinuousOn (fun z ↦ c * z⁻¹) (sphere (0 : ℂ) 1) :=
  continuousOn_const.fun_mul (continuousOn_inv₀.mono fun _ hz ↦ sphere_ne_zero hz)

/-! ### 1. Standing non-vacuity witness -/

/-- Joint non-vacuity and non-resonance witness showing that `(errataWitnessQ, errataWitnessA,
errataWitnessB, circleCycle 0 1)` satisfies all standing hypotheses of `\eqref{gci}`,
`\eqref{gcig}`, and `\eqref{mainintegral}`. -/
theorem errataWitness_nonvacuous :
    errataWitnessQ ≠ 0 ∧ ‖errataWitnessQ‖ < 1 ∧
      (∀ i, errataWitnessA i ≠ 0) ∧ (∀ i, errataWitnessB i ≠ 0) ∧
      (∏ i : Fin 3, errataWitnessA i * errataWitnessB i = errataWitnessQ) ∧
      SeparatesPoles errataWitnessQ errataWitnessA errataWitnessB (circleCycle 0 1) ∧
      (∀ i j : Fin 3, ∀ k : ℤ, errataWitnessA i * errataWitnessB j ≠ errataWitnessQ ^ k) ∧
      (∀ k : ℤ, errataWitnessA 0 * (errataWitnessA 1)⁻¹ ≠ errataWitnessQ ^ k) := by
  refine ⟨witnessQ_ne, witnessQ_lt1, witnessA_ne, witnessB_ne, by
      rw [Fin.prod_univ_three, errataWitnessA_def, errataWitnessB_def, errataWitnessQ_def]
      norm_num,
    separatesPoles_circleCycle_one witnessQ_ne witnessQ_lt1
      (fun i ↦ ⟨witnessA_ne i, (norm_witnessA_le i).trans_lt (by norm_num)⟩)
      (fun j ↦ (norm_witnessB_le j).trans_lt (by norm_num)), ?_, ?_⟩
  · intro i j k; refine ne_zpow_of_norm_bounds (by rw [witnessQ_norm]; norm_num) witnessQ_lt1
      ?_ ?_ ?_ k <;> (try rw [witnessQ_norm]) <;>
      (rw [errataWitnessA_def, errataWitnessB_def]; fin_cases i <;> fin_cases j <;> norm_num)
  · intro k; refine ne_zpow_of_norm_bounds (by rw [witnessQ_norm]; norm_num) witnessQ_lt1
      ?_ ?_ ?_ k <;> (try rw [witnessQ_norm]) <;> (rw [errataWitnessA_def]; norm_num)

/-! ### 2. Erratum 1 (`main.tex:341`, `\eqref{gci}`) -/

/-- The corrected Gasper right-hand side has real part at least `4 / 5` (hence strictly positive)
at the witness parameters. -/
theorem erratum1_gasperRHS_re_pos :
    (4 / 5 : ℝ) ≤ (gasperRHS errataWitnessQ errataWitnessA errataWitnessB).re := by
  have hnorm : ‖gasperRHS errataWitnessQ errataWitnessA errataWitnessB - 1‖ ≤ 1 / 5 := by
    rw [gasperRHS_def, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]
    refine (norm_mul_sub_one_le (dx := 1 / 100) (dy := 1 / 8) ?_ ?_).trans (by norm_num)
    · refine norm_prod5_sub_one_le (1 / 1000) (1 / 100) ?_ ?_ ?_ ?_ ?_ (by norm_num) <;>
        exact qp_sub_tiny witnessQ_le (by
          simp only [norm_mul, norm_inv, errataWitnessQ_def, errataWitnessA_def,
            errataWitnessB_def]; norm_num)
    · refine norm_prod5_sub_one_le (1 / 50) (1 / 8) (qp_inv_small witnessQ_le
        (by rw [witnessQ_norm]; norm_num)) ?_ ?_ ?_ ?_ (by norm_num) <;>
        exact qp_inv_small witnessQ_le (by
          simp only [norm_mul, errataWitnessA_def, errataWitnessB_def]; norm_num)
  exact (by norm_num : (4 / 5 : ℝ) ≤ 1 - 1 / 5).trans (re_ge_of_norm_sub_one_le hnorm)

private lemma literalGciIntegrand_continuousOn :
    ContinuousOn (literalGciIntegrand errataWitnessQ errataWitnessA errataWitnessB)
      (sphere (0 : ℂ) 1) := by
  rw [show literalGciIntegrand errataWitnessQ errataWitnessA errataWitnessB = _ from
    funext fun z ↦ literalGciIntegrand_def _ _ _ z]
  have hc := mul_ne_zero (mul_ne_zero (mul_ne_zero witnessQ_ne (inv_ne_zero (witnessA_ne 0)))
    (witnessB_ne 1)) (witnessB_ne 2)
  refine (((cont_qp (by fun_prop)).fun_mul (cont_qp ((cont_mul_inv _).fun_mul
    continuousOn_const))).fun_mul (by simpa only [mul_assoc] using cont_th_right hc)).div
    ((((cont_qp (by fun_prop)).fun_mul (cont_qp (by fun_prop))).fun_mul
      (cont_qp (cont_mul_inv _))).fun_mul (cont_qp (cont_mul_inv _))) fun z hz ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero (qp_za_ne hz 1) (qp_za_ne hz 2))
      (qp_bz_ne hz 1)) (qp_bz_ne hz 2)

private lemma literalGciIntegrand_approx {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖literalGciIntegrand errataWitnessQ errataWitnessA errataWitnessB z -
      ((-383 : ℂ) + (3 / 16 : ℂ) * z + (-2048 : ℂ) * z⁻¹)‖ ≤ 260 := by
  set q := errataWitnessQ; set a := errataWitnessA; set b := errataWitnessB
  have hz1 := mem_sphere_zero_iff_norm.mp hz; have hz0 := sphere_ne_zero hz
  let w := z * q * (a 0)⁻¹ * b 1 * b 2
  have hqw : qPochhammerInf (q * w⁻¹) q =
      (1 - 2048 * z⁻¹) * qPochhammerInf (q * (q * w⁻¹)) q := by
    rw [qPochhammerInf_eq_mul_shift witnessQ_lt1 (q * w⁻¹), mul_comm (q * w⁻¹) q]; congr 2
    simp only [w, q, a, b, errataWitnessQ_def, errataWitnessA_def, errataWitnessB_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz0, show ((2 : ℂ)⁻¹ ^ 27) ≠ 0 by norm_num]; norm_num
  have h1sub (i : Fin 3) (hi : ‖a i‖ ≤ 1 / 8) : 7 / 8 ≤ ‖1 - z * a i‖ ∧ 1 - z * a i ≠ 0 := by
    have := norm_sub_norm_le (1 : ℂ) (z * a i); rw [norm_one, norm_mul, hz1, one_mul] at this
    exact ⟨by linarith, norm_pos_iff.mp (by linarith)⟩
  obtain ⟨h1a1, h1a1_ne⟩ := h1sub 1 (by simp only [a, errataWitnessA_def]; norm_num)
  obtain ⟨h1a2, h1a2_ne⟩ := h1sub 2 (by simp only [a, errataWitnessA_def]; norm_num)
  set f1 := qPochhammerInf (z * q * (b 0)⁻¹) q; set f2 := qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q
  set f3 := qPochhammerInf w q; set f4 := qPochhammerInf (q * (q * w⁻¹)) q
  set x5 := qPochhammerInf (z * a 1 * q) q; set x6 := qPochhammerInf (z * a 2 * q) q
  set x7 := qPochhammerInf (b 1 * z⁻¹) q; set x8 := qPochhammerInf (b 2 * z⁻¹) q
  let P := 1 - 2048 * z⁻¹; let Q := (1 - z * a 1)⁻¹ * (1 - z * a 2)⁻¹
  let Q0 := 1 + (3 / 16 : ℂ) * z; let F := f1 * f2 * f3 * f4 * x5⁻¹ * x6⁻¹ * x7⁻¹ * x8⁻¹
  have hF : ‖F - 1‖ ≤ 1 / 20 := by
    refine norm_prod8_sub_one_le _ _ _ _ _ _ _ _ (1 / 20) (qp_sub_tiny witnessQ_le ?_)
      (qp_sub_tiny witnessQ_le ?_) (qp_sub_tiny witnessQ_le ?_) (qp_sub_tiny witnessQ_le ?_)
      (qp_inv_tiny witnessQ_le ?_) (qp_inv_tiny witnessQ_le ?_) (qp_inv_small witnessQ_le ?_)
      (qp_inv_small witnessQ_le ?_) (by norm_num) <;>
    · simp only [w, q, a, b, norm_mul, norm_inv, hz1, errataWitnessQ_def, errataWitnessA_def,
        errataWitnessB_def]; norm_num
  have hfactor : literalGciIntegrand q a b z = P * Q * F := by
    have hql : ‖q‖ < 1 := witnessQ_lt1
    have hx (i : Fin 3) : qPochhammerInf (z * a i * q) q ≠ 0 := by
      rw [mul_assoc]; exact witness_qp_zmul_ne hz
        (by rw [norm_mul, witnessQ_norm]; nlinarith [norm_witnessA_le i, norm_nonneg (a i)])
    rw [literalGciIntegrand_def, qTheta_eq_qPochhammerInf_mul hql w, hqw,
      qPochhammerInf_eq_mul_shift hql (z * a 1), qPochhammerInf_eq_mul_shift hql (z * a 2)]
    change f1 * f2 * (f3 * (P * f4)) /
      ((1 - z * a 1) * x5 * ((1 - z * a 2) * x6) * x7 * x8) = P * Q * F
    dsimp only [Q, F]; field_simp [h1a1_ne, h1a2_ne, show x5 ≠ 0 from hx 1,
      show x6 ≠ 0 from hx 2, show x7 ≠ 0 from qp_bz_ne hz 1, show x8 ≠ 0 from qp_bz_ne hz 2]
  have hP : ‖P‖ ≤ 2049 :=
    (norm_sub_le _ _).trans (by rw [norm_one, norm_mul, norm_inv, hz1]; norm_num)
  have hQ : ‖Q‖ ≤ 64 / 49 := by
    simpa only [Q, norm_mul, norm_inv] using (mul_le_mul (inv_anti₀ (by norm_num) h1a1)
      (inv_anti₀ (by norm_num) h1a2) (by positivity) (by norm_num)).trans (by norm_num)
  have hQ0 : ‖Q - Q0‖ ≤ 1 / 24 := by
    rw [show Q - Q0 = ((7 / 256 : ℂ) * z ^ 2 - (3 / 2048 : ℂ) * z ^ 3) * Q by
      dsimp only [Q, Q0]; field_simp [h1a1_ne, h1a2_ne]
      simp only [a, errataWitnessA_def, Matrix.cons_val_one, Matrix.cons_val]; ring]
    exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_sub_le _ _).trans
      (by simp [hz1]; norm_num) : _ ≤ (1 / 32 : ℝ)) hQ (norm_nonneg _)
      (by norm_num))).trans (by norm_num)
  rw [show (-383 : ℂ) + (3 / 16 : ℂ) * z + (-2048 : ℂ) * z⁻¹ = P * Q0 by
    dsimp only [P, Q0]; field_simp [hz0]; norm_num; ring,
    hfactor, show P * Q * F - P * Q0 = P * Q * (F - 1) + P * (Q - Q0) by ring]
  linarith [norm_add_le (P * Q * (F - 1)) (P * (Q - Q0)),
    (norm_mul_le (P * Q) (F - 1)).trans (mul_le_mul ((norm_mul_le P Q).trans
      (mul_le_mul hP hQ (norm_nonneg _) (by norm_num))) hF (norm_nonneg _) (by norm_num)),
    (norm_mul_le P (Q - Q0)).trans (mul_le_mul hP hQ0 (norm_nonneg _) (by norm_num))]

/-- The contour integral of the literal `main.tex:341` integrand over the unit circle has strictly
negative real part (close to `-383`). -/
theorem erratum1_literalGci_re_neg :
    (contourIntegral (circleCycle 0 1)
      (literalGciIntegrand errataWitnessQ errataWitnessA errataWitnessB)).re < 0 := by
  have hc1 : ContinuousOn (fun z : ℂ ↦ (-383 : ℂ) + (3 / 16 : ℂ) * z)
      (Cycle.trace (circleCycle 0 1)) := continuousOn_const.fun_add (by fun_prop)
  have hc2 : ContinuousOn (fun z : ℂ ↦ (-2048 : ℂ) * z⁻¹)
      (Cycle.trace (circleCycle 0 1)) := trace_circleOne ▸ cont_mul_inv (-2048)
  have hmain : contourIntegral (circleCycle 0 1)
      (fun z ↦ (-383 : ℂ) + (3 / 16 : ℂ) * z + (-2048 : ℂ) * z⁻¹) = -383 := by
    rw [contourIntegral_add zero_not_mem_circleOne hc1 hc2,
      contourIntegral_add zero_not_mem_circleOne continuousOn_const (by fun_prop),
      contourIntegral_const_mul, contourIntegral_const_mul, contourIntegral_circleOne_const,
      show (fun z : ℂ ↦ z) = (· ^ (1 : ℤ)) from funext fun _ ↦ (zpow_one _).symm,
      show Inv.inv = (· ^ (-1 : ℤ)) from funext fun _ ↦ (zpow_neg_one _).symm,
      contourIntegral_circleOne_zpow 1, contourIntegral_circleOne_zpow (-1)]; norm_num
  have hre : (contourIntegral (circleCycle 0 1) (literalGciIntegrand errataWitnessQ
      errataWitnessA errataWitnessB) - (-383)).re ≤ 260 :=
    (Complex.re_le_norm _).trans (by
      rw [← hmain, ← contourIntegral_sub zero_not_mem_circleOne
        (trace_circleOne ▸ literalGciIntegrand_continuousOn) (hc1.fun_add hc2)]
      exact norm_contourIntegral_circleOne_le fun _ hz ↦ literalGciIntegrand_approx hz)
  simp only [Complex.sub_re, Complex.neg_re] at hre
  linarith [show ((383 : ℂ)).re = 383 by norm_num]

/-- Erratum 1 (`main.tex:341`, `\eqref{gci}`): the literal integrand disagrees with `gasperRHS`
on the standing non-vacuous unit-circle parameters. -/
theorem erratum1_literal_gci_ne_gasperRHS :
    contourIntegral (circleCycle 0 1)
        (literalGciIntegrand errataWitnessQ errataWitnessA errataWitnessB) ≠
      gasperRHS errataWitnessQ errataWitnessA errataWitnessB := fun h ↦ by
  have := erratum1_gasperRHS_re_pos; have := erratum1_literalGci_re_neg; rw [h] at *; linarith

/-! ### 3. Erratum 2 (`main.tex:350`, `\eqref{gcig}`) -/

/-- The witness function `erratum2PoleFn` is meromorphic on $\mathbb{C} \setminus \{0\}$. -/
theorem erratum2_poleFn_meromorphicOn :
    MeromorphicOn (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB) {0}ᶜ := by
  have hθ := (TauCeti.differentiableOn_qTheta witnessQ_lt1).analyticOnNhd isOpen_compl_singleton
  have hm (c : ℂ) (hc : c ≠ 0) : MeromorphicOn (fun z ↦ qTheta errataWitnessQ (c * z)) {0}ᶜ :=
    fun z hz ↦ ((hθ.comp (by fun_prop) fun _ hw ↦ mul_ne_zero hc hw) z hz).meromorphicAt
  rw [show erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB = _ from
    funext fun z ↦ erratum2PoleFn_def _ _ _ z]
  have hmr (c : ℂ) (hc : c ≠ 0) : MeromorphicOn (fun z ↦ qTheta errataWitnessQ (z * c)) {0}ᶜ :=
    by simpa only [mul_comm c] using hm c hc
  exact (((((hmr _ (witnessA_ne 0)).fun_mul (hmr _ (witnessA_ne 1))).fun_mul
    (hm _ (mul_ne_zero witnessQ_ne (inv_ne_zero (witnessB_ne 0))))).fun_mul
    (hm _ (mul_ne_zero witnessQ_ne (inv_ne_zero (witnessB_ne 1))))).fun_div
    (hm _ (mul_ne_zero (mul_ne_zero (witnessA_ne 0) (witnessA_ne 1)) (witnessB_ne 2))))

/-- The witness function `erratum2PoleFn` satisfies `IsQuasiPeriodic`. -/
theorem erratum2_poleFn_isQuasiPeriodic :
    IsQuasiPeriodic errataWitnessQ errataWitnessB
      (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB) := by
  rw [isQuasiPeriodic_def]; intro z hz
  have hq0 := witnessQ_ne; have ha0 := witnessA_ne 0; have ha1 := witnessA_ne 1
  have ht2 {c : ℂ} (hc : c ≠ 0) : qTheta errataWitnessQ (c * (errataWitnessQ * z)) =
      -(c * z)⁻¹ * qTheta errataWitnessQ (c * z) := by
    rw [mul_left_comm c errataWitnessQ z,
      TauCeti.qTheta_mul_left witnessQ_lt1 hq0 (mul_ne_zero hc hz)]
  have ht1 {c : ℂ} (hc : c ≠ 0) : qTheta errataWitnessQ (errataWitnessQ * z * c) =
      -(z * c)⁻¹ * qTheta errataWitnessQ (z * c) := by simpa [mul_comm c] using ht2 hc
  rw [erratum2PoleFn_def, erratum2PoleFn_def, ht1 ha0, ht1 ha1,
    ht2 (mul_ne_zero hq0 (inv_ne_zero (witnessB_ne 0))),
    ht2 (mul_ne_zero hq0 (inv_ne_zero (witnessB_ne 1))),
    ht2 (mul_ne_zero (mul_ne_zero ha0 ha1) (witnessB_ne 2))]
  by_cases hdz :
      qTheta errataWitnessQ (errataWitnessA 0 * errataWitnessA 1 * errataWitnessB 2 * z) = 0
  · simp [hdz]
  · field_simp [hz, hq0, ha0, ha1, witnessB_ne 0, witnessB_ne 1, witnessB_ne 2, hdz]

/-- The denominator of `genGasperRHS` is nonzero at the witness parameters. -/
theorem erratum2_genGasperRHS_denom_ne_zero :
    qPochhammerInf errataWitnessQ errataWitnessQ * errataWitnessA 1 *
        qTheta errataWitnessQ (errataWitnessA 0 * (errataWitnessA 1)⁻¹) *
        ∏ i : Fin 3, ∏ j : Fin 3,
          qPochhammerInf (errataWitnessA i * errataWitnessB j) errataWitnessQ ≠ 0 := by
  have hnv := errataWitness_nonvacuous
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (witness_qp_ne witnessQ_lt1) (hnv.2.2.1 1))
    (TauCeti.qTheta_ne_zero witnessQ_lt1 hnv.2.2.2.2.2.2.2))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      witness_qp_ne (by
        rw [norm_mul]; exact (mul_le_mul (norm_witnessA_le i) (norm_witnessB_le j)
          (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)))

/-- Because `erratum2PoleFn` vanishes at $a_0^{-1}$ and $a_1^{-1}$, `genGasperRHS` evaluates
to `0` (with nonzero denominator). -/
theorem erratum2_genGasperRHS_eq_zero :
    genGasperRHS errataWitnessQ errataWitnessA errataWitnessB
      (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB) = 0 := by
  rw [genGasperRHS_def, erratum2PoleFn_def, erratum2PoleFn_def,
    inv_mul_cancel₀ (witnessA_ne 0), inv_mul_cancel₀ (witnessA_ne 1), TauCeti.qTheta_one]; simp

private lemma erratum2_integrand_approx {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖genGasperIntegrand errataWitnessQ errataWitnessA errataWitnessB
        (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB) z - 1‖ ≤ 1 / 2 := by
  set q := errataWitnessQ; set a := errataWitnessA; set b := errataWitnessB
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hqb (i : Fin 3) : q * (q * (b i)⁻¹ * z)⁻¹ = b i * z⁻¹ := by
    dsimp only [q, b]; field_simp [witnessQ_ne, witnessB_ne i, sphere_ne_zero hz]
  rw [genGasperIntegrand_def, erratum2PoleFn_def, Fin.prod_univ_three]
  simp_rw [qTheta_eq_qPochhammerInf_mul (show ‖q‖ < 1 from witnessQ_lt1)]; rw [hqb 0, hqb 1]
  set u0 := qPochhammerInf (z * a 0) q; set u1 := qPochhammerInf (z * a 1) q
  set u2 := qPochhammerInf (z * a 2) q; set v0 := qPochhammerInf (b 0 * z⁻¹) q
  set v1 := qPochhammerInf (b 1 * z⁻¹) q; set v2 := qPochhammerInf (b 2 * z⁻¹) q
  set d1 := qPochhammerInf (a 0 * a 1 * b 2 * z) q
  set d2 := qPochhammerInf (q * (a 0 * a 1 * b 2 * z)⁻¹) q
  set n1 := qPochhammerInf (q * (z * a 0)⁻¹) q; set n2 := qPochhammerInf (q * (z * a 1)⁻¹) q
  set n3 := qPochhammerInf (q * (b 0)⁻¹ * z) q; set n4 := qPochhammerInf (q * (b 1)⁻¹ * z) q
  have hd1 : d1 ≠ 0 := witness_qp_ne (by
    simp only [a, b, norm_mul, hz1, mul_one, errataWitnessA_def, errataWitnessB_def]; norm_num)
  have hd2 : d2 ≠ 0 := witness_qp_ne (by simp only [q, a, b, norm_mul, norm_inv, hz1, mul_one,
    errataWitnessQ_def, errataWitnessA_def, errataWitnessB_def]; norm_num)
  rw [show u0 * n1 * (u1 * n2) * (n3 * v0) * (n4 * v1) / (d1 * d2) /
      (u0 * v0 * (u1 * v1) * (u2 * v2)) = n1 * n2 * n3 * n4 * u2⁻¹ * v2⁻¹ * d1⁻¹ * d2⁻¹ by
    field_simp [show u0 ≠ 0 from qp_za_ne hz 0, show u1 ≠ 0 from qp_za_ne hz 1,
      show u2 ≠ 0 from qp_za_ne hz 2, show v0 ≠ 0 from qp_bz_ne hz 0,
      show v1 ≠ 0 from qp_bz_ne hz 1, show v2 ≠ 0 from qp_bz_ne hz 2, hd1, hd2]]
  refine norm_prod8_sub_one_le _ _ _ _ _ _ _ _ (1 / 2) (qp_sub_tiny witnessQ_le ?_)
    (qp_sub_tiny witnessQ_le ?_) (qp_sub_tiny witnessQ_le ?_) (qp_sub_tiny witnessQ_le ?_)
    (qp_inv_med witnessQ_le ?_) (qp_inv_small witnessQ_le ?_) (qp_inv_tiny witnessQ_le ?_)
    (qp_inv_tiny witnessQ_le ?_) (by norm_num) <;>
  · simp only [q, a, b, norm_mul, norm_inv, hz1, errataWitnessQ_def, errataWitnessA_def,
      errataWitnessB_def]; norm_num

/-- On the unit circle, `genGasperIntegrand` with `erratum2PoleFn` has real part at least
`1/2`. -/
theorem erratum2_integrand_re_pos :
    ∀ z ∈ sphere (0 : ℂ) 1,
      (1 / 2 : ℝ) ≤ (genGasperIntegrand errataWitnessQ errataWitnessA errataWitnessB
        (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB) z).re := fun _ hz ↦ by
  linarith [re_ge_of_norm_sub_one_le (erratum2_integrand_approx hz)]

private lemma erratum2_integrand_continuousOn :
    ContinuousOn (genGasperIntegrand errataWitnessQ errataWitnessA errataWitnessB
      (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB)) (sphere (0 : ℂ) 1) := by
  rw [show genGasperIntegrand errataWitnessQ errataWitnessA errataWitnessB
      (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB) = _ from
    funext fun z ↦ by rw [genGasperIntegrand_def, erratum2PoleFn_def]]
  refine (((((((cont_th_right (witnessA_ne 0)).fun_mul (cont_th_right (witnessA_ne 1))).fun_mul
    (cont_th_left (mul_ne_zero witnessQ_ne (inv_ne_zero (witnessB_ne 0))))).fun_mul
    (cont_th_left (mul_ne_zero witnessQ_ne (inv_ne_zero (witnessB_ne 1))))).div
    (cont_th_left (mul_ne_zero (mul_ne_zero (witnessA_ne 0) (witnessA_ne 1)) (witnessB_ne 2)))
    fun z hz ↦ by
      rw [TauCeti.qTheta_eq_qPochhammerInf_mul witnessQ_lt1]
      refine mul_ne_zero (witness_qp_ne ?_) (witness_qp_ne ?_) <;>
        simp only [norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp hz, mul_one,
          errataWitnessQ_def, errataWitnessA_def, errataWitnessB_def] <;> norm_num).div
    (continuousOn_multiset_prod Finset.univ.val fun i _ ↦
      (cont_qp (by fun_prop)).fun_mul (cont_qp (cont_mul_inv _))) fun z hz ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (qp_za_ne hz i) (qp_bz_ne hz i)))

/-- The contour integral of `genGasperIntegrand` with `erratum2PoleFn` has strictly positive real
part. -/
theorem erratum2_integral_re_pos :
    0 < (contourIntegral (circleCycle 0 1)
      (genGasperIntegrand errataWitnessQ errataWitnessA errataWitnessB
        (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB))).re := by
  refine re_pos_of_norm_sub_one_le (1 / 2) (by norm_num) ?_
  rw [← contourIntegral_circleOne_const 1, ← contourIntegral_sub zero_not_mem_circleOne
    (trace_circleOne ▸ erratum2_integrand_continuousOn) continuousOn_const]
  exact norm_contourIntegral_circleOne_le fun _ hz ↦ erratum2_integrand_approx hz

/-- Erratum 2 (`main.tex:350`, `\eqref{gcig}`): mere meromorphy on $\mathbb{C} \setminus \{0\}$
plus `IsQuasiPeriodic` is insufficient for `\eqref{gcig}`. -/
theorem erratum2_gcig_meromorphic_counterexample :
    contourIntegral (circleCycle 0 1)
        (genGasperIntegrand errataWitnessQ errataWitnessA errataWitnessB
          (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB)) ≠
      genGasperRHS errataWitnessQ errataWitnessA errataWitnessB
        (erratum2PoleFn errataWitnessQ errataWitnessA errataWitnessB) := fun h ↦ by
  have hp := erratum2_integral_re_pos; rw [h, erratum2_genGasperRHS_eq_zero] at hp; simp at hp

/-! ### 4. Erratum 3 (`main.tex:374`, `\eqref{threetermiden}`) -/

private lemma threeTermLHS_eq_mul {p a b c x : ℂ} (hp : ‖p‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) : threeTermLHS p a b c x =
    qTheta p (a * x) * qTheta p (a / x) * qTheta p (b * c) * qTheta p (b / c) := by
  have hw := TauCeti.qTheta_weierstrass hp hx ha hb hc
  have hinv {u : ℂ} (hu : u ≠ 0) : qTheta p (x / u) = -(x / u) * qTheta p (u / x) := by
    rw [show x / u = (u / x)⁻¹ by field_simp [hu, hx],
      TauCeti.qTheta_inv_right p (div_ne_zero hu hx)]
  rw [hinv ha, hinv hc, hinv hb, mul_comm x a, mul_comm x c, mul_comm x b] at hw
  have hm := congrArg (fun z : ℂ ↦ -(a / x) * z) hw
  rw [threeTermLHS_def]; field_simp [ha, hb, hc, hx] at hm ⊢; linear_combination -hm

/-- At $(p, a, b, c, x) = (1/4, 1/2, -1/2, 1, 1/2)$, `threeTermLHS` vanishes. -/
theorem erratum3_threeTermLHS_eq_zero :
    threeTermLHS (1 / 4) (1 / 2) (-(1 / 2)) 1 (1 / 2) = 0 := by
  rw [threeTermLHS_eq_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    show (1 / 2 : ℂ) * (1 / 2) = (1 / 4 : ℂ) ^ (1 : ℤ) by norm_num,
    TauCeti.qTheta_zpow_eq_zero (by norm_num) (by norm_num) 1]; simp

/-- The first additive reading of literal `main.tex:374` is nonzero at
$(1/4, 1/2, -1/2, 1, 1/2)$. -/
theorem erratum3_literalAddProd_ne_zero :
    literalThreeTermRHSAddProd (1 / 4) (1 / 2) (-(1 / 2)) 1 (1 / 2) ≠ 0 := by
  rw [literalThreeTermRHSAddProd_def, show (1 / 2 : ℂ) * (1 / 2) = (1 / 4 : ℂ) ^ (1 : ℤ) by
    norm_num, TauCeti.qTheta_zpow_eq_zero (by norm_num) (by norm_num) 1, zero_mul, zero_add]
  have hne : qTheta (1 / 4 : ℂ) (-(1 / 2)) ≠ 0 := TauCeti.qTheta_ne_zero (by norm_num) (by
    simpa using neg_real_ne_pos_real_zpow (r := 1 / 4) (x := -(1 / 2)) (by norm_num) (by norm_num))
  rw [mul_one, div_one]; exact mul_ne_zero hne hne

/-- The second additive reading of literal `main.tex:374` is nonzero at
$(1/4, 1/2, -1/2, 1, 1/2)$. -/
theorem erratum3_literalAddArg_ne_zero :
    literalThreeTermRHSAddArg (1 / 4) (1 / 2) (-(1 / 2)) 1 (1 / 2) ≠ 0 := by
  rw [literalThreeTermRHSAddArg_def, show (1 / 2 : ℂ) * (1 / 2) + -(1 / 2) * 1 = -(1 / 4) by
    norm_num, show (1 / 2 : ℂ) / (1 / 2) + -(1 / 2) / 1 = 1 / 2 by norm_num]
  exact mul_ne_zero
    (TauCeti.qTheta_ne_zero (by norm_num) (by
      simpa using neg_real_ne_pos_real_zpow (r := 1 / 4) (x := -(1 / 4))
        (by norm_num) (by norm_num)))
    (TauCeti.qTheta_ne_zero (by norm_num) (ne_zpow_of_norm_bounds
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))

/-- Erratum 3 (`main.tex:374`, `\eqref{threetermiden}`): both additive readings of the printed
right-hand side $\theta(a x^\pm + b c^\pm; p)$ fail to equal the true left-hand side. -/
theorem erratum3_literal_threetermiden_ne :
    threeTermLHS (1 / 4) (1 / 2) (-(1 / 2)) 1 (1 / 2) ≠
        literalThreeTermRHSAddProd (1 / 4) (1 / 2) (-(1 / 2)) 1 (1 / 2) ∧
      threeTermLHS (1 / 4) (1 / 2) (-(1 / 2)) 1 (1 / 2) ≠
        literalThreeTermRHSAddArg (1 / 4) (1 / 2) (-(1 / 2)) 1 (1 / 2) := by
  rw [erratum3_threeTermLHS_eq_zero]
  exact ⟨erratum3_literalAddProd_ne_zero.symm, erratum3_literalAddArg_ne_zero.symm⟩

/-! ### 5. Erratum 4 (`main.tex:381`, `\eqref{lhs}`) -/

/-- The repaired right-hand side of `main.tex:381` has strictly positive real part at the witness
parameters. -/
theorem erratum4_repairedL381RHS_re_pos :
    0 < (repairedL381RHS errataWitnessQ errataWitnessA errataWitnessB).re := by
  have hq2 : ‖errataWitnessQ ^ 2‖ ≤ 2⁻¹ ^ 27 := by rw [witnessQ2_norm]; norm_num
  have h1 := qp_sub_tiny hq2 (by rw [witnessQ_norm]; norm_num)
  rw [repairedL381RHS_def]
  refine re_pos_of_norm_sub_one_le (13 / 20) (by norm_num)
    ((norm_mul_sub_one_le (dx := 1 / 10) (dy := 1 / 2) ?_ ?_).trans (by norm_num))
  · rw [TauCeti.qTheta_sq_self_eq_qPochhammerInf witnessQ_lt1, sq, div_eq_mul_inv]
    exact (norm_mul_sub_one_le (norm_mul_sub_one_le h1 h1)
      (qp_inv_tiny witnessQ_le (by rw [witnessQ_norm]; norm_num))).trans (by norm_num)
  · rw [mainRHS_def]
    refine (norm_fin3_prod_sub_one_le (a := 1 + 1 / 10) fun i ↦
      (norm_fin3_prod_sub_one_le (a := 1 + 1 / 40) fun j ↦ ?_).trans (by norm_num)).trans
      (by norm_num)
    rw [div_eq_mul_inv]
    refine (norm_mul_sub_one_le (qp_sub_tiny hq2 ?_) (qp_inv_small hq2 ?_)).trans (by norm_num) <;>
    · simp only [norm_mul, norm_inv, witnessQ_norm, errataWitnessA_def, errataWitnessB_def]
      fin_cases i <;> fin_cases j <;> norm_num

/-- The literal `qTheta (q ^ 2)` expression at `main.tex:381` equals `repairedL381RHS` times the
extra factor $\prod_{i,j} (q a_i b_j; q^2)_\infty$. -/
theorem erratum4_literalL381RHS_eq_mul_tail :
    literalL381RHS errataWitnessQ errataWitnessA errataWitnessB =
      repairedL381RHS errataWitnessQ errataWitnessA errataWitnessB *
        ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf
          (errataWitnessQ * errataWitnessA i * errataWitnessB j) (errataWitnessQ ^ 2) := by
  have hfac (i j : Fin 3) : qTheta (errataWitnessQ ^ 2)
      (errataWitnessQ * (errataWitnessA i)⁻¹ * (errataWitnessB j)⁻¹) =
      qPochhammerInf (errataWitnessQ * (errataWitnessA i)⁻¹ * (errataWitnessB j)⁻¹)
        (errataWitnessQ ^ 2) * qPochhammerInf
          (errataWitnessQ * errataWitnessA i * errataWitnessB j) (errataWitnessQ ^ 2) := by
    rw [qTheta_eq_qPochhammerInf_mul (by rw [witnessQ2_norm]; norm_num)]; congr 2
    field_simp [witnessQ_ne, witnessA_ne i, witnessB_ne j]
  rw [literalL381RHS_def, repairedL381RHS_def, mainRHS_def]
  simp_rw [hfac, mul_div_right_comm, Finset.prod_mul_distrib]; ring

/-- Erratum 4 (`main.tex:381`, `\eqref{lhs}`): writing $\theta(q a_i^{-1} b_j^{-1}; q^2)_\infty$
instead of $(q a_i^{-1} b_j^{-1}; q^2)_\infty$ gives a strictly smaller value than the repaired
expression. -/
theorem erratum4_literal_l381_ne_repaired :
    literalL381RHS errataWitnessQ errataWitnessA errataWitnessB ≠
      repairedL381RHS errataWitnessQ errataWitnessA errataWitnessB := by
  have hrep_ne : repairedL381RHS errataWitnessQ errataWitnessA errataWitnessB ≠ 0 := fun h ↦ by
    have hp := erratum4_repairedL381RHS_re_pos; rw [h, Complex.zero_re] at hp; exact lt_irrefl 0 hp
  let P (i j : Fin 3) := qPochhammerInf
    (errataWitnessQ * errataWitnessA i * errataWitnessB j) (errataWitnessQ ^ 2)
  have hfac (i j : Fin 3) : ‖P i j‖ ≤ 1 - 2⁻¹ ^ 39 := by
    let t := errataWitnessQ * errataWitnessA i * errataWitnessB j
    have ht : t.im = 0 ∧ 2⁻¹ ^ 38 ≤ t.re ∧ t.re ≤ 2⁻¹ ^ 34 := by
      simp only [t, errataWitnessQ_def, errataWitnessA_def, errataWitnessB_def]
      fin_cases i <;> fin_cases j <;> norm_num
    have htr : t = (t.re : ℂ) := Complex.ext rfl ht.1
    have htn : ‖t‖ = t.re := by
      nth_rw 1 [htr]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1t : ‖1 - t‖ ≤ 1 - 2⁻¹ ^ 38 := by
      rw [show 1 - t = ((1 - t.re : ℝ) : ℂ) by rw [htr]; norm_cast,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hT := norm_tprod_sub_one_le (r := errataWitnessQ ^ 2) (w := t) (M := 2⁻¹ ^ 50)
      (by rw [witnessQ2_norm]; norm_num) (by rw [witnessQ2_norm, htn]; linarith) (by norm_num)
    have h2 : ‖∏' n : ℕ, (1 - (errataWitnessQ ^ 2) ^ (n + 1) * t)‖ ≤ 1 + 2⁻¹ ^ 50 := by
      linarith [norm_sub_norm_le (∏' n : ℕ, (1 - (errataWitnessQ ^ 2) ^ (n + 1) * t)) 1,
        norm_one (α := ℂ)]
    rw [show P i j = qPochhammerInf t (errataWitnessQ ^ 2) from rfl, qPochhammerInf_def, norm_mul]
    exact (mul_le_mul h1t h2 (norm_nonneg _) (by linarith)).trans (by norm_num)
  have hnorm_lt : ‖∏ i : Fin 3, ∏ j : Fin 3, P i j‖ < 1 := by
    simp only [Fin.prod_univ_three, norm_mul]
    have h3 (i) : ‖P i 0‖ * ‖P i 1‖ * ‖P i 2‖ ≤ (1 - 2⁻¹ ^ 39) ^ 3 :=
      (mul_le_mul (mul_le_mul (hfac i 0) (hfac i 1) (norm_nonneg _) (by norm_num))
        (hfac i 2) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (mul_le_mul (mul_le_mul (h3 0) (h3 1) (by positivity) (by norm_num)) (h3 2)
      (by positivity) (by norm_num)).trans_lt (by norm_num)
  rw [erratum4_literalL381RHS_eq_mul_tail]
  intro h; have h1 := mul_left_cancel₀ hrep_ne (h.trans (mul_one _).symm)
  rw [h1, norm_one] at hnorm_lt; exact lt_irrefl 1 hnorm_lt

end Papers.arxiv_2606_29409
