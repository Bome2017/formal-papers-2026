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

public import Papers.arxiv_2606_29409.Defs
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Algebraic and Analytic Theta Lemmas for the $\mathbb{RP}^2 \times \mathbb{S}^1$ Duality

Proves the Appendix A algebraic and analytic identities for `dualityThetaFn` and the
multiplicative Jacobi theta three-term identity under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29409.qTheta_three_term`: repaired multiplicative theta three-term identity
  derived from Weierstrass's three-term theta identity.
* `Papers.arxiv_2606_29409.dualityThetaFn_analyticOnNhd`: holomorphy of `dualityThetaFn` on
  $\mathbb{C} \setminus \{0\}$ for $\lVert q \rVert < 1$.
* `Papers.arxiv_2606_29409.dualityThetaFn_isQuasiPeriodic`: quasi-periodicity of
  `dualityThetaFn` under $z \mapsto q z$ subject to the balancing condition.
* `Papers.arxiv_2606_29409.genGasperIntegrand_dualityThetaFn`: pointwise identification of
  `genGasperIntegrand q a b (dualityThetaFn q a b) z` with `mainIntegrand q a b z`.
* `Papers.arxiv_2606_29409.duality_rhs_simplify`: algebraic reduction of the generalized
  right-hand side `(q^2; q^2)_∞ / (q; q^2)_∞ * genGasperRHS q a b (dualityThetaFn q a b)` to
  `mainRHS q a b`.

## Source correspondence

Corresponds to Appendix A of `main.tex` (`arXiv:2606.29409v1`,
L360–381):

* `\eqref{threetermiden}` (L374, repaired typo `+` to `,` on the right-hand side):
  `qTheta_three_term`.
* Analyticity and `\eqref{quasi-per}` for `dualityThetaFn` (L361–363):
  `dualityThetaFn_analyticOnNhd`, `dualityThetaFn_isQuasiPeriodic`.
* `\eqref{lhs}` integrand reduction (L363–364): `genGasperIntegrand_dualityThetaFn`.
* Right-hand side simplification (L365–381): `duality_rhs_simplify`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex TauCeti

/-- Multiplicative three-term theta identity
$\theta_p(b x) \theta_p(b / x) \theta_p(a c) \theta_p(a / c) +
\frac{a}{c} \theta_p(c x) \theta_p(c / x) \theta_p(b a) \theta_p(b / a) =
\theta_p(a x) \theta_p(a / x) \theta_p(b c) \theta_p(b / c)$
for $\lVert p \rVert < 1$ and $a, b, c, x \ne 0$. -/
theorem qTheta_three_term {p a b c x : ℂ} (hp : ‖p‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) :
    qTheta p (b * x) * qTheta p (b / x) * qTheta p (a * c) * qTheta p (a / c) +
        (a / c) * (qTheta p (c * x) * qTheta p (c / x) * qTheta p (b * a) * qTheta p (b / a)) =
      qTheta p (a * x) * qTheta p (a / x) * qTheta p (b * c) * qTheta p (b / c) := by
  have hinv {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
      qTheta p (u / v) = -(u / v) * qTheta p (v / u) := by
    simpa [inv_div] using TauCeti.qTheta_inv_right p (div_ne_zero hv hu)
  have hw := TauCeti.qTheta_weierstrass hp hx hb hc ha
  rw [hinv hx hb, hinv hc ha, hinv hx ha, hinv hc hb, hinv hx hc,
    mul_comm x b, mul_comm c a, mul_comm x a, mul_comm c b, mul_comm x c] at hw
  have hs1 : -(x / b) * -(c / a) = x * c / (a * b) := by field_simp
  have hs2 : -(x / a) * -(c / b) = x * c / (a * b) := by field_simp
  have hs3 : c / b * -(x / c) = -(x * c / (a * b)) * (a / c) := by field_simp [hc]
  set P1 := qTheta p (b * x) * qTheta p (b / x) * qTheta p (a * c) * qTheta p (a / c)
  set P2 := qTheta p (c * x) * qTheta p (c / x) * qTheta p (b * a) * qTheta p (b / a)
  set P3 := qTheta p (a * x) * qTheta p (a / x) * qTheta p (b * c) * qTheta p (b / c)
  refine mul_left_cancel₀ (div_ne_zero (mul_ne_zero hx hc) (mul_ne_zero ha hb)) ?_
  linear_combination hw - P1 * hs1 + P3 * hs2 + P2 * hs3

private lemma differentiableOn_qTheta_mul {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ qTheta q (z * c)) {0}ᶜ := by
  have heq : (fun z : ℂ ↦ qTheta q (z * c)) =
      fun z : ℂ ↦ qPochhammerInf (z * c) q * qPochhammerInf (q * (c⁻¹ * z⁻¹)) q := by
    ext z
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq, mul_inv, mul_comm z⁻¹ c⁻¹]
  rw [heq]
  have hd : Differentiable ℂ fun w : ℂ ↦ qPochhammerInf w q :=
    TauCeti.differentiable_qPochhammerInf_left hq
  refine (hd.comp (differentiable_id.mul_const c)).differentiableOn.mul ?_
  exact hd.comp_differentiableOn ((differentiableOn_inv.const_mul c⁻¹).const_mul q)

private lemma differentiableOn_qTheta_mul_inv {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ qTheta q (c * z⁻¹)) {0}ᶜ := by
  have heq : (fun z : ℂ ↦ qTheta q (c * z⁻¹)) =
      fun z : ℂ ↦ qPochhammerInf (c * z⁻¹) q * qPochhammerInf (q * (z * c⁻¹)) q := by
    ext z
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq, mul_inv, inv_inv, mul_comm c⁻¹ z]
  rw [heq]
  have hd : Differentiable ℂ fun w : ℂ ↦ qPochhammerInf w q :=
    TauCeti.differentiable_qPochhammerInf_left hq
  refine (hd.comp_differentiableOn (differentiableOn_inv.const_mul c)).mul ?_
  exact (hd.comp ((differentiable_id.mul_const c⁻¹).const_mul q)).differentiableOn

/-- For $\lVert q \rVert < 1$, `dualityThetaFn q a b` is complex analytic on
$\mathbb{C} \setminus \{0\}$. -/
theorem dualityThetaFn_analyticOnNhd {q : ℂ} (hq1 : ‖q‖ < 1) (a b : Fin 3 → ℂ) :
    AnalyticOnNhd ℂ (dualityThetaFn q a b) {0}ᶜ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hd : DifferentiableOn ℂ (dualityThetaFn q a b) {0}ᶜ := by
    rw [show dualityThetaFn q a b = fun z ↦
        (∏ i : Fin 3, qTheta (q ^ 2) (z * (q * a i)) * qTheta (q ^ 2) ((q * b i) * z⁻¹)) +
          q * ∏ i : Fin 3, qTheta (q ^ 2) (z * a i) * qTheta (q ^ 2) (b i * z⁻¹) by
      ext z
      rw [dualityThetaFn_def]
      simp_rw [mul_assoc]]
    refine (DifferentiableOn.fun_finsetProd fun i _ ↦ ?_).add
      ((DifferentiableOn.fun_finsetProd fun i _ ↦ ?_).const_mul q)
    · exact (differentiableOn_qTheta_mul hq2 (q * a i)).mul
        (differentiableOn_qTheta_mul_inv hq2 (q * b i))
    · exact (differentiableOn_qTheta_mul hq2 (a i)).mul
        (differentiableOn_qTheta_mul_inv hq2 (b i))
  exact hd.analyticOnNhd isOpen_compl_singleton

/-- Under $0 < \lVert q \rVert < 1$, $a_i, b_i \ne 0$, and the balancing condition
$\prod_{i=0}^2 a_i b_i = q$, `dualityThetaFn q a b` satisfies the theta quasi-periodicity relation
$f(q z) = -(b_0 b_1 b_2 / (q^2 z^3)) f(z)$ on $\mathbb{C} \setminus \{0\}$. -/
theorem dualityThetaFn_isQuasiPeriodic {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q) :
    IsQuasiPeriodic q b (dualityThetaFn q a b) := by
  rw [isQuasiPeriodic_def]
  intro z hz
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hbal' : (a 0 * a 1 * a 2) * (b 0 * b 1 * b 2) = q := by
    rw [Fin.prod_univ_three] at hbal
    linear_combination hbal
  rw [dualityThetaFn_def, dualityThetaFn_def]
  have hp1 : (∏ i : Fin 3, qTheta (q ^ 2) (q * z * q * a i) *
        qTheta (q ^ 2) (q * b i * (q * z)⁻¹)) =
      -(b 0 * b 1 * b 2 / (q ^ 2 * z ^ 3)) *
        (q * ∏ i : Fin 3, qTheta (q ^ 2) (z * a i) * qTheta (q ^ 2) (b i * z⁻¹)) := by
    have hfac : ∀ i : Fin 3,
        qTheta (q ^ 2) (q * z * q * a i) * qTheta (q ^ 2) (q * b i * (q * z)⁻¹) =
          -(z * a i)⁻¹ * (qTheta (q ^ 2) (z * a i) * qTheta (q ^ 2) (b i * z⁻¹)) := by
      intro i
      have h1 : qTheta (q ^ 2) (q * z * q * a i) =
          -(z * a i)⁻¹ * qTheta (q ^ 2) (z * a i) := by
        rw [show q * z * q * a i = q ^ 2 * (z * a i) by ring]
        exact TauCeti.qTheta_mul_left hq2 hq20 (mul_ne_zero hz (ha0 i))
      have h2 : q * b i * (q * z)⁻¹ = b i * z⁻¹ := by field_simp [hq0, hz]
      rw [h1, h2, mul_assoc]
    simp_rw [hfac, Finset.prod_mul_distrib]
    have hcoeff : (∏ i : Fin 3, -(z * a i)⁻¹) = -(b 0 * b 1 * b 2 / (q ^ 2 * z ^ 3)) * q := by
      rw [Fin.prod_univ_three]
      field_simp [hq0, hz, ha0 0, ha0 1, ha0 2]
      linear_combination hbal'
    rw [hcoeff, mul_assoc]
  have hp2 : q * (∏ i : Fin 3, qTheta (q ^ 2) (q * z * a i) *
        qTheta (q ^ 2) (b i * (q * z)⁻¹)) =
      -(b 0 * b 1 * b 2 / (q ^ 2 * z ^ 3)) *
        (∏ i : Fin 3, qTheta (q ^ 2) (z * q * a i) * qTheta (q ^ 2) (q * b i * z⁻¹)) := by
    have hfac : ∀ i : Fin 3,
        qTheta (q ^ 2) (q * z * a i) * qTheta (q ^ 2) (b i * (q * z)⁻¹) =
          -(b i * (q * z)⁻¹) *
            (qTheta (q ^ 2) (z * q * a i) * qTheta (q ^ 2) (q * b i * z⁻¹)) := by
      intro i
      have hqbi : q * b i * z⁻¹ = q ^ 2 * (b i * (q * z)⁻¹) := by
        field_simp [hq0, hz]
      have hstep := TauCeti.qTheta_mul_left hq2 hq20
        (mul_ne_zero (hb0 i) (inv_ne_zero (mul_ne_zero hq0 hz)))
      rw [← hqbi] at hstep
      have h3 : qTheta (q ^ 2) (b i * (q * z)⁻¹) =
          -(b i * (q * z)⁻¹) * qTheta (q ^ 2) (q * b i * z⁻¹) := by
        rw [hstep]
        field_simp [hb0 i, hq0, hz]
      rw [h3, show q * z * a i = z * q * a i by ring]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib]
    have hcoeff :
        q * (∏ i : Fin 3, -(b i * (q * z)⁻¹)) = -(b 0 * b 1 * b 2 / (q ^ 2 * z ^ 3)) := by
      rw [Fin.prod_univ_three]
      field_simp [hq0, hz]
    rw [← mul_assoc, hcoeff]
  rw [hp1, hp2]
  ring

/-- Pointwise identification of `genGasperIntegrand q a b (dualityThetaFn q a b) z` with
`mainIntegrand q a b z` on $z \ne 0$ when the $q$-Pochhammer denominator factors are nonzero. -/
theorem genGasperIntegrand_dualityThetaFn {q : ℂ} (hq1 : ‖q‖ < 1) (a b : Fin 3 → ℂ)
    {z : ℂ} (hz0 : z ≠ 0)
    (ha : ∀ i, qPochhammerInf (z * a i) q ≠ 0)
    (hb : ∀ i, qPochhammerInf (b i * z⁻¹) q ≠ 0) :
    genGasperIntegrand q a b (dualityThetaFn q a b) z = mainIntegrand q a b z := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have ha_split : ∀ i, qPochhammerInf (z * a i) q =
      qPochhammerInf (z * a i) (q ^ 2) * qPochhammerInf (z * q * a i) (q ^ 2) := fun i ↦ by
    rw [QCalculus.qPochhammerInf_eq_mul_even_odd _ hq1, show z * a i * q = z * q * a i by ring]
  have hb_split : ∀ i, qPochhammerInf (b i * z⁻¹) q =
      qPochhammerInf (z⁻¹ * b i) (q ^ 2) * qPochhammerInf (q * b i * z⁻¹) (q ^ 2) := fun i ↦ by
    rw [QCalculus.qPochhammerInf_eq_mul_even_odd _ hq1, mul_comm (b i) z⁻¹,
      show z⁻¹ * b i * q = q * b i * z⁻¹ by ring]
  have ha0' : ∀ i, qPochhammerInf (z * a i) (q ^ 2) ≠ 0 :=
    fun i ↦ left_ne_zero_of_mul (ha_split i ▸ ha i)
  have ha1' : ∀ i, qPochhammerInf (z * q * a i) (q ^ 2) ≠ 0 :=
    fun i ↦ right_ne_zero_of_mul (ha_split i ▸ ha i)
  have hb0' : ∀ i, qPochhammerInf (z⁻¹ * b i) (q ^ 2) ≠ 0 :=
    fun i ↦ left_ne_zero_of_mul (hb_split i ▸ hb i)
  have hb1' : ∀ i, qPochhammerInf (q * b i * z⁻¹) (q ^ 2) ≠ 0 :=
    fun i ↦ right_ne_zero_of_mul (hb_split i ▸ hb i)
  have hinv_a1 : ∀ i, q ^ 2 * (z * q * a i)⁻¹ = z⁻¹ * q * (a i)⁻¹ := fun i ↦ by
    rcases eq_or_ne q 0 with rfl | hq0; · simp
    rcases eq_or_ne (a i) 0 with hai | hai <;> [simp [hai]; field_simp [hz0, hq0, hai]]
  have hinv_b1 : ∀ i, q ^ 2 * (q * b i * z⁻¹)⁻¹ = z * q * (b i)⁻¹ := fun i ↦ by
    rcases eq_or_ne q 0 with rfl | hq0; · simp
    rcases eq_or_ne (b i) 0 with hbi | hbi <;> [simp [hbi]; field_simp [hz0, hq0, hbi]]
  have hinv_a0 : ∀ i, q ^ 2 * (z * a i)⁻¹ = z⁻¹ * q ^ 2 * (a i)⁻¹ := fun i ↦ by
    rcases eq_or_ne (a i) 0 with hai | hai <;> [simp [hai]; field_simp [hz0, hai]]
  have hinv_b0 : ∀ i, q ^ 2 * (b i * z⁻¹)⁻¹ = z * q ^ 2 * (b i)⁻¹ := fun i ↦ by
    rcases eq_or_ne (b i) 0 with hbi | hbi <;> [simp [hbi]; field_simp [hz0, hbi]]
  have hden : (∏ i : Fin 3, qPochhammerInf (z * a i) q * qPochhammerInf (b i * z⁻¹) q) =
      ∏ i : Fin 3, (qPochhammerInf (z * a i) (q ^ 2) * qPochhammerInf (z⁻¹ * b i) (q ^ 2)) *
        (qPochhammerInf (z * q * a i) (q ^ 2) * qPochhammerInf (q * b i * z⁻¹) (q ^ 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ha_split i, hb_split i]
    ring
  have hm0 : (∏ i : Fin 3, qTheta (q ^ 2) (z * q * a i) * qTheta (q ^ 2) (q * b i * z⁻¹)) /
        (∏ i : Fin 3, qPochhammerInf (z * a i) q * qPochhammerInf (b i * z⁻¹) q) =
      ∏ i : Fin 3, (qPochhammerInf (z⁻¹ * q * (a i)⁻¹) (q ^ 2) *
          qPochhammerInf (z * q * (b i)⁻¹) (q ^ 2)) /
        (qPochhammerInf (z * a i) (q ^ 2) * qPochhammerInf (z⁻¹ * b i) (q ^ 2)) := by
    rw [hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq2 (z * q * a i),
      TauCeti.qTheta_eq_qPochhammerInf_mul hq2 (q * b i * z⁻¹), hinv_a1 i, hinv_b1 i,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (ha0' i) (hb0' i))
        (mul_ne_zero (ha1' i) (hb1' i))) (mul_ne_zero (ha0' i) (hb0' i))]
    ring
  have hm1 : (∏ i : Fin 3, qTheta (q ^ 2) (z * a i) * qTheta (q ^ 2) (b i * z⁻¹)) /
        (∏ i : Fin 3, qPochhammerInf (z * a i) q * qPochhammerInf (b i * z⁻¹) q) =
      ∏ i : Fin 3, (qPochhammerInf (z⁻¹ * q ^ 2 * (a i)⁻¹) (q ^ 2) *
          qPochhammerInf (z * q ^ 2 * (b i)⁻¹) (q ^ 2)) /
        (qPochhammerInf (z * q * a i) (q ^ 2) * qPochhammerInf (z⁻¹ * q * b i) (q ^ 2)) := by
    rw [hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq2 (z * a i),
      TauCeti.qTheta_eq_qPochhammerInf_mul hq2 (b i * z⁻¹), hinv_a0 i, hinv_b0 i,
      show z⁻¹ * q * b i = q * b i * z⁻¹ by ring, mul_comm (b i) z⁻¹,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (ha0' i) (hb0' i))
        (mul_ne_zero (ha1' i) (hb1' i))) (mul_ne_zero (ha1' i) (hb1' i))]
    ring
  rw [genGasperIntegrand_def, dualityThetaFn_def, add_div, mul_div_assoc, hm0, hm1,
    mainIntegrand_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, pow_one, mul_one, zero_add, Nat.reduceAdd]

private lemma dualityThetaFn_inv {q : ℂ} {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (k : Fin 3) :
    dualityThetaFn q a b (a k)⁻¹ =
      ∏ i : Fin 3, qTheta (q ^ 2) (q * a i * (a k)⁻¹) * qTheta (q ^ 2) (q * a k * b i) := by
  rw [dualityThetaFn_def]
  have hzero : (∏ i : Fin 3, qTheta (q ^ 2) ((a k)⁻¹ * a i) *
      qTheta (q ^ 2) (b i * ((a k)⁻¹)⁻¹)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [inv_mul_cancel₀ (ha0 k), TauCeti.qTheta_one, zero_mul]
  rw [hzero, mul_zero, add_zero]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [inv_inv, show (a k)⁻¹ * q * a i = q * a i * (a k)⁻¹ by ring,
    show q * b i * a k = q * a k * b i by ring]

private lemma duality_rhs_three_term {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q) :
    a 1 * qTheta (q ^ 2) (q * a 2 * (a 1)⁻¹) * (∏ i : Fin 3, qTheta (q ^ 2) (a 0 * b i)) -
        a 0 * qTheta (q ^ 2) (q * a 2 * (a 0)⁻¹) * (∏ i : Fin 3, qTheta (q ^ 2) (a 1 * b i)) =
      a 1 * qTheta (q ^ 2) (a 0 * (a 1)⁻¹) * ∏ i : Fin 3, qTheta (q ^ 2) (q * a 2 * b i) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hbal' : a 0 * b 0 * (a 1 * b 1) * (a 2 * b 2) = q := by
    rw [Fin.prod_univ_three] at hbal
    exact hbal
  have hw := TauCeti.qTheta_weierstrass_scaled (q := q ^ 2) (s := b 0 * b 2)
    (x := (b 2)⁻¹) (y := a 0) (u := a 0 * a 1 * b 1) (v := a 1)
    hq2 (mul_ne_zero (hb0 0) (hb0 2)) (inv_ne_zero (hb0 2)) (ha0 0)
    (mul_ne_zero (mul_ne_zero (ha0 0) (ha0 1)) (hb0 1)) (ha0 1)
  have h1a : b 0 * b 2 * (b 2)⁻¹ * a 0 = a 0 * b 0 := by field_simp [hb0 2]
  have h1b : qTheta (q ^ 2) ((b 2)⁻¹ / a 0) =
      -(a 0 * b 2)⁻¹ * qTheta (q ^ 2) (a 0 * b 2) := by
    rw [show (b 2)⁻¹ / a 0 = (a 0 * b 2)⁻¹ by field_simp [ha0 0, hb0 2]]
    exact TauCeti.qTheta_inv_right (q ^ 2) (mul_ne_zero (ha0 0) (hb0 2))
  have h1c : qTheta (q ^ 2) (b 0 * b 2 * (a 0 * a 1 * b 1) * a 1) =
      qTheta (q ^ 2) (q * a 2 * (a 1)⁻¹) := by
    have harg : b 0 * b 2 * (a 0 * a 1 * b 1) * a 1 = q ^ 2 / (q * a 2 * (a 1)⁻¹) := by
      field_simp [hq0, ha0 1, ha0 2]
      linear_combination hbal'
    rw [harg, TauCeti.qTheta_div_self hq2 hq20
      (mul_ne_zero (mul_ne_zero hq0 (ha0 2)) (inv_ne_zero (ha0 1)))]
  have h1d : a 0 * a 1 * b 1 / a 1 = a 0 * b 1 := by field_simp [ha0 1]
  have h2a : b 0 * b 2 * (b 2)⁻¹ * a 1 = a 1 * b 0 := by field_simp [hb0 2]
  have h2b : qTheta (q ^ 2) ((b 2)⁻¹ / a 1) =
      -(a 1 * b 2)⁻¹ * qTheta (q ^ 2) (a 1 * b 2) := by
    rw [show (b 2)⁻¹ / a 1 = (a 1 * b 2)⁻¹ by field_simp [ha0 1, hb0 2]]
    exact TauCeti.qTheta_inv_right (q ^ 2) (mul_ne_zero (ha0 1) (hb0 2))
  have h2c : qTheta (q ^ 2) (b 0 * b 2 * (a 0 * a 1 * b 1) * a 0) =
      qTheta (q ^ 2) (q * a 2 * (a 0)⁻¹) := by
    have harg : b 0 * b 2 * (a 0 * a 1 * b 1) * a 0 = q ^ 2 / (q * a 2 * (a 0)⁻¹) := by
      field_simp [hq0, ha0 0, ha0 2]
      linear_combination hbal'
    rw [harg, TauCeti.qTheta_div_self hq2 hq20
      (mul_ne_zero (mul_ne_zero hq0 (ha0 2)) (inv_ne_zero (ha0 0)))]
  have h2d : a 0 * a 1 * b 1 / a 0 = a 1 * b 1 := by field_simp [ha0 0]
  have h3a : b 0 * b 2 * (b 2)⁻¹ * (a 0 * a 1 * b 1) = q ^ 2 / (q * a 2 * b 2) := by
    field_simp [hq0, ha0 2, hb0 2]
    linear_combination hbal'
  have h3b : qTheta (q ^ 2) ((b 2)⁻¹ / (a 0 * a 1 * b 1)) =
      -(a 2 * b 0 / q) * qTheta (q ^ 2) (q * a 2 * b 0) := by
    have harg : (b 2)⁻¹ / (a 0 * a 1 * b 1) = (q * (a 2 * b 0)⁻¹)⁻¹ := by
      field_simp [hq0, ha0 0, ha0 1, ha0 2, hb0 0, hb0 1, hb0 2]
      rw [← hbal']
      ring
    have href : qTheta (q ^ 2) (q * (a 2 * b 0)⁻¹) = qTheta (q ^ 2) (q * a 2 * b 0) := by
      rw [show q * (a 2 * b 0)⁻¹ = q ^ 2 / (q * a 2 * b 0) by
          field_simp [hq0, ha0 2, hb0 0]]
      exact TauCeti.qTheta_div_self hq2 hq20
        (mul_ne_zero (mul_ne_zero hq0 (ha0 2)) (hb0 0))
    rw [harg, TauCeti.qTheta_inv_right (q ^ 2) (mul_ne_zero hq0 (inv_ne_zero
      (mul_ne_zero (ha0 2) (hb0 0)))), href]
    field_simp [hq0, ha0 2, hb0 0]
  have h3c : b 0 * b 2 * a 0 * a 1 = q ^ 2 / (q * a 2 * b 1) := by
    field_simp [hq0, ha0 2, hb0 1]
    linear_combination hbal'
  rw [h1a, h1b, h1c, h1d, h2a, h2b, h2c, h2d, h3a, h3b, h3c,
    TauCeti.qTheta_div_self hq2 hq20 (mul_ne_zero (mul_ne_zero hq0 (ha0 2)) (hb0 2)),
    TauCeti.qTheta_div_self hq2 hq20 (mul_ne_zero (mul_ne_zero hq0 (ha0 2)) (hb0 1)),
    div_eq_mul_inv (a 0) (a 1)] at hw
  have hs_l1 : -(a 0 * b 2)⁻¹ * -(a 0 * a 1 * b 2) = a 1 := by field_simp [ha0 0, hb0 2]
  have hs_l2 : -(a 1 * b 2)⁻¹ * -(a 0 * a 1 * b 2) = a 0 := by field_simp [ha0 1, hb0 2]
  have hs_r : (a 1 * b 1) * -(a 2 * b 0 / q) * -(a 0 * a 1 * b 2) = a 1 := by
    field_simp [hq0]
    linear_combination a 1 * hbal'
  have hw' := congrArg (· * -(a 0 * a 1 * b 2)) hw
  simp only [Fin.prod_univ_three]
  set P0 := qTheta (q ^ 2) (q * a 2 * (a 1)⁻¹) *
    (qTheta (q ^ 2) (a 0 * b 0) * qTheta (q ^ 2) (a 0 * b 1) * qTheta (q ^ 2) (a 0 * b 2))
  set P1 := qTheta (q ^ 2) (q * a 2 * (a 0)⁻¹) *
    (qTheta (q ^ 2) (a 1 * b 0) * qTheta (q ^ 2) (a 1 * b 1) * qTheta (q ^ 2) (a 1 * b 2))
  set P2 := qTheta (q ^ 2) (a 0 * (a 1)⁻¹) *
    (qTheta (q ^ 2) (q * a 2 * b 0) * qTheta (q ^ 2) (q * a 2 * b 1) *
      qTheta (q ^ 2) (q * a 2 * b 2))
  linear_combination hw' - P0 * hs_l1 + P1 * hs_l2 + P2 * hs_r

/-- Algebraic simplification of the generalized Gasper right-hand side for `dualityThetaFn q a b`
under $0 < \lVert q \rVert < 1$, $a_i, b_i \ne 0$, balancing $\prod_{i=0}^2 a_i b_i = q$, and
nonvanishing denominator factors. -/
theorem duality_rhs_simplify {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (ha01 : qTheta q (a 0 * (a 1)⁻¹) ≠ 0)
    (hden : ∀ i j : Fin 3, qPochhammerInf (a i * b j) q ≠ 0) :
    (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) *
        genGasperRHS q a b (dualityThetaFn q a b) =
      mainRHS q a b := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hqq2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hqq12 : qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq1
  have href01 : qTheta (q ^ 2) (q * a 1 * (a 0)⁻¹) = qTheta (q ^ 2) (q * a 0 * (a 1)⁻¹) := by
    rw [show q * a 1 * (a 0)⁻¹ = q ^ 2 / (q * a 0 * (a 1)⁻¹) by
        field_simp [hq0, ha0 0, ha0 1]]
    exact TauCeti.qTheta_div_self hq2 hq20
      (mul_ne_zero (mul_ne_zero hq0 (ha0 0)) (inv_ne_zero (ha0 1)))
  have hsplit_theta : ∀ k, (∏ i : Fin 3, qTheta q (a k * b i)) =
      (∏ i : Fin 3, qTheta (q ^ 2) (a k * b i)) *
        (∏ i : Fin 3, qTheta (q ^ 2) (q * a k * b i)) := fun k ↦ by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.qTheta_eq_qTheta_sq_mul hq1, mul_assoc q (a k) (b i)]
  have hnum : a 1 * dualityThetaFn q a b (a 1)⁻¹ * (∏ i : Fin 3, qTheta q (a 0 * b i)) -
        a 0 * dualityThetaFn q a b (a 0)⁻¹ * (∏ i : Fin 3, qTheta q (a 1 * b i)) =
      a 1 * qTheta (q ^ 2) q * qTheta q (a 0 * (a 1)⁻¹) *
        ∏ i : Fin 3, ∏ j : Fin 3, qTheta (q ^ 2) (q * a i * b j) := by
    rw [dualityThetaFn_inv ha0 1, dualityThetaFn_inv ha0 0, hsplit_theta 0, hsplit_theta 1]
    have hprod1 : (∏ i : Fin 3, qTheta (q ^ 2) (q * a i * (a 1)⁻¹) *
          qTheta (q ^ 2) (q * a 1 * b i)) =
        qTheta (q ^ 2) (q * a 0 * (a 1)⁻¹) * qTheta (q ^ 2) q *
          qTheta (q ^ 2) (q * a 2 * (a 1)⁻¹) *
          (∏ i : Fin 3, qTheta (q ^ 2) (q * a 1 * b i)) := by
      rw [Finset.prod_mul_distrib, Fin.prod_univ_three]
      simp only [mul_inv_cancel_right₀ (ha0 1)]
    have hprod0 : (∏ i : Fin 3, qTheta (q ^ 2) (q * a i * (a 0)⁻¹) *
          qTheta (q ^ 2) (q * a 0 * b i)) =
        qTheta (q ^ 2) q * qTheta (q ^ 2) (q * a 0 * (a 1)⁻¹) *
          qTheta (q ^ 2) (q * a 2 * (a 0)⁻¹) *
          (∏ i : Fin 3, qTheta (q ^ 2) (q * a 0 * b i)) := by
      rw [Finset.prod_mul_distrib, Fin.prod_univ_three]
      simp only [mul_inv_cancel_right₀ (ha0 0), href01]
    rw [hprod1, hprod0,
      Fin.prod_univ_three (fun i ↦ ∏ j : Fin 3, qTheta (q ^ 2) (q * a i * b j)),
      TauCeti.qTheta_eq_qTheta_sq_mul hq1 (a 0 * (a 1)⁻¹), ← mul_assoc q (a 0) (a 1)⁻¹]
    linear_combination qTheta (q ^ 2) q * qTheta (q ^ 2) (q * a 0 * (a 1)⁻¹) *
        (∏ i : Fin 3, qTheta (q ^ 2) (q * a 0 * b i)) *
        (∏ i : Fin 3, qTheta (q ^ 2) (q * a 1 * b i)) *
      duality_rhs_three_term hq0 hq1 ha0 hb0 hbal
  have hqq_split : qPochhammerInf q q =
      qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [QCalculus.qPochhammerInf_eq_mul_even_odd q hq1, ← sq]
  have hden_split : ∀ i j, qPochhammerInf (a i * b j) q =
      qPochhammerInf (a i * b j) (q ^ 2) * qPochhammerInf (q * a i * b j) (q ^ 2) := fun i j ↦ by
    rw [QCalculus.qPochhammerInf_eq_mul_even_odd _ hq1,
      show a i * b j * q = q * a i * b j by ring]
  have hnum_theta : (∏ i : Fin 3, ∏ j : Fin 3, qTheta (q ^ 2) (q * a i * b j)) =
      (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (q * a i * b j) (q ^ 2)) *
        (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (q * (a i)⁻¹ * (b j)⁻¹) (q ^ 2)) := by
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq2,
      show q ^ 2 * (q * a i * b j)⁻¹ = q * (a i)⁻¹ * (b j)⁻¹ by
        field_simp [hq0, ha0 i, hb0 j]]
  have hden_prod : (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) q) =
      (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) (q ^ 2)) *
        (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (q * a i * b j) (q ^ 2)) := by
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hden_split i j
  have hden_a : (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) (q ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      left_ne_zero_of_mul (hden_split i j ▸ hden i j)
  have hden_qa : (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (q * a i * b j) (q ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      right_ne_zero_of_mul (hden_split i j ▸ hden i j)
  have hmain_rhs : mainRHS q a b =
      (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (q * (a i)⁻¹ * (b j)⁻¹) (q ^ 2)) /
        (∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) (q ^ 2)) := by
    rw [mainRHS_def]
    simp_rw [Finset.prod_div_distrib]
  have ha01' : qTheta q (a 0 / a 1) ≠ 0 := by rwa [div_eq_mul_inv]
  rw [genGasperRHS_def, hnum, TauCeti.qTheta_sq_self_eq_qPochhammerInf hq1, hqq_split,
    hnum_theta, hden_prod, hmain_rhs]
  field_simp [hqq2, hqq12, ha0 1, ha01, ha01', hden_a, hden_qa]

end Papers.arxiv_2606_29409
