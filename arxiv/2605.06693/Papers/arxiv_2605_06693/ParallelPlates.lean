module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v1), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2605_06693.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Scalar Parallel-Plate Casimir Benchmark and Zeta Continuation

Formalization of Section 7 (`sec:parallel-plates`) and Appendix A (`app:parallel-zeta`) of
`arXiv:2605.06693v1` (*A Quadratic-Form Representation of the Scalar Casimir Trace from
Codimension-Three Riesz Reduction*):
- Finite lateral box $B_{L,a} = \mathbb{T}_L^2 \times [0, a]$ with Dirichlet eigenvalues
  `plateEigenvalue` ($\lambda_{\mathbf{m},n}$) and heat-regularized stochastic Casimir trace
  `finiteBoxCasimirTrace` ($\mathbb{E}[U_\tau]$).
- Zeta-regularized large-area expression `plateZetaExpression` ($E(s)/A$), two-dimensional
  transverse momentum integral identity, evaluation in the convergence region $\mathrm{Re}(s) > 2$,
  and analytic continuation to $s = 0$ via $\Gamma(-3/2)/\Gamma(-1/2) = -2/3$ and
  $\zeta(-3) = 1/120$.
- Large-area scalar Casimir energy per unit area `scalarCasimirPerArea`, $N$-channel scaling
  `multiChannelCasimirPerArea`, two-channel specialization ($N = 2$), and $A = n^2 a^2$ area
  normalization.

## Main declarations

- `Papers.arxiv_2605_06693.plateEigenvalue`, `plateEigenvalue_pos`,
  `summable_exp_neg_plateEigenvalue`, `summable_finiteBoxCasimirTerm`, `finiteBoxCasimirTrace`
- `Papers.arxiv_2605_06693.plateZetaExpression`, `plate_dimensional_integral_two`,
  `plate_zeta_sum_eq_re`, `complexGamma_neg_three_half_div_neg_one_half`,
  `riemannZeta_neg_three`, `plateZetaExpression_zero`
- `Papers.arxiv_2605_06693.scalarCasimirPerArea`, `multiChannelCasimirPerArea`,
  `multiChannelCasimirPerArea_eq`, `twoChannelCasimirPerArea_eq`,
  `multiChannelCasimir_area_norm`, `twoChannelCasimir_area_norm`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v1`):
- Section 7.1 (`Finite lateral box`): `plateEigenvalue` (`\eqref{eq:plate-eigenvalues}`),
  `finiteBoxCasimirTrace` (`\eqref{eq:finite-box-trace}`).
- Section 7.2 (`Large-area scalar result`): `scalarCasimirPerArea`
  (`\eqref{eq:scalar-casimir-per-area}`, `\eqref{eq:expected-stochastic-per-area-scalar}`),
  `multiChannelCasimirPerArea_eq` (`\eqref{eq:expected-stochastic-per-area-N}`),
  `twoChannelCasimirPerArea_eq` (`\eqref{eq:two-channel-plate-energy}`).
- Section 7.3 (`The A = n^2 a^2 normalization`): `multiChannelCasimir_area_norm`
  (`\eqref{eq:expected-stochastic-n-a}`), `twoChannelCasimir_area_norm`
  (`\eqref{eq:expected-stochastic-two-channel-na}`).
- Appendix A: `plate_dimensional_integral_two`
  (`\eqref{eq:dimensional-integral}` at $d = 2$), `plateZetaExpression` and
  `plate_zeta_sum_eq_re` (`\eqref{eq:zeta-regularized-plate}`–`\eqref{eq:plate-zeta-expression}`),
  `complexGamma_neg_three_half_div_neg_one_half`, `riemannZeta_neg_three`, and
  `plateZetaExpression_zero` (`\eqref{eq:scalar-plate-result-app}`).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_06693

/-! ### 1. Finite Lateral Box Spectrum and Heat-Regulated Casimir Trace -/

/-- Eigenvalue $\lambda_{\mathbf{m},n} = (2\pi/L)^2 |\mathbf{m}|^2 + (\pi(n+1)/a)^2$ of the
Dirichlet–periodic Laplacian $-\Delta_{\mathbb{T}_L^2} - \partial_z^2$ on
$B_{L,a} = \mathbb{T}_L^2 \times [0, a]$, indexed by $\mathbf{m} \in \mathbb{Z}^2$ and
$n + 1 \in \mathbb{N}_+$. -/
@[expose] noncomputable def plateEigenvalue (L a : ℝ) (m : Fin 2 → ℤ) (n : ℕ) : ℝ :=
  (2 * Real.pi / L) ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) +
    (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2

theorem plateEigenvalue_def (L a : ℝ) (m : Fin 2 → ℤ) (n : ℕ) :
    plateEigenvalue L a m n =
      (2 * Real.pi / L) ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) +
        (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2 :=
  rfl

/-- Lower spectral bound $\lambda_{\mathbf{m},n} \ge (\pi / a)^2$ for $L > 0$ and $a > 0$. -/
theorem plateEigenvalue_pos {L a : ℝ} (_hL : 0 < L) (ha : 0 < a) (m : Fin 2 → ℤ) (n : ℕ) :
    (Real.pi / a) ^ 2 ≤ plateEigenvalue L a m n := by
  rw [plateEigenvalue_def]
  have hlat : 0 ≤ (2 * Real.pi / L) ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) := by positivity
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hdiv : Real.pi / a ≤ Real.pi * ((n + 1 : ℕ) : ℝ) / a := by
    gcongr
    nlinarith [Real.pi_pos]
  have hsq : (Real.pi / a) ^ 2 ≤ (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2 := by
    gcongr
  linarith

/-- Strict positivity $0 < \lambda_{\mathbf{m},n}$ for $L > 0$ and $a > 0$. -/
theorem plateEigenvalue_strictPos {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (m : Fin 2 → ℤ) (n : ℕ) :
    0 < plateEigenvalue L a m n :=
  lt_of_lt_of_le (by positivity) (plateEigenvalue_pos hL ha m n)

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hx : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (HurwitzZeta.hasSum_int_evenKernel (0 : ℝ) hx).summable.congr fun k ↦ ?_
  congr 1
  simp only [add_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Summability of the heat-kernel trace $\sum_{\mathbf{m} \in \mathbb{Z}^2, n \in \mathbb{N}}
e^{-\tau \lambda_{\mathbf{m},n}}$ on $B_{L,a}$ for $L, a, \tau > 0$. -/
theorem summable_exp_neg_plateEigenvalue {L a τ : ℝ} (hL : 0 < L) (ha : 0 < a) (hτ : 0 < τ) :
    Summable (fun p : (Fin 2 → ℤ) × ℕ ↦ Real.exp (-τ * plateEigenvalue L a p.1 p.2)) := by
  have hc1 : 0 < τ * (2 * Real.pi / L) ^ 2 := by positivity
  have hc2 : 0 < τ * (Real.pi / a) ^ 2 := by positivity
  have h1 := summable_exp_neg_mul_int_sq hc1
  have h2 := ((summable_nat_add_iff 1).mpr
    ((summable_exp_neg_mul_int_sq hc2).comp_injective Nat.cast_injective))
  have h12 : Summable (fun q : ℤ × ℤ ↦
      Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (q.1 : ℝ) ^ 2) *
        Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (q.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
  have h123 : Summable (fun r : (ℤ × ℤ) × ℕ ↦
      (Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (r.1.1 : ℝ) ^ 2) *
        Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (r.1.2 : ℝ) ^ 2)) *
        Real.exp (-(τ * (Real.pi / a) ^ 2) * (((r.2 + 1 : ℕ) : ℤ) : ℝ) ^ 2)) :=
    h12.mul_of_nonneg h2
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (fun _ ↦ Real.exp_nonneg _)
  let e : ((Fin 2 → ℤ) × ℕ) ≃ ((ℤ × ℤ) × ℕ) :=
    { toFun := fun p ↦ ((p.1 0, p.1 1), p.2)
      invFun := fun r ↦ (![r.1.1, r.1.2], r.2)
      left_inv := fun p ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun r ↦ by
        rcases r with ⟨⟨a₀, a₁⟩, n⟩
        rfl }
  refine (e.summable_iff.mpr h123).congr fun p ↦ ?_
  change (Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (p.1 0 : ℝ) ^ 2) *
        Real.exp (-(τ * (2 * Real.pi / L) ^ 2) * (p.1 1 : ℝ) ^ 2)) *
        Real.exp (-(τ * (Real.pi / a) ^ 2) * (((p.2 + 1 : ℕ) : ℤ) : ℝ) ^ 2) =
      Real.exp (-τ * plateEigenvalue L a p.1 p.2)
  rw [← Real.exp_add, ← Real.exp_add, plateEigenvalue_def]
  congr 1
  push_cast
  ring

/-- Summability of the heat-regulated Casimir trace summand
$\lambda_{\mathbf{m},n}^{1/2} e^{-\tau \lambda_{\mathbf{m},n}}$ for $L, a, \tau > 0$. -/
theorem summable_finiteBoxCasimirTerm {L a τ : ℝ} (hL : 0 < L) (ha : 0 < a) (hτ : 0 < τ) :
    Summable (fun p : (Fin 2 → ℤ) × ℕ ↦
      (plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * plateEigenvalue L a p.1 p.2)) := by
  have hhalf : 0 < τ / 2 := half_pos hτ
  refine Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (Real.rpow_nonneg (plateEigenvalue_strictPos hL ha p.1 p.2).le _)
      (Real.exp_nonneg _))
    (fun p ↦ ?_)
    ((summable_exp_neg_plateEigenvalue hL ha hhalf).mul_left (1 + (τ / 2)⁻¹))
  set x := plateEigenvalue L a p.1 p.2
  have hx : 0 ≤ x := (plateEigenvalue_strictPos hL ha p.1 p.2).le
  have hrpow : x ^ (1 / 2 : ℝ) ≤ 1 + x := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx]
  have hx_exp : x ≤ (τ / 2)⁻¹ * Real.exp ((τ / 2) * x) := by
    have h1 := Real.add_one_le_exp ((τ / 2) * x)
    have h2 : (τ / 2) * x ≤ Real.exp ((τ / 2) * x) := by linarith
    have hinv : 0 < (τ / 2)⁻¹ := inv_pos.mpr hhalf
    calc
      x = (τ / 2)⁻¹ * ((τ / 2) * x) := by field_simp
      _ ≤ (τ / 2)⁻¹ * Real.exp ((τ / 2) * x) := mul_le_mul_of_nonneg_left h2 hinv.le
  have hexp_split : Real.exp (-τ * x) = Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : Real.exp ((τ / 2) * x) * Real.exp (-(τ / 2) * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hle1 : Real.exp (-(τ / 2) * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc
    x ^ (1 / 2 : ℝ) * Real.exp (-τ * x)
        ≤ (1 + x) * Real.exp (-τ * x) :=
      mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
    _ = Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x) +
          x * (Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x)) := by
      rw [hexp_split]
      ring
    _ ≤ 1 * Real.exp (-(τ / 2) * x) +
          ((τ / 2)⁻¹ * Real.exp ((τ / 2) * x)) *
            (Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x)) := by
      gcongr
    _ = (1 + (τ / 2)⁻¹) * Real.exp (-(τ / 2) * x) := by
      calc
        1 * Real.exp (-(τ / 2) * x) +
            ((τ / 2)⁻¹ * Real.exp ((τ / 2) * x)) *
              (Real.exp (-(τ / 2) * x) * Real.exp (-(τ / 2) * x))
            = Real.exp (-(τ / 2) * x) +
                (τ / 2)⁻¹ * (Real.exp ((τ / 2) * x) * Real.exp (-(τ / 2) * x)) *
                  Real.exp (-(τ / 2) * x) := by ring
        _ = (1 + (τ / 2)⁻¹) * Real.exp (-(τ / 2) * x) := by rw [hprod]; ring

/-- Heat-regulated stochastic Casimir trace
$\mathbb{E}[U_\tau] = \frac{\hbar c}{2} \sum_{\mathbf{m} \in \mathbb{Z}^2} \sum_{n=1}^\infty
\lambda_{\mathbf{m},n}^{1/2} e^{-\tau \lambda_{\mathbf{m},n}}$ on the finite lateral box
$B_{L,a} = \mathbb{T}_L^2 \times [0, a]$. -/
@[expose] noncomputable def finiteBoxCasimirTrace (hbar c L a τ : ℝ) : ℝ :=
  (hbar * c / 2) *
    ∑' p : (Fin 2 → ℤ) × ℕ,
      (plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
        Real.exp (-τ * plateEigenvalue L a p.1 p.2)

theorem finiteBoxCasimirTrace_def (hbar c L a τ : ℝ) :
    finiteBoxCasimirTrace hbar c L a τ =
      (hbar * c / 2) *
        ∑' p : (Fin 2 → ℤ) × ℕ,
          (plateEigenvalue L a p.1 p.2) ^ (1 / 2 : ℝ) *
            Real.exp (-τ * plateEigenvalue L a p.1 p.2) :=
  rfl

/-! ### 2. Appendix A: Zeta-Regularized Large-Area Derivation -/

/-- Zeta-regularized parallel-plate energy per unit area
$\frac{E(s)}{A} = \frac{\hbar c}{2} \mu^{2s} \frac{1}{4\pi}
\frac{\Gamma(s - 3/2)}{\Gamma(s - 1/2)} \left(\frac{\pi}{a}\right)^{3 - 2s} \zeta(2s - 3)$
(`eq:plate-zeta-expression`). -/
@[expose] noncomputable def plateZetaExpression (hbar c mu a : ℝ) (s : ℂ) : ℂ :=
  ((hbar * c / 2 : ℝ) : ℂ) * (mu : ℂ) ^ (2 * s) * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
    (Complex.Gamma (s - 3 / 2) / Complex.Gamma (s - 1 / 2)) *
    (((Real.pi / a : ℝ) : ℂ)) ^ (3 - 2 * s) * riemannZeta (2 * s - 3)

theorem plateZetaExpression_def (hbar c mu a : ℝ) (s : ℂ) :
    plateZetaExpression hbar c mu a s =
      ((hbar * c / 2 : ℝ) : ℂ) * (mu : ℂ) ^ (2 * s) * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        (Complex.Gamma (s - 3 / 2) / Complex.Gamma (s - 1 / 2)) *
        (((Real.pi / a : ℝ) : ℂ)) ^ (3 - 2 * s) * riemannZeta (2 * s - 3) :=
  rfl

/-- Schwinger proper-time representation
$a^{-s} = \Gamma(s)^{-1} \int_0^\infty t^{s-1} e^{-t a}\,dt$ for $s > 0$ and $a > 0$. -/
private lemma schwinger_rpow_identity {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    a ^ (-s) = (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) := by
  have hint : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) = a ^ (-s) * Real.Gamma s := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s - 1) (b := a)
      zero_lt_one (by linarith) ha
    have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) =
        ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-a * t ^ (1 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.rpow_one]
      congr 2
      ring
    rw [hcongr, h]
    have hq : (s - 1 + 1) / (1 : ℝ) = s := by ring
    have hq' : -(s - 1 + 1) / (1 : ℝ) = -s := by ring
    rw [hq, hq']
    ring
  rw [hint]
  have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  field_simp

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi' {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t * a)) (Ioi (0 : ℝ)) := by
  have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := s - 1) (b := a)
    (by linarith) zero_lt_one ha
  refine h0.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one]
  congr 2
  ring

private lemma gaussian_fin2_integral {t : ℝ} (ht : 0 < t) :
    ∫ x : Fin 2 → ℝ, Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2)) = Real.pi / t := by
  have heq : (fun x : Fin 2 → ℝ ↦ Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2))) =
      fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, Real.exp (-t * (x i) ^ 2) := by
    ext x
    rw [Fin.prod_univ_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_fintype_prod_volume_eq_pow (fun u : ℝ ↦ Real.exp (-t * u ^ 2)),
    integral_gaussian t, Fintype.card_fin, Real.sq_sqrt (by positivity)]

/-- Two-dimensional dimensional momentum integral (`eq:dimensional-integral` at $d = 2$):
for $m > 0$ and $\nu > 1$,
$\int_{\mathbb{R}^2} \frac{d^2 k}{(2\pi)^2} (\|k\|^2 + m^2)^{-\nu}
= \frac{1}{4\pi} \frac{\Gamma(\nu - 1)}{\Gamma(\nu)} (m^2)^{1 - \nu}$. -/
theorem plate_dimensional_integral_two {m ν : ℝ} (hm : 0 < m) (hν : 1 < ν) :
    ∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ * (‖k‖ ^ 2 + m ^ 2) ^ (-ν) =
      (1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) * (m ^ 2) ^ (1 - ν) := by
  have hν_pos : 0 < ν := by linarith
  have hν1_pos : 0 < ν - 1 := sub_pos.mpr hν
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hG_pos : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν_pos
  have hG1_pos : 0 < Real.Gamma (ν - 1) := Real.Gamma_pos_of_pos hν1_pos
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  rw [← hmp.integral_comp' (fun k : EuclideanSpace ℝ (Fin 2) ↦
    ((2 * Real.pi) ^ 2)⁻¹ * (‖k‖ ^ 2 + m ^ 2) ^ (-ν))]
  have hnorm : ∀ x : Fin 2 → ℝ,
      ‖MeasurableEquiv.toLp 2 (Fin 2 → ℝ) x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    rw [MeasurableEquiv.coe_toLp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  let f : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦
    ((2 * Real.pi) ^ 2)⁻¹ * (Real.Gamma ν)⁻¹ *
      (p.2 ^ (ν - 1) * Real.exp (-p.2 * (p.1 0 ^ 2 + p.1 1 ^ 2 + m ^ 2)))
  have hf_meas : Measurable f := by
    unfold f
    fun_prop
  have hlhs : ∀ x : Fin 2 → ℝ,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f (x, t)) =
        ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν)) := by
    intro x
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + m ^ 2 := by positivity
    have hint : IntegrableOn (fun t ↦ f (x, t)) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi' hν_pos hpos).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      dsimp only [f]
      rw [integral_const_mul, schwinger_rpow_identity hν_pos hpos]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [f]
      positivity
  have hrhs : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (f (x, t)) =
      ENNReal.ofReal ((1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) *
        (m ^ 2) ^ (1 - ν)) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (f (x, t)) =
          ENNReal.ofReal (((1 / (4 * Real.pi)) * (Real.Gamma ν)⁻¹) *
            (t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2))) := by
      intro t (ht : 0 < t)
      have heq_x : (fun x : Fin 2 → ℝ ↦ f (x, t)) =
          fun x ↦ (((2 * Real.pi) ^ 2)⁻¹ * (Real.Gamma ν)⁻¹ *
            t ^ (ν - 1) * Real.exp (-t * m ^ 2)) *
            Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2)) := by
        ext x
        dsimp only [f]
        have hexp : Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2)) =
            Real.exp (-t * m ^ 2) * Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      have hint_x : Integrable (fun x : Fin 2 → ℝ ↦ f (x, t)) := by
        rw [heq_x]
        have hprod : Integrable (fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, Real.exp (-t * (x i) ^ 2)) :=
          Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ht
        have hcongr_int : Integrable (fun x : Fin 2 → ℝ ↦ Real.exp (-t * (x 0 ^ 2 + x 1 ^ 2))) := by
          refine hprod.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Fin.prod_univ_two, ← Real.exp_add]
          congr 1
          ring
        exact hcongr_int.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (Eventually.of_forall fun x ↦ by dsimp only [f]; positivity)]
      congr 1
      rw [heq_x, integral_const_mul, gaussian_fin2_integral ht]
      have ht_pow : t ^ (ν - 1) * t⁻¹ = t ^ (ν - 1 - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
        congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc
        ((2 * Real.pi) ^ 2)⁻¹ * (Real.Gamma ν)⁻¹ * t ^ (ν - 1) * Real.exp (-t * m ^ 2) *
            (Real.pi / t)
            = (1 / (4 * Real.pi)) * (Real.Gamma ν)⁻¹ * (t ^ (ν - 1) * t⁻¹) *
                Real.exp (-t * m ^ 2) := by
          field_simp
          ring
        _ = (1 / (4 * Real.pi)) * (Real.Gamma ν)⁻¹ *
              (t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2)) := by
          rw [ht_pow]
          ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hint_t : IntegrableOn (fun t : ℝ ↦
        ((1 / (4 * Real.pi)) * (Real.Gamma ν)⁻¹) *
          (t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2))) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi' hν1_pos hm2).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t]
    · congr 1
      have hschw := schwinger_rpow_identity hν1_pos hm2
      rw [integral_const_mul]
      have hG1 : Real.Gamma (ν - 1) ≠ 0 := hG1_pos.ne'
      have hsub : 1 / (4 * Real.pi) * (Real.Gamma ν)⁻¹ *
            ∫ t in Ioi (0 : ℝ), t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2) =
          1 / (4 * Real.pi) * (Real.Gamma (ν - 1) / Real.Gamma ν) *
            ((Real.Gamma (ν - 1))⁻¹ *
              ∫ t in Ioi (0 : ℝ), t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2)) := by
        set J : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (ν - 1 - 1) * Real.exp (-t * m ^ 2)
        field_simp
      rw [hsub, ← hschw, show -(ν - 1) = 1 - ν by ring]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      positivity
  have htonelli : ∫⁻ x : Fin 2 → ℝ,
      ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν)) =
      ENNReal.ofReal ((1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) *
        (m ^ 2) ^ (1 - ν)) := by
    calc
      ∫⁻ x : Fin 2 → ℝ,
          ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν))
          = ∫⁻ x : Fin 2 → ℝ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f (x, t)) :=
        lintegral_congr fun x ↦ (hlhs x).symm
      _ = ∫⁻ p : (Fin 2 → ℝ) × ℝ, ENNReal.ofReal (f p)
            ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
        (lintegral_prod (fun p ↦ ENNReal.ofReal (f p)) hf_meas.ennreal_ofReal.aemeasurable).symm
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal (f (x, t)) :=
        lintegral_prod_symm _ hf_meas.ennreal_ofReal.aemeasurable
      _ = ENNReal.ofReal ((1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) *
            (m ^ 2) ^ (1 - ν)) := hrhs
  have hnonneg : ∀ᵐ x : Fin 2 → ℝ,
      0 ≤ ((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν) :=
    Eventually.of_forall fun x ↦ by positivity
  have haes : AEStronglyMeasurable
      (fun x : Fin 2 → ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν)) volume := by
    have hcont : Continuous (fun x : Fin 2 → ℝ ↦
        ((2 * Real.pi) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + m ^ 2) ^ (-ν)) := by
      refine continuous_const.mul (Continuous.rpow_const ?_ fun x ↦ Or.inl ?_)
      · exact (((continuous_apply (0 : Fin 2)).pow 2).add
          ((continuous_apply (1 : Fin 2)).pow 2)).add continuous_const
      · positivity
    exact hcont.aestronglyMeasurable
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrhs_nonneg :
      0 ≤ (1 / (4 * Real.pi)) * (Real.Gamma (ν - 1) / Real.Gamma ν) * (m ^ 2) ^ (1 - ν) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg hG1_pos.le hG_pos.le))
      (Real.rpow_nonneg hm2.le _)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg haes, htonelli,
    ENNReal.toReal_ofReal hrhs_nonneg]

/-- In the convergence half-line $s > 2$ ($s \in \mathbb{R}$, $\mu > 0$, $a > 0$), the regularized
mode sum of 2D momentum integrals equals the real part of `plateZetaExpression`
(`eq:zeta-regularized-plate`–`eq:plate-zeta-expression`). -/
theorem plate_zeta_sum_eq_re {hbar c mu a s : ℝ}
    (hmu : 0 < mu) (ha : 0 < a) (hs : 2 < s) :
    (hbar * c / 2) * mu ^ (2 * s) *
      (∑' n : ℕ, ∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ *
          (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 - s)) =
      (plateZetaExpression hbar c mu a (s : ℂ)).re := by
  have hν : 1 < s - 1 / 2 := by linarith
  have hterm : ∀ n : ℕ,
      (∫ k : EuclideanSpace ℝ (Fin 2),
        ((2 * Real.pi) ^ 2)⁻¹ *
          (‖k‖ ^ 2 + (Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (1 / 2 - s)) =
      (1 / (4 * Real.pi)) * (Real.Gamma (s - 3 / 2) / Real.Gamma (s - 1 / 2)) *
        ((Real.pi / a) ^ (3 - 2 * s) * ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * s)) := by
    intro n
    have hm : 0 < Real.pi * ((n + 1 : ℕ) : ℝ) / a := by positivity
    have hint := plate_dimensional_integral_two hm hν
    have hexp1 : -(s - 1 / 2) = 1 / 2 - s := by ring
    have hexp2 : s - 1 / 2 - 1 = s - 3 / 2 := by ring
    have hexp3 : 1 - (s - 1 / 2) = 3 / 2 - s := by ring
    rw [hexp1, hexp2, hexp3] at hint
    rw [hint]
    have hpow : ((Real.pi * ((n + 1 : ℕ) : ℝ) / a) ^ 2) ^ (3 / 2 - s) =
        (Real.pi / a) ^ (3 - 2 * s) * ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * s) := by
      rw [← Real.rpow_natCast (Real.pi * ((n + 1 : ℕ) : ℝ) / a) 2,
        ← Real.rpow_mul (by positivity)]
      norm_cast
      rw [show (2 : ℝ) * (3 / 2 - s) = 3 - 2 * s by ring,
        show Real.pi * ((n + 1 : ℕ) : ℝ) / a = (Real.pi / a) * ((n + 1 : ℕ) : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    rw [hpow]
  simp_rw [hterm, tsum_mul_left]
  have hzeta_re : (riemannZeta (2 * (s : ℂ) - 3)).re =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * s) := by
    have hs_re : 1 < (2 * (s : ℂ) - 3).re := by
      simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
      linarith
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
    have hcast : (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (2 * (s : ℂ) - 3)) =
        (((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * s)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hcast_n : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      have hcast_exp : 2 * (s : ℂ) - 3 = ((2 * s - 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast_n, hcast_exp, ← Complex.ofReal_cpow hn_pos.le, one_div,
        ← Complex.ofReal_inv, ← Real.rpow_neg hn_pos.le]
      congr 2
      ring
    rw [hcast, Complex.ofReal_re]
  rw [plateZetaExpression_def]
  have h1 : ((mu : ℂ) ^ (2 * (s : ℂ))) = (((mu ^ (2 * s) : ℝ) : ℂ)) := by
    rw [show 2 * (s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hmu.le]
  have h2 : Complex.Gamma ((s : ℂ) - 3 / 2) = ((Real.Gamma (s - 3 / 2) : ℝ) : ℂ) := by
    rw [show (s : ℂ) - 3 / 2 = ((s - 3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  have h3 : Complex.Gamma ((s : ℂ) - 1 / 2) = ((Real.Gamma (s - 1 / 2) : ℝ) : ℂ) := by
    rw [show (s : ℂ) - 1 / 2 = ((s - 1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  have h4 : (((Real.pi / a : ℝ) : ℂ)) ^ (3 - 2 * (s : ℂ)) =
      ((((Real.pi / a) ^ (3 - 2 * s) : ℝ) : ℂ)) := by
    rw [show 3 - 2 * (s : ℂ) = ((3 - 2 * s : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (by positivity)]
  rw [h1, h2, h3, h4]
  have hcast_pref :
      ((hbar * c / 2 : ℝ) : ℂ) * ((mu ^ (2 * s) : ℝ) : ℂ) * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (((Real.Gamma (s - 3 / 2) : ℝ) : ℂ) / ((Real.Gamma (s - 1 / 2) : ℝ) : ℂ)) *
          (((Real.pi / a) ^ (3 - 2 * s) : ℝ) : ℂ) =
        (((hbar * c / 2 * mu ^ (2 * s) * (1 / (4 * Real.pi)) *
            (Real.Gamma (s - 3 / 2) / Real.Gamma (s - 1 / 2)) *
            (Real.pi / a) ^ (3 - 2 * s) : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hcast_pref, Complex.re_ofReal_mul, hzeta_re]
  ring

/-- Ratio of Gamma values $\Gamma(-3/2) / \Gamma(-1/2) = -2/3$ used in Appendix A. -/
theorem complexGamma_neg_three_half_div_neg_one_half :
    Complex.Gamma (-3 / 2 : ℂ) / Complex.Gamma (-1 / 2 : ℂ) = -2 / 3 := by
  have hstep : Complex.Gamma (-1 / 2 : ℂ) = (-3 / 2 : ℂ) * Complex.Gamma (-3 / 2 : ℂ) := by
    have heq : (-1 / 2 : ℂ) = (-3 / 2 : ℂ) + 1 := by norm_num
    rw [heq, Complex.Gamma_add_one (-3 / 2 : ℂ) (by norm_num)]
  have hne : Complex.Gamma (-3 / 2 : ℂ) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m h ↦ ?_
    have hre := congrArg Complex.re h
    have hre_lhs : ((-3 / 2 : ℂ)).re = (-3 / 2 : ℝ) := by norm_num
    have hre_rhs : (-(m : ℂ)).re = -(m : ℝ) := by simp
    rw [hre_lhs, hre_rhs] at hre
    have h2 : (3 : ℝ) = 2 * (m : ℝ) := by linarith
    have hm2 : 3 = 2 * m := by exact_mod_cast h2
    omega
  rw [hstep]
  calc
    Complex.Gamma (-3 / 2 : ℂ) / ((-3 / 2 : ℂ) * Complex.Gamma (-3 / 2 : ℂ))
        = (-3 / 2 : ℂ)⁻¹ := by
      rw [mul_comm (-3 / 2 : ℂ) _, div_mul_eq_div_div, div_self hne, one_div]
    _ = -2 / 3 := by norm_num

/-- Special value $\zeta(-3) = 1 / 120$ obtained from the Riemann zeta functional equation
at $s = 4$ and $\zeta(4) = \pi^4 / 90$. -/
theorem riemannZeta_neg_three :
    riemannZeta (-3 : ℂ) = 1 / 120 := by
  have h4 : ∀ n : ℕ, (4 : ℂ) ≠ -n := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [re_ofNat, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfunc := riemannZeta_one_sub h4 (by norm_num : (4 : ℂ) ≠ 1)
  have h14 : (1 : ℂ) - 4 = -3 := by norm_num
  rw [h14] at hfunc
  have hG4 : Complex.Gamma (4 : ℂ) = 6 := by
    rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  have hcos : Complex.cos ((Real.pi : ℂ) * 4 / 2) = 1 := by
    have harg : (Real.pi : ℂ) * 4 / 2 = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; ring
    rw [harg, ← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
  have hpow : (2 * (Real.pi : ℂ)) ^ (-(4 : ℂ)) = ((16 * (Real.pi : ℂ) ^ 4))⁻¹ := by
    rw [show (-(4 : ℂ)) = -((4 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    ring
  rw [hfunc, hG4, hcos, riemannZeta_four, hpow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  norm_num

/-- Analytic continuation of `plateZetaExpression` to $s = 0$ (`eq:scalar-plate-result-app`):
$\frac{E(0)}{A} = -\frac{\pi^2 \hbar c}{1440 a^3}$, independent of the scale $\mu$. -/
theorem plateZetaExpression_zero (hbar c mu a : ℝ) :
    plateZetaExpression hbar c mu a 0 =
      ((-(Real.pi ^ 2 * hbar * c) / (1440 * a ^ 3) : ℝ) : ℂ) := by
  rw [plateZetaExpression_def]
  have h0 : (2 : ℂ) * 0 = 0 := mul_zero _
  have hs1 : (0 : ℂ) - 3 / 2 = (-3 / 2 : ℂ) := by norm_num
  have hs2 : (0 : ℂ) - 1 / 2 = (-1 / 2 : ℂ) := by norm_num
  have hs3 : (3 : ℂ) - 2 * (0 : ℂ) = 3 := by norm_num
  have hs4 : (2 : ℂ) * (0 : ℂ) - 3 = -3 := by norm_num
  rw [h0, Complex.cpow_zero, hs1, hs2]
  rw [show (3 : ℂ) - 0 = 3 by norm_num, show (0 : ℂ) - 3 = -3 by norm_num,
    complexGamma_neg_three_half_div_neg_one_half, riemannZeta_neg_three]
  have hpow3 : (((Real.pi / a : ℝ) : ℂ)) ^ (3 : ℂ) = (((Real.pi ^ 3 / a ^ 3 : ℝ) : ℂ)) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    ring
  rw [hpow3]
  push_cast
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    field_simp
    ring

/-! ### 3. Large-Area Scalar Result, Multi-Channel Scaling, and Area Normalization -/

/-- Large-area scalar Dirichlet Casimir finite part per unit area
$E_{\mathrm{Cas}}^{(1)} / A = -\frac{\pi^2 \hbar c}{1440 a^3}$
(`eq:scalar-casimir-per-area`, `eq:expected-stochastic-per-area-scalar`). -/
@[expose] noncomputable def scalarCasimirPerArea (hbar c a : ℝ) : ℝ :=
  -(Real.pi ^ 2 * hbar * c) / (1440 * a ^ 3)

theorem scalarCasimirPerArea_def (hbar c a : ℝ) :
    scalarCasimirPerArea hbar c a = -(Real.pi ^ 2 * hbar * c) / (1440 * a ^ 3) :=
  rfl

/-- Agreement between the zeta-regularized limit at $s = 0$ and `scalarCasimirPerArea`. -/
theorem plateZetaExpression_zero_eq_scalarCasimirPerArea (hbar c mu a : ℝ) :
    plateZetaExpression hbar c mu a 0 = ((scalarCasimirPerArea hbar c a : ℝ) : ℂ) := by
  rw [plateZetaExpression_zero, scalarCasimirPerArea_def]

/-- $N$-channel large-area scalar Casimir finite part per unit area
$\lim_{L \to \infty} A^{-1} \mathbb{E}[U_{\mathcal{R}}^{(N)}]
= N \cdot (E_{\mathrm{Cas}}^{(1)} / A)$. -/
@[expose] noncomputable def multiChannelCasimirPerArea (N : ℕ) (hbar c a : ℝ) : ℝ :=
  (N : ℝ) * scalarCasimirPerArea hbar c a

theorem multiChannelCasimirPerArea_def (N : ℕ) (hbar c a : ℝ) :
    multiChannelCasimirPerArea N hbar c a = (N : ℝ) * scalarCasimirPerArea hbar c a :=
  rfl

/-- Explicit $N$-channel formula (`eq:expected-stochastic-per-area-N`):
$\lim_{L \to \infty} \frac{1}{A} \mathbb{E}[U_{\mathcal{R}}^{(N)}]
= -\frac{N \pi^2 \hbar c}{1440 a^3}$. -/
theorem multiChannelCasimirPerArea_eq (N : ℕ) (hbar c a : ℝ) :
    multiChannelCasimirPerArea N hbar c a =
      -((N : ℝ) * Real.pi ^ 2 * hbar * c) / (1440 * a ^ 3) := by
  rw [multiChannelCasimirPerArea_def, scalarCasimirPerArea_def]
  ring

/-- Two-channel specialization (`eq:two-channel-plate-energy`, $N = 2$):
$\frac{E_{\mathrm{Cas}}^{(2)}}{A} = -\frac{\pi^2 \hbar c}{720 a^3}$. -/
theorem twoChannelCasimirPerArea_eq (hbar c a : ℝ) :
    multiChannelCasimirPerArea 2 hbar c a = -(Real.pi ^ 2 * hbar * c) / (720 * a ^ 3) := by
  rw [multiChannelCasimirPerArea_eq]
  push_cast
  ring

/-- Area-normalized $N$-channel Casimir energy for $A = n^2 a^2$ (`eq:expected-stochastic-n-a`):
$\mathbb{E}[U_{\mathcal{R}}^{(N)}] = -\frac{n^2}{a} \frac{N \pi^2 \hbar c}{1440}$. -/
theorem multiChannelCasimir_area_norm (N : ℕ) (hbar c n : ℝ) {a : ℝ} (ha : a ≠ 0) :
    (n ^ 2 * a ^ 2) * multiChannelCasimirPerArea N hbar c a =
      -(n ^ 2 / a) * ((N : ℝ) * Real.pi ^ 2 * hbar * c / 1440) := by
  rw [multiChannelCasimirPerArea_eq]
  field_simp

/-- Area-normalized two-channel Casimir energy for $A = n^2 a^2$
(`eq:expected-stochastic-two-channel-na`):
$\mathbb{E}[U_{\mathcal{R}}^{(2)}] = -\frac{n^2}{a} \frac{\pi^2 \hbar c}{720}$. -/
theorem twoChannelCasimir_area_norm (hbar c n : ℝ) {a : ℝ} (ha : a ≠ 0) :
    (n ^ 2 * a ^ 2) * multiChannelCasimirPerArea 2 hbar c a =
      -(n ^ 2 / a) * (Real.pi ^ 2 * hbar * c / 720) := by
  rw [twoChannelCasimirPerArea_eq]
  field_simp

end Papers.arxiv_2605_06693
