module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Li, Yi Liu, Lin Wang, "Persistence of
   invariant graphs for twist maps under analytic perturbations", arXiv:2608.05239,
   https://arxiv.org/abs/2608.05239v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2608_05239.Defs
public import Papers.arxiv_2608_05239.Arithmetic
public import Papers.arxiv_2608_05239.StripAlg
public import Papers.arxiv_2608_05239.StripCohomology
public import Papers.arxiv_2608_05239.NewtonStep
public import Papers.arxiv_2608_05239.AnalyticNewton
public import Papers.arxiv_2608_05239.RescaledForce
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Persistence of Analytic Invariant Graphs (Main Theorem)

Optimal frequency-dependent strip widths $s_m = \frac{1}{8} N_m^{-\sigma}$, uniform frequency
threshold $N_*$, contraction-mapping construction of the analytic circle inverse $g_m$, Property
$A_\omega$ for $\Psi_m = v_m \circ g_m$, and the complete proof of Theorem 1 and Remark 1.4 of
Qi Li, Yi Liu, and Lin Wang, *Persistence of invariant graphs for twist maps under analytic
perturbations* (`arXiv:2608.05239`), proved under standard Lean axioms.

## Main declarations

- `optimalStripExp`, `optimalOrderExp`, `optimalStripWidth`: optimal strip-decay exponent
  $\sigma = (\alpha - 1) / (\alpha - \gamma)$, common exponential order
  $\kappa = 1 / (\alpha - \gamma)$, and strip width $s_m = \frac{1}{8} N_m^{-\sigma}$.
- `thresholdConst`, `uniformFrequencyThreshold`, `uniformFrequencyThreshold_spec`: explicit
  constant $C_*$ and uniform oscillation-frequency threshold $N_* \ge 1$ ensuring the Newton
  smallness condition for all $N \ge N_*$.
- `invIterate`, `analyticLiftInv`, `circleDiffeoOfStripPerturb`, `invariantGraphOfStripSol`,
  `hasPropertyA_of_stripSol`: Picard contraction inverse $g_m$ on $\mathbb{T}_{s_m/2}$, induced
  real-analytic circle diffeomorphism $h_m$, invariant graph function $\Psi_m = v_m \circ g_m$,
  and verification of Property $A_\omega$.
- `persistence_invariant_graph_analytic_perturbation`: Theorem 1, establishing
  persistence of analytic invariant graphs with Property $A_\omega$, $\|u_m'\|_{C^0} \to 0$,
  $\|f_m - T_\omega\|_{\alpha, L} \to 0$, and $\|f_m - T_\omega\|_{\alpha - \varepsilon, L} \to
  +\infty$ for every fixed $L > 0$ and every sequence $N_m \to \infty$.
- `persistence_every_large_integer_frequency`, `persistence_convergent_denominators`: Remark
  1.4, instantiating Theorem 1 at $N_m = m$ and $N_m = q_m(\omega)$.

## Source correspondence

From `Persistence_Analytic_IG_10.14.tex`:
- `\label{sec:newton-main-application}` & `\label{eq:newton-optimal-exponents}`,
  `\label{eq:graph-strip-smallness}` (lines 1331–1485): `optimalStripExp`, `optimalOrderExp`,
  `optimalStripWidth`, `thresholdConst`, `uniformFrequencyThreshold`,
  `uniformFrequencyThreshold_spec`, `invIterate`, `analyticLiftInv`,
  `circleDiffeoOfStripPerturb`, `invariantGraphOfStripSol`, `hasPropertyA_of_stripSol`.
- Theorem 1 (`\label{Th1}`, lines 297–322): `persistence_invariant_graph_analytic_perturbation`.
- Remark 1.4 (`\label{rem:integer-frequencies}`, lines 324–332):
  `persistence_every_large_integer_frequency`, `persistence_convergent_denominators`.

## Formalization Notes

None.
-/

public section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2608_05239

/-! ### 1. Optimal strip widths and uniform frequency threshold -/

/-- Optimal strip-width decay exponent $\sigma = (\alpha - 1) / (\alpha - \gamma)$. -/
noncomputable def optimalStripExp (α γ : ℝ) : ℝ := (α - 1) / (α - γ)

/-- Definitional formula for `optimalStripExp`. -/
theorem optimalStripExp_def (α γ : ℝ) : optimalStripExp α γ = (α - 1) / (α - γ) := by rfl

/-- Common stretched-exponential order $\kappa = 1 / (\alpha - \gamma)$. -/
noncomputable def optimalOrderExp (α γ : ℝ) : ℝ := 1 / (α - γ)

/-- Definitional formula for `optimalOrderExp`. -/
theorem optimalOrderExp_def (α γ : ℝ) : optimalOrderExp α γ = 1 / (α - γ) := by rfl

/-- Frequency-dependent analytic strip width $s_N = \frac{1}{8} N^{-\sigma}$. -/
noncomputable def optimalStripWidth (α γ : ℝ) (N : ℕ) : ℝ :=
  (1 / 8 : ℝ) * (N : ℝ) ^ (-optimalStripExp α γ)

/-- Definitional formula for `optimalStripWidth`. -/
theorem optimalStripWidth_def (α γ : ℝ) (N : ℕ) :
    optimalStripWidth α γ N = (1 / 8 : ℝ) * (N : ℝ) ^ (-optimalStripExp α γ) := by rfl

private lemma optimalStripExp_pos {α γ : ℝ} (hα : 1 < α) (hγ1 : γ < 1) :
    0 < optimalStripExp α γ :=
  div_pos (sub_pos.mpr hα) (by linarith)

private lemma optimalStripExp_le_one {α γ : ℝ} (hα : 1 < α) (hγ1 : γ < 1) :
    optimalStripExp α γ ≤ 1 := by
  have hden : 0 < α - γ := by linarith
  rw [optimalStripExp_def, div_le_one hden]
  linarith

private lemma optimalOrderExp_pos {α γ : ℝ} (hα : 1 < α) (hγ1 : γ < 1) :
    0 < optimalOrderExp α γ :=
  one_div_pos.mpr (by linarith)

private lemma optimalStripWidth_pos {α γ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    0 < optimalStripWidth α γ N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [optimalStripWidth_def]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hN_pos _)

private lemma optimalStripWidth_le_one_eighth {α γ : ℝ} (hα : 1 < α) (hγ1 : γ < 1) {N : ℕ}
    (hN : 1 ≤ N) : optimalStripWidth α γ N ≤ 1 / 8 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hσ : 0 < optimalStripExp α γ := optimalStripExp_pos hα hγ1
  have hrpow : (N : ℝ) ^ (-optimalStripExp α γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr hσ.le)
  rw [optimalStripWidth_def]
  linarith

private lemma optimalStripWidth_rpow_small_divisor {α γ : ℝ} (hα : 1 < α) (hγ1 : γ < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    optimalStripWidth α γ N ^ (-(1 / (α - 1))) =
      (8 : ℝ) ^ (1 / (α - 1)) * (N : ℝ) ^ optimalOrderExp α γ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hαγ : α - γ ≠ 0 := by linarith
  rw [optimalStripWidth_def, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _),
    ← Real.rpow_mul hN_pos.le]
  have h8 : (1 / 8 : ℝ) ^ (-(1 / (α - 1))) = (8 : ℝ) ^ (1 / (α - 1)) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
  have hexp : (-optimalStripExp α γ) * (-(1 / (α - 1))) = optimalOrderExp α γ := by
    dsimp only [optimalStripExp, optimalOrderExp]
    field_simp [hα1, hαγ]
  rw [h8, hexp]

private lemma natCast_mul_optimalStripWidth_rpow {α γ : ℝ} (hα : 1 < α) (hγ1 : γ < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) * optimalStripWidth α γ N) ^ (1 / (1 - γ)) =
      (8 : ℝ) ^ (-(1 / (1 - γ))) * (N : ℝ) ^ optimalOrderExp α γ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  have hαγ : α - γ ≠ 0 := by linarith
  have hrew : (N : ℝ) * optimalStripWidth α γ N =
      (1 / 8 : ℝ) * (N : ℝ) ^ (1 - optimalStripExp α γ) := by
    rw [optimalStripWidth_def, ← mul_assoc, mul_comm (N : ℝ) (1 / 8 : ℝ), mul_assoc]
    congr 1
    rw [Real.rpow_sub hN_pos, Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hN_pos.le]
  rw [hrew, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _),
    ← Real.rpow_mul hN_pos.le]
  have h8 : (1 / 8 : ℝ) ^ (1 / (1 - γ)) = (8 : ℝ) ^ (-(1 / (1 - γ))) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  have hexp : (1 - optimalStripExp α γ) * (1 / (1 - γ)) = optimalOrderExp α γ := by
    dsimp only [optimalStripExp, optimalOrderExp]
    field_simp [h1γ, hαγ]
    ring
  rw [h8, hexp]

/-- Uniform threshold constant $C_*$ balancing the forcing growth, small-divisor loss, and
polynomial strip-width prefactor. -/
noncomputable def thresholdConst (F₀ F₁ C₀ α γ : ℝ) : ℝ :=
  F₁ + C₀ * (8 : ℝ) ^ (1 / (α - 1)) +
    optimalStripExp α γ / (optimalOrderExp α γ * Real.exp 1) + max 0 (Real.log (128 * F₀))

/-- Definitional formula for `thresholdConst`. -/
theorem thresholdConst_def (F₀ F₁ C₀ α γ : ℝ) :
    thresholdConst F₀ F₁ C₀ α γ =
      F₁ + C₀ * (8 : ℝ) ^ (1 / (α - 1)) +
        optimalStripExp α γ / (optimalOrderExp α γ * Real.exp 1) +
        max 0 (Real.log (128 * F₀)) := by rfl

/-- Uniform integer oscillation-frequency threshold $N_* \ge 1$. -/
noncomputable def uniformFrequencyThreshold (F₀ F₁ C₀ α γ τ_star : ℝ) : ℕ :=
  ⌈max 1 ((2 * thresholdConst F₀ F₁ C₀ α γ) ^ (1 / (τ_star - optimalOrderExp α γ)))⌉₊

/-- Definitional formula for `uniformFrequencyThreshold`. -/
theorem uniformFrequencyThreshold_def (F₀ F₁ C₀ α γ τ_star : ℝ) :
    uniformFrequencyThreshold F₀ F₁ C₀ α γ τ_star =
      ⌈max 1 ((2 * thresholdConst F₀ F₁ C₀ α γ) ^
        (1 / (τ_star - optimalOrderExp α γ)))⌉₊ := by rfl

private lemma log_le_rpow_div_mul_exp {κ x : ℝ} (hκ : 0 < κ) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ κ / (κ * Real.exp 1) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 := Real.log_le_sub_one_of_pos
    (div_pos (Real.rpow_pos_of_pos hx_pos κ) (Real.exp_pos 1))
  rw [Real.log_div (Real.rpow_pos_of_pos hx_pos κ).ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow hx_pos] at h1
  have h2 : κ * Real.log x ≤ x ^ κ / Real.exp 1 := by linarith
  rw [show Real.log x = (κ * Real.log x) / κ by field_simp [hκ.ne']]
  calc
    (κ * Real.log x) / κ ≤ (x ^ κ / Real.exp 1) / κ := div_le_div_of_nonneg_right h2 hκ.le
    _ = x ^ κ / (κ * Real.exp 1) := by ring

/-- Positivity of `uniformFrequencyThreshold` and verification of the Newton smallness bound for
every integer $N \ge N_*$. -/
theorem uniformFrequencyThreshold_spec {F₀ F₁ C₀ α γ τ_star : ℝ} (hF₀ : 0 < F₀) (hF₁ : 0 < F₁)
    (hC₀ : 0 < C₀) (hα : 1 < α) (hγ1 : γ < 1) (hτ : optimalOrderExp α γ < τ_star) :
    1 ≤ uniformFrequencyThreshold F₀ F₁ C₀ α γ τ_star ∧
      ∀ {N : ℕ}, uniformFrequencyThreshold F₀ F₁ C₀ α γ τ_star ≤ N →
        let s := optimalStripWidth α γ N
        deltaAmp τ_star N * (F₀ * Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)))) ≤
          (s / 16) * Real.exp (-C₀ * s ^ (-(1 / (α - 1)))) := by
  have hσ : 0 < optimalStripExp α γ := optimalStripExp_pos hα hγ1
  have hκ : 0 < optimalOrderExp α γ := optimalOrderExp_pos hα hγ1
  have hCstar : 0 < thresholdConst F₀ F₁ C₀ α γ := by
    have h1 : 0 < C₀ * (8 : ℝ) ^ (1 / (α - 1)) := mul_pos hC₀ (Real.rpow_pos_of_pos (by norm_num) _)
    have h2 : 0 < optimalStripExp α γ / (optimalOrderExp α γ * Real.exp 1) := by positivity
    have h3 : 0 ≤ max 0 (Real.log (128 * F₀)) := le_max_left _ _
    rw [thresholdConst_def]
    linarith
  have hN1 : 1 ≤ uniformFrequencyThreshold F₀ F₁ C₀ α γ τ_star := by
    rw [uniformFrequencyThreshold_def]
    exact Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨hN1, fun {N} hN ↦ ?_⟩
  dsimp only
  set s : ℝ := optimalStripWidth α γ N
  have hN_ge1 : 1 ≤ N := hN1.trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  have hN_ge_oneR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hs_pos : 0 < s := optimalStripWidth_pos hN_ge1
  have hceil_le : (2 * thresholdConst F₀ F₁ C₀ α γ) ^ (1 / (τ_star - optimalOrderExp α γ)) ≤
      (N : ℝ) := by
    have h1 : max 1 ((2 * thresholdConst F₀ F₁ C₀ α γ) ^ (1 / (τ_star - optimalOrderExp α γ))) ≤
        (N : ℝ) := (Nat.ceil_le.mp hN)
    exact (le_max_right _ _).trans h1
  have hτκ : 0 < τ_star - optimalOrderExp α γ := sub_pos.mpr hτ
  have h2C_le : 2 * thresholdConst F₀ F₁ C₀ α γ ≤ (N : ℝ) ^ (τ_star - optimalOrderExp α γ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hceil_le hτκ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτκ.ne', Real.rpow_one] at hpow
    exact hpow
  have hC_kappa_le : thresholdConst F₀ F₁ C₀ α γ * (N : ℝ) ^ optimalOrderExp α γ ≤
      (N : ℝ) ^ τ_star := by
    have hNκ_pos : 0 < (N : ℝ) ^ optimalOrderExp α γ := Real.rpow_pos_of_pos hN_pos _
    have hmul := mul_le_mul_of_nonneg_right h2C_le hNκ_pos.le
    rw [← Real.rpow_add hN_pos, sub_add_cancel] at hmul
    nlinarith [mul_pos hCstar hNκ_pos]
  have h8_le1 : (8 : ℝ) ^ (-(1 / (1 - γ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_nonneg.mpr (sub_pos.mpr hγ1).le))
  have hF1_bd : F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)) ≤ F₁ * (N : ℝ) ^ optimalOrderExp α γ := by
    rw [natCast_mul_optimalStripWidth_rpow hα hγ1 hN_ge1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _) h8_le1) hF₁.le
  have hC0_bd : C₀ * s ^ (-(1 / (α - 1))) =
      C₀ * (8 : ℝ) ^ (1 / (α - 1)) * (N : ℝ) ^ optimalOrderExp α γ := by
    rw [optimalStripWidth_rpow_small_divisor hα hγ1 hN_ge1]; ring
  have hlogN : optimalStripExp α γ * Real.log (N : ℝ) ≤
      (optimalStripExp α γ / (optimalOrderExp α γ * Real.exp 1)) *
        (N : ℝ) ^ optimalOrderExp α γ := by
    have hl := log_le_rpow_div_mul_exp hκ hN_ge_oneR
    calc
      optimalStripExp α γ * Real.log (N : ℝ)
        ≤ optimalStripExp α γ *
            ((N : ℝ) ^ optimalOrderExp α γ / (optimalOrderExp α γ * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left hl hσ.le
      _ = (optimalStripExp α γ / (optimalOrderExp α γ * Real.exp 1)) *
            (N : ℝ) ^ optimalOrderExp α γ := by ring
  have h1Nκ : (1 : ℝ) ≤ (N : ℝ) ^ optimalOrderExp α γ := Real.one_le_rpow hN_ge_oneR hκ.le
  have hlog_128 : Real.log (128 * F₀) ≤
      max 0 (Real.log (128 * F₀)) * (N : ℝ) ^ optimalOrderExp α γ :=
    (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) h1Nκ)
  have hexp_sum : Real.log (128 * F₀) + F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)) +
      C₀ * s ^ (-(1 / (α - 1))) + optimalStripExp α γ * Real.log (N : ℝ) ≤ (N : ℝ) ^ τ_star := by
    rw [hC0_bd]
    have hsum_C : (F₁ + C₀ * (8 : ℝ) ^ (1 / (α - 1)) +
        optimalStripExp α γ / (optimalOrderExp α γ * Real.exp 1) + max 0 (Real.log (128 * F₀))) *
        (N : ℝ) ^ optimalOrderExp α γ =
        thresholdConst F₀ F₁ C₀ α γ * (N : ℝ) ^ optimalOrderExp α γ := by
      rw [thresholdConst_def]
    linarith
  have hratio_eq : deltaAmp τ_star N * (F₀ * Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)))) /
      ((s / 16) * Real.exp (-C₀ * s ^ (-(1 / (α - 1))))) =
      Real.exp (Real.log (128 * F₀) + F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)) +
        C₀ * s ^ (-(1 / (α - 1))) + optimalStripExp α γ * Real.log (N : ℝ) - (N : ℝ) ^ τ_star) := by
    have hs_eq : s / 16 = (128 : ℝ)⁻¹ * (N : ℝ) ^ (-optimalStripExp α γ) := by
      dsimp only [s, optimalStripWidth]; ring
    have hNσ : (N : ℝ) ^ (-optimalStripExp α γ) =
        (Real.exp (optimalStripExp α γ * Real.log (N : ℝ)))⁻¹ := by
      rw [Real.rpow_neg hN_pos.le,
        ← Real.exp_log (Real.rpow_pos_of_pos hN_pos (optimalStripExp α γ)), Real.log_rpow hN_pos]
    rw [deltaAmp_def, hs_eq, hNσ, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_neg, Real.exp_log (show 0 < 128 * F₀ by positivity)]
    field_simp [(Real.exp_pos _).ne']
    ring_nf
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hden_pos : 0 < (s / 16) * Real.exp (-C₀ * s ^ (-(1 / (α - 1)))) := by positivity
  rw [← div_le_one hden_pos, hratio_eq]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-! ### 2. Analytic inverse of $h(\theta) = \theta + u(\theta)$ and Property $A_\omega$ -/

/-- Picard contraction iterates $z_0(x) = x$, $z_{\ell+1}(x) = x - u(z_\ell(x))$ inverting
$\theta \mapsto \theta + u(\theta)$ on $\mathbb{T}_{r/2}$. -/
noncomputable def invIterate (u : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => id
  | n + 1 => fun x ↦ x - u (invIterate u n x)

/-- Analytic inverse $g(x) = \lim_{\ell \to \infty} z_\ell(x)$ of $z \mapsto z + u(z)$ on
$\mathrm{stripC}(r/2)$. -/
noncomputable def analyticLiftInv (u : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder atTop (fun n ↦ invIterate u n x)

private lemma norm_sub_le_eighth_of_mem_closedBall {r : ℝ} (hr0 : 0 < r)
    {u : ℂ → ℂ} (hu : MemStripAlg r u) (hdu : MemStripAlg r (deriv u))
    (hsmall : stripNorm r u + stripNorm r (deriv u) ≤ r / 8)
    {x w₁ w₂ : ℂ} (hx : x ∈ stripC (r / 2))
    (hw₁ : w₁ ∈ Metric.closedBall x (r / 4)) (hw₂ : w₂ ∈ Metric.closedBall x (r / 4)) :
    ‖u w₁ - u w₂‖ ≤ (r / 8) * ‖w₁ - w₂‖ := by
  let γ : ℝ → ℂ := fun s ↦ w₂ + (s : ℂ) * (w₁ - w₂)
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ stripC r := by
    intro s hs
    have hball : γ s ∈ Metric.closedBall x (r / 4) := by
      have hconv := convex_closedBall x (r / 4) hw₂ hw₁
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      have heq : (1 - s) • w₂ + s • w₁ = γ s := by
        simp only [γ, Complex.real_smul]; push_cast; ring
      rwa [heq] at hconv
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    rw [mem_stripC_iff] at hx ⊢
    have him0 : |(γ s).im - x.im| ≤ ‖γ s - x‖ := by
      simpa using Complex.abs_im_le_norm (γ s - x)
    have him1 : |(γ s).im - x.im| ≤ r / 4 := him0.trans hball
    have htri : |(γ s).im| ≤ |x.im| + |(γ s).im - x.im| := by
      simpa [add_sub_cancel] using abs_add_le x.im ((γ s).im - x.im)
    linarith
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (w₁ - w₂) s := fun s ↦ by
    simpa [γ] using
      ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (w₁ - w₂)).const_add w₂
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ u (γ t)) (deriv u (γ s) * (w₁ - w₂)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact (hu.differentiableAt (hseg s hs)).hasDerivAt.comp s (hγ_deriv s)
  have hγ_cont : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hint : IntervalIntegrable (fun s : ℝ ↦ deriv u (γ s) * (w₁ - w₂)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact (hdu.continuousOn.comp hγ_cont.continuousOn fun s hs ↦ hseg s hs).mul
      continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hγ1 : γ 1 = w₁ := by simp [γ]
  have hγ0 : γ 0 = w₂ := by simp [γ]
  rw [hγ1, hγ0] at hftc
  rw [← hftc]
  have hdu_bd : stripNorm r (deriv u) ≤ r / 8 := by
    linarith [stripNorm_nonneg r u]
  have hconst : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖deriv u (γ s) * (w₁ - w₂)‖ ≤ (r / 8) * ‖w₁ - w₂‖ := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_le_stripNorm hdu (hseg s (Set.Ioc_subset_Icc_self hs))).trans hdu_bd)
      (norm_nonneg _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hconst

private lemma invIterate_props {r : ℝ} (hr0 : 0 < r) {u : ℂ → ℂ}
    (hu : MemStripAlg r u) (hdu : MemStripAlg r (deriv u))
    (hsmall : stripNorm r u + stripNorm r (deriv u) ≤ r / 8) :
    (∀ n : ℕ, ∀ x ∈ stripC (r / 2),
      invIterate u n x ∈ Metric.closedBall x (r / 4) ∧
        DifferentiableAt ℂ (invIterate u n) x ∧
        ‖invIterate u (n + 1) x - invIterate u n x‖ ≤ (r / 8) ^ (n + 1)) := by
  have hu_bd : stripNorm r u ≤ r / 8 := by linarith [stripNorm_nonneg r (deriv u)]
  have hmap_ball : ∀ x ∈ stripC (r / 2), ∀ w ∈ Metric.closedBall x (r / 4),
      x - u w ∈ Metric.closedBall x (r / 4) := by
    intro x hx w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have hw_strip : w ∈ stripC r := by
      rw [mem_stripC_iff] at hx ⊢
      have him0 : |w.im - x.im| ≤ ‖w - x‖ := by
        simpa using Complex.abs_im_le_norm (w - x)
      have him1 : |w.im - x.im| ≤ r / 4 := him0.trans hw
      have htri : |w.im| ≤ |x.im| + |w.im - x.im| := by
        simpa [add_sub_cancel] using abs_add_le x.im (w.im - x.im)
      linarith
    have hdiff_eq : (x - u w) - x = -u w := by ring
    rw [hdiff_eq, norm_neg]
    exact (norm_le_stripNorm hu hw_strip).trans (by linarith)
  have hmem_diff : ∀ n : ℕ, ∀ x ∈ stripC (r / 2),
      invIterate u n x ∈ Metric.closedBall x (r / 4) ∧ DifferentiableAt ℂ (invIterate u n) x := by
    intro n
    induction n with
    | zero =>
      intro x _
      exact ⟨Metric.mem_closedBall_self (by positivity), differentiableAt_id⟩
    | succ n ih =>
      intro x hx
      obtain ⟨hball_n, hdiff_n⟩ := ih x hx
      refine ⟨hmap_ball x hx _ hball_n, ?_⟩
      have hw_strip : invIterate u n x ∈ stripC r := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hball_n
        rw [mem_stripC_iff] at hx ⊢
        have him0 : |(invIterate u n x).im - x.im| ≤ ‖invIterate u n x - x‖ := by
          simpa using Complex.abs_im_le_norm (invIterate u n x - x)
        have him1 : |(invIterate u n x).im - x.im| ≤ r / 4 := him0.trans hball_n
        have htri : |(invIterate u n x).im| ≤ |x.im| + |(invIterate u n x).im - x.im| := by
          simpa [add_sub_cancel] using abs_add_le x.im ((invIterate u n x).im - x.im)
        linarith
      exact differentiableAt_id.sub ((hu.differentiableAt hw_strip).comp x hdiff_n)
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨h0, hd0⟩ := hmem_diff 0 x hx
    refine ⟨h0, hd0, ?_⟩
    have hdiff : invIterate u 1 x - invIterate u 0 x = -u x := by
      simp [invIterate]
    rw [hdiff, norm_neg, pow_one]
    exact (norm_le_stripNorm hu (stripC_mono (by linarith) hx)).trans hu_bd
  | succ n ih =>
    intro x hx
    obtain ⟨hball_n1, hdiff_n1⟩ := hmem_diff (n + 1) x hx
    obtain ⟨hball_n, _, hstep_n⟩ := ih x hx
    refine ⟨hball_n1, hdiff_n1, ?_⟩
    have hdiff : invIterate u (n + 2) x - invIterate u (n + 1) x =
        -(u (invIterate u (n + 1) x) - u (invIterate u n x)) := by
      simp only [invIterate]; ring
    rw [hdiff, norm_neg, pow_succ']
    exact (norm_sub_le_eighth_of_mem_closedBall hr0 hu hdu hsmall hx hball_n1 hball_n).trans
      (mul_le_mul_of_nonneg_left hstep_n (by positivity))

private lemma analyticAt_ofReal_re_of_differentiableOn {r : ℝ} (hr0 : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (stripC r)) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (g (t : ℂ)).re) x := by
  have hgC : AnalyticAt ℂ g (x : ℂ) :=
    hg.analyticAt ((isOpen_stripC r).mem_nhds (ofReal_mem_stripC hr0 x))
  have hgR : AnalyticAt ℝ g (x : ℂ) := hgC.restrictScalars
  exact AnalyticAt.comp (f := g ∘ Complex.ofReal) (g := Complex.reCLM)
    (Complex.reCLM.analyticAt (g (x : ℂ))) (hgR.comp (Complex.ofRealCLM.analyticAt x))

/-- Properties of the analytic lift inverse `analyticLiftInv u` on `stripC (r / 2)`: uniform
convergence, holomorphicity, bound `‖g x - x‖ ≤ r / 8`, right-inverse equation `g x + u (g x) = x`,
periodicity `g (x + 1) = g x + 1`, reality on `ℝ`, and left-inverse property on `ℝ`. -/
theorem analyticLiftInv_spec {r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 1 / 8) {u : ℂ → ℂ}
    (hu : MemStripAlg r u) (hdu : MemStripAlg r (deriv u)) (hreal : IsRealOnCircleC u)
    (hsmall : stripNorm r u + stripNorm r (deriv u) ≤ r / 8) :
    DifferentiableOn ℂ (analyticLiftInv u) (stripC (r / 2)) ∧
      (∀ x ∈ stripC (r / 2), ‖analyticLiftInv u x - x‖ ≤ r / 8) ∧
      (∀ x ∈ stripC (r / 2), analyticLiftInv u x + u (analyticLiftInv u x) = x) ∧
      (∀ x ∈ stripC (r / 2), analyticLiftInv u (x + 1) = analyticLiftInv u x + 1) ∧
      IsRealOnCircleC (analyticLiftInv u) ∧
      (∀ x : ℝ, analyticLiftInv u ((x + (u (x : ℂ)).re : ℝ) : ℂ) = (x : ℂ)) := by
  have hit := invIterate_props hr0 hu hdu hsmall
  have hq0 : 0 ≤ r / 8 := by positivity
  have hq1 : r / 8 < 1 := by linarith
  have hgeom : Summable (fun n : ℕ ↦ (r / 8) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (r / 8)).congr fun n ↦ by ring
  have hcauchy_pt : ∀ x ∈ stripC (r / 2), CauchySeq (fun n ↦ invIterate u n x) := fun x hx ↦
    cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [dist_comm, dist_eq_norm]; exact (hit n x hx).2.2) hgeom)
  have htend_pt : ∀ x ∈ stripC (r / 2),
      Tendsto (fun n ↦ invIterate u n x) atTop (𝓝 (analyticLiftInv u x)) := by
    intro x hx
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy_pt x hx)
    dsimp only [analyticLiftInv]
    rwa [← hL.limUnder_eq] at hL
  have hunif : TendstoUniformlyOn (fun n x ↦ invIterate u n x) (analyticLiftInv u) atTop
      (stripC (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail_eq : ∀ N : ℕ, (∑' k : ℕ, (r / 8) ^ (k + N + 1)) =
        (r / 8) ^ (N + 1) * (1 - r / 8)⁻¹ := by
      intro N
      have heq : (fun k : ℕ ↦ (r / 8) ^ (k + N + 1)) =
          fun k : ℕ ↦ (r / 8) ^ (N + 1) * (r / 8) ^ k := by
        ext k; rw [← pow_add]; congr 1; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, (r / 8) ^ (k + N + 1)) atTop (𝓝 0) := by
      simp_rw [htail_eq]
      have hpow0 : Tendsto (fun N : ℕ ↦ (r / 8) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa using hpow0.mul_const ((1 - r / 8)⁻¹)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htail.eventually (gt_mem_nhds hε))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
    have hsum_k : Summable (fun k : ℕ ↦ ‖invIterate u (k + n + 1) x - invIterate u (k + n) x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hit (k + n) x hx).2.2)
        ((summable_nat_add_iff n).mpr hgeom)
    have ht_shift : Tendsto (fun k : ℕ ↦ invIterate u (k + n) x) atTop
        (𝓝 (analyticLiftInv u x)) :=
      (htend_pt x hx).comp (tendsto_add_atTop_nat n)
    have hdist_le : dist (analyticLiftInv u x) (invIterate u n x) ≤
        ∑' k : ℕ, ‖invIterate u (k + n + 1) x - invIterate u (k + n) x‖ := by
      have hlim : Tendsto (fun m : ℕ ↦ dist (invIterate u (m + n) x) (invIterate u n x)) atTop
          (𝓝 (dist (analyticLiftInv u x) (invIterate u n x))) :=
        (ht_shift.dist tendsto_const_nhds)
      refine le_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ ?_)
      have htel : invIterate u (m + n) x - invIterate u n x =
          ∑ k ∈ Finset.range m, (invIterate u (k + n + 1) x - invIterate u (k + n) x) := by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ← ihm, show m + 1 + n = m + n + 1 by ring]
          ring
      rw [dist_eq_norm, htel]
      exact (norm_sum_le _ _).trans (hsum_k.sum_le_tsum (Finset.range m) fun _ _ ↦ norm_nonneg _)
    calc
      dist (analyticLiftInv u x) (invIterate u n x)
        ≤ ∑' k : ℕ, ‖invIterate u (k + n + 1) x - invIterate u (k + n) x‖ := hdist_le
      _ ≤ ∑' k : ℕ, (r / 8) ^ (k + n + 1) :=
          hsum_k.tsum_le_tsum (fun k ↦ (hit (k + n) x hx).2.2) ((summable_nat_add_iff n).mpr hgeom)
      _ < ε := hN n hn
  have hdiff : DifferentiableOn ℂ (analyticLiftInv u) (stripC (r / 2)) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun n x hx ↦ (hit n x hx).2.1.differentiableWithinAt)
      (isOpen_stripC (r / 2))
  have hbd8 : ∀ x ∈ stripC (r / 2), ‖analyticLiftInv u x - x‖ ≤ r / 8 := by
    intro x hx
    have hlim : Tendsto (fun n : ℕ ↦ ‖invIterate u n x - x‖) atTop
        (𝓝 ‖analyticLiftInv u x - x‖) :=
      ((htend_pt x hx).sub tendsto_const_nhds).norm
    have hle_n : ∀ n : ℕ, ‖invIterate u n x - x‖ ≤ r / 8 := by
      intro n
      cases n with
      | zero => simp only [invIterate, id_eq, sub_self, norm_zero]; positivity
      | succ n =>
        have h1 : ‖invIterate u (n + 1) x - x‖ = ‖u (invIterate u n x)‖ := by
          simp only [invIterate, sub_sub_cancel_left, norm_neg]
        rw [h1]
        have hbn := (hit n x hx).1
        rw [Metric.mem_closedBall, dist_eq_norm] at hbn
        have hstrip : invIterate u n x ∈ stripC r := by
          rw [mem_stripC_iff] at hx ⊢
          have him0 : |(invIterate u n x).im - x.im| ≤ ‖invIterate u n x - x‖ := by
            simpa using Complex.abs_im_le_norm (invIterate u n x - x)
          have him1 : |(invIterate u n x).im - x.im| ≤ r / 4 := him0.trans hbn
          have htri : |(invIterate u n x).im| ≤ |x.im| + |(invIterate u n x).im - x.im| := by
            simpa [add_sub_cancel] using abs_add_le x.im ((invIterate u n x).im - x.im)
          linarith
        exact (norm_le_stripNorm hu hstrip).trans (by linarith [stripNorm_nonneg r (deriv u)])
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hle_n)
  have hgin_strip : ∀ x ∈ stripC (r / 2), analyticLiftInv u x ∈ stripC r := by
    intro x hx
    rw [mem_stripC_iff] at hx ⊢
    have him0 : |(analyticLiftInv u x).im - x.im| ≤ ‖analyticLiftInv u x - x‖ := by
      simpa using Complex.abs_im_le_norm (analyticLiftInv u x - x)
    have him1 : |(analyticLiftInv u x).im - x.im| ≤ r / 8 := him0.trans (hbd8 x hx)
    have htri : |(analyticLiftInv u x).im| ≤ |x.im| + |(analyticLiftInv u x).im - x.im| := by
      simpa [add_sub_cancel] using abs_add_le x.im ((analyticLiftInv u x).im - x.im)
    linarith
  have hfp : ∀ x ∈ stripC (r / 2), analyticLiftInv u x + u (analyticLiftInv u x) = x := by
    intro x hx
    have hlim1 : Tendsto (fun n ↦ invIterate u (n + 1) x) atTop (𝓝 (analyticLiftInv u x)) :=
      (htend_pt x hx).comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun n ↦ x - u (invIterate u n x)) atTop
        (𝓝 (x - u (analyticLiftInv u x))) :=
      tendsto_const_nhds.sub
        (((hu.differentiableAt (hgin_strip x hx)).continuousAt.tendsto).comp (htend_pt x hx))
    have heq : analyticLiftInv u x = x - u (analyticLiftInv u x) :=
      tendsto_nhds_unique hlim1 hlim2
    linear_combination heq
  have huniq : ∀ {x z₁ z₂ : ℂ}, x ∈ stripC (r / 2) →
      z₁ ∈ Metric.closedBall x (r / 4) → z₂ ∈ Metric.closedBall x (r / 4) →
      z₁ + u z₁ = x → z₂ + u z₂ = x → z₁ = z₂ := by
    intro x z₁ z₂ hx hz₁ hz₂ heq₁ heq₂
    have hdiff_eq : z₁ - z₂ = -(u z₁ - u z₂) := by linear_combination heq₁ - heq₂
    have hnorm_le : ‖z₁ - z₂‖ ≤ (r / 8) * ‖z₁ - z₂‖ := by
      conv_lhs => rw [hdiff_eq, norm_neg]
      exact norm_sub_le_eighth_of_mem_closedBall hr0 hu hdu hsmall hx hz₁ hz₂
    have hzero : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hper : ∀ x ∈ stripC (r / 2), analyticLiftInv u (x + 1) = analyticLiftInv u x + 1 := by
    intro x hx
    have hx1 : x + 1 ∈ stripC (r / 2) := add_one_mem_stripC hx
    have hb1 : analyticLiftInv u (x + 1) ∈ Metric.closedBall (x + 1) (r / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hbd8 (x + 1) hx1).trans (by linarith)
    have hb2 : analyticLiftInv u x + 1 ∈ Metric.closedBall (x + 1) (r / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_add_right_eq_sub]
      exact (hbd8 x hx).trans (by linarith)
    have heq2 : (analyticLiftInv u x + 1) + u (analyticLiftInv u x + 1) = x + 1 := by
      rw [hu.periodic]; linear_combination hfp x hx
    exact huniq hx1 hb1 hb2 (hfp (x + 1) hx1) heq2
  have hreal_g : IsRealOnCircleC (analyticLiftInv u) := by
    intro x
    have him_it : ∀ n : ℕ, (invIterate u n (x : ℂ)).im = 0 := by
      intro n
      induction n with
      | zero => simp [invIterate]
      | succ n ih =>
        have hre_eq : ((invIterate u n (x : ℂ)).re : ℂ) = invIterate u n (x : ℂ) :=
          Complex.ext rfl ih.symm
        dsimp only [invIterate]
        rw [Complex.sub_im, Complex.ofReal_im, zero_sub, ← hre_eq, hreal, neg_zero]
    have hlim : Tendsto (fun n : ℕ ↦ (invIterate u n (x : ℂ)).im) atTop
        (𝓝 (analyticLiftInv u (x : ℂ)).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp
        (htend_pt (x : ℂ) (ofReal_mem_stripC (half_pos hr0) x))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (him_it n).symm)
  have hleft : ∀ x : ℝ, analyticLiftInv u ((x + (u (x : ℂ)).re : ℝ) : ℂ) = (x : ℂ) := by
    intro x
    set y : ℝ := x + (u (x : ℂ)).re
    have hy : (y : ℂ) ∈ stripC (r / 2) := ofReal_mem_stripC (half_pos hr0) y
    have hux : ((u (x : ℂ)).re : ℂ) = u (x : ℂ) := hreal.ofReal_re x
    have hb_x : (x : ℂ) ∈ Metric.closedBall (y : ℂ) (r / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : (x : ℂ) - (y : ℂ) = -u (x : ℂ) := by
        dsimp only [y]; push_cast; rw [hux]; ring
      rw [hsub, norm_neg]
      exact (norm_le_stripNorm hu (ofReal_mem_stripC hr0 x)).trans
        (by linarith [stripNorm_nonneg r (deriv u)])
    have hb_gy : analyticLiftInv u (y : ℂ) ∈ Metric.closedBall (y : ℂ) (r / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hbd8 (y : ℂ) hy).trans (by linarith)
    have heq_x : (x : ℂ) + u (x : ℂ) = (y : ℂ) := by
      dsimp only [y]; push_cast; rw [hux]
    exact huniq hy hb_gy hb_x (hfp (y : ℂ) hy) heq_x
  exact ⟨hdiff, hbd8, hfp, hper, hreal_g, hleft⟩

/-- Real-analytic circle diffeomorphism $h : \mathbb{T} \simeq_{\mathrm{top}} \mathbb{T}$ lifted
by $H(x) = x + u(x)$ (`IsRealAnalyticCircleDiffeo`). -/
noncomputable def circleDiffeoOfStripPerturb {r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 1 / 8)
    {u : ℂ → ℂ} (hu : MemStripAlg r u) (hdu : MemStripAlg r (deriv u))
    (hreal : IsRealOnCircleC u) (hsmall : stripNorm r u + stripNorm r (deriv u) ≤ r / 8) :
    UnitAddCircle ≃ₜ UnitAddCircle :=
  let H : ℝ → ℝ := fun x ↦ x + (u (x : ℂ)).re
  let G : ℝ → ℝ := fun x ↦ (analyticLiftInv u (x : ℂ)).re
  have hinv := analyticLiftInv_spec hr0 hr8 hu hdu hreal hsmall
  have hH_per : ∀ x : ℝ, H (x + 1) = H x + 1 := fun x ↦ by
    dsimp only [H]
    have hp : u ((x + 1 : ℝ) : ℂ) = u (x : ℂ) := by
      simpa [Complex.ofReal_add] using hu.periodic (x : ℂ)
    rw [hp]; ring
  have hG_per : ∀ x : ℝ, G (x + 1) = G x + 1 := fun x ↦ by
    dsimp only [G]
    have hp := hinv.2.2.2.1 (x : ℂ) (ofReal_mem_stripC (half_pos hr0) x)
    have hcast : ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 := by push_cast; rfl
    rw [hcast, hp]; simp
  have hc1 : ((1 : ℤ) : ℝ) = 1 := Int.cast_one
  have hcn : ∀ (n : ℕ), ((n : ℤ) : ℝ) = (n : ℝ) := fun n ↦ Int.cast_natCast n
  have hH_int : ∀ (k : ℤ) (x : ℝ), H (x + k) = H x + k := by
    intro k x
    induction k using Int.induction_on with
    | zero => simp
    | succ k ihk =>
      rw [hcn k] at ihk
      have h1 : x + (((k : ℤ) + 1 : ℤ) : ℝ) = (x + (k : ℝ)) + 1 := by
        rw [Int.cast_add, hcn k, hc1]; ring
      rw [h1, hH_per, ihk, Int.cast_add, hcn k, hc1]; ring
    | pred k ihk =>
      rw [Int.cast_neg, hcn k] at ihk
      have h1 : x + ((-((k : ℤ)) - 1 : ℤ) : ℝ) = (x + -(k : ℝ)) - 1 := by
        rw [Int.cast_sub, Int.cast_neg, hcn k, hc1]; ring
      have hp := hH_per ((x + -(k : ℝ)) - 1)
      rw [sub_add_cancel] at hp
      rw [h1, Int.cast_sub, Int.cast_neg, hcn k, hc1]
      linarith
  have hG_int : ∀ (k : ℤ) (x : ℝ), G (x + k) = G x + k := by
    intro k x
    induction k using Int.induction_on with
    | zero => simp
    | succ k ihk =>
      rw [hcn k] at ihk
      have h1 : x + (((k : ℤ) + 1 : ℤ) : ℝ) = (x + (k : ℝ)) + 1 := by
        rw [Int.cast_add, hcn k, hc1]; ring
      rw [h1, hG_per, ihk, Int.cast_add, hcn k, hc1]; ring
    | pred k ihk =>
      rw [Int.cast_neg, hcn k] at ihk
      have h1 : x + ((-((k : ℤ)) - 1 : ℤ) : ℝ) = (x + -(k : ℝ)) - 1 := by
        rw [Int.cast_sub, Int.cast_neg, hcn k, hc1]; ring
      have hp := hG_per ((x + -(k : ℝ)) - 1)
      rw [sub_add_cancel] at hp
      rw [h1, Int.cast_sub, Int.cast_neg, hcn k, hc1]
      linarith
  have hcoe_int : ∀ (y : ℝ) (k : ℤ), ((y + k : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
    intro y k
    have hk0 : ((k : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) :=
      QuotientAddGroup.eq.mpr (by
        simp [AddSubgroup.mem_zmultiples_iff])
    rw [AddCircle.coe_add, hk0, AddCircle.coe_zero, add_zero]
  have hGH : ∀ x : ℝ, G (H x) = x := fun x ↦ by
    dsimp only [G, H]; rw [hinv.2.2.2.2.2 x]; simp
  have hHG : ∀ x : ℝ, H (G x) = x := fun x ↦ by
    have hfp := hinv.2.2.1 (x : ℂ) (ofReal_mem_stripC (half_pos hr0) x)
    have hg_re : (G x : ℂ) = analyticLiftInv u (x : ℂ) := hinv.2.2.2.2.1.ofReal_re x
    dsimp only [H]
    have hre := congrArg Complex.re hfp
    rw [← hg_re] at hre
    simpa using hre
  have hH_cont : Continuous H :=
    continuous_id.add (Complex.continuous_re.comp (hu.continuous_ofReal hr0))
  have hG_cont : Continuous G :=
    Complex.continuous_re.comp ((hinv.1.continuousOn).comp_continuous
      Complex.continuous_ofReal (ofReal_mem_stripC (half_pos hr0)))
  { toFun := Quotient.lift (fun x : ℝ ↦ (H x : UnitAddCircle)) fun a b hab ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
      have hba : b = a + k := by
        have hk' : (k : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hk
        linarith
      rw [hba, hH_int k a, hcoe_int]
    invFun := Quotient.lift (fun x : ℝ ↦ (G x : UnitAddCircle)) fun a b hab ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
      have hba : b = a + k := by
        have hk' : (k : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hk
        linarith
      rw [hba, hG_int k a, hcoe_int]
    left_inv := fun θ ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      simp [hGH x]
    right_inv := fun θ ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      simp [hHG x]
    continuous_toFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (continuous_quotient_mk'.comp hH_cont)
    continuous_invFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (continuous_quotient_mk'.comp hG_cont) }

private theorem circleDiffeoOfStripPerturb_spec {r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 1 / 8)
    {u : ℂ → ℂ} (hu : MemStripAlg r u) (hdu : MemStripAlg r (deriv u))
    (hreal : IsRealOnCircleC u) (hsmall : stripNorm r u + stripNorm r (deriv u) ≤ r / 8) :
    let h := circleDiffeoOfStripPerturb hr0 hr8 hu hdu hreal hsmall
    IsRealAnalyticCircleDiffeo h ∧
      (∀ x : ℝ, h (x : UnitAddCircle) = ((x + (u (x : ℂ)).re : ℝ) : UnitAddCircle)) ∧
      (∀ x : ℝ, h.symm (x : UnitAddCircle) =
        (((analyticLiftInv u (x : ℂ)).re : ℝ) : UnitAddCircle)) := by
  have hinv := analyticLiftInv_spec hr0 hr8 hu hdu hreal hsmall
  refine ⟨⟨?_, ?_⟩, fun _ ↦ by dsimp [circleDiffeoOfStripPerturb]; rfl,
    fun _ ↦ by dsimp [circleDiffeoOfStripPerturb]; rfl⟩
  · refine ⟨fun x ↦ x + (u (x : ℂ)).re, fun _ ↦ by dsimp [circleDiffeoOfStripPerturb]; rfl,
      fun x ↦ ?_⟩
    exact analyticAt_id.add (analyticAt_ofReal_re_of_differentiableOn hr0 hu.differentiableOn x)
  · refine ⟨fun x ↦ (analyticLiftInv u (x : ℂ)).re,
      fun _ ↦ by dsimp [circleDiffeoOfStripPerturb]; rfl, fun x ↦ ?_⟩
    exact analyticAt_ofReal_re_of_differentiableOn (half_pos hr0) hinv.1 x

/-- Invariant graph profile $\Psi = v \circ g$ on $\mathbb{T}$ associated with a solution $u$ of
$\Delta_\omega u = \delta \varphi(N(\theta + u(\theta)))$. -/
noncomputable def invariantGraphOfStripSol (ω : ℝ) (u : ℂ → ℂ) : UnitAddCircle → ℝ :=
  fun θ ↦ ((diffMinus ω u (analyticLiftInv u ((θ.out : ℝ) : ℂ))).re)

/-- Real analyticity of $\Psi = v \circ g$ and verification of Property $A_\omega$
(`\label{eq:scalar-conjugacy}`, Subsection 4.3) for the perturbed twist map. -/
theorem hasPropertyA_of_stripSol {ω δ r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 1 / 8)
    {φ : UnitAddCircle → ℝ} {N : ℕ} {Φ u : ℂ → ℂ}
    (hΦ_real : ∀ x : ℝ, Φ ((N : ℂ) * (x : ℂ)) = ((circleLift (rescaledProfile φ N) x : ℝ) : ℂ))
    (hu : MemStripAlg r u) (hdu : MemStripAlg r (deriv u)) (hreal : IsRealOnCircleC u)
    (hsmall : stripNorm r u + stripNorm r (deriv u) ≤ r / 8)
    (hsol : ∀ z ∈ stripC r, secondDiff ω u z = (δ : ℂ) * Φ ((N : ℂ) * (z + u z))) :
    let h := circleDiffeoOfStripPerturb hr0 hr8 hu hdu hreal hsmall
    let Ψ := invariantGraphOfStripSol ω u
    IsRealAnalyticCircle Ψ ∧
      (∀ x : ℝ, circleLift Ψ x = (diffMinus ω u (analyticLiftInv u (x : ℂ))).re) ∧
      (∀ θ : UnitAddCircle,
        perturbedTwistMap ω δ φ N (h θ, Ψ (h θ)) =
          (h (rigidRotation ω θ), Ψ (h (rigidRotation ω θ)))) ∧
      HasPropertyA ω (perturbedTwistMap ω δ φ N) (circleGraph Ψ) := by
  intro h Ψ
  have hinv := analyticLiftInv_spec hr0 hr8 hu hdu hreal hsmall
  have hdiffeo := circleDiffeoOfStripPerturb_spec hr0 hr8 hu hdu hreal hsmall
  have hv_alg : MemStripAlg r (diffMinus ω u) := hu.diffMinus ω
  have hper_g : Function.Periodic (fun x : ℝ ↦
      (diffMinus ω u (analyticLiftInv u (x : ℂ))).re) 1 := by
    intro x
    have hp := hinv.2.2.2.1 (x : ℂ) (ofReal_mem_stripC (half_pos hr0) x)
    have hcast : ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 := by push_cast; rfl
    dsimp only
    rw [hcast, hp, hv_alg.periodic]
  have hΨ_lift : ∀ x : ℝ, circleLift Ψ x =
      (diffMinus ω u (analyticLiftInv u (x : ℂ))).re := by
    intro x
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (x : UnitAddCircle)))
    have hx_out : (((x : UnitAddCircle).out : ℝ)) = x + (-k : ℤ) := by
      have hk' : (k : ℝ) = -((x : UnitAddCircle).out : ℝ) + x := by simpa [zsmul_eq_mul] using hk
      push_cast; linarith
    rw [circleLift_def]
    dsimp only [Ψ, invariantGraphOfStripSol]
    rw [hx_out]
    simpa using hper_g.int_mul (-k) x
  have hΨ_anal : IsRealAnalyticCircle Ψ := by
    intro x
    have hcomp_diff : DifferentiableOn ℂ (fun z ↦ diffMinus ω u (analyticLiftInv u z))
        (stripC (r / 2)) := by
      intro z hz
      have hgz_in : analyticLiftInv u z ∈ stripC r := by
        rw [mem_stripC_iff] at hz ⊢
        have him0 : |(analyticLiftInv u z).im - z.im| ≤ ‖analyticLiftInv u z - z‖ := by
          simpa using Complex.abs_im_le_norm (analyticLiftInv u z - z)
        have him1 : |(analyticLiftInv u z).im - z.im| ≤ r / 8 := him0.trans (hinv.2.1 z hz)
        have htri : |(analyticLiftInv u z).im| ≤ |z.im| + |(analyticLiftInv u z).im - z.im| := by
          simpa [add_sub_cancel] using abs_add_le z.im ((analyticLiftInv u z).im - z.im)
        linarith
      exact ((hv_alg.differentiableAt hgz_in).comp z
        (hinv.1.differentiableAt ((isOpen_stripC (r / 2)).mem_nhds hz))).differentiableWithinAt
    have ha := analyticAt_ofReal_re_of_differentiableOn (half_pos hr0) hcomp_diff x
    exact ha.congr (Filter.Eventually.of_forall fun t ↦ (hΨ_lift t).symm)
  have hΨ_h_real : ∀ x : ℝ, Ψ (h (x : UnitAddCircle)) = (diffMinus ω u (x : ℂ)).re := by
    intro x
    rw [hdiffeo.2.1 x, ← circleLift_def Ψ, hΨ_lift, hinv.2.2.2.2.2 x]
  let uR : ℝ → ℝ := fun x ↦ (u (x : ℂ)).re
  let vR : ℝ → ℝ := fun x ↦ (diffMinus ω u (x : ℂ)).re
  have hu_re : ∀ x : ℝ, (uR x : ℂ) = u (x : ℂ) := hreal.ofReal_re
  have hv_re : ∀ x : ℝ, (vR x : ℂ) = diffMinus ω u (x : ℂ) := (hreal.diffMinus ω).ofReal_re
  have hscalar_sol : ∀ x : ℝ,
      uR (x + ω) - 2 * uR x + uR (x - ω) =
        δ * circleLift (rescaledProfile φ N) (x + uR x) := by
    intro x
    have h1 := hsol (x : ℂ) (ofReal_mem_stripC hr0 x)
    have hre := congrArg Complex.re h1
    have hsd : (secondDiff ω u (x : ℂ)).re = uR (x + ω) - 2 * uR x + uR (x - ω) := by
      simp [secondDiff_apply, uR, Complex.ofReal_add, Complex.ofReal_sub]
    have harg : (x : ℂ) + u (x : ℂ) = ((x + uR x : ℝ) : ℂ) := by
      push_cast; rw [hu_re x]
    have hrhs : ((δ : ℂ) * Φ ((N : ℂ) * ((x : ℂ) + u (x : ℂ)))).re =
        δ * circleLift (rescaledProfile φ N) (x + uR x) := by
      rw [harg, hΦ_real (x + uR x)]
      simp
    linarith
  have hv_rel : ∀ x : ℝ, vR x = uR x - uR (x - ω) := fun x ↦ by
    simp [vR, uR, diffMinus_apply, Complex.ofReal_sub]
  have hlift_conj := (planarForcingMap_conjugacy_iff ω
    (fun t ↦ δ * circleLift (rescaledProfile φ N) t) uR vR).mpr
    fun x ↦ ⟨hv_rel x, hscalar_sol x⟩
  have hconj : ∀ θ : UnitAddCircle,
      perturbedTwistMap ω δ φ N (h θ, Ψ (h θ)) =
        (h (rigidRotation ω θ), Ψ (h (rigidRotation ω θ))) := by
    intro θ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hΨ_h_real x, hdiffeo.2.1 x]
    have hrot : rigidRotation ω (x : UnitAddCircle) = ((x + ω : ℝ) : UnitAddCircle) := by
      rw [rigidRotation_def]; simp
    rw [hrot, hΨ_h_real (x + ω), hdiffeo.2.1 (x + ω)]
    have hcyl := (isCylinderLift_perturbedTwist ω δ φ N (x + uR x) (vR x)).2
    rw [perturbedTwistLift_eq_planarForcingMap, hlift_conj x] at hcyl
    simpa [uR, vR, add_assoc] using hcyl
  exact ⟨hΨ_anal, hΨ_lift, hconj, hasPropertyA_of_conjugacy Ψ hΨ_anal h hdiffeo.1 hconj⟩

/-! ### 3. Main Theorem (Theorem 1) and Remark 1.4 -/

/-- Main Theorem: for every $\alpha > 1$, $\omega \in \Delta^\alpha$,
$0 < \varepsilon < \min\{1, \alpha - 1\}$, $0 \le \gamma < \varepsilon / \alpha$,
$\frac{1}{\alpha - \gamma} < \tau_* < \frac{1}{\alpha - \varepsilon}$, nonzero zero-average
$\varphi \in G^\gamma(\mathbb{T})$, and every sequence of positive integers $N_m \to \infty$,
there exists a uniform threshold $N_* \ge 1$ independent of $L$ and $(N_m)$ such that whenever
$N_m \ge N_*$ (in particular for all sufficiently large $m$), the perturbed twist map $f_m$
possesses an analytic invariant graph with Property $A_\omega$ whose conjugacy
$\theta \mapsto (\theta + u_m(\theta), v_m(\theta))$ satisfies $\langle u_m \rangle = 0$ and
$\|u_m'\|_{C^0} \to 0$, while for every fixed $L > 0$, $\|f_m - T_\omega\|_{\alpha, L} \to 0$
and $\|f_m - T_\omega\|_{\alpha - \varepsilon, L} \to +\infty$. -/
theorem persistence_invariant_graph_analytic_perturbation {α ω ε γ τ_star : ℝ}
    (hα : 1 < α) (hω : ω ∈ deltaClass α) (hε0 : 0 < ε) (hε_lt : ε < min 1 (α - 1))
    (hγ0 : 0 ≤ γ) (hγ_lt : γ < ε / α)
    (hτ_lo : 1 / (α - γ) < τ_star) (hτ_hi : τ_star < 1 / (α - ε))
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) (hφ_ne : φ ≠ 0) (hφ_avg : circleAvg φ = 0)
    {Nseq : ℕ → ℕ} (hN : Tendsto Nseq atTop atTop) :
    ∃ (N_star : ℕ) (u_seq v_seq Ψ_seq : ℕ → UnitAddCircle → ℝ)
        (h_seq : ℕ → UnitAddCircle ≃ₜ UnitAddCircle) (F₂ F₃ : ℝ),
      1 ≤ N_star ∧ 0 < F₂ ∧ 0 < F₃ ∧
      (∀ m : ℕ, N_star ≤ Nseq m →
        IsRealAnalyticCircle (u_seq m) ∧ circleAvg (u_seq m) = 0 ∧
        IsRealAnalyticCircle (v_seq m) ∧ IsRealAnalyticCircle (Ψ_seq m) ∧
        IsRealAnalyticCircleDiffeo (h_seq m) ∧
        (∀ x : ℝ, h_seq m (x : UnitAddCircle) =
          ((x + circleLift (u_seq m) x : ℝ) : UnitAddCircle)) ∧
        (∀ θ : UnitAddCircle,
          perturbedTwistMapSeq ω τ_star φ Nseq m (h_seq m θ, Ψ_seq m (h_seq m θ)) =
            (h_seq m (rigidRotation ω θ), Ψ_seq m (h_seq m (rigidRotation ω θ)))) ∧
        HasPropertyA ω (perturbedTwistMapSeq ω τ_star φ Nseq m) (circleGraph (Ψ_seq m)) ∧
        c0CircleNorm (circleDeriv (u_seq m)) ≤
          F₂ * Real.exp (-((Nseq m : ℝ) ^ τ_star) + F₃ * (Nseq m : ℝ) ^ (1 / (α - γ)))) ∧
      Tendsto (fun m ↦ c0CircleNorm (circleDeriv (u_seq m))) atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, N_star ≤ Nseq m) ∧
      (∀ {L : ℝ}, 0 < L →
        (∀ m : ℕ, planarGevreyNorm α L
            (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) < ⊤) ∧
          Tendsto (fun m ↦ planarGevreyNorm α L
            (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)) atTop (𝓝 0) ∧
          Tendsto (fun m ↦ (planarGevreyNorm α L
            (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal) atTop (𝓝 0) ∧
          (∀ m : ℕ, planarGevreyNorm (α - ε) L
            (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) < ⊤) ∧
          Tendsto (fun m ↦ (planarGevreyNorm (α - ε) L
            (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal)
            atTop atTop ∧
          Tendsto (fun m ↦ planarGevreyNorm (α - ε) L
            (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)) atTop (𝓝 ⊤)) := by
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hγ_ε : γ < ε := lt_trans hγ_lt (div_lt_self hε0 hα)
  have hγ1 : γ < 1 := lt_trans hγ_ε hε1
  have hp_props := cohomologicalExponent_eq_of_one_lt hα
  obtain ⟨H, hH1, hSDB, -⟩ := exists_stretchedDivisorBound_of_mem_deltaClass hα hω
  obtain ⟨C₀, C₁, hC₁_pos, hC₁_lt_C₀, hnewton⟩ :=
    analyticNewton_existence hp_props.1.1 hp_props.1.2 (by norm_num : (0 : ℝ) < 2)
      (zero_lt_one.trans_le hH1)
  have hC₀_pos : 0 < C₀ := hC₁_pos.trans hC₁_lt_C₀
  obtain ⟨F₀, hF₀, F₁, hF₁, hforce⟩ := rescaledForce_stripNorm_bound hγ0 hγ1 hφ
  set N_star : ℕ := uniformFrequencyThreshold F₀ F₁ C₀ α γ τ_star
  obtain ⟨hN_star_ge1, hthresh⟩ := uniformFrequencyThreshold_spec hF₀ hF₁ hC₀_pos hα hγ1 hτ_lo
  have hstep_construct : ∀ N : ℕ, N_star ≤ N →
      ∃ (u_N v_N Ψ_N : UnitAddCircle → ℝ) (h_N : UnitAddCircle ≃ₜ UnitAddCircle),
        IsRealAnalyticCircle u_N ∧ circleAvg u_N = 0 ∧
        IsRealAnalyticCircle v_N ∧ IsRealAnalyticCircle Ψ_N ∧
        IsRealAnalyticCircleDiffeo h_N ∧
        (∀ x : ℝ, h_N (x : UnitAddCircle) = ((x + circleLift u_N x : ℝ) : UnitAddCircle)) ∧
        (∀ θ : UnitAddCircle,
          perturbedTwistMap ω (deltaAmp τ_star N) φ N (h_N θ, Ψ_N (h_N θ)) =
            (h_N (rigidRotation ω θ), Ψ_N (h_N (rigidRotation ω θ)))) ∧
        HasPropertyA ω (perturbedTwistMap ω (deltaAmp τ_star N) φ N) (circleGraph Ψ_N) ∧
        c0CircleNorm (circleDeriv u_N) ≤
          (2 * F₀) * Real.exp (-((N : ℝ) ^ τ_star) +
            (F₁ + C₁ * (8 : ℝ) ^ (1 / (α - 1))) * (N : ℝ) ^ (1 / (α - γ))) := by
    intro N hN_ge
    have hN1 : 1 ≤ N := hN_star_ge1.trans hN_ge
    set s : ℝ := optimalStripWidth α γ N
    set δ : ℝ := deltaAmp τ_star N
    have hs_pos : 0 < s := optimalStripWidth_pos hN1
    have hs_le : s ≤ 1 / 8 := optimalStripWidth_le_one_eighth hα hγ1 hN1
    have hδ_pos : 0 < δ := deltaAmp_pos τ_star N
    obtain ⟨hΦN_alg, hΦN_real, hΦN_avg, hΦN_ofReal, hΦN_norm⟩ := hforce hN1 hs_pos
    let fN : ℂ → ℂ := fun z ↦ (δ : ℂ) * entireGevreyExt φ ((N : ℂ) * z)
    have hfN_alg : MemStripAlg (4 * s) fN := hΦN_alg.real_smul δ
    have hfN_real : IsRealOnCircleC fN := hΦN_real.real_smul δ
    have hfN_avg : stripAvg fN = 0 := by
      change stripAvg (fun z ↦ (δ : ℂ) * entireGevreyExt φ ((N : ℂ) * z)) = 0
      rw [stripAvg_smul, hΦN_avg, hφ_avg]
      simp
    have hfN_norm_eq : stripNorm (4 * s) fN =
        δ * stripNorm (4 * s) (fun z ↦ entireGevreyExt φ ((N : ℂ) * z)) := by
      rw [stripNorm_real_smul, abs_of_pos hδ_pos]
    have hfN_init : stripNorm (4 * s) fN ≤
        F₀ * Real.exp (-((N : ℝ) ^ τ_star) + F₁ * (N : ℝ) ^ (1 / (α - γ))) := by
      rw [hfN_norm_eq]
      dsimp only [δ]
      rw [deltaAmp_def, Real.exp_add]
      have h8_le : (8 : ℝ) ^ (-(1 / (1 - γ))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (neg_nonpos.mpr (one_div_nonneg.mpr (sub_pos.mpr hγ1).le))
      have hexp_le : F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)) ≤ F₁ * (N : ℝ) ^ (1 / (α - γ)) := by
        rw [natCast_mul_optimalStripWidth_rpow hα hγ1 hN1, optimalOrderExp_def]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg N) _) h8_le) hF₁.le
      calc
        Real.exp (-((N : ℝ) ^ τ_star)) *
            stripNorm (4 * s) (fun z ↦ entireGevreyExt φ ((N : ℂ) * z))
          ≤ Real.exp (-((N : ℝ) ^ τ_star)) *
              (F₀ * Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)))) :=
            mul_le_mul_of_nonneg_left hΦN_norm (Real.exp_nonneg _)
        _ ≤ Real.exp (-((N : ℝ) ^ τ_star)) *
              (F₀ * Real.exp (F₁ * (N : ℝ) ^ (1 / (α - γ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hF₀.le) (Real.exp_nonneg _)
        _ = F₀ * (Real.exp (-((N : ℝ) ^ τ_star)) * Real.exp (F₁ * (N : ℝ) ^ (1 / (α - γ)))) := by
            ring
    have hfN_small :
        stripNorm (4 * s) fN ≤ (s / 16) * Real.exp (-C₀ * s ^ (-cohomologyExp (1 / α))) := by
      rw [cohomologyExp_def, hp_props.2]
      calc
        stripNorm (4 * s) fN
          ≤ δ * (F₀ * Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)))) := by
            rw [hfN_norm_eq]; exact mul_le_mul_of_nonneg_left hΦN_norm hδ_pos.le
        _ ≤ (s / 16) * Real.exp (-C₀ * s ^ (-(1 / (α - 1)))) := hthresh hN_ge
    obtain ⟨u, hu_alg, hdu_alg, hu_real, hu_avg, hu_sol, hu_du_bd, hu_small⟩ :=
      hnewton ω s hSDB hs_pos hs_le hfN_alg hfN_real hfN_avg hfN_small
    let h_N := circleDiffeoOfStripPerturb hs_pos hs_le hu_alg hdu_alg hu_real
      (hu_du_bd.trans hu_small)
    let Ψ_N := invariantGraphOfStripSol ω u
    have hpropA := hasPropertyA_of_stripSol hs_pos hs_le hΦN_ofReal hu_alg hdu_alg hu_real
      (hu_du_bd.trans hu_small) hu_sol
    have hu_per_R : Function.Periodic (fun x : ℝ ↦ (u (x : ℂ)).re) 1 := fun x ↦ by
      have hp : u ((x + 1 : ℝ) : ℂ) = u (x : ℂ) := by
        simpa [Complex.ofReal_add] using hu_alg.periodic (x : ℂ)
      dsimp only; rw [hp]
    let u_N : UnitAddCircle → ℝ := Function.Periodic.lift hu_per_R
    have hu_N_lift : ∀ x : ℝ, circleLift u_N x = (u (x : ℂ)).re := fun x ↦ by
      simp [circleLift_def, u_N]
    have hu_N_anal : IsRealAnalyticCircle u_N := fun x ↦
      (analyticAt_ofReal_re_of_differentiableOn hs_pos hu_alg.differentiableOn x).congr
        (Filter.Eventually.of_forall fun t ↦ (hu_N_lift t).symm)
    have hu_N_avg : circleAvg u_N = 0 := by
      rw [circleAvg_def]; simp_rw [hu_N_lift]
      have hre := congrArg Complex.re hu_avg
      rw [stripAvg_def] at hre
      have hcast : (∫ x : ℝ in 0..1, u (x : ℂ)) =
          ∫ x : ℝ in 0..1, (((u (x : ℂ)).re : ℝ) : ℂ) :=
        intervalIntegral.integral_congr fun x _ ↦ (hu_real.ofReal_re x).symm
      rw [hcast, intervalIntegral.integral_ofReal] at hre
      simpa using hre
    have hv_per_R : Function.Periodic (fun x : ℝ ↦ (diffMinus ω u (x : ℂ)).re) 1 := fun x ↦ by
      have hp : diffMinus ω u ((x + 1 : ℝ) : ℂ) = diffMinus ω u (x : ℂ) := by
        simpa [Complex.ofReal_add] using (hu_alg.diffMinus ω).periodic (x : ℂ)
      dsimp only; rw [hp]
    let v_N : UnitAddCircle → ℝ := Function.Periodic.lift hv_per_R
    have hv_N_anal : IsRealAnalyticCircle v_N := fun x ↦
      (analyticAt_ofReal_re_of_differentiableOn hs_pos
        (hu_alg.diffMinus ω).differentiableOn x).congr
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only [v_N]
          rw [circleLift_def, Function.Periodic.lift_coe])
    have hdiffeo_spec :=
      circleDiffeoOfStripPerturb_spec hs_pos hs_le hu_alg hdu_alg hu_real (hu_du_bd.trans hu_small)
    have hh_eq : ∀ x : ℝ, h_N (x : UnitAddCircle) = ((x + circleLift u_N x : ℝ) : UnitAddCircle) :=
      fun x ↦ by rw [hu_N_lift, hdiffeo_spec.2.1 x]
    have hderiv_eq : ∀ x : ℝ, deriv (circleLift u_N) x = (deriv u (x : ℂ)).re := by
      intro x
      have hcomp : HasDerivAt (fun t : ℝ ↦ (u (t : ℂ)).re) (deriv u (x : ℂ)).re x := by
        have h1 := ((hu_alg.differentiableAt (ofReal_mem_stripC hs_pos x)).hasDerivAt.comp_ofReal)
        simpa [Function.comp_def, Complex.reCLM_apply] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
      have hcongr : circleLift u_N = fun t : ℝ ↦ (u (t : ℂ)).re := funext hu_N_lift
      rw [hcongr, hcomp.deriv]
    have hc0_du : c0CircleNorm (circleDeriv u_N) ≤
        (2 * F₀) * Real.exp (-((N : ℝ) ^ τ_star) +
          (F₁ + C₁ * (8 : ℝ) ^ (1 / (α - 1))) * (N : ℝ) ^ (1 / (α - γ))) := by
      rw [circleDeriv_def, c0CircleNorm_le_iff (continuous_iteratedCircleDeriv
        (hu_N_anal.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)))]
      intro θ
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [iteratedCircleDeriv_coe, iteratedDeriv_one, hderiv_eq x]
      have h1 : |(deriv u (x : ℂ)).re| ≤ stripNorm s (deriv u) :=
        (Complex.abs_re_le_norm _).trans (norm_ofReal_le_stripNorm hs_pos hdu_alg x)
      have h2 : stripNorm s (deriv u) ≤
          2 * Real.exp (C₁ * s ^ (-cohomologyExp (1 / α))) * stripNorm (4 * s) fN := by
        linarith [stripNorm_nonneg s u]
      have h3 : C₁ * s ^ (-cohomologyExp (1 / α)) =
          C₁ * (8 : ℝ) ^ (1 / (α - 1)) * (N : ℝ) ^ (1 / (α - γ)) := by
        rw [cohomologyExp_def, hp_props.2, optimalStripWidth_rpow_small_divisor hα hγ1 hN1,
          optimalOrderExp_def]
        ring
      calc
        |(deriv u (x : ℂ)).re|
          ≤ 2 * Real.exp (C₁ * s ^ (-cohomologyExp (1 / α))) * stripNorm (4 * s) fN := h1.trans h2
        _ ≤ 2 * Real.exp (C₁ * (8 : ℝ) ^ (1 / (α - 1)) * (N : ℝ) ^ (1 / (α - γ))) *
              (F₀ * Real.exp (-((N : ℝ) ^ τ_star) + F₁ * (N : ℝ) ^ (1 / (α - γ)))) := by
            rw [h3]
            exact mul_le_mul_of_nonneg_left hfN_init (by positivity)
        _ = (2 * F₀) * Real.exp (-((N : ℝ) ^ τ_star) +
              (F₁ + C₁ * (8 : ℝ) ^ (1 / (α - 1))) * (N : ℝ) ^ (1 / (α - γ))) := by
            rw [Real.exp_add]
            have hexp_comb : Real.exp (C₁ * (8 : ℝ) ^ (1 / (α - 1)) * (N : ℝ) ^ (1 / (α - γ))) *
                Real.exp (F₁ * (N : ℝ) ^ (1 / (α - γ))) =
                Real.exp ((F₁ + C₁ * (8 : ℝ) ^ (1 / (α - 1))) * (N : ℝ) ^ (1 / (α - γ))) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              2 * Real.exp (C₁ * (8 : ℝ) ^ (1 / (α - 1)) * (N : ℝ) ^ (1 / (α - γ))) *
                  (F₀ * (Real.exp (-((N : ℝ) ^ τ_star)) *
                    Real.exp (F₁ * (N : ℝ) ^ (1 / (α - γ)))))
                = (2 * F₀) * (Real.exp (-((N : ℝ) ^ τ_star)) *
                    (Real.exp (C₁ * (8 : ℝ) ^ (1 / (α - 1)) * (N : ℝ) ^ (1 / (α - γ))) *
                      Real.exp (F₁ * (N : ℝ) ^ (1 / (α - γ))))) := by ring
              _ = (2 * F₀) * Real.exp (-((N : ℝ) ^ τ_star) +
                    (F₁ + C₁ * (8 : ℝ) ^ (1 / (α - 1))) * (N : ℝ) ^ (1 / (α - γ))) := by
                  rw [hexp_comb, ← Real.exp_add]
    exact ⟨u_N, v_N, Ψ_N, h_N, hu_N_anal, hu_N_avg, hv_N_anal, hpropA.1, hdiffeo_spec.1, hh_eq,
      hpropA.2.2.1, hpropA.2.2.2, hc0_du⟩
  classical
  let u_seq : ℕ → UnitAddCircle → ℝ := fun m ↦
    if hm : N_star ≤ Nseq m then (hstep_construct (Nseq m) hm).choose else 0
  let v_seq : ℕ → UnitAddCircle → ℝ := fun m ↦
    if hm : N_star ≤ Nseq m then
      (hstep_construct (Nseq m) hm).choose_spec.choose else 0
  let Ψ_seq : ℕ → UnitAddCircle → ℝ := fun m ↦
    if hm : N_star ≤ Nseq m then
      (hstep_construct (Nseq m) hm).choose_spec.choose_spec.choose else 0
  let h_seq : ℕ → UnitAddCircle ≃ₜ UnitAddCircle := fun m ↦
    if hm : N_star ≤ Nseq m then
      (hstep_construct (Nseq m) hm).choose_spec.choose_spec.choose_spec.choose
    else Homeomorph.refl UnitAddCircle
  set F₂ : ℝ := 2 * F₀
  set F₃ : ℝ := F₁ + C₁ * (8 : ℝ) ^ (1 / (α - 1))
  have hF₂ : 0 < F₂ := by positivity
  have hF₃ : 0 < F₃ := by
    have h1 : 0 < C₁ * (8 : ℝ) ^ (1 / (α - 1)) :=
      mul_pos hC₁_pos (Real.rpow_pos_of_pos (by norm_num) _)
    dsimp only [F₃]; linarith
  have hseq_spec : ∀ m : ℕ, N_star ≤ Nseq m →
      IsRealAnalyticCircle (u_seq m) ∧ circleAvg (u_seq m) = 0 ∧
      IsRealAnalyticCircle (v_seq m) ∧ IsRealAnalyticCircle (Ψ_seq m) ∧
      IsRealAnalyticCircleDiffeo (h_seq m) ∧
      (∀ x : ℝ, h_seq m (x : UnitAddCircle) =
        ((x + circleLift (u_seq m) x : ℝ) : UnitAddCircle)) ∧
      (∀ θ : UnitAddCircle,
        perturbedTwistMapSeq ω τ_star φ Nseq m (h_seq m θ, Ψ_seq m (h_seq m θ)) =
          (h_seq m (rigidRotation ω θ), Ψ_seq m (h_seq m (rigidRotation ω θ)))) ∧
      HasPropertyA ω (perturbedTwistMapSeq ω τ_star φ Nseq m) (circleGraph (Ψ_seq m)) ∧
      c0CircleNorm (circleDeriv (u_seq m)) ≤
        F₂ * Real.exp (-((Nseq m : ℝ) ^ τ_star) + F₃ * (Nseq m : ℝ) ^ (1 / (α - γ))) := by
    intro m hm
    have hu_eq : u_seq m = (hstep_construct (Nseq m) hm).choose :=
      dite_eq_left_of_eq_true (eq_true hm)
    have hv_eq : v_seq m = (hstep_construct (Nseq m) hm).choose_spec.choose :=
      dite_eq_left_of_eq_true (eq_true hm)
    have hΨ_eq : Ψ_seq m = (hstep_construct (Nseq m) hm).choose_spec.choose_spec.choose :=
      dite_eq_left_of_eq_true (eq_true hm)
    have hh_eq : h_seq m =
        (hstep_construct (Nseq m) hm).choose_spec.choose_spec.choose_spec.choose :=
      dite_eq_left_of_eq_true (eq_true hm)
    rw [hu_eq, hv_eq, hΨ_eq, hh_eq]
    exact (hstep_construct (Nseq m) hm).choose_spec.choose_spec.choose_spec.choose_spec
  have hκ_pos : 0 < 1 / (α - γ) := one_div_pos.mpr (by linarith)
  have hN_real : Tendsto (fun m ↦ (Nseq m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hdiv_tend : Tendsto (fun n : ℝ ↦ n ^ (1 / (α - γ)) / n ^ τ_star) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hτ_lo)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
    conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hexp_tend : Tendsto (fun n : ℝ ↦ -n ^ τ_star + F₃ * n ^ (1 / (α - γ))) atTop atBot := by
    have hfac : Tendsto (fun n : ℝ ↦ n ^ τ_star * (-1 + F₃ * (n ^ (1 / (α - γ)) / n ^ τ_star)))
        atTop atBot :=
      (tendsto_rpow_atTop (hκ_pos.trans hτ_lo)).atTop_mul_neg (by norm_num : (-1 : ℝ) < 0)
        (by simpa using tendsto_const_nhds.add (hdiv_tend.const_mul F₃))
    refine hfac.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    have hnt_ne : (n ^ τ_star) ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hn) _).ne'
    field_simp [hnt_ne]
  have hdu_tend : Tendsto (fun m ↦ c0CircleNorm (circleDeriv (u_seq m))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((Real.tendsto_exp_atBot.comp hexp_tend).comp hN_real).const_mul F₂)
      (Eventually.of_forall fun _ ↦ c0CircleNorm_nonneg _) ?_
    filter_upwards [hN.eventually_ge_atTop N_star] with m hm
    simpa using (hseq_spec m hm).2.2.2.2.2.2.2.2
  refine ⟨N_star, u_seq, v_seq, Ψ_seq, h_seq, F₂, F₃, hN_star_ge1, hF₂, hF₃,
    hseq_spec, hdu_tend, hN.eventually_ge_atTop N_star, fun hL ↦ ?_⟩
  exact gevrey_norm_asymptotics hα hε0 hε_lt hγ0 hγ_lt hτ_lo hτ_hi hL hφ hφ_ne hφ_avg hN

/-- Specialization of Theorem 1 to the sequence of all positive integers $N_m = m$: persistence
holds at every integer oscillation frequency
$N \ge N_*$. -/
theorem persistence_every_large_integer_frequency {α ω ε γ τ_star : ℝ}
    (hα : 1 < α) (hω : ω ∈ deltaClass α) (hε0 : 0 < ε) (hε_lt : ε < min 1 (α - 1))
    (hγ0 : 0 ≤ γ) (hγ_lt : γ < ε / α)
    (hτ_lo : 1 / (α - γ) < τ_star) (hτ_hi : τ_star < 1 / (α - ε))
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) (hφ_ne : φ ≠ 0) (hφ_avg : circleAvg φ = 0) :
    ∃ N_star : ℕ, 1 ≤ N_star ∧
      ∀ N : ℕ, N_star ≤ N →
        ∃ Ψ_N : UnitAddCircle → ℝ,
          HasPropertyA ω (perturbedTwistMap ω (deltaAmp τ_star N) φ N) (circleGraph Ψ_N) := by
  obtain ⟨N_star, _, _, Ψ_seq, _, _, _, hN1, -, -, hpers, -, -, -⟩ :=
    persistence_invariant_graph_analytic_perturbation hα hω hε0 hε_lt hγ0 hγ_lt hτ_lo hτ_hi
      hφ hφ_ne hφ_avg tendsto_id
  exact ⟨N_star, hN1, fun N hN ↦ ⟨Ψ_seq N, (hpers N hN).2.2.2.2.2.2.2.1⟩⟩

/-- Specialization of Theorem 1 to the convergent denominators $N_m = q_m(\omega)$ of $\omega$. -/
theorem persistence_convergent_denominators {α ω ε γ τ_star : ℝ}
    (hα : 1 < α) (hω : ω ∈ deltaClass α) (hε0 : 0 < ε) (hε_lt : ε < min 1 (α - 1))
    (hγ0 : 0 ≤ γ) (hγ_lt : γ < ε / α)
    (hτ_lo : 1 / (α - γ) < τ_star) (hτ_hi : τ_star < 1 / (α - ε))
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) (hφ_ne : φ ≠ 0) (hφ_avg : circleAvg φ = 0) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ Ψ_m : UnitAddCircle → ℝ,
        HasPropertyA ω (perturbedTwistMapSeq ω τ_star φ (convDen ω) m) (circleGraph Ψ_m) := by
  have hω_irr : Irrational ω :=
    (mem_irrationalUnitOpen_iff.mp (deltaClass_subset_irrationalUnitOpen α hω)).2
  obtain ⟨_, _, _, Ψ_seq, _, _, _, -, -, -, hpers, -, hev, -⟩ :=
    persistence_invariant_graph_analytic_perturbation hα hω hε0 hε_lt hγ0 hγ_lt hτ_lo hτ_hi
      hφ hφ_ne hφ_avg (tendsto_convDen hω_irr)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨m₀, fun m hm ↦ ⟨Ψ_seq m, (hpers m (hm₀ m hm)).2.2.2.2.2.2.2.1⟩⟩

end Papers.arxiv_2608_05239
